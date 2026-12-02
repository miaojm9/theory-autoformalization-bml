#!/usr/bin/env python3
"""Run a preregistered, local-hypothesis Lean equivalence pilot. Python standard library."""
import argparse
import hashlib
import json
import math
import os
import re
import signal
import subprocess
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT = HERE / "inputs"
DIRECTIONS = {"R→C": ("R", "C"), "C→R": ("C", "R")}
OPEN = {"unresolved", "timeout"}
TYPES = ["equivalent-to", "generalizes", "specializes", "applied-in", "prerequisite",
         "analogous-to", "cross-domain-bridge", "instance-of"]
FINISH = "first | assumption | rfl | tauto | omega"
MODE = "BEq+-style proxy"


def read(p):
    return json.loads(Path(p).read_text())


def write(p, data):
    p = Path(p)
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(p.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    tmp.replace(p)


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def audited_axioms(diagnostic):
    match = re.search(r"'transport' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", diagnostic)
    if not match or re.search(r"declaration uses .sorry.|sorryAx", diagnostic):
        return None
    names = [name.strip() for name in (match.group(1) or "").split(",") if name.strip()]
    return names if set(names) <= {"propext", "Classical.choice", "Quot.sound"} else None


def process(cmd, cwd, timeout=60):
    """Keep complete diagnostics and terminate the Lake/Lean process group on timeout."""
    t = time.monotonic()
    rec = {"command": list(map(str, cmd)), "cwd": str(cwd)}
    try:
        child = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                 start_new_session=True)
    except OSError as error:
        return dict(rec, status="unavailable", exit=None, stdout="", stderr=str(error), seconds=0)
    try:
        out, err = child.communicate(timeout=timeout)
        status = "ok" if child.returncode == 0 else "nonzero"
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = child.communicate()
        status = "timeout"
    return dict(rec, status=status, exit=child.returncode, stdout=out.decode(errors="replace"),
                stderr=err.decode(errors="replace"), seconds=round(time.monotonic()-t, 3))


def parse_signature(statement):
    """Split only at the outer declaration colon. Preserve dependent/implicit/instance binders."""
    body = re.sub(r"^theorem\s+[^\s({\[:]+\s*", "", statement, count=1)
    if body == statement or re.search(r"\b(sorry|admit|axiom)\b|--|/-", body):
        raise ValueError("Unsupported signature")
    stack = []
    closes = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    for i, ch in enumerate(body):
        if ch in closes:
            stack.append(closes[ch])
        elif ch in closes.values():
            if not stack or stack.pop() != ch:
                raise ValueError("Unbalanced declaration binders")
        elif ch == ":" and not stack:
            binders, conclusion = body[:i].strip(), body[i+1:].strip()
            if not conclusion:
                break
            return ("∀ " + binders + ",\n  " if binders else "") + conclusion
    raise ValueError("No outer declaration conclusion")


def header(pair):
    if any(not re.fullmatch(r"(import Mathlib|open (?:scoped )?[\w. ]+)", line)
           for line in pair["header"].splitlines()):
        raise ValueError("Unexpected header command")
    levels = sorted(set(re.findall(r"\b(?:Type|Sort)\s+([uvw][\w']*)", pair["R"]+" "+pair["C"])))
    options = "\nset_option autoImplicit false\nset_option maxHeartbeats 200000\n"
    return pair["header"] + "\n" + options + ("universe " + " ".join(levels)+"\n" if levels else "")+"\n"


def theorem(pair, direction, body):
    a, b = DIRECTIONS[direction]
    src, dst = (parse_signature(pair[k]) for k in (a,b))
    return (header(pair) + "theorem transport\n    (offered : (" + src + ")) :\n    (" + dst +
            ") := by\n" + "\n".join("  " + line for line in body.splitlines()) +
            "\n\n#print axioms transport\n")


class Kernel:
    def __init__(self, directory, project):
        self.directory = directory
        self.project = Path(project).resolve() if project else directory
        self.prefix = ["lake", "env", "lean"] if project else ["lean"]
        self.version = process(self.prefix + ["--version"], self.project)
        self.project_revision = None
        self.mathlib_dirty = None
        if project:
            rev = process(["git", "rev-parse", "HEAD"], self.project)
            if rev["status"] == "ok":
                self.project_revision = rev["stdout"].strip()
                self.mathlib_dirty = process(["git","status","--porcelain","--untracked-files=no"],
                                             self.project)["stdout"].strip() != ""
        self.smoke = self.check("preflight/import.lean",
                                "import Mathlib\nexample (p : Prop) (h : p) : p := h\n", "input")

    def check(self, relative, source, purpose):
        f = self.directory / "evidence" / relative
        f.parent.mkdir(parents=True, exist_ok=True)
        if f.exists() and f.read_text() != source:
            raise RuntimeError("Conflicting evidence at " + str(f))
        f.write_text(source)
        result = process(self.prefix + [str(f)], self.project)
        result.update(file=str(f.relative_to(self.directory)), sha256=digest(f))
        diagnostic = result["stdout"]+"\n"+result["stderr"]
        if result["status"] == "ok":
            if re.search(r"declaration uses .sorry.|sorryAx", diagnostic):
                result["status"] = "evidence_error"
            elif purpose == "proof":
                axioms = audited_axioms(diagnostic)
                if axioms is None:
                    result["status"] = "evidence_error"
                else:
                    result["axioms"] = axioms
                    result["status"] = "proved"
            else:
                result["status"] = "elaborated"
        elif result["status"] == "nonzero":
            if re.search(r"maximum number of heartbeats|deterministic timeout|timed out", diagnostic, re.I):
                result["status"] = "timeout"
            elif re.search(r"unknown (?:module prefix|package) '?Mathlib|object file .* does not exist|could not resolve host|failed to download|no default toolchain",diagnostic,re.I):
                result["status"] = "unavailable"
            elif purpose == "input":
                result["status"] = "elaboration_error"
            elif re.search(r"unknown tactic|unexpected token|unknown identifier",diagnostic,re.I):
                result["status"] = "evidence_error"
            else:
                result["status"] = "unresolved"
        return result


def candidates():
    return [json.loads(s) for s in (INPUT/"validation-preview.jsonl").read_text().splitlines()]


def prepare(out, kernel, fixed):
    """Finish all preflights and write the lock before the first comparison."""
    used = set()
    totals = Counter()
    selected, exclusions, checks = [], [], {}
    fixed_ids = [p["id"] for p in read(fixed)["pairs"]] if fixed else None
    for raw in candidates():
        row = raw["row"]
        id_ = f"V{row:04d}"
        if fixed_ids is not None and id_ not in fixed_ids:
            continue
        reason = raw.get("exclude")
        if not reason:
            key = (raw["gold"],raw["exercise"])
            if totals[raw["gold"]] == 10:
                reason = "Stratum complete"
            elif key in used:
                reason = "Exercise already selected within label"
        if reason:
            exclusions.append({"id":id_, "reason":reason})
            continue
        p = dict(raw, id=id_)
        check = {}
        for side in ("R","C"):
            try:
                ty = parse_signature(p[side])
                code = header(p) + "example (_input : (("+ty+") : Prop)) : True := True.intro\n"
                check[side] = kernel.check(f"{id_}/input-{side}.lean",code,"input")
                if kernel.smoke["status"] != "elaborated" and check[side]["status"] != "elaborated":
                    check[side]["dependency"] = kernel.smoke["file"]
            except ValueError as err:
                check[side] = {"status":"elaboration_error","stderr":str(err)}
        checks[id_] = check
        failed_input = any(x["status"] in {"elaboration_error","evidence_error","timeout"} for x in check.values())
        if failed_input and fixed_ids is None:
            exclusions.append({"id":id_,"reason":"Independent preflight failed","see":"raw/preflight.json"})
            continue
        selected.append(p)
        used.add(key)
        totals[p["gold"]] += 1
    write(out/"raw/preflight.json",checks)
    write(out/"raw/selection.json",exclusions)
    if totals != {"faithful":10,"incorrect":10}:
        raise RuntimeError(f"Could not fill the prespecified strata: {totals}. No comparisons started.")
    if fixed_ids and [p["id"] for p in selected] != fixed_ids:
        raise RuntimeError("Fixed row identities differ")
    manifest = {"dataset":"ProofNetVerif valid","protocol_sha256":digest(INPUT/"protocol.json"),
                "source_frame_sha256":digest(INPUT/"validation-preview.jsonl"),
                "all_inputs_elaborated":all(checks[p["id"]][k]["status"]=="elaborated" for p in selected for k in ("R","C")),
                "pairs":selected}
    write(out/"manifest.json",manifest)
    locked = digest(out/"manifest.json")
    (out/"manifest.sha256").write_text(locked+"  manifest.json\n")
    write(out/"raw/freeze.json",{"timestamp":stamp(),"manifest_sha256":locked,"before_comparisons":True})
    return selected,checks


def blocked(status, reason):
    return {"status":status,"reason":reason,"attempts":[]}


def aggregate(directions):
    states = [v["status"] for v in directions.values()]
    if all(s=="proved" for s in states):
        return "accepted"
    for state in ("evidence_error","elaboration_error","unavailable","pending_review","timeout","unresolved"):
        if state in states:
            return state
    raise ValueError(states)


def run_trials(kernel, p, arm, direction, specs):
    attempts = []
    for number,(name,lemma,body) in enumerate(specs,1):
        slug = "forward" if direction=="R→C" else "reverse"
        src = theorem(p,direction,body)
        a = kernel.check(f"{p['id']}/{arm}-{slug}-{number}.lean",src,"proof")
        a.update(template=name,lemma=lemma,body=body)
        attempts.append(a)
        if a["status"]=="proved":
            return {"status":"proved","winner":number-1,"attempts":attempts}
    status = "unresolved"
    for state in ("unavailable","evidence_error","timeout"):
        if any(a["status"]==state for a in attempts):
            status=state
            break
    return {"status":status,"attempts":attempts}


def baseline(kernel,p,checks):
    bad=[c["status"] for c in checks.values() if c["status"]!="elaborated"]
    if bad:
        dirs={d:blocked(bad[0],"Comparison gated by independent input preflight.") for d in DIRECTIONS}
    else:
        specs=[("whole-proposition exact",None,"exact @offered"),
               ("apply the supplied statement",None,"intros\ntrace_state\napply offered\nall_goals "+FINISH)]
        dirs={d:run_trials(kernel,p,"A",d,specs) for d in DIRECTIONS}
    return {"status":aggregate(dirs),"directions":dirs}


def load_graph(path, catalog):
    if not path:
        return None
    raw=read(path)
    ids=set(catalog)
    if len(raw.get("nodes",[]))!=364 or {n["id"] for n in raw["nodes"]}!=ids or len(raw.get("edges",[]))!=9434:
        raise ValueError("Expected the released 364-node, 9,434-edge MathKG")
    pairs=set()
    edges=[]
    for row in raw["edges"]:
        a,b=row["source"],row["target"]
        kind=str(row.get("edge_type",row.get("type",""))).replace("_","-")
        confidence=row.get("confidence")
        if confidence is not None:
            confidence=float(confidence)
            if not math.isfinite(confidence) or not 0 <= confidence <= 1:
                raise ValueError("Invalid edge confidence")
        if (a,b) in pairs or a not in ids or b not in ids or kind not in TYPES:
            raise ValueError("Invalid released edge")
        pairs.add((a,b))
        edges.append({"source":a,"target":b,"relation":kind,"stored_relation":row.get("edge_type",row.get("type")),
                      "confidence":confidence,"reasoning":row.get("reasoning",row.get("justification",""))})
    return edges


def one_hop(seed,edges):
    found=[]
    seen=set()
    around=[e for e in edges if seed in (e["source"],e["target"])]
    def neighbor(e):
        return e["target"] if e["source"]==seed else e["source"]
    for e in sorted(around,key=lambda e:(TYPES.index(e["relation"]),-float(e["confidence"] or 0),
                                          neighbor(e),e["source"],e["target"])):
        peer=neighbor(e)
        if peer==seed or peer in seen:
            continue
        found.append(dict(e,reached=peer,traversal="forward" if e["source"]==seed else "backward"))
        seen.add(peer)
        if len(found)==8:
            break
    return found


def mathlib_names(kernel):
    """Enumerate theorem names in imported Mathlib modules once, outside the proof environment."""
    path=kernel.directory/"raw"/"mathlib-names.txt"
    code=('import Mathlib\nopen Lean Elab Command\nrun_cmd\n'
          '  let env ← getEnv\n  let mut names : Array String := #[]\n'
          '  for (n, ci) in env.constants.toList do\n'
          '    if let .thmInfo _ := ci then\n'
          '      if let some idx := env.getModuleIdxFor? n then\n'
          '        if (env.header.moduleNames[idx.toNat]!).getRoot == `Mathlib then\n'
          '          names := names.push n.toString\n'
          '  IO.FS.writeFile '+json.dumps(str(path),ensure_ascii=False)+' (String.intercalate "\\n" names.toList)\n')
    check=kernel.check("lookup/inventory.lean",code,"input")
    write(kernel.directory/"raw/mathlib-inventory-log.json",check)
    if check["status"]!="elaborated" or not path.is_file():
        return None
    names=set(path.read_text().splitlines())
    path.unlink()  # Only the actual query results belong in the deliverable.
    return names if names else None


def redacted(p,a):
    failed={}
    for direction,d in a["directions"].items():
        if d["status"] in OPEN:
            failed[direction]=[{"stdout":t["stdout"],"stderr":t["stderr"]} for t in d["attempts"]]
    return {"id":p["id"],"R":p["R"],"C":p["C"],"header":p["header"],"failed_goals":failed}


def eligible(record):
    if any(check["status"] != "elaborated" for check in record["preflight"].values()):
        return False
    baseline = record["A"]
    if baseline["status"] == "unresolved":
        return True
    return baseline["status"] == "timeout" and any(
        "⊢" in trial["stdout"] + trial["stderr"]
        for direction in baseline["directions"].values() for trial in direction["attempts"])


def stable_choice(prompt, options, supplied, interactive):
    if supplied is None:
        if not interactive:
            return None
        for i,name in enumerate(options,1):
            print(f"{i:2}. {name}")
        answer=input(prompt+" (comma-separated indices, or Enter for none): ").strip()
        supplied=[] if not answer else [options[int(k)-1] for k in answer.split(",") if 1<=int(k)<=len(options)]
    if len(supplied)>3 or len(set(supplied))!=len(supplied) or any(x not in options for x in supplied):
        raise ValueError("Review selections must come from the displayed list, at most three.")
    return supplied


def lookup(arm,p,a,names,edges,catalog,decision,interactive):
    trace={"status":"unavailable","shortlist":[],"neighborhood":[]}
    if arm=="C" and edges is None:
        return dict(trace,reason="The released edge file is unavailable. The catalog has no adjacency.")
    if names is None:
        return dict(trace,reason="The local Mathlib declaration inventory is unavailable.")
    if decision is None and not interactive:
        return dict(trace,status="pending_review",reason="A label-hidden lookup packet awaits manual review.")
    if interactive:
        print("\nArm",arm, json.dumps(redacted(p,a),ensure_ascii=False,indent=2))
    decision=dict(decision or {})
    if arm=="B":
        query=(decision.get("query") if "query" in decision else input("Mathlib name substring: ")).strip()
        if not query:
            raise ValueError("Record a nonempty ordinary search query")
        hits=sorted((n for n in names if query.casefold() in n.casefold()),key=lambda s:(len(s),s))[:20]
        trace.update(query=query,ordered_hits=hits)
    else:
        cue=decision.get("concept") if "concept" in decision else input("Concept visible in statements or failed goal: ").strip()
        if not cue:
            raise ValueError("A concept or documented coverage gap is required")
        if interactive and "seed" not in decision:
            print("Catalog matches:", [(n["id"],n["name"]) for n in catalog.values()
                  if cue.casefold() in (n["name"]+" "+" ".join(n["keywords"])).casefold()][:20])
        seed=decision["seed"] if "seed" in decision else input("Exact seed ID (Enter for no seed): ").strip()
        trace.update(concept=cue,seed=seed or None)
        if not seed:
            reason=decision.get("reason") or input("Why is there no usable seed? ").strip()
            if not reason: raise ValueError("Document the coverage gap")
            return dict(trace,status="no_seed",reason=reason)
        if seed not in catalog:
            raise ValueError("Unknown seed ID")
        trace["seed_node"]=catalog[seed]
        trace["neighborhood"]=one_hop(seed,edges)
        hits=[]
        for e in trace["neighborhood"]:
            node=catalog[e["reached"]]
            lemma=node["lean4_mathlib_name"];e["node"]=node
            e["available_theorem"]=node["type"]=="theorem" and lemma in names
            if e["available_theorem"] and lemma not in hits: hits.append(lemma)
        if interactive: print(json.dumps(trace["neighborhood"],indent=2,ensure_ascii=False))
        trace["followup_search"]="None. Direct declaration attached to the reached node only."
    chosen=stable_choice("Select lemmas in trial order",hits,decision.get("shortlist"),interactive)
    if chosen is None: raise ValueError("Saved review is missing its ordered shortlist")
    reason=decision.get("reason") or (input("Explain each selection in order, or why the list is empty: ").strip() if interactive else "")
    if not reason: raise ValueError("Record the lookup rationale")
    return dict(trace,status="candidates" if chosen else ("no_useful_edge" if arm=="C" else "no_match"),
                shortlist=chosen,reason=reason)


def augmentation_specs(lemmas):
    for lemma in lemmas:
        # Raw names come from the local environment. Reject syntax beyond ordinary Lean identifiers.
        if not all(re.fullmatch(r"[\w']+",part) for part in lemma.split(".")):
            raise ValueError("Unsupported printed Lean identifier: "+lemma)
        yield ("rewrite whole proposition",lemma,"simpa only ["+lemma+"] using @offered")
        yield ("apply premise, rewrite side goals",lemma,
               "intros\ntrace_state\napply offered\nall_goals (try simp only ["+lemma+"] at *)\nall_goals "+FINISH)


def augment(kernel,p,arm,a,trace):
    dirs={}
    for d,prior in a["directions"].items():
        if prior["status"]=="proved":
            dirs[d]={"status":"proved","carried_from":"A","attempts":[]}
        elif a["status"] not in OPEN:
            dirs[d]=blocked(prior["status"],"Baseline did not produce an eligible comparison.")
        elif trace["status"] in {"unavailable","pending_review"}:
            dirs[d]=blocked(trace["status"],trace["reason"])
        elif not trace["shortlist"]:
            dirs[d]=blocked(prior["status"],trace["reason"])
        else:
            dirs[d]=run_trials(kernel,p,arm,d,augmentation_specs(trace["shortlist"]))
    result={"status":aggregate(dirs),"directions":dirs,"lookup":trace}
    if result["status"]=="accepted" and a["status"]!="accepted":
        result["replay"]={}
        for d,item in dirs.items():
            src=a["directions"][d] if item.get("carried_from") else item
            proof=src["attempts"][src["winner"]]
            original=kernel.directory/proof["file"]
            assert digest(original)==proof["sha256"]
            tag="forward" if d=="R→C" else "reverse"
            replay=kernel.check(f"{p['id']}/replay-{arm}-{tag}.lean",original.read_text(),"proof")
            result["replay"][d]=replay
            if replay["status"]!="proved":result["status"]="evidence_error"
            if arm=="C" and proof["lemma"]:
                original_list="["+proof["lemma"]+"]"
                if proof["body"].count(original_list)!=1: raise RuntimeError("Unexpected ablation target")
                without=proof["body"].replace(original_list,"[]",1)
                ablation=kernel.check(f"{p['id']}/withheld-C-{tag}.lean",theorem(p,d,without),"proof")
                result.setdefault("withheld",{})[d]=dict(ablation,removed=proof["lemma"])
    return result


def compare(out, kernel, pairs, records, catalog, graph, decisions, interactive):
    eligible_ids={p["id"] for p in pairs if eligible(records[p["id"]])}
    names=mathlib_names(kernel) if eligible_ids else None
    made={"B":{},"C":{}}
    for arm in ("B","C"):
        for p in pairs:
            id_=p["id"]
            a=records[id_]["A"]
            if a["status"]=="accepted":
                trace={"status":"carried","shortlist":[],"neighborhood":[],
                       "reason":"Both directions passed at baseline."}
            elif id_ not in eligible_ids:
                trace={"status":"not_eligible","shortlist":[],"neighborhood":[],
                       "reason":"No executable baseline miss. Lookup was not run."}
            else:
                write(out/"raw"/"packets"/arm/(id_+".json"),redacted(p,a))
                trace=lookup(arm,p,a,names,graph,catalog,decisions.get(arm,{}).get(id_),interactive)
                if trace["status"] in {"candidates","no_match","no_seed","no_useful_edge"}:
                    made[arm][id_]={k:trace[k] for k in ("query","concept","seed","shortlist","reason") if k in trace}
            rec=augment(kernel,p,arm,a,trace)
            if trace["status"]=="candidates":
                trace["outcome"]="checked_recovery" if rec["status"]=="accepted" else (
                    "lemma_did_not_close" if rec["status"]=="unresolved" else rec["status"])
            records[id_][arm]=rec
            write(out/"raw/pairs"/(id_+".json"),records[id_])
        write(out/"raw/decisions.json",made)


def run(args):
    out=Path(args.out).resolve()
    if (out/"manifest.json").exists():
        raise SystemExit("This run is frozen. Choose a fresh output directory.")
    if args.interactive and not args.disclosure:
        raise SystemExit("Record reviewer blinding and any leakage with --disclosure.")
    out.mkdir(exist_ok=True,parents=True)
    kernel=Kernel(out,args.mathlib)
    pairs,checks=prepare(out,kernel,args.fixed)
    catalog={n["id"]:n for n in read(INPUT/"catalog.json")}
    graph=load_graph(args.graph,catalog)
    env={
        "mode":MODE, "started_after_freeze":stamp(),"manifest_sha256":digest(out/"manifest.json"),
        "lean_version":kernel.version,"mathlib_root":str(kernel.project) if args.mathlib else None,
        "mathlib_git_revision":kernel.project_revision,"mathlib_tracked_modifications":kernel.mathlib_dirty,
        "lean_command":kernel.prefix,"import_smoke":kernel.smoke,
        "released_beq_plus_used":False,"graph_file":str(Path(args.graph).resolve()) if args.graph else None,
        "graph_sha256":digest(args.graph) if args.graph else None,"graph_revision":None,
        "catalog_sha256":digest(INPUT/"catalog.json"),"protocol_sha256":digest(INPUT/"protocol.json"),
        "runner_sha256":digest(__file__),"interface":"manual" if args.interactive else "recorded decisions",
        "review_disclosure":args.disclosure or "No live human selection. Replayed decisions, if supplied, are in raw/decisions.json."
    }
    if args.graph:
        rev=process(["git","rev-parse","HEAD"],Path(args.graph).resolve().parent)
        if rev["status"]=="ok":env["graph_revision"]=rev["stdout"].strip()
    write(out/"raw/environment.json",env)
    records={}
    for p in pairs:
        id_=p["id"]
        records[id_]={"id":id_,"manifest_sha256":env["manifest_sha256"],"preflight":checks[id_],
                      "A":baseline(kernel,p,checks[id_])}
        write(out/"raw/pairs"/(id_+".json"),records[id_])
    compare(out,kernel,pairs,records,catalog,graph,read(args.decisions) if args.decisions else {},args.interactive)
    env["finished_at"]=stamp()
    write(out/"raw/environment.json",env)
    from report import build
    summary=build(out)
    print(json.dumps(summary,ensure_ascii=False,indent=2))


def replay(args):
    directory=Path(args.run).resolve()
    from report import verify
    pairs,rows,env=verify(directory)
    count=0
    new_ids=set()
    arm_acceptances=0
    for p in pairs:
        r=rows[p["id"]]
        for arm in ("B","C"):
            if r["A"]["status"]=="accepted" or r[arm]["status"]!="accepted":
                continue
            new_ids.add(p["id"])
            arm_acceptances+=1
            for d in DIRECTIONS:
                saved=r[arm]["replay"][d]
                filename=directory/saved["file"]
                if digest(filename)!=saved["sha256"]:raise SystemExit("Evidence hash mismatch")
                cwd=Path(args.mathlib).resolve() if args.mathlib else Path(saved["cwd"])
                prefix=["lake","env","lean"] if args.mathlib else env["lean_command"]
                result=process(prefix+[str(filename)],cwd)
                stdout=result["stdout"]+result["stderr"]
                if result["status"]!="ok" or audited_axioms(stdout) != saved["axioms"]:
                    raise SystemExit(f"Replay failed for {p['id']} {arm} {d}: {stdout}")
                count+=1
    print(f"Fresh direction replays: {count}. Newly accepted pairs: {len(new_ids)}. Arm acceptances: {arm_acceptances}.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="command",required=True)
    p=sub.add_parser("run");p.add_argument("--out",required=True)
    p.add_argument("--mathlib",help="Mathlib checkout with the matching Lean toolchain and built .olean files")
    p.add_argument("--graph",help="Published mathkg_clean.json")
    p.add_argument("--fixed",help="Use these exact case IDs, including any input errors")
    p.add_argument("--interactive",action="store_true",help="Review eligible B and C packets separately")
    p.add_argument("--decisions",help="Replay raw/decisions.json from a manual review")
    p.add_argument("--disclosure",help="Reviewer identity/role, blinding and possible leakage")
    p=sub.add_parser("replay");p.add_argument("--run",required=True);p.add_argument("--mathlib")
    p=sub.add_parser("report");p.add_argument("--run",required=True)
    args=parser.parse_args()
    if args.command=="run":run(args)
    elif args.command=="replay":replay(args)
    else:
        from report import build
        print(json.dumps(build(Path(args.run).resolve()),indent=2))


if __name__=="__main__":
    main()
