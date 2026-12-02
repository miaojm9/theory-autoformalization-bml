"""Audit the frozen run, compute denominators, and assemble the offline explorer."""
import json
import hashlib
import re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree

from pilot import (DIRECTIONS, HERE, INPUT, aggregate, audited_axioms, candidates,
                   digest, eligible, header, parse_signature, read, theorem, write)

MEASURED = {"accepted", "unresolved"}
REVIEWED = {"candidates", "no_match", "no_seed", "no_useful_edge"}


def require(condition, message):
    if not condition:
        raise ValueError("Pilot audit: " + message)


def walk(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from walk(item)
    elif isinstance(value, list):
        for item in value:
            yield from walk(item)


def evidence(directory, result):
    rel = Path(result["file"])
    require(not rel.is_absolute() and ".." not in rel.parts and rel.parts[0] == "evidence", str(rel))
    path = directory / rel
    require(path.is_file() and digest(path) == result["sha256"], "changed source " + str(rel))
    source = path.read_text()
    require(not re.search(r"\b(sorry|admit|axiom|implemented_by|extern|unsafe)\b", source),
            "unchecked construct in " + str(rel))
    if result["status"] == "proved":
        diagnostics = result["stdout"] + "\n" + result["stderr"]
        require(result["exit"] == 0 and result.get("axioms") is not None
                and audited_axioms(diagnostics) == result["axioms"], "invalid axiom audit " + str(rel))
    return source


def verify(directory):
    manifest = read(directory / "manifest.json")
    pairs = manifest["pairs"]
    ids = [p["id"] for p in pairs]
    env = read(directory / "raw/environment.json")
    lock = read(directory / "raw/freeze.json")
    checks = read(directory / "raw/preflight.json")
    require(len(ids) == len(set(ids)) == 20, "expected 20 unique IDs")
    require(Counter(p["gold"] for p in pairs) == {"faithful": 10, "incorrect": 10}, "label strata")
    frame = {p["row"]: p for p in candidates()}
    for p in pairs:
        require(p == dict(frame[p["row"]], id=f"V{p['row']:04d}"), "source row " + p["id"])
    require(env["runner_sha256"] == digest(HERE / "pilot.py"), "runner revision")
    require(env["protocol_sha256"] == manifest["protocol_sha256"] == digest(INPUT / "protocol.json"), "protocol")
    require(manifest["source_frame_sha256"] == digest(INPUT / "validation-preview.jsonl"), "selection frame")
    require(env["catalog_sha256"] == digest(INPUT / "catalog.json"), "catalog")
    hashed = digest(directory / "manifest.json")
    require(hashed == lock["manifest_sha256"] == env["manifest_sha256"]
            == (directory / "manifest.sha256").read_text().split()[0], "manifest lock")
    require(lock["before_comparisons"] and lock["timestamp"] <= env["started_after_freeze"]
            <= env["finished_at"], "freeze order")
    records = {f.stem: read(f) for f in (directory / "raw/pairs").glob("*.json")}
    require(set(records) == set(ids), "raw record IDs")
    for obj in (checks, env["import_smoke"]):
        for entry in walk(obj):
            if "file" in entry:
                evidence(directory, entry)
    require(manifest["all_inputs_elaborated"] ==
            all(checks[i][s]["status"] == "elaborated" for i in ids for s in ("R", "C")), "input coverage")
    for pair in pairs:
        i = pair["id"]
        r = records[i]
        require(r["id"] == i and r["manifest_sha256"] == hashed and r["preflight"] == checks[i], i)
        for side, check in checks[i].items():
            if check.get("file"):
                expected = header(pair) + "example (_input : ((" + parse_signature(pair[side]) + ") : Prop)) : True := True.intro\n"
                require((directory / check["file"]).read_text() == expected, "input binders " + i + side)
        for entry in walk(r):
            if "file" in entry:
                evidence(directory, entry)
        for arm in ("A", "B", "C"):
            v = r[arm]
            dirs = v["directions"]
            require(set(dirs) == set(DIRECTIONS), "direction set " + i)
            expected = aggregate(dirs)
            replays = v.get("replay", {})
            if any(x["status"] != "proved" for x in replays.values()):
                expected = "evidence_error"
            require(v["status"] == expected, "verdict " + i + arm)
            if arm != "A":
                trace = v["lookup"]
                ordered = trace["shortlist"]
                require(len(ordered) <= 3 and len(set(ordered)) == len(ordered), "lemma cap " + i)
                require(eligible(r) or not ordered, "ineligible lookup " + i)
                if arm == "B" and ordered:
                    require(all(n in trace["ordered_hits"] for n in ordered), "ordinary search origin " + i)
                if arm == "C":
                    around = trace["neighborhood"]
                    require(len(around) <= 8 and (not around or env["graph_sha256"]), "graph provenance " + i)
                    require(all(n in [e["node"]["lean4_mathlib_name"] for e in around if e["available_theorem"]]
                                for n in ordered), "graph lemma origin " + i)
                    for e in around:
                        require(e["reached"] == e["node"]["id"] and
                                ((e["source"], e["target"]) if e["traversal"] == "forward"
                                 else (e["target"], e["source"])) == (trace["seed"], e["reached"]),
                                "edge endpoints " + i)
            for d, check in dirs.items():
                attempts = check["attempts"]
                if arm != "A":
                    require(len(attempts) <= 2 * len(ordered), "trial budget " + i)
                for trial in attempts:
                    require((directory / trial["file"]).read_text() == theorem(pair, d, trial["body"]),
                            "direction or binders " + i)
                    if arm != "A":
                        require(trial["lemma"] in ordered, "unlisted trial " + i)
                if check["status"] != "proved":
                    continue
                require(all(c["status"] == "elaborated" for c in checks[i].values()), "unchecked input " + i)
                if check.get("carried_from") == "A":
                    require(arm != "A" and r["A"]["directions"][d]["status"] == "proved", "carry " + i)
                    baseline = r["A"]["directions"][d]
                    winner = baseline["attempts"][baseline["winner"]]
                else:
                    winner = attempts[check["winner"]]
                    require(winner["status"] == "proved", "winning attempt " + i)
                if arm == "A" or r["A"]["status"] == "accepted" or v["status"] != "accepted":
                    continue
                replay = replays.get(d, {})
                require(replay.get("status") == "proved" and replay["sha256"] == winner["sha256"],
                        "fresh winning proof replay " + i)
                if arm == "C" and winner["lemma"]:
                    removed = v.get("withheld", {}).get(d, {})
                    require(removed.get("removed") == winner["lemma"], "withheld lemma " + i)
                    body = winner["body"].replace("[" + winner["lemma"] + "]", "[]", 1)
                    require((directory / removed["file"]).read_text() == theorem(pair, d, body), "ablation " + i)
            if arm != "A" and r["A"]["status"] == "accepted":
                require(v["status"] == "accepted" and v["lookup"]["status"] == "carried", "baseline carry " + i)
    return pairs, records, env


def metric(population, arm):
    measured = [r for r in population if r[arm]["status"] in MEASURED]
    return {"accepted": sum(r[arm]["status"] == "accepted" for r in measured),
            "tested": len(measured), "eligible": len(population)}


def summarize(pairs, records):
    groups = {g: [records[p["id"]] for p in pairs if p["gold"] == g] for g in ("faithful", "incorrect")}
    summary = {"pairs": len(pairs), "inputs_elaborated": sum(all(x["status"] == "elaborated" for x in r["preflight"].values())
                                                              for r in records.values())}
    for g, group in groups.items():
        misses = [r for r in group if r["A"]["status"] == "unresolved"]
        summary[g] = {"count": len(group), "all": {arm: metric(group, arm) for arm in "ABC"},
                      "baseline_misses": len(misses), "additional": {arm: metric(misses, arm) for arm in "BC"}}
    misses = [r for r in groups["faithful"] if r["A"]["status"] == "unresolved"]
    overlap = {k: [] for k in ("graph_only", "ordinary_only", "both", "neither", "unmeasured")}
    for r in misses:
        b, c = (r[arm]["status"] for arm in "BC")
        key = ("unmeasured" if b not in MEASURED or c not in MEASURED else
               "both" if b == c == "accepted" else "graph_only" if c == "accepted"
               else "ordinary_only" if b == "accepted" else "neither")
        overlap[key].append(r["id"])
    summary["overlap"] = overlap
    open_rows = [r for r in records.values() if r["A"]["status"] == "unresolved"]
    reviewed = [r for r in open_rows if r["C"]["lookup"]["status"] in REVIEWED]
    summary["graph"] = {"eligible": len(open_rows), "reviewed": len(reviewed),
                        "seed": sum(bool(r["C"]["lookup"].get("seed")) for r in reviewed),
                        "candidates": sum(bool(r["C"]["lookup"]["shortlist"]) for r in reviewed),
                        "tested": sum(r["C"]["status"] in MEASURED for r in open_rows),
                        "recovered": sum(r["C"]["status"] == "accepted" for r in open_rows)}
    for label, group in groups.items():
        timed = [r for r in group if r["A"]["status"] == "timeout"]
        summary[label]["from_timeouts"] = {arm: metric(timed, arm) for arm in "BC"}
    summary["stage_counts"] = {arm: dict(Counter(r[arm]["status"] for r in records.values())) for arm in "ABC"}
    return summary


def opening(s, env):
    faith, wrong = s["faithful"], s["incorrect"]
    good = faith["additional"]["C"]
    bad = wrong["additional"]["C"]
    if not sum(g["all"]["A"]["tested"] for g in (faith, wrong)):
        if env["lean_version"]["status"] == "unavailable" and not s["inputs_elaborated"]:
            return (f"The BEq+-style proxy could not start Lean for any of the {s['pairs']} selected pairs, "
                    "so MathKG recoveries and new acceptances of incorrect translations are both unmeasured.")
        return (f"BEq+-style proxy verdicts are unavailable for all {s['pairs']} pairs, so MathKG recovery and new "
                "acceptance of incorrect translations are both unmeasured.")
    def phrase(m, good):
        if not m["eligible"]:
            return "there were no confirmed " + ("correct" if good else "incorrect") + " baseline misses to test"
        if not m["tested"]:
            return "recovery of correct translations was unmeasured" if good else "new incorrect acceptances were unmeasured"
        text = (f"MathKG recovered {m['accepted']} of {m['tested']} tested correct baseline misses" if good else
                f"it newly accepted {m['accepted']} of {m['tested']} tested incorrect baseline misses")
        if m["tested"] != m["eligible"]:
            text += f" ({m['eligible']} eligible)"
        return text
    first = phrase(good, True)
    return "Under the BEq+-style proxy, " + first + ", and " + phrase(bad, False) + "."


def statement_display(text, cache):
    html = cache.get(hashlib.sha256(text.encode()).hexdigest())
    if not html:
        return None
    safe_tags = {"div", "p", "math", "semantics", "mi", "mn", "mo", "mrow", "msub", "msup",
                 "msubsup", "mfrac", "mtext", "annotation"}
    safe_attributes = {"display", "form", "stretchy", "encoding", "mathvariant"}
    for el in ElementTree.fromstring("<div>" + html + "</div>").iter():
        require(el.tag.split("}")[-1] in safe_tags and set(el.attrib) <= safe_attributes,
                "invalid markup in the offline math display")
    return html


def build(directory):
    pairs, records, env = verify(directory)
    summary = summarize(pairs, records)
    write(directory / "summary.json", summary)
    notes = read(INPUT / "case-notes.json")
    display = read(INPUT / "statement-display.json")
    cases = []
    smoke = env["import_smoke"]["file"]
    files = {smoke: (directory / smoke).read_text()}
    for pair in pairs:
        r = records[pair["id"]]
        for entry in walk(r):
            if "file" in entry:
                files[entry["file"]] = (directory / entry["file"]).read_text()
        title, rationale = notes.get(pair["id"], [pair["exercise"].split("|")[-1],
            "ProofNetVerif supplies the Boolean judgment. The viewer provides no annotator rationale for this row."])
        cases.append(dict(pair, title=title, rationale=rationale, record=r,
                          english_display=statement_display(pair["english"], display)))
    payload = {"cases": cases, "summary": summary, "opening": opening(summary, env), "environment": env,
               "sources": read(INPUT / "sources.json"), "protocol": read(INPUT / "protocol.json"),
               "files": files, "freeze": read(directory / "raw/freeze.json")}
    encoded = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (HERE / "explorer.template.html").read_text()
    require(template.count("__PILOT_RECORDS__") == 1, "template placeholder")
    page = template.replace("__PILOT_RECORDS__", encoded)
    output = directory / "beq-mathkg-pilot.html"
    output.write_text(page)
    match = re.search(r'<script id="records" type="application/json">(.*?)</script>', output.read_text(), re.S)
    loaded = json.loads(match.group(1))
    require(loaded == payload and summarize(loaded["cases"], {c["id"]: c["record"] for c in loaded["cases"]})
            == read(directory / "summary.json"), "embedded report and raw rows disagree")
    return summary
