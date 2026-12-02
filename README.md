# MathKG recovery pilot

Open **beq-mathkg-pilot.html** in a browser. The page includes the sample, verdicts, diagnostics, Lean inputs, and typeset mathematics in one file. Start with **V0013** to compare an explicit common witness with nonemptiness of an intersection. Open **Baseline** and either input log to see the execution boundary.

## What happened

The frozen sample contains 10 faithful and 10 incorrect ProofNetVerif judgments. All 40 input processes failed to launch Lean. The released BEq+ example also failed during Python dependency import. No pair reached an implication check, ordinary lookup, graph lookup, or proof replay. No incorrect translations were tested by a checker. Recovery and false acceptance are both **unmeasured**. The BEq+ research question remains open.

The page labels the fallback **BEq+-style proxy**. Its two fixed tactics use a local hypothesis with the entire quantified source proposition. The released implementation additionally searches with tactics including `exact?` and `convert` and introduces a temporary source theorem. The runner stores no reference or candidate as a global theorem. A positive verdict needs both implications, a clean axiom audit, and a fresh replay of each direction for any new acceptance. Each newly successful graph step also gets an otherwise identical trial with the selected lemma withheld.

## Sample and provenance

| Input | Revision or observation |
|---|---|
| ProofNetVerif | First 100 displayed rows of `valid`, zero-indexed. The dataset file page showed `91183e5b12d64374827bf2782db629b5b0f8f319`. The viewer flattens whitespace. The snapshot retains complete Lean signatures for eligible rows and exclusion reasons for unsuitable rows. The original Parquet bytes were unavailable. [Dataset](https://huggingface.co/datasets/PAug/ProofNetVerif) |
| BEq+ | Consulted the authors’ example on `main`. Its offline transcription hash and failed invocation are in `inputs/sources.json`. No checker revision produced a verdict. [Paper](https://aclanthology.org/2025.emnlp-main.907/) · [Implementation](https://github.com/augustepoiroux/LeanInteract/blob/main/examples/beq_plus.py) |
| Lean and Mathlib | Actual versions used for proof checking are unavailable. The reproduction target is Lean 4.8.0 and Mathlib tag `v4.8.0`, commit `b5eba595428809e96f3ed113bc7ba776c5f801ac`. Shell downloads failed DNS resolution and automatic approval rejected the Lean download because network escalation is disabled. [Mathlib release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.8.0) |
| MathKG | The supplied JSON and vault explorer contain a 364-node declaration catalog. The explorer’s embedded edge payload is null. Its loader expects 9,434 released edges. No released edge bytes or graph revision were available in this run. The reproduction target is the authors’ `v1.0` release. [Release repository](https://github.com/sarehnabi/mathagent) |

Within each label, selection followed displayed row order and retained one complete single-theorem prediction per exercise. The protocol and manifest were frozen before comparisons. Infrastructure failure reserved the 20 structurally eligible rows and left their elaboration unverified. The manifest SHA-256 is `a5f1bc8531f624ace8958d28c759f23c2189d0d6ec1174b13558cde2590a5b51`. The 80 other row IDs and reasons are in `raw/selection.json`. Gold labels come from the benchmark. Explanatory case notes are pilot annotations. The primes example falls outside this sampling frame. Three related catalog entries are documented in `inputs/sources.json`; their edge coverage is unknown.

## Reproduce the saved report

Run from this directory with Python 3. The report audit checks the sample lock, row identity, binders, evidence hashes, direction outcomes, attribution evidence for new graph acceptances, and summary consistency.

```sh
shasum -a 256 -c manifest.sha256
python3 -B pilot.py report --run .
python3 -B pilot.py replay --run .
open beq-mathkg-pilot.html
```

To repeat this environment’s preflight with the frozen IDs, use a new output directory.

```sh
pilot_run=$(mktemp -d)
python3 -B pilot.py run --out "$pilot_run" --fixed manifest.json
```

## Run the proxy on a provisioned machine

With Git, Python 3, Elan, and network access, keep the dependencies outside this directory. The runner records the installed Lean version, checked-out Mathlib revision, graph revision, and file hashes in the new run.

```sh
pilot_deps=$(mktemp -d)
pilot_run=$(mktemp -d)
elan toolchain install leanprover/lean4:v4.8.0
git clone --depth 1 --branch v4.8.0 https://github.com/leanprover-community/mathlib4.git "$pilot_deps/mathlib4"
(cd "$pilot_deps/mathlib4" && lake exe cache get)
git clone --depth 1 --branch v1.0 https://github.com/sarehnabi/mathagent.git "$pilot_deps/mathagent"
pilot_graph="$pilot_deps/mathagent/outputs/experiments/exp_04302026_0611_mathlib_fundamentals_verified_364n/mathkg_clean.json"
python3 -B pilot.py run --out "$pilot_run" --fixed manifest.json \
  --mathlib "$pilot_deps/mathlib4" --graph "$pilot_graph" --interactive \
  --disclosure "One reviewer sees the statements and baseline diagnostics in separate passes. The reviewer may remember an earlier query."
python3 -B pilot.py replay --run "$pilot_run" --mathlib "$pilot_deps/mathlib4"
open "$pilot_run/beq-mathkg-pilot.html"
```

The fixed-ID command retains any input errors on these 20 examples. Omitting `--fixed manifest.json` creates a separately identified sample from the same frame, using independent input checks before freezing. Each eligible pair receives a label-hidden packet in each arm. The ordinary pass records one query, its ordered matches, and up to three choices. The graph pass records one seed and up to eight one-hop neighbors with stored directions. Both passes allow two templates per selected lemma and open direction, with 60 seconds and 200,000 heartbeats per Lean invocation. A reviewer should state their actual blinding conditions in `--disclosure`. For a deterministic rerun of a completed review, pass `--decisions "$pilot_run/raw/decisions.json"` in place of `--interactive` and choose a fresh output directory.

## Evidence and interface checks

- `manifest.json`, `manifest.sha256`, `raw/freeze.json` and `inputs/protocol.json` bind the selection and procedure.
- `raw/preflight.json` and `raw/pairs/<ID>.json` contain process status, output, direction records, and lookup decisions. `evidence/<ID>/` contains the exact Lean submitted. Successful augmented runs also save direction replays and graph ablations there.
- `raw/environment.json` and `inputs/sources.json` distinguish the attempted setup from the actual proof environment. `summary.json` and the HTML are generated from verified row records. Empty denominators display as N/A.
- `raw/verification.json` records the independent count audit, replay count, and desktop and narrow-screen checks. On macOS with command-line developer tools, repeat the local WebKit checks with the commands below.

```sh
pilot_qa=$(mktemp -d)
clang -fobjc-arc -Wno-deprecated-declarations -framework Cocoa -framework WebKit \
  qa/local-webkit.m -o "$pilot_qa/check"
"$pilot_qa/check" "$PWD/beq-mathkg-pilot.html" "$PWD/qa/check.js" 1400
"$pilot_qa/check" "$PWD/beq-mathkg-pilot.html" "$PWD/qa/check.js" 390
```
