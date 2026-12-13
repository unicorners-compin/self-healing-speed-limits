# Fundamental Speed Limits of Network Self-Healing: Topology, Pair Influence, and Repair Power

[![Lean 4 Verified](https://img.shields.io/badge/Lean%204-63%20theorems%20%7C%200%20sorry-blue)](lean4/)
[![ns-3.47 Validated](https://img.shields.io/badge/ns--3.47-440%20runs%20%7C%200%20violations-brightgreen)](ns3_validation/)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Official research artifact accompanying the IEEE/ACM Transactions on Networking submission:

> **Zhiyuan Ren**, *"Fundamental Speed Limits of Network Self-Healing: Topology, Pair Influence, and Repair Power,"* State Key Laboratory of Integrated Services Networks, Xidian University, 2026.

## What Is Included

| Directory | Contents | Highlights |
|---|---|---|
| [`lean4/`](lean4/) | Complete Lean 4 / Mathlib 4 formalization (`9,238` core LOC, 8 modules + 2 axiom audit drivers) | **All 36 manuscript results (63 top-level theorems)** verified with **0 `sorry`** and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| [`benchmarks/`](benchmarks/) | Pure-graph lower-bound benchmarks, 138 multi-failure ensembles, large-scale zero-LP certification (`n <= 200`, `\|F\| <= 40`), and 300-graph adversarial fuzzer | **0 / 356 soundness or dominance violations**; `96.9%–100%` tightness on canonical backbones; exact `N_w^* = 22` on BA-120 (`0.73 s`) and `25 <= N_w^* <= 26` on BA-200 (`4.33 s`) without LP solves |
| [`ns3_validation/`](ns3_validation/) | Standalone `ns-3.47` packet-level live-traffic simulation (`self_healing_ns3_val.cc`) + multi-worker verification runner | **440 independent runs** (`5` seeds × `4` loads × `11` steps × `2` backbones), **80,740 per-pair envelope checks**, **0 violations**, exact light/medium match, and `7+1` / `5+4` heavy-load topology–congestion splits |
| [`figures/`](figures/) | Publication-grade Matplotlib vector figure generator (`make_ton_figures.py`) | Out-of-the-box reproduction of paper figures `fig3`–`fig6` (PDF + 300-DPI PNG) |

---

## Quick Start & Reproduction

### 1. Machine-Verify All 63 Lean 4 Theorems

Requires [elan / Lean 4](https://github.com/leanprover/elan) matching `lean4/lean-toolchain`.

```bash
cd lean4
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build
lake env lean AxiomAudit.lean
lake env lean TighterAxiomAudit.lean
```

Every audited theorem prints strictly `[propext, Classical.choice, Quot.sound]` with zero `sorryAx` and zero custom axioms. See [`lean4/AUDIT_REPORT.md`](lean4/AUDIT_REPORT.md) for the full theorem-by-theorem mapping.

### 2. Reproduce Pure-Graph Benchmarks & 300-Graph Fuzzer

Requires Python 3.10+ with `numpy`, `scipy`, and `networkx`.

```bash
python3 benchmarks/benchmark.py
python3 benchmarks/compute_paper_tables.py
```

Full recorded outputs across all 356 instances are documented in [`benchmarks/benchmark_results.md`](benchmarks/benchmark_results.md).

### 3. Reproduce Packet-Level Live-Traffic Validation in `ns-3.47`

Requires an unmodified build of [ns-3.47](https://www.nsnam.org/) (set `NS3_DIR` if not located at `~/ns-3.47`):

```bash
cp ns3_validation/self_healing_ns3_val.cc "$NS3_DIR/scratch/"
(cd "$NS3_DIR" && ./ns3 build self_healing_ns3_val)
NS3_DIR="$NS3_DIR" python3 ns3_validation/run_ns3_validation.py
```

All 440 independent simulation runs and 80,740 per-pair envelope checks finish in ~64 s on 8 CPU cores and write `ns3_validation/ns3_results.json`. Summary metrics and provenance are recorded in [`ns3_validation/ns3_results_summary.md`](ns3_validation/ns3_results_summary.md).

### 4. Regenerate Publication Figures (Out of the Box)

Requires `matplotlib` and `numpy` (uses the included lightweight `ns3_validation/ns3_trajectories_summary.json` automatically if full `ns3_results.json` is not present):

```bash
python3 figures/make_ton_figures.py
```

Outputs vector PDFs and 300-DPI PNGs into `figures/out/`.

---

## Citation

If you use this theory, Lean 4 formalization, or benchmark suite, please cite [`CITATION.bib`](CITATION.bib).

## License

Released under the [MIT License](LICENSE).
