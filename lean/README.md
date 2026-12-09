# Lean 4 Formalization (`lean/`)

End-to-end pure-Mathlib Lean 4 formalization (`leanprover/lean4:v4.36.0`) of all theorems, corollaries, propositions, and lemmas in [`paper/rh-critical-khalf-micro-window-mvt.pdf`](../paper/rh-critical-khalf-micro-window-mvt.pdf), with zero `sorry` in proof modules and zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).

## Audit Entry Points

1. **[`Headline.lean`](Headline.lean)** — Five-minute referee showcase stating Theorem 1.1, Theorem 1.2, Corollary 1.3, and Corollary 1.4 directly in raw Mathlib primitives (`RiemannHypothesis`, `riemannZeta`, `MeasureTheory.integral`, `MeasureTheory.volume`, `Finset.sum`, `Nat.Coprime`, `ArithmeticFunction.vonMangoldt`), plus a concrete non-vacuity witness.
2. **[`INDEX.md`](INDEX.md)** — Complete 1-to-1 map from every printed PDF result to all 28 comparator-checked theorems and all 4 raw-Mathlib headline theorems.
3. **[`DEPARTURES.md`](DEPARTURES.md)** — Full statement representation audit confirming `Bucket B = 0` (zero avoidable statement weakenings).
4. **[`VerifyAxioms.lean`](VerifyAxioms.lean)** — Prints transitive axioms for all 28 comparator-checked theorems and all 4 headline theorems.

## Four-Shard Comparator Architecture

To keep external specification checking fast and transparent, the 28 main declarations are partitioned into four disjoint proof-free specification shards matched definitionally against their proof shards by sandboxed `lake comparator`:

- **Shard 1 (`comparator-rational-mvt.json`, 6 theorems):** [`StatementRationalMVT.lean`](StatementRationalMVT.lean) ↔ [`SolutionRationalMVT.lean`](SolutionRationalMVT.lean)
- **Shard 2 (`comparator-localization-seams.json`, 7 theorems):** [`StatementLocalizationSeams.lean`](StatementLocalizationSeams.lean) ↔ [`SolutionLocalizationSeams.lean`](SolutionLocalizationSeams.lean)
- **Shard 3 (`comparator-seam-c.json`, 6 theorems):** [`StatementSeamC.lean`](StatementSeamC.lean) ↔ [`SolutionSeamC.lean`](SolutionSeamC.lean)
- **Shard 4 (`comparator-main.json`, 9 theorems):** [`StatementMain.lean`](StatementMain.lean) ↔ [`SolutionMain.lean`](SolutionMain.lean)

All 266 transitive library modules live under `MicroWindow/` (116 core proof modules) together with vendored pure-Mathlib analytic prerequisites (`FormalMath/`, `HardGapBarrier1/`, `OpenAI/`, `Foundations/`). See [`NOTICE`](NOTICE) and [`LICENSE-APACHE`](LICENSE-APACHE) for third-party Apache-2.0 attributions.

## Local Verification

```bash
cd lean
lake exe cache get
lake build --wfail Solution Headline VerifyAxioms
lake env lean VerifyAxioms.lean
```

In continuous integration ([`.github/workflows/verify.yml`](../.github/workflows/verify.yml)), every shard and `Headline` is independently checked across five Lean 4 kernels in three programming languages:

1. **C++ official kernel:** `lake build --wfail`, `lake env leanchecker`, `lake env leanchecker-paranoid`, and `bwrap`-sandboxed `lake comparator`
2. **Rust external checker:** `nanoda_bin`
3. **Aeneas-verified Rust checker:** `con-ron --verified`
4. **Lean FRO verified checker:** `con-leche --verified`
5. **Pure-Lean kernel:** `lean4lean --fresh`
