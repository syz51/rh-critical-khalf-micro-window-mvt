# Lean 4 Formalization (`lean/`)

End-to-end pure-Mathlib Lean 4 formalization (`leanprover/lean4:v4.36.0`) of every numbered theorem, corollary, proposition, and lemma in [`paper/rh-critical-khalf-micro-window-mvt.pdf`](../paper/rh-critical-khalf-micro-window-mvt.pdf), with zero `sorry` in proof modules and zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).

## Audit Entry Points

1. **[`Headline.lean`](Headline.lean)** — Five-minute referee showcase stating Theorem 1.1, Corollary 1.2, Corollary 1.3, and the supporting engine Proposition 2.1 directly in raw Mathlib primitives (`RiemannHypothesis`, `riemannZeta`, `analyticOrderAt`, `MeasureTheory.integral`, `MeasureTheory.volume`, `Finset.sum`, `finsum` (`∑ᶠ`), `Nat.Coprime`, `ArithmeticFunction.vonMangoldt`, `IsPrimePow`, `Real.log`, `Real.exp`) with zero custom wrappers, plus a concrete instantiation witness exercising all `RiemannHypothesis`-conditional conclusions at explicit parameter values.
2. **[`INDEX.md`](INDEX.md)** — Two-table verification map separating **Table A** (10 distinct new/extended results / 13 comparator-checked declarations) from **Table B** (known literature results formalized from Mathlib for completeness).
3. **[`DEPARTURES.md`](DEPARTURES.md)** — Full statement representation audit confirming `Bucket B = 0` (zero avoidable statement weakenings).
4. **[`VerifyAxioms.lean`](VerifyAxioms.lean)** — Prints transitive axioms for all 13 comparator-checked declarations, all 4 raw-Mathlib showcase declarations, and the 3 Table B known literature results formalized for completeness.

## Four-Shard Comparator Architecture

To keep external specification checking fast and transparent, the 10 distinct new/extended analytic results (13 comparator-checked Lean declarations) are partitioned into four disjoint proof-free specification shards matched definitionally against their proof shards by sandboxed `lake comparator`:

- **Shard 1 (`comparator-rational-mvt.json`, 1 result / 1 declaration):** [`StatementRationalMVT.lean`](StatementRationalMVT.lean) ↔ [`SolutionRationalMVT.lean`](SolutionRationalMVT.lean)
- **Shard 2 (`comparator-localization-seams.json`, 4 results / 4 declarations):** [`StatementLocalizationSeams.lean`](StatementLocalizationSeams.lean) ↔ [`SolutionLocalizationSeams.lean`](SolutionLocalizationSeams.lean)
- **Shard 3 (`comparator-seam-c.json`, 2 results / 3 declarations):** [`StatementSeamC.lean`](StatementSeamC.lean) ↔ [`SolutionSeamC.lean`](SolutionSeamC.lean)
- **Shard 4 (`comparator-main.json`, 3 main results / 5 declarations):** [`StatementMain.lean`](StatementMain.lean) ↔ [`SolutionMain.lean`](SolutionMain.lean)

All 266 transitive library modules live under `MicroWindow/` (116 core proof modules, including known prerequisites formalized for completeness and listed in Table B of [`INDEX.md`](INDEX.md)) together with vendored pure-Mathlib analytic prerequisites (`FormalMath/`, `HardGapBarrier1/`, `OpenAI/`, `Foundations/`). See [`NOTICE`](NOTICE) and [`LICENSE-APACHE`](LICENSE-APACHE) for third-party Apache-2.0 attributions.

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
