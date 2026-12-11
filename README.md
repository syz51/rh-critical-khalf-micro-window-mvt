# Critical $k = 1/2$ Negative Moments and Endpoint Large Deviations of $\zeta(s)$ Down to the Zero-Spacing Scale Under the Riemann Hypothesis

[![Verify (5 Kernels · 3 Languages)](https://github.com/syz51/rh-critical-khalf-micro-window-mvt/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/rh-critical-khalf-micro-window-mvt/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990953.svg)](https://doi.org/10.5281/zenodo.24990953) [![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--09--000044-2ea44f.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000044&version=1) [![License: MIT / CC-BY-4.0 / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0%20%2F%20Apache--2.0-blue.svg)](LICENSE)

**Preprint PDF:** [`paper/rh-critical-khalf-micro-window-mvt.pdf`](paper/rh-critical-khalf-micro-window-mvt.pdf) (23 pages) · **Zenodo Preprint:** [`10.5281/zenodo.24990953`](https://doi.org/10.5281/zenodo.24990953) · **Palomar Registry:** [`PALOMAR-2026-12-09-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000044&version=1) ([`syz51/rh-critical-khalf-micro-window-mvt-palomar`](https://github.com/syz51/rh-critical-khalf-micro-window-mvt-palomar)) · **Author:** Yizhe Sun ([ORCID 0009-0005-6505-5461](https://orcid.org/0009-0005-6505-5461))

---

## Main Results

Assuming the **Riemann Hypothesis (RH) alone**—with no zero-spacing or simplicity hypotheses—this paper establishes the sharp upper bound for the critical $k = 1/2$ continuous negative moment of $\zeta(1/2 + \delta + it)$ (matching Gonek's RH lower bound) and the corresponding multiplicity-weighted discrete horizontal bound across the entire shift range $c / \log T \le \delta \le 1/2$ for every fixed constant $c > 0$, closes the open critical endpoint $\kappa = 1/2$ of the Bui–Florea–Heycock (2026) Gaussian large-deviation upper bound, and deduces the full subcritical $0 < k < 1/2$ discrete horizontal negative-moment suite.

1. **RH-Only Critical $k = 1/2$ Negative Moments Down to $\delta \ge c / \log T$ (Theorem 1.1):** For every $c > 0$, there exist $C_1(c) > 0$ and $T_1(c) \ge 100$ such that uniformly for all $T \ge T_1(c)$ and all $c / \log T \le \delta \le 1/2$:
   - Continuous moment: $(1/T)\int_T^{2T} \vert\zeta(1/2 + \delta + it)\vert^{-1}\,dt \le C_1\,\delta^{-1/4}$ (matching Gonek's RH lower bound).
   - Discrete horizontal moment (multiplicity-weighted, no spacing/simplicity hypotheses): $\sum_{T < \gamma \le 2T} m(\rho)\vert\zeta(1/2 + \delta + i\gamma)\vert^{-1} \le C_1\,T (\log T)\,\delta^{-1/4}$ (immediately giving $`J_{-1/2}^{\mathrm{hor}}(T; \delta) = \delta \mathcal{M}_{-1/2}^{\mathrm{hor}}(T; \delta) \le C_1 T(\log T)\delta^{3/4}`$).
2. **Closed Endpoint $\kappa = 1/2$ Gaussian Large Deviations (Corollary 1.2):** For every $c > 0$, there exists $T_2(c) \ge 100$ (**strictly independent of $\kappa_0$**) such that for every $\kappa_0 \in (0, 1/2)$, uniformly for $T \ge T_2(c)$, $c/\log T \le \delta \le 1/2$, and $\kappa_0 L_\delta \le V \le \frac{1}{2} L_\delta$ (where $`L_\delta = \log(1/\delta)`$), both the continuous Lebesgue frequency and the discrete RH zero frequency of $`\{-\log\vert\zeta(1/2 + \delta + it)\vert > V\}`$ are bounded by $C_2(c, \kappa_0)\,L_\delta^{-1/2}\exp(-V^2 / L_\delta)$.
3. **Subcritical $0 < k < 1/2$ Discrete Horizontal Moments (Corollary 1.3):** For every $c > 0$, there exists $T_3(c) \ge 100$ (**strictly independent of $k$**) such that for every $k \in (0, 1/2)$, uniformly for $T \ge T_3(c)$ and $c/\log T \le \delta \le 1/2$, the multiplicity-weighted discrete horizontal moment (with no spacing or simplicity hypotheses) satisfies $`\sum_{T < \gamma \le 2T} m(\rho)\vert\zeta(1/2 + \delta + i\gamma)\vert^{-2k} \le C_3(c, k)\,T (\log T)\,\delta^{-k^2}`$ (immediately giving $`J_{-k}^{\mathrm{hor}}(T; \delta) \le C_3(c, k)\,T (\log T)\,\delta^{2k - k^2}`$, scaling as $`T (\log T)^{(k - 1)^2}`$ at $\delta = c / \log T$). The same three-region deduction recovers Bui–Florea–Heycock (2026, Theorem 1.1) for the continuous moment $I_{-k}(\delta, T) \ll_{c,k} \delta^{-k^2}$ with $T_3(c)$ independent of $k$. Combined with our companion preprint ([`10.5281/zenodo.24996920`](https://doi.org/10.5281/zenodo.24996920), $k > 1/2$), this completes the global RH-only discrete horizontal negative-moment suite for all $k > 0$.

The proof extends the RH Landau–Gonek mean value theorem of Gonek (1993) and Bui–Florea–Milinovich (2024, Theorem 3.1) to reduced rational Dirichlet polynomials (**Proposition 2.1**, error $`O(X_1 X_2^{3/2} (\log(2 X_1 X_2 T))^{5/2} \mathcal{E}_2)`$) and combines it with a midpoint Bernstein-derivative localized moment-tilt method (Section 3) and a fixed-cutoff holomorphic Taylor tilt (Section 4).

Every numbered theorem, corollary, proposition, and lemma is formally verified end-to-end in Lean 4 (`v4.36.0`) directly from Mathlib with zero `sorry` in proof modules, zero custom axioms, and `Bucket B = 0`, independently checked across **five Lean 4 kernels in three programming languages** (`leanchecker`/`leanchecker-paranoid`/`lake comparator`, `nanoda_bin`, `con-ron --verified`, `con-leche --verified`, and `lean4lean --fresh`).

*Note on concurrent independent work:* Luo, Zhang, Qu, Song, and collaborators ([`Visio-Vanitas/neg-moments-grh`](https://github.com/Visio-Vanitas/neg-moments-grh), December 2026) concurrently and independently proved and Lean-formalized the continuous critical-endpoint estimate $`I_{-1/2}(\delta, T) \asymp_c \delta^{-1/4}`$ via a halving-schedule stopping tree; our rational-frequency localization proof is independent, and the discrete horizontal zero moments in Theorem 1.1(2) and Corollary 1.3, Corollary 1.2, and Proposition 2.1 are unique to this paper.

## Repository Layout

| Path | Description |
|---|---|
| [`paper/rh-critical-khalf-micro-window-mvt.pdf`](paper/rh-critical-khalf-micro-window-mvt.pdf) | Compiled 23-page manuscript (`paper/rh-critical-khalf-micro-window-mvt.tex`, `paper/references.bib`) |
| [`lean/Headline.lean`](lean/Headline.lean) | Five-minute referee showcase: Theorem 1.1, Corollaries 1.2–1.3, and Proposition 2.1 in raw Mathlib primitives + concrete instantiation witness |
| [`lean/INDEX.md`](lean/INDEX.md) | Two-table map separating the 10 distinct new/extended results (13 comparator declarations) from known literature prerequisites formalized for completeness |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Full statement representation audit (`Bucket B = 0`) |
| [`lean/README.md`](lean/README.md) | Four-shard comparator layout, local build steps, and 5-kernel verification details |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | Independent 65- and 95-digit FLINT/Arb numerical benchmark suite (Table 2) |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source verification ledger for all 19 bibliography entries |
| [`LICENSE`](LICENSE) / [`lean/NOTICE`](lean/NOTICE) | Dual licensing (MIT code, CC-BY-4.0 paper/docs, Apache-2.0 Lean formalization & upstream credits) |

## Quick Verification

```bash
# Independent 65- and 95-digit FLINT/Arb numerical benchmarks (< 1 s)
cd scripts && uv run python verify_flint.py

# Lean 4 formal verification (see lean/README.md for full 5-kernel suite)
cd ../lean && lake exe cache get && lake build --wfail Solution Headline VerifyAxioms
```

## License

Scripts and verification tooling are licensed under [MIT](LICENSE) (reflected by the single-SPDX `MIT` field in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json)), the manuscript under `paper/` under [CC-BY-4.0](LICENSE), and all Lean 4 formalization files under `lean/` (including vendored prerequisites) under [Apache-2.0](lean/LICENSE-APACHE); see [`LICENSE`](LICENSE) and [`lean/NOTICE`](lean/NOTICE).

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in [`lean/MicroWindow/SeamC/CoreDefs.lean`](lean/MicroWindow/SeamC/CoreDefs.lean), the four `Statement*.lean` files in [`lean/`](lean/README.md), and [`lean/Headline.lean`](lean/Headline.lean).
