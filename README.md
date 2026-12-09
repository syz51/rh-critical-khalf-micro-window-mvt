# Critical $k = 1/2$ Negative Moments and Endpoint Large Deviations of $\zeta(s)$ Down to the Zero-Spacing Scale Under the Riemann Hypothesis

[![Verify (5 Kernels · 3 Languages)](https://github.com/syz51/rh-critical-khalf-micro-window-mvt/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/rh-critical-khalf-micro-window-mvt/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990953.svg)](https://doi.org/10.5281/zenodo.24990953) [![License: MIT / CC-BY-4.0 / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0%20%2F%20Apache--2.0-blue.svg)](LICENSE)

**Preprint PDF:** [`paper/rh-critical-khalf-micro-window-mvt.pdf`](paper/rh-critical-khalf-micro-window-mvt.pdf) (25 pages) · **Zenodo Preprint:** [`10.5281/zenodo.24990953`](https://doi.org/10.5281/zenodo.24990953) · **Author:** Yizhe Sun ([ORCID 0009-0005-6505-5461](https://orcid.org/0009-0005-6505-5461))

---

## Main Results

Assuming the **Riemann Hypothesis (RH) alone**—with no zero-spacing or simplicity hypotheses—this paper establishes sharp upper bounds for the critical $k = 1/2$ continuous and discrete horizontal negative moments of $\zeta(1/2 + \delta + it)$ across the entire shift range $c / \log T \le \delta \le 1/2$ for every fixed constant $c > 0$, closes the open critical endpoint $\kappa = 1/2$ of the Bui–Florea–Heycock (2026) Gaussian large-deviation upper bound, and proves standalone mean value theorems for rational Dirichlet polynomials.

1. **Rational Montgomery–Vaughan & RH Rational Landau–Gonek MVTs (Theorem 1.1):** For any reduced rational Dirichlet polynomial $H(t) = \sum c_{m/n} (m/n)^{-it}$ supported on $1 \le m \le X_1$, $1 \le n \le X_2$, $\gcd(m, n) = 1$, with diagonal energy $`\mathcal{E}_2 = \sum \vert c_{m/n}\vert^2`$:
   - *Unconditional continuous MVT:* $(1/T)\int_T^{2T} \vert H(t)\vert^2\,dt$ equals $`\mathcal{E}_2`$ up to an explicit error at most $`26\,(X_1 X_2 / T)\,\mathcal{E}_2`$.
   - *Steinhaus isometry:* $`\mathbb{E}_r[\vert\widehat{H}\vert^2] = \mathcal{E}_2`$.
   - *RH discrete zero MVT:* Summing $m(\rho)\vert H(\gamma)\vert^2$ over nontrivial zeros $\rho = 1/2 + i\gamma$ in $(T, 2T]$ equals $`N(T, 2T)\,\mathcal{E}_2 - (T/\pi)\,\mathrm{Shift}`$ up to $`O\bigl(X_1 X_2^{3/2} (\log(2 X_1 X_2 T))^{5/2} \mathcal{E}_2\bigr)`$.
2. **RH-Only Critical $k = 1/2$ Negative Moments Down to $\delta \ge c / \log T$ (Theorem 1.2):** For every $c > 0$, there exist $C_1(c) > 0$ and $T_1(c) \ge 100$ such that uniformly for all $T \ge T_1(c)$ and all $c / \log T \le \delta \le 1/2$:
   - Continuous moment: $(1/T)\int_T^{2T} \vert\zeta(1/2 + \delta + it)\vert^{-1}\,dt \le C_1\,\delta^{-1/4}$ (matching Gonek's RH lower bound).
   - Discrete horizontal moment (multiplicity-weighted, no spacing/simplicity hypotheses): $\sum_{T < \gamma \le 2T} m(\rho)\vert\zeta(1/2 + \delta + i\gamma)\vert^{-1} \le C_1\,T (\log T)\,\delta^{-1/4}$.
   - Weighted horizontal moment: $\delta \sum_{T < \gamma \le 2T} m(\rho)\vert\zeta(1/2 + \delta + i\gamma)\vert^{-1} \le C_1\,T (\log T)\,\delta^{3/4}$.
3. **Closed Endpoint $\kappa = 1/2$ Gaussian Large Deviations (Corollary 1.3):** For every $c > 0$, there exists $T_2(c) \ge 100$ (**strictly independent of $\kappa_0$**) such that for every $\kappa_0 \in (0, 1/2)$, uniformly for $T \ge T_2(c)$, $c/\log T \le \delta \le 1/2$, and $\kappa_0 L_\delta \le V \le \frac{1}{2} L_\delta$ (where $`L_\delta = \log(1/\delta)`$), both the continuous Lebesgue frequency and the discrete RH zero frequency of $`\{-\log\vert\zeta(1/2 + \delta + it)\vert > V\}`$ are bounded by $C_2(c, \kappa_0)\,L_\delta^{-1/2}\exp(-V^2 / L_\delta)$.
4. **Subcritical $0 < k < 1/2$ Continuous and Discrete Horizontal Moments (Corollary 1.4):** For every $c > 0$, there exists $T_3(c) \ge 100$ (**strictly independent of $k$**) such that for every $k \in (0, 1/2)$, uniformly for $T \ge T_3(c)$ and $c/\log T \le \delta \le 1/2$:
   - Continuous moment: $(1/T)\int_T^{2T} \vert\zeta(1/2 + \delta + it)\vert^{-2k}\,dt \le C_3(c, k)\,\delta^{-k^2}$ (previously proved by Bui–Florea–Heycock 2026, Theorem 1.1; recovered directly here with $T_3(c)$ independent of $k$).
   - Discrete horizontal moment (new, multiplicity-weighted, no spacing/simplicity hypotheses): $`\sum_{T < \gamma \le 2T} m(\rho)\vert\zeta(1/2 + \delta + i\gamma)\vert^{-2k} \le C_3(c, k)\,T (\log T)\,\delta^{-k^2}`$, and weighted horizontal moment $`\delta^{2k} \mathcal{M}_{-k}^{\mathrm{hor}}(T; \delta) \le C_3(c, k)\,T (\log T)\,\delta^{2k - k^2}`$ (scaling as $`T (\log T)^{(k - 1)^2}`$ at $\delta = c / \log T$). Combined with our companion preprint ([`10.5281/zenodo.24996920`](https://doi.org/10.5281/zenodo.24996920), $k > 1/2$), this completes the global RH-only discrete horizontal negative-moment suite for all $k > 0$.

Every numbered theorem, corollary, proposition, and lemma is formally verified end-to-end in Lean 4 (`v4.36.0`) directly from Mathlib with zero `sorry` in proof modules, zero custom axioms, and `Bucket B = 0`, independently checked across **five Lean 4 kernels in three programming languages** (`leanchecker`/`leanchecker-paranoid`/`lake comparator`, `nanoda_bin`, `con-ron --verified`, `con-leche --verified`, and `lean4lean --fresh`).

*Note on concurrent independent work:* Luo, Zhang, Song, and collaborators ([`Visio-Vanitas/neg-moments-grh`](https://github.com/Visio-Vanitas/neg-moments-grh), December 2026) concurrently and independently proved and Lean-formalized the continuous critical-endpoint estimate $`I_{-1/2}(\delta, T) \asymp_c \delta^{-1/4}`$ via a halving-schedule stopping tree; our Rational MV/LG MVT proof is independent, and Theorem 1.1, the discrete horizontal zero moments in Theorem 1.2(2)–(3) and Corollary 1.4(2)–(3), and Corollary 1.3 are unique to this paper.

## Repository Layout

| Path | Description |
|---|---|
| [`paper/rh-critical-khalf-micro-window-mvt.pdf`](paper/rh-critical-khalf-micro-window-mvt.pdf) | Compiled 25-page manuscript (`paper/rh-critical-khalf-micro-window-mvt.tex`, `paper/references.bib`) |
| [`lean/Headline.lean`](lean/Headline.lean) | Five-minute referee showcase: all 4 main results in raw Mathlib primitives + non-vacuity witness |
| [`lean/INDEX.md`](lean/INDEX.md) | 1-to-1 map from every printed PDF result to all 28 comparator-checked Lean 4 theorems |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Full statement representation audit (`Bucket B = 0`) |
| [`lean/README.md`](lean/README.md) | Four-shard comparator layout, local build steps, and 5-kernel verification details |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | Independent 65- and 95-digit FLINT/Arb numerical cross-check suite (Table 2) |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source verification ledger for all 19 bibliography entries |
| [`LICENSE`](LICENSE) / [`lean/NOTICE`](lean/NOTICE) | Dual licensing (MIT code, CC-BY-4.0 paper/docs, Apache-2.0 Lean formalization & upstream credits) |

## Quick Verification

```bash
# Independent 65- and 95-digit FLINT/Arb numerical cross-checks (< 1 s)
cd scripts && uv run python verify_flint.py

# Lean 4 formal verification (see lean/README.md for full 5-kernel suite)
cd ../lean && lake exe cache get && lake build --wfail Solution Headline VerifyAxioms
```

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in [`lean/MicroWindow/SeamC/CoreDefs.lean`](lean/MicroWindow/SeamC/CoreDefs.lean), the four `Statement*.lean` files in [`lean/`](lean/README.md), and [`lean/Headline.lean`](lean/Headline.lean).
