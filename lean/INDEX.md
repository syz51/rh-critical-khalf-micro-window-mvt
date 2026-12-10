# Two-Table Theorem-to-Lean Verification Index (`INDEX.md`)

Every numbered theorem, corollary, proposition, and lemma in [`paper/rh-critical-khalf-micro-window-mvt.pdf`](../paper/rh-critical-khalf-micro-window-mvt.pdf) is machine-checked in Lean 4 from standard Mathlib primitives across five independent kernels in three programming languages. To prevent inflating theorem counts, this index separates **(A) New Main Results & Technical Propositions** (10 distinct results / 13 comparator-checked declarations) from **(B) Known / Classical Results Formalized from Mathlib for Completeness**.

## Five-Minute Referee Showcase ([`Headline.lean`](Headline.lean))

Four raw-Mathlib declarations (stating the paper's three main results and the RH Rational Landau–Gonek mean value engine directly in `RiemannHypothesis`, `riemannZeta`, `analyticOrderAt`, `MeasureTheory.integral`, `MeasureTheory.volume`, `Finset.sum`, `finsum` (`∑ᶠ`), `Nat.Coprime`, `ArithmeticFunction.vonMangoldt`, `IsPrimePow`, `Real.log`, `Real.exp` with zero custom wrappers), paired with a concrete instantiation witness that exercises all `RiemannHypothesis`-conditional conclusions at explicit parameters without discarding them.

| Paper Result | Showcase Declaration | File |
|---|---|---|
| Theorem 1.1 (RH-Only Critical $k = 1/2$ Moments, cont. & disc.) | `MicroWindow.Headline.headline_rh_critical_khalf_micro_window` | [`Headline.lean`](Headline.lean) |
| Corollary 1.2 (Closed Endpoint $\kappa = 1/2$ Large Deviations, cont. & disc.) | `MicroWindow.Headline.headline_endpoint_kappa_half_large_deviations` | [`Headline.lean`](Headline.lean) |
| Corollary 1.3 (Subcritical $0 < k < 1/2$ Discrete Horizontal Moments) | `MicroWindow.Headline.headline_subcritical_discrete_moments` | [`Headline.lean`](Headline.lean) |
| Proposition 2.1 *(supporting engine)* (RH Rational Landau–Gonek MVT) | `MicroWindow.Headline.headline_rh_rational_lg_mvt` | [`Headline.lean`](Headline.lean) |

---

## Table A — New Main Results & Technical Propositions (10 Distinct Results / 13 Comparator Declarations)

All 13 Lean declarations below (covering 10 distinct new or extended analytic results; continuous and discrete statements are exported separately where noted) are declared proof-free in `Statement*.lean`, proved in `Solution*.lean`, and matched definitionally by sandboxed `lake comparator`.

### Shard 1 — RH Rational Landau–Gonek MVT ([`StatementRationalMVT.lean`](StatementRationalMVT.lean) / [`SolutionRationalMVT.lean`](SolutionRationalMVT.lean), 1 result / 1 declaration)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Proposition 2.1 | RH Rational Landau–Gonek MVT (extending Gonek 1993 & BFM 2024 Thm. 3.1 to reduced rationals) | `prop21_rational_lg_mvt` | RH |

### Shard 2 — Localized Mean Values & Multi-Scale Lower Barriers ([`StatementLocalizationSeams.lean`](StatementLocalizationSeams.lean) / [`SolutionLocalizationSeams.lean`](SolutionLocalizationSeams.lean), 4 results / 4 declarations)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Lemma 3.1 | Midpoint Bernstein derivative bound for the bump polynomial $P_{\Delta, R}$ | `lem31_bernstein_deriv` | Unconditional |
| Proposition 3.2 | Multi-scale localized mean value at $a_\ell$ | `prop32_localized_mvt_both` | Cont.: Uncond.; Disc.: RH |
| Proposition 3.3 | Localized moment-tilt bound | `prop33_seam_a_moment_tilt_both` | Cont.: Uncond.; Disc.: RH |
| Proposition 3.4 | Multi-scale lower-barrier tail bound | `prop34_seam_b_multiscale_both` | RH |

### Shard 3 — Fixed-Cutoff Holomorphic Tilt & Discrete Extreme Tail ([`StatementSeamC.lean`](StatementSeamC.lean) / [`SolutionSeamC.lean`](SolutionSeamC.lean), 2 results / 3 declarations)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Proposition 4.1 (cont.) | Fixed-cutoff holomorphic tilt on $[60 L_2, V_0]$ ($\mathbb{P}$) | `prop41_seam_c_cont` | RH |
| Proposition 4.1 (disc.) | Fixed-cutoff holomorphic tilt on $[60 L_2, V_0]$ ($`\mathbb{P}_0`$) | `prop41_seam_c_disc` | RH |
| Proposition 4.3 | Extreme tail integral on $[V_0, C_{\ast} L_T]$ ($`\mathbb{P}_0`$, extending BFH 2026 Lemma 7.1) | `prop43_bfh_lemma71_tail_disc` | RH |

### Shard 4 — Main Results ([`StatementMain.lean`](StatementMain.lean) / [`SolutionMain.lean`](SolutionMain.lean), 3 main results / 5 declarations)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Theorem 1.1(1) | Continuous critical $k = 1/2$ negative moment | `thm1_micro_window_cont` | RH |
| Theorem 1.1(2) | Discrete horizontal critical $k = 1/2$ moment | `thm1_micro_window_disc` | RH |
| Corollary 1.2 (cont.) | Closed endpoint $\kappa = 1/2$ large deviations ($\mathbb{P}$) | `cor2_endpoint_kappa_half_cont` | RH |
| Corollary 1.2 (disc.) | Closed endpoint $\kappa = 1/2$ large deviations ($`\mathbb{P}_0`$) | `cor2_endpoint_kappa_half_disc` | RH |
| Corollary 1.3 | Subcritical $0 < k < 1/2$ discrete horizontal moment ($T_3(c)$ indep. of $k$) | `cor3_subcritical_disc` | RH |

---

## Table B — Known / Classical Results Formalized from Mathlib for Completeness (Internal Dependencies)

The results below are known in the literature or routine consequences formalized directly from Mathlib inside `MicroWindow/` so the entire proof chain is self-contained with zero unproved external axioms (`Bucket B = 0`). The prerequisites of Theorem 1.1 and Corollaries 1.2–1.3 are replayed as transitive dependencies inside Shards 1–4 and `Headline.lean`, while the standalone continuous recovery `f141_corollary4_subcritical_cont` is compiled under `lake build --wfail`, replayed by `leanchecker`/`leanchecker-paranoid`, and axiom-audited in [`VerifyAxioms.lean`](VerifyAxioms.lean); all are intentionally excluded from the novel comparator count above.

| Paper Reference | Prior-Art Attribution | Internal Module & Key Declarations |
|---|---|---|
| Section 2 eq. (2.1) & Steinhaus orthogonality | Montgomery–Vaughan (1974) applied to $\mathcal{R}(X_1, X_2)$ (explicit Fejér constant $26$); Parseval orthogonality | [`MicroWindow/RationalMVT/Main.lean`](MicroWindow/RationalMVT/Main.lean) (`f141_theorem3_rational_mvt.1`, `.2.1`) |
| Lemma 4.2 (pointwise ceiling) | Bui–Florea (2024, Lemma 2.2) / Littlewood–Carneiro–Chandee | [`MicroWindow/SeamC/BFLemma22.lean`](MicroWindow/SeamC/BFLemma22.lean) (`bf_lemma22_pointwise_littlewood`) |
| Continuous half of extreme tail $[V_0, C_* L_T]$ | Bui–Florea–Heycock (2026, Lemma 7.1) | [`MicroWindow/SeamC/BFHLemma71.lean`](MicroWindow/SeamC/BFHLemma71.lean) (`bfh_lemma71_tail_integral_cont`) |
| Remark after Corollary 1.3 (continuous $0 < k < 1/2$) | Bui–Florea–Heycock (2026, Theorem 1.1), recovered with $k$-independent $T_3(c)$ | [`MicroWindow/Main/SubcriticalMoments.lean`](MicroWindow/Main/SubcriticalMoments.lean) (`f141_corollary4_subcritical_cont`) |
| Proposition 5.1 (auxiliary barrier events & large-shift $\Lambda \ge L_2^{13}$) | Known for $\mathbb{P}$ (Bui–Florea 2024, Bui–Florea–Heycock 2026); extended here to $`\mathbb{P}_0`$ | [`MicroWindow/LargeLambda/Main.lean`](MicroWindow/LargeLambda/Main.lean) (`bfh_max_S1_tail_*`, `bfh_lemma61/62/65_*`, `large_lambda_*`) |
| Core raw-Mathlib definitions & axiom audit | — | [`MicroWindow/SeamC/CoreDefs.lean`](MicroWindow/SeamC/CoreDefs.lean), [`VerifyAxioms.lean`](VerifyAxioms.lean) (`13` comparator + `4` showcase + `3` Table B `#print axioms`) |
