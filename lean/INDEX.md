# 1-to-1 Theorem-to-Lean Verification Index (`INDEX.md`)

Every numbered theorem, corollary, proposition, and lemma in [`paper/rh-critical-khalf-micro-window-mvt.pdf`](../paper/rh-critical-khalf-micro-window-mvt.pdf) maps directly to a machine-checked Lean 4 declaration verified across five independent kernels in three programming languages.

## Five-Minute Referee Showcase ([`Headline.lean`](Headline.lean))

These four declarations state the paper's main results directly in raw Mathlib primitives (`RiemannHypothesis`, `riemannZeta`, `MeasureTheory.integral`, `MeasureTheory.volume`, `Finset.sum`, `Nat.Coprime`, `ArithmeticFunction.vonMangoldt`, `Real.log`, `Real.exp`), accompanied by a concrete non-vacuity witness (`example` in [`Headline.lean`](Headline.lean)).

| Paper Result | Headline Declaration | File |
|---|---|---|
| Theorem 1.1(1) & 1.1(3) (Rational MV & RH Rational LG MVT) | `MicroWindow.Headline.headline_rational_mv_and_lg_mvt` | [`Headline.lean`](Headline.lean) |
| Theorem 1.2(1)–(3) (RH-Only Critical $k = 1/2$ Moments) | `MicroWindow.Headline.headline_rh_critical_khalf_micro_window` | [`Headline.lean`](Headline.lean) |
| Corollary 1.3 (Closed Endpoint $\kappa = 1/2$ Large Deviations) | `MicroWindow.Headline.headline_endpoint_kappa_half_large_deviations` | [`Headline.lean`](Headline.lean) |
| Corollary 1.4(1)–(3) (Subcritical $0 < k < 1/2$ Moments) | `MicroWindow.Headline.headline_subcritical_moments` | [`Headline.lean`](Headline.lean) |

## Complete 28-Theorem Comparator Map (Shards 1–4)

All 28 theorems below are declared proof-free in `Statement*.lean`, proved in `Solution*.lean`, and matched definitionally by sandboxed `lake comparator`.

### Shard 1 — Rational Mean Value Theorems ([`StatementRationalMVT.lean`](StatementRationalMVT.lean) / [`SolutionRationalMVT.lean`](SolutionRationalMVT.lean), 6 theorems)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Lemma 2.1 | Rational frequency separation $1/(X_1 X_2)$ | `thm1_rational_mv_frequency_gap` | Unconditional |
| Theorem 1.1(1) | Rational Montgomery–Vaughan MVT ($C_{\mathrm{MV}} = 26$) | `thm1_rational_mv_mvt` | Unconditional |
| Theorem 1.1(2) | Steinhaus random second-moment isometry | `thm1_steinhaus_second_moment` | Unconditional |
| Theorem 1.1(3) | RH Rational Landau–Gonek MVT (`Ncount` form) | `thm1_rational_lg_mvt_Ncount` | RH |
| Corollary 2.2 | RH Rational Landau–Gonek MVT (RvM form) | `thm1_rational_lg_mvt_rvm` | RH |
| Corollary 2.3 | Normalized discrete zero average $`\mathbb{E}_0`$ | `thm1_rational_lg_mvt_E0` | RH |

### Shard 2 — Localized Mean Values & Multi-Scale Lower Barriers ([`StatementLocalizationSeams.lean`](StatementLocalizationSeams.lean) / [`SolutionLocalizationSeams.lean`](SolutionLocalizationSeams.lean), 7 theorems)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Lemma 3.1 | Bernstein localized bump derivative bound | `lem31_bernstein_deriv` | Unconditional |
| Lemma 3.2 | Rational LG $-3/4$ length slack at $a_\ell$ | `lem_rational_lg_exponent_slack` | Unconditional |
| Proposition 3.3 | Multi-scale localized mean value at $a_\ell$ | `prop32_localized_mvt_both` | Cont.: Uncond.; Disc.: RH |
| Lemma 3.4 | Moment-to-exp, symmetrized split, AM–GM | `lem_moment_to_exp_and_split` | Unconditional |
| Proposition 3.5 | Localized moment-tilt bound | `prop33_seam_a_moment_tilt_both` | Cont.: Uncond.; Disc.: RH |
| Lemma 3.6 | Multi-scale $h_c(m)$ minimum & $(r+1)(J-r) \ge J$ | `lem_multiscale_h_min_and_rj` | Unconditional |
| Proposition 3.7 | Multi-scale lower-barrier tail bound | `prop34_seam_b_multiscale_both` | RH |

### Shard 3 — Fixed-Cutoff Holomorphic Tilt & Extreme Tails ([`StatementSeamC.lean`](StatementSeamC.lean) / [`SolutionSeamC.lean`](SolutionSeamC.lean), 6 theorems)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Lemma 4.1 | Case A slope $60/(4.04 e) > 5$ & Case B Taylor | `lem_seam_c_case_a_slope_and_taylor` | Unconditional |
| Proposition 4.2 (cont.) | Fixed-cutoff holomorphic tilt on $[60 L_2, V_0]$ ($\mathbb{P}$) | `prop41_seam_c_cont` | RH |
| Proposition 4.2 (disc.) | Fixed-cutoff holomorphic tilt on $[60 L_2, V_0]$ ($`\mathbb{P}_0`$) | `prop41_seam_c_disc` | RH |
| Proposition 4.3 *(known)* | Pointwise Littlewood ceiling $W_\delta \le C_{\mathrm{BF}} L_T$ | `prop_bf_lemma22_pointwise_littlewood` | RH |
| Proposition 4.4 (cont., *known*) | Extreme tail integral on $[V_0, C_{\ast} L_T]$ ($\mathbb{P}$) | `prop_bfh_lemma71_tail_cont` | RH |
| Proposition 4.4 (disc., *known*) | Extreme tail integral on $[V_0, C_{\ast} L_T]$ ($`\mathbb{P}_0`$) | `prop_bfh_lemma71_tail_disc` | RH |

### Shard 4 — Final Assembly & Headline Results ([`StatementMain.lean`](StatementMain.lean) / [`SolutionMain.lean`](SolutionMain.lean), 9 theorems)

| Paper Number | Description | Lean Declaration (`MicroWindow.Paper.*`) | Unconditional / RH |
|---|---|---|---|
| Theorem 1.2(1) | Continuous critical $k = 1/2$ negative moment | `thm2_micro_window_cont` | RH |
| Theorem 1.2(2) | Discrete horizontal critical $k = 1/2$ moment | `thm2_micro_window_disc` | RH |
| Theorem 1.2(3) | Weighted discrete horizontal critical $k = 1/2$ moment | `thm2_micro_window_Jhor` | RH |
| Corollary 1.3 (cont.) | Closed endpoint $\kappa = 1/2$ large deviations ($\mathbb{P}$) | `cor3_endpoint_kappa_half_cont` | RH |
| Corollary 1.3 (disc.) | Closed endpoint $\kappa = 1/2$ large deviations ($`\mathbb{P}_0`$) | `cor3_endpoint_kappa_half_disc` | RH |
| Corollary 1.4(1) | Subcritical $0 < k < 1/2$ continuous negative moment | `cor4_subcritical_cont` | RH |
| Corollary 1.4(2) | Subcritical $0 < k < 1/2$ discrete horizontal moment | `cor4_subcritical_disc` | RH |
| Corollary 1.4(3) | Subcritical $0 < k < 1/2$ weighted discrete moment | `cor4_subcritical_Jhor` | RH |
| Lemma 5.1 | Fubini completion, $\kappa \le 1/2$, $u$-cancellation | `lem_range2_fubini_and_endpoint_algebra` | Unconditional |

## Formalized-for-Completeness Auxiliary Module Map

Proposition 5.2 (auxiliary multi-scale barrier events and the large-shift regime $\Lambda = \delta L_T \ge L_2^{13}$, adapted from Bui–Florea–Heycock 2026) is formalized directly from Mathlib and imported by Shard 4:

| Paper Reference | Formalization Module | Key Exports |
|---|---|---|
| Proposition 5.2(1) (auxiliary barrier events) | [`MicroWindow/LargeLambda/Main.lean`](MicroWindow/LargeLambda/Main.lean) | `bfh_max_S1_tail_cont`, `bfh_max_S1_tail_disc`, `bfh_lemma65_cont`, `bfh_lemma65_disc`, `bfh_lemma61_cont`, `bfh_lemma61_disc`, `bfh_lemma62_cont`, `bfh_lemma62_disc` |
| Proposition 5.2(2) (large-shift regime $\Lambda \ge L_2^{13}$) | [`MicroWindow/LargeLambda/Main.lean`](MicroWindow/LargeLambda/Main.lean) | `large_lambda_thm1_cont`, `large_lambda_thm1_disc`, `large_lambda_cor2_cont`, `large_lambda_cor2_disc` |
| Core raw-Mathlib definitions | [`MicroWindow/SeamC/CoreDefs.lean`](MicroWindow/SeamC/CoreDefs.lean) | `W_delta`, `I_neg_half`, `M_neg_half_hor`, `J_neg_half_hor`, `P_cont`, `P_disc`, `L_T`, `L_2`, `L_delta` |
| Axiom audit & non-vacuity check | [`VerifyAxioms.lean`](VerifyAxioms.lean) | `#print axioms` on all 28 comparator theorems + 4 raw-Mathlib headline theorems |
