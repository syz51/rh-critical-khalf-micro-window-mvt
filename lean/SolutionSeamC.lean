/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.AlgebraicCore
import MicroWindow.SeamC.Main
import Mathlib.Tactic

/-!
# Certified Solution — Shard 3: Fixed-Cutoff Holomorphic Tilt & Extreme Tails (`SolutionSeamC`)

Zero-`sorry`, zero-custom-axiom implementation of all six theorems declared in
`StatementSeamC.lean`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC

namespace MicroWindow.Paper

noncomputable section

theorem lem_seam_c_case_a_slope_and_taylor :
    (5 : ℝ) < (60 : ℝ) / ((4.04 : ℝ) * Real.exp 1)
    ∧ (∀ V : ℝ, 1 ≤ V →
      (8 / 7 : ℝ) * (Real.exp 1 / 8) ^ (2 * V) ≤ (1 / 2 : ℝ) * Real.exp (-V / 4)) :=
  MicroWindow.seam_c_case_a_slope_and_taylor

theorem prop41_seam_c_cont {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) :=
  seam_c_prop41_cont hc hC0' hε

theorem prop41_seam_c_disc {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) :=
  seam_c_prop41_disc hc hC0' hε

theorem prop_bf_lemma22_pointwise_littlewood {c : ℝ} (hc : 0 < c) :
    ∃ C_BF T_BF : ℝ, 1 ≤ C_BF ∧ Real.exp (Real.exp 3) ≤ T_BF ∧
      (RiemannHypothesis → ∀ {T δ t : ℝ},
        T_BF ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → t ∈ Set.Icc T (2 * T) →
        W_delta δ t ≤ C_BF * L_T T) :=
  bf_lemma22_pointwise_littlewood hc

theorem prop_bfh_lemma71_tail_cont {c C_star ε : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) (hε : 0 < ε) :
    ∃ T_71c : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71c ∧
      (RiemannHypothesis → ∀ {T δ C0'' : ℝ}, T_71c ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0'' →
        ∫ V in (V0 C0'' T)..(C_star * L_T T), Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε) :=
  bfh_lemma71_tail_integral_cont hc hCs hε

theorem prop_bfh_lemma71_tail_disc {c C_star ε : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) (hε : 0 < ε) :
    ∃ T_71d : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71d ∧
      (RiemannHypothesis → ∀ {T δ C0'' : ℝ}, T_71d ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0'' →
        ∫ V in (V0 C0'' T)..(C_star * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε) :=
  bfh_lemma71_tail_integral_disc hc hCs hε

end

end MicroWindow.Paper
