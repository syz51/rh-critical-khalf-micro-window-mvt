/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.AlgebraicCore
import MicroWindow.Main.HeadlineTheorems
import MicroWindow.Main.SubcriticalMoments
import Mathlib.Tactic

/-!
# Certified Solution — Shard 4: Headline Micro-Window Moments & Endpoint `κ = 1/2` (`SolutionMain`)

Zero-`sorry`, zero-custom-axiom implementation of all nine theorems declared in
`StatementMain.lean`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open MicroWindow.Main

namespace MicroWindow.Paper

noncomputable section

theorem thm2_micro_window_cont {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ))) :=
  f141_theorem1_micro_window_cont hc

theorem thm2_micro_window_disc {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
  f141_theorem1_micro_window_disc hc

theorem thm2_micro_window_Jhor {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        J_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (3 / 4 : ℝ)) :=
  f141_theorem1_micro_window_Jhor hc

theorem cor3_endpoint_kappa_half_cont {c : ℝ} (hc : 0 < c) :
    ∃ T_2 : ℝ, (100 : ℝ) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_cont T {t | V < W_delta δ t} ≤
            C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) :=
  f141_corollary2_endpoint_kappa_half_cont hc

theorem cor3_endpoint_kappa_half_disc {c : ℝ} (hc : 0 < c) :
    ∃ T_2 : ℝ, (100 : ℝ) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_disc T {t | V < W_delta δ t} ≤
            C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) :=
  f141_corollary2_endpoint_kappa_half_disc hc

theorem cor4_subcritical_cont {c : ℝ} (hc : 0 < c) :
    ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (1 / T) * ∫ t in T..(2 * T),
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
            C_3 * δ ^ (-(k ^ 2))) :=
  f141_corollary4_subcritical_cont hc

theorem cor4_subcritical_disc {c : ℝ} (hc : 0 < c) :
    ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C_3 * T * Real.log T * δ ^ (-(k ^ 2))) :=
  f141_corollary4_subcritical_disc hc

theorem cor4_subcritical_Jhor {c : ℝ} (hc : 0 < c) :
    ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          δ ^ (2 * k) * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C_3 * T * Real.log T * δ ^ (2 * k - k ^ 2)) :=
  f141_corollary4_subcritical_Jhor hc

theorem lem_range2_fubini_and_endpoint_algebra :
    (∀ V u L_δ : ℝ, 0 < L_δ →
      V - u ^ 2 / L_δ - (V - u) = L_δ / 4 - (u - L_δ / 2) ^ 2 / L_δ
      ∧ V - u ^ 2 / L_δ - (V - u) ≤ L_δ / 4)
    ∧ (∀ κ u L_δ : ℝ, 0 < L_δ → κ ≤ 1 / 2 → u ≤ κ * L_δ →
      (let V := κ * L_δ;
        let W := V - u;
        -u ^ 2 / L_δ - W = -V ^ 2 / L_δ + (2 * κ - 1) * W - W ^ 2 / L_δ
        ∧ -u ^ 2 / L_δ - W ≤ -V ^ 2 / L_δ))
    ∧ (∀ V u L_δ R : ℝ,
      V - u + (1 / 4 : ℝ) * L_δ - (V - u) - R = (1 / 4 : ℝ) * L_δ - R) :=
  MicroWindow.range2_fubini_and_endpoint_algebra

end

end MicroWindow.Paper
