/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.Main
import Mathlib.Tactic

/-!
# Certified Solution — Shard 3: Fixed-Cutoff Holomorphic Tilt & Discrete Extreme Tail (`SolutionSeamC`)

Zero-`sorry`, zero-custom-axiom implementation of all three declarations in `StatementSeamC.lean`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC

namespace MicroWindow.Paper

noncomputable section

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

theorem prop43_bfh_lemma71_tail_disc {c C_star ε : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) (hε : 0 < ε) :
    ∃ T_71d : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71d ∧
      (RiemannHypothesis → ∀ {T δ C0'' : ℝ}, T_71d ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0'' →
        ∫ V in (V0 C0'' T)..(C_star * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε) :=
  bfh_lemma71_tail_integral_disc hc hCs hε

end

end MicroWindow.Paper
