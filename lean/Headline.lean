/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Self-contained headline theorems stated directly in standard Mathlib primitives
(`RiemannHypothesis`, `riemannZeta`, `MeasureTheory.integral`, `MeasureTheory.volume`,
`Finset.sum`, `Nat.Coprime`, `ArithmeticFunction.vonMangoldt`, `Real.log`, `Real.exp`),
so an external referee can audit every main mathematical statement directly without
unfolding custom wrapper definitions.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex MeasureTheory Real Set Finset

namespace MicroWindow.Headline

noncomputable section

/-- **Headline Theorem 1 (Theorem 1.1 — Unconditional Rational Montgomery–Vaughan MVT &
RH Rational Landau–Gonek MVT in Raw Mathlib Primitives):**
For reduced positive rationals `R(X₁, X₂) = {(m, n) ∈ [1, X₁] × [1, X₂] : Nat.Coprime m n}`,
rational Dirichlet polynomial `H(t) = ∑_{(m, n) ∈ R} c(m, n) (m / n)^{-i t}`, and diagonal
energy `C₂ = ∑_{(m, n) ∈ R} ‖c(m, n)‖²`:
1. Unconditionally (`∀ X₁, X₂ ≥ 1, T > 0`):
   `|(1/T) ∫_T^{2T} ‖H(t)‖² dt - C₂| ≤ 26 (X₁ X₂ / T) C₂`.
2. Under `RiemannHypothesis`, there exists an absolute constant `C > 0` such that for all
   `X₁, X₂ ≥ 1` and `T ≥ 10`:
   `|∑_{T < γ ≤ 2T} m(ρ) ‖H(γ)‖² - (N(T, 2T) C₂ - (T/π) Shift)| ≤ C X₁ X₂^{3/2} (log(2 X₁ X₂ T))^{5/2} C₂`. -/
theorem headline_rational_mv_and_lg_mvt :
    (∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ), 1 ≤ X₁ → 1 ≤ X₂ → 0 < T →
      let R := ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2)
      let H : ℝ → ℂ := fun t => ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
      let C₂ : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
      |(1 / T) * (∫ t in T..(2 * T), ‖H t‖ ^ 2) - C₂| ≤
        26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * C₂) ∧
    (∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      let R := ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2)
      let H : ℝ → ℂ := fun t => ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
      let C₂ : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
      let shift : ℝ :=
        ∑ q ∈ (Finset.Icc 2 (X₁ * X₂)).filter IsPrimePow,
          (Λ q / Real.sqrt (q : ℝ)) *
            (∑ r₁ ∈ R, ∑ r₂ ∈ R,
              if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖H ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * C₂ - (T / Real.pi) * shift)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * C₂)) :=
  ⟨MicroWindow.Paper.thm1_rational_mv_mvt, MicroWindow.Paper.thm1_rational_lg_mvt_Ncount⟩

/-- **Headline Theorem 2 (Theorem 1.2 — RH-Only Critical `k = 1/2` Continuous & Discrete
Horizontal Micro-Window Negative Moments in Raw Mathlib Primitives):**
Under `RiemannHypothesis` alone (zero simplicity or spacing assumptions on the zeros), for every
`c > 0`, there exist `C₁ > 0` and `T₁ ≥ 100` such that uniformly for all `T ≥ T₁` and all
`c / log T ≤ δ ≤ 1/2`:
1. `(1/T) ∫_T^{2T} ‖ζ(1/2 + δ + i t)‖⁻¹ dt ≤ C₁ δ^{-1/4}`,
2. `∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖⁻¹ ≤ C₁ T (log T) δ^{-1/4}`,
3. `δ · ∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖⁻¹ ≤ C₁ T (log T) δ^{3/4}`. -/
theorem headline_rh_critical_khalf_micro_window {c : ℝ} (hc : 0 < c) :
    ∃ C₁ T₁ : ℝ, 0 < C₁ ∧ (100 : ℝ) ≤ T₁ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₁ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
        ((1 / T) * ∫ t in T..(2 * T),
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          C₁ * δ ^ (-(1 / 4 : ℝ))) ∧
        ((∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            (Zeta23.zeroMult ρ : ℝ) *
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
          C₁ * T * Real.log T * δ ^ (-(1 / 4 : ℝ))) ∧
        (δ * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            (Zeta23.zeroMult ρ : ℝ) *
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
          C₁ * T * Real.log T * δ ^ (3 / 4 : ℝ))) := by
  obtain ⟨C_c, T_c, hCc, hTc, hcont⟩ := MicroWindow.Paper.thm2_micro_window_cont hc
  obtain ⟨C_d, T_d, hCd, hTd, hdisc⟩ := MicroWindow.Paper.thm2_micro_window_disc hc
  obtain ⟨C_j, T_j, hCj, hTj, hjhor⟩ := MicroWindow.Paper.thm2_micro_window_Jhor hc
  set C₁ : ℝ := max (max C_c C_d) C_j
  set T₁ : ℝ := max (max T_c T_d) T_j
  refine ⟨C₁, T₁, lt_of_lt_of_le hCj (le_max_right _ _),
    hTj.trans (le_max_right _ _), fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT_pos : 0 < T := by linarith [hTj.trans ((le_max_right _ _).trans hT)]
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hTj.trans ((le_max_right _ _).trans hT)])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have h1 := hcont hRH (((le_max_left _ _).trans (le_max_left _ _)).trans hT) hδ_lo hδ_ub
  have h2 := hdisc hRH (((le_max_right _ _).trans (le_max_left _ _)).trans hT) hδ_lo hδ_ub
  have h3 := hjhor hRH ((le_max_right _ _).trans hT) hδ_lo hδ_ub
  refine ⟨?_, ?_, ?_⟩
  · have h1' : (1 / T) * ∫ t in T..(2 * T),
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
        C_c * δ ^ (-(1 / 4 : ℝ)) := h1
    exact h1'.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (Real.rpow_nonneg hδ_pos.le _))
  · have h2' : (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
        C_d * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by
      simpa [MicroWindow.SeamC.M_neg_half_hor, mul_assoc] using h2
    calc _ ≤ C_d * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := h2'
      _ ≤ C₁ * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
      _ = C₁ * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := by ring
  · have h3' : δ * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
        C_j * (T * Real.log T * δ ^ (3 / 4 : ℝ)) := by
      simpa [MicroWindow.SeamC.J_neg_half_hor, MicroWindow.SeamC.M_neg_half_hor, mul_assoc] using h3
    calc _ ≤ C_j * (T * Real.log T * δ ^ (3 / 4 : ℝ)) := h3'
      _ ≤ C₁ * (T * Real.log T * δ ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C₁ * T * Real.log T * δ ^ (3 / 4 : ℝ) := by ring

/-- **Headline Theorem 3 (Corollary 1.3 — Closed Endpoint `κ = 1/2` Gaussian Large Deviations
in Raw Mathlib Primitives, with `T₂(c)` Independent of `κ₀`):**
Under `RiemannHypothesis`, for every `c > 0`, there exists `T₂ ≥ 100` (**independent of `κ₀`**)
such that for every `κ₀ ∈ (0, 1/2)`, there exists `C₂ > 0` such that uniformly for all
`T ≥ T₂`, all `c / log T ≤ δ ≤ 1/2`, and all `κ₀ log(1/δ) ≤ V ≤ (1/2) log(1/δ)`:
both the continuous Lebesgue frequency on `[T, 2T]` and the discrete zero frequency on `(T, 2T]`
of `{t | V < log ‖ζ(1/2 + δ + i t)‖⁻¹}` are bounded by `C₂ (log(1/δ))^{-1/2} exp(-V² / log(1/δ))`. -/
theorem headline_endpoint_kappa_half_large_deviations {c : ℝ} (hc : 0 < c) :
    ∃ T₂ : ℝ, (100 : ℝ) ≤ T₂ ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C₂ : ℝ, 0 < C₂ ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T₂ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * Real.log (1 / δ) ≤ V → V ≤ (1 / 2 : ℝ) * Real.log (1 / δ) →
          ((1 / T) * (MeasureTheory.volume
              {t ∈ Set.Icc T (2 * T) |
                V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)}).toReal ≤
            C₂ * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) ∧
          ((∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset.filter
                (fun ρ => V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)),
              (Zeta23.zeroMult ρ : ℝ)) / (Zeta23.Ncount T (2 * T) : ℝ) ≤
            C₂ * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)))) := by
  obtain ⟨T_c, hTc, hcont⟩ := MicroWindow.Paper.cor3_endpoint_kappa_half_cont hc
  obtain ⟨T_d, hTd, hdisc⟩ := MicroWindow.Paper.cor3_endpoint_kappa_half_disc hc
  refine ⟨max T_c T_d, hTc.trans (le_max_left _ _), fun {κ₀} hκ₀ hκ₀_lt => ?_⟩
  obtain ⟨C_c, hCc, hc_bd⟩ := hcont hκ₀ hκ₀_lt
  obtain ⟨C_d, hCd, hd_bd⟩ := hdisc hκ₀ hκ₀_lt
  refine ⟨max C_c C_d, lt_of_lt_of_le hCc (le_max_left _ _),
    fun hRH {T δ V} hT hδ_lo hδ_ub hV_lo hV_hi => ?_⟩
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hTc.trans ((le_max_left _ _).trans hT)])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have hLδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have henv_nn : 0 ≤ (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by
    positivity
  have h1 := hc_bd hRH ((le_max_left _ _).trans hT) hδ_lo hδ_ub hV_lo hV_hi
  have h2 := hd_bd hRH ((le_max_right _ _).trans hT) hδ_lo hδ_ub hV_lo hV_hi
  refine ⟨?_, ?_⟩
  · calc _ ≤ C_c * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) := by
          simpa [MicroWindow.SeamC.P_cont, MicroWindow.SeamC.W_delta, MicroWindow.SeamC.L_delta,
            Set.mem_ofPred_eq, mul_assoc] using h1
      _ ≤ max C_c C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) henv_nn
      _ = max C_c C_d * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by ring
  · calc _ ≤ C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) := by
          simpa [MicroWindow.SeamC.P_disc, MicroWindow.SeamC.W_delta, MicroWindow.SeamC.L_delta,
            Set.mem_ofPred_eq, mul_assoc] using h2
      _ ≤ max C_c C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) henv_nn
      _ = max C_c C_d * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by ring

/-- **Headline Theorem 4 (Corollary 1.4 — Subcritical `0 < k < 1/2` Continuous & Discrete
Horizontal Negative Moments in Raw Mathlib Primitives, with `T₃(c)` Independent of `k`):**
Under `RiemannHypothesis` alone (zero simplicity or spacing assumptions on the zeros), for every
`c > 0`, there exists `T₃ ≥ 100` (**strictly independent of `k`**) such that for every
`k ∈ (0, 1/2)`, there exists `C₃ > 0` such that uniformly for all `T ≥ T₃` and all
`c / log T ≤ δ ≤ 1/2`:
1. `(1/T) ∫_T^{2T} ‖ζ(1/2 + δ + i t)‖^{-2k} dt ≤ C₃ δ^{-k²}`,
2. `∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖^{-2k} ≤ C₃ T (log T) δ^{-k²}`,
3. `δ^{2k} · ∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖^{-2k} ≤ C₃ T (log T) δ^{2k - k²}`. -/
theorem headline_subcritical_moments {c : ℝ} (hc : 0 < c) :
    ∃ T₃ : ℝ, (100 : ℝ) ≤ T₃ ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C₃ : ℝ, 0 < C₃ ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T₃ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
          ((1 / T) * ∫ t in T..(2 * T),
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
            C₃ * δ ^ (-(k ^ 2))) ∧
          ((∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C₃ * T * Real.log T * δ ^ (-(k ^ 2))) ∧
          (δ ^ (2 * k) * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C₃ * T * Real.log T * δ ^ (2 * k - k ^ 2))) := by
  obtain ⟨T_c, hTc, hcont⟩ := MicroWindow.Paper.cor4_subcritical_cont hc
  obtain ⟨T_d, hTd, hdisc⟩ := MicroWindow.Paper.cor4_subcritical_disc hc
  obtain ⟨T_j, hTj, hjhor⟩ := MicroWindow.Paper.cor4_subcritical_Jhor hc
  set T₃ : ℝ := max (max T_c T_d) T_j
  refine ⟨T₃, hTj.trans (le_max_right _ _), fun {k} hk_pos hk_lt => ?_⟩
  obtain ⟨C_c, hCc, hc_bd⟩ := hcont hk_pos hk_lt
  obtain ⟨C_d, hCd, hd_bd⟩ := hdisc hk_pos hk_lt
  obtain ⟨C_j, hCj, hj_bd⟩ := hjhor hk_pos hk_lt
  set C₃ : ℝ := max (max C_c C_d) C_j
  refine ⟨C₃, lt_of_lt_of_le hCj (le_max_right _ _), fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT_pos : 0 < T := by linarith [hTj.trans ((le_max_right _ _).trans hT)]
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hTj.trans ((le_max_right _ _).trans hT)])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have h1 := hc_bd hRH (((le_max_left _ _).trans (le_max_left _ _)).trans hT) hδ_lo hδ_ub
  have h2 := hd_bd hRH (((le_max_right _ _).trans (le_max_left _ _)).trans hT) hδ_lo hδ_ub
  have h3 := hj_bd hRH ((le_max_right _ _).trans hT) hδ_lo hδ_ub
  refine ⟨?_, ?_, ?_⟩
  · exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (Real.rpow_nonneg hδ_pos.le _))
  · calc _ ≤ C_d * (T * Real.log T * δ ^ (-(k ^ 2))) := by
          simpa [mul_assoc] using h2
      _ ≤ C₃ * (T * Real.log T * δ ^ (-(k ^ 2))) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
      _ = C₃ * T * Real.log T * δ ^ (-(k ^ 2)) := by ring
  · calc _ ≤ C_j * (T * Real.log T * δ ^ (2 * k - k ^ 2)) := by
          simpa [mul_assoc] using h3
      _ ≤ C₃ * (T * Real.log T * δ ^ (2 * k - k ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C₃ * T * Real.log T * δ ^ (2 * k - k ^ 2) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness instantiating all four raw-Mathlib headline theorems simultaneously:
Rational MV (`X₁ = 3, X₂ = 2, T = 100`, nonzero `c(1,1) = 1`), Theorem 1.2 (`c = 1`),
Corollary 1.3 (`c = 1, κ₀ = 1/4`), and Corollary 1.4 (`c = 1, k = 1/4`). -/
example :
    (let c : ℕ × ℕ → ℂ := fun r => if r = (1, 1) then 1 else 0
     let R := ((Finset.Icc 1 3) ×ˢ (Finset.Icc 1 2)).filter (fun r => Nat.Coprime r.1 r.2)
     let H : ℝ → ℂ := fun t => ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
     let C₂ : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
     |(1 / (100 : ℝ)) * (∫ t in (100 : ℝ)..(2 * 100), ‖H t‖ ^ 2) - C₂| ≤
       26 * (((3 : ℝ) * (2 : ℝ)) / 100) * C₂) ∧
    (∃ C₁ T₁ : ℝ, 0 < C₁ ∧ (100 : ℝ) ≤ T₁) ∧
    (∃ T₂ C₂ : ℝ, (100 : ℝ) ≤ T₂ ∧ 0 < C₂) ∧
    (∃ T₃ C₃ : ℝ, (100 : ℝ) ≤ T₃ ∧ 0 < C₃) := by
  obtain ⟨C₁, T₁, hC₁, hT₁, _⟩ := headline_rh_critical_khalf_micro_window (c := 1) one_pos
  obtain ⟨T₂, hT₂, hcor⟩ := headline_endpoint_kappa_half_large_deviations (c := 1) one_pos
  obtain ⟨C₂, hC₂, _⟩ := hcor (κ₀ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T₃, hT₃, hsub⟩ := headline_subcritical_moments (c := 1) one_pos
  obtain ⟨C₃, hC₃, _⟩ := hsub (k := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨headline_rational_mv_and_lg_mvt.1 3 2 100 _ (by norm_num) (by norm_num) (by norm_num),
    ⟨C₁, T₁, hC₁, hT₁⟩, ⟨T₂, C₂, hT₂, hC₂⟩, ⟨T₃, C₃, hT₃, hC₃⟩⟩

end MicroWindow.Headline
