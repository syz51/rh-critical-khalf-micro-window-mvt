/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Solution
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Self-contained headline declarations stated **directly in canonical Mathlib primitives**
(`RiemannHypothesis`, `riemannZeta`, `analyticOrderAt`, `MeasureTheory.integral`,
`MeasureTheory.volume`, `Finset.sum`, `finsum`, `Nat.Coprime`,
`ArithmeticFunction.vonMangoldt`, `IsPrimePow`, `Real.log`, `Real.exp`) with **zero custom
definitions** in the statement surface, so an external referee can audit every main mathematical
statement directly without unfolding any repository helper:

1. **Theorem 1.1 (`headline_rh_critical_khalf_micro_window`)**: RH-only critical `k = 1/2`
   continuous and multiplicity-weighted discrete horizontal negative moments down to `δ ≥ c / log T`.
2. **Corollary 1.2 (`headline_endpoint_kappa_half_large_deviations`)**: closed endpoint `κ = 1/2`
   Gaussian large deviations for both continuous and discrete zero averages (`T₂(c)` independent of `κ₀`).
3. **Corollary 1.3 (`headline_subcritical_discrete_moments`)**: subcritical `0 < k < 1/2`
   multiplicity-weighted discrete horizontal negative moments (`T₃(c)` independent of `k`).
4. **Proposition 2.1 (`headline_rh_rational_lg_mvt`, supporting engine)**: RH Rational
   Landau–Gonek mean value theorem extending Gonek (1993) and Bui–Florea–Milinovich (2024) Thm. 3.1
   to reduced rational Dirichlet polynomials.

## Modeling Conventions

- **Nontrivial zeros and multiplicities:** For any dyadic ordinate window `(T, 2 T]`, nontrivial
  zeros of `riemannZeta` are written directly as
  `zeros := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}`,
  weighted by their analytic multiplicity `(analyticOrderAt riemannZeta ρ).toNat` via `finsum`
  (`∑ᶠ`), which agrees with finite summation because the zero set in any bounded ordinate window
  is proved finite. Under `RiemannHypothesis`, every such zero satisfies `ρ.re = 1/2`, with no
  simplicity or zero-spacing assumption.
- **Horizontally shifted discrete moments vs. derivative moments:** The discrete horizontal moments
  evaluate `riemannZeta` at horizontal shifts `1/2 + δ + i γ` (`δ > 0`) rather than
  `deriv riemannZeta ρ`; these upper bounds do not by themselves imply a bound on Gonek's
  discrete derivative moment `∑ |ζ'(ρ)|^{-2k}`.
- **Existential thresholds and constants:** Theorem 1.1, Corollaries 1.2–1.3, and Proposition 2.1
  assert existence of positive constants and finite height thresholds (`100 ≤ T₁, T₂, T₃`, and
  `10 ≤ T` in Proposition 2.1), with `∃ T₂` placed syntactically outside `∀ κ₀` and `∃ T₃` placed
  syntactically outside `∀ k`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex MeasureTheory Real Set Finset

namespace MicroWindow.Headline

noncomputable section

private lemma zerosIn_eq_raw (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} =
      Zeta23.zerosIn T (2 * T) := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma finsum_zeros_eq_toFinset_sum (T : ℝ) (f : ℂ → ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * f ρ) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * f ρ := by
  rw [zerosIn_eq_raw T, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
  rfl

private lemma finsum_Ncount_eq_cast (T : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T (2 * T) : ℝ) := by
  rw [zerosIn_eq_raw T, Zeta23.Ncount,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T)),
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T)),
    Nat.cast_sum]
  rfl

private lemma finsum_filter_zeros_eq_toFinset_sum (T : ℝ) (P : ℂ → Prop) :
    (∑ᶠ ρ ∈ {ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} | P ρ},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset.filter (fun ρ => P ρ),
        (Zeta23.zeroMult ρ : ℝ) := by
  have hfin :
      ({ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} | P ρ} :
          Set ℂ).Finite := by
    refine (Zeta23.zerosIn_finite T (2 * T)).subset ?_
    intro ρ hρ
    rw [← zerosIn_eq_raw T]
    exact hρ.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [zerosIn_eq_raw T]

/-- **Headline Theorem 1 (Theorem 1.1 — RH-Only Critical `k = 1/2` Continuous & Discrete
Horizontal Micro-Window Negative Moments in Raw Mathlib Primitives):**
Under `RiemannHypothesis` alone (zero simplicity or spacing assumptions on the zeros), for every
`c > 0`, there exist `C₁ > 0` and `T₁ ≥ 100` such that uniformly for all `T ≥ T₁` and all
`c / log T ≤ δ ≤ 1/2`:
1. `(1/T) ∫_T^{2T} ‖ζ(1/2 + δ + i t)‖⁻¹ dt ≤ C₁ δ^{-1/4}`,
2. `∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖⁻¹ ≤ C₁ T (log T) δ^{-1/4}`. -/
theorem headline_rh_critical_khalf_micro_window {c : ℝ} (hc : 0 < c) :
    ∃ C₁ T₁ : ℝ, 0 < C₁ ∧ (100 : ℝ) ≤ T₁ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₁ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        ((1 / T) * ∫ t in T..(2 * T),
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          C₁ * δ ^ (-(1 / 4 : ℝ))) ∧
        ((∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
          C₁ * T * Real.log T * δ ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨C_c, T_c, hCc, hTc, hcont⟩ := MicroWindow.Paper.thm1_micro_window_cont hc
  obtain ⟨C_d, T_d, hCd, hTd, hdisc⟩ := MicroWindow.Paper.thm1_micro_window_disc hc
  set C₁ : ℝ := max C_c C_d
  set T₁ : ℝ := max T_c T_d
  refine ⟨C₁, T₁, lt_of_lt_of_le hCc (le_max_left _ _),
    hTc.trans (le_max_left _ _), fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  dsimp only
  have hT_pos : 0 < T := by linarith [hTc.trans ((le_max_left _ _).trans hT)]
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hTc.trans ((le_max_left _ _).trans hT)])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have h1 := hcont hRH ((le_max_left _ _).trans hT) hδ_lo hδ_ub
  have h2 := hdisc hRH ((le_max_right _ _).trans hT) hδ_lo hδ_ub
  refine ⟨?_, ?_⟩
  · have h1' : (1 / T) * ∫ t in T..(2 * T),
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
        C_c * δ ^ (-(1 / 4 : ℝ)) := h1
    exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _))
  · rw [finsum_zeros_eq_toFinset_sum T (fun ρ =>
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)]
    have h2' : (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
        C_d * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by
      simpa [MicroWindow.SeamC.M_neg_half_hor, mul_assoc] using h2
    calc _ ≤ C_d * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := h2'
      _ ≤ C₁ * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C₁ * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := by ring

/-- **Headline Corollary 2 (Corollary 1.2 — Closed Endpoint `κ = 1/2` Gaussian Large Deviations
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
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          let highZeros : Set ℂ :=
            {ρ ∈ zeros |
              V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)}
          ((1 / T) * (MeasureTheory.volume
              {t ∈ Set.Icc T (2 * T) |
                V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)}).toReal ≤
            C₂ * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) ∧
          ((∑ᶠ ρ ∈ highZeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) /
              (∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤
            C₂ * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)))) := by
  obtain ⟨T_c, hTc, hcont⟩ := MicroWindow.Paper.cor2_endpoint_kappa_half_cont hc
  obtain ⟨T_d, hTd, hdisc⟩ := MicroWindow.Paper.cor2_endpoint_kappa_half_disc hc
  refine ⟨max T_c T_d, hTc.trans (le_max_left _ _), fun {κ₀} hκ₀ hκ₀_lt => ?_⟩
  obtain ⟨C_c, hCc, hc_bd⟩ := hcont hκ₀ hκ₀_lt
  obtain ⟨C_d, hCd, hd_bd⟩ := hdisc hκ₀ hκ₀_lt
  refine ⟨max C_c C_d, lt_of_lt_of_le hCc (le_max_left _ _),
    fun hRH {T δ V} hT hδ_lo hδ_ub hV_lo hV_hi => ?_⟩
  dsimp only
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
  · rw [finsum_filter_zeros_eq_toFinset_sum T (fun ρ =>
        V < Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)),
      finsum_Ncount_eq_cast T]
    calc _ ≤ C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) := by
          simpa [MicroWindow.SeamC.P_disc, MicroWindow.SeamC.W_delta, MicroWindow.SeamC.L_delta,
            Set.mem_ofPred_eq, mul_assoc] using h2
      _ ≤ max C_c C_d * ((Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) henv_nn
      _ = max C_c C_d * (Real.log (1 / δ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Real.log (1 / δ)) := by ring

/-- **Headline Corollary 3 (Corollary 1.3 — Subcritical `0 < k < 1/2` Discrete Horizontal
Negative Moments in Raw Mathlib Primitives, with `T₃(c)` Independent of `k`):**
Under `RiemannHypothesis` alone (zero simplicity or spacing assumptions on the zeros), for every
`c > 0`, there exists `T₃ ≥ 100` (**strictly independent of `k`**) such that for every
`k ∈ (0, 1/2)`, there exists `C₃ > 0` such that uniformly for all `T ≥ T₃` and all
`c / log T ≤ δ ≤ 1/2`:
`∑_{T < γ ≤ 2T} m(ρ) ‖ζ(1/2 + δ + i γ)‖^{-2k} ≤ C₃ T (log T) δ^{-k²}`. -/
theorem headline_subcritical_discrete_moments {c : ℝ} (hc : 0 < c) :
    ∃ T₃ : ℝ, (100 : ℝ) ≤ T₃ ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C₃ : ℝ, 0 < C₃ ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T₃ ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          (∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C₃ * T * Real.log T * δ ^ (-(k ^ 2))) := by
  obtain ⟨T₃, hT₃, hsub⟩ := MicroWindow.Paper.cor3_subcritical_disc hc
  refine ⟨T₃, hT₃, fun {k} hk₀ hk_lt => ?_⟩
  obtain ⟨C₃, hC₃, hbd⟩ := hsub hk₀ hk_lt
  refine ⟨C₃, hC₃, fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  dsimp only
  rw [finsum_zeros_eq_toFinset_sum T (fun ρ =>
    ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)))]
  exact hbd hRH hT hδ_lo hδ_ub

/-- **Supporting Engine (Proposition 2.1 — RH Rational Landau–Gonek MVT in Raw Mathlib Primitives):**
Under `RiemannHypothesis`, extending Gonek (1993) and Bui–Florea–Milinovich (2024) Thm. 3.1 to
reduced rational Dirichlet polynomials `H(t) = ∑_{(m, n) ∈ R(X₁, X₂)} c(m, n) (m / n)^{-i t}`
with diagonal energy `C₂ = ∑ ‖c(m, n)‖²`, there exists an absolute constant `C > 0` such that
for all `X₁, X₂ ≥ 1` and `T ≥ 10`:
`|∑_{T < γ ≤ 2T} m(ρ) ‖H(γ)‖² - (N(T, 2T) C₂ - (T/π) Shift)| ≤ C X₁ X₂^{3/2} (log(2 X₁ X₂ T))^{5/2} C₂`. -/
theorem headline_rh_rational_lg_mvt :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      let R := ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2)
      let H : ℝ → ℂ := fun t => ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
      let C₂ : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
      let zeros : Set ℂ :=
        {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
      let Ncount : ℝ := ∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
      let shift : ℝ :=
        ∑ q ∈ (Finset.Icc 2 (X₁ * X₂)).filter IsPrimePow,
          (Λ q / Real.sqrt (q : ℝ)) *
            (∑ r₁ ∈ R, ∑ r₂ ∈ R,
              if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re
      |(∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖H ρ.im‖ ^ 2) -
        (Ncount * C₂ - (T / Real.pi) * shift)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * C₂) := by
  obtain ⟨C, hC, hLG⟩ := MicroWindow.Paper.prop21_rational_lg_mvt
  refine ⟨C, hC, fun hRH X₁ X₂ T c hX₁ hX₂ hT => ?_⟩
  dsimp only
  rw [finsum_zeros_eq_toFinset_sum T (fun ρ =>
        ‖∑ r ∈ ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2),
          c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))‖ ^ 2),
      finsum_Ncount_eq_cast T]
  exact hLG hRH X₁ X₂ T c hX₁ hX₂ hT

end

/-! ## Concrete Instantiation Witness -/

/-- Concrete instantiation witness exercising all four raw-Mathlib showcase declarations at
explicit parameter values (`c = 1`, `δ = 1/2`, `κ₀ = 1/4`, `V = (1/2) log(1/(1/2))`, `k = 1/4`,
`X₁ = 3`, `X₂ = 2`, and a common height `T ≥ 100`) without discarding their `RiemannHypothesis`-
conditional `riemannZeta` and `finsum` zero-sum conclusions. This confirms all domain hypotheses
are jointly satisfiable and non-vacuous under `RiemannHypothesis`. -/
example :
    ∃ C₁ C₂ C₃ C T : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C ∧ (100 : ℝ) ≤ T ∧
      (RiemannHypothesis →
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        let highZeros : Set ℂ :=
          {ρ ∈ zeros |
            (1 / 2 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) <
              Real.log (‖riemannZeta (((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)}
        let Ncount : ℝ := ∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
        ((1 / T) * ∫ t in T..(2 * T),
            ‖riemannZeta (((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          C₁ * (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ))) ∧
        ((∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹) ≤
          C₁ * T * Real.log T * (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ))) ∧
        ((1 / T) * (MeasureTheory.volume
            {t ∈ Set.Icc T (2 * T) |
              (1 / 2 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) <
                Real.log (‖riemannZeta (((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)}).toReal ≤
          C₂ * (Real.log (1 / (1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((1 / 2 : ℝ) * Real.log (1 / (1 / 2 : ℝ))) ^ 2 / Real.log (1 / (1 / 2 : ℝ)))) ∧
        ((∑ᶠ ρ ∈ highZeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) / Ncount ≤
          C₂ * (Real.log (1 / (1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((1 / 2 : ℝ) * Real.log (1 / (1 / 2 : ℝ))) ^ 2 / Real.log (1 / (1 / 2 : ℝ)))) ∧
        ((∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^
              (-(2 * (1 / 4 : ℝ)))) ≤
          C₃ * T * Real.log T * (1 / 2 : ℝ) ^ (-((1 / 4 : ℝ) ^ 2))) ∧
        (let c : ℕ × ℕ → ℂ := fun r => if r = (1, 1) then 1 else 0
         let R := ((Finset.Icc 1 3) ×ˢ (Finset.Icc 1 2)).filter (fun r => Nat.Coprime r.1 r.2)
         let H : ℝ → ℂ := fun t => ∑ r ∈ R, c r * ((((r.1 : ℝ) / (r.2 : ℝ) : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
         let C₂e : ℝ := ∑ r ∈ R, ‖c r‖ ^ 2
         let shift : ℝ :=
           ∑ q ∈ (Finset.Icc 2 (3 * 2)).filter IsPrimePow,
             (Λ q / Real.sqrt (q : ℝ)) *
               (∑ r₁ ∈ R, ∑ r₂ ∈ R,
                 if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re
         |(∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖H ρ.im‖ ^ 2) -
           (Ncount * C₂e - (T / Real.pi) * shift)| ≤
           C * ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
             (Real.log (2 * ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * T)) ^ ((5 : ℝ) / 2) * C₂e)) := by
  obtain ⟨C₁, T₁, hC₁, hT₁, hthm1⟩ := headline_rh_critical_khalf_micro_window (c := 1) one_pos
  obtain ⟨T₂, hT₂, hcor2_all⟩ := headline_endpoint_kappa_half_large_deviations (c := 1) one_pos
  obtain ⟨C₂, hC₂, hcor2⟩ := hcor2_all (κ₀ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T₃, hT₃, hcor3_all⟩ := headline_subcritical_discrete_moments (c := 1) one_pos
  obtain ⟨C₃, hC₃, hcor3⟩ := hcor3_all (k := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hlg⟩ := headline_rh_rational_lg_mvt
  set T : ℝ := max (max T₁ T₂) T₃
  have hT_ge100 : (100 : ℝ) ≤ T := hT₃.trans (le_max_right _ _)
  have hT_ge1 : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT_ge2 : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT_ge3 : T₃ ≤ T := le_max_right _ _
  have he2 : Real.exp 2 < 100 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog_gt2 : (2 : ℝ) < Real.log T :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he2 hT_ge100)
  have hδ_lo : (1 : ℝ) / Real.log T ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hLδ_pos : (0 : ℝ) < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  refine ⟨C₁, C₂, C₃, C, T, hC₁, hC₂, hC₃, hC, hT_ge100, fun hRH => ?_⟩
  have ⟨h1c, h1d⟩ := hthm1 hRH hT_ge1 hδ_lo le_rfl
  have ⟨h2c, h2d⟩ := hcor2 hRH hT_ge2 hδ_lo le_rfl (by nlinarith) le_rfl
  have h3d := hcor3 hRH hT_ge3 hδ_lo le_rfl
  have hlg_inst := hlg hRH 3 2 T (fun r => if r = (1, 1) then 1 else 0)
    (by norm_num) (by norm_num) (by linarith)
  exact ⟨h1c, h1d, h2c, h2d, h3d, hlg_inst⟩

end MicroWindow.Headline
