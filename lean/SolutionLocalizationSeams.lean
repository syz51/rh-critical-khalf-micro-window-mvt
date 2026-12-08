/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.AlgebraicCore
import MicroWindow.Localization.Main
import MicroWindow.SeamAB.Main
import Mathlib.Tactic

/-!
# Certified Solution — Shard 2: Localized Mean Values & Multi-Scale Lower Barriers (`SolutionLocalizationSeams`)

Zero-`sorry`, zero-custom-axiom implementation of all seven theorems declared in
`StatementLocalizationSeams.lean`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.SeamC
open MicroWindow.Localization
open MicroWindow.SeamAB

namespace MicroWindow.Paper

noncomputable section

theorem lem31_bernstein_deriv :
    ∀ {Δ X : ℝ}, 10 ≤ Δ → 1 ≤ X → ∀ z : ℝ,
      let D := bfhBumpPoly Δ X
      let P := bfhBumpSq Δ X
      let d := D.natDegree
      |P.derivative.eval z| ≤
        (if z ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) +
        (if |z| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) +
        (if X < |z| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0) :=
  f141_localization_master.2.1

theorem prop32_localized_mvt_both {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q : ℕ → ℂ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T)) →
        (ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T) →
        1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
        (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactors ⊆ S_Q) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀) →
        (E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) ∧
        (RiemannHypothesis →
          E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :=
  (f141_seam_ab_master hc hB hC0).1

theorem prop33_seam_a_moment_tilt_both {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        let J := ⌊Real.log W⌋₊
        let x := T ^ ((J : ℝ) / W)
        let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
        let w₀ := W * M_val / (4 * (J : ℝ))
        (P_cont T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W)) ∧
        (RiemannHypothesis →
          P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W)) :=
  (f141_seam_ab_master hc hB hC0).2.1

theorem prop34_seam_b_multiscale_both {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        P_cont T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) ∧
        P_disc T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) :=
  (f141_seam_ab_master hc hB hC0).2.2

theorem lem_rational_lg_exponent_slack (δ_l L₂ L_T T : ℝ)
    (hδ : 0 < δ_l) (hT : 1 < T) :
    let a_l := 1 - 2 * δ_l - 5 * L₂ / L_T
    (a_l + (1 / 2 : ℝ) * δ_l) + (1 / 2 : ℝ) * δ_l = 1 - δ_l - 5 * L₂ / L_T
    ∧ (a_l + (1 / 2 : ℝ) * δ_l) + (3 / 2 : ℝ) * ((1 / 2 : ℝ) * δ_l) =
        1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T
    ∧ T ^ (a_l + (1 / 2 : ℝ) * δ_l) * (T ^ ((1 / 2 : ℝ) * δ_l)) ^ (3 / 2 : ℝ) =
        T ^ (1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T)
    ∧ T ^ (1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T) < T ^ (1 - 5 * L₂ / L_T) :=
  MicroWindow.rational_lg_exponent_slack δ_l L₂ L_T T hδ hT

theorem lem_moment_to_exp_and_split :
    (∀ (t μ : ℝ) (q : ℕ), 0 ≤ t → 0 < μ → 1 ≤ q →
      t ^ (2 * q) ≤ ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) * Real.exp (μ * t))
    ∧ (∀ (t h μ : ℝ) (q : ℕ), 0 ≤ t → 0 ≤ h → 0 < μ → 1 ≤ q →
      4 * (q : ℝ) * h * t ^ (2 * q - 1) ≤
        2 * Real.exp 1 * μ * h * ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
          Real.exp (μ * t))
    ∧ (∀ A_p A_m B_p B_m : ℝ,
      A_p * B_p - A_m * B_m =
        (A_p - A_m) * ((B_p + B_m) / 2) + ((A_p + A_m) / 2) * (B_p - B_m))
    ∧ (∀ w₀ C₁ z_l : ℝ, 0 < C₁ → 0 < z_l →
      (let μ := w₀ / (2 * C₁ * z_l ^ 2);
        -μ * w₀ + C₁ * z_l ^ 2 * (μ + μ ^ 2) ≤
          -w₀ ^ 2 / (8 * C₁ * z_l ^ 2) + (C₁ / 2) * z_l ^ 2)) :=
  MicroWindow.moment_to_exp_and_split_identity

theorem lem_multiscale_h_min_and_rj :
    (∀ c m : ℝ, 0 < c → 0 < m → c - 1 - c * Real.log c ≤ m - 1 - c * Real.log m)
    ∧ (∀ m : ℝ, 0 < m → (7 : ℝ) - 8 * Real.log 8 ≤ m - 1 - 8 * Real.log m)
    ∧ (∀ m : ℝ, 0 < m → (5 : ℝ) - 6 * Real.log 6 ≤ m - 1 - 6 * Real.log m)
    ∧ (∀ r J : ℕ, 1 ≤ r → r < J →
      (r + 1) * (J - r) = J + r * (J - 1 - r) ∧ J ≤ (r + 1) * (J - r)) :=
  MicroWindow.multiscale_h_min_and_rj_bound

end

end MicroWindow.Paper
