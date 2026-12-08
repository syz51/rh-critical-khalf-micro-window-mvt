/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.AlgebraicCore
import MicroWindow.RationalMVT.Main
import Mathlib.Tactic

/-!
# Certified Solution — Shard 1: Rational Mean Value Theorems (`SolutionRationalMVT`)

Zero-`sorry`, zero-custom-axiom implementation of all six theorems declared in
`StatementRationalMVT.lean`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MicroWindow.RationalMVT

namespace MicroWindow.Paper

noncomputable section

/-- Prime-power shift `Re(∑_{r₂ = q r₁, IsPrimePow q} c_{r₁} conj(c_{r₂}) Λ(q) / √q)`. -/
def ratShiftSpec (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 (X₁ * X₂)).filter IsPrimePow,
    (Λ q / Real.sqrt (q : ℝ)) *
      (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
        if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re

/-- Normalized discrete zero average `E₀[|H|²]` over nontrivial zeros with `T < γ ≤ 2T`. -/
def ratZeroAvgSpec (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ) : ℝ :=
  (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
    (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) / (Zeta23.Ncount T (2 * T) : ℝ)

theorem thm1_rational_mv_frequency_gap (m₁ m₂ n₁ n₂ X₁ X₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hX₁₁ : m₁ ≤ X₁) (hX₁₂ : m₂ ≤ X₁) (hX₂₁ : n₁ ≤ X₂) (hX₂₂ : n₂ ≤ X₂)
    (hne : m₁ * n₂ ≠ m₂ * n₁) :
    (1 : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ)) ≤
      |Real.log ((m₁ : ℝ) / (n₁ : ℝ)) - Real.log ((m₂ : ℝ) / (n₂ : ℝ))| :=
  MicroWindow.rational_mv_frequency_gap_lb m₁ m₂ n₁ n₂ X₁ X₂ hm₁ hm₂ hn₁ hn₂ hX₁₁ hX₁₂ hX₂₁ hX₂₂ hne

theorem thm1_rational_mv_mvt :
    ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ), 1 ≤ X₁ → 1 ≤ X₂ → 0 < T →
      |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - ratDiag X₁ X₂ c| ≤
        26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * ratDiag X₁ X₂ c :=
  f141_theorem3_rational_mvt.1

theorem thm1_steinhaus_second_moment :
    ∀ (M X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ), max X₁ X₂ ≤ M →
      ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 ∂(steinhausMeasure M) =
        ratDiag X₁ X₂ c :=
  f141_theorem3_rational_mvt.2.1

theorem thm1_rational_lg_mvt_Ncount :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShiftSpec X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) :=
  f141_theorem3_rational_mvt.2.2.1

theorem thm1_rational_lg_mvt_rvm :
    ∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → T_min ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        (T / (2 * Real.pi) * Zeta23.ell1 T * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShiftSpec X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) :=
  f141_theorem3_rational_mvt.2.2.2.1

theorem thm1_rational_lg_mvt_E0 :
    ∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧
      (∀ T : ℝ, T_min ≤ T → (T / (8 * Real.pi)) * Real.log T ≤ (Zeta23.Ncount T (2 * T) : ℝ)) ∧
      (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
        1 ≤ X₁ → 1 ≤ X₂ → T_min ≤ T →
        |ratZeroAvgSpec X₁ X₂ T c -
          (ratDiag X₁ X₂ c - (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShiftSpec X₁ X₂ c)| ≤
          C * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) *
            ratDiag X₁ X₂ c) :=
  f141_theorem3_rational_mvt.2.2.2.2

end

end MicroWindow.Paper
