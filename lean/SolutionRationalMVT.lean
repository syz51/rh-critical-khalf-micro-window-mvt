/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.Main
import Mathlib.Tactic

/-!
# Certified Solution — Shard 1: RH Rational Landau–Gonek MVT (`SolutionRationalMVT`)

Zero-`sorry`, zero-custom-axiom implementation of Proposition 2.1 declared in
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

theorem prop21_rational_lg_mvt :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShiftSpec X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) :=
  f141_theorem3_rational_mvt.2.2.1

end

end MicroWindow.Paper
