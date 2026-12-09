/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Headline

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom footprint of all 13 comparator-verified analytic declarations
(10 distinct new/extended results), all 4 raw-Mathlib showcase declarations, and
the 3 Table B known literature results formalized for completeness
(expected subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Shard 1: RH Rational Landau–Gonek MVT (Proposition 2.1)
#print axioms MicroWindow.Paper.prop21_rational_lg_mvt

-- Shard 2: Localized Mean Values & Multi-Scale Lower Barriers (Lemma 3.1, Propositions 3.2–3.4)
#print axioms MicroWindow.Paper.lem31_bernstein_deriv
#print axioms MicroWindow.Paper.prop32_localized_mvt_both
#print axioms MicroWindow.Paper.prop33_seam_a_moment_tilt_both
#print axioms MicroWindow.Paper.prop34_seam_b_multiscale_both

-- Shard 3: Fixed-Cutoff Holomorphic Tilt & Discrete Extreme Tail (Propositions 4.1, 4.3)
#print axioms MicroWindow.Paper.prop41_seam_c_cont
#print axioms MicroWindow.Paper.prop41_seam_c_disc
#print axioms MicroWindow.Paper.prop43_bfh_lemma71_tail_disc

-- Shard 4: Main Results (Theorem 1.1, Corollary 1.2, Corollary 1.3)
#print axioms MicroWindow.Paper.thm1_micro_window_cont
#print axioms MicroWindow.Paper.thm1_micro_window_disc
#print axioms MicroWindow.Paper.cor2_endpoint_kappa_half_cont
#print axioms MicroWindow.Paper.cor2_endpoint_kappa_half_disc
#print axioms MicroWindow.Paper.cor3_subcritical_disc

-- Raw-Mathlib referee showcase
#print axioms MicroWindow.Headline.headline_rh_critical_khalf_micro_window
#print axioms MicroWindow.Headline.headline_endpoint_kappa_half_large_deviations
#print axioms MicroWindow.Headline.headline_subcritical_discrete_moments
#print axioms MicroWindow.Headline.headline_rh_rational_lg_mvt

-- Table B: Known literature results formalized for completeness (axiom-audited, excluded from novel counts)
#print axioms MicroWindow.SeamC.bf_lemma22_pointwise_littlewood
#print axioms MicroWindow.SeamC.bfh_lemma71_tail_integral_cont
#print axioms MicroWindow.Main.f141_corollary4_subcritical_cont
