/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Headline

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom footprint of all 28 comparator-verified theorems and all 4 raw-Mathlib
headline theorems (expected subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Shard 1: Rational MVT
#print axioms MicroWindow.Paper.thm1_rational_mv_frequency_gap
#print axioms MicroWindow.Paper.thm1_rational_mv_mvt
#print axioms MicroWindow.Paper.thm1_steinhaus_second_moment
#print axioms MicroWindow.Paper.thm1_rational_lg_mvt_Ncount
#print axioms MicroWindow.Paper.thm1_rational_lg_mvt_rvm
#print axioms MicroWindow.Paper.thm1_rational_lg_mvt_E0

-- Shard 2: Localized Mean Values & Multi-Scale Lower Barriers
#print axioms MicroWindow.Paper.lem31_bernstein_deriv
#print axioms MicroWindow.Paper.prop32_localized_mvt_both
#print axioms MicroWindow.Paper.prop33_seam_a_moment_tilt_both
#print axioms MicroWindow.Paper.prop34_seam_b_multiscale_both
#print axioms MicroWindow.Paper.lem_rational_lg_exponent_slack
#print axioms MicroWindow.Paper.lem_moment_to_exp_and_split
#print axioms MicroWindow.Paper.lem_multiscale_h_min_and_rj

-- Shard 3: Seam (c) & Extreme Tails
#print axioms MicroWindow.Paper.lem_seam_c_case_a_slope_and_taylor
#print axioms MicroWindow.Paper.prop41_seam_c_cont
#print axioms MicroWindow.Paper.prop41_seam_c_disc
#print axioms MicroWindow.Paper.prop_bf_lemma22_pointwise_littlewood
#print axioms MicroWindow.Paper.prop_bfh_lemma71_tail_cont
#print axioms MicroWindow.Paper.prop_bfh_lemma71_tail_disc

-- Shard 4: Headline Micro-Window Moments & Endpoint κ = 1/2
#print axioms MicroWindow.Paper.thm2_micro_window_cont
#print axioms MicroWindow.Paper.thm2_micro_window_disc
#print axioms MicroWindow.Paper.thm2_micro_window_Jhor
#print axioms MicroWindow.Paper.cor3_endpoint_kappa_half_cont
#print axioms MicroWindow.Paper.cor3_endpoint_kappa_half_disc
#print axioms MicroWindow.Paper.cor4_subcritical_cont
#print axioms MicroWindow.Paper.cor4_subcritical_disc
#print axioms MicroWindow.Paper.cor4_subcritical_Jhor
#print axioms MicroWindow.Paper.lem_range2_fubini_and_endpoint_algebra

-- Headline raw-Mathlib showcase
#print axioms MicroWindow.Headline.headline_rational_mv_and_lg_mvt
#print axioms MicroWindow.Headline.headline_rh_critical_khalf_micro_window
#print axioms MicroWindow.Headline.headline_endpoint_kappa_half_large_deviations
#print axioms MicroWindow.Headline.headline_subcritical_moments
