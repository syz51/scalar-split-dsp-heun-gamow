/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution
import Headline

/-!
# Axiom Audit Target (`ScalarSplitDSP.VerifyAxioms`)

Prints the exact Lean 4 axiom dependencies of all 14 Table-A comparator-verified specification
theorems, all 4 raw-Mathlib `Headline.lean` flagship theorems, and the auxiliary Remark
formalizations listed in Table B of `lean/INDEX.md`. Every declaration depends strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

-- Table A, Shard 1: Scalar Split-DSP, Confluent & General Heun, Asymmetric Jacobi (10)
#print axioms ScalarSplitDSP.sonin_polya_split_Icc_bound
#print axioms ScalarSplitDSP.heun_frobenius_regularity_and_E0_limit
#print axioms ScalarSplitDSP.heun_stage1_E0_le
#print axioms ScalarSplitDSP.heun_sdsp_exterior_decay_c2
#print axioms ScalarSplitDSP.heun_tp_ceilings_c2
#print axioms ScalarSplitDSP.dual_sonin_polya_exterior_decay_c2
#print axioms ScalarSplitDSP.jacobi_stage1_E0_le
#print axioms ScalarSplitDSP.jacobi_stage1_alpha_obstruction
#print axioms ScalarSplitDSP.jacobi_sdsp_exterior_decay_c2
#print axioms ScalarSplitDSP.general_heun_exterior_decay_c2

-- Table A, Shard 2: Hyperbolic Split-DSP & Shifted Langer–I₀ Gamow Bounds (4)
#print axioms ScalarSplitDSP.hyperbolic_sdsp_two_sided_bounds
#print axioms ScalarSplitDSP.gamow_langer_two_sided_c2
#print axioms ScalarSplitDSP.gamow_langer_sharp_I0_c2
#print axioms ScalarSplitDSP.slepian_phase_closed_form_bounds

-- Five-Minute Raw-Mathlib Showcase (4)
#print axioms ScalarSplitDSP.Headline.elementary_pswf_exterior_decay
#print axioms ScalarSplitDSP.Headline.elementary_confluent_heun_tp_ceilings
#print axioms ScalarSplitDSP.Headline.elementary_general_heun_exterior_decay
#print axioms ScalarSplitDSP.Headline.elementary_gamow_langer_two_sided

-- Table B / Auxiliary Remarks (excluded from Table A comparator counts)
#print axioms ScalarSplitDSP.heun_gamow_strict_increase_near_one
#print axioms ScalarSplitDSP.slepian_ball_gpswf_exterior_decay_c2
#print axioms ScalarSplitDSP.clifford_pswf_exterior_decay_c2
#print axioms ScalarSplitDSP.two_center_coulomb_h2plus_exterior_decay_c2
#print axioms ScalarSplitDSP.general_heun_inter_singularity_obstruction
#print axioms ScalarSplitDSP.whittaker_hill_sdsp_bound_c2
#print axioms ScalarSplitDSP.legendreP1_gamow_two_sided_bound
