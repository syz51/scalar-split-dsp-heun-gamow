# 1-to-1 Theorem Index (Printed PDF ↔ Lean 4 Declarations)

Every numbered theorem, proposition, and corollary in [`paper/scalar-split-dsp-heun-gamow.pdf`](../paper/scalar-split-dsp-heun-gamow.pdf), together with **Remark 6**, maps directly to comparator-verified Lean 4 declarations below (`22` comparator-checked declarations across two parallel shards plus `4` raw-Mathlib flagship theorems in [`Headline.lean`](Headline.lean)). All `26` declarations are checked in [`ScalarSplitDSP/VerifyAxioms.lean`](ScalarSplitDSP/VerifyAxioms.lean) to depend strictly on `[propext, Classical.choice, Quot.sound]`. (**Remark 11** is an explanatory scope and counterexample remark cross-checked in [`scripts/verify_flint.py`](../scripts/verify_flint.py), with its positive Legendre $`P_1`$ bracket also proved in `ScalarSplitDSP/Foundations/SturmWronskian.lean`.)

## Shard 1 — Scalar Split-DSP, Confluent & General Heun, Jacobi, Whittaker–Hill (`comparator-scalar.json`, 16 theorems)

| Printed PDF Result | Lean 4 Declaration (`ScalarSplitDSP.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Scalar Split-DSP) | `sonin_polya_split_Icc_bound` | `StatementScalar.lean` | `Foundations/VolterraGronwall.lean` |
| **Theorem 2(1)** (Confluent Heun-type Frobenius limit) | `heun_frobenius_regularity_and_E0_limit` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(1)** (Confluent Heun-type Stage-1 $`E_0 \le \psi(1)^2`$) | `heun_stage1_E0_le` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(2)** (Confluent Heun-type global decay) | `heun_sdsp_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(3)** (Simple & double TP ceilings) | `heun_tp_ceilings_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(4)** ($`\Delta < 0`$ strict-increase obstruction) | `heun_gamow_strict_increase_near_one` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(1)** (1D PSWF $`C_{\mathrm{DSP}}`$ & $`2.116/t`$) | `dual_sonin_polya_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(2)** (Ball Slepian GPSWF, dimension $d$) | `slepian_ball_gpswf_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(3)** (Clifford PSWF) | `clifford_pswf_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(4)** (Two-Center Coulomb $`H_2^+`$) | `two_center_coulomb_h2plus_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 4(1)** (Asymmetric Jacobi Stage-1 $`E_0`$) | `jacobi_stage1_E0_le` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 4(2)** (Sharp $`\alpha < -1/2`$ obstruction) | `jacobi_stage1_alpha_obstruction` | `StatementScalar.lean` | `Core/GeneralHeunAndGamow.lean` |
| **Theorem 4(3)** (Asymmetric Jacobi global decay) | `jacobi_sdsp_exterior_decay_c2` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 5** (General Heun $`s = \log x`$ constant) | `general_heun_exterior_decay_c2` | `StatementScalar.lean` | `Closure/GeneralHeunAndWhittakerHillClosure.lean` |
| **Remark 6** (Inter-singularity obstruction on $`(1, a)`$) | `general_heun_inter_singularity_obstruction` | `StatementScalar.lean` | `Core/GeneralHeunAndGamow.lean` |
| **Proposition 7** (Whittaker–Hill envelope) | `whittaker_hill_sdsp_bound_c2` | `StatementScalar.lean` | `Closure/GeneralHeunAndWhittakerHillClosure.lean` |

## Shard 2 — Hyperbolic Split-DSP & Shifted Langer–I₀ Gamow (`comparator-gamow.json`, 6 theorems)

| Printed PDF Result | Lean 4 Declaration (`ScalarSplitDSP.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Theorem 8** (Two-Sided Hyperbolic Split-DSP) | `hyperbolic_sdsp_two_sided_bounds` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Proposition 9** (Constant-Cap linear $`M = 0`$ bridge) | `constant_cap_linear_bridge` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Proposition 9** (Constant-Cap hyperbolic/linear Sturm bridge) | `constant_cap_sturm_bridge` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Theorem 10(1)** (Two-Sided Shifted Langer–$`I_0`$) | `gamow_langer_two_sided_c2` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Theorem 10(2)** (Conditional unweighted $`I_0(\Phi)`$ bound) | `gamow_langer_sharp_I0_c2` | `StatementGamow.lean` | `Closure/GamowSharpAndSlepianPhaseClosure.lean` |
| **Remark 11** (Scope & counterexamples for Thm. 10(2)) | *(Explanatory remark; cross-checked in `scripts/verify_flint.py`; positive Legendre $`P_1`$ bracket in `Foundations/SturmWronskian.lean`)* | — | — |
| **Theorem 12** (Upgraded Slepian Gamow phase bounds) | `slepian_phase_closed_form_bounds` | `StatementGamow.lean` | `Closure/GamowSharpAndSlepianPhaseClosure.lean` |

## Five-Minute Raw-Mathlib Showcase (`Headline.lean`, 4 theorems)

| Printed PDF Result | Raw-Mathlib Declaration (`ScalarSplitDSP.Headline.*`) | Zero Custom Defs? |
| :--- | :--- | :---: |
| **Corollary 3(1)** (1D PSWF uniform $`2.116/t`$) | `elementary_pswf_exterior_decay` | Yes |
| **Theorem 2(3)** (Confluent Heun-type simple & double TP ceilings) | `elementary_confluent_heun_tp_ceilings` | Yes |
| **Proposition 7** (Whittaker–Hill bounded-domain envelope) | `elementary_whittaker_hill_bound` | Yes |
| **Theorem 12** (Upgraded Slepian Gamow phase bounds) | `elementary_slepian_gamow_phase_bounds` | Yes |
