# 1-to-1 Theorem Index (Printed PDF ↔ Lean 4 Declarations)

Every original numbered theorem, proposition, and corollary in [`paper/scalar-split-dsp-heun-gamow.pdf`](../paper/scalar-split-dsp-heun-gamow.pdf) maps 1-to-1 to comparator-verified Lean 4 declarations in **Table A** below (`14` comparator-checked declarations across two disjoint shards plus `4` raw-Mathlib flagship theorems in [`Headline.lean`](Headline.lean)). All `18` Table-A declarations are checked in [`ScalarSplitDSP/VerifyAxioms.lean`](ScalarSplitDSP/VerifyAxioms.lean) to depend strictly on `[propext, Classical.choice, Quot.sound]`.

Known classical prerequisites formalized from Mathlib for completeness and auxiliary Remark formalizations are listed separately in **Table B** and excluded from Table A novelty counts and `comparator-*.json`.

---

## Table A — Original Main Results & Substantive Propositions (14 Comparator-Verified Declarations)

### Shard 1 — Scalar Split-DSP, Confluent & General Heun, Asymmetric Jacobi (`comparator-scalar.json`, 10 declarations)

| Printed PDF Result | Lean 4 Declaration (`ScalarSplitDSP.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Proposition 1** (Scalar Split-DSP) | `sonin_polya_split_Icc_bound` | `StatementScalar.lean` | `Foundations/VolterraGronwall.lean` |
| **Theorem 2(1)** (Confluent Heun-type 3-regime Frobenius limit) | `heun_frobenius_regularity_and_E0_limit` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(1)** (Confluent Heun-type Stage-1 $`E_0 \le \psi(1)^2`$) | `heun_stage1_E0_le` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(2)** (Confluent Heun-type global decay) | `heun_sdsp_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(3)** (Simple & double TP ceilings) | `heun_tp_ceilings_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 4** (1D PSWF $`C_{\mathrm{DSP}}`$ & uniform $`2.116/t`$) | `dual_sonin_polya_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 6(1)** (Asymmetric Jacobi Stage-1 $`E_0 \le \varphi(1)^2`$) | `jacobi_stage1_E0_le` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 6(2)** (Sharp bulk $`\alpha < -1/2`$ obstruction on $`(1, 1+\varepsilon]`$ & $`E_0' > 0`$) | `jacobi_stage1_alpha_obstruction` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 6(3)** (Asymmetric Jacobi global decay) | `jacobi_sdsp_exterior_decay_c2` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 7** (6-parameter General Heun $`s = \log x`$ constant) | `general_heun_exterior_decay_c2` | `StatementScalar.lean` | `Closure/GeneralHeunAndWhittakerHillClosure.lean` |

### Shard 2 — Hyperbolic Split-DSP & Shifted Langer–I₀ Gamow (`comparator-gamow.json`, 4 declarations)

| Printed PDF Result | Lean 4 Declaration (`ScalarSplitDSP.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Proposition 10** (Two-Sided Hyperbolic Split-DSP) | `hyperbolic_sdsp_two_sided_bounds` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Theorem 11(1)** (Two-Sided Shifted Langer–$`I_0`$ bracket) | `gamow_langer_two_sided_c2` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Theorem 11(2)** (Conditional unweighted $`I_0(\Phi)`$ bound) | `gamow_langer_sharp_I0_c2` | `StatementGamow.lean` | `Closure/GamowSharpAndSlepianPhaseClosure.lean` |
| **Proposition 13** (Closed-form Slepian Gamow phase bounds) | `slepian_phase_closed_form_bounds` | `StatementGamow.lean` | `Closure/GamowSharpAndSlepianPhaseClosure.lean` |

### Five-Minute Raw-Mathlib Flagship Showcase (`Headline.lean`, 4 theorems)

| Printed PDF Result | Raw-Mathlib Declaration (`ScalarSplitDSP.Headline.*`) | Zero Custom Defs? |
| :--- | :--- | :---: |
| **Corollary 4** (1D PSWF uniform $`2.116/t`$) | `elementary_pswf_exterior_decay` | Yes |
| **Theorem 2(3)** (Confluent Heun-type simple & double TP ceilings) | `elementary_confluent_heun_tp_ceilings` | Yes |
| **Theorem 7** (6-parameter General Heun $`s = \log x`$ constant) | `elementary_general_heun_exterior_decay` | Yes |
| **Theorem 11(1)** (Two-Sided Shifted Langer–$`I_0`$ Gamow bracket) | `elementary_gamow_langer_two_sided` | Yes |

---

## Table B — Known / Classical Prerequisites & Auxiliary Remarks Formalized for Completeness

*(Excluded from Table A novel counts, `Statement*.lean`, and `comparator-*.json`.)*

### Classical Prerequisites Formalized from Mathlib for Completeness

| Classical Result & Attribution | Lean 4 Declaration (`ScalarSplitDSP.*`) | Proof Module |
| :--- | :--- | :--- |
| Sturm–Wronskian comparison on $`[a, b]`$ & $`(a, b]`$ (Known; Sturm, 1836; formalized for completeness) | `sturm_wronskian_comparison_Icc`, `sturm_wronskian_comparison_Ioc` | `Foundations/SturmWronskian.lean` |
| Modified Bessel $`I_0, I_1`$ power-series derivatives & Bessel–Liouville ODE (Known; Olver Ch. 10; formalized for completeness) | `hasDerivAt_besselI0`, `hasDerivAt_besselI1`, `hasDerivAt_besselLiouville`, `hasDerivAt_besselLiouvilleDeriv` | `Foundations/BesselI0.lean` |
| Differential & Volterra Gronwall inequalities (Known; formalized for completeness) | `diff_gronwall_le`, `volterra_gronwall_le` | `Foundations/VolterraGronwall.lean` |

### Auxiliary Remarks & Direct Parameter Specializations (Verified Internally, Excluded from Novel Counts)

| Printed PDF Remark | Lean 4 Declaration (`ScalarSplitDSP.*`) | Proof Module |
| :--- | :--- | :--- |
| **Remark 3** (Immediate $`\Delta < 0`$ strict increase near $`t = 1^+`$) | `heun_gamow_strict_increase_near_one` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Remark 5(1)** (Ball Slepian GPSWF direct instantiation) | `slepian_ball_gpswf_exterior_decay_c2` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Remark 5(2)** (Clifford PSWF direct instantiation) | `clifford_pswf_exterior_decay_c2` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Remark 5(3)** (Two-Center Coulomb $`H_2^+`$ direct instantiation) | `two_center_coulomb_h2plus_exterior_decay_c2` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Remark 8** (Inter-singularity pole blowup on $`(1, a)`$) | `general_heun_inter_singularity_obstruction` | `Core/GeneralHeunAndGamow.lean` |
| **Remark 9** (Illustrative bounded-domain Whittaker–Hill example) | `whittaker_hill_sdsp_bound_c2` | `Closure/GeneralHeunAndWhittakerHillClosure.lean` |
| **Remark 12** (Positive Legendre $`P_1`$ bracket; failures in `scripts/verify_flint.py`) | `legendreP1_gamow_two_sided_bound` | `Foundations/SturmWronskian.lean` |
