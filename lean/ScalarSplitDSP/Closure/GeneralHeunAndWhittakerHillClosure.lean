/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import ScalarSplitDSP.Core.GeneralHeunAndGamow
import ScalarSplitDSP.Foundations.VolterraGronwall
import ScalarSplitDSP.Closure.ScalarConfluentHeunClosure

import ScalarSplitDSP.Defs
/-!
# End-to-End C² Closure for General Heun & Whittaker–Hill (Theorem 7, Remark 9)

Proves the General Heun `s = log x` non-asymptotic exterior bound and Whittaker–Hill bounded-domain
Split-DSP envelope end-to-end directly from standard Mathlib calculus and `sonin_polya_split_Icc_bound`:

1. `general_heun_exterior_decay_c2`: 6-parameter General Heun `s = log x` Euler–Liouville
   non-asymptotic constant directly from `SolvesGeneralHeunODE a q apb μ γ δ x₀ u`.
2. `whittaker_hill_sdsp_bound_c2`: Illustrative Whittaker–Hill `C²` Split-DSP example on `[0, π/2]`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace ScalarSplitDSP

/-! ## Part 1: 6-Parameter General Heun Euler–Liouville `s = log x` Rescue -/

/-- **Theorem 7 (6-Parameter General Heun Euler–Liouville `s = log x` Exterior Decay):**
For ANY `C²([x₀, ∞))` solution `u` of Maier's 6-parameter General Heun ODE (`1 < a < x₀`, `μ > 0`),
pulling back via `x = exp s` (`s₀ = log x₀`) and
`W(s) = exp((γ-1)/2 s) (exp s - 1)^{δ/2} (exp s - a)^{ε/2} u(exp s)` yields `W''(s) + P̃(s) W(s) = 0`
with `P̃ = P̃₋ + P̃₊` (`P̃₋ ≥ μ^2`, `P̃₋' ≤ 0`, `P̃₊' ≥ 0`). Whenever `P̃₊(s₀) + μ^2 > 0`, every `x ≥ x₀`
satisfies exact Frobenius exterior decay
`x^{γ-1} (x - 1)^δ (x - a)^ε u(x)^2 ≤ (P̃(s₀) W(s₀)^2 + W'(s₀)^2) / (P̃₊(s₀) + μ^2)`. -/
theorem general_heun_exterior_decay_c2 {a q apb μ γ δ x₀ x : ℝ} {u : ℝ → ℝ}
    (ha : 1 < a) (hx₀ : a < x₀) (_hμ : 0 < μ) (hx : x₀ ≤ x)
    (hsol : SolvesGeneralHeunODE a q apb μ γ δ x₀ u)
    (hD0 :
      let ε : ℝ := apb - γ - δ + 1
      let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
      let A1 : ℝ := δ * (2 - δ) / 4
      let Aa : ℝ := ε * (2 - ε) / 4
      let B1 : ℝ := (q - ab) / (a - 1) - γ * δ / 2 + δ * ε / (2 * (a - 1))
      let Ba : ℝ := (ab * a - q) / (a * (a - 1)) - γ * ε / (2 * a) - δ * ε / (2 * (a - 1))
      let c1 : ℝ := B1 + 2 * A1
      let c2 : ℝ := A1
      let c3 : ℝ := a ^ 2 * Ba + 2 * a * Aa
      let c4 : ℝ := a ^ 2 * Aa
      0 < -(max (-c1) 0 / (x₀ - 1) + max (-c2) 0 / (x₀ - 1) ^ 2 +
        max (-c3) 0 / (x₀ - a) + max (-c4) 0 / (x₀ - a) ^ 2) + μ ^ 2) :
    let ε : ℝ := apb - γ - δ + 1
    let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
    let A1 : ℝ := δ * (2 - δ) / 4
    let Aa : ℝ := ε * (2 - ε) / 4
    let B1 : ℝ := (q - ab) / (a - 1) - γ * δ / 2 + δ * ε / (2 * (a - 1))
    let Ba : ℝ := (ab * a - q) / (a * (a - 1)) - γ * ε / (2 * a) - δ * ε / (2 * (a - 1))
    let c1 : ℝ := B1 + 2 * A1
    let c2 : ℝ := A1
    let c3 : ℝ := a ^ 2 * Ba + 2 * a * Aa
    let c4 : ℝ := a ^ 2 * Aa
    let Ptilde : ℝ → ℝ := fun s =>
      μ ^ 2 + c1 / (Real.exp s - 1) + c2 / (Real.exp s - 1) ^ 2 +
        c3 / (Real.exp s - a) + c4 / (Real.exp s - a) ^ 2
    let Pplus : ℝ → ℝ := fun s =>
      -(max (-c1) 0 / (Real.exp s - 1) + max (-c2) 0 / (Real.exp s - 1) ^ 2 +
        max (-c3) 0 / (Real.exp s - a) + max (-c4) 0 / (Real.exp s - a) ^ 2)
    let W : ℝ → ℝ := fun s =>
      Real.exp ((γ - 1) / 2 * s) * (Real.exp s - 1) ^ (δ / 2) * (Real.exp s - a) ^ (ε / 2) * u (Real.exp s)
    let u' : ℝ → ℝ := derivWithin u (Set.Ici x₀)
    let W' : ℝ → ℝ := fun s =>
      Real.exp ((γ - 1) / 2 * s) * (Real.exp s - 1) ^ (δ / 2) * (Real.exp s - a) ^ (ε / 2) *
        (((γ - 1) / 2 + δ * Real.exp s / (2 * (Real.exp s - 1)) +
            ε * Real.exp s / (2 * (Real.exp s - a))) * u (Real.exp s) +
          Real.exp s * u' (Real.exp s))
    let s₀ : ℝ := Real.log x₀
    x ^ (γ - 1) * (x - 1) ^ δ * (x - a) ^ ε * (u x) ^ 2 ≤
      (Ptilde s₀ * (W s₀) ^ 2 + (W' s₀) ^ 2) / (Pplus s₀ + μ ^ 2) := by
  intro ε ab A1 Aa B1 Ba c1 c2 c3 c4 Ptilde Pplus W u' W' s₀
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  let s1 : ℝ := Real.log x
  have hs_le : s₀ ≤ s1 := Real.log_le_log hx₀_pos hx
  have ⟨hu_cont, hu'_cont, _, _, hderiv_gt⟩ := contDiffOn_Ici_two_props hsol.1
  let Pminus : ℝ → ℝ := fun s =>
    μ ^ 2 + max c1 0 / (Real.exp s - 1) + max c2 0 / (Real.exp s - 1) ^ 2 +
      max c3 0 / (Real.exp s - a) + max c4 0 / (Real.exp s - a) ^ 2
  have hpos_sub : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
    by_cases h : 0 ≤ r
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  have hP_eq : ∀ s : ℝ, Pminus s + Pplus s = Ptilde s := by
    intro s
    dsimp only [Pminus, Pplus, Ptilde]
    have h1 : max c1 0 / (Real.exp s - 1) - max (-c1) 0 / (Real.exp s - 1) = c1 / (Real.exp s - 1) := by
      rw [← sub_div, hpos_sub]
    have h2 : max c2 0 / (Real.exp s - 1) ^ 2 - max (-c2) 0 / (Real.exp s - 1) ^ 2 = c2 / (Real.exp s - 1) ^ 2 := by
      rw [← sub_div, hpos_sub]
    have h3 : max c3 0 / (Real.exp s - a) - max (-c3) 0 / (Real.exp s - a) = c3 / (Real.exp s - a) := by
      rw [← sub_div, hpos_sub]
    have h4 : max c4 0 / (Real.exp s - a) ^ 2 - max (-c4) 0 / (Real.exp s - a) ^ 2 = c4 / (Real.exp s - a) ^ 2 := by
      rw [← sub_div, hpos_sub]
    linarith
  have hexp_ge : ∀ s ∈ Set.Icc s₀ s1, x₀ ≤ Real.exp s := by
    intro s hs
    calc x₀ = Real.exp s₀ := (Real.exp_log hx₀_pos).symm
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
  have hD0_s0 : 0 < Pplus s₀ + μ ^ 2 := by
    dsimp only [Pplus, s₀]
    rwa [Real.exp_log hx₀_pos]
  have hD_all : ∀ s ∈ Set.Icc s₀ s1, 0 < Pplus s + μ ^ 2 := by
    intro s hs
    have hge := hexp_ge s hs
    have h1 : max (-c1) 0 / (Real.exp s - 1) ≤ max (-c1) 0 / (x₀ - 1) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by linarith) (by linarith)
    have h2 : max (-c2) 0 / (Real.exp s - 1) ^ 2 ≤ max (-c2) 0 / (x₀ - 1) ^ 2 :=
      div_le_div_of_nonneg_left (le_max_right _ _) (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have h3 : max (-c3) 0 / (Real.exp s - a) ≤ max (-c3) 0 / (x₀ - a) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by linarith) (by linarith)
    have h4 : max (-c4) 0 / (Real.exp s - a) ^ 2 ≤ max (-c4) 0 / (x₀ - a) ^ 2 :=
      div_le_div_of_nonneg_left (le_max_right _ _) (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    dsimp only [Pplus] at hD0_s0 ⊢
    rw [Real.exp_log hx₀_pos] at hD0_s0
    linarith
  have hPm_ge : ∀ s ∈ Set.Icc s₀ s1, μ ^ 2 ≤ Pminus s := by
    intro s hs
    have hge := hexp_ge s hs
    dsimp only [Pminus]
    have h1 : 0 ≤ max c1 0 / (Real.exp s - 1) := div_nonneg (le_max_right _ _) (by linarith)
    have h2 : 0 ≤ max c2 0 / (Real.exp s - 1) ^ 2 := div_nonneg (le_max_right _ _) (by positivity)
    have h3 : 0 ≤ max c3 0 / (Real.exp s - a) := div_nonneg (le_max_right _ _) (by linarith)
    have h4 : 0 ≤ max c4 0 / (Real.exp s - a) ^ 2 := div_nonneg (le_max_right _ _) (by positivity)
    linarith
  have hM_deriv_ioo : ∀ s ∈ Set.Ioo s₀ s1, ∃ d : ℝ,
      HasDerivAt (splitEnergy (fun r => Pminus r + Pplus r) Pplus (μ ^ 2) s₀ W W') d s ∧ d ≤ 0 := by
    intro s hs
    have hexp_gt : x₀ < Real.exp s := by
      calc x₀ = Real.exp s₀ := (Real.exp_log hx₀_pos).symm
        _ < Real.exp s := Real.exp_lt_exp.mpr hs.1
    set y : ℝ := Real.exp s
    have hy1 : 0 < y - 1 := by linarith
    have hya : 0 < y - a := by linarith
    have hy0 : 0 < y := Real.exp_pos s
    have hPm_d : HasDerivAt Pminus
        (-(max c1 0 * y / (y - 1) ^ 2 + 2 * max c2 0 * y / (y - 1) ^ 3 +
          max c3 0 * y / (y - a) ^ 2 + 2 * max c4 0 * y / (y - a) ^ 3)) s := by
      have de1 : HasDerivAt (fun r => Real.exp r - 1) y s := (Real.hasDerivAt_exp s).sub_const 1
      have dea : HasDerivAt (fun r => Real.exp r - a) y s := (Real.hasDerivAt_exp s).sub_const a
      have d1 := (hasDerivAt_const s (max c1 0)).fun_div de1 (ne_of_gt hy1)
      have d2 := (hasDerivAt_const s (max c2 0)).fun_div (de1.fun_pow 2) (pow_ne_zero 2 (ne_of_gt hy1))
      have d3 := (hasDerivAt_const s (max c3 0)).fun_div dea (ne_of_gt hya)
      have d4 := (hasDerivAt_const s (max c4 0)).fun_div (dea.fun_pow 2) (pow_ne_zero 2 (ne_of_gt hya))
      refine ((((hasDerivAt_const s (μ ^ 2)).fun_add d1).fun_add d2).fun_add d3).fun_add d4 |>.congr_deriv ?_
      dsimp only [y] at hy1 hya ⊢
      field_simp [ne_of_gt hy1, ne_of_gt hya]; ring
    have hPp_d : HasDerivAt Pplus
        (max (-c1) 0 * y / (y - 1) ^ 2 + 2 * max (-c2) 0 * y / (y - 1) ^ 3 +
          max (-c3) 0 * y / (y - a) ^ 2 + 2 * max (-c4) 0 * y / (y - a) ^ 3) s := by
      have de1 : HasDerivAt (fun r => Real.exp r - 1) y s := (Real.hasDerivAt_exp s).sub_const 1
      have dea : HasDerivAt (fun r => Real.exp r - a) y s := (Real.hasDerivAt_exp s).sub_const a
      have d1 := (hasDerivAt_const s (max (-c1) 0)).fun_div de1 (ne_of_gt hy1)
      have d2 := (hasDerivAt_const s (max (-c2) 0)).fun_div (de1.fun_pow 2) (pow_ne_zero 2 (ne_of_gt hy1))
      have d3 := (hasDerivAt_const s (max (-c3) 0)).fun_div dea (ne_of_gt hya)
      have d4 := (hasDerivAt_const s (max (-c4) 0)).fun_div (dea.fun_pow 2) (pow_ne_zero 2 (ne_of_gt hya))
      refine (((d1.fun_add d2).fun_add d3).fun_add d4).neg.congr_deriv ?_
      dsimp only [y] at hy1 hya ⊢
      field_simp [ne_of_gt hy1, ne_of_gt hya]; ring
    let g_fac : ℝ → ℝ := fun r =>
      Real.exp ((γ - 1) / 2 * r) * (Real.exp r - 1) ^ (δ / 2) * (Real.exp r - a) ^ (ε / 2)
    let L_fn : ℝ → ℝ := fun r =>
      (γ - 1) / 2 + δ * Real.exp r / (2 * (Real.exp r - 1)) + ε * Real.exp r / (2 * (Real.exp r - a))
    have hg_d : HasDerivAt g_fac (L_fn s * g_fac s) s := by
      have d_e : HasDerivAt (fun r => Real.exp ((γ - 1) / 2 * r))
          (Real.exp ((γ - 1) / 2 * s) * ((γ - 1) / 2)) s := by
        simpa using ((hasDerivAt_id' s).const_mul ((γ - 1) / 2)).exp
      have d_1 := ((Real.hasDerivAt_exp s).sub_const 1).rpow_const (p := δ / 2) (Or.inl (ne_of_gt hy1))
      have d_a := ((Real.hasDerivAt_exp s).sub_const a).rpow_const (p := ε / 2) (Or.inl (ne_of_gt hya))
      refine ((d_e.fun_mul d_1).fun_mul d_a).congr_deriv ?_
      have hr1 : (y - 1) ^ (δ / 2 - 1) = (y - 1) ^ (δ / 2) / (y - 1) := by
        rw [Real.rpow_sub hy1, Real.rpow_one]
      have hra : (y - a) ^ (ε / 2 - 1) = (y - a) ^ (ε / 2) / (y - a) := by
        rw [Real.rpow_sub hya, Real.rpow_one]
      rw [hr1, hra]
      dsimp only [L_fn, g_fac, y]
      field_simp [ne_of_gt hy1, ne_of_gt hya]
    have ⟨huy, hu'y⟩ := hderiv_gt y hexp_gt
    have hu_comp : HasDerivAt (fun r => u (Real.exp r)) (y * u' y) s := by
      refine (huy.comp s (Real.hasDerivAt_exp s)).congr_deriv ?_; ring
    have hu'_comp : HasDerivAt (fun r => u' (Real.exp r)) (y * derivWithin u' (Set.Ici x₀) y) s := by
      refine (hu'y.comp s (Real.hasDerivAt_exp s)).congr_deriv ?_; ring
    have hW_d : HasDerivAt W (W' s) s := by
      refine (hg_d.fun_mul hu_comp).congr_deriv ?_
      dsimp only [W', g_fac, L_fn, y]; ring
    have hL_d : HasDerivAt L_fn
        (-(δ * y / (2 * (y - 1) ^ 2)) - ε * a * y / (2 * (y - a) ^ 2)) s := by
      have de1 : HasDerivAt (fun r => 2 * (Real.exp r - 1)) (2 * y) s :=
        ((Real.hasDerivAt_exp s).sub_const 1).const_mul 2
      have dea : HasDerivAt (fun r => 2 * (Real.exp r - a)) (2 * y) s :=
        ((Real.hasDerivAt_exp s).sub_const a).const_mul 2
      have t1 := ((Real.hasDerivAt_exp s).const_mul δ).fun_div de1 (by positivity)
      have t2 := ((Real.hasDerivAt_exp s).const_mul ε).fun_div dea (by positivity)
      refine (((hasDerivAt_const s ((γ - 1) / 2)).fun_add t1).fun_add t2).congr_deriv ?_
      dsimp only [y] at hy1 hya ⊢
      field_simp [ne_of_gt hy1, ne_of_gt hya]; ring
    have hu''_eq : derivWithin u' (Set.Ici x₀) y =
        -((γ / y + δ / (y - 1) + ε / (y - a)) * u' y + (ab * y - q) / (y * (y - 1) * (y - a)) * u y) := by
      linarith [hsol.2 y (le_of_lt hexp_gt)]
    have hinner_d := (hL_d.fun_mul hu_comp).fun_add ((Real.hasDerivAt_exp s).fun_mul hu'_comp)
    have hW'_d : HasDerivAt W' (-(Pminus s + Pplus s) * W s) s := by
      rw [hP_eq s]
      refine (hg_d.fun_mul hinner_d).congr_deriv ?_
      rw [hu''_eq]
      have hel := general_heun_euler_liouville_split (a := a) (q := q) (apb := apb) (μ := μ)
        (γ := γ) (δ := δ) (x := y) (by linarith) (by linarith) (ne_of_gt hy0) (ne_of_gt hy1) (ne_of_gt hya)
      have hPtilde_eq : Ptilde s =
          y ^ 2 * (γ * (2 - γ) / 4 / y ^ 2 + δ * (2 - δ) / 4 / (y - 1) ^ 2 +
            ε * (2 - ε) / 4 / (y - a) ^ 2 + (-q / a + γ * δ / 2 + γ * ε / (2 * a)) / y +
            B1 / (y - 1) + Ba / (y - a)) - 1 / 4 := by
        simpa [Ptilde, c1, c2, c3, c4, A1, Aa, B1, Ba, ab, ε, y] using hel.symm
      rw [hPtilde_eq]
      dsimp only [W, g_fac, L_fn, B1, Ba, ab, ε]
      change (L_fn s * g_fac s) * (L_fn s * u y + y * u' y) +
          g_fac s * ((-(δ * y / (2 * (y - 1) ^ 2)) - ε * a * y / (2 * (y - a) ^ 2)) * u y +
            L_fn s * (y * u' y) + (y * u' y + y * (y * -((γ / y + δ / (y - 1) + ε / (y - a)) * u' y +
              (ab * y - q) / (y * (y - 1) * (y - a)) * u y)))) =
        -(y ^ 2 * (γ * (2 - γ) / 4 / y ^ 2 + δ * (2 - δ) / 4 / (y - 1) ^ 2 +
            ε * (2 - ε) / 4 / (y - a) ^ 2 + (-q / a + γ * δ / 2 + γ * ε / (2 * a)) / y +
            B1 / (y - 1) + Ba / (y - a)) - 1 / 4) * (g_fac s * u y)
      dsimp only [L_fn, B1, Ba, ab, ε]
      change (((γ - 1) / 2 + δ * y / (2 * (y - 1)) + (apb - γ - δ + 1) * y / (2 * (y - a))) * g_fac s) *
            (((γ - 1) / 2 + δ * y / (2 * (y - 1)) + (apb - γ - δ + 1) * y / (2 * (y - a))) * u y + y * u' y) +
          g_fac s * ((-(δ * y / (2 * (y - 1) ^ 2)) - (apb - γ - δ + 1) * a * y / (2 * (y - a) ^ 2)) * u y +
            ((γ - 1) / 2 + δ * y / (2 * (y - 1)) + (apb - γ - δ + 1) * y / (2 * (y - a))) * (y * u' y) +
            (y * u' y + y * (y * -((γ / y + δ / (y - 1) + (apb - γ - δ + 1) / (y - a)) * u' y +
              ((apb ^ 2 / 4 + μ ^ 2) * y - q) / (y * (y - 1) * (y - a)) * u y)))) =
        -(y ^ 2 * (γ * (2 - γ) / 4 / y ^ 2 + δ * (2 - δ) / 4 / (y - 1) ^ 2 +
            (apb - γ - δ + 1) * (2 - (apb - γ - δ + 1)) / 4 / (y - a) ^ 2 +
            (-q / a + γ * δ / 2 + γ * (apb - γ - δ + 1) / (2 * a)) / y +
            ((q - (apb ^ 2 / 4 + μ ^ 2)) / (a - 1) - γ * δ / 2 + δ * (apb - γ - δ + 1) / (2 * (a - 1))) / (y - 1) +
            (((apb ^ 2 / 4 + μ ^ 2) * a - q) / (a * (a - 1)) - γ * (apb - γ - δ + 1) / (2 * a) -
              δ * (apb - γ - δ + 1) / (2 * (a - 1))) / (y - a)) - 1 / 4) * (g_fac s * u y)
      have ha0 : a ≠ 0 := by linarith
      have ha1 : a - 1 ≠ 0 := by linarith
      field_simp [ha0, ha1, ne_of_gt hy0, ne_of_gt hy1, ne_of_gt hya]
      ring
    have hstep := split_dual_sonin_polya_deriv hPm_d hPp_d hW_d hW'_d
      (by
        have h1 : 0 ≤ max c1 0 * y / (y - 1) ^ 2 := div_nonneg (mul_nonneg (le_max_right _ _) (le_of_lt hy0)) (sq_nonneg _)
        have h2 : 0 ≤ 2 * max c2 0 * y / (y - 1) ^ 3 := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (le_of_lt hy0)) (by positivity)
        have h3 : 0 ≤ max c3 0 * y / (y - a) ^ 2 := div_nonneg (mul_nonneg (le_max_right _ _) (le_of_lt hy0)) (sq_nonneg _)
        have h4 : 0 ≤ 2 * max c4 0 * y / (y - a) ^ 3 := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (le_of_lt hy0)) (by positivity)
        linarith)
      (by
        have h1 : 0 ≤ max (-c1) 0 * y / (y - 1) ^ 2 := div_nonneg (mul_nonneg (le_max_right _ _) (le_of_lt hy0)) (sq_nonneg _)
        have h2 : 0 ≤ 2 * max (-c2) 0 * y / (y - 1) ^ 3 := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (le_of_lt hy0)) (by positivity)
        have h3 : 0 ≤ max (-c3) 0 * y / (y - a) ^ 2 := div_nonneg (mul_nonneg (le_max_right _ _) (le_of_lt hy0)) (sq_nonneg _)
        have h4 : 0 ≤ 2 * max (-c4) 0 * y / (y - a) ^ 3 := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (le_of_lt hy0)) (by positivity)
        linarith)
      (hPm_ge s (Ioo_subset_Icc_self hs)) (hD_all s (Ioo_subset_Icc_self hs)) hD0_s0
    exact ⟨_, hstep.1, hstep.2⟩
  have hM_cont : ContinuousOn (splitEnergy (fun r => Pminus r + Pplus r) Pplus (μ ^ 2) s₀ W W')
      (Set.Icc s₀ s1) := by
    have hexp_maps : MapsTo Real.exp (Set.Icc s₀ s1) (Set.Ici x₀) := fun s hs => hexp_ge s hs
    have hu_c : ContinuousOn (fun s => u (Real.exp s)) (Set.Icc s₀ s1) :=
      hu_cont.comp Real.continuous_exp.continuousOn hexp_maps
    have hu'_c : ContinuousOn (fun s => u' (Real.exp s)) (Set.Icc s₀ s1) :=
      hu'_cont.comp Real.continuous_exp.continuousOn hexp_maps
    have he1_ne : ∀ s ∈ Set.Icc s₀ s1, Real.exp s - 1 ≠ 0 := fun s hs => by linarith [hexp_ge s hs]
    have hea_ne : ∀ s ∈ Set.Icc s₀ s1, Real.exp s - a ≠ 0 := fun s hs => by linarith [hexp_ge s hs]
    have hc_e1 : ContinuousOn (fun s => Real.exp s - 1) (Set.Icc s₀ s1) :=
      Real.continuous_exp.continuousOn.sub continuousOn_const
    have hc_ea : ContinuousOn (fun s => Real.exp s - a) (Set.Icc s₀ s1) :=
      Real.continuous_exp.continuousOn.sub continuousOn_const
    have hPplus_c : ContinuousOn Pplus (Set.Icc s₀ s1) := by
      dsimp only [Pplus]
      exact (((continuousOn_const.div hc_e1 he1_ne).add
        (continuousOn_const.div (hc_e1.pow 2) (fun s hs => pow_ne_zero 2 (he1_ne s hs)))).add
        (continuousOn_const.div hc_ea hea_ne)).add
        (continuousOn_const.div (hc_ea.pow 2) (fun s hs => pow_ne_zero 2 (hea_ne s hs))) |>.neg
    have hPminus_c : ContinuousOn Pminus (Set.Icc s₀ s1) := by
      dsimp only [Pminus]
      exact (((continuousOn_const.add (continuousOn_const.div hc_e1 he1_ne)).add
        (continuousOn_const.div (hc_e1.pow 2) (fun s hs => pow_ne_zero 2 (he1_ne s hs)))).add
        (continuousOn_const.div hc_ea hea_ne)).add
        (continuousOn_const.div (hc_ea.pow 2) (fun s hs => pow_ne_zero 2 (hea_ne s hs)))
    have hg_c : ContinuousOn (fun s => Real.exp ((γ - 1) / 2 * s) *
        (Real.exp s - 1) ^ (δ / 2) * (Real.exp s - a) ^ (ε / 2)) (Set.Icc s₀ s1) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc_e1.rpow_const (fun s hs => Or.inl (he1_ne s hs)))).mul
        (hc_ea.rpow_const (fun s hs => Or.inl (hea_ne s hs)))
    have hW_c : ContinuousOn W (Set.Icc s₀ s1) := hg_c.mul hu_c
    have hW'_c : ContinuousOn W' (Set.Icc s₀ s1) := by
      dsimp only [W']
      have hL_c : ContinuousOn (fun s => (γ - 1) / 2 + δ * Real.exp s / (2 * (Real.exp s - 1)) +
          ε * Real.exp s / (2 * (Real.exp s - a))) (Set.Icc s₀ s1) :=
        (continuousOn_const.add ((continuousOn_const.mul Real.continuous_exp.continuousOn).div
          (continuousOn_const.mul hc_e1) (fun s hs => mul_ne_zero two_ne_zero (he1_ne s hs)))).add
          ((continuousOn_const.mul Real.continuous_exp.continuousOn).div
            (continuousOn_const.mul hc_ea) (fun s hs => mul_ne_zero two_ne_zero (hea_ne s hs)))
      exact hg_c.mul ((hL_c.mul hu_c).add (Real.continuous_exp.continuousOn.mul hu'_c))
    unfold splitEnergy
    exact (continuousOn_const.div (hPplus_c.add continuousOn_const)
      (fun s hs => ne_of_gt (hD_all s hs))).mul
      (((hPminus_c.add hPplus_c).mul (hW_c.pow 2)).add (hW'_c.pow 2))
  have hanti : AntitoneOn (splitEnergy (fun r => Pminus r + Pplus r) Pplus (μ ^ 2) s₀ W W')
      (Set.Icc s₀ s1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s1) hM_cont ?_ ?_
    · intro s hs; rw [interior_Icc] at hs; obtain ⟨_, hd, _⟩ := hM_deriv_ioo s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; obtain ⟨d, hd, hle⟩ := hM_deriv_ioo s hs
      rw [hd.deriv]; exact hle
  have hmono := hanti ⟨le_rfl, hs_le⟩ ⟨hs_le, le_rfl⟩ hs_le
  have hamp := split_dual_sonin_polya_amplitude_bound (hPm_ge s1 ⟨hs_le, le_rfl⟩)
    (hD_all s1 ⟨hs_le, le_rfl⟩) hD0_s0 hmono
  rw [hP_eq s₀] at hamp
  have hWs1_sq : (W s1) ^ 2 = x ^ (γ - 1) * (x - 1) ^ δ * (x - a) ^ ε * (u x) ^ 2 := by
    dsimp only [W, s1]
    rw [Real.exp_log hx_pos, mul_pow, mul_pow, mul_pow,
      ← Real.exp_nat_mul, show (2 : ℕ) * ((γ - 1) / 2 * Real.log x) = Real.log x * (γ - 1) by push_cast; ring,
      ← Real.rpow_def_of_pos hx_pos,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x - 1),
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x - a)]
    norm_num
  rwa [← hWs1_sq]

/-! ## Part 2: Whittaker–Hill & Darboux–Heun `sn²` Pullback -/

/-- **Theorem 2.3a (Whittaker–Hill `C²` Split-DSP Bound on `[0, π / 2]`):**
For ANY `C²([0, π / 2])` solution `w` of `w''(v) + (a + b cos(2 v) + c cos(4 v)) w(v) = 0`
with `b ≥ 0`, `c ≥ 0`, and `Λ := a - b - 7 c > 0`, every `v ∈ [0, π / 2]` satisfies
`w(v)^2 ≤ ((a + b + c) w(0)^2 + w'(0)^2) / (a - b - 7 c)`. -/
theorem whittaker_hill_sdsp_bound_c2 {a b c v : ℝ} {w w' : ℝ → ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hΛ : 0 < a - b - 7 * c) (hv : v ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt w' (-(a + b * Real.cos (2 * s) + c * Real.cos (4 * s)) * w s) s) :
    (w v) ^ 2 ≤ ((a + b + c) * (w 0) ^ 2 + (w' 0) ^ 2) / (a - b - 7 * c) := by
  let Pminus : ℝ → ℝ := fun s => (a + b + c) - (2 * b + 8 * c) * (Real.sin s) ^ 2
  let Pplus : ℝ → ℝ := fun s => 8 * c * (Real.sin s) ^ 4
  have hbd := (sonin_polya_split_Icc_bound (a := 0) (b := Real.pi / 2)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (Pminus := Pminus) (Pplus := Pplus)
    (Pminus' := fun s => -(2 * b + 8 * c) * (2 * Real.sin s * Real.cos s))
    (Pplus' := fun s => 32 * c * (Real.sin s) ^ 3 * Real.cos s)
    (w := w) (w' := w') (Λ := a - b - 7 * c)
    (fun s _ => by
      have hs2 : HasDerivAt (fun r => (Real.sin r) ^ 2) (2 * Real.sin s * Real.cos s) s := by
        refine ((Real.hasDerivAt_sin s).pow 2).congr_deriv ?_; ring
      refine ((hasDerivAt_const s (a + b + c)).fun_sub (hs2.const_mul (2 * b + 8 * c))).congr_deriv ?_
      ring)
    (fun s _ => by
      have hs4 : HasDerivAt (fun r => (Real.sin r) ^ 4) (4 * (Real.sin s) ^ 3 * Real.cos s) s := by
        refine ((Real.hasDerivAt_sin s).pow 4).congr_deriv ?_; ring
      refine (hs4.const_mul (8 * c)).congr_deriv ?_; ring)
    hw
    (fun s hs => by
      have h1 := hw' s hs
      rwa [whittaker_hill_trig_split a b c s] at h1)
    (fun s hs => by
      have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
      have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
      nlinarith [mul_nonneg hsin hcos])
    (fun s hs => by
      have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
      have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
      positivity)
    (fun s _ => (whittaker_hill_split_admissible hb hc hΛ).1)
    (fun s _ => (whittaker_hill_split_admissible hb hc hΛ).2)
    v hv).2
  simpa [Pminus, Pplus] using hbd

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (Whittaker–Hill `C²` Bound at `a = 30, b = 2, c = 2` on `[0, π / 2]`):**
Verifies `whittaker_hill_sdsp_bound_c2` cleanly on the trivial solution `w ≡ 0` with `Λ = 14 > 0`. -/
example : (0 : ℝ) ^ 2 ≤ ((30 + 2 + 2) * (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) / (30 - 2 - 7 * 2) :=
  whittaker_hill_sdsp_bound_c2 (a := 30) (b := 2) (c := 2) (v := Real.pi / 4)
    (w := fun _ => 0) (w' := fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (fun s _ => hasDerivAt_const s 0)
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))

end ScalarSplitDSP
