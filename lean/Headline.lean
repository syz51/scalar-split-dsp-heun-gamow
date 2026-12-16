/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Four self-contained flagship scalar theorems stated **directly in raw Mathlib primitives**
(`ContDiffOn`, `derivWithin`, `HasDerivAt`, `MeasureTheory.intervalIntegral`, `tsum`,
`Real.sqrt`, `Real.exp`, `Real.log`, `Real.sinh`, `Real.cosh`) with zero custom wrapper
definitions in the theorem signatures, so any external auditor can verify the paper's flagship
results in five minutes without even opening `Defs.lean`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace ScalarSplitDSP.Headline

/-- **Headline Theorem 1 (Uniform 1D Prolate Spheroidal Wave Function Exterior Decay `2.116 / t`, Corollary 4):**
For any `c ≥ 2`, `0 ≤ χ ≤ c^2`, and any `C²([1, ∞))` solution `ψ` of the prolate spheroidal ODE
`(t^2 - 1) ψ'' + 2 t ψ' + (c^2 t^2 - χ) ψ = 0` on `[1, ∞)`, every `t ≥ 2` obeys
`|ψ(t)| ≤ (2.116 / t) |ψ(1)|`. -/
theorem elementary_pswf_exterior_decay {c χ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ c ^ 2) (ht : 2 ≤ t)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)))
    (hode : ∀ x ∈ Set.Ici (1 : ℝ),
      (x ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) x +
        2 * x * derivWithin ψ (Set.Ici 1) x + (c ^ 2 * x ^ 2 - χ) * ψ x = 0) :
    |ψ t| ≤ (2116 : ℝ) / 1000 / t * |ψ 1| := by
  have hc_pos : 0 < c := by linarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  set s : ℝ := χ / c ^ 2
  have hs0 : 0 ≤ s := div_nonneg hχ0 (le_of_lt hc2_pos)
  have hs1 : s ≤ 1 := (div_le_one hc2_pos).mpr hχ1
  have hsol : SolvesConfluentHeunODE c (c ^ 2 * s) 0 0 ψ := by
    refine ⟨hψ_c2, fun x hx => ?_⟩
    have hq : heunQ c (c ^ 2 * s) 0 0 x = c ^ 2 * x ^ 2 - χ := by
      unfold heunQ
      have hcs : c ^ 2 * s = χ := mul_div_cancel₀ χ (ne_of_gt hc2_pos)
      rw [hcs]; ring
    rw [hq]; exact hode x hx
  exact (dual_sonin_polya_exterior_decay_c2 hc_pos hs0 hs1 (by linarith) hsol).2 hc ht

/-- **Headline Theorem 2 (Confluent Heun-Type Turning-Point Universal Ceilings, Theorem 2(3)):**
For any `c ≥ 2`, `γ ≤ 0`, `κ ≥ 0` with `σ = 1 - (-γ)/(2 c^2) - κ/c^2 ≥ 0`, critical turning point
`χ = c^2 + γ + κ`, and any `C²([1, ∞))` solution `ψ` of `((t^2 - 1) ψ')' + (c^2 t^2 + γ t - χ + κ / t^2) ψ = 0`:
for every `t > 1`, `|ψ(t)| ≤ 3 c^{-1/3} / √(t^2 - 1) · |ψ(1)|`, and whenever `σ > 0`,
`|ψ(t)| ≤ (2 / √(σ c)) / √(t^2 - 1) · |ψ(1)|`. -/
theorem elementary_confluent_heun_tp_ceilings {c γ κ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2) (ht : 1 < t)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)))
    (hode : ∀ x ∈ Set.Ici (1 : ℝ),
      (x ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) x +
        2 * x * derivWithin ψ (Set.Ici 1) x +
        (c ^ 2 * x ^ 2 + γ * x - (c ^ 2 + γ + κ) + κ / x ^ 2) * ψ x = 0) :
    |ψ t| ≤ 3 * c ^ (-(1 : ℝ) / 3) / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (0 < 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2 →
        |ψ t| ≤ (2 / Real.sqrt ((1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2) * c)) /
          Real.sqrt (t ^ 2 - 1) * |ψ 1|) := by
  have hσ_eq : heunSigma c γ κ = 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2 := by
    unfold heunSigma
    rw [max_eq_left (by linarith : 0 ≤ -γ), max_eq_left hκ]
  have hΔ : heunDelta c (c ^ 2 + γ + κ) γ κ = 0 := by unfold heunDelta; ring
  have hsol : SolvesConfluentHeunODE c (c ^ 2 + γ + κ) γ κ ψ := ⟨hψ_c2, hode⟩
  have h := heun_tp_ceilings_c2 hc hΔ hγ hκ (by rwa [hσ_eq]) ht hsol
  rwa [hσ_eq] at h

/-- **Headline Theorem 3 (Six-Parameter General Heun Non-Asymptotic Exterior Constant via `s = log x`, Theorem 7):**
For any `1 < a < x₀`, `μ > 0`, `q, apb, γ, δ : ℝ` (with Fuchs' relation `ε = apb - γ - δ + 1`
and oscillatory exponents `α β = apb^2 / 4 + μ^2`), and any `C²([x₀, ∞))` solution `u` of
Maier's canonical six-parameter General Heun ODE on `[x₀, ∞)`, whenever the Split-DSP denominator
`P̃₊(s₀) + μ^2 > 0`, every `x ≥ x₀` satisfies the explicit non-asymptotic Frobenius decay bound
`x^{γ-1} (x - 1)^δ (x - a)^ε u(x)^2 ≤ (P̃(s₀) W(s₀)^2 + W'(s₀)^2) / (P̃₊(s₀) + μ^2)`. -/
theorem elementary_general_heun_exterior_decay {a q apb μ γ δ x₀ x : ℝ} {u : ℝ → ℝ}
    (ha : 1 < a) (hx₀ : a < x₀) (hμ : 0 < μ) (hx : x₀ ≤ x)
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Ici x₀))
    (hode :
      let ε : ℝ := apb - γ - δ + 1
      let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
      ∀ y ∈ Set.Ici x₀,
        derivWithin (derivWithin u (Set.Ici x₀)) (Set.Ici x₀) y +
          (γ / y + δ / (y - 1) + ε / (y - a)) * derivWithin u (Set.Ici x₀) y +
          (ab * y - q) / (y * (y - 1) * (y - a)) * u y = 0)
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
      (Ptilde s₀ * (W s₀) ^ 2 + (W' s₀) ^ 2) / (Pplus s₀ + μ ^ 2) :=
  general_heun_exterior_decay_c2 ha hx₀ hμ hx ⟨hu_c2, hode⟩ hD0

/-- **Headline Theorem 4 (Two-Sided Shifted Langer–`I₀` Gamow Tunneling Enclosure, Theorem 11(1)):**
For any `θ_* > 0`, any positive decreasing concave potential `R̃(θ) = R(cosh θ)` on `[0, θ_*]`,
and any positive `C²` solution `ψ` of `((t^2 - 1) ψ')' - R(t) ψ = 0` on `(1, cosh θ_*]` with
`ψ(1) = 1` and continuous right-hand limits at `1⁺`, writing
`I₀(z) = ∑' k : ℕ, (z / 2)^{2k} / (k!)^2`, `Φ(θ) = ∫ s in 0..θ, √(R̃ s)`, and
`Θ(θ) = ∫ s in 0..θ, √(R̃ s + 1/3)`, every `θ ∈ (0, θ_*]` obeys the two-sided enclosure:
`√(Φ(θ) / (√(R̃(0)) sinh θ)) I₀(Φ(θ)) ≤ ψ(cosh θ) ≤ (R̃(θ) + 1/3)^{-1/4} √(Θ(θ) / sinh θ) I₀(Θ(θ))`. -/
theorem elementary_gamow_langer_two_sided
    {R Rtilde Rtilde' Rtilde'' ψ ψ' ψ'' : ℝ → ℝ} {θs : ℝ}
    (hθs : 0 < θs) (hR_eq : ∀ θ ∈ Icc 0 θs, Rtilde θ = R (Real.cosh θ))
    (hR_pos : ∀ θ ∈ Icc 0 θs, 0 < Rtilde θ)
    (hR_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Rtilde (Rtilde' θ) θ)
    (hR'_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Rtilde' (Rtilde'' θ) θ)
    (hR'_le : ∀ θ ∈ Icc 0 θs, Rtilde' θ ≤ 0)
    (hR''_le : ∀ θ ∈ Icc 0 θs, Rtilde'' θ ≤ 0)
    (hψ1 : ψ 1 = 1)
    (hψ_cont0 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ 1)))
    (hψ'_cont0 : Tendsto (fun θ => ψ' (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ' 1)))
    (hψ_pos : ∀ θ ∈ Ioc 0 θs, 0 < ψ (Real.cosh θ))
    (hψ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ (ψ' (Real.cosh θ)) (Real.cosh θ))
    (hψ'_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ' (ψ'' (Real.cosh θ)) (Real.cosh θ))
    (hode : ∀ θ ∈ Ioc 0 θs,
      ((Real.cosh θ) ^ 2 - 1) * ψ'' (Real.cosh θ) + 2 * Real.cosh θ * ψ' (Real.cosh θ) -
        R (Real.cosh θ) * ψ (Real.cosh θ) = 0) :
    ∀ θ ∈ Ioc 0 θs,
      let Φ : ℝ := ∫ s in (0 : ℝ)..θ, Real.sqrt (Rtilde s)
      let Θ : ℝ := ∫ s in (0 : ℝ)..θ, Real.sqrt (Rtilde s + 1 / 3)
      let I0 : ℝ → ℝ := fun z => ∑' k : ℕ, (z / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)
      Real.sqrt (Φ / (Real.sqrt (Rtilde 0) * Real.sinh θ)) * I0 Φ ≤ ψ (Real.cosh θ) ∧
      ψ (Real.cosh θ) ≤
        (Real.sqrt (Real.sqrt (Rtilde θ + 1 / 3)))⁻¹ * Real.sqrt (Θ / Real.sinh θ) * I0 Θ :=
  gamow_langer_two_sided_c2 hθs hR_eq hR_pos hR_d hR'_d hR'_le hR''_le
    hψ1 hψ_cont0 hψ'_cont0 hψ_pos hψ_d hψ'_d hode

end ScalarSplitDSP.Headline
