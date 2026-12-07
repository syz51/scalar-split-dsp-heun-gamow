/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Four self-contained flagship scalar theorems stated **directly in raw Mathlib primitives**
(`ContDiffOn`, `derivWithin`, `HasDerivAt`, `MeasureTheory.intervalIntegral`, `Real.sqrt`,
`Real.cos`, `Real.cosh`) with zero custom wrapper definitions in the statements, so any external
auditor can verify the paper's flagship theorems in five minutes without even opening `Defs.lean`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace ScalarSplitDSP.Headline

/-- **Headline Theorem 1 (Uniform 1D Prolate Spheroidal Wave Function Exterior Decay `2.116 / t`):**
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

/-- **Headline Theorem 2 (Confluent Heun-Type Turning-Point Universal Ceilings: Simple `O(c^{-1/2})` & Double `O(c^{-1/3})`):**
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

/-- **Headline Theorem 3 (Bounded-Domain Whittaker–Hill Split-DSP Envelope):**
For any `b ≥ 0`, `c ≥ 0` with `a - b - 7 c > 0`, and any solution `w` of
`w''(v) + (a + b cos(2 v) + c cos(4 v)) w(v) = 0` on `[0, π / 2]`, every `v ∈ [0, π / 2]` obeys
`w(v)^2 ≤ ((a + b + c) w(0)^2 + w'(0)^2) / (a - b - 7 c)`. -/
theorem elementary_whittaker_hill_bound {a b c v : ℝ} {w w' : ℝ → ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hΛ : 0 < a - b - 7 * c) (hv : v ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt w' (-(a + b * Real.cos (2 * s) + c * Real.cos (4 * s)) * w s) s) :
    (w v) ^ 2 ≤ ((a + b + c) * (w 0) ^ 2 + (w' 0) ^ 2) / (a - b - 7 * c) :=
  whittaker_hill_sdsp_bound_c2 hb hc hΛ hv hw hw'

/-- **Headline Theorem 4 (Upgraded Closed-Form Slepian Gamow Tunneling Phase Bounds on Literal `intervalIntegral`):**
For every `c > 0`, `t_* > 1`, `θ_* > 0` with `cosh θ_* = t_*`, the genuine Lebesgue interval integral
`∫ θ in 0..θ_*, c √(t_*^2 - cosh^2 θ)` satisfies:
`(π / 4) c √(t_*^2 - 1) θ_* ≤ Φ(θ_*) ≤ min (c √(t_*^2 - 1) θ_*, (π / 2) c (t_*^2 - 1) / (√t_* + 1)) ≤ min (c t_* θ_*, (π / 2) c (t_*^2 - 1) / (√t_* + 1))`. -/
theorem elementary_slepian_gamow_phase_bounds {c ts θs : ℝ}
    (hc : 0 < c) (hts : 1 < ts) (hθs : 0 < θs) (hch : Real.cosh θs = ts) :
    (Real.pi / 4) * c * Real.sqrt (ts ^ 2 - 1) * θs ≤
      (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ∧
    (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ≤
      min (c * Real.sqrt (ts ^ 2 - 1) * θs)
        ((Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1)) ∧
    (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ≤
      min (c * ts * θs)
        ((Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1)) :=
  slepian_phase_closed_form_bounds hc hts hθs hch

end ScalarSplitDSP.Headline
