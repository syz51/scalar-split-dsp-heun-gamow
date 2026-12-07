/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Core Definitions (`ScalarSplitDSP.Defs`)

Minimal, proof-free mathematical definitions shared between the proof-free specification files
(`Statement*.lean`) and the zero-`sorry` implementation (`Solution*.lean`). Every definition uses
standard Mathlib primitives (`ℝ`, `ContDiffOn`, `derivWithin`, `Real.sqrt`, `Real.exp`, `tsum`)
with zero custom axiom structures.
-/

set_option autoImplicit false

namespace ScalarSplitDSP

/-! ## 1. Scalar Split-Potential Dual Sonin–Pólya & 1D Prolate Spheroidal Wave Functions -/

/-- The quadrature-free Split-Potential Dual Sonin–Pólya Lyapunov functional
`ℳ_{t₀}(t) = ((P₊(t₀) + Λ) / (P₊(t) + Λ)) * (P(t) w(t)^2 + (w'(t))^2)`. -/
noncomputable def splitEnergy (P Pplus : ℝ → ℝ) (Λ t₀ : ℝ) (w w' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Pplus t₀ + Λ) / (Pplus t + Λ) * (P t * (w t) ^ 2 + (w' t) ^ 2)

/-- The Dual Sonin–Pólya transformed potential `P(t) = c^2 + (c^2 - χ)/(t^2 - 1) + 1/(t^2 - 1)^2`. -/
noncomputable def dualSoninPolyaP (c χ t : ℝ) : ℝ :=
  c ^ 2 + (c ^ 2 - χ) / (t ^ 2 - 1) + 1 / (t ^ 2 - 1) ^ 2

/-- Closed-form Dual Sonin–Pólya exterior constant `C_DSP(c, s)` from exact `2 × 2` matching
at `t₀ = √(1 + c⁻¹)`. -/
noncomputable def dualSoninPolyaConst (c s : ℝ) : ℝ :=
  Real.sqrt
    (1 - s + 1 / c +
      (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1))) /
        (2 * c ^ 2))

/-! ## 2. Four-Parameter Confluent Heun-Type Sturm–Liouville Equations -/

/-- Four-parameter confluent Heun-type potential `Q(t) = c^2 t^2 + γ t - χ + κ / t^2`. -/
noncomputable def heunQ (c χ γ κ t : ℝ) : ℝ :=
  c ^ 2 * t ^ 2 + γ * t - χ + κ / t ^ 2

/-- Turning-point threshold parameter `Δ = Q(1) = c^2 + γ - χ + κ`. -/
def heunDelta (c χ γ κ : ℝ) : ℝ :=
  c ^ 2 + γ - χ + κ

/-- Liouville-transformed potential `P(t) = Q(t) / (t^2 - 1) + 1 / (t^2 - 1)^2` for `w = √(t^2 - 1) ψ`. -/
noncomputable def heunP (c χ γ κ t : ℝ) : ℝ :=
  heunQ c χ γ κ t / (t ^ 2 - 1) + 1 / (t ^ 2 - 1) ^ 2

/-- Decreasing part `P₋(t)` of the canonical 4-parameter split. -/
noncomputable def heunPminus (c χ γ κ t : ℝ) : ℝ :=
  c ^ 2 + max γ 0 / (t + 1) + heunDelta c χ γ κ / (t ^ 2 - 1) +
    1 / (t ^ 2 - 1) ^ 2 + max (-κ) 0 / t ^ 2

/-- Increasing part `P₊(t) ≤ 0` of the canonical 4-parameter split. -/
noncomputable def heunPplus (γ κ t : ℝ) : ℝ :=
  -(max (-γ) 0 / (t + 1)) - max κ 0 / t ^ 2

/-- Dimensionless turning-point margin `σ = 1 - γ₋ / (2 c^2) - κ₊ / c^2`. -/
noncomputable def heunSigma (c γ κ : ℝ) : ℝ :=
  1 - max (-γ) 0 / (2 * c ^ 2) - max κ 0 / c ^ 2

/-- Exact `2 × 2` symmetric spectral matching ceiling `λ_max(u₀, q₀)` at `u₀ = t₀^2 - 1`. -/
noncomputable def heunLmax (u₀ q₀ : ℝ) : ℝ :=
  q₀ + (1 + 2 / u₀ + Real.sqrt ((1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₀)) / 2

/-- Closed-form Split-Potential DSP exterior decay constant `C_SDSP(c, χ, γ, κ; t₀)`. -/
noncomputable def heunSDSPConst (c χ γ κ t₀ : ℝ) : ℝ :=
  Real.sqrt (heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) / (heunPplus γ κ t₀ + c ^ 2))

/-- A regular `C²([1, ∞))` solution `ψ : ℝ → ℝ` of the 4-parameter confluent Heun-type
Sturm–Liouville ODE `((t^2 - 1) ψ')' + heunQ(t) ψ = 0` on `[1, ∞)`. -/
def SolvesConfluentHeunODE (c χ γ κ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)) ∧
    ∀ t ∈ Set.Ici (1 : ℝ),
      (t ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) t +
        2 * t * derivWithin ψ (Set.Ici 1) t + heunQ c χ γ κ t * ψ t = 0

/-! ## 3. Asymmetric Jacobi GPSWFs & Five-Parameter General Heun Equations -/

/-- Shifted Jacobi turning-point coefficient `Δ_{α,β} = c^2 - χ - (α + 1)(β + 1)/2`. -/
noncomputable def jacobiDeltaAB (c χ α β : ℝ) : ℝ :=
  c ^ 2 - χ - (α + 1) * (β + 1) / 2

/-- Liouville potential `P_{α,β}(t)` for `w = (t - 1)^((α+1)/2) (t + 1)^((β+1)/2) φ`. -/
noncomputable def jacobiP (c χ α β t : ℝ) : ℝ :=
  c ^ 2 + jacobiDeltaAB c χ α β / (t ^ 2 - 1) +
    (1 - α ^ 2) / (4 * (t - 1) ^ 2) + (1 - β ^ 2) / (4 * (t + 1) ^ 2)

/-- Decreasing part `P₋(t)` of the Asymmetric Jacobi Split-DSP potential. -/
noncomputable def jacobiPminus (c χ α β t : ℝ) : ℝ :=
  c ^ 2 + max (jacobiDeltaAB c χ α β) 0 / (t ^ 2 - 1) +
    max (1 - α ^ 2) 0 / (4 * (t - 1) ^ 2) + max (1 - β ^ 2) 0 / (4 * (t + 1) ^ 2)

/-- Increasing part `P₊(t) ≤ 0` of the Asymmetric Jacobi Split-DSP potential. -/
noncomputable def jacobiPplus (c χ α β t : ℝ) : ℝ :=
  -(max (-jacobiDeltaAB c χ α β) 0 / (t ^ 2 - 1)) -
    max (-(1 - α ^ 2)) 0 / (4 * (t - 1) ^ 2) - max (-(1 - β ^ 2)) 0 / (4 * (t + 1) ^ 2)

/-- A `C²([1, ∞))` solution `φ` of the Asymmetric Jacobi GPSWF equation (Karoui–Souabni eq. `(1)`):
`(t^2 - 1) φ'' + ((α + 1)(t + 1) + (β + 1)(t - 1)) φ' + (c^2 t^2 - χ) φ = 0` on `[1, ∞)`. -/
def SolvesAsymJacobiODE (c χ α β : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Set.Ici (1 : ℝ)) ∧
    ∀ t ∈ Set.Ici (1 : ℝ),
      (t ^ 2 - 1) * derivWithin (derivWithin φ (Set.Ici 1)) (Set.Ici 1) t +
        ((α + 1) * (t + 1) + (β + 1) * (t - 1)) * derivWithin φ (Set.Ici 1) t +
        (c ^ 2 * t ^ 2 - χ) * φ t = 0

/-- Closed-form Asymmetric Jacobi Split-DSP constant `C_Jac(c, χ, α, β; t₀)`. -/
noncomputable def jacobiSDSPConst (c χ α β t₀ : ℝ) : ℝ :=
  let p0 : ℝ := (t₀ - 1) ^ (α + 1) * (t₀ + 1) ^ (β + 1)
  let D0 : ℝ := (c ^ 2 * t₀ ^ 2 - χ) / (t₀ ^ 2 - 1)
  let δ0 : ℝ := (α + 1) / (2 * (t₀ - 1) ^ 2) + (β + 1) / (2 * (t₀ + 1) ^ 2)
  let r0 : ℝ := (α + 1) / (t₀ - 1) + (β + 1) / (t₀ + 1)
  let lam0 : ℝ := D0 + (δ0 + Real.sqrt (δ0 ^ 2 + r0 ^ 2 * D0)) / 2
  Real.sqrt (p0 * lam0 / (jacobiPplus c χ α β t₀ + c ^ 2))

/-- A `C²([x₀, ∞))` solution `u` of the 5-parameter General Heun ODE on `[x₀, ∞)` (`x₀ > a > 1`)
with Fuchs' relation `ε = apb - γ - δ + 1` and oscillatory exponents `α β = apb^2 / 4 + μ^2`. -/
def SolvesGeneralHeunODE (a q apb μ γ δ x₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Ici x₀) ∧
    let ε : ℝ := apb - γ - δ + 1
    let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
    ∀ x ∈ Set.Ici x₀,
      derivWithin (derivWithin u (Set.Ici x₀)) (Set.Ici x₀) x +
        (γ / x + δ / (x - 1) + ε / (x - a)) * derivWithin u (Set.Ici x₀) x +
        (ab * x - q) / (x * (x - 1) * (x - a)) * u x = 0

/-! ## 4. Hyperbolic Split-DSP, Modified Bessel `I₀` & Shifted Langer–`I₀` Gamow Envelopes -/

/-- Upper Hyperbolic Split-DSP functional `ℰ_up(t)`. -/
noncomputable def hypUpperEnergy (Q Qplus Φ : ℝ → ℝ) (Λp a : ℝ) (w w' : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-2 * Φ t) * ((Qplus a + Λp) / (Qplus t + Λp)) * (Q t * (w t) ^ 2 + (w' t) ^ 2)

/-- Lower Hyperbolic Split-DSP functional `ℰ_lo(t)`. -/
noncomputable def hypLowerEnergy (Q Qminus Φ : ℝ → ℝ) (Λm a : ℝ) (w w' : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (2 * Φ t) * ((Qminus a + Λm) / (Qminus t + Λm)) * (Q t * (w t) ^ 2 + (w' t) ^ 2)

/-- The `k`-th series term of the modified Bessel function `I₀(x)`. -/
noncomputable def besselI0Term (k : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)

/-- The `k`-th series term of the modified Bessel function `I₁(x)`. -/
noncomputable def besselI1Term (k : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- Modified Bessel function of the first kind of order `0`:
`I₀(x) = ∑_{k=0}^∞ (x / 2)^{2k} / (k!)²`. -/
noncomputable def besselI0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, besselI0Term k x

/-- Modified Bessel function of the first kind of order `1`:
`I₁(x) = ∑_{k=0}^∞ (x / 2)^{2k + 1} / (k! (k + 1)!)`. -/
noncomputable def besselI1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, besselI1Term k x

/-- Liouville–Green (WKB) amplitude factor `A(t) = Q(t)^{-1/4} = (√(√(Q t)))⁻¹`. -/
noncomputable def lgAmp (Q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (Q t)))⁻¹

/-- Liouville–Green (WKB) Schwarzian residual potential `5 (Q')² / (16 Q²) - Q'' / (4 Q)`. -/
noncomputable def lgSchwarzian (q q' q'' : ℝ) : ℝ :=
  5 * q' ^ 2 / (16 * q ^ 2) - q'' / (4 * q)

end ScalarSplitDSP
