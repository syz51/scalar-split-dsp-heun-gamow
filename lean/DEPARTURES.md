# Paper-vs.-Lean Departures and Modeling Notes

This document classifies every subtle difference in notation, quantifier formulation, or mathematical encoding between the manuscript [`paper/scalar-split-dsp-heun-gamow.pdf`](../paper/scalar-split-dsp-heun-gamow.pdf) and the Lean 4 specification files ([`StatementScalar.lean`](StatementScalar.lean), [`StatementGamow.lean`](StatementGamow.lean), [`Headline.lean`](Headline.lean)).

## Bucket A — Inherent Equivalent Mathlib Representation Choices

None of these items weaken the mathematical content of any theorem; each reflects standard Mathlib API conventions.

1. **One-sided derivatives at endpoints (`derivWithin` on `Set.Ici 1` / `Set.Ici x₀`):**
   Where the manuscript writes $`C^2([1, \infty))`$ and ordinary derivatives $`\psi', \psi''`$, the Lean 4 ODE predicates (`SolvesConfluentHeunODE`, `SolvesAsymJacobiODE`, `SolvesGeneralHeunODE`) use `ContDiffOn ℝ 2 ψ (Set.Ici 1)` and `derivWithin ψ (Set.Ici 1)`. On the open interior $`(1, \infty)`$, `derivWithin` agrees identically with the classical derivative `deriv`; at the boundary endpoint $1$, `derivWithin` captures the right-hand derivative without requiring an artificial extension to $`(1 - \varepsilon, \infty)`$.

2. **Explicit `HasDerivAt` derivative witnesses on compact intervals (Theorems 1, 8, 10, Propositions 7, 9):**
   On compact or half-open intervals (`sonin_polya_split_Icc_bound`, `whittaker_hill_sdsp_bound_c2`, `hyperbolic_sdsp_two_sided_bounds`, `constant_cap_linear_bridge`, `constant_cap_sturm_bridge`, `gamow_langer_two_sided_c2`, `gamow_langer_sharp_I0_c2`), Lean quantifies over explicit `HasDerivAt` derivative functions (e.g., `w, w'` with `HasDerivAt w (w' t) t` and `HasDerivAt w' (-(Pminus t + Pplus t) * w t) t`). Any $`C^2([a, b])`$ solution extends outside $`[a, b]`$ by its quadratic Taylor polynomial with identical values and derivatives on $`[a, b]`$, so two-sided endpoint `HasDerivAt` is mathematically equivalent without weakening. For Theorem 1, `sonin_polya_split_Icc_bound` exports monotonicity $`\mathcal{M}_{t_0}(t) \le \mathcal{M}_{t_0}(t_0)`$ and the amplitude bound directly, while the intermediate derivative inequality $`\mathcal{M}_{t_0}'(s) \le 0`$ is proved internally as `split_dual_sonin_polya_deriv` in `Core/ScalarSplitDSP.lean`.

3. **Exact rational constant `2116 / 1000` in 1D PSWF (Corollary 3(1) and `Headline.lean`):**
   The uniform bound $`2.116 / t`$ for $`c \ge 2, t \ge 2`$ is stated in Lean as `(2116 : ℝ) / 1000 / t * |ψ 1|` using exact rational arithmetic with zero floating-point literals. The 60-digit FLINT/Arb verification script independently confirms the worst-case value at $`(c, s, t) = (2, 0, 2)`$ is $`2.1153745847\ldots < 2.116`$.

4. **General Heun real parameterization (Theorem 5):**
   In Maier's notation, the exponents at infinity are $`\alpha, \beta`$ with $`\alpha\beta = (\alpha + \beta)^2/4 + \mu^2`$ ($`\mu > 0`$) and Fuchs' relation $`\varepsilon = \alpha + \beta - \gamma - \delta + 1`$. Because $`\alpha, \beta`$ are complex conjugates when $`\mu > 0`$ while the ODE coefficients depend solely on the real sum `apb = α + β` and real frequency `μ > 0`, `SolvesGeneralHeunODE` parameterizes the ODE directly over real `(a q apb μ γ δ : ℝ)`. The concluded bound $`x^{\gamma-1}(x-1)^\delta(x-a)^\varepsilon u(x)^2 \le C(s_0)`$ is equivalent to $`u(x) = O(x^{-(\gamma - 1 + \delta + \varepsilon)/2}) = O(x^{-\mathrm{apb}/2})`$ by Fuchs' relation.

5. **Literal Lebesgue `intervalIntegral` for Gamow and Slepian phase integrals (Theorems 10 and 12):**
   `gamow_langer_two_sided_c2`, `gamow_langer_sharp_I0_c2`, `slepian_phase_closed_form_bounds`, and `Headline.elementary_slepian_gamow_phase_bounds` are all stated directly on Mathlib's literal Lebesgue `MeasureTheory.intervalIntegral` (`∫ s in (0 : ℝ)..θ, ...`) with zero abstract antiderivative proxies.

6. **Independent numerical cross-checks (`scripts/verify_flint.py`):**
   No Lean theorem depends on Python, FLINT, or SymPy. `scripts/verify_flint.py` is an independent 60-digit Arb and exact SymPy companion script reproducing Tables 2–3, the exact algebraic splitting identities, and the Remark 11 counterexamples.

## Bucket B — Avoidable Statement Weakenings or Omitted Bounds

**None (`Bucket B = 0`).** Every numbered theorem, proposition, and corollary in the manuscript (plus Remark 6)—including the reconciled double turning-point matching radius $`t_0 = \sqrt{1 + 2 c^{-2/3}}`$ in Theorem 2(3), the explicit rapid-decay hypothesis $`\theta g^2 + 2 g g' \le 0`$ in Theorem 10(2), and the upgraded $`\min(c\sqrt{t_*^2-1}\,\theta_*, \frac{\pi}{2} c \frac{t_*^2-1}{\sqrt{t_*}+1})`$ and $`\min(c t_* \theta_*, \frac{\pi}{2} c \frac{t_*^2-1}{\sqrt{t_*}+1})`$ Slepian phase upper bounds in Theorem 12—is formally proved end-to-end in Lean 4 without weakening. (Explanatory Remark 11 is cross-checked in `scripts/verify_flint.py`, with its positive Legendre $`P_1`$ bracket also proved in `Foundations/SturmWronskian.lean`.)
