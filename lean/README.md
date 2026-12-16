# Lean 4 Formalization Guide (`lean/`)

This directory contains the end-to-end Mathlib-closed Lean 4 (`leanprover/lean4:v4.36.0`) formalization for [`paper/scalar-split-dsp-heun-gamow.pdf`](../paper/scalar-split-dsp-heun-gamow.pdf).

## Quick Five-Minute Audit Path

1. **[`Headline.lean`](Headline.lean):** Four flagship scalar theorems (1D PSWF uniform $`2.116/t`$, Confluent Heun-type turning-point ceilings, 6-parameter General Heun $`s = \log x`$ constant, and Two-Sided Shifted Langer–$`I_0`$ Gamow bracket) stated directly in raw Mathlib types (`ContDiffOn`, `derivWithin`, `HasDerivAt`, `MeasureTheory.intervalIntegral`, `tsum`, `Real.sqrt`, `Real.exp`, `Real.log`, `Real.sinh`, `Real.cosh`) with zero custom wrapper definitions.
2. **[`ScalarSplitDSP/Defs.lean`](ScalarSplitDSP/Defs.lean):** Minimal, proof-free mathematical definitions shared between the specifications and implementations.
3. **[`StatementScalar.lean`](StatementScalar.lean)** (`10` Table-A theorems) and **[`StatementGamow.lean`](StatementGamow.lean)** (`4` Table-A theorems): Proof-free specification modules verified against [`SolutionScalar.lean`](SolutionScalar.lean) and [`SolutionGamow.lean`](SolutionGamow.lean) inside `bwrap`-sandboxed `lake comparator`.
4. **[`INDEX.md`](INDEX.md):** 1-to-1 correspondence between every printed PDF result and its Lean 4 declaration, strictly split into **Table A (Original Results)** and **Table B (Known Classical Prerequisites & Auxiliary Remarks Formalized for Completeness)**.
5. **[`DEPARTURES.md`](DEPARTURES.md):** Complete audit of paper-vs.-Lean modeling conventions (**Bucket B = 0**).

## Module Architecture

- **`ScalarSplitDSP/Foundations/`:** Pure-Mathlib classical prerequisites (Table B) — `BesselI0.lean` (power-series $`I_0, I_1`$, derivatives, and Bessel–Liouville ODEs), `SturmWronskian.lean` (Sturm–Wronskian comparison on compact $`[a,b]`$ and half-open $`(a,b]`$ intervals), and `VolterraGronwall.lean` (Gronwall inequalities and finite-interval Split-DSP monotonicity `sonin_polya_split_Icc_bound`).
- **`ScalarSplitDSP/Core/`:** Algebraic and differential cores — `ScalarSplitDSP.lean` (4-parameter confluent Heun-type split, $`2 \times 2`$ spectral matching, simple and double turning-point ceilings at $`t_0 = \sqrt{1 + c^{-1}}`$ and $`t_0 = \sqrt{1 + 2 c^{-2/3}}`$), `ProlateExteriorDecay.lean` (1D PSWF constant monotonicity and $`2.116 / t`$ bound), and `GeneralHeunAndGamow.lean` (Asymmetric Jacobi, 6-parameter General Heun $`s = \log x`$ rational identity, hyperbolic Split-DSP derivatives, Langer–$`I_0`$ Riccati/Schwarzian inequalities, and Slepian phase integrand bounds).
- **`ScalarSplitDSP/Closure/`:** End-to-end $`C^2`$ ODE closures — `ScalarConfluentHeunClosure.lean`, `AsymJacobiClosure.lean`, `GeneralHeunAndWhittakerHillClosure.lean`, `HyperbolicAndGamowClosure.lean`, and `GamowSharpAndSlepianPhaseClosure.lean`.
- **`ScalarSplitDSP/VerifyAxioms.lean`:** Prints `#print axioms` for all `18` Table-A public declarations (`14` comparator-checked + `4` `Headline.lean`), confirming strict `[propext, Classical.choice, Quot.sound]` closure.
