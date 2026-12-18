# Scalar Split-Potential Dual Sonin–Pólya Theory: Confluent and General Heun Exterior Decay and Two-Sided Shifted Langer–I₀ Gamow Tunneling Bounds

[![Verification](https://github.com/syz51/scalar-split-dsp-heun-gamow/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/scalar-split-dsp-heun-gamow/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24945381.svg)](https://doi.org/10.5281/zenodo.24945381)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.03112-0969da.svg)](https://hexagonmath.org/2612.03112)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/scalar-split-dsp-heun-gamow.pdf)** · **Hexagon:** [hexagon:2612.03112](https://hexagonmath.org/2612.03112) · **[Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.24945381)** · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementScalar.lean`](lean/StatementScalar.lean) / [`lean/StatementGamow.lean`](lean/StatementGamow.lean)), and 60-digit FLINT / SymPy verification suite.

> **Companion note:** This repository is the focused scalar companion paper developed from the archival multi-part preprint [`syz51/split-dual-sonin-polya-heun`](https://github.com/syz51/split-dual-sonin-polya-heun) ([DOI: 10.5281/zenodo.24867611](https://doi.org/10.5281/zenodo.24867611), Palomar `PALOMAR-2026-12-06-000071`). The noncommutative matrix canonical-system, Matrix Confluent Heun, and Matrix Schrödinger Jost theory is published separately in companion Paper B ([`syz51/matrix-split-dsp-canonical-heun`](https://github.com/syz51/matrix-split-dsp-canonical-heun)).

---

## Main Results (Table A — Original Results)

| Result | Equation / Regime | Explicit Bound or Obstruction |
| :--- | :--- | :--- |
| **Proposition 1** | Scalar $`w'' + (P_- + P_+) w = 0`$ | Quadrature-free algebraic integrating factor: $`\mathcal{M}_{t_0}(t) = \frac{P_+(t_0)+\Lambda}{P_+(t)+\Lambda}(P w^2 + (w')^2)`$ is nonincreasing |
| **Theorem 2** | 4-parameter confluent Heun-type ODE on $`[1,\infty)`$ | 3-regime Frobenius limit and Stage-1 Sonin–Pólya monotonicity; global decay $`C_{\mathrm{SDSP}}/\sqrt{t^2-1}`$; universal turning-point ceilings $`2/\sqrt{\sigma c}`$ (simple) and $`3 c^{-1/3}`$ (double, at $`t_0 = \sqrt{1 + 2 c^{-2/3}}`$) |
| **Corollary 4** | 1D PSWF (with ball Slepian GPSWF, Clifford PSWF, and $`H_2^+`$ specializations in Remark 5) | Explicit $`C_{\mathrm{DSP}}(c,s)`$ and uniform $`2.116 / t`$ ($`c, t \ge 2`$) for 1D PSWFs (disclosing bulk $`O(\sqrt{c})`$ loss for $`s < 1`$ and $`1.5\text{--}2.6\times`$ turning-point constant factors) |
| **Theorem 6** | Asymmetric Jacobi GPSWFs | Global $`O((t-1)^{-(\alpha+1)/2}(t+1)^{-(\beta+1)/2})`$ decay for $`\alpha \ge -1/2`$ ($`\beta \ge -1/2`$ or $`\chi \ge 0`$); sharp bulk ($`\Delta > 0`$) Stage-1 obstruction on $`(1, 1+\varepsilon]`$ with $`E_0'(t) > 0`$ and $`E_0(t) > \varphi(1)^2`$ for $`-1 < \alpha < -1/2`$ |
| **Theorem 7** | 6-parameter General Heun via $`s = \log x`$ | Explicit non-asymptotic constant on $`[x_0, \infty)`$ for classical Frobenius decay (with inter-singularity obstruction on $`(1,a)`$ in Remark 8 and Whittaker–Hill vs. Gronwall comparison in Remark 9) |
| **Proposition 10** | Forbidden zone $`w'' = (Q_- + Q_+) w`$ | Two-sided Hyperbolic Split-DSP ($`\mathcal{E}_{\mathrm{up}}`$ nonincreasing, $`\mathcal{E}_{\mathrm{lo}}`$ nondecreasing) |
| **Theorem 11** | Forbidden-zone Gamow $`Q = -R < 0`$ | Unconditional two-sided Shifted Langer–$`I_0`$ bracket for concave decreasing $`\widetilde{R}`$; conditional unweighted $`I_0(\Phi) \le \psi`$ lower bound under rapid potential decay $`\theta g^2 + 2 g g' \le 0`$ (restricting Slepian PSWFs to $`1 < t_* \le \sqrt{3}`$, with concrete failures disclosed in Remark 12) |
| **Proposition 13** | Slepian Gamow tunneling phase | Closed-form bracket $`\frac{\pi}{4} c \sqrt{t_*^2-1}\,\theta_* \le \Phi(\theta_*) \le \min(c\sqrt{t_*^2-1}\,\theta_*, \frac{\pi}{2} c \frac{t_*^2-1}{\sqrt{t_*}+1})`$ with exact large $`t_*`$ scaling $`O(c t_* \ln(2 t_*))`$ |

---

## Repository Layout

```text
scalar-split-dsp-heun-gamow/
├── .github/workflows/
│   ├── verify.yml                    # Path-filtered 5-kernel 3-language Lean 4 CI
│   └── verify-paper-flint.yml        # Path-filtered FLINT / SymPy + Tectonic PDF CI
├── .zenodo.json                      # Plain-text Unicode preprint metadata + ORCID
├── CITATION.cff                      # Citation metadata (MIT, ORCID)
├── LICENSE                           # MIT (code/Lean) / CC-BY-4.0 (manuscript)
├── README.md                         # Overview, main results, layout, disclosure
├── REFERENCES.md                     # Primary-source verification & prior-art log
├── paper/
│   ├── scalar-split-dsp-heun-gamow.tex
│   ├── references.bib
│   └── scalar-split-dsp-heun-gamow.pdf
├── lean/
│   ├── lean-toolchain                # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                 # autoImplicit = false; Solution*, Statement*, Headline
│   ├── lake-manifest.json
│   ├── comparator-scalar.json        # Shard 1: 10 Table-A scalar/Heun/Jacobi theorems
│   ├── comparator-gamow.json         # Shard 2: 4 Table-A hyperbolic/Langer-I0/Slepian theorems
│   ├── README.md                     # Plain-prose formalization guide
│   ├── INDEX.md                      # 1-to-1 Table A (Original) vs. Table B (Known/Aux) index
│   ├── DEPARTURES.md                 # Bucket A modeling notes (Bucket B = 0)
│   ├── Headline.lean                 # 4 raw-Mathlib flagship theorems (zero custom defs)
│   ├── StatementScalar.lean          # Proof-free Shard 1 specification (10 theorems)
│   ├── SolutionScalar.lean           # Zero-sorry Shard 1 implementation
│   ├── StatementGamow.lean           # Proof-free Shard 2 specification (4 theorems)
│   ├── SolutionGamow.lean            # Zero-sorry Shard 2 implementation
│   ├── Statement.lean / Solution.lean
│   └── ScalarSplitDSP/
│       ├── Defs.lean
│       ├── Foundations/              # BesselI0, SturmWronskian, VolterraGronwall
│       ├── Core/                     # ScalarSplitDSP, ProlateExteriorDecay, GeneralHeunAndGamow
│       ├── Closure/                  # End-to-end C² ODE closures
│       └── VerifyAxioms.lean         # #print axioms audit across all 18 declarations
└── scripts/
    ├── pyproject.toml / uv.lock
    └── verify_flint.py               # 60-digit FLINT/Arb + exact SymPy cross-checks
```

---

## Independent Multi-Kernel Verification

Every original numbered theorem, proposition, and corollary in the paper (`14` Table-A comparator-checked declarations across two disjoint shards plus `4` raw-Mathlib flagship theorems in [`lean/Headline.lean`](lean/Headline.lean)) is formally verified end-to-end from standard Mathlib definitions with zero `sorry`, zero custom axioms, and strictly `[propext, Classical.choice, Quot.sound]`. Classical prerequisites formalized from Mathlib for completeness and auxiliary Remark formalizations are separated into **Table B** of [`lean/INDEX.md`](lean/INDEX.md) and excluded from Table A counts.

CI ([`.github/workflows/verify.yml`](.github/workflows/verify.yml)) runs **five independent Lean 4 kernels across three languages** with zero custom Python or shell scripts in the trusted computing base:

1. **Official C++ Lean kernel** (`bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`);
2. **Rust kernel `nanoda_bin`** (`ammkrn/nanoda_lib`, inside sandboxed `lake comparator`);
3. **Aeneas-verified Rust checker `con-ron --verified`** on SHA-256-verified NDJSON proof exports;
4. **Formally verified Lean checker `con-leche --verified`** on the same exports;
5. **Pure-Lean kernel `digama0/lean4lean --fresh Headline`** replaying the full transitive closure.

### Reproducing Locally

```bash
# Lean 4 build, kernel replay, and axiom audit
cd lean
lake exe cache get
lake build --wfail
lake env leanchecker Solution
lake env leanchecker Headline
lake env lean ScalarSplitDSP/VerifyAxioms.lean

# Independent 60-digit FLINT/Arb and exact SymPy cross-checks
cd ../scripts
uv run python verify_flint.py
```

---

## Acknowledgments and Transparency Disclosure

I am an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and take sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. I did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered theorem, proposition, and corollary (Table A: `14` comparator-checked declarations plus `4` raw-Mathlib flagship theorems) directly from standard Mathlib definitions across the five independent Lean 4 kernels listed above, whose exact theorem statements can be audited directly in [`lean/Headline.lean`](lean/Headline.lean), [`lean/ScalarSplitDSP/Defs.lean`](lean/ScalarSplitDSP/Defs.lean), [`lean/StatementScalar.lean`](lean/StatementScalar.lean), and [`lean/StatementGamow.lean`](lean/StatementGamow.lean).
