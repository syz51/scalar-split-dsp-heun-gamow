# Scalar Split-Potential Dual Sonin–Pólya Theory: Confluent and General Heun Exterior Decay and Two-Sided Shifted Langer–I₀ Gamow Tunneling Bounds

[![Verification](https://github.com/syz51/scalar-split-dsp-heun-gamow/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/scalar-split-dsp-heun-gamow/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24945381.svg)](https://doi.org/10.5281/zenodo.24945381)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/scalar-split-dsp-heun-gamow.pdf)** · **[Zenodo Preprint (`v1.0.0`)](https://doi.org/10.5281/zenodo.24945381)** · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementScalar.lean`](lean/StatementScalar.lean) / [`lean/StatementGamow.lean`](lean/StatementGamow.lean)), and 60-digit FLINT / SymPy verification suite.

> **Companion note:** This repository is the focused scalar companion paper developed from the archival multi-part preprint [`syz51/split-dual-sonin-polya-heun`](https://github.com/syz51/split-dual-sonin-polya-heun) ([DOI: 10.5281/zenodo.24867611](https://doi.org/10.5281/zenodo.24867611), Palomar `PALOMAR-2026-12-06-000071`). The noncommutative matrix canonical-system, Matrix Confluent Heun, and Matrix Schrödinger Jost theory is published separately in companion Paper B ([`syz51/matrix-split-dsp-canonical-heun`](https://github.com/syz51/matrix-split-dsp-canonical-heun)).

---

## Main Results

| Result | Equation / Regime | Explicit Bound or Obstruction |
| :--- | :--- | :--- |
| **Theorem 1** | Scalar $`w'' + (P_- + P_+) w = 0`$ | Quadrature-free algebraic integrating factor: $`\mathcal{M}_{t_0}(t) = \frac{P_+(t_0)+\Lambda}{P_+(t)+\Lambda}(P w^2 + (w')^2)`$ is nonincreasing |
| **Theorem 2** | 4-parameter confluent Heun-type ODE on $`[1,\infty)`$ | 3-regime Frobenius limit; global decay $`C_{\mathrm{SDSP}}/\sqrt{t^2-1}`$; universal turning-point ceilings $`2/\sqrt{\sigma c}`$ (simple) and $`3 c^{-1/3}`$ (double, at $`t_0 = \sqrt{1 + 2 c^{-2/3}}`$); sharp $`\Delta < 0`$ instability |
| **Corollary 3** | Four physical families (1D PSWF, ball Slepian GPSWF in dimension $d$, Clifford PSWF, two-center Coulomb $`H_2^+`$) | Explicit $`C_{\mathrm{DSP}}(c,s)`$ and uniform $`2.116 / t`$ ($`c, t \ge 2`$) for 1D PSWFs (noting bulk $`O(\sqrt{c})`$ loss for $`s < 1`$ and $`1.5\text{--}2.6\times`$ turning-point constant factors) |
| **Theorem 4** | Asymmetric Jacobi GPSWFs | Global $`O((t-1)^{-(\alpha+1)/2}(t+1)^{-(\beta+1)/2})`$ decay for $`\alpha \ge -1/2`$ ($`\beta \ge -1/2`$ or $`\chi \ge 0`$); sharp bulk ($`\Delta > 0`$) Stage-1 obstruction for $`\alpha < -1/2`$ |
| **Theorem 5 & Remark 6** | 6-parameter General Heun via $`s = \log x`$ | Explicit non-asymptotic constant on $`[x_0, \infty)`$ for classical Frobenius decay; inter-singularity obstruction on $`(1,a)`$ when $`\varepsilon \notin [0,2]`$ |
| **Proposition 7** | Bounded-domain Whittaker–Hill on $`[0,\pi/2]`$ | Exact $`\sin^2 / \sin^4`$ split giving $`w(v)^2 \le ((a+b+c)w(0)^2 + w'(0)^2)/(a - b - 7c)`$ for $`b, c \ge 0`$, $`a - b - 7c > 0`$ |
| **Theorem 8 & Proposition 9** | Forbidden zone $`w'' = (Q_- + Q_+) w`$ | Two-sided Hyperbolic Split-DSP ($`\mathcal{E}_{\mathrm{up}}`$ nonincreasing, $`\mathcal{E}_{\mathrm{lo}}`$ nondecreasing) and constant-cap hyperbolic/linear Sturm bridges |
| **Theorem 10 & Remark 11** | Forbidden-zone Gamow $`Q = -R < 0`$ | Unconditional two-sided Shifted Langer–$`I_0`$ bracket for concave decreasing $`\widetilde{R}`$; conditional unweighted $`I_0(\Phi) \le \psi`$ lower bound under rapid potential decay $`\theta g^2 + 2 g g' \le 0`$ (restricting Slepian PSWFs to $`1 < t_* \le \sqrt{3}`$, with concrete failures disclosed for constant $R$ and $`t_* > \sqrt{3}`$) |
| **Theorem 12** | Slepian Gamow tunneling phase | Upgraded two-sided closed-form bracket $`\frac{\pi}{4} c \sqrt{t_*^2-1}\,\theta_* \le \Phi(\theta_*) \le \min(c\sqrt{t_*^2-1}\,\theta_*, \frac{\pi}{2} c \frac{t_*^2-1}{\sqrt{t_*}+1}) \le \min(c t_* \theta_*, \frac{\pi}{2} c \frac{t_*^2-1}{\sqrt{t_*}+1})`$ with exact large $`t_*`$ scaling $`O(c t_* \ln(2 t_*))`$ |

---

## Repository Layout

```text
scalar-split-dsp-heun-gamow/
├── .github/workflows/verify.yml      # Unmodified 5-kernel 3-language CI + FLINT + Tectonic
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
│   ├── comparator-scalar.json        # Shard 1: 16 scalar/Heun/Jacobi/Whittaker-Hill theorems
│   ├── comparator-gamow.json         # Shard 2: 6 hyperbolic/Langer-I0/Slepian phase theorems
│   ├── README.md                     # Plain-prose formalization guide
│   ├── INDEX.md                      # 1-to-1 map from printed PDF numbers to Lean declarations
│   ├── DEPARTURES.md                 # Bucket A modeling notes (Bucket B = 0)
│   ├── Headline.lean                 # 4 raw-Mathlib flagship theorems (zero custom defs)
│   ├── StatementScalar.lean          # Proof-free Shard 1 specification (16 theorems)
│   ├── SolutionScalar.lean           # Zero-sorry Shard 1 implementation
│   ├── StatementGamow.lean           # Proof-free Shard 2 specification (6 theorems)
│   ├── SolutionGamow.lean            # Zero-sorry Shard 2 implementation
│   ├── Statement.lean / Solution.lean
│   └── ScalarSplitDSP/
│       ├── Defs.lean
│       ├── Foundations/              # BesselI0, SturmWronskian, VolterraGronwall
│       ├── Core/                     # ScalarSplitDSP, ProlateExteriorDecay, GeneralHeunAndGamow
│       ├── Closure/                  # End-to-end C² ODE closures
│       └── VerifyAxioms.lean         # #print axioms audit across all 26 declarations
└── scripts/
    ├── pyproject.toml / uv.lock
    └── verify_flint.py               # 60-digit FLINT/Arb + exact SymPy cross-checks
```

---

## Independent Multi-Kernel Verification

Every numbered theorem, proposition, and corollary in the paper, together with Remark 6 (`22` comparator-checked declarations across two disjoint shards plus `4` raw-Mathlib theorems in [`lean/Headline.lean`](lean/Headline.lean)), is formally verified end-to-end from standard Mathlib definitions with zero `sorry`, zero custom axioms, and strictly `[propext, Classical.choice, Quot.sound]`. (Explanatory Remark 11 is cross-checked in [`scripts/verify_flint.py`](scripts/verify_flint.py).)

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

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered theorem, proposition, and corollary (plus Remark 6) directly from standard Mathlib definitions across the five independent Lean 4 kernels listed above, whose exact theorem statements can be audited directly in [`lean/ScalarSplitDSP/Defs.lean`](lean/ScalarSplitDSP/Defs.lean), [`lean/StatementScalar.lean`](lean/StatementScalar.lean), [`lean/StatementGamow.lean`](lean/StatementGamow.lean), and [`lean/Headline.lean`](lean/Headline.lean).
