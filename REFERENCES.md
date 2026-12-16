# Primary-Source Verification and Prior-Art Log

Every bibliographic entry cited in [`paper/references.bib`](paper/references.bib) was verified against published journal metadata (Crossref DOI / OpenAlex) or primary arXiv/Zenodo full texts prior to manuscript freeze (audit updated: December 16, 2026). No citation was generated from memory.

## 1. Directly Inspected Primary Sources (Equations and Theorems Checked)

| BibTeX Key | Authors & Publication Record | Primary Text / Equations Verified |
| :--- | :--- | :--- |
| `Dunster2017` | T. M. Dunster, *J. Classical Anal.* **11** (2017), no. 1, 1–21 (`10.7153/jca-11-01`, arXiv:1601.00699v3) | Confluent Heun / PSWF asymptotic normal form eq. (1.1) |
| `Greengard2024` | P. Greengard, *Pure Appl. Anal.* **6** (2024), no. 3, 789–833 (`10.2140/paa.2024.6.789`, arXiv:1811.02733v3) | Ball Slepian GPSWF radial ODE & spectral bounds in dimension $d$: eqs. (88), (92)–(93), Theorems 2.19, 2.20, 3.5 |
| `GhaffariSouabni2025` | H. B. Ghaffari & A. Souabni, Preprint, arXiv:2512.20646v1 (Dec 2025) | Clifford PSWF radial differential operator: Definition 2.13, eq. (2.5), Proposition 3.3 |
| `KarouiSouabni2016` | A. Karoui & A. Souabni, *J. Fourier Anal. Appl.* **22** (2016), no. 2, 383–412 (`10.1007/s00041-015-9420-3`, arXiv:1503.01745v2) | Asymmetric Jacobi GPSWF ODE eq. (1), Proposition 1, property (P2) eq. (25) |
| `Maier2007` | R. S. Maier, *Math. Comp.* **76** (2007), no. 258, 811–843 (`10.1090/S0025-5718-06-01939-9`, arXiv:math/0408317v2) | Canonical six-parameter General Heun ODE §1 eq. (1.2) and Fuchs' relation |
| `BonamiJamingKaroui2021` | A. Bonami, P. Jaming & A. Karoui, *J. Math. Phys.* **62** (2021), no. 3, 033511 (`10.1063/1.5140496`, arXiv:1804.01257v1) | Non-asymptotic PSWF spectral baseline and forward-citation audit |

## 2. Classical Textbooks and Foundational Articles

- `Fuchs1866` (*J. Reine Angew. Math.* **66**, 121–160, `10.1515/crll.1866.66.121`): classical regular-singular-point Frobenius asymptotic behavior at infinity for Fuchsian ODEs.
- `Langer1935` (*Trans. Amer. Math. Soc.* **37** (1935), no. 3, 397–416, `10.1090/S0002-9947-1935-1501793-7`): foundational Bessel-function comparison transformation near a singular point.
- `SlepianPollak1961` (*Bell System Tech. J.* **40**, 43–63), `LandauPollak1961` (*Bell System Tech. J.* **40**, 65–84), `Slepian1964` (*Bell System Tech. J.* **43**, 3009–3057): foundational PSWF and multi-dimensional GPSWF differential equations.
- `Szego1975` (*Orthogonal Polynomials*, 4th ed., AMS Colloq. Publ. 23, Theorem 7.31.1): classical Sonin–Pólya theorem.
- `Ronveaux1995` (*Heun's Differential Equations*, Oxford Univ. Press): Confluent and General Heun classification, singularity structure, and two-center Coulomb $`H_2^+`$ reduction.
- `Olver1997` (*Asymptotics and Special Functions*, AKP Classics, Chapter 12): Liouville–Green and singular/turning-point Bessel comparison theory.
- `XiaoRokhlinYarvin2001` (*Inverse Problems* **17**, 805–838) and `OsipovRokhlinXiao2013` (Springer AMS 187): modern PSWF analytic and computational theory.

## 3. Three-Channel Prior-Art Audit and Archival Companion

A three-channel search across arXiv (`math.CA`, `math.AP`, `math.NA`, `math-ph`), OpenAlex forward citations, and the Zenodo API through December 16, 2026 confirmed **zero supersession** of our main theorems. Three complementary late-2026 Zenodo preprints are differentiated in Section 1 of the manuscript:

1. `Mori2026` (`10.5281/zenodo.23092453`, Oct 2026): integrated $`L^2`$ exterior-mass bound for deep bulk 1D PSWF modes ($`0 \le n \le 4`$, $`c \ge 10\pi`$) whose elliptic factor diverges as $`\chi_n \to c^2`$.
2. `Eriksson2026` (`10.5281/zenodo.24671535`, Nov 2026): classical Sonin–Pólya bounds for degree $n$ Legendre polynomials on $(-1, 1)$.
3. `He2026` (`10.5281/zenodo.24699440`, Dec 2026): discrete exterior sampling bound for the top DPSS mode ($`n = 0`$, $`2\pi N W \ge 10^9`$).

This focused scalar paper was separated from the earlier archival multi-part preprint `Sun2026Umbrella` (`10.5281/zenodo.24867611`, `PALOMAR-2026-12-06-000071`), with the matrix-valued theory published separately as companion Paper B (`syz51/matrix-split-dsp-canonical-heun`).
