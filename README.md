# Complete Characterization of the Torus-Grid Vietoris–Rips 3-Sphere Conjecture at Scale $\lfloor n/2 \rfloor + 1$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25454842.svg)](https://doi.org/10.5281/zenodo.25454842)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.37.1-informational)](lean_proof/lean-toolchain)

This repository accompanies the Zenodo preprint ([DOI: 10.5281/zenodo.25454842](https://doi.org/10.5281/zenodo.25454842)):

> **Ziqi Luan** (Guangxi University), *Complete Characterization of the Torus-Grid Vietoris–Rips $3$-Sphere Conjecture at Scale $\lfloor n/2 \rfloor + 1$*

It contains the publication-ready English LaTeX manuscript (with TikZ figures and compiled PDF), the Chinese working manuscript, a **zero-dependency Lean 4 formalization** (`lean_proof/`), and an independent **Python cross-verification suite** (`verify_torus_vr.py`).

## Main Results

Let $T_{n,n} = C_n \square C_n = (\mathbb{Z}/n\mathbb{Z})^2$ be the $n \times n$ flat torus grid with the $\ell^1$ (shortest-path) metric, and let $\mathrm{VR}(T_{n,n}; k)$ be its Vietoris–Rips complex at scale $k$. Resolving the $3$-sphere conjecture of Adams, Adetowubo, Barriga-Acosta, Feng, and Sterling (*Mediterr. J. Math.* **22**, Art. 173, 2025, `arXiv:2502.07134`) along the full scale $k = \lfloor n/2 \rfloor + 1$:

- **Main Theorem A:** For every integer $n \ge 1$,
  $$\mathrm{VR}\!\left(T_{n,n};\, \left\lfloor \frac{n}{2} \right\rfloor + 1\right) \;\simeq\; S^3 \quad\Longleftrightarrow\quad n \ge 7 \text{ and } n \neq 10.$$
- **Main Theorem B:** At the two critical scale-ratio $k/n = 3/5$ exceptions,
  $$\mathrm{VR}(T_{5,5};\, 3) \;\simeq\; \bigvee_{9} S^4, \qquad \mathrm{VR}(T_{10,10};\, 6) \;\simeq\; \bigvee_{39} S^4.$$
  For the remaining small grids: $n \le 3$ is contractible (full simplex); $n = 4$ is homeomorphic to $S^7$ (boundary of the $8$-dimensional cross-polytope); and $n = 6$ satisfies $\tilde{\chi}(\mathrm{VR}(T_{6,6}; 4)) = -21 \neq -1$, so $\mathrm{VR}(T_{6,6}; 4) \not\simeq S^3$.

## Repository Structure

```text
.
├── paper_en.tex                  # Publication-ready English LaTeX manuscript (AMS article + TikZ figures)
├── paper_en.pdf                  # Compiled 20-page PDF manuscript
├── torus_grid_vr_3sphere_paper.md # Chinese technical manuscript
├── verify_torus_vr.py            # Independent Python numerical/combinatorial cross-verification suite
├── README.md                     # This file
└── lean_proof/                   # Zero-dependency Lean 4.37.1 formalization (5,301 lines, 96 theorems)
    ├── lean-toolchain            # leanprover/lean4:v4.37.1
    ├── lakefile.toml
    ├── README.md                 # Detailed Lean 4 module & theorem guide
    ├── TorusVR.lean              # Root import module
    └── TorusVR/
        ├── Basic.lean                    # (801 lines, 36 thms) Metric, Lemma 2.1, Thms. 2.2/3.1, Lemma 4.1
        ├── OddCase.lean                  # (1,141 lines, 18 thms) Section 4: all odd n = 2m+1 >= 7
        ├── EvenCase.lean                 # (1,465 lines, 17 thms) Section 5: all even n = 2m (m=4, m>=6)
        ├── MorseAndExceptional.lean      # (739 lines, 18 thms) Discrete Morse, Thm. 6.3 MV deg=-1, n<=4 & n=6
        └── ExceptionalClassification.lean # (1,124 lines, 7 thms) Zero-brute-force Props. 6.1–6.2 & gluing for (5,3)/(10,6)
```

## Reproducibility Instructions

### 1. Verify the Lean 4 Formalization (Zero External Dependencies)

Requires Lean 4 toolchain `leanprover/lean4:v4.37.1` (managed automatically via [elan](https://github.com/leanprover/elan); no Mathlib download required).

```bash
cd lean_proof
lake build
```

Expected result: all 5 library modules compile with **0 errors**, **0 warnings**, **0 `sorry`**, and **0 `native_decide`**.

To audit that every main theorem depends exclusively on Lean's three standard logical axioms (`[propext, Classical.choice, Quot.sound]`):

```bash
cd lean_proof
lake env lean --stdin <<'EOF'
import TorusVR
#print axioms TorusVR.strip_row_domination
#print axioms TorusVR.min_arc_unique
#print axioms TorusVR.even_antipodal_rows_span
#print axioms TorusVR.odd_no_superspan
#print axioms TorusVR.odd_four_tips_equation
#print axioms TorusVR.even_five_clique_span_lemma
#print axioms TorusVR.even_no_superspan
#print axioms TorusVR.even_four_tips_equation
#print axioms TorusVR.perfect_acyclic_morse_matching
#print axioms TorusVR.winding5_mv_chain_verification
#print axioms TorusVR.winding5_signed_area_degree
#print axioms TorusVR.vr_6_4_reduced_euler_char
#print axioms TorusVR.n5_complete_outside_classification
#print axioms TorusVR.n5_gluing_and_disjointness
#print axioms TorusVR.n10_complete_outside_dichotomy
#print axioms TorusVR.n10_gluing_and_disjointness
EOF
```

See [lean_proof/README.md](lean_proof/README.md) for the complete theorem-by-theorem mapping and verification boundary.

### 2. Run the Independent Python Verification Suite

Requires Python 3.10+ (standard library only, no third-party packages).

```bash
python verify_torus_vr.py
```

On Windows PowerShell:

```powershell
py verify_torus_vr.py
```

This independently checks:
1. Row-by-row strong collapsibility of strips and rectangles (Lemma 2.1, $n = 5..12$).
2. Odd-case lemmas (Lemmas 4.2–4.4, $n = 7..27$).
3. Even-case lemmas (Lemmas 5.1–5.2, $n = 8, 12..22$).
4. Exhaustive Bron–Kerbosch maximal outside clique enumeration ($n = 7..14$, $n \neq 10$) and closed-form verification ($n = 7..24$, $n \neq 10$).
5. Exact global clique enumeration and Mayer–Vietoris $20$-triangle degree $-1$ for $(5, 3)$ and $(10, 6)$.
6. Exact reduced Euler characteristics via vertex-deletion independence polynomial recursion for $(4, 3), (5, 3), (6, 4), (7, 4)$.

### 3. Compile the English LaTeX Manuscript

Requires a standard TeX distribution (TeX Live or MiKTeX) with `amsart` and `tikz`.

```bash
pdflatex paper_en.tex
pdflatex paper_en.tex
```

## Verification Boundary

- **Machine-verified in the Lean 4 kernel:** All universal metric/cyclic-combinatorial lemmas on $C_n$ and $T_{n,n}$; strip row-domination; minimal-arc uniqueness and even antipodal row bounds; full Section 4 ($n = 2m+1 \ge 7$) and Section 5 ($n = 2m$, $m = 4$ or $m \ge 6$) outside-clique classifications; complete zero-brute-force classifications and gluing/disjointness for $(5, 3)$ and $(10, 6)$; abstract perfect acyclic discrete Morse matching; symbolic Mayer–Vietoris $2$-cycle identity and signed-area degree $-1$ for all $s \ge 1$; and exact $\tilde{\chi}(\mathrm{VR}(T_{6,6}; 4)) = -21$.
- **Cited from classical topology:** General homotopy-theoretic theorems translating these combinatorial invariants into homotopy equivalences (Barmak–Minian strong collapse, Quillen's Fiber Lemma, Homotopy Pushout Gluing Lemma, Björner's Nerve Theorem, Forman's Discrete Morse Theory, and cell attachment to $S^3$ of degree $\pm 1$).
