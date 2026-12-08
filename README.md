# Erdős #132 Distance-Multiplicity & Cayley–Menger Rigidity Barriers

Formal constructive Lean 4.36.0 (`Init`-only, zero `Mathlib`, zero `Classical.choice`, zero `sorryAx`) and AST-pure exact-$\mathbb{Z}/\mathbb{Q}$ (`0` floats, `0 ast.Div`) certification for **Erdős Problem #132** and its fine-grained Left-to-Solve reduction branches (`erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H2`, `...R1.H4`, and Hopf–Pannwitz diameter graph bounds).

## Core Results

1. **Cayley–Menger Polynomial Rigidity (`Erdos132DistanceBarriers.lean`):**
   - Exact $5\times 5$ determinant expansion `cm4Det` with five universal algebraic factorizations over $\mathbb{Z}$:
     - **Diamond (`R1.H4`):** $\mathrm{CM}_4(A,A,A,A,A,B) = 2AB(3A - B)$, forcing $b^2 = 3a^2$ (`cm4_diamond_forces_three`).
     - **Dodecagonal quartic (`R1.H2`):** $\mathrm{CM}_4(A,A,A,A,B,B) = -2A(A^2 - 4AB + B^2)$, forcing $(b^2)^2 - 4a^2 b^2 + a^4 = 0$ (`cm4_iso_150_forces_quartic`).
     - **Circumradius resonance:** $\mathrm{CM}_4(A,A,B,R,R,R) = -2B(A^2 - 4AR + BR)$, showing $(A,A,B)$ has circumradius $R = B$ precisely when $B^2 - 4AB + A^2 = 0$ (`r1_h2_circumradius_eq_side` in $\mathbb{Z}[\sqrt{3}]$).
     - **Equilateral & square diagonal factors:** $\mathrm{CM}_4(A,A,A,B,B,B) = -2A^2(A - 3B)$ and $\mathrm{CM}_4(A,B,A,A,B,A) = 4B^2(2A - B)$.
2. **`R1.H4` & `R1.H2` 7-Point 3-Distance Closure (`C02`, `C03`, `Erdos132Certs.lean`):**
   - Over $\mathbb{Z}[\sqrt{3}, \sqrt{33}]$, 10 of 12 circle-intersection candidates around a $60^\circ$ diamond ($b^2 = 3a^2$) violate the 3-distance palette $\{a,b,c\}$, locking candidates onto the 6 hexagonal lattice neighbors ($c = 2a$). Across all $\binom{6}{3} = 20$ extensions, the maximum $b$-edge count is $6 < 8$.
   - For `R1.H2`, the 6-point $\mathbb{Z}[\zeta_{12}]$ seed has multiplicities $(6,6,3)$ on $\{4, 8+4\sqrt{3}, 16+8\sqrt{3}\}$, and every 7th point realizing $\ge 2$ $b$-edges induces a 4th distance.
3. **Exact Lattice, Polygon, & Moser Spindle Profiles (`C04`–`C16`):**
   - Moser spindle ($n=7$) exact $\mathbb{Z}[\sqrt{3},\sqrt{11}]$ distance profile: $[1, 2, 2, 11, 1, 2, 2]$ ($6/7$ distances have multiplicity $\le 7$).
   - Exhaustive check over all $18,564$ centered 7-point subsets of the $19$-point $\mathbb{Z}[\omega]$ ball confirms $0$ single-low-multiplicity counterexamples.
   - Regular $n$-gon pair sums (`regPoly_sum_even`, `regPoly_sum_odd`) and pigeonhole ceilings (`sum_mults_ge_if_at_most_one_low`) verified up to $n = 30$ and $8\times 8$ square grids.

## Verification Status

- **Lean 4.36.0 (`-DwarningAsError=true`):** `50` theorems (`34` universal in `lean/Erdos132DistanceBarriers.lean` + `16` `decide` in `lean/Erdos132Certs.lean`), `0` `sorryAx`, `0` `Classical.choice`, `0` Mathlib dependencies.
- **Exact-$\mathbb{Z}/\mathbb{Q}$ (`scripts/verify_erdos132.py`):** AST-clean (`float_literals=0`, `float_calls=0`, `ast_div=0`), `16/16` SHA-256 certificates (`certificates/C01.json`–`C16.json`, `MANIFEST.json`).
- **Adversarial Tests (`tests/test_adversarial.py`):** Verified via `pytest` on OVH Limburgo.
- **Paper & Figures:** `paper/main.pdf` compiled with double `pdflatex` alongside 3 300-DPI inspected figures (`figures/`).
