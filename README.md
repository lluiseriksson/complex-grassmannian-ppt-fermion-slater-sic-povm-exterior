# Complex John–Barthe Whitening, Partial-Transpose Bell Deflation for Fermionic Slater Entropy and SIC-POVMs, and Double-Hadamard QFT Optimality on $\Lambda^k(\mathrm{U}(m))$

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete 5-layer formally and computationally verified artifact accompanying the paper by **Lluis Eriksson** (2026).

## Main Results

1. **Universal Complex $\mathrm{SL}(k, \mathbb{C})$ John–Barthe Whitening Reduction (Theorem 2.1, Corollary 2.2):** For every $k \ge 1, m \ge k$ and every $k$-fermion Slater determinant $|\Psi_U\rangle = u_1 \wedge \dots \wedge u_k$ ($U \in \mathrm{Gr}(k, \mathbb{C}^m)$), minimizing $F(A) = \sum_{i=1}^m (r_i^\dagger A r_i)^2$ over $A \in \mathrm{Herm}^+(k)$, $\det A = 1$ proves:
   $$\|u_1 \wedge \dots \wedge u_k\|_4^4 \ge \frac{k^{2k}}{k!\,m^k} \inf_{\mu \in \mathcal{P}_{\mathrm{iso}}(\mathbb{C}P^{k-1})} \mathbb{E}_{\mu^{\otimes k}}\!\bigl[|\det(x_1,\dots,x_k)|^4\bigr].$$
   For $k=2$, this immediately yields $\|u_1\wedge u_2\|_4^4 \ge \frac{8}{3m^2}$ ($H_2 \le \log_2(\frac{3m^2}{8})$), saturated by the tetrahedral $\mathbb{C}^2$ SIC-POVM ($m=4$, $\frac{1}{6}$) and 3 MUBs ($m=6$, $\frac{2}{27}$), with a self-contained 4-line Naimark parity obstruction at $m=5$ (obstructing both $\mathrm{Gr}(2,\mathbb{C}^5)$ and its Hodge dual $\mathrm{Gr}(3,\mathbb{C}^5)$).
2. **Five-Line Quantum Partial-Transpose & Bell-State Proof for $k=3$ on PPT States and $\mathbb{C}P^2$ (Theorem 3.1, Proposition 3.2):**
   - Exact cubic partial-transpose identity on $\mathrm{Herm}(\mathrm{Sym}^2(\mathbb{C}^3))$ with $\operatorname{Tr}_2(M) = 3I_3$:
     $$\Phi_{\mathbb{C}}(M) = 81 - 9\operatorname{Tr}(M^2) + 2\operatorname{Tr}(M^3) + 2\operatorname{Tr}\!\bigl((M^{T_2})^3\bigr).$$
   - Bell-state deflation $M^{T_2}|\Omega\rangle = 3|\Omega\rangle$ ($N = M^{T_2} - 3|\Omega\rangle\langle\Omega| \succeq 0$ for every PPT state $M$) + double Cauchy–Schwarz + exact square completion yields:
     $$\Phi_{\mathbb{C}}(M) \ge \frac{243}{4} + \frac{5}{9}\left(\operatorname{Tr}(M^2) - \frac{27}{2}\right)^2 = \frac{243}{4} + \frac{5}{9}\|H_{2,2}\|_F^4 \ge \frac{243}{4}.$$
   - Proves unconditionally $\mathbb{E}_{\mu^{\otimes 3}}[|\det|^4] \ge \frac{1}{12}$ and $\|u_1\wedge u_2\wedge u_3\|_4^4 \ge \frac{81}{8m^3}$ ($H_2 \le \log_2(\frac{8m^3}{81})$), strictly obstructed below Zauner's bound $m < 9$, saturated over $\mathbb{Z}[\omega]$ by the **Hesse SIC-POVM** ($m=9$, $\frac{1}{72}$) and **4 complete MUBs** ($m=12$, $\frac{3}{512}$), and strictly beaten over $\mathbb{Q}(i)$ at $m=6$ relative to the real icosahedron by the phase-twisted $D_3$ cuboctahedron $U_{6,3}^{(i)}$ ($\frac{7}{128} < \frac{3}{50}$).
3. **All-$k$ Complex Beta Moment, Quadratic Stability, and Linear $\Theta(k)$ Barriers on $\Lambda^k(\mathrm{U}(m))$ (Theorem 4.1, Corollary 4.2):**
   - Exact $E_k^{\mathbb{C}} = \frac{k!(k+1)!}{k^k(k+1)^k}$, $c_2^{\mathbb{C}}(k)/E_k^{\mathbb{C}} = \frac{k+1}{2k^3} > 0$, and strict monotonicity ratio $(1 + \frac{1}{k(k+2)})^k > 1$ proving $C_k^{\mathbb{C}}/k! \sim \frac{k}{e}$ (vs. real $\Theta(k^2)$).
   - Unconditional non-complex-Hadamard floors: $\|\Lambda^2(U)\|_4^4 \ge \frac{4}{3}(1-\frac{1}{m})$ separating $\Lambda^2(\mathrm{U}(5)) \subset \mathrm{U}(10)$ from all $10\times 10$ complex Hadamards via $\frac{16}{15} > 1$, and $\|\Lambda^3(U)\|_4^4 \ge \frac{27}{16}(1-\frac{1}{m})(1-\frac{2}{m})$ separating $\Lambda^3(\mathrm{U}(7)) \subset \mathrm{U}(35)$ via $\frac{405}{392} > 1$.
4. **Complex Coupled Trace Identity & Odd-Order QFT Global Optimality (Theorem 5.1, Corollary 5.2):**
   - Exact identity $2\|\Lambda^2(U)\|_4^4 = (\|U\|_4^4)^2 - 4\operatorname{Re}\operatorname{Tr}(((U\circ|U|^{\circ 2})U^\dagger)^2) + 2\||U|^{\circ 2}(|U|^{\circ 2})^T\|_F^2 + \|U^{\circ 2}(U^{\circ 2})^\dagger\|_F^2$ for arbitrary $U \in \mathbb{C}^{m\times m}$.
   - For every complex Hadamard matrix $U$: $\|\Lambda^2(U)\|_4^4 \ge \frac{3}{2}(1-\frac{1}{m})$, with equality iff $\sqrt{m}U^{\circ 2}$ is also complex Hadamard — saturated by every odd-order Quantum Fourier Transform $F_m/\sqrt{m}$ ($\frac{3}{2}(1-\frac{1}{m})$ vs. even-order $\frac{3}{2} - \frac{1}{m}$).

## 5-Layer Verification Suite

- **Layer 1 (`verify_complex_grassmannian_ppt_sic.py`):** AST-pure (`0 float`, `0 complex`, `0 ast.Div`) exact verifier over $\mathbb{Q}$, $\mathbb{Q}(i)$, and $\mathbb{Q}(\omega)$ (`16/16 PASS`) emitting `MANIFEST.json`.
- **Layer 2 (`lean/ComplexGrassmannianPPT.lean`):** Standalone zero-import constructive Lean 4.36.0 (`36` theorems, `-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`).
- **Layer 3 (`tests/test_adversarial.py`):** Adversarial `pytest` suite verifying complex John–Barthe whitening, PPT partial-transpose identity, Hesse SIC-POVM, 4 MUBs, $U_{6,3}^{(i)}$, QFT parity oscillation, complex coupled trace identity, every manuscript table entry, and Lean integrity.
- **Layer 4 (`scripts/generate_figures.py`):** 3× 300-DPI STIX publication figures (`paper/figures/`).
- **Layer 5 (`paper/main.tex`, `paper/references.bib`):** 100% self-contained LaTeX manuscript (`OVERFULL=0 WARNS=0`).
