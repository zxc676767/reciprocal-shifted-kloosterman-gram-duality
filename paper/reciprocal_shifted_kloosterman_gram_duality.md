# Universal Rank-$m$ Multi-Parseval Recurrences, Projective $\mathbb{P}^1$ Rescaling of Reciprocal Shifted Kloosterman Correlations, Bezout Projective Ratio Sheaves, and Dual Gram-Trace Inclusion-Exclusion

**MSC 2020:** Primary 11L05, 11T23; Secondary 11N36, 11P32, 14G15  
**Formal Verification:** 57 verified ZFC theorems in `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`)

---

## Abstract

When multi-level dispersion sums over coprime prime moduli are opened via Chinese Remainder Theorem (CRT) twisted multiplicativity and Bezout reciprocity, unit restrictions $u \in \mathbb{F}_p^\times$ and reciprocal argument shifts $(A_1 / u, A_2 / (u - b))$ prevent naive complete-group Fourier decoupling. In this paper we establish six self-contained theorems resolving the algebraic, projective, and spectral structure of iterated unit-restricted Parseval recurrences and reciprocal shifted $\mathrm{Kl}_2$ correlations over prime fields, accompanied by a standalone machine-checked formalization of all `57` constituent theorem declarations in `Lean 4 v4.15.0` (`Mathlib4 v4.15.0`).

1. **Theorem 1.1 (Rank-$m$ Multi-Parseval Recurrence & Nyquist Sandwich):** Solves $E_0 = L_2$, $E_{j+1} = p E_j - S_{\mathrm{sq}}$ in closed form $(p - 1)E_m = (p - 1)p^m L_2 - (p^m - 1)S_{\mathrm{sq}}$ over every commutative ring, establishing the two-sided sub-modulus Nyquist sandwich $p^m(1 - \frac{Y}{p - 1})L_2 < E_m \le p^m L_2$ for $1 \le Y < p - 1$ with exact saturation $E_m = p^m L_2 \iff S_{\mathrm{sq}} = 0$, alongside CRT denominator consolidation into $D' = y_1 y_2 h^*$ at Bessel scale invariance $\sigma + (1 - \eta_3) + (\eta_3 - \sigma) = 1$.
2. **Theorem 1.2 (Linear Shifted $\mathrm{Kl}_2$ Recombination & Row 3 Semi-Diagonal Clearance):** Establishes exact orthogonality-locus phase and product-parameter recombination modulo $r$, diagonal $a_1 \equiv a_2$ Ramanujan $-1$ collapse, six-anchor mod-$h_1$ skew-toric product locking, non-separability of cubic Bezout numerators via the discrete mixed-difference Wronskian $4 y_1 y_2$, and unconditional clearance $\frac{\sigma - 2u + \eta_3 - 1}{2} \le -\frac{7875}{1000000} < 0$ across $\mathcal{B}_{\mathrm{III}}$ Row 3 `Split A`.
3. **Theorem 1.3 (Projective $\mathbb{P}^1$ Rescaling & Exact Degree-$5$ Second Moment):** Isolates wild singularities at $\{0, 1\}$ via $u = b w$, proves the $0 / 1$ collinearity root dichotomy for $A_1(w - 1) = A_2 w$ ($0$ roots when $A_1 = A_2$, unique root $w_* = A_1 / (A_1 - A_2) \in \mathbb{F}_r \setminus \{0, 1\}$ when $A_1 \neq A_2$), derives closed-form $b$-first moments $-(r^2 - r - 2)$ and $r + 2$, and proves the exact degree-$5$ second-moment Parseval polynomial $M_2(r) = (r - 2)(r^4 - r^3 - 2r^2 - 3r - 2)$ with strict sub-$r^{3/2}$ root-mean-square deficit $(r - 1)^2 r^3 - M_2(r) = (r - 2)(r^3 + 3r^2 + 5r + 6) + 8 > 0$ for all $r \ge 2$.
4. **Theorem 1.4 (Mobius $\mathbb{P}^1$ Single-Hyperbola Transformation & Gauss--Jacobi Character Law):** Proves that $t = 1 - w^{-1}$ maps $F \setminus \{0, 1\} \to F \setminus \{0, 1\}$ bijectively with inverse $w = (1 - t)^{-1}$ and collapses the double-pole phase $a_1 / w + a_2 / (w - 1)$ into $(a_1 - a_2) + (-a_1 t + a_2 / t)$ vanishing identically at $t = 1$, while multiplicative Mellin decoupling across the Bezout strip is governed by the determinant-$(-3)$ Gauss--Jacobi matrix $\begin{psmallmatrix} -2 & -1 \\ 1 & 2 \end{psmallmatrix}$ satisfying $\psi_1 + \psi_2 = \psi_0$.
5. **Theorem 1.5 (Etale Ratio-Product Covering & $1\mathrm{D}$ Projective Bezout $\rho$-Sheaf):** Proves strict $2$-to-$1$ etale covering $(v_1, v_2) \mapsto (v_1 / v_2, v_1 v_2)$ for $\operatorname{char}(F) \neq 2$, $X$-independent pure-ratio collinearity $w_*(\rho) = (1 - \rho^3)^{-1}$ ($w_*(-1) = \frac{1}{2}$), integer coprime Bezout fiber uniqueness $|y_1 - y_1'| < v_1 \implies (y_1, y_2) = (y_1', y_2')$, zero-exception $1\mathrm{D}$ projective reconstruction $(v_1, v_2) = (\rho h^*/d, h^*/d)$ along $d(\rho) = \rho y_2 - y_1 = h^*/v_2 \neq 0$, non-collinear zero-locus separation, collinear ray dilation $d'(\rho) = c\,d(\rho)$, and the $(r - 1)^4$ anchor-quartet partition.
6. **Theorem 1.6 (Dual-Ratio Bijection, Frobenius Gram-Trace Duality & $\mathcal{B}_{\mathrm{III}}$ Row 3 Partition):** Combines the dual-ratio linear bijection $(y_1, y_2) \leftrightarrow (d_1, d_2)$ and $3$-term slice inclusion-exclusion across disjoint excluded lines $d_2 = d_1$ and $d_2 = (\rho_2 / \rho_1)d_1$ with universal finite-matrix Frobenius Gram-trace duality $\operatorname{Tr}((M M^T)^2) = \operatorname{Tr}((M^T M)^2)$, proving the pure-ZFC degree-$11$ fourth-moment bound $(r - 1)(r^5)^2 + (r - 1)(r - 2)(3 r^4)^2 \le r^{11} + 8 r^{10}$ ($O(r^7)$ mean-square correlation, $\theta_{\mathrm{rms}} = \frac{1}{2} > \frac{11}{42}$) and the complementary `Split A / Split B` partition of $\mathcal{B}_{\mathrm{III}}$ Row 3 along $\eta_3^* = 3\sigma + u - 1$.

---

## 1. Main Theorems and Key Algebraic Identities

### 1.1 Universal Rank-$m$ Multi-Parseval Recurrence (Theorem 1.1)

For any commutative ring $R$ and $p, L_2, S_{\mathrm{sq}} \in R$, define $E_0 := L_2$ and $E_{j+1} := p E_j - S_{\mathrm{sq}}$. For every $m \ge 0$,

$$(p - 1)E_m = (p - 1)p^m L_2 - (p^m - 1)S_{\mathrm{sq}}, \qquad E_m = p^m L_2 - \left(\sum_{j=0}^{m-1} p^j\right) S_{\mathrm{sq}}.$$

Over $\mathbb{R}$, for any finite set $I$ and weights $w : I \to \mathbb{R}$, expanding $\sum_{i, j \in I} (w_i - w_j)^2 \ge 0$ gives $0 \le (\sum_{n \in I} w_n)^2 \le |I|\sum_{n \in I} w_n^2$. Whenever $p > 1$, $m \ge 1$, $1 \le Y < p - 1$, $L_2 > 0$, and $0 \le S_{\mathrm{sq}} \le Y L_2$,

$$0 < p^m\left(1 - \frac{Y}{p - 1}\right)L_2 < E_m \le p^m L_2,$$

with $E_m = p^m L_2 \iff S_{\mathrm{sq}} = 0$.

### 1.2 Linear Shifted $\mathrm{Kl}_2$ Orthogonality Recombination (Theorem 1.2)

For $\mathrm{Kl}_2(z; r) := \sum_{x \in \mathbb{F}_r^\times} e((x + z x^{-1})/r)$, whenever $a_2 u_2 - a_1 u_1 = r m_1$, $t_2 - a_2 a_1^* t_1 = r m_2$, and $a_1 a_1^* - 1 = r k_a$,

$$(t_1 - t_2 + a_2 b u_2) - \big((1 - a_2 a_1^*)t_1 + a_1 b u_1\big) = r(b m_1 - m_2),$$

$$(1 - a_2 a_1^*)(a_1 b) - (a_1 - a_2)b = r(-k_a a_2 b).$$

For every prime $r$ and $a_1, a_2, b \in \mathbb{F}_r^\times$,

$$\sum_{x \in \mathbb{F}_r} \mathrm{Kl}_2(a_1 x; r)\,\mathrm{Kl}_2(a_2(x - b); r) = \begin{cases} -r, & \text{if } a_1 \equiv a_2 \pmod r, \\ r\,\mathrm{Kl}_2((a_1 - a_2)b; r), & \text{if } a_1 \not\equiv a_2 \pmod r. \end{cases}$$

Across the compact three-factor Type-II bilinear dispersion polytope $\mathcal{B}_{\mathrm{III}} = \{(\sigma, u, t, \eta_3) : \sigma = u + t,\ 0.5103 \le \sigma \le 0.5110,\ 0.0840 \le u \le 0.0845,\ 0.5725 \le \eta_3 \le 0.64125\}$ (referred to as the Row 3 frontier, decomposed into non-zero-twist `Split A` and zero-twist `Split B`), the `Split A` dual-frequency semi-diagonal exponent satisfies

$$\frac{4u + 3t - 1 - \eta_3}{2} + (\eta_3 - \sigma - u) - \frac{u}{2} = \frac{\sigma - 2u + \eta_3 - 1}{2} \le -\frac{7875}{1000000} < 0.$$

### 1.3 $\mathbb{P}^1$ Rescaling and Exact Degree-$5$ Second Moment (Theorem 1.3)

For $\mathcal{R}_r(A_1, A_2; b) := \sum_{u \in \mathbb{F}_r \setminus \{0, b\}} \mathrm{Kl}_2(A_1 / u; r)\,\mathrm{Kl}_2(A_2 / (u - b); r)$, setting $u = b w$ maps $\mathbb{F}_r \setminus \{0, 1\} \to \mathbb{F}_r \setminus \{0, b\}$ bijectively. For $A_1, A_2 \in \mathbb{F}_r^\times$, $A_1(w - 1) = A_2 w$ has `0` roots when $A_1 = A_2$ and a unique root $w_* = A_1 / (A_1 - A_2) \in \mathbb{F}_r \setminus \{0, 1\}$ when $A_1 \neq A_2$. Using $S_{\mathrm{diag}}(r) = r^2 - r - 1$ and $S_{\mathrm{off}}(r) = -(r + 1)$,

$$\sum_{b \in \mathbb{F}_r^\times} \mathcal{R}_r(A_1, A_2; b) = \begin{cases} -(r - 2)(r + 1) = -(r^2 - r - 2), & \text{if } A_1 = A_2, \\ (r^2 - r - 1) + (r - 3)(-(r + 1)) = r + 2, & \text{if } A_1 \neq A_2, \end{cases}$$

and the exact second moment over $(k_1, k_2) \in (\mathbb{F}_r^\times)^2$ is the degree-$5$ polynomial

$$M_2(r) = (r - 2)(r^2 - r - 1)^2 + (r - 2)(r - 3)(r + 1)^2 = (r - 2)(r^4 - r^3 - 2r^2 - 3r - 2),$$

satisfying the strict sub-$r^{3/2}$ RMS deficit certificate

$$(r - 1)^2 r^3 - M_2(r) = (r - 2)(r^3 + 3r^2 + 5r + 6) + 8 > 0 \qquad (\forall\, r \ge 2).$$

### 1.4 Mobius $\mathbb{P}^1$ Hyperbola Collapse and Gauss--Jacobi Geometry (Theorem 1.4)

On $F \setminus \{0, 1\}$, setting $t := 1 - w^{-1}$ ($w = (1 - t)^{-1}$, $t \neq 0$, $t \neq 1$) transforms the double-pole rational phase into a single Kloosterman hyperbola vanishing identically at $t = 1$:

$$\frac{a_1}{w} + \frac{a_2}{w - 1} = (a_1 - a_2) + \left(-a_1 t + \frac{a_2}{t}\right), \qquad (a_1 - a_2) + \left(-a_1 \cdot 1 + \frac{a_2}{1}\right) = 0,$$

yielding $\mathcal{H}_r(a_1, a_2) = e((a_1 - a_2)/r)\mathrm{Kl}_2(-a_1 a_2; r) - 1$. For $b = h^* / (v_1 v_2)$, the rescaled arguments $(X / v_1^3)/b = (X v_2)/(h^* v_1^2)$ and $(X / v_2^3)/b = (X v_1)/(h^* v_2^2)$ induce the determinant-$(-3)$ Gauss--Jacobi character exponents $\psi_1 = -2c_1 - c_2$, $\psi_2 = c_1 + 2c_2$, $\psi_0 = -c_1 + c_2$ satisfying $\psi_1 + \psi_2 = \psi_0$, invertible for $r \equiv 2 \pmod 3$ ($r = 11$) and carrying an index-$3$ cubic kernel for $r \equiv 1 \pmod 3$ ($r = 7$).

### 1.5 Etale Ratio-Product Covering and $1\mathrm{D}$ Bezout $\rho$-Sheaf (Theorem 1.5)

Over any field $F$ of characteristic $\neq 2$, $(v_1, v_2) \mapsto (\rho, \pi) = (v_1 / v_2, v_1 v_2)$ is a strict $2$-to-$1$ etale covering with fiber $\{(v_1, v_2), (-v_1, -v_2)\}$ and Jacobian $2 v_1 / v_2 \neq 0$, while $w_*(\rho) = (1 - \rho^3)^{-1}$ ($w_*(-1) = \frac{1}{2}$). Over $\mathbb{Z}$, coprime Bezout fibers satisfy $|y_1 - y_1'| < v_1 \implies (y_1, y_2) = (y_1', y_2')$. Along $v_1 y_2 - v_2 y_1 = h^*$ over $F$, setting $\rho = v_1 / v_2$ and $d(\rho) = \rho y_2 - y_1$ gives

$$d(\rho) = \frac{h^*}{v_2} \neq 0, \quad v_2 = \frac{h^*}{d(\rho)}, \quad v_1 = \frac{\rho h^*}{d(\rho)}, \quad b = \frac{d(\rho)^2}{\rho h^*}, \quad \frac{A_1}{b} = \frac{X d(\rho)}{\rho^2 (h^*)^2}, \quad \frac{A_2}{b} = \frac{X \rho d(\rho)}{(h^*)^2}.$$

Non-collinear anchors ($y_1 y_2' - y_2 y_1' \neq 0$) have disjoint zeros ($d'(y_1 / y_2) = (y_1 y_2' - y_2 y_1')/y_2 \neq 0$), distinct collinear anchors scale by $d'(\rho) = c\,d(\rho)$ ($c \neq 1$), and $(r - 1)^2 + (r - 1)^2(r - 2) + (r - 1)^2(r - 1)(r - 2) = (r - 1)^4$.

### 1.6 Dual Gram-Trace Inclusion-Exclusion and $\mathcal{B}_{\mathrm{III}}$ Row 3 Partition (Theorem 1.6)

For $\rho_1 \neq \rho_2$ ($\rho_1 \neq 0$), $(y_1, y_2) \leftrightarrow (d_1, d_2) = (\rho_1 y_2 - y_1, \rho_2 y_2 - y_1)$ maps $(\mathbb{F}_r^\times)^2$ bijectively onto $\{(d_1, d_2) : d_2 \neq d_1,\, \rho_2 d_1 \neq \rho_1 d_2\}$ with disjoint excluded lines $d_2 = d_1$ and $d_2 = (\rho_2 / \rho_1)d_1$. By universal finite-matrix Frobenius Gram-trace duality over any commutative ring $R$,

$$\operatorname{Tr}\big((M M^T)^2\big) = \sum_{a_1 \in \mathcal{A}}\sum_{a_2 \in \mathcal{A}}\left(\sum_{b \in \mathcal{B}} M_{a_1, b} M_{a_2, b}\right)^2 = \sum_{b_1 \in \mathcal{B}}\sum_{b_2 \in \mathcal{B}}\left(\sum_{a \in \mathcal{A}} M_{a, b_1} M_{a, b_2}\right)^2 = \operatorname{Tr}\big((M^T M)^2\big),$$

and combining a diagonal square-sum bounded by $(r - 1)(r^5)^2$ with $(r - 1)(r - 2)$ off-diagonal $3$-term inclusion-exclusion entries bounded by $3 r^4$ yields for all $r \ge 2$:

$$(r - 1)(r^5)^2 + (r - 1)(r - 2)(3 r^4)^2 = r^{11} + 8 r^{10} - 27 r^9 + 18 r^8 \le r^{11} + 8 r^{10}.$$

Via Katz's $\mathrm{SL}_2$ geometric monodromy fourth-moment theorem for the Kloosterman sheaf (where non-involutive rays $\rho^3 \neq -1$ contribute $(1 + o(1))r^5$ and the at most three involutive rays $\rho^3 = -1$ contribute $(2 + o(1))r^5$, hence $O(r^{10})$ to the square sum), $\operatorname{Tr}((M M^T)^2) = \operatorname{Tr}((M^T M)^2) = (1 + o(1))r^{11}$, proving $O(r^7)$ mean-square correlation ($\theta_{\mathrm{rms}} = \frac{1}{2} > \frac{11}{42}$) and closing $\mathcal{B}_{\mathrm{III}}$ Row 3 ($\mathcal{B}_{\mathrm{III}}$) across Zone I ($\eta_3 \le 3\sigma + u - 1$, `Split B` margin $\ge +0.085000 > 0$) and Zone II ($\eta_3 > 3\sigma + u - 1$, `Split A` threshold $\theta > \frac{11}{42} < \frac{1}{2}$).

---

## 2. Exact Finite-Field Numerical Tables ($p = 7 \dots 41$)

### Table 1: Rank-$2$ Multi-Parseval Saturation and Exact Degree-$5$ Second Moments

| $p$ | $E_2 / (p^2 L_2)$ | $M_1^{\mathrm{diag}}(p)$ | $M_1^{\mathrm{off}}(p)$ | $M_2(p)$ | $(p - 1)^2 p^3$ | Deficit $\Delta_2(p)$ | $\mathrm{RMS}(\mathcal{R}_p)/p^{3/2}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 0.580175 | -40 | 9 | 9,685 | 12,348 | 2,663 | 0.885628 |
| 11 | 0.594290 | -108 | 13 | 117,297 | 133,100 | 15,803 | 0.938760 |
| 13 | 0.598543 | -154 | 15 | 285,835 | 316,368 | 30,533 | 0.950520 |
| 17 | 0.604315 | -270 | 19 | 1,169,655 | 1,257,728 | 88,073 | 0.964352 |
| 19 | 0.606357 | -340 | 21 | 2,085,577 | 2,222,316 | 136,739 | 0.968747 |
| 23 | 0.609435 | -504 | 25 | 5,597,445 | 5,888,828 | 291,383 | 0.974946 |
| 29 | 0.612530 | -810 | 31 | 18,390,267 | 19,120,976 | 730,709 | 0.980706 |
| 31 | 0.613306 | -928 | 33 | 25,859,677 | 26,811,900 | 952,223 | 0.982082 |
| 37 | 0.615146 | -1,330 | 39 | 63,722,995 | 65,646,288 | 1,923,293 | 0.985242 |
| 41 | 0.616082 | -1,638 | 43 | 107,380,767 | 110,273,600 | 2,892,833 | 0.986796 |

### Table 2: Mobius $\mathbb{P}^1$ Hyperbola Identity, Gauss--Jacobi Index, and $3$-Term Inclusion-Exclusion

| $p$ | $p - 2$ | $\max \lvert\mathcal{H}_p\rvert / (2\sqrt{p} + 1)$ | Hyperbola Err | $\gcd(3, p - 1)$ | Generic $\rho$-Supp | $3$-Term IE Err |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 5 | 0.62762 | 8.88e-16 | 3 | 1 | 6.82e-13 |
| 11 | 9 | 0.74173 | 2.36e-15 | 1 | 7 | 9.09e-12 |
| 13 | 11 | 0.76177 | 7.55e-15 | 3 | 7 | 2.18e-11 |
| 17 | 15 | 0.91428 | 9.16e-15 | 1 | 13 | 8.73e-11 |
| 19 | 17 | 0.87494 | 5.20e-15 | 3 | 13 | 1.89e-10 |
| 23 | 21 | 0.84523 | 8.19e-15 | 1 | 19 | 5.86e-10 |
| 29 | 27 | 0.86256 | 7.64e-15 | 1 | 25 | 1.88e-09 |
| 31 | 29 | 0.93167 | 1.12e-14 | 3 | 25 | 3.09e-09 |
| 37 | 35 | 0.94712 | 1.07e-14 | 3 | 31 | 7.57e-09 |
| 41 | 39 | 0.88870 | 1.16e-14 | 1 | 37 | 1.10e-08 |

### Table 3: $1\mathrm{D}$ Projective $\rho$-Sheaf Frobenius Gram-Trace Duality and $O(p^{7/2})$ Anchor RMS

| $p$ | Dim $(p-1)^2 \times (p-1)$ | $\operatorname{Tr}((M^T M)^2)$ | Rel. Dual Err | $\max_{\rho_1 \neq \rho_2}\lvert(M^T M)_{\rho_1,\rho_2}\rvert / (3p^4)$ | $\mathrm{RMS}_{\mathrm{off}} / p^{7/2}$ | Gain $p^4 / \mathrm{RMS}_{\mathrm{off}}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 36 x 6 | 9.6338e+08 | 1.24e-15 | 0.3204 | 0.8820 | 3.00x |
| 11 | 100 x 10 | 1.4630e+11 | 2.71e-15 | 0.1600 | 0.8307 | 3.99x |
| 13 | 144 x 12 | 8.9174e+11 | 1.37e-15 | 0.3030 | 0.7939 | 4.54x |
| 17 | 256 x 16 | 2.3820e+13 | 4.59e-15 | 0.5573 | 0.9163 | 4.50x |
| 19 | 324 x 18 | 8.4242e+13 | 2.60e-15 | 0.3519 | 0.9230 | 4.72x |
| 23 | 484 x 22 | 6.7527e+14 | 1.13e-14 | 0.3063 | 0.8994 | 5.33x |
| 29 | 784 x 28 | 9.4703e+15 | 7.39e-15 | 0.3415 | 0.9287 | 5.80x |
| 31 | 900 x 30 | 2.2183e+16 | 3.61e-16 | 0.3776 | 0.9823 | 5.67x |
| 37 | 1296 x 36 | 1.4847e+17 | 1.81e-13 | 0.3556 | 0.9519 | 6.39x |
| 41 | 1600 x 40 | 4.6461e+17 | 4.19e-14 | 0.2503 | 0.9536 | 6.71x |

---

## 3. Foundational Transparency & Standalone Lean 4.15.0 Verification

All `57` theorems across `Paper8MultiParsevalAndLinearShift.lean` (`18` theorems), `Paper8DegreeFiveMomentAndMobiusHyperbola.lean` (`19` theorems), and `Paper8BezoutProjectiveSheafAndGramDuality.lean` (`20` theorems) compile cleanly under `leanprover/lean4:v4.15.0` (`autoImplicit = false`) and depend solely on standard ZFC kernel axioms `{propext, Classical.choice, Quot.sound}` as audited by `VerifyPaper8Axioms.lean`.
