# Nonconvex and Hypoconvex Heavy-Ball Strictly Beats Optimal Gradient Descent for All $N \ge 2$

**Exact Rational SOS Certificates, Super-Silver Time-Varying Heavy-Ball, and Pure-Kernel Lean 4.37.0 Formalization**

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)

---

## Overview

This repository provides a **100% pure-kernel Lean 4.37.0 + Mathlib v4.37.0** formalization, **46 exact rational Sum-of-Squares (SOS) certificates** (`data/*.json` with SHA-256 manifest), **triple-independent zero-float verifiers** (Python, Julia, strict C99), and the accompanying **AMS LaTeX paper** (`paper/Nonconvex_HB_PEP_Lean4.pdf`).

### 1. Flagship Result I: All-$N$ Nonconvex & Hypoconvex Heavy-Ball Beats Optimal GD ($\forall N \ge 2$)

By coupling the non-consecutive two-step Taylor–Hendrickx–Glineur interpolation inequality $Q_{k+1,k-1}^{\mu,L} \ge 0$ with a shift-invariant $3\times 3$ positive definite quadratic Lyapunov potential on $(x_k - x_{k-1}, \nabla f(x_{k-1}), \nabla f(x_k))$, we prove directly on **every real inner product space $E$** and for **all $N \ge 2$** that constant Polyak Heavy-Ball strictly beats the exact minimax optimal gradient descent asymptotic slope $c_{\mathrm{GD}}^\star(\mu)$:

$$\min_{0 \le k \le N} \|\nabla f(x_k)\|^2 \;\le\; \frac{2L}{c_0 + c_1 N}\,(f(x_0) - f_\star), \qquad c_1 > c_{\mathrm{GD}}^\star(\mu).$$

| Function class ($\mu/L$) | Schedule $(\alpha, \beta)$ | Certified $c_1$ | Optimal GD $c_{\mathrm{GD}}^\star(\mu)$ | All-$N$ Gain | Lean 4 Theorem (`NonconvexHBPEP`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Smooth nonconvex ($-1$, clean) | $(23/20, 1/50)$ | $77007/50000 = 1.540140$ | $8/(3\sqrt{3}) \approx 1.539601$ | **`+0.03503%`** | `all_n_hb_mu_m1_clean_with_lb` |
| Smooth nonconvex ($-1$, refined) | $(2877/2500, 793/50000)$ | $308037/200000 = 1.540185$ | $8/(3\sqrt{3}) \approx 1.539601$ | **`+0.03795%`** | `all_n_hb_mu_m1_opt_with_lb` |
| Hypoconvex ($-1/2$) | $(5/4, 7/200)$ | $8971/5000 = 1.794200$ | $1.789938$ | **`+0.23809%`** | `all_n_hb_mu_m1_2_with_lb` |
| Hypoconvex ($-1/4$) | $(34/25, 31/500)$ | $20979/10000 = 2.097900$ | $2.079160$ | **`+0.90130%`** | `all_n_hb_mu_m1_4_with_lb` |
| Hypoconvex ($-1/10$) | $(38/25, 1/10)$ | $2561/1000 = 2.561000$ | $2.485232$ | **`+3.04872%`** | `all_n_hb_mu_m1_10_with_lb` |

Both the global descent lower-bound convention (`with_lb`: $f(x_k) - f_\star \ge \frac{1}{2L}\|\nabla f(x_k)\|^2$) and the plain lower-bound convention (`no_lb`: $f(x_k) \ge f_\star$) are formally proved for all 5 regimes, together with exact rational cubic SOS proofs that $c_1 > c_{\mathrm{GD}}(h; \mu)$ for all $h \in (0, 2/(1+\mu))$.

### 2. Flagship Result II: Finite-$N$ Nonconvex HB, Super-Silver `TV-HB`, and Exact $N=2$ Algebraic Roots

Complementing recent recursive time-varying Heavy-Ball constructions (QEDCore 2026) and optimal plain-GD schedules (Altschuler–Parrilo 2023/2025; Das Gupta–Van Parys–Ryu 2024; Grimmer–Shu–Wang 2025/2026), we provide **41 finite-$N$ exact rational SOS certificates**:

- **Finite-$N$ Nonconvex Heavy-Ball** ($N = 2,\dots,6$, `with_lb` & `no_lb`): Certified strictly above optimal GD at every horizon; $N = 2, 3, 6$ formalized end-to-end in Lean 4 (`NonconvexHBPEP/FiniteNonconvexHB.lean`).
- **Direct Unconstrained Super-Silver `TV-HB` (Smooth Convex `f_from_x`, $N = 2,\dots,8$)**: Beats `OBS-F` by **`-24.99%`** already at $N = 8$ ($\rho_8 = 7936197/758771161 \approx 0.0104593$, empirical exponent $p \approx 1.385 > \log_2(1+\sqrt{2})$), with $N = 2, 3, 4, 8$ formalized end-to-end in Lean 4 (`NonconvexHBPEP/FiniteTVHB.lean`).
- **Strongly Convex $\kappa = 10$ `TV-HB` ($N = 2,\dots,5$)**: Beats optimal variable-stepsize GD by **`-37.91%`** and constant GD by **`-92.90%`** at $N = 5$ ($\rho_5 = 3392452/711338563 \approx 0.0047691$), formalized in Lean 4 (`sc10_tvhb_f_N5_bound`).
- **Additional Certified Families**: Smooth convex `TV-HB` last-iterate gradient norm ($N = 2,\dots,5$, `-23.35%` vs optimal GD at $N = 5$), non-Silver smooth convex GD gradient norm ($N = 2, 4, 5, 6$), strongly convex $\kappa = 10$ gradient-to-gradient contraction ($N = 2,\dots,5$), and simultaneous anytime convex GD prefixes ($w_k = k^{1.2}$, $k = 1,\dots,4$).
- **Exact $N = 2$ Quartic Minimal Polynomials** (`NonconvexHBPEP/AlgebraicRoots.lean`): Exact $\mathbb{Z}[x]$ minimal polynomials, root isolation, reciprocity (`OBS-F`), and closed-form radical identities for `TV-HB` $N = 2$, `OBS-F` $N = 2$, and `GD g_from_x` $N = 2$.

---

## Four-Chain Independent Verification

Every theorem and certificate is verified with **zero floating-point arithmetic** across four independent toolchains:

### 1. Pure-Kernel Lean 4.37.0 + Mathlib v4.37.0
```bash
cd lean
lake exe cache get
lake build NonconvexHBPEP
lake env lean CheckAxioms.lean
```
All **34** exported master theorems compile with **zero warnings**, **zero `sorry`**, **zero `native_decide`**, and report strictly `[propext, Classical.choice, Quot.sound]`.

### 2. Python Zero-Float Verifier (Stdlib `fractions.Fraction` + Lean Sync)
```bash
python3 python/verify_pep_sos.py --check-lean
```
Verifies all 46/46 SHA-256 checksums, all 5 All-$N$ Lyapunov SPD(3,4,2) + cubic SOS GD-dominance certificates, all 41 finite-$N$ exact rational $LDL^\top$ SOS certificates, and exact rational synchronization with `lean/NonconvexHBPEP/*.lean`.

### 3. Julia Zero-Float Verifier (Stdlib `Rational{BigInt}`)
```bash
julia --startup-file=no julia/verify_pep_sos.jl data
```
Zero external packages; independently verifies all 46/46 certificates via exact `Rational{BigInt}` pivoted $LDL^\top$ and entry-by-entry reconstruction.

### 4. Strict C99 Zero-Float Verifier (`BigInt` / `BigRat` + Exact Fraction-Free Bareiss)
```bash
gcc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_pep_sos.c -o /tmp/verify_pep_sos
/tmp/verify_pep_sos data
```
Zero floating-point types, zero `<math.h>`, zero GMP; verifies all 46/46 certificates in under 0.3 seconds.

---

## Repository Structure

```text
.
├── data/                        # 46 exact rational JSON SOS certificates + SHA256SUMS.txt
├── lean/
│   ├── lean-toolchain           # leanprover/lean4:v4.37.0
│   ├── lakefile.toml            # Mathlib v4.37.0
│   ├── CheckAxioms.lean         # Strict #print axioms check across all 34 master theorems
│   ├── NonconvexHBPEP.lean      # Root library barrel
│   └── NonconvexHBPEP/
│       ├── Core.lean            # Hilbert-space interpolation, Cholesky+SDD positivity, Lyapunov engine
│       ├── AllNNonconvexHB.lean # All 5 All-N nonconvex & hypoconvex Heavy-Ball theorems
│       ├── FinitePEPEngine.lean # Finite-N convex & nonconvex PEP Hilbert-space engine
│       ├── FiniteNonconvexHB.lean # Finite-N nonconvex HB N = 2, 3, 6
│       ├── FiniteTVHB.lean      # Super-Silver TV-HB N = 2, 3, 4, 8 + SC kappa=10 N = 5
│       └── AlgebraicRoots.lean  # 9 exact N = 2 minimal polynomial & radical theorems
├── python/verify_pep_sos.py     # Zero-float Python stdlib verifier + Lean sync checker
├── julia/verify_pep_sos.jl      # Zero-float Julia stdlib Rational{BigInt} verifier
├── c99/verify_pep_sos.c         # Strict C99 zero-float BigInt + Bareiss verifier
├── paper/
│   ├── Nonconvex_HB_PEP_Lean4.tex
│   ├── Nonconvex_HB_PEP_Lean4.pdf
│   └── figures/                 # Quantitative vector PDF plots
├── .github/workflows/ci.yml     # 5-job CI (Python, C99, Julia, Lean 4.37.0, LaTeX)
├── CITATION.cff
└── LICENSE                      # MIT
```

## License

Released under the [MIT License](LICENSE).
