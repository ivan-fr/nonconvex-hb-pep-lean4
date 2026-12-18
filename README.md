# Constant Heavy-Ball Improves the Optimal Asymptotic Slope of Constant-Stepsize Gradient Descent on Nonconvex and Hypoconvex Functions

**Exact Rational SOS Certificates, First-Principles Pure-Kernel Lean 4.37.0 Formalization, and Triple Zero-Float Verification (v1.2.0)**

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)

---

## Overview

This repository provides a **100% pure-kernel Lean 4.37.0 + Mathlib v4.37.0** formalization (**73 audited master theorems**, including first-principles derivations of interpolation and descent lower bounds from Mathlib Fréchet differentiability and exact unique root isolation `∃!` + $\mathbb{Q}[X]$-irreducibility for $N = 2$ algebraic roots), **46 exact rational Sum-of-Squares (SOS) certificates** (`data/*.json` with SHA-256 manifest bijection), **triple-independent zero-float verifiers** (Python, Julia, strict C99) with automated negative tamper regression tests and strict structural Lean and LaTeX synchronization guards, and the accompanying **AMS LaTeX paper** (`paper/Nonconvex_HB_PEP_Lean4.pdf`).

### 1. Flagship Result I: All-$N$ Nonconvex & Hypoconvex Heavy-Ball Slope Improvement & Exact Crossovers

By coupling the non-consecutive two-step Taylor–Hendrickx–Glineur interpolation inequality $Q_{k+1,k-1}^{\mu,L} \ge 0$ with a shift-invariant $3\times 3$ positive definite quadratic Lyapunov potential on $(x_k - x_{k-1}, \nabla f(x_{k-1}), \nabla f(x_k))$, we prove **from first principles** on **every real inner product space $E$** and for **all $N \ge 2$** that constant Polyak Heavy-Ball achieves a valid worst-case bound whose asymptotic slope $c_1$ strictly exceeds the optimal constant-stepsize gradient descent reference slope $c_{\mathrm{GD}}^\star(\mu)$ at four discrete representative ratios $\mu/L \in \{-1, -\frac{1}{2}, -\frac{1}{4}, -\frac{1}{10}\}$:

$$\min_{0 \le k \le N} \|\nabla f(x_k)\|^2 \;\le\; \frac{2L}{c_0 + c_1 N}\,(f(x_0) - f_\star), \qquad c_1 > c_{\mathrm{GD}}^\star(\mu).$$

**Scope clarifications:**
- The four ratios $\mu/L \in \{-1, -1/2, -1/4, -1/10\}$ are discrete representative points and do not exhaust the full continuum $[-1, 0)$.
- Fixed-stepsize Heavy-Ball strictly separates from optimal constant-stepsize GD under the analyzed worst-case upper bounds; this does not prove universal necessity of momentum or rule out time-varying stepsizes.
- Lean 4 proves the universal Heavy-Ball upper bounds and exact algebraic comparisons against the reference slope function, while minimax identification of constant-stepsize GD relies on Abbaszadehpeivasti–de Klerk–Zamani (2022) and Rotaru–Glineur–Patrinos (2024/2026, Theorem 2.4 and Proposition 2.15, over $0 < h < 2$).
- Because the shift-invariant Lyapunov intercepts satisfy $c_0^{\mathrm{lb}} < 1$ (and $c_0^{\mathrm{no}} = c_0^{\mathrm{lb}} - 1 < 0$), we formally prove in Lean 4 exact tightest integer crossover thresholds $N_0(\mu/L)$ such that $c_0^{\mathrm{lb}} + c_1 N > 1 + c_{\mathrm{GD}}(h;\mu) N$ and $c_0^{\mathrm{no}} + c_1 N > c_{\mathrm{GD}}(h;\mu) N$ for **all $N \ge N_0$** and every constant GD stepsize $h \in (0, 2)$ (covering both piecewise branches of Theorem 2.4 of Rotaru–Glineur–Patrinos). Finite-horizon PEP certificates independently establish strict domination for all $N \in \{2,3,4,5,6\}$, leaving the finite intermediate window $N \in [7, N_0 - 1]$ open for boundary-coupled certificates.

| Function class ($\mu/L$) | Schedule $(\alpha, \beta)$ | Certified $c_1$ | Optimal GD $c_{\mathrm{GD}}^\star(\mu)$ | Slope Gain | Certified $c_0^{\mathrm{lb}}$ | Exact Crossover $N_0$ | First-Principles Lean 4 Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Smooth nonconvex ($-1$, clean) | $(23/20, 1/50)$ | $77007/50000 = 1.540140$ | $8/(3\sqrt{3}) \approx 1.539601$ | **`+0.03503%`** | $-0.126345$ | $2{,}089$ | `all_n_hb_mu_m1_clean_from_lipschitzGrad` |
| Smooth nonconvex ($-1$, refined) | $(2877/2500, 793/50000)$ | $308037/200000 = 1.540185$ | $8/(3\sqrt{3}) \approx 1.539601$ | **`+0.03795%`** | $-0.120446$ | $1{,}918$ | `all_n_hb_mu_m1_opt_from_lipschitzGrad` |
| Hypoconvex ($-1/2$) | $(5/4, 7/200)$ | $8971/5000 = 1.794200$ | $1.789938$ | **`+0.23809%`** | $-0.583815$ | $372$ | `all_n_hb_mu_m1_2_from_differentiable` |
| Hypoconvex ($-1/4$) | $(34/25, 31/500)$ | $20979/10000 = 2.097900$ | $2.079160$ | **`+0.90130%`** | $-1.290070$ | $123$ | `all_n_hb_mu_m1_4_from_differentiable` |
| Hypoconvex ($-1/10$) | $(38/25, 1/10)$ | $2561/1000 = 2.561000$ | $2.485232$ | **`+3.04872%`** | $-2.488608$ | $47$ | `all_n_hb_mu_m1_10_from_differentiable` |

In `NonconvexHBPEP/SmoothHypoconvex.lean`, both the Taylor–Hendrickx–Glineur interpolation inequality `SmoothHypoconvexInterp` and the global descent lower bound $(1/(2L))\|\nabla f(x)\|^2 \le f(x) - f_\star$ are derived from first principles using Mathlib's Fréchet derivative (`HasFDerivAt`), Lipschitz gradient, and quadratic convexity (`ConvexOn`). Both `with_lb` and `no_lb` variants are formally proved for all 5 regimes.

### 2. Flagship Result II: Finite-$N$ Nonconvex HB, Finite-Horizon ($N \le 8$) Convex `TV-HB`, and Exact $\mathbb{Q}[X]$-Irreducible $N=2$ Minimal Polynomials

We provide **41 finite-$N$ exact rational SOS certificates**:

- **All 10 Finite-$N$ Nonconvex Heavy-Ball Certificates** ($N = 2,\dots,6$, `with_lb` & `no_lb`): Certified strictly above optimal GD at every horizon; **all 10/10** formalized end-to-end in pure-kernel Lean 4 (`NonconvexHBPEP/FiniteNonconvexHB.lean`).
- **Finite-Horizon ($N \le 8$) Smooth Convex `TV-HB` (`f_from_x`, $N = 2,\dots,8$)**: Improves upon `OBS-F` by **`-24.99%`** at $N = 8$ ($\rho_8 = 7936197/758771161 \approx 0.0104593$), with $N = 2, 3, 4, 8$ formalized end-to-end in Lean 4 (`NonconvexHBPEP/FiniteTVHB.lean`). This is a certified finite-horizon ($N \le 8$) improvement rather than an asymptotic exponent claim.
- **Finite-Horizon ($N \le 5$) Strongly Convex $\kappa = 10$ `TV-HB`**: Improves upon optimal variable-stepsize GD by **`-37.91%`** and constant GD by **`-92.90%`** at $N = 5$ ($\rho_5 = 3392452/711338563 \approx 0.0047691$), formalized in Lean 4 (`sc10_tvhb_f_N5_bound`).
- **Additional Certified Families**: Smooth convex `TV-HB` last-iterate gradient norm ($N = 2,\dots,5$, `-23.35%` vs optimal GD at $N = 5$), non-Silver smooth convex GD gradient norm ($N = 2, 4, 5, 6$), strongly convex $\kappa = 10$ gradient-to-gradient contraction ($N = 2,\dots,5$), and simultaneous anytime convex GD prefixes ($w_k = k^{1.2}$, $k = 1,\dots,4$).
- **Exact $N = 2$ Minimal Polynomials, Unique Root Isolation (`∃!`), & $\mathbb{Q}[X]$-Irreducibility** (`NonconvexHBPEP/AlgebraicRoots.lean`): Formal **unique** root isolation (`∃! x ∈ (a, b)`) via exact algebraic monotonicity on `[a, b]` for all 6 interval-isolated algebraic roots, reciprocity (`OBS-F`), closed-form radical identities, and **pure-kernel irreducibility proofs over $\mathbb{Q}[X]$** (via primitive integer Bézout witnesses, mod-$p$ irreducibility for $p \in \{2, 3, 5\}$, and Gauss's Lemma) for all 9 analytical $N = 2$ PEP optimality-system polynomials. Note that global optimality of the parameters does not follow from these polynomials alone.

---

## Formal Verification Coverage Matrix (Lean 4 vs. Triple Zero-Float Verifiers)

| Certificate / Theorem Family | Total | Pure-Kernel Lean 4.37.0 | Python / Julia / C99 Zero-Float |
| :--- | :---: | :---: | :---: |
| All-$N$ Nonconvex & Hypoconvex Heavy-Ball ($\mu \in \{-1, -\frac{1}{2}, -\frac{1}{4}, -\frac{1}{10}\}$) | 5 | **5 / 5 (100%)** | **5 / 5 (100%)** |
| Finite-$N$ Smooth Nonconvex Heavy-Ball ($N = 2,\dots,6$, `with_lb` & `no_lb`) | 10 | **10 / 10 (100%)** | **10 / 10 (100%)** |
| Smooth Convex `TV-HB` $f$-gap ($N = 2,\dots,8$) | 7 | **4 / 7** ($N = 2, 3, 4, 8$) | **7 / 7 (100%)** |
| Strongly Convex $\kappa = 10$ `TV-HB` $f$-gap ($N = 2,\dots,5$) | 4 | **1 / 4** ($N = 5$) | **4 / 4 (100%)** |
| Remaining Finite-$N$ Families (`TV-HB` $g$-norm, OptGD, Non-Silver, Anytime) | 20 | — | **20 / 20 (100%)** |
| **Total JSON SOS Certificates** | **46** | **20 / 46** (5 all-$N$ + 10 finite nonconvex + 5 flagship convex/SC) | **46 / 46 (100%)** |
| First-Principles Calculus (`SmoothHypoconvex.lean`) | 6 theorems | **6 / 6 (100%)** | — |
| $N = 2$ Algebraic Roots, Unique Isolation (`∃!`) & $\mathbb{Q}[X]$-Irreducibility (`AlgebraicRoots.lean`) | 24 theorems | **24 / 24 (100%)** | — |

---

## Four-Chain Independent Verification

Of the **46** JSON SOS certificates, **20 / 46** are formally proved end-to-end inside pure-kernel Lean 4.37.0 (5 all-$N$ + 10 finite-$N$ nonconvex + 5 flagship finite-$N$ convex/strongly-convex), while **all 46 / 46** are independently verified with **zero floating-point arithmetic** across Python, Julia, and strict C99 — all three enforcing the exact $N = 2$ edge weight ($v_1 \ge c_{g_1}$), positive initial denominator ($c_0^{\mathrm{no}} + 2 c_1 > 0$), and all-4-regime exact rational GD dominance across both piecewise branches:

### 1. Pure-Kernel Lean 4.37.0 + Mathlib v4.37.0
```bash
cd lean
lake exe cache get
lake build NonconvexHBPEP
lake env lean CheckAxioms.lean
```
All **73** exported master theorems compile with **zero warnings**, **zero `sorry`**, **zero `native_decide`**, and report strictly `[propext, Classical.choice, Quot.sound]`.

### 2. Python Zero-Float Verifier (Stdlib `fractions.Fraction` + Structural Lean & Paper Sync Guards + Negative Suite)
```bash
python3 python/verify_pep_sos.py --check-lean --check-paper
python3 python/test_negative_verifiers.py --chains python,c99,julia
```
Verifies exact SHA-256 manifest bijection across all 46/46 JSON files (`5` all-$N$ + `41` finite-$N$), all 5 All-$N$ Lyapunov SPD(3,4,2) + exact $N = 2$ edge weight + two-branch GD-dominance certificates, all 41 finite-$N$ exact rational $LDL^\top$ SOS certificates, comment-stripped structural synchronization with `lean/NonconvexHBPEP/*.lean` (1,222 exact fields, vectors, multiplier lists, matrices, and theorem signatures across all 20 formalized certificates), exact table/prose synchronization with `paper/Nonconvex_HB_PEP_Lean4.tex`, and automated negative tamper rejection across all 3 verifier chains.

### 3. Julia Zero-Float Verifier (Stdlib `Rational{BigInt}`)
```bash
julia --startup-file=no julia/verify_pep_sos.jl data
```
Zero external packages; independently verifies all 46/46 certificates (`5` all-$N$ + `41` finite-$N$) via exact `Rational{BigInt}` pivoted $LDL^\top$, exact $N = 2$ edge weight & initial denominator check, and all-4-regime exact rational GD dominance.

### 4. Strict C99 Zero-Float Verifier (`BigInt` / `BigRat` + Exact Fraction-Free Bareiss)
```bash
gcc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_pep_sos.c -o /tmp/verify_pep_sos
/tmp/verify_pep_sos data
```
Zero floating-point types, zero `<math.h>`, zero GMP; independently verifies all 46/46 certificates (`5` all-$N$ + `41` finite-$N$), exact $N = 2$ edge weight & initial denominator, and all-4-regime exact rational GD dominance in under 0.3 seconds.

---

## Repository Structure

```text
.
├── data/                            # 46 exact rational JSON SOS certificates + SHA256SUMS.txt
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.37.0
│   ├── lakefile.toml                # Mathlib v4.37.0
│   ├── CheckAxioms.lean             # Strict #print axioms check across all 73 master theorems
│   ├── NonconvexHBPEP.lean          # Root library barrel
│   └── NonconvexHBPEP/
│       ├── Core.lean                # Hilbert-space interpolation, Cholesky+SDD positivity, Lyapunov engine
│       ├── SmoothHypoconvex.lean    # First-principles derivation of interpolation & descent lower bound
│       ├── AllNNonconvexHB.lean     # All 5 All-N theorems, exact crossovers N0, & first-principles master theorems
│       ├── FinitePEPEngine.lean     # Finite-N convex & nonconvex (with_lb & no_lb) PEP Hilbert-space engine
│       ├── FiniteNonconvexHB.lean   # All 10 finite-N nonconvex HB theorems (N = 2..6, with_lb & no_lb)
│       ├── FiniteTVHB.lean          # Finite-horizon TV-HB N = 2, 3, 4, 8 + SC kappa=10 N = 5
│       └── AlgebraicRoots.lean      # 9 root/radical theorems + 6 unique isolation (∃!) + 9 Q[X]-irreducibility theorems
├── python/
│   ├── verify_pep_sos.py            # Zero-float Python stdlib verifier + structural Lean & Paper sync guards
│   └── test_negative_verifiers.py   # Automated 3-chain negative tamper & forged N=2 regression suite
├── julia/verify_pep_sos.jl          # Zero-float Julia stdlib Rational{BigInt} verifier
├── c99/verify_pep_sos.c             # Strict C99 zero-float BigInt + Bareiss verifier
├── paper/
│   ├── Nonconvex_HB_PEP_Lean4.tex
│   ├── Nonconvex_HB_PEP_Lean4.pdf
│   └── figures/                     # Quantitative vector PDF plots
├── .github/workflows/ci.yml         # 5-job CI (Python+Sync, C99, Julia, Lean 4.37.0, LaTeX)
├── CITATION.cff
└── LICENSE                          # MIT
```

## License

Released under the [MIT License](LICENSE).
