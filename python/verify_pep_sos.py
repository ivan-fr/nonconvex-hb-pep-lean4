#!/usr/bin/env python3
"""
Independent Zero-Float Exact Rational Verifier for PEP & Lyapunov SOS Certificates.

Uses ONLY Python's standard library (`fractions.Fraction`, `hashlib`, `json`) with
ZERO floating-point arithmetic and ZERO third-party dependencies.

Verifies:
  1. SHA-256 integrity of all 46 JSON certificates against `data/SHA256SUMS.txt`.
  2. All 5 All-N Nonconvex & Hypoconvex Heavy-Ball telescoping Lyapunov certificates:
       - Parameter bounds, multiplier nonnegativity, exact f-flow balance, 0 <= c_f <= 1,
       - Exact rational slope c_1 = 2*(v_0 + v_1 + v_2),
       - Exact rational pivoted LDL^T decomposition + entry-by-entry reconstruction for
         P (3x3 SPD), S_step (4x4 SPD), and S_init (2x2 SPD),
       - Exact boundary weights w0_eff >= 0, w1_eff >= 0, c0_no_lb, c0_with_lb,
       - Exact rational strict dominance over optimal constant GD for every mu:
         * mu = -1: c_1^2 > 64/27 (exact Q identity),
         * all mu in {-1, -1/2, -1/4, -1/10}: exact cubic SOS proof that
           c_1 * (2 - (1 + mu) * h) - h * (4 - 2*(1 + mu)*h + mu*h^2) > 0 for all h >= 0.
  3. All 41 Finite-N exact PEP SOS certificates (Nonconvex HB N=2..6 with_lb & no_lb,
     Super-Silver Convex TV-HB f-gap N=2..8 & g-norm N=2..5, Strongly Convex kappa=10
     TV-HB & OptGD f-gap & g-from-g N=2..5, Non-Silver Convex GD g-norm N=2,4,5,6,
     and Simultaneous Anytime Convex GD k^1.2 prefixes k=1..4):
       - Multiplier nonnegativity, simplex normalization of tau_weights,
       - Exact vanishing of every function-value residual f_k == 0,
       - Exact rational Gram matrix assembly S and pivoted LDL^T decomposition
         P^T S P == L D L^T with all D_rr >= 0.
  4. Optional `--check-lean` check verifying exact rational synchronization between
     `data/*.json` and the pure-kernel Lean 4 formalization in `lean/`.
  5. Optional `--check-paper` check verifying exact numerical synchronization between
     `data/*.json` and the tables/prose of `paper/Nonconvex_HB_PEP_Lean4.tex`.
"""

import argparse
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from typing import Any, Dict, List, Tuple


def F(x: Any) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int) and not isinstance(x, bool):
        return Fraction(x)
    if isinstance(x, str):
        return Fraction(x)
    raise TypeError(f"Refusing non-exact input type {type(x)} ({x!r}) in zero-float verifier")


def qdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without Python true-division operator."""
    if b == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def exact_outer_sym(u: List[Fraction], v: List[Fraction], scale: Fraction) -> List[List[Fraction]]:
    d = len(u)
    half = Fraction(1, 2) * scale
    return [
        [half * (u[a] * v[b] + v[a] * u[b]) for b in range(d)]
        for a in range(d)
    ]


def exact_outer(u: List[Fraction], scale: Fraction) -> List[List[Fraction]]:
    d = len(u)
    return [[scale * u[a] * u[b] for b in range(d)] for a in range(d)]


def mat_add_inplace(A: List[List[Fraction]], B: List[List[Fraction]], scale: Fraction = Fraction(1)) -> None:
    d = len(A)
    for r in range(d):
        Ar = A[r]
        Br = B[r]
        for c in range(d):
            if Br[c] != 0:
                Ar[c] += scale * Br[c]


def exact_interp_matrix(
    xi: List[Fraction],
    xj: List[Fraction],
    gi: List[Fraction],
    gj: List[Fraction],
    mu: Fraction,
    L: Fraction,
) -> List[List[Fraction]]:
    """
    Exact rational matrix A_{i,j} such that
      Q_{i,j}^{mu, L} = f_i - f_j + <A_{i,j}, G> >= 0
    where
      <A_{i,j}, G> = -<g_j, x_i - x_j>
                     - 1/(2(L - mu)) * (||g_i - g_j||^2 + mu*L ||x_i - x_j||^2
                                        - 2*mu <g_i - g_j, x_i - x_j>).
    """
    d = len(xi)
    dx = [xi[a] - xj[a] for a in range(d)]
    dg = [gi[a] - gj[a] for a in range(d)]
    c = qdiv(Fraction(1, 2), L - mu)
    A = exact_outer_sym(gj, dx, Fraction(-1))
    mat_add_inplace(A, exact_outer(dg, -c))
    if mu != 0:
        mat_add_inplace(A, exact_outer(dx, -c * mu * L))
        mat_add_inplace(A, exact_outer_sym(dg, dx, Fraction(2) * c * mu))
    return A


def exact_pivoted_ldlt(
    S_in: List[List[Fraction]],
) -> Tuple[bool, str, List[int], List[List[Fraction]], List[Fraction]]:
    """Exact rational diagonal-pivoted LDL^T with independent entry-by-entry reconstruction."""
    d = len(S_in)
    for i in range(d):
        for j in range(i + 1, d):
            if S_in[i][j] != S_in[j][i]:
                return False, f"Asymmetry at ({i},{j})", [], [], []

    M = [[S_in[i][j] for j in range(d)] for i in range(d)]
    perm = list(range(d))
    L_mat = [[Fraction(1) if i == j else Fraction(0) for j in range(d)] for i in range(d)]
    D = [Fraction(0) for _ in range(d)]

    for k in range(d):
        for i in range(k, d):
            if M[i][i] < 0:
                return False, f"Negative diagonal pivot at step {k}, idx {i}: {M[i][i]}", perm, L_mat, D

        piv = max(range(k, d), key=lambda i: M[i][i])
        if M[piv][piv] == 0:
            for i in range(k, d):
                for j in range(k, d):
                    if M[i][j] != 0:
                        return False, f"Zero diagonal at step {k} with nonzero M[{i},{j}]", perm, L_mat, D
            break

        if piv != k:
            perm[k], perm[piv] = perm[piv], perm[k]
            M[k], M[piv] = M[piv], M[k]
            for r in range(d):
                M[r][k], M[r][piv] = M[r][piv], M[r][k]
            for c in range(k):
                L_mat[k][c], L_mat[piv][c] = L_mat[piv][c], L_mat[k][c]

        d_k = M[k][k]
        D[k] = d_k
        for i in range(k + 1, d):
            L_mat[i][k] = qdiv(M[i][k], d_k)
        for i in range(k + 1, d):
            lik = L_mat[i][k]
            if lik == 0:
                continue
            for j in range(i, d):
                val = M[i][j] - lik * M[k][j]
                M[i][j] = val
                M[j][i] = val
        for i in range(k + 1, d):
            M[i][k] = Fraction(0)
            M[k][i] = Fraction(0)

    # Independent entry-by-entry exact reconstruction
    for i in range(d):
        for j in range(d):
            lhs = S_in[perm[i]][perm[j]]
            rhs = Fraction(0)
            for r in range(min(i, j) + 1):
                if D[r] != 0 and L_mat[i][r] != 0 and L_mat[j][r] != 0:
                    rhs += L_mat[i][r] * D[r] * L_mat[j][r]
            if lhs != rhs:
                return False, f"LDL^T reconstruction mismatch at ({i},{j})", perm, L_mat, D

    return True, "OK", perm, L_mat, D


def quad_pullback(U: List[List[Fraction]], M3: List[List[Fraction]]) -> List[List[Fraction]]:
    rows = len(U)
    cols = len(U[0])
    z = Fraction(0)
    res = [[z] * cols for _ in range(cols)]
    for a in range(cols):
        for b in range(cols):
            s = z
            for i in range(rows):
                if U[i][a] == 0:
                    continue
                for j in range(rows):
                    if U[j][b] != 0 and M3[i][j] != 0:
                        s += U[i][a] * M3[i][j] * U[j][b]
            res[a][b] = s
    return res


def verify_gd_cubic_dominance(mu: Fraction, c1: Fraction) -> Tuple[bool, str]:
    """
    Exact rational verification that
      P(h) = -mu*h^3 + 2*(1+mu)*h^2 - (4 + c1*(1+mu))*h + 2*c1 > 0  for all h >= 0,
    which proves c_1 > h*(4 - 2*(1+mu)*h + mu*h^2)/(2 - (1+mu)*h) = c_GD(h; mu)
    for all h in (0, 2/(1+mu)).

    Identity: P(h) = (-mu*h + r)*(h - h0)^2 + s*h + t with r > 0, s >= 0, t > 0.
    For fixed h0, matching cubic and quadratic coefficients determines:
      r = 2*(1 + mu) - 2*mu*h0
      s = -(4 + c1*(1 + mu)) + mu*h0^2 + 2*r*h0
      t = 2*c1 - r*h0^2
    """
    if not (Fraction(-1) <= mu < Fraction(0)):
        return False, f"Unexpected mu={mu}"

    # Branch 1 (0 < h <= 1) of Rotaru-Glineur-Patrinos Thm 2.4:
    # c_GD(h; mu) = 2*h + mu*h^2/(1 - mu) <= 2 + mu/(1 - mu).
    branch1_max = Fraction(2) + qdiv(mu, Fraction(1) - mu)
    if c1 <= branch1_max:
        return False, f"Failed first-branch GD dominance: c1={c1} <= {branch1_max}"

    # Candidate exact rational h0 near the positive minimizer of P(h)
    h0_candidates = {
        Fraction(-1): Fraction(2887, 2500),
        Fraction(-1, 2): Fraction(63, 50),
        Fraction(-1, 4): Fraction(691, 500),
        Fraction(-1, 10): Fraction(194, 125),
    }
    h0 = h0_candidates.get(mu)
    if h0 is None:
        return False, f"No rational h0 configured for mu={mu}"

    r = Fraction(2) * (Fraction(1) + mu) - Fraction(2) * mu * h0
    s = -(Fraction(4) + c1 * (Fraction(1) + mu)) + mu * h0 * h0 + Fraction(2) * r * h0
    t = Fraction(2) * c1 - r * h0 * h0

    # Verify polynomial identity at 4 exact points (degree 3 => identical in Q[h])
    for h in (Fraction(0), Fraction(1), Fraction(2), Fraction(3)):
        lhs = -mu * h**3 + Fraction(2) * (Fraction(1) + mu) * h**2 - (Fraction(4) + c1 * (Fraction(1) + mu)) * h + Fraction(2) * c1
        rhs = (-mu * h + r) * (h - h0) ** 2 + s * h + t
        if lhs != rhs:
            return False, "Cubic SOS identity mismatch"

    if not (r > 0 and s >= 0 and t > 0):
        return False, f"Cubic SOS positivity failed: r={r}, s={s}, t={t}"

    if mu == Fraction(-1):
        if c1 * c1 - Fraction(64, 27) <= 0:
            return False, "Failed c1^2 > 64/27"

    return True, "EXACT_CUBIC_SOS_DOMINANCE"


def verify_all_n_certificate(cert: Dict[str, Any]) -> Tuple[bool, str]:
    z = Fraction(0)
    one = Fraction(1)
    mu = F(cert["mu"])
    alpha = F(cert["alpha"])
    beta = F(cert["beta"])
    c1 = F(cert["c_slope_exact"])
    cf_json = F(cert["cf"])
    lam = [F(x) for x in cert["lam"]]
    p_vec = [F(x) for x in cert["p_vec"]]
    v = [F(x) for x in cert["v"]]

    if not (mu < one and alpha > z and beta > z and len(lam) == 6 and len(p_vec) == 6 and len(v) == 3):
        return False, "Invalid all-N parameter dimensions or signs"
    if any(x < z for x in lam) or any(x < z for x in v):
        return False, "Negative lam or v entry"

    f_sum = (lam[0] - lam[1]) + (lam[2] - lam[3]) + Fraction(2) * (lam[4] - lam[5])
    cf = (lam[0] - lam[1]) + (lam[4] - lam[5])
    if f_sum != one:
        return False, f"f_sum={f_sum} != 1"
    if cf != cf_json:
        return False, f"cf mismatch: computed {cf} != json {cf_json}"
    if not (z <= cf <= one):
        return False, f"cf={cf} outside [0, 1]"
    if Fraction(2) * (v[0] + v[1] + v[2]) != c1:
        return False, f"2*sum(v) != c1"

    # Build 3x3 P
    P = [[z] * 3 for _ in range(3)]
    idx = 0
    for i in range(3):
        for j in range(i, 3):
            P[i][j] = p_vec[idx]
            P[j][i] = p_vec[idx]
            idx += 1

    # Build 4x4 S_step in basis [d_k, g_{k-1}, g_k, g_{k+1}]
    X = [[-one, z, z, z], [z, z, z, z], [beta, z, -alpha, z]]
    G = [[z, one, z, z], [z, z, one, z], [z, z, z, one]]
    U_k = [[one, z, z, z], [z, one, z, z], [z, z, one, z]]
    U_kp1 = [[beta, z, -alpha, z], [z, z, one, z], [z, z, z, one]]
    pairs = [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]

    S_step = quad_pullback(U_k, P)
    mat_add_inplace(S_step, quad_pullback(U_kp1, P), -one)
    for (i, j), lam_ij in zip(pairs, lam):
        if lam_ij != 0:
            mat_add_inplace(S_step, exact_interp_matrix(X[i], X[j], G[i], G[j], mu, one), -lam_ij)
    for j in range(3):
        if v[j] != 0:
            mat_add_inplace(S_step, exact_outer(G[j], -v[j]))

    ok_p, msg_p, _, _, D_p = exact_pivoted_ldlt(P)
    if not (ok_p and all(d > 0 for d in D_p)):
        return False, f"P not SPD: {msg_p}"

    ok_s, msg_s, _, _, D_s = exact_pivoted_ldlt(S_step)
    if not (ok_s and all(d > 0 for d in D_s)):
        return False, f"S_step not SPD: {msg_s}"

    # Verify boundary 2x2 S_init
    bnd = cert["boundary"]
    alpha0 = F(bnd["alpha0"])
    c_g0 = F(bnd["c_g0"])
    c_g1 = F(bnd["c_g1"])
    w0_eff = F(bnd["w0_eff"])
    w1_eff = F(bnd["w1_eff"])
    c0_no_lb = F(bnd["c0_no_lb"])
    c0_with_lb = F(bnd["c0_with_lb"])

    U1 = [[-alpha0, z], [one, z], [z, one]]
    Q_u1 = quad_pullback(U1, P)
    A01 = exact_interp_matrix([z, z], [-alpha0, z], [one, z], [z, one], mu, one)
    M = [[(one - cf) * A01[r][c] + Q_u1[r][c] for c in range(2)] for r in range(2)]
    S_init = [[c_g0 - M[0][0], -M[0][1]], [-M[1][0], c_g1 - M[1][1]]]

    ok_i, msg_i, _, _, D_i = exact_pivoted_ldlt(S_init)
    if not (ok_i and all(d > 0 for d in D_i)):
        return False, f"S_init not SPD: {msg_i}"

    if w0_eff != v[0] - c_g0 or w0_eff < z:
        return False, f"Invalid w0_eff"
    if w1_eff != v[0] + v[1] - c_g1 or w1_eff < z:
        return False, f"Invalid w1_eff"
    # N=2 has only one telescoping step: v[0] from step k=2 cannot contribute to ||g_1||^2.
    if v[1] < c_g1 or c1 <= z or c0_no_lb + Fraction(2) * c1 <= z:
        return False, "Invalid N=2 weight or denominator (v[1] < c_g1 or c1 <= 0 or c0_no_lb + 2*c1 <= 0)"
    if c0_no_lb != -(c1 + Fraction(2) * (c_g0 + c_g1)):
        return False, f"c0_no_lb mismatch"
    if c0_with_lb != c0_no_lb + one:
        return False, f"c0_with_lb mismatch"

    if mu == Fraction(-1) and "exact_beat_proof_c1sq_minus_64_27" in cert:
        expected_diff = F(cert["exact_beat_proof_c1sq_minus_64_27"])
        if c1 * c1 - Fraction(64, 27) != expected_diff or expected_diff <= z:
            return False, "c1^2 - 64/27 mismatch"

    ok_dom, msg_dom = verify_gd_cubic_dominance(mu, c1)
    if not ok_dom:
        return False, msg_dom

    return True, f"ALL-N SPD(3,4,2) c1={c1} > c_GD(mu={mu})"


def build_exact_coords(cert: Dict[str, Any]) -> Tuple[List[List[Fraction]], List[List[Fraction]], bool]:
    frontier = cert["frontier"]
    N = int(cert["N"])
    z = Fraction(0)
    one = Fraction(1)
    if frontier == "convex_gd":
        h = [F(x) for x in cert["params"]["h"]]
        assert len(h) == N
        d = N + 2
        X = [[z] * d for _ in range(N + 2)]
        G = [[z] * d for _ in range(N + 2)]
        X[0][0] = one
        for k in range(N):
            X[k + 1] = X[k][:]
            X[k + 1][k + 1] -= h[k]
        for k in range(N + 1):
            G[k][k + 1] = one
        return X, G, True
    elif frontier == "convex_hb":
        alpha = [F(x) for x in cert["params"]["alpha"]]
        beta = [F(x) for x in cert["params"]["beta"]]
        assert len(alpha) == N and len(beta) == max(N - 1, 0)
        d = N + 2
        X = [[z] * d for _ in range(N + 2)]
        G = [[z] * d for _ in range(N + 2)]
        X[0][0] = one
        for k in range(N + 1):
            G[k][k + 1] = one
        if N >= 1:
            X[1] = X[0][:]
            X[1][1] -= alpha[0]
        for k in range(1, N):
            X[k + 1] = [
                (one + beta[k - 1]) * X[k][a] - beta[k - 1] * X[k - 1][a]
                for a in range(d)
            ]
            X[k + 1][k + 1] -= alpha[k]
        return X, G, True
    elif frontier == "nonconvex_gd":
        h = [F(x) for x in cert["params"]["h"]]
        assert len(h) == N
        d = N + 1
        X = [[z] * d for _ in range(N + 1)]
        G = [[one if a == b else z for b in range(d)] for a in range(d)]
        for k in range(N):
            X[k + 1] = X[k][:]
            X[k + 1][k] -= h[k]
        return X, G, False
    elif frontier == "nonconvex_hb":
        alpha = [F(x) for x in cert["params"]["alpha"]]
        beta = [F(x) for x in cert["params"]["beta"]]
        assert len(alpha) == N and len(beta) == max(N - 1, 0)
        d = N + 1
        X = [[z] * d for _ in range(N + 1)]
        G = [[one if a == b else z for b in range(d)] for a in range(d)]
        if N >= 1:
            X[1][0] = -alpha[0]
        for k in range(1, N):
            X[k + 1] = [
                (one + beta[k - 1]) * X[k][a] - beta[k - 1] * X[k - 1][a]
                for a in range(d)
            ]
            X[k + 1][k] -= alpha[k]
        return X, G, False
    else:
        raise ValueError(f"Unknown frontier: {frontier}")


def verify_finite_n_certificate(cert: Dict[str, Any]) -> Tuple[bool, str]:
    z = Fraction(0)
    one = Fraction(1)
    N = int(cert["N"])
    L = F(cert.get("L", "1"))
    mu = F(cert["mu"])
    metric = cert["metric"]
    rho = F(cert["rho"])
    if not (L > z and mu < L and rho > z):
        return False, "Invalid L, mu, or rho"

    X, G, has_star = build_exact_coords(cert)
    n_pts = len(X)
    d = len(X[0])

    lam_entries = [(int(i), int(j), F(v)) for (i, j, v) in cert["lam"]]
    for i, j, v in lam_entries:
        if i == j or not (0 <= i < n_pts and 0 <= j < n_pts) or v < z:
            return False, f"Invalid multiplier ({i},{j},{v})"

    nu_lb = [F(v) for v in cert.get("nu_lb", ["0"] * (N + 1))]
    if len(nu_lb) != N + 1 or any(v < z for v in nu_lb):
        return False, "Invalid nu_lb"

    use_descent_lb = bool(cert.get("use_descent_lower_bound", True))

    tau_weights = None
    if metric in ("nc_ming_from_f", "ming_from_f"):
        tau_weights = [F(v) for v in cert["tau_weights"]]
        if len(tau_weights) != N + 1 or any(w < z for w in tau_weights) or sum(tau_weights) != one:
            return False, "Invalid tau_weights"
        if "tau_exact" in cert and F(cert["tau_exact"]) != qdiv(Fraction(2), rho):
            return False, "tau_exact != 2 / rho"

    # 1. Exact f_k coefficient vanishing
    f_res = [z] * (N + 1)
    if metric in ("f_from_f", "g_from_f", "ming_from_f", "nc_ming_from_f"):
        f_res[0] += rho
    if metric in ("f_from_x", "f_from_f"):
        f_res[N] -= one
    for i, j, v in lam_entries:
        if i <= N:
            f_res[i] -= v
        if j <= N:
            f_res[j] += v
    if not has_star:
        for k in range(N + 1):
            f_res[k] -= nu_lb[k]
    if any(r != z for r in f_res):
        return False, f"Nonzero f residual: {f_res}"

    # 2. Assemble exact rational Gram matrix S
    S = [[z] * d for _ in range(d)]
    if metric in ("f_from_x", "g_from_x", "x_from_x"):
        mat_add_inplace(S, exact_outer(X[0], rho))
    elif metric == "g_from_g":
        mat_add_inplace(S, exact_outer(G[0], rho))

    if metric in ("g_from_x", "g_from_f", "g_from_g"):
        mat_add_inplace(S, exact_outer(G[N], -one))
    elif metric == "x_from_x":
        mat_add_inplace(S, exact_outer(X[N], -one))
    elif metric in ("ming_from_f", "nc_ming_from_f"):
        assert tau_weights is not None
        for k in range(N + 1):
            if tau_weights[k] != z:
                mat_add_inplace(S, exact_outer(G[k], -tau_weights[k]))

    for i, j, v in lam_entries:
        if v != z:
            mat_add_inplace(S, exact_interp_matrix(X[i], X[j], G[i], G[j], mu, L), -v)

    if (not has_star) and use_descent_lb:
        inv2L = qdiv(Fraction(1, 2), L)
        for k in range(N + 1):
            if nu_lb[k] != z:
                mat_add_inplace(S, exact_outer(G[k], nu_lb[k] * inv2L))

    ok, msg, _, _, D = exact_pivoted_ldlt(S)
    if not ok:
        return False, msg

    rank = sum(1 for x in D if x > 0)
    return True, f"FINITE-N PSD(rank={rank}/{d}) rho={rho}"


def verify_sha256sums(data_dir: str) -> int:
    sums_path = os.path.join(data_dir, "SHA256SUMS.txt")
    if not os.path.isfile(sums_path):
        raise FileNotFoundError(f"Missing {sums_path}")
    manifest: Dict[str, str] = {}
    with open(sums_path, "r", encoding="utf-8") as fp:
        for line in fp:
            line = line.strip()
            if not line:
                continue
            expected, fname = line.split(None, 1)
            fname = fname.strip()
            if fname in manifest:
                raise ValueError(f"Duplicate SHA256SUMS entry for {fname}")
            manifest[fname] = expected

    disk_jsons = {f for f in os.listdir(data_dir) if f.endswith(".json")}
    manifest_names = set(manifest.keys())
    extra_on_disk = sorted(disk_jsons - manifest_names)
    missing_on_disk = sorted(manifest_names - disk_jsons)
    if extra_on_disk or missing_on_disk:
        raise ValueError(
            f"SHA256SUMS manifest bijection failed: extra_on_disk={extra_on_disk}, "
            f"missing_on_disk={missing_on_disk}"
        )

    for fname in sorted(manifest_names):
        fpath = os.path.join(data_dir, fname)
        with open(fpath, "rb") as bf:
            actual = hashlib.sha256(bf.read()).hexdigest()
        if actual != manifest[fname]:
            raise ValueError(
                f"SHA256 mismatch for {fname}: expected {manifest[fname]}, got {actual}"
            )
    return len(manifest)


def strip_lean_comments(src: str) -> str:
    """Strip Lean 4 `-- ...` line comments and nested `/- ... -/` block comments."""
    out: List[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    if depth != 0:
        raise AssertionError("Unterminated Lean block comment")
    return "".join(out)


def parse_lean_rat(expr: str) -> Fraction:
    """Parse an exact Lean rational literal like `(-1 : ℚ)`, `(23 / 20)`, `0`, `1` into Fraction."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        # Only peel outer parens if they match each other
        bal = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                bal += 1
            elif ch == ")":
                bal -= 1
                if bal == 0 and idx != len(s) - 1:
                    matched = False
                    break
        if matched:
            s = s[1:-1].strip()
        else:
            break
    # Strip trailing type ascriptions such as `: ℚ` or `: ℝ`
    s = re.sub(r"\s*:\s*[ℚℝ]\s*$", "", s).strip()
    while s.startswith("(") and s.endswith(")"):
        bal = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                bal += 1
            elif ch == ")":
                bal -= 1
                if bal == 0 and idx != len(s) - 1:
                    matched = False
                    break
        if matched:
            s = s[1:-1].strip()
        else:
            break
    s = re.sub(r"\s*:\s*[ℚℝ]\s*$", "", s).strip()
    m = re.fullmatch(r"(-?\d+)\s*/\s*(\d+)", s)
    if m:
        return Fraction(int(m.group(1)), int(m.group(2)))
    m_int = re.fullmatch(r"(-?\d+)", s)
    if m_int:
        return Fraction(int(m_int.group(1)), 1)
    raise AssertionError(f"Cannot parse Lean rational literal: {expr!r}")


def extract_lean_decl(code: str, kind: str, name: str) -> str:
    """Extract a top-level Lean `def` or `theorem` declaration block by exact identifier."""
    pat = re.compile(rf"^(?:private\s+)?{kind}\s+{re.escape(name)}\b", flags=re.M)
    m = pat.search(code)
    if not m:
        raise AssertionError(f"Lean sync failed: missing `{kind} {name}`")
    start = m.start()
    nxt = re.search(
        r"\n(?:(?:private\s+)?(?:def|theorem|lemma|structure|inductive)\s+|end\s+\w)",
        code[m.end():],
    )
    end = m.end() + nxt.start() if nxt else len(code)
    return code[start:end]


def parse_match_1d(expr: str, length: int) -> List[Fraction]:
    """Parse `fun i => match i.val with | 0 => q0 | 1 => q1 | _ => q_last` into a list of Fractions."""
    m = re.search(r"match\s+\w+\.val\s+with\s+(.*)", expr, flags=re.S)
    if not m:
        raise AssertionError(f"Expected 1D match expression, got: {expr!r}")
    arms = [a.strip() for a in m.group(1).split("|") if a.strip()]
    vals: Dict[int, Fraction] = {}
    default_val: Fraction | None = None
    for arm in arms:
        lhs, rhs = arm.split("=>", 1)
        lhs = lhs.strip()
        q = parse_lean_rat(rhs)
        if lhs == "_":
            default_val = q
        else:
            vals[int(lhs)] = q
    result: List[Fraction] = []
    for k in range(length):
        if k in vals:
            result.append(vals[k])
        elif default_val is not None:
            result.append(default_val)
        else:
            raise AssertionError(f"Missing match arm for index {k} in {expr!r}")
    return result


def parse_match_2d(expr: str, rows: int, cols: int) -> List[List[Fraction]]:
    """Parse `fun a b => match a.val, b.val with | i, j => q | _, _ => 0` into a matrix of Fractions."""
    m = re.search(r"match\s+\w+\.val\s*,\s*\w+\.val\s+with\s+(.*)", expr, flags=re.S)
    if not m:
        raise AssertionError(f"Expected 2D match expression, got: {expr!r}")
    arms = [a.strip() for a in m.group(1).split("|") if a.strip()]
    entries: Dict[Tuple[int, int], Fraction] = {}
    default_val: Fraction | None = None
    for arm in arms:
        lhs, rhs = arm.split("=>", 1)
        lhs = lhs.strip()
        q = parse_lean_rat(rhs)
        if re.fullmatch(r"_\s*,\s*_", lhs):
            default_val = q
        else:
            ri, ci = [int(x.strip()) for x in lhs.split(",")]
            entries[(ri, ci)] = q
    mat: List[List[Fraction]] = []
    for r in range(rows):
        row_list: List[Fraction] = []
        for c in range(cols):
            if (r, c) in entries:
                row_list.append(entries[(r, c)])
            elif default_val is not None:
                row_list.append(default_val)
            else:
                raise AssertionError(f"Missing 2D match arm for ({r},{c})")
        mat.append(row_list)
    return mat


def parse_lean_lam_list(decl: str) -> List[Tuple[int, int, Fraction]]:
    """Parse a Lean `List (Fin d × Fin d × ℚ)` declaration."""
    m = re.search(r"\[(.*)\]", decl, flags=re.S)
    if not m:
        raise AssertionError(f"Missing list literal in lam decl: {decl[:120]!r}")
    body = m.group(1)
    pat = re.compile(
        r"\(\s*⟨\s*(\d+)\s*,\s*by\s+omega\s*⟩\s*,\s*⟨\s*(\d+)\s*,\s*by\s+omega\s*⟩\s*,\s*([^)]+\)?)\s*\)"
    )
    items: List[Tuple[int, int, Fraction]] = []
    for mi in pat.finditer(body):
        items.append((int(mi.group(1)), int(mi.group(2)), parse_lean_rat(mi.group(3))))
    if not items:
        raise AssertionError(f"Parsed 0 entries from lam list: {decl[:120]!r}")
    return items


def assemble_finite_gram_matrix(cert: Dict[str, Any]) -> List[List[Fraction]]:
    """Independently assemble the exact rational finite-N Gram matrix S for Lean matrix sync."""
    z = Fraction(0)
    one = Fraction(1)
    N = int(cert["N"])
    L = F(cert.get("L", "1"))
    mu = F(cert["mu"])
    metric = cert["metric"]
    rho = F(cert["rho"])
    X, G, has_star = build_exact_coords(cert)
    d = len(X[0])
    lam_entries = [(int(i), int(j), F(v)) for (i, j, v) in cert["lam"]]
    nu_lb = [F(v) for v in cert.get("nu_lb", ["0"] * (N + 1))]
    use_descent_lb = bool(cert.get("use_descent_lower_bound", True))
    S = [[z] * d for _ in range(d)]
    if metric in ("f_from_x", "g_from_x", "x_from_x"):
        mat_add_inplace(S, exact_outer(X[0], rho))
    elif metric == "g_from_g":
        mat_add_inplace(S, exact_outer(G[0], rho))
    if metric in ("g_from_x", "g_from_f", "g_from_g"):
        mat_add_inplace(S, exact_outer(G[N], -one))
    elif metric == "x_from_x":
        mat_add_inplace(S, exact_outer(X[N], -one))
    elif metric in ("ming_from_f", "nc_ming_from_f"):
        tau_weights = [F(v) for v in cert["tau_weights"]]
        for k in range(N + 1):
            if tau_weights[k] != z:
                mat_add_inplace(S, exact_outer(G[k], -tau_weights[k]))
    for i, j, v in lam_entries:
        if v != z:
            mat_add_inplace(S, exact_interp_matrix(X[i], X[j], G[i], G[j], mu, L), -v)
    if (not has_star) and use_descent_lb:
        inv2L = qdiv(Fraction(1, 2), L)
        for k in range(N + 1):
            if nu_lb[k] != z:
                mat_add_inplace(S, exact_outer(G[k], nu_lb[k] * inv2L))
    return S


def check_lean_sync(repo_root: str) -> int:
    """Strict structural comment-stripped synchronization between data/*.json and Lean 4 declarations."""
    data_dir = os.path.join(repo_root, "data")
    lean_dir = os.path.join(repo_root, "lean", "NonconvexHBPEP")
    if not os.path.isdir(lean_dir):
        raise FileNotFoundError(f"Lean directory not found: {lean_dir}")

    alln_code = strip_lean_comments(open(os.path.join(lean_dir, "AllNNonconvexHB.lean"), "r", encoding="utf-8").read())
    fin_nc_code = strip_lean_comments(open(os.path.join(lean_dir, "FiniteNonconvexHB.lean"), "r", encoding="utf-8").read())
    fin_tv_code = strip_lean_comments(open(os.path.join(lean_dir, "FiniteTVHB.lean"), "r", encoding="utf-8").read())

    verified = 0

    # 1. All 5 All-N certificates: exact field-by-field + matrix P + theorem statement sync
    all_n_map = [
        ("all_n_nonconvex_mu_m1_clean.json", "mu_m1_clean"),
        ("all_n_nonconvex_mu_m1_opt.json", "mu_m1_opt"),
        ("all_n_hypoconvex_mu_m1_2.json", "mu_m1_2"),
        ("all_n_hypoconvex_mu_m1_4.json", "mu_m1_4"),
        ("all_n_hypoconvex_mu_m1_10.json", "mu_m1_10"),
    ]
    for fname, tag in all_n_map:
        cert = json.load(open(os.path.join(data_dir, fname), "r", encoding="utf-8"))
        decl = extract_lean_decl(alln_code, "def", f"cert_{tag}")
        fields: Dict[str, str] = {}
        cur_key: str | None = None
        for ln in decl.splitlines()[1:]:
            m_fld = re.match(r"^\s{2}([A-Za-z0-9_αβμ₁]+)\s*:=\s*(.*)$", ln)
            if m_fld:
                cur_key = m_fld.group(1)
                fields[cur_key] = m_fld.group(2)
            elif cur_key is not None:
                fields[cur_key] += "\n" + ln

        scalar_checks = [
            ("μ", F(cert["mu"])),
            ("α", F(cert["alpha"])),
            ("β", F(cert["beta"])),
            ("c₁", F(cert["c_slope_exact"])),
            ("cf", F(cert["cf"])),
            ("c_g0", F(cert["boundary"]["c_g0"])),
            ("c_g1", F(cert["boundary"]["c_g1"])),
        ]
        for lkey, expected in scalar_checks:
            if lkey not in fields:
                raise AssertionError(f"Lean sync failed: cert_{tag} missing field {lkey}")
            got = parse_lean_rat(fields[lkey])
            if got != expected:
                raise AssertionError(f"Lean sync failed: cert_{tag}.{lkey}={got} != JSON {expected}")
            verified += 1

        lam_lean = parse_match_1d(fields["lam"], 6)
        lam_json = [F(x) for x in cert["lam"]]
        if lam_lean != lam_json:
            raise AssertionError(f"Lean sync failed: cert_{tag}.lam mismatch")
        verified += 6

        v_lean = parse_match_1d(fields["v"], 3)
        v_json = [F(x) for x in cert["v"]]
        if v_lean != v_json:
            raise AssertionError(f"Lean sync failed: cert_{tag}.v mismatch")
        verified += 3

        p_lean = parse_match_2d(fields["P"], 3, 3)
        pv = [F(x) for x in cert["p_vec"]]
        p_json = [[Fraction(0)] * 3 for _ in range(3)]
        pidx = 0
        for i in range(3):
            for j in range(i, 3):
                p_json[i][j] = pv[pidx]
                p_json[j][i] = pv[pidx]
                pidx += 1
        if p_lean != p_json:
            raise AssertionError(f"Lean sync failed: cert_{tag}.P matrix mismatch")
        verified += 9

        # Also check exact theorem signatures for with_lb and no_lb
        pexpr = r"(\((?:[^()]|\([^()]*\))+\))"
        for variant, c0_key in (("with_lb", "c0_with_lb"), ("no_lb", "c0_no_lb")):
            tdecl = extract_lean_decl(alln_code, "theorem", f"all_n_hb_{tag}_{variant}")
            sig = tdecl.split(":= by", 1)[0]
            m_hb = re.search(
                rf"IsConstHeavyBall\s+L\s+{pexpr}\s+{pexpr}\s+{pexpr}\s+g\s+x",
                sig,
                flags=re.S,
            )
            if not m_hb:
                raise AssertionError(f"Lean sync failed: cannot parse IsConstHeavyBall in all_n_hb_{tag}_{variant}")
            a0_t, a_t, b_t = parse_lean_rat(m_hb.group(1)), parse_lean_rat(m_hb.group(2)), parse_lean_rat(m_hb.group(3))
            if a0_t != F(cert["boundary"]["alpha0"]) or a_t != F(cert["alpha"]) or b_t != F(cert["beta"]):
                raise AssertionError(f"Lean sync failed: Heavy-Ball params mismatch in theorem all_n_hb_{tag}_{variant}")
            m_den = re.search(
                rf"2\s*\*\s*L\s*/\s*\(\s*{pexpr}\s*\+\s*{pexpr}\s*\*\s*\(N\s*:\s*ℝ\)\s*\)",
                sig,
                flags=re.S,
            )
            if not m_den:
                raise AssertionError(f"Lean sync failed: cannot parse denominator in all_n_hb_{tag}_{variant}")
            c0_t, c1_t = parse_lean_rat(m_den.group(1)), parse_lean_rat(m_den.group(2))
            if c0_t != F(cert["boundary"][c0_key]) or c1_t != F(cert["c_slope_exact"]):
                raise AssertionError(
                    f"Lean sync failed: all_n_hb_{tag}_{variant} denom ({c0_t}, {c1_t}) != "
                    f"JSON ({F(cert['boundary'][c0_key])}, {F(cert['c_slope_exact'])})"
                )
            verified += 5

    # 2. All 10 Finite-N Nonconvex HB certificates: X, lam, nu, tau, and theorem signature
    for N in range(2, 7):
        for mode in ("with_lb", "no_lb"):
            prefix = f"nc_hb_N{N}_{mode}"
            cert = json.load(open(os.path.join(data_dir, f"{prefix}.json"), "r", encoding="utf-8"))
            X_json, _, _ = build_exact_coords(cert)
            d = N + 1

            x_decl = extract_lean_decl(fin_nc_code, "def", f"{prefix}_X")
            x_lean = parse_match_2d(x_decl, d, d)
            if x_lean != X_json:
                raise AssertionError(f"Lean sync failed: {prefix}_X matrix mismatch")
            verified += d * d

            lam_decl = extract_lean_decl(fin_nc_code, "def", f"{prefix}_lam")
            lam_lean = parse_lean_lam_list(lam_decl)
            lam_json = [(int(i), int(j), F(v)) for (i, j, v) in cert["lam"]]
            if lam_lean != lam_json:
                raise AssertionError(f"Lean sync failed: {prefix}_lam mismatch")
            verified += len(lam_json)

            nu_decl = extract_lean_decl(fin_nc_code, "def", f"{prefix}_nu")
            nu_lean = parse_match_1d(nu_decl, d)
            nu_json = [F(v) for v in cert["nu_lb"]]
            if nu_lean != nu_json:
                raise AssertionError(f"Lean sync failed: {prefix}_nu mismatch")
            verified += d

            tau_decl = extract_lean_decl(fin_nc_code, "def", f"{prefix}_tau")
            tau_lean = parse_match_1d(tau_decl, d)
            tau_json = [F(v) for v in cert["tau_weights"]]
            if tau_lean != tau_json:
                raise AssertionError(f"Lean sync failed: {prefix}_tau mismatch")
            verified += d

            bdecl = extract_lean_decl(fin_nc_code, "theorem", f"{prefix}_bound")
            sig = bdecl.split(":= by", 1)[0]
            m_rho = re.search(rf"‖g \(x k\)‖ \^ 2 ≤ {pexpr} \* L \*", sig)
            if not m_rho or parse_lean_rat(m_rho.group(1)) != F(cert["rho"]):
                raise AssertionError(f"Lean sync failed: {prefix}_bound rho mismatch")
            m_hb = re.search(
                r"IsTVHeavyBall\s+L\s+\(fun\s+i\s*:\s*Fin\s+\d+\s*=>\s*(match\s+i\.val\s+with.*?)\)\s+"
                r"\(fun\s+i\s*:\s*Fin\s+\d+\s*=>\s*(match\s+i\.val\s+with.*?)\)\s+g\s+x",
                sig,
                flags=re.S,
            )
            if not m_hb:
                raise AssertionError(f"Lean sync failed: cannot parse IsTVHeavyBall in {prefix}_bound")
            alpha_lean = parse_match_1d(m_hb.group(1), N)
            beta_lean = parse_match_1d(m_hb.group(2), N - 1)
            if alpha_lean != [F(x) for x in cert["params"]["alpha"]] or beta_lean != [F(x) for x in cert["params"]["beta"]]:
                raise AssertionError(f"Lean sync failed: {prefix}_bound schedule mismatch")
            verified += 1 + N + (N - 1)

    # 3. All 5 Finite-N Convex / Strongly-Convex TV-HB certificates: X, lam, S (N=8), and theorem signature
    for prefix in ("conv_tvhb_f_N2", "conv_tvhb_f_N3", "conv_tvhb_f_N4", "conv_tvhb_f_N8", "sc10_tvhb_f_N5"):
        cert = json.load(open(os.path.join(data_dir, f"{prefix}.json"), "r", encoding="utf-8"))
        N = int(cert["N"])
        d = N + 2
        X_json, _, _ = build_exact_coords(cert)

        x_decl = extract_lean_decl(fin_tv_code, "def", f"{prefix}_X")
        x_lean = parse_match_2d(x_decl, d, d)
        if x_lean != X_json:
            raise AssertionError(f"Lean sync failed: {prefix}_X matrix mismatch")
        verified += d * d

        lam_decl = extract_lean_decl(fin_tv_code, "def", f"{prefix}_lam")
        lam_lean = parse_lean_lam_list(lam_decl)
        lam_json = [(int(i), int(j), F(v)) for (i, j, v) in cert["lam"]]
        if lam_lean != lam_json:
            raise AssertionError(f"Lean sync failed: {prefix}_lam mismatch")
        verified += len(lam_json)

        if prefix == "conv_tvhb_f_N8":
            s_decl = extract_lean_decl(fin_tv_code, "def", "conv_tvhb_f_N8_S")
            s_lean = parse_match_2d(s_decl, d, d)
            s_json = assemble_finite_gram_matrix(cert)
            if s_lean != s_json:
                raise AssertionError("Lean sync failed: conv_tvhb_f_N8_S 10x10 Gram matrix mismatch")
            verified += d * d

        bdecl = extract_lean_decl(fin_tv_code, "theorem", f"{prefix}_bound")
        sig = bdecl.split(":= by", 1)[0]
        m_mu = re.search(rf"SmoothHypoconvexInterp\s+\({pexpr}\s*\*\s*L\)\s+L", sig)
        if not m_mu or parse_lean_rat(m_mu.group(1)) != F(cert["mu"]):
            raise AssertionError(f"Lean sync failed: {prefix}_bound mu mismatch")
        m_rho = re.search(rf"-\s*f\s+x_star\s*≤\s*{pexpr}\s*\*\s*L\s*\*", sig)
        if not m_rho or parse_lean_rat(m_rho.group(1)) != F(cert["rho"]):
            raise AssertionError(f"Lean sync failed: {prefix}_bound rho mismatch")
        m_hb = re.search(
            r"IsTVHeavyBall\s+L\s+\(fun\s+i\s*:\s*Fin\s+\d+\s*=>\s*(match\s+i\.val\s+with.*?)\)\s+"
            r"\(fun\s+i\s*:\s*Fin\s+\d+\s*=>\s*(match\s+i\.val\s+with.*?)\)\s+g\s+x",
            sig,
            flags=re.S,
        )
        if not m_hb:
            raise AssertionError(f"Lean sync failed: cannot parse IsTVHeavyBall in {prefix}_bound")
        alpha_lean = parse_match_1d(m_hb.group(1), N)
        beta_lean = parse_match_1d(m_hb.group(2), N - 1)
        if alpha_lean != [F(x) for x in cert["params"]["alpha"]] or beta_lean != [F(x) for x in cert["params"]["beta"]]:
            raise AssertionError(f"Lean sync failed: {prefix}_bound schedule mismatch")
        verified += 2 + N + (N - 1)

    return verified


def format_fraction_dec(q: Fraction, digits: int) -> str:
    """Zero-float exact decimal rounding of a Fraction to `digits` decimal places."""
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scale = 10 ** digits
    scaled_num = aq.numerator * scale
    quot, rem = divmod(scaled_num, aq.denominator)
    if 2 * rem > aq.denominator or (2 * rem == aq.denominator and quot % 2 == 1):
        quot += 1
    int_part, frac_part = divmod(quot, scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def check_paper_sync(repo_root: str) -> int:
    """Verify zero-float synchronization between data/*.json and paper/Nonconvex_HB_PEP_Lean4.tex."""
    data_dir = os.path.join(repo_root, "data")
    tex_path = os.path.join(repo_root, "paper", "Nonconvex_HB_PEP_Lean4.tex")
    if not os.path.isfile(tex_path):
        raise FileNotFoundError(f"LaTeX paper not found: {tex_path}")
    tex = open(tex_path, "r", encoding="utf-8").read()

    def extract_table(label: str) -> str:
        m = re.search(
            rf"\\label\{{{re.escape(label)}\}}.*?\\begin\{{tabular\}}(.*?)\\end\{{tabular\}}",
            tex,
            flags=re.S,
        )
        if not m:
            raise AssertionError(f"Paper sync failed: could not locate table \\label{{{label}}}")
        return m.group(1)

    verified = 0

    # 1. Table 1 (tab:all_n): verify c_1 (exact + decimal), c_0^{lb}, c_0^{no} (if shown), N_0
    tab1 = extract_table("tab:all_n")
    all_n_spec = [
        ("all_n_nonconvex_mu_m1_clean.json", r"-1\$?\s*\(clean\)", "2089"),
        ("all_n_nonconvex_mu_m1_opt.json", r"-1\$?\s*\(refined\)", "1918"),
        ("all_n_hypoconvex_mu_m1_2.json", r"-1/2", "372"),
        ("all_n_hypoconvex_mu_m1_4.json", r"-1/4", "123"),
        ("all_n_hypoconvex_mu_m1_10.json", r"-1/10", "47"),
    ]
    tab1_rows = [ln.strip() for ln in tab1.splitlines() if "&" in ln and "\\\\" in ln and not ln.strip().startswith("%")]
    for fname, row_pat, n0_str in all_n_spec:
        cert = json.load(open(os.path.join(data_dir, fname), "r", encoding="utf-8"))
        c1 = F(cert["c_slope_exact"])
        c0_lb = F(cert["boundary"]["c0_with_lb"])
        c0_no = F(cert["boundary"]["c0_no_lb"])
        matched = [r for r in tab1_rows if re.search(row_pat, r.split("&")[0])]
        if len(matched) != 1:
            raise AssertionError(f"Paper sync failed: expected 1 row matching {row_pat} in tab:all_n, got {len(matched)}")
        row = matched[0]
        # Exact rational c1
        frac_pat = rf"\\frac\{{{c1.numerator}\}}\{{{c1.denominator}\}}"
        if not re.search(frac_pat, row):
            raise AssertionError(f"Paper sync failed: {fname} c1={c1} not found in tab:all_n row: {row}")
        verified += 1
        # Decimal c1 (6 dp)
        c1_dec = format_fraction_dec(c1, 6)
        if c1_dec not in row:
            raise AssertionError(f"Paper sync failed: {fname} c1 decimal {c1_dec} not found in tab:all_n row: {row}")
        verified += 1
        # Decimal c0_lb (check exact match to printed precision, 5..8 dp)
        c0_matches = re.findall(r"-\d+\.\d{5,8}", row)
        if not c0_matches:
            raise AssertionError(f"Paper sync failed: no negative c0 decimal found in tab:all_n row: {row}")
        printed_c0_lb = c0_matches[0]
        dp = len(printed_c0_lb.split(".")[1])
        expected_c0_lb = format_fraction_dec(c0_lb, dp)
        if printed_c0_lb != expected_c0_lb:
            raise AssertionError(
                f"Paper sync failed: {fname} tab:all_n printed c0_lb={printed_c0_lb}, expected {expected_c0_lb} (exact={float_free_str(c0_lb)})"
            )
        verified += 1
        if len(c0_matches) >= 2:
            printed_c0_no = c0_matches[1]
            dp_no = len(printed_c0_no.split(".")[1])
            expected_c0_no = format_fraction_dec(c0_no, dp_no)
            if printed_c0_no != expected_c0_no:
                raise AssertionError(
                    f"Paper sync failed: {fname} tab:all_n printed c0_no={printed_c0_no}, expected {expected_c0_no}"
                )
            verified += 1
        # Crossover N0 (allow optional LaTeX comma like 1{,}918)
        row_clean = row.replace("{,}", "").replace(",", "")
        if not re.search(rf"\b{n0_str}\b", row_clean):
            raise AssertionError(f"Paper sync failed: {fname} crossover N0={n0_str} not found in tab:all_n row: {row}")
        verified += 1

    # 2. Table 2 (tab:finite_nc): verify all 10 finite-N nonconvex rho & tau_HB
    tab2 = extract_table("tab:finite_nc")
    tab2_rows = [ln.strip() for ln in tab2.splitlines() if "&" in ln and "\\\\" in ln and not ln.strip().startswith("%")]
    for N in range(2, 7):
        for mode in ("with_lb", "no_lb"):
            fname = f"nc_hb_N{N}_{mode}.json"
            cert = json.load(open(os.path.join(data_dir, fname), "r", encoding="utf-8"))
            rho = F(cert["rho"])
            tau = F(cert["tau_exact"])
            mode_tex = mode.replace("_", r"\_")
            matched = [r for r in tab2_rows if re.match(rf"^{N}\s*&", r) and mode_tex in r]
            if len(matched) != 1:
                raise AssertionError(f"Paper sync failed: expected 1 row for {fname} in tab:finite_nc, got {len(matched)}")
            row = matched[0]
            rho_pat = rf"{rho.numerator}\s*/\s*{rho.denominator}"
            if not re.search(rho_pat, row):
                raise AssertionError(f"Paper sync failed: {fname} rho={rho} not found in tab:finite_nc row: {row}")
            verified += 1
            tau_dec = format_fraction_dec(tau, 8)
            if tau_dec not in row:
                raise AssertionError(f"Paper sync failed: {fname} tau={tau_dec} not found in tab:finite_nc row: {row}")
            verified += 1

    # 3. Table 3 (tab:tvhb): verify conv_tvhb_f N=2..8, sc10_tvhb_f N=2..5, sc10_gd_f N=2..5
    tab3 = extract_table("tab:tvhb")
    parts = re.split(r"\\multicolumn\{7\}\{c\}", tab3)
    if len(parts) < 3:
        raise AssertionError("Paper sync failed: tab:tvhb missing (a)/(b) subtables")
    tab3a_rows = [ln.strip() for ln in parts[1].splitlines() if "&" in ln and "\\\\" in ln and re.match(r"^\d+\s*&", ln.strip())]
    tab3b_rows = [ln.strip() for ln in parts[2].splitlines() if "&" in ln and "\\\\" in ln and re.match(r"^\d+\s*&", ln.strip())]

    for N in range(2, 9):
        fname = f"conv_tvhb_f_N{N}.json"
        cert = json.load(open(os.path.join(data_dir, fname), "r", encoding="utf-8"))
        rho = F(cert["rho"])
        matched = [r for r in tab3a_rows if re.match(rf"^{N}\s*&", r)]
        if len(matched) != 1:
            raise AssertionError(f"Paper sync failed: expected 1 row for {fname} in tab:tvhb(a)")
        row = matched[0]
        if not re.search(rf"{rho.numerator}\s*/\s*{rho.denominator}", row):
            raise AssertionError(f"Paper sync failed: {fname} rho={rho} not found in tab:tvhb(a)")
        if format_fraction_dec(rho, 8) not in row:
            raise AssertionError(f"Paper sync failed: {fname} decimal {format_fraction_dec(rho, 8)} not found in tab:tvhb(a)")
        verified += 2

    for N in range(2, 6):
        c_hb = json.load(open(os.path.join(data_dir, f"sc10_tvhb_f_N{N}.json"), "r", encoding="utf-8"))
        c_gd = json.load(open(os.path.join(data_dir, f"sc10_gd_f_N{N}.json"), "r", encoding="utf-8"))
        rho_hb = F(c_hb["rho"])
        rho_gd = F(c_gd["rho"])
        matched = [r for r in tab3b_rows if re.match(rf"^{N}\s*&", r)]
        if len(matched) != 1:
            raise AssertionError(f"Paper sync failed: expected 1 row for sc10 N={N} in tab:tvhb(b)")
        row = matched[0]
        if not re.search(rf"{rho_hb.numerator}\s*/\s*{rho_hb.denominator}", row):
            raise AssertionError(f"Paper sync failed: sc10_tvhb_f_N{N} rho={rho_hb} not found in tab:tvhb(b)")
        if format_fraction_dec(rho_hb, 8) not in row:
            raise AssertionError(f"Paper sync failed: sc10_tvhb_f_N{N} decimal {format_fraction_dec(rho_hb, 8)} not found in tab:tvhb(b)")
        if format_fraction_dec(rho_gd, 8) not in row:
            raise AssertionError(f"Paper sync failed: sc10_gd_f_N{N} decimal {format_fraction_dec(rho_gd, 8)} not found in tab:tvhb(b)")
        verified += 3

    # 4. Non-Silver convex GD gradient norm G_2, G_4, G_5, G_6 in prose
    for N in (2, 4, 5, 6):
        cert = json.load(open(os.path.join(data_dir, f"conv_gd_g_N{N}.json"), "r", encoding="utf-8"))
        rho = F(cert["rho"])
        dec = format_fraction_dec(rho, 8)
        if dec not in tex:
            raise AssertionError(f"Paper sync failed: conv_gd_g_N{N} decimal {dec} not found in paper")
        verified += 1

    # 5. Anytime k^1.2 exact rational stepsizes in prose
    anytime_cert = json.load(open(os.path.join(data_dir, "anytime_k12_N4_prefix4.json"), "r", encoding="utf-8"))
    for h_str in anytime_cert["params"]["h"]:
        hq = F(h_str)
        if not re.search(rf"\\frac\{{{hq.numerator}\}}\{{{hq.denominator}\}}", tex):
            raise AssertionError(f"Paper sync failed: anytime stepsize {hq} not found in paper")
        verified += 1

    return verified


def float_free_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-float exact rational PEP & Lyapunov SOS verifier.")
    parser.add_argument(
        "--data-dir",
        default=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data"),
        help="Path to directory containing JSON certificates and SHA256SUMS.txt",
    )
    parser.add_argument(
        "--repo-root",
        default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        help="Path to repository root for --check-lean and --check-paper",
    )
    parser.add_argument("--check-lean", action="store_true", help="Also verify strict structural sync with Lean 4 sources")
    parser.add_argument("--check-paper", action="store_true", help="Also verify exact sync with paper/Nonconvex_HB_PEP_Lean4.tex")
    args = parser.parse_args()

    n_hashes = verify_sha256sums(args.data_dir)
    print(f"[SHA256] Verified exact bijection of {n_hashes}/{n_hashes} certificate checksums in {args.data_dir}")

    json_files = sorted(f for f in os.listdir(args.data_dir) if f.endswith(".json"))
    n_all_n = 0
    n_finite = 0
    for fname in json_files:
        fpath = os.path.join(args.data_dir, fname)
        with open(fpath, "r", encoding="utf-8") as fp:
            cert = json.load(fp)
        kind = cert.get("kind")
        if kind == "all_n_lyapunov":
            ok, msg = verify_all_n_certificate(cert)
            n_all_n += 1
        elif kind == "finite_n_pep":
            ok, msg = verify_finite_n_certificate(cert)
            n_finite += 1
        else:
            ok, msg = False, f"Unknown kind: {kind}"
        status = "PASS" if ok else "FAIL"
        print(f"  [{status}] {fname:36s} {msg}")
        if not ok:
            return 1

    if not (n_all_n == 5 and n_finite == 41):
        print(
            f"[PYTHON ZERO-FLOAT] FAIL: expected exactly 5 All-N + 41 Finite-N = 46 certificates, "
            f"got {n_all_n} + {n_finite} = {n_all_n + n_finite}."
        )
        return 1

    print(f"[PYTHON ZERO-FLOAT] PASS: {n_all_n} All-N Lyapunov + {n_finite} Finite-N PEP = {n_all_n + n_finite}/46 verified.")

    repo_root = args.repo_root
    if args.check_lean:
        n_sync = check_lean_sync(repo_root)
        print(f"[LEAN SYNC] PASS: {n_sync} exact structural fields/entries/matrices verified across all 20 Lean 4 certificates.")

    if args.check_paper:
        n_paper = check_paper_sync(repo_root)
        print(f"[PAPER SYNC] PASS: {n_paper} paper table/prose constants verified against JSON certificates.")

    return 0


if __name__ == "__main__":
    sys.exit(main())
