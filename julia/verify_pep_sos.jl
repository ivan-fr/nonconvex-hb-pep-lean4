#!/usr/bin/env julia
# Independent Zero-Float Exact Rational{BigInt} Verifier for PEP & Lyapunov SOS Certificates.
# Pure Julia stdlib ONLY (zero external packages, zero floating-point arithmetic).

const Q = Rational{BigInt}

# ---------------------------------------------------------------------------
# Minimal pure-stdlib JSON parser (handles objects, arrays, strings, ints, bools)
# ---------------------------------------------------------------------------
mutable struct JsonParser
    s::String
    i::Int
    n::Int
end

function skip_ws!(p::JsonParser)
    while p.i <= p.n && (p.s[p.i] == ' ' || p.s[p.i] == '\n' || p.s[p.i] == '\r' || p.s[p.i] == '\t')
        p.i = nextind(p.s, p.i)
    end
end

function parse_string!(p::JsonParser)::String
    @assert p.s[p.i] == '"'
    p.i = nextind(p.s, p.i)
    buf = IOBuffer()
    while p.i <= p.n
        c = p.s[p.i]
        p.i = nextind(p.s, p.i)
        if c == '"'
            return String(take!(buf))
        elseif c == '\\'
            esc = p.s[p.i]
            p.i = nextind(p.s, p.i)
            write(buf, esc)
        else
            write(buf, c)
        end
    end
    error("Unterminated JSON string")
end

function parse_value!(p::JsonParser)::Any
    skip_ws!(p)
    c = p.s[p.i]
    if c == '{'
        p.i = nextind(p.s, p.i)
        d = Dict{String, Any}()
        skip_ws!(p)
        if p.s[p.i] == '}'
            p.i = nextind(p.s, p.i)
            return d
        end
        while true
            skip_ws!(p)
            k = parse_string!(p)
            skip_ws!(p)
            @assert p.s[p.i] == ':'
            p.i = nextind(p.s, p.i)
            d[k] = parse_value!(p)
            skip_ws!(p)
            sep = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if sep == '}'
                return d
            end
            @assert sep == ','
        end
    elseif c == '['
        p.i = nextind(p.s, p.i)
        arr = Any[]
        skip_ws!(p)
        if p.s[p.i] == ']'
            p.i = nextind(p.s, p.i)
            return arr
        end
        while true
            push!(arr, parse_value!(p))
            skip_ws!(p)
            sep = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if sep == ']'
                return arr
            end
            @assert sep == ','
        end
    elseif c == '"'
        return parse_string!(p)
    elseif c == 't'
        @assert startswith(SubString(p.s, p.i), "true")
        p.i += 4
        return true
    elseif c == 'f'
        @assert startswith(SubString(p.s, p.i), "false")
        p.i += 5
        return false
    elseif c == 'n'
        @assert startswith(SubString(p.s, p.i), "null")
        p.i += 4
        return nothing
    else
        start_i = p.i
        while p.i <= p.n && (p.s[p.i] == '-' || isdigit(p.s[p.i]))
            p.i = nextind(p.s, p.i)
        end
        tok = p.s[start_i:prevind(p.s, p.i)]
        return parse(BigInt, tok)
    end
end

function parse_json_file(path::String)
    txt = read(path, String)
    p = JsonParser(txt, firstindex(txt), lastindex(txt))
    return parse_value!(p)
end

# ---------------------------------------------------------------------------
# Exact Rational{BigInt} helpers
# ---------------------------------------------------------------------------
function to_q(x)::Q
    if x isa Q
        return x
    elseif x isa Integer
        return Q(BigInt(x), BigInt(1))
    elseif x isa AbstractString
        s = strip(x)
        slash = findfirst('/', s)
        if slash === nothing
            return Q(parse(BigInt, s), BigInt(1))
        else
            num = parse(BigInt, s[firstindex(s):prevind(s, slash)])
            den = parse(BigInt, s[nextind(s, slash):lastindex(s)])
            return Q(num, den)
        end
    else
        error("Refusing non-exact value of type $(typeof(x))")
    end
end

function outer_sym(u::Vector{Q}, v::Vector{Q}, scale::Q)::Matrix{Q}
    d = length(u)
    half = Q(1, 2) * scale
    M = zeros(Q, d, d)
    for a in 1:d, b in 1:d
        M[a, b] = half * (u[a] * v[b] + v[a] * u[b])
    end
    return M
end

function outer_sq(u::Vector{Q}, scale::Q)::Matrix{Q}
    d = length(u)
    M = zeros(Q, d, d)
    for a in 1:d, b in 1:d
        M[a, b] = scale * u[a] * u[b]
    end
    return M
end

function interp_matrix(xi::Vector{Q}, xj::Vector{Q}, gi::Vector{Q}, gj::Vector{Q}, mu::Q, L::Q)::Matrix{Q}
    dx = xi .- xj
    dg = gi .- gj
    c = Q(1, 2) // (L - mu)
    A = outer_sym(gj, dx, Q(-1))
    A .-= c .* outer_sq(dg, Q(1))
    if mu != 0
        A .-= (c * mu * L) .* outer_sq(dx, Q(1))
        A .+= outer_sym(dg, dx, Q(2) * c * mu)
    end
    return A
end

function exact_pivoted_ldlt(S_in::Matrix{Q})
    d = size(S_in, 1)
    for i in 1:d, j in (i+1):d
        S_in[i, j] == S_in[j, i] || return (false, "Not symmetric", Int[], zeros(Q, d, d), zeros(Q, d))
    end
    M = copy(S_in)
    perm = collect(1:d)
    Lm = Matrix{Q}(undef, d, d)
    for i in 1:d, j in 1:d
        Lm[i, j] = (i == j) ? Q(1) : Q(0)
    end
    D = zeros(Q, d)

    for k in 1:d
        for i in k:d
            M[i, i] >= 0 || return (false, "Negative pivot at step $k", perm, Lm, D)
        end
        piv = k
        for i in (k+1):d
            if M[i, i] > M[piv, piv]
                piv = i
            end
        end
        if M[piv, piv] == 0
            for i in k:d, j in k:d
                M[i, j] == 0 || return (false, "Zero diag with nonzero off-diag at ($i,$j)", perm, Lm, D)
            end
            break
        end
        if piv != k
            perm[k], perm[piv] = perm[piv], perm[k]
            for j in 1:d
                M[k, j], M[piv, j] = M[piv, j], M[k, j]
            end
            for i in 1:d
                M[i, k], M[i, piv] = M[i, piv], M[i, k]
            end
            for c in 1:(k-1)
                Lm[k, c], Lm[piv, c] = Lm[piv, c], Lm[k, c]
            end
        end
        dk = M[k, k]
        D[k] = dk
        for i in (k+1):d
            Lm[i, k] = M[i, k] // dk
        end
        for i in (k+1):d
            lik = Lm[i, k]
            lik == 0 && continue
            for j in i:d
                val = M[i, j] - lik * M[k, j]
                M[i, j] = val
                M[j, i] = val
            end
        end
        for i in (k+1):d
            M[i, k] = Q(0)
            M[k, i] = Q(0)
        end
    end

    # Independent entry-by-entry exact reconstruction check
    for i in 1:d, j in 1:d
        lhs = S_in[perm[i], perm[j]]
        rhs = Q(0)
        for r in 1:min(i, j)
            if D[r] != 0 && Lm[i, r] != 0 && Lm[j, r] != 0
                rhs += Lm[i, r] * D[r] * Lm[j, r]
            end
        end
        lhs == rhs || return (false, "Reconstruction mismatch at ($i,$j)", perm, Lm, D)
    end
    return (true, "OK", perm, Lm, D)
end

function verify_all_n(cert::Dict{String, Any})
    z, one = Q(0), Q(1)
    mu = to_q(cert["mu"])
    alpha = to_q(cert["alpha"])
    beta = to_q(cert["beta"])
    c1 = to_q(cert["c_slope_exact"])
    cf_json = to_q(cert["cf"])
    lam = [to_q(x) for x in cert["lam"]]
    p_vec = [to_q(x) for x in cert["p_vec"]]
    v = [to_q(x) for x in cert["v"]]

    @assert mu < one && alpha > z && beta > z
    @assert all(x -> x >= z, lam) && all(x -> x >= z, v)
    f_sum = (lam[1] - lam[2]) + (lam[3] - lam[4]) + Q(2) * (lam[5] - lam[6])
    cf = (lam[1] - lam[2]) + (lam[5] - lam[6])
    @assert f_sum == one
    @assert cf == cf_json && z <= cf <= one
    @assert Q(2) * (v[1] + v[2] + v[3]) == c1

    P = zeros(Q, 3, 3)
    idx = 1
    for i in 1:3, j in i:3
        P[i, j] = p_vec[idx]
        P[j, i] = p_vec[idx]
        idx += 1
    end

    X = [Q[-1, 0, 0, 0], Q[0, 0, 0, 0], Q[beta, 0, -alpha, 0]]
    G = [Q[0, 1, 0, 0], Q[0, 0, 1, 0], Q[0, 0, 0, 1]]
    Uk = Q[1 0 0 0; 0 1 0 0; 0 0 1 0]
    Ukp1 = Q[beta 0 -alpha 0; 0 0 1 0; 0 0 0 1]
    pairs = [(1, 2), (2, 1), (2, 3), (3, 2), (1, 3), (3, 1)]

    S_step = transpose(Uk) * P * Uk - transpose(Ukp1) * P * Ukp1
    for ((i, j), lval) in zip(pairs, lam)
        if lval != 0
            S_step .-= lval .* interp_matrix(X[i], X[j], G[i], G[j], mu, one)
        end
    end
    for j in 1:3
        if v[j] != 0
            S_step .-= outer_sq(G[j], v[j])
        end
    end

    ok_p, msg_p, _, _, Dp = exact_pivoted_ldlt(P)
    @assert ok_p && all(d -> d > 0, Dp) "P failed: $msg_p"
    ok_s, msg_s, _, _, Ds = exact_pivoted_ldlt(S_step)
    @assert ok_s && all(d -> d > 0, Ds) "S_step failed: $msg_s"

    bnd = cert["boundary"]
    alpha0 = to_q(bnd["alpha0"])
    c_g0 = to_q(bnd["c_g0"])
    c_g1 = to_q(bnd["c_g1"])
    w0_eff = to_q(bnd["w0_eff"])
    w1_eff = to_q(bnd["w1_eff"])
    c0_no_lb = to_q(bnd["c0_no_lb"])
    c0_with_lb = to_q(bnd["c0_with_lb"])

    U1 = Q[-alpha0 0; 1 0; 0 1]
    Q_u1 = transpose(U1) * P * U1
    A01 = interp_matrix(Q[0, 0], Q[-alpha0, 0], Q[1, 0], Q[0, 1], mu, one)
    M = (one - cf) .* A01 .+ Q_u1
    S_init = Q[c_g0 - M[1, 1]  -M[1, 2]; -M[2, 1]  c_g1 - M[2, 2]]
    ok_i, msg_i, _, _, Di = exact_pivoted_ldlt(S_init)
    @assert ok_i && all(d -> d > 0, Di) "S_init failed: $msg_i"

    @assert w0_eff == v[1] - c_g0 && w0_eff >= z
    @assert w1_eff == v[1] + v[2] - c_g1 && w1_eff >= z
    # N=2 has only one telescoping step: v[1] (0-indexed v_0) from step k=2 cannot contribute to ||g_1||^2.
    if !(v[2] >= c_g1 && c1 > z && c0_no_lb + Q(2) * c1 > z)
        error("Invalid N=2 weight or denominator (v[2] < c_g1 or c1 <= 0 or c0_no_lb + 2*c1 <= 0)")
    end
    @assert c0_no_lb == -(c1 + Q(2) * (c_g0 + c_g1))
    @assert c0_with_lb == c0_no_lb + one

    # Exact rational GD dominance across ALL 4 regimes mu in {-1, -1/2, -1/4, -1/10}:
    # 1. First branch h in (0, 1] of Rotaru-Glineur-Patrinos Thm 2.4:
    #    2*h + mu*h^2/(1 - mu) <= 2 + mu/(1 - mu) < c1.
    @assert Q(-1) <= mu && mu < z
    @assert c1 > Q(2) + mu // (one - mu) "Failed first-branch GD slope dominance"

    # 2. Second branch h in [1, 2) (and all h >= 0 with 2 - (1 + mu)*h > 0):
    #    c1*(2 - (1 + mu)*h) - h*(4 - 2*(1 + mu)*h + mu*h^2)
    #      = (-mu*h + r)*(h - h0)^2 + s*h + t > 0 with r > 0, s >= 0, t > 0.
    h0 = if mu == Q(-1)
        @assert c1 * c1 > Q(64, 27)
        Q(2887, 2500)
    elseif mu == Q(-1, 2)
        Q(63, 50)
    elseif mu == Q(-1, 4)
        Q(691, 500)
    elseif mu == Q(-1, 10)
        Q(194, 125)
    else
        error("Unconfigured mu regime for exact GD slope check: $mu")
    end
    opm = one + mu
    r_sos = Q(2) * opm - Q(2) * mu * h0
    s_sos = -(Q(4) + c1 * opm) + mu * h0 * h0 + Q(2) * r_sos * h0
    t_sos = Q(2) * c1 - r_sos * h0 * h0
    for hi in 0:3
        hv = Q(hi)
        lhs = -mu * hv^3 + Q(2) * opm * hv^2 - (Q(4) + c1 * opm) * hv + Q(2) * c1
        rhs = (-mu * hv + r_sos) * (hv - h0)^2 + s_sos * hv + t_sos
        @assert lhs == rhs "Cubic SOS identity mismatch"
    end
    @assert r_sos > z && s_sos >= z && t_sos > z "Cubic SOS positivity failed"
    return "ALL-N SPD(3,4,2) c1=$c1 > c_GD(mu=$mu)"
end

function build_coords(cert::Dict{String, Any})
    frontier = cert["frontier"]
    N = Int(cert["N"])
    z, one = Q(0), Q(1)
    if frontier == "convex_gd"
        h = [to_q(x) for x in cert["params"]["h"]]
        d = N + 2
        X = [zeros(Q, d) for _ in 1:(N+2)]
        G = [zeros(Q, d) for _ in 1:(N+2)]
        X[1][1] = one
        for k in 1:N
            X[k+1] = copy(X[k])
            X[k+1][k+1] -= h[k]
        end
        for k in 1:(N+1)
            G[k][k+1] = one
        end
        return X, G, true
    elseif frontier == "convex_hb"
        alpha = [to_q(x) for x in cert["params"]["alpha"]]
        beta = [to_q(x) for x in cert["params"]["beta"]]
        d = N + 2
        X = [zeros(Q, d) for _ in 1:(N+2)]
        G = [zeros(Q, d) for _ in 1:(N+2)]
        X[1][1] = one
        for k in 1:(N+1)
            G[k][k+1] = one
        end
        if N >= 1
            X[2] = copy(X[1])
            X[2][2] -= alpha[1]
        end
        for k in 2:N
            X[k+1] = (one + beta[k-1]) .* X[k] .- beta[k-1] .* X[k-1]
            X[k+1][k+1] -= alpha[k]
        end
        return X, G, true
    elseif frontier == "nonconvex_gd"
        h = [to_q(x) for x in cert["params"]["h"]]
        d = N + 1
        X = [zeros(Q, d) for _ in 1:(N+1)]
        G = [zeros(Q, d) for _ in 1:(N+1)]
        for k in 1:(N+1)
            G[k][k] = one
        end
        for k in 1:N
            X[k+1] = copy(X[k])
            X[k+1][k] -= h[k]
        end
        return X, G, false
    elseif frontier == "nonconvex_hb"
        alpha = [to_q(x) for x in cert["params"]["alpha"]]
        beta = [to_q(x) for x in cert["params"]["beta"]]
        d = N + 1
        X = [zeros(Q, d) for _ in 1:(N+1)]
        G = [zeros(Q, d) for _ in 1:(N+1)]
        for k in 1:(N+1)
            G[k][k] = one
        end
        if N >= 1
            X[2][1] = -alpha[1]
        end
        for k in 2:N
            X[k+1] = (one + beta[k-1]) .* X[k] .- beta[k-1] .* X[k-1]
            X[k+1][k] -= alpha[k]
        end
        return X, G, false
    else
        error("Unknown frontier: $frontier")
    end
end

function verify_finite_n(cert::Dict{String, Any})
    z, one = Q(0), Q(1)
    N = Int(cert["N"])
    L = haskey(cert, "L") ? to_q(cert["L"]) : one
    mu = to_q(cert["mu"])
    metric = cert["metric"]
    rho = to_q(cert["rho"])
    @assert L > z && mu < L && rho > z

    X, G, has_star = build_coords(cert)
    n_pts = length(X)
    d = length(X[1])

    lam_entries = [(Int(e[1]) + 1, Int(e[2]) + 1, to_q(e[3])) for e in cert["lam"]]
    for (i, j, v) in lam_entries
        @assert i != j && 1 <= i <= n_pts && 1 <= j <= n_pts && v >= z
    end

    nu_lb = haskey(cert, "nu_lb") ? [to_q(v) for v in cert["nu_lb"]] : zeros(Q, N + 1)
    @assert length(nu_lb) == N + 1 && all(v -> v >= z, nu_lb)
    use_lb = haskey(cert, "use_descent_lower_bound") ? Bool(cert["use_descent_lower_bound"]) : true

    tau_weights = Q[]
    if metric == "nc_ming_from_f" || metric == "ming_from_f"
        tau_weights = [to_q(v) for v in cert["tau_weights"]]
        @assert length(tau_weights) == N + 1 && all(w -> w >= z, tau_weights) && sum(tau_weights) == one
    end

    # 1. Exact f_k vanishing
    f_res = zeros(Q, N + 1)
    if metric in ("f_from_f", "g_from_f", "ming_from_f", "nc_ming_from_f")
        f_res[1] += rho
    end
    if metric in ("f_from_x", "f_from_f")
        f_res[N+1] -= one
    end
    for (i, j, v) in lam_entries
        if i <= N + 1
            f_res[i] -= v
        end
        if j <= N + 1
            f_res[j] += v
        end
    end
    if !has_star
        for k in 1:(N+1)
            f_res[k] -= nu_lb[k]
        end
    end
    @assert all(r -> r == z, f_res) "Nonzero f residual: $f_res"

    # 2. Exact Gram matrix assembly
    S = zeros(Q, d, d)
    if metric in ("f_from_x", "g_from_x", "x_from_x")
        S .+= outer_sq(X[1], rho)
    elseif metric == "g_from_g"
        S .+= outer_sq(G[1], rho)
    end
    if metric in ("g_from_x", "g_from_f", "g_from_g")
        S .-= outer_sq(G[N+1], one)
    elseif metric == "x_from_x"
        S .-= outer_sq(X[N+1], one)
    elseif metric in ("ming_from_f", "nc_ming_from_f")
        for k in 1:(N+1)
            if tau_weights[k] != z
                S .-= outer_sq(G[k], tau_weights[k])
            end
        end
    end
    for (i, j, v) in lam_entries
        if v != z
            S .-= v .* interp_matrix(X[i], X[j], G[i], G[j], mu, L)
        end
    end
    if (!has_star) && use_lb
        inv2L = Q(1, 2) // L
        for k in 1:(N+1)
            if nu_lb[k] != z
                S .+= outer_sq(G[k], nu_lb[k] * inv2L)
            end
        end
    end

    ok, msg, _, _, D = exact_pivoted_ldlt(S)
    @assert ok "LDL^T failed: $msg"
    rank = count(x -> x > 0, D)
    return "FINITE-N PSD(rank=$rank/$d) rho=$rho"
end

function main()
    data_dir = length(ARGS) >= 1 ? ARGS[1] : joinpath(dirname(@__DIR__), "data")
    files = sort(filter(f -> endswith(f, ".json"), readdir(data_dir)))
    n_all = 0
    n_fin = 0
    for f in files
        cert = parse_json_file(joinpath(data_dir, f))
        kind = cert["kind"]
        if kind == "all_n_lyapunov"
            msg = verify_all_n(cert)
            n_all += 1
        elseif kind == "finite_n_pep"
            msg = verify_finite_n(cert)
            n_fin += 1
        else
            error("Unknown kind: $kind")
        end
        println("  [PASS] ", rpad(f, 36), " ", msg)
    end
    @assert n_all == 5 && n_fin == 41 "Expected 5 All-N + 41 Finite-N = 46 certificates, got $n_all + $n_fin"
    println("[JULIA ZERO-FLOAT Rational{BigInt}] PASS: $n_all All-N Lyapunov + $n_fin Finite-N PEP = $(n_all + n_fin)/46 verified.")
    flush(stdout)
end

main()
