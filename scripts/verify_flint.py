#!/usr/bin/env python3
"""Self-contained 65- and 95-digit FLINT/Arb numerical verification suite for
"Critical k = 1/2 Negative Moments and Endpoint Large Deviations of zeta(s)
Down to the Zero-Spacing Scale Under the Riemann Hypothesis".

Independently certifies all numerical constants, exact rational identities,
exhaustive Rational Montgomery-Vaughan frequency-gap checks, Bernstein
localized-bump derivative benchmarks, localized moment-tilt budgets,
multi-scale lower-barrier margins, fixed-cutoff holomorphic Taylor and
orthogonal L^2 MGF inequalities, and Corollary 1.4 subcritical Gaussian-sum
and exponent identities reported in the manuscript.

Every numerical assertion operates strictly on `flint.arb` ball enclosures or
exact `fractions.Fraction` values (never casting `flint.arb` to Python `float`
inside an `assert`).
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Any

from flint import arb, ctx


def arb_pow_nat(x: arb, n: int) -> arb:
    """Exact natural-number power of an `arb` ball, safe on zero-straddling balls."""
    if n < 0:
        raise ValueError(f"Expected n >= 0, got {n}")
    if n == 0:
        return arb(1)
    res = arb(1)
    base = x
    k = n
    while k > 0:
        if k & 1:
            res = res * base
        k >>= 1
        if k > 0:
            base = base * base
    return res


def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    for p in range(2, int(limit**0.5) + 1):
        if is_prime[p]:
            is_prime[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if is_prime[p]]


def certify_rational_mv_and_multiscale(dps: int) -> dict[str, Any]:
    """Certify Rational MV frequency separation, exact -3/4 LG slack, h_8/h_6 minima,
    and (r + 1)(J - r) >= J in `dps`-digit FLINT/Arb arithmetic.
    """
    ctx.dps = dps
    # 1. Exhaustive Rational MV frequency separation over X1 = 30, X2 = 12 (225 rationals)
    x1_cap, x2_cap = 30, 12
    rats = sorted(
        Fraction(m, n)
        for m in range(1, x1_cap + 1)
        for n in range(1, x2_cap + 1)
        if math.gcd(m, n) == 1
    )
    assert len(rats) == 225
    n_pairs = len(rats) * (len(rats) - 1) // 2
    assert n_pairs == 25200

    x1x2_b = arb(x1_cap * x2_cap)
    min_scaled_gap = arb(1000)
    min_pair = (str(rats[0]), str(rats[1]))
    for idx in range(len(rats) - 1):
        r1, r2 = rats[idx], rats[idx + 1]
        ratio_b = arb(r2.numerator * r1.denominator) / arb(r1.numerator * r2.denominator)
        scaled = ratio_b.log() * x1x2_b
        assert scaled > arb(1)
        if bool(scaled < min_scaled_gap):
            min_scaled_gap = scaled
            min_pair = (str(r1), str(r2))
    assert min_pair == ("25/12", "23/11")
    assert min_scaled_gap > arb("1.30671649")
    assert min_scaled_gap < arb("1.30671650")

    # 2. Exact Rational LG length slack at a_l = 1 - 2*delta_l - 5*L_2/L_T
    slack_exact = Fraction(-2, 1) + Fraction(1, 2) + Fraction(3, 4)
    assert slack_exact == Fraction(-3, 4)

    # 3. Multi-scale h_8(m) = m - 1 - 8 log m and h_6(m) = m - 1 - 6 log m global minima
    h8_min = arb(7) - arb(8) * arb(8).log()
    h6_min = arb(5) - arb(6) * arb(6).log()
    assert h8_min > arb("-9.6355323335")
    assert h8_min < arb("-9.6355323334")
    assert h6_min > arb("-5.7505568154")
    assert h6_min < arb("-5.7505568153")
    for m in range(1, 101):
        if m != 8:
            assert arb(m - 1) - arb(8) * arb(m).log() > h8_min
        if m != 6:
            assert arb(m - 1) - arb(6) * arb(m).log() > h6_min

    # 4. Exact integer identity (r + 1)(J - r) - J = r(J - 1 - r) >= 0 for 1 <= r < J <= 100
    for j_val in range(2, 101):
        for r_val in range(1, j_val):
            diff = (r_val + 1) * (j_val - r_val) - j_val
            assert diff == r_val * (j_val - 1 - r_val) >= 0

    return {
        "min_scaled_gap": min_scaled_gap,
        "min_pair": min_pair,
        "h8_min": h8_min,
        "h6_min": h6_min,
    }


def certify_localized_tilt_and_bernstein(dps: int) -> dict[str, Any]:
    """Certify localized moment-to-exponential inequalities, enlarged-Delta_1 asymptotic
    budgets, and pure FLINT/Arb degree-48 Chebyshev midpoint Bernstein derivative bounds.
    """
    ctx.dps = dps
    pi_b = arb.pi()
    e_b = arb(1).exp()

    # 1. Elementary moment-to-exponential inequality:
    # t^{2q} < (2q / (e*mu))^{2q} (e^{mu t} + e^{-mu t})
    for q_i in (1, 3, 10, 25):
        q_b = arb(q_i)
        for mu_str in ("0.25", "1.0", "2.5"):
            mu_b = arb(mu_str)
            for mult in ("0.5", "1.0", "1.5", "2.0"):
                t_b = arb(mult) * (arb(2) * q_b) / mu_b
                lhs = arb_pow_nat(t_b, 2 * q_i)
                rhs = arb_pow_nat(arb(2) * q_b / (e_b * mu_b), 2 * q_i) * (
                    (mu_b * t_b).exp() + (-mu_b * t_b).exp()
                )
                assert lhs < rhs

    # 2. Enlarged-Delta_1 budgets at L_2 = 10^5 and L_2 = 10^45
    c1_prime, b_const, c0_b = arb(10), arb(60), arb(120)
    l2_1e5 = arb_pow_nat(arb(10), 5)
    l3_1e5 = l2_1e5.log()
    beta1_5 = arb(1) / arb_pow_nat(l2_1e5, 30)
    delta1_5 = c1_prime * l2_1e5
    r1_5 = arb(200) * arb_pow_nat(delta1_5, 10)
    d1_5 = arb(200) * r1_5 * arb_pow_nat(delta1_5, 12)
    delta_loc_1_wmax_5 = arb(4) * d1_5 * beta1_5 * (b_const + c0_b) * l2_1e5
    bern_shift_1_5 = arb(1600) * arb_pow_nat(delta1_5, 12) * (arb(30) * l3_1e5) * beta1_5
    assert delta_loc_1_wmax_5 < arb("2.881e-6")
    assert bern_shift_1_5 < arb("5.528e-73")

    l2_1e45 = arb_pow_nat(arb(10), 45)
    l3_1e45 = l2_1e45.log()
    z1_45 = arb(30) * l3_1e45
    w_min_45 = arb("0.5") * (l2_1e45 ** (arb(1) / arb(3)))
    j_min_45 = w_min_45.log()
    w0_min_45 = w_min_45 * j_min_45.log() / (arb(8) * j_min_45)
    quad_over_w_45 = arb_pow_nat(w0_min_45, 2) / (arb(8) * arb_pow_nat(z1_45, 2) * w_min_45)
    assert quad_over_w_45 > arb(1094)

    cl_15 = arb_pow_nat(arb(10), 15)
    zl_15 = arb(90) * cl_15.log()
    w0_15 = cl_15 * cl_15.log().log() / (arb(8) * cl_15.log())
    quad_over_w_cl15 = arb_pow_nat(w0_15, 2) / (arb(8) * arb_pow_nat(zl_15, 2) * cl_15)
    assert quad_over_w_cl15 > arb(2125)

    # 3. Pure FLINT/Arb degree-48 squared Chebyshev bump midpoint Bernstein verification
    # Construct D(z) = sum_{j=0}^{24} c_j T_j(z / (2 R)) interpolating exp(-12 (z - 0.1)^2)
    # on [-2R, 2R] (R = 4) at exact Chebyshev nodes, and evaluate P = D^2 and P' in `flint.arb`.
    r_cap = arb(4)
    two_r = arb(2) * r_cap
    deg_n = 24
    n_nodes = deg_n + 1
    theta_k = [(arb(k) + arb("0.5")) * pi_b / arb(n_nodes) for k in range(n_nodes)]
    z_nodes = [two_r * th.cos() for th in theta_k]
    f_vals = [(-arb(12) * arb_pow_nat(zn - arb("0.1"), 2)).exp() for zn in z_nodes]
    c_cheb: list[arb] = []
    for j in range(n_nodes):
        acc = sum((f_vals[k] * (arb(j) * theta_k[k]).cos() for k in range(n_nodes)), arb(0))
        coeff = (arb(2) / arb(n_nodes)) * acc
        if j == 0:
            coeff = coeff * arb("0.5")
        c_cheb.append(coeff)

    def eval_p_and_dp(z_val: arb) -> tuple[arb, arb]:
        u = z_val / two_r
        t_prev, t_curr = arb(1), u
        u_prev, u_curr = arb(1), arb(2) * u
        d_val = c_cheb[0] * t_prev + c_cheb[1] * t_curr
        dd_du = c_cheb[1] * u_prev
        for j in range(2, n_nodes):
            t_next = arb(2) * u * t_curr - t_prev
            d_val = d_val + c_cheb[j] * t_next
            dd_du = dd_du + (arb(j) * c_cheb[j]) * u_curr
            t_prev, t_curr = t_curr, t_next
            if j < deg_n:
                u_next = arb(2) * u * u_curr - u_prev
                u_prev, u_curr = u_curr, u_next
        p_val = d_val * d_val
        dp_dz = (arb(2) * d_val * dd_du) / two_r
        return p_val, dp_dz

    # Sample 401 exact rational grid points in [-8, 8] (step 0.04) strictly in `flint.arb`
    n_grid = 401
    sup_2r = arb(0)
    max_dp_int = arb(0)
    max_dp_ext = arb(0)
    sup_ext_nbr = arb(0)
    for idx in range(n_grid):
        z_pt = arb(-8) + arb(idx) * (arb(16) / arb(n_grid - 1))
        pv, dpv = eval_p_and_dp(z_pt)
        apv, adpv = abs(pv), abs(dpv)
        if bool(apv > sup_2r):
            sup_2r = apv
        if bool(abs(z_pt) <= r_cap) and bool(adpv > max_dp_int):
            max_dp_int = adpv
        # Exterior sub-interval [2, 3] = [0.5 R, 0.75 R] with neighborhood [1.5, 3.5]
        if bool(z_pt >= arb(2)) and bool(z_pt <= arb(3)) and bool(adpv > max_dp_ext):
            max_dp_ext = adpv
        if bool(z_pt >= arb("1.5")) and bool(z_pt <= arb("3.5")) and bool(apv > sup_ext_nbr):
            sup_ext_nbr = apv

    bern_int = (arb(2 * deg_n) / r_cap) * sup_2r
    bern_ext = (arb(2 * deg_n) / (arb("0.125") * r_cap)) * sup_ext_nbr
    assert max_dp_int < bern_int
    assert max_dp_ext < bern_ext
    assert max_dp_int > arb("1.32") and bern_int < arb("9.45")
    assert max_dp_ext > arb("0.046") and bern_ext < arb("3.45")

    return {
        "delta_loc_1_wmax_5": delta_loc_1_wmax_5,
        "quad_over_w_45": quad_over_w_45,
        "quad_over_w_cl15": quad_over_w_cl15,
        "max_dp_int": max_dp_int,
        "bern_int": bern_int,
        "max_dp_ext": max_dp_ext,
        "bern_ext": bern_ext,
    }


def certify_holomorphic_tilt(dps: int) -> dict[str, Any]:
    """Certify fixed-cutoff holomorphic tilt: Case A slope 60 / (4.04 e) > 5, Case B
    holomorphic Taylor dominance for V in {1, 2, 10, 60}, exact 10-prime N = 6
    orthogonal L^2 MGF ratio, and asymptotic Case B gain budgets.
    """
    ctx.dps = dps
    e_b = arb(1).exp()
    b_b = arb(60)

    # 1. Case A slope at B = 60
    case_a_slope = b_b / (arb("4.04") * e_b)
    assert case_a_slope > arb("5.463556")
    assert case_a_slope < arb("5.463557")

    # 2. Case B holomorphic truncation ratio (8/7)(e/8)^{2V} / (0.5 e^{-V/4})
    taylor_ratios: dict[int, arb] = {}
    for v_i in (1, 2, 10, 60):
        err_ub = (arb(8) / arb(7)) * arb_pow_nat(e_b / arb(8), 2 * v_i)
        half_min_mod = arb("0.5") * ((-arb(v_i) / arb(4)).exp())
        rat = err_ub / half_min_mod
        assert rat < arb(1)
        taylor_ratios[v_i] = rat
    assert taylor_ratios[1] < arb("0.3389")

    # 3. Exact 10-prime (p <= 29), N = 6 orthogonal L^2 MGF inequality via DP in flint.arb
    primes_10 = sieve_primes(29)
    assert len(primes_10) == 10
    gam2 = [arb(1) / arb(p) for p in primes_10]
    sig2 = sum(gam2, arb(0))
    n_deg = 6
    dp = [arb(0)] * (n_deg + 1)
    dp[0] = arb(1)
    for g2 in gam2:
        new_dp = [arb(0)] * (n_deg + 1)
        for m in range(n_deg + 1):
            g_pow = arb(1)
            fact = arb(1)
            for a in range(n_deg - m + 1):
                if a > 0:
                    g_pow = g_pow * g2
                    fact = fact * arb(a)
                new_dp[m + a] = new_dp[m + a] + dp[m] * g_pow / (fact * fact)
        dp = new_dp

    exact_l2_en = sum(dp[n] / arb_pow_nat(arb(4), n) for n in range(n_deg + 1))
    mgf_ub = (arb("0.25") * sig2).exp()
    mgf_ratio = exact_l2_en / mgf_ub
    assert exact_l2_en < mgf_ub
    assert mgf_ratio > arb("0.993355836")
    assert mgf_ratio < arb("0.993355837")

    # 4. Asymptotic Case B gain over L_3^2 at L_2 = 10^5
    l2 = arb(100000)
    l3 = l2.log()
    gain_b = (b_b * l2) / (arb(4) * (l3 + b_b.log()))
    gain_over_l3sq = gain_b / arb_pow_nat(l3, 2)
    assert gain_over_l3sq > arb("725.091")

    return {
        "case_a_slope": case_a_slope,
        "taylor_v1": taylor_ratios[1],
        "exact_l2_en": exact_l2_en,
        "mgf_ub": mgf_ub,
        "mgf_ratio": mgf_ratio,
        "gain_over_l3sq": gain_over_l3sq,
    }


def certify_subcritical_moments(dps: int) -> dict[str, Any]:
    """Certify Corollary 1.4 subcritical 0 < k < 1/2 algebraic identities,
    integer Gaussian sum constant G = (log 2)^(-1/2) + sqrt(pi), Region-3
    exponent slack (k - 1/2)^2 > 0, and Gonek/HLZ exponent 1 - (2k - k^2) = (k - 1)^2.
    """
    ctx.dps = dps
    log2_b = arb(2).log()
    pi_b = arb.pi()
    g_const = (log2_b ** (arb(-1) / arb(2))) + pi_b.sqrt()
    assert g_const > arb("2.9735762596")
    assert g_const < arb("2.9735762597")

    # 1. Exact rational algebraic identities for representative k in (0, 1/2)
    k_grid = (Fraction(1, 10), Fraction(1, 4), Fraction(1, 3), Fraction(2, 5), Fraction(9, 20))
    for k_f in k_grid:
        # Region-3 slack: (1/2 - k) - 1/4 = (k - 1/2)^2 - k^2 with (k - 1/2)^2 > 0
        slack_f = (k_f - Fraction(1, 2)) ** 2
        assert slack_f > 0
        assert (Fraction(1, 2) - k_f) - Fraction(1, 4) == slack_f - k_f * k_f
        # Gonek/HLZ discrete scaling exponent: 1 - (2k - k^2) = (k - 1)^2
        assert Fraction(1, 1) - (2 * k_f - k_f * k_f) == (k_f - Fraction(1, 1)) ** 2
        # Gaussian exponent completion: 2 k V - V^2 / L = k^2 L - (V - k L)^2 / L
        for l_f in (Fraction(1, 1), Fraction(5, 1), Fraction(20, 1)):
            for v_f in (k_f * l_f / 2, k_f * l_f, l_f / 2):
                lhs_f = 2 * k_f * v_f - (v_f * v_f) / l_f
                rhs_f = (k_f * k_f) * l_f - ((v_f - k_f * l_f) ** 2) / l_f
                assert lhs_f == rhs_f

    # 2. Direct FLINT/Arb verification of unit-step integer Gaussian sum <= G
    #    and Region-3 power dominance delta^(1/2 - k) * delta^(-1/4) < delta^(-k^2)
    max_gaussian_sum = arb(0)
    for k_f in k_grid:
        k_b = arb(k_f.numerator) / arb(k_f.denominator)
        for delta_f in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 10000)):
            d_b = arb(delta_f.numerator) / arb(delta_f.denominator)
            l_b = (arb(1) / d_b).log()
            # Region-3 dominance
            reg3_lhs = (d_b ** (arb("0.5") - k_b)) * (d_b ** arb("-0.25"))
            reg3_rhs = d_b ** (-(k_b * k_b))
            assert reg3_lhs < reg3_rhs
            # Unit-step integer Gaussian sum on [(k/2) L, (1/2) L]
            width_b = (arb("0.5") - k_b / arb(2)) * l_b
            n_top = int(math.floor(float(width_b.mid())))
            assert arb(n_top) <= width_b
            assert width_b < arb(n_top + 1)
            acc = arb(0)
            for m in range(n_top + 1):
                v_m = (k_b / arb(2)) * l_b + arb(m)
                acc = acc + (-arb_pow_nat(v_m - k_b * l_b, 2) / l_b).exp()
            scaled = (l_b ** (arb(-1) / arb(2))) * acc
            assert scaled < g_const
            if bool(scaled > max_gaussian_sum):
                max_gaussian_sum = scaled

    # Worst-case half-integer straddling check at a = -1/2, L = log 2 (middle pair +/- 0.5)
    acc_half = arb(0)
    for m_int in range(-10, 11):
        u_b = arb("-0.5") + arb(m_int)
        acc_half = acc_half + (-arb_pow_nat(u_b, 2) / log2_b).exp()
    scaled_half = (log2_b ** (arb(-1) / arb(2))) * acc_half
    assert scaled_half < g_const

    return {
        "gaussian_sum_const": g_const,
        "max_gaussian_sum": max_gaussian_sum,
        "scaled_half_log2": scaled_half,
    }


def main() -> None:
    res_65 = {
        "mv_ms": certify_rational_mv_and_multiscale(dps=65),
        "loc": certify_localized_tilt_and_bernstein(dps=65),
        "hol": certify_holomorphic_tilt(dps=65),
        "sub": certify_subcritical_moments(dps=65),
    }
    res_95 = {
        "mv_ms": certify_rational_mv_and_multiscale(dps=95),
        "loc": certify_localized_tilt_and_bernstein(dps=95),
        "hol": certify_holomorphic_tilt(dps=95),
        "sub": certify_subcritical_moments(dps=95),
    }

    # Cross-precision 65 vs 95 digit overlap checks strictly in flint.arb
    ctx.dps = 95
    tol = arb("1e-60")
    for key in ("min_scaled_gap", "h8_min", "h6_min"):
        assert abs(res_65["mv_ms"][key] - res_95["mv_ms"][key]) < tol
    for key in ("max_dp_int", "bern_int", "max_dp_ext", "bern_ext"):
        assert abs(res_65["loc"][key] - res_95["loc"][key]) < tol
    for key in ("case_a_slope", "taylor_v1", "mgf_ratio", "gain_over_l3sq"):
        assert abs(res_65["hol"][key] - res_95["hol"][key]) < tol
    for key in ("gaussian_sum_const", "max_gaussian_sum", "scaled_half_log2"):
        assert abs(res_65["sub"][key] - res_95["sub"][key]) < tol

    print("ALL 65/95-DIGIT FLINT/ARB VERIFICATION CHECKS PASSED:")
    print(f"  Rational MV min scaled gap (X1=30, X2=12, pair {res_95['mv_ms']['min_pair']}): {res_95['mv_ms']['min_scaled_gap'].str(12)}")
    print(f"  Multi-scale h8_min = 7 - 8 log 8: {res_95['mv_ms']['h8_min'].str(14)}")
    print(f"  Multi-scale h6_min = 5 - 6 log 6: {res_95['mv_ms']['h6_min'].str(14)}")
    print(f"  Bernstein deg-48 interior (arb): {res_95['loc']['max_dp_int'].str(10)} <= {res_95['loc']['bern_int'].str(10)}")
    print(f"  Bernstein deg-48 exterior (arb): {res_95['loc']['max_dp_ext'].str(10)} <= {res_95['loc']['bern_ext'].str(10)}")
    print(f"  Case A slope 60/(4.04 e): {res_95['hol']['case_a_slope'].str(12)}")
    print(f"  Case B V=1 Taylor ratio: {res_95['hol']['taylor_v1'].str(10)}")
    print(f"  10-prime N=6 MGF ratio: {res_95['hol']['mgf_ratio'].str(12)}")
    print(f"  Case B L_2=1e5 gain / L_3^2: {res_95['hol']['gain_over_l3sq'].str(10)}")
    print(f"  Subcritical Gaussian sum const (log 2)^(-1/2) + sqrt(pi): {res_95['sub']['gaussian_sum_const'].str(12)}")
    print(f"  Subcritical worst unit-step sum / half-shift sum: {res_95['sub']['max_gaussian_sum'].str(10)} / {res_95['sub']['scaled_half_log2'].str(10)}")


if __name__ == "__main__":
    main()
