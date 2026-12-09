#!/usr/bin/env python3
"""Self-contained 65- and 95-digit FLINT/Arb numerical benchmark suite for
"Critical k = 1/2 Negative Moments and Endpoint Large Deviations of zeta(s)
Down to the Zero-Spacing Scale Under the Riemann Hypothesis".

Independently checks three non-trivial quantitative benchmarks reported in Table 2:
1. Degree-48 Chebyshev bump midpoint Bernstein derivative test (401 exact rational grid points).
2. Exact 10-prime (p <= 29), degree N = 6 Steinhaus orthogonal L^2 MGF dynamic program.
3. Corollary 1.3 unit-step and half-shift integer Gaussian sums against (log 2)^(-1/2) + sqrt(pi).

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


def certify_bernstein_deg48(dps: int) -> dict[str, Any]:
    """Pure FLINT/Arb degree-48 squared Chebyshev bump midpoint Bernstein benchmark.

    Constructs the exact 25-node Chebyshev interpolant D(z) of exp(-12 (z - 0.1)^2)
    on [-2R, 2R] (R = 4), squares to degree-48 P = D^2, and evaluates P and P' at
    401 exact rational grid points in `dps`-digit Arb to verify both interior and
    exterior midpoint Bernstein bounds.
    """
    ctx.dps = dps
    pi_b = arb.pi()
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
        "max_dp_int": max_dp_int,
        "bern_int": bern_int,
        "max_dp_ext": max_dp_ext,
        "bern_ext": bern_ext,
    }


def certify_steinhaus_mgf_dp(dps: int) -> dict[str, Any]:
    """Exact 10-prime (p <= 29), degree N = 6 Steinhaus orthogonal L^2 MGF DP benchmark."""
    ctx.dps = dps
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

    return {
        "exact_l2_en": exact_l2_en,
        "mgf_ub": mgf_ub,
        "mgf_ratio": mgf_ratio,
    }


def certify_subcritical_gaussian_sums(dps: int) -> dict[str, Any]:
    """Corollary 1.3 unit-step and half-shift integer Gaussian sum benchmark
    against the uniform analytic upper bound G = (log 2)^(-1/2) + sqrt(pi).
    """
    ctx.dps = dps
    log2_b = arb(2).log()
    pi_b = arb.pi()
    g_const = (log2_b ** (arb(-1) / arb(2))) + pi_b.sqrt()
    assert g_const > arb("2.9735762596")
    assert g_const < arb("2.9735762597")

    k_grid = (Fraction(1, 10), Fraction(1, 4), Fraction(1, 3), Fraction(2, 5), Fraction(9, 20))
    max_gaussian_sum = arb(0)
    for k_f in k_grid:
        k_b = arb(k_f.numerator) / arb(k_f.denominator)
        for delta_f in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 10000)):
            d_b = arb(delta_f.numerator) / arb(delta_f.denominator)
            l_b = (arb(1) / d_b).log()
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

    # Worst-case half-integer straddling check at a = -1/2, L = log 2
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
        "bern": certify_bernstein_deg48(dps=65),
        "mgf": certify_steinhaus_mgf_dp(dps=65),
        "sub": certify_subcritical_gaussian_sums(dps=65),
    }
    res_95 = {
        "bern": certify_bernstein_deg48(dps=95),
        "mgf": certify_steinhaus_mgf_dp(dps=95),
        "sub": certify_subcritical_gaussian_sums(dps=95),
    }

    ctx.dps = 95
    tol = arb("1e-60")
    for key in ("max_dp_int", "bern_int", "max_dp_ext", "bern_ext"):
        assert abs(res_65["bern"][key] - res_95["bern"][key]) < tol
    for key in ("exact_l2_en", "mgf_ub", "mgf_ratio"):
        assert abs(res_65["mgf"][key] - res_95["mgf"][key]) < tol
    for key in ("gaussian_sum_const", "max_gaussian_sum", "scaled_half_log2"):
        assert abs(res_65["sub"][key] - res_95["sub"][key]) < tol

    print("ALL 65/95-DIGIT FLINT/ARB BENCHMARKS PASSED:")
    print(f"  Bernstein deg-48 interior (arb): {res_95['bern']['max_dp_int'].str(10)} <= {res_95['bern']['bern_int'].str(10)}")
    print(f"  Bernstein deg-48 exterior (arb): {res_95['bern']['max_dp_ext'].str(10)} <= {res_95['bern']['bern_ext'].str(10)}")
    print(f"  10-prime N=6 MGF DP ratio: {res_95['mgf']['mgf_ratio'].str(12)}")
    print(f"  Subcritical Gaussian sum const (log 2)^(-1/2) + sqrt(pi): {res_95['sub']['gaussian_sum_const'].str(12)}")
    print(f"  Subcritical max grid sum / half-shift sum: {res_95['sub']['max_gaussian_sum'].str(10)} / {res_95['sub']['scaled_half_log2'].str(10)}")


if __name__ == "__main__":
    main()
