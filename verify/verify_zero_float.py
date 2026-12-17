#!/usr/bin/env python3
"""
Exact zero-float verification of all algebraic identities, Sturm root counts,
boundary reductions, and explicit rational witnesses for:
  "Complete Resolution of Lachaume's Five Conjectures on Elementary
   Symmetric Concavity and Semi-Symmetric Hyperbolicity"

AST audit rule: ZERO float/complex calls, ZERO floating-point literals,
ZERO banned numeric libraries (numpy, scipy, mpmath, math, cmath).
All arithmetic is strictly exact in Z / Q via Python integers, fractions.Fraction,
and SymPy exact symbolic/rational rings.
"""

import ast
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sympy as sp


def ast_audit_self() -> tuple[int, int, int]:
    """Verify this file contains (0 float/complex calls, 0 float literals, 0 banned imports)."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_imports = {"numpy", "scipy", "mpmath", "math", "cmath", "decimal"}
    banned_calls = {"float", "complex"}
    call_hits = 0
    lit_hits = 0
    import_hits = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    import_hits += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                import_hits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                call_hits += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                call_hits += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            lit_hits += 1
    return (call_hits, lit_hits, import_hits)


def sigma_sym(vars_, k: int):
    if k == 0:
        return sp.Integer(1)
    if k > len(vars_):
        return sp.Integer(0)
    return sum(sp.Mul(*comb) for comb in combinations(vars_, k))


def verify_homogenization_and_slices() -> None:
    """Verify exact derivative shift identities and asymptotic slice Q_r(t, u)."""
    s, t, u = sp.symbols("s t u")
    for n in range(2, 7):
        xs = sp.symbols(f"x1:{n+1}")
        y = sp.Symbol("y")
        for p in range(2, min(n, 5) + 1):
            c = sp.symbols(f"c0:{p+1}")
            F = sum(
                sp.Rational(sp.binomial(p, k), sp.binomial(n, k))
                * c[k]
                * y ** (p - k)
                * sigma_sym(xs, k)
                for k in range(p + 1)
            )
            Fy_target = p * sum(
                sp.Rational(sp.binomial(p - 1, k), sp.binomial(n, k))
                * c[k]
                * y ** (p - 1 - k)
                * sigma_sym(xs, k)
                for k in range(p)
            )
            assert sp.expand(sp.diff(F, y) - Fy_target) == 0

            Fx1_target = sp.Rational(p, n) * sum(
                sp.Rational(sp.binomial(p - 1, k), sp.binomial(n - 1, k))
                * c[k + 1]
                * y ** (p - 1 - k)
                * sigma_sym(xs[1:], k)
                for k in range(p)
            )
            assert sp.expand(sp.diff(F, xs[0]) - Fx1_target) == 0

            for r in range(p - 1):
                subs_map = {xs[i]: s for i in range(r)}
                subs_map.update({xs[i]: t for i in range(r, n)})
                subs_map[y] = u
                G_r = sp.expand(F.subs(subs_map))
                poly_s = sp.Poly(G_r, s)
                assert poly_s.degree() <= r
                Q_r = poly_s.coeff_monomial(s**r)
                Q_r_expected = sp.Rational(sp.binomial(p, r), sp.binomial(n, r)) * sum(
                    sp.binomial(p - r, m) * c[r + m] * u ** (p - r - m) * t**m
                    for m in range(p - r + 1)
                )
                assert sp.expand(Q_r - Q_r_expected) == 0
    print("[OK] Homogenization derivative shifts and asymptotic slices Q_r(t,u) verified for 2 <= p <= n <= 6 (p <= 5).")


def verify_quadratic_hessian_identity() -> None:
    """Verify exact determinant identity for p=2 Hessian block for symbolic m and explicit m=2..6."""
    m, d0, d1, d2 = sp.symbols("m d0 d1 d2")
    a0 = d0
    a1 = 2 * d1 / m
    a2 = 2 * d2 / (m * (m - 1))
    det_M2 = sp.simplify(2 * (m - 1) * a0 * a2 - m * a1**2)
    target = 4 * (d0 * d2 - d1**2) / m
    assert sp.simplify(det_M2 - target) == 0

    for mv in range(2, 7):
        zs = sp.symbols(f"z1:{mv+1}")
        y = sp.Symbol("y")
        F2 = (
            d0 * y**2
            + sp.Rational(2, mv) * d1 * y * sigma_sym(zs, 1)
            + sp.Rational(2, mv * (mv - 1)) * d2 * sigma_sym(zs, 2)
        )
        vars_all = list(zs) + [y]
        H = sp.Matrix([[sp.diff(F2, u, v) for v in vars_all] for u in vars_all])
        a2v = sp.Rational(2, mv * (mv - 1)) * d2
        for j in range(1, mv):
            u_vec = sp.Matrix([1 if i == 0 else (-1 if i == j else 0) for i in range(mv)] + [0])
            assert sp.simplify(H * u_vec + a2v * u_vec) == sp.zeros(mv + 1, 1)
        e_diag = sp.Matrix([1] * mv + [0])
        e_y = sp.Matrix([0] * mv + [1])
        B = sp.Matrix(
            [
                [(e_diag.T * H * e_diag)[0] / mv, (e_diag.T * H * e_y)[0] / sp.sqrt(mv)],
                [(e_y.T * H * e_diag)[0] / sp.sqrt(mv), (e_y.T * H * e_y)[0]],
            ]
        )
        assert sp.simplify(B.det() - sp.Rational(4, mv) * (d0 * d2 - d1**2)) == 0
    print("[OK] Quadratic Hessian block determinant identity verified symbolically and explicitly (m=2..6).")


def verify_cubic_equivalence() -> None:
    """Verify exact Laguerre quadratic for p=3."""
    t, c0, c1, c2, c3 = sp.symbols("t c0 c1 c2 c3")
    f3 = c0 + 3 * c1 * t + 3 * c2 * t**2 + c3 * t**3
    L3 = sp.expand(f3 * sp.diff(f3, t, 2) - sp.Rational(2, 3) * sp.diff(f3, t) ** 2)
    target = 6 * (c0 * c2 - c1**2) + 6 * (c0 * c3 - c1 * c2) * t + 6 * (c1 * c3 - c2**2) * t**2
    assert sp.expand(L3 - target) == 0
    print("[OK] Cubic Laguerre quadratic identity L_3(t) verified symbolically.")


def verify_product_laguerre_identity() -> None:
    """Verify exact cleared-denominator product Laguerre identity for arbitrary degrees a, b."""
    a, b, A, Ap, App, B, Bp, Bpp = sp.symbols("a b A Ap App B Bp Bpp")
    P = A * B
    Pp = Ap * B + A * Bp
    Ppp = App * B + 2 * Ap * Bp + A * Bpp
    lhs = a * b * ((a + b) * P * Ppp - (a + b - 1) * Pp**2)
    rhs = (
        b * (a + b) * B**2 * (a * A * App - (a - 1) * Ap**2)
        + a * (a + b) * A**2 * (b * B * Bpp - (b - 1) * Bp**2)
        - (b * Ap * B - a * A * Bp) ** 2
    )
    assert sp.expand(lhs - rhs) == 0
    print("[OK] Exact product Laguerre identity verified symbolically.")


def eval_directional_laguerre_exact(
    p_val: int, a_vec: list[Fraction], x_vec: list[Fraction], v_vec: list[Fraction]
) -> Fraction:
    eps = sp.Symbol("eps")
    x_sym = [
        sp.Rational(xv.numerator, xv.denominator) + eps * sp.Rational(vv.numerator, vv.denominator)
        for xv, vv in zip(x_vec, v_vec)
    ]
    h = sp.expand(
        sum(sp.Rational(a_vec[k].numerator, a_vec[k].denominator) * sigma_sym(x_sym, k) for k in range(p_val + 1))
    )
    h0 = h.subs(eps, 0)
    h1 = sp.diff(h, eps).subs(eps, 0)
    h2 = sp.diff(h, eps, 2).subs(eps, 0)
    res = sp.Rational(p_val) * h0 * h2 - sp.Rational(p_val - 1) * h1**2
    return Fraction(int(sp.numer(res)), int(sp.denom(res)))


def verify_quartic_and_universal_counterexamples() -> None:
    """Verify P_4, universal family P_p(t) = (p+t)^(p-4) P_4(t), and interior witnesses."""
    t, p, q = sp.symbols("t p q")
    P4 = t**4 + 8 * t**3 + 6 * t**2 + 8 * t + 1
    assert sp.expand((t**2 + 4 * t + 1) ** 2 - 12 * t**2 - P4) == 0
    real_roots_P4 = sp.real_roots(P4)
    assert len(real_roots_P4) == 2

    L4 = sp.expand(P4 * sp.diff(P4, t, 2) - sp.Rational(3, 4) * sp.diff(P4, t) ** 2)
    assert sp.expand(L4 + 36 * (t**2 - 1) ** 2) == 0

    b1 = 8 + (p - 4) / p
    b2 = 6 + 8 * (p - 4) / p + (p - 4) * (p - 5) / (2 * p**2)
    b3 = (
        8
        + 6 * (p - 4) / p
        + 8 * (p - 4) * (p - 5) / (2 * p**2)
        + (p - 4) * (p - 5) * (p - 6) / (6 * p**3)
    )
    c1 = b1 / p
    c2 = b2 / (p * (p - 1) / 2)
    c3 = b3 / (p * (p - 1) * (p - 2) / 6)
    diff_expr = sp.together(c2**2 - c1 * c3)
    N_p = 35 * p**5 + 281 * p**4 - 1165 * p**3 + 1529 * p**2 - 616 * p + 80
    expected_diff = -4 * N_p / (p**6 * (p - 2) * (p - 1) ** 2)
    assert sp.simplify(diff_expr - expected_diff) == 0

    N_q = sp.expand(N_p.subs(p, q + 4))
    expected_Nq = 35 * q**5 + 981 * q**4 + 8931 * q**3 + 36925 * q**2 + 72432 * q + 55296
    assert sp.expand(N_q - expected_Nq) == 0
    assert all(coeff > 0 for coeff in sp.Poly(N_q, q).all_coeffs())

    expected_vals = {
        4: Fraction(-3, 1),
        5: Fraction(-582, 625),
        6: Fraction(-109031, 291600),
        7: Fraction(-20756, 117649),
    }
    for pv in range(4, 11):
        Pp = sp.expand((pv + t) ** (pv - 4) * P4)
        coeffs_rev = sp.Poly(Pp, t).all_coeffs()[::-1]
        assert len(coeffs_rev) == pv + 1 and all(int(co) > 0 for co in coeffs_rev)
        Lp = sp.expand(Pp * sp.diff(Pp, t, 2) - sp.Rational(pv - 1, pv) * sp.diff(Pp, t) ** 2)
        assert sp.Poly(Lp, t).LC() < 0
        ck = [Fraction(int(coeffs_rev[k]), pv ** (pv - 4) * int(sp.binomial(pv, k))) for k in range(pv + 1)]
        val = ck[2] ** 2 - ck[1] * ck[3]
        formula_val = Fraction(
            -4 * int(N_p.subs(p, pv)),
            pv**6 * (pv - 2) * (pv - 1) ** 2,
        )
        assert val == formula_val and val < 0
        if pv in expected_vals:
            assert val == expected_vals[pv]

    a4 = [Fraction(1), Fraction(2), Fraction(1), Fraction(2), Fraction(1)]
    x4_a = [Fraction(4), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)]
    v4 = [Fraction(0), Fraction(1), Fraction(1), Fraction(1)]
    q4_a = eval_directional_laguerre_exact(4, a4, x4_a, v4)
    assert q4_a == Fraction(466452, 625) and q4_a > 0

    x4_b = [Fraction(2), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)]
    q4_b = eval_directional_laguerre_exact(4, a4, x4_b, v4)
    assert q4_b == Fraction(86022, 625) and q4_b > 0

    for n_val in range(4, 7):
        for p_val in range(4, n_val + 1):
            Pp = sp.expand((p_val + t) ** (p_val - 4) * P4)
            coeffs_rev = sp.Poly(Pp, t).all_coeffs()[::-1]
            a_vec = [Fraction(int(coeffs_rev[k]), int(sp.binomial(n_val, k))) for k in range(p_val + 1)]
            x_vec = [Fraction(20)] + [Fraction(1, 100)] * (n_val - 1)
            v_vec = [Fraction(0)] + [Fraction(1)] * (n_val - 1)
            q_val = eval_directional_laguerre_exact(p_val, a_vec, x_vec, v_vec)
            assert q_val > 0, f"Failed interior witness at n={n_val}, p={p_val}: {q_val}"
    print("[OK] Quartic P_4, universal family P_p (all p >= 4), and interior witnesses (4 <= p <= n <= 6) verified.")


def verify_strict_inclusion_xi_in_k() -> None:
    """Verify 2(1+t)^p - t^p is in L_n^p \\ Xi_n^p for p = 3..8."""
    t = sp.Symbol("t")
    for p_val in range(3, 9):
        P = sp.expand(2 * (1 + t) ** p_val - t**p_val)
        coeffs_rev = sp.Poly(P, t).all_coeffs()[::-1]
        c = [Fraction(int(coeffs_rev[k]), int(sp.binomial(p_val, k))) for k in range(p_val + 1)]
        assert c == [Fraction(2)] * p_val + [Fraction(1)]
        for k in range(1, p_val):
            assert c[k] ** 2 >= c[k - 1] * c[k + 1]
        rr = sp.real_roots(P)
        assert len(rr) < p_val
    print("[OK] Strict inclusion witness 2(1+t)^p - t^p in L_n^p \\ Xi_n^p verified for p=3..8.")


def verify_grace_apolarity_walsh_and_semisymmetric() -> None:
    """Verify exact Taylor-apolarity identity, Walsh additive convolution, equality case, and s_{n,p} reduction."""
    z, z0 = sp.symbols("z z0")
    for p_val in range(1, 7):
        c = sp.symbols(f"c0:{p_val+1}")
        d = sp.symbols(f"d0:{p_val+1}")
        P = sum(sp.binomial(p_val, k) * c[k] * (z - z0) ** k for k in range(p_val + 1))
        Q = sum((-1) ** j * sp.binomial(p_val, j) * d[j] * (z - z0) ** j for j in range(p_val + 1))
        R_at_z0 = sp.expand(
            sum(sp.diff(P, z, k).subs(z, z0) * sp.diff(Q, z, p_val - k).subs(z, z0) for k in range(p_val + 1))
        )
        apolar_form = sp.expand(
            (-1) ** p_val
            * sp.factorial(p_val)
            * sum((-1) ** k * sp.binomial(p_val, k) * c[k] * d[p_val - k] for k in range(p_val + 1))
        )
        assert sp.expand(R_at_z0 - apolar_form) == 0

        a = sp.symbols(f"a0:{p_val+1}")
        b = sp.symbols(f"b0:{p_val+1}")
        P2 = sum(a[k] * z ** (p_val - k) for k in range(p_val + 1))
        Q2 = sum(b[k] * z ** (p_val - k) for k in range(p_val + 1))
        lhs = sp.expand(
            sum(sp.diff(P2, z, k) * sp.diff(Q2, z, p_val - k) for k in range(p_val + 1)) / sp.factorial(p_val)
        )
        rhs = sp.expand(
            sum(
                (2 * z) ** (p_val - k)
                * sum(
                    sp.Rational(
                        sp.factorial(p_val - i) * sp.factorial(p_val - (k - i)),
                        sp.factorial(p_val) * sp.factorial(p_val - k),
                    )
                    * a[i]
                    * b[k - i]
                    for i in range(k + 1)
                )
                for k in range(p_val + 1)
            )
        )
        assert sp.expand(lhs - rhs) == 0

        ac, bc, u_r, v_r = sp.symbols("ac bc u_r v_r")
        Pe = ac * (z - u_r) ** p_val
        Qe = bc * (z - v_r) ** p_val
        Re = sp.expand(sum(sp.diff(Pe, z, k) * sp.diff(Qe, z, p_val - k) for k in range(p_val + 1)))
        target_e = sp.expand(sp.factorial(p_val) * 2**p_val * ac * bc * (z - (u_r + v_r) / 2) ** p_val)
        assert sp.expand(Re - target_e) == 0

    for p_val in range(1, 6):
        mu = sp.symbols(f"mu1:{p_val+1}")
        lam = sp.symbols(f"la1:{p_val+1}")
        P_mu = sp.prod(z + m for m in mu)
        Q_la = sp.prod(z + l for l in lam)
        R_ml = sp.expand(sum(sp.diff(P_mu, z, k) * sp.diff(Q_la, z, p_val - k) for k in range(p_val + 1)))
        mu_shift = [m + z for m in mu]
        la_shift = [l + z for l in lam]
        pi_p = sp.expand(
            sum(
                sigma_sym(mu_shift, k) * sigma_sym(la_shift, p_val - k) / sp.binomial(p_val, k)
                for k in range(p_val + 1)
            )
        )
        assert sp.expand(R_ml - sp.factorial(p_val) * pi_p) == 0
    print("[OK] Grace apolarity, Walsh additive convolution, equality case, and semi-symmetric pi_p identities verified.")


def main() -> None:
    audit = ast_audit_self()
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"
    print(f"[OK] AST zero-float self-audit passed: {audit}")
    verify_homogenization_and_slices()
    verify_quadratic_hessian_identity()
    verify_cubic_equivalence()
    verify_product_laguerre_identity()
    verify_quartic_and_universal_counterexamples()
    verify_strict_inclusion_xi_in_k()
    verify_grace_apolarity_walsh_and_semisymmetric()
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
