#!/usr/bin/env python3
"""
50-digit arbitrary-precision mpmath verification (HP_ALL_PASS) for:
  "Complete Resolution of Lachaume's Five Conjectures on Elementary
   Symmetric Concavity and Semi-Symmetric Hyperbolicity"
"""

from itertools import combinations
import mpmath as mp

mp.mp.dps = 55


def sigma_mp(vals, k: int):
    if k == 0:
        return mp.mpf(1)
    if k > len(vals):
        return mp.mpf(0)
    total = mp.mpf(0)
    for comb in combinations(vals, k):
        prod = mp.mpf(1)
        for v in comb:
            prod *= v
        total += prod
    return total


def check_p4_roots_50dps() -> None:
    """Verify exact closed-form roots of P_4(t) = t^4 + 8t^3 + 6t^2 + 8t + 1 to 50 digits."""
    s3 = mp.sqrt(3)
    r_real_1 = -2 - s3 + mp.sqrt(6 + 4 * s3)
    r_real_2 = -2 - s3 - mp.sqrt(6 + 4 * s3)
    r_cplx_1 = mp.mpc(-2 + s3, mp.sqrt(4 * s3 - 6))
    r_cplx_2 = mp.mpc(-2 + s3, -mp.sqrt(4 * s3 - 6))
    roots = [r_real_1, r_real_2, r_cplx_1, r_cplx_2]
    for r in roots:
        val = r**4 + 8 * r**3 + 6 * r**2 + 8 * r + 1
        assert abs(val) < mp.mpf("1e-50"), f"Root residual too large: {abs(val)}"
    assert mp.im(r_cplx_1) > mp.mpf("0.963433044")
    t_test = mp.mpf("1.23456789")
    prod = mp.mpf(1)
    for r in roots:
        prod *= t_test - r
    direct = t_test**4 + 8 * t_test**3 + 6 * t_test**2 + 8 * t_test + 1
    assert abs(prod - direct) < mp.mpf("1e-48")
    print("[OK] P_4 closed-form roots verified to >50 decimal digits.")


def check_interior_hessian_eigenvalues_50dps() -> None:
    """Check Hessian of f_a^{1/p} at interior points: >0 for counterexamples, <=0 for ULC tuples."""
    def hess_power(n: int, p: int, a_vec, x_vec):
        f_val = sum(a_vec[k] * sigma_mp(x_vec, k) for k in range(p + 1))
        grad = []
        for i in range(n):
            xi = [x_vec[j] for j in range(n) if j != i]
            gi = sum(a_vec[k] * sigma_mp(xi, k - 1) for k in range(1, p + 1))
            grad.append(gi)
        H = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                if i == j:
                    H[i, j] = mp.mpf(0)
                else:
                    xij = [x_vec[m] for m in range(n) if m != i and m != j]
                    hij = sum(a_vec[k] * sigma_mp(xij, k - 2) for k in range(2, p + 1))
                    H[i, j] = hij
        M = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                M[i, j] = p * f_val * H[i, j] - (p - 1) * grad[i] * grad[j]
        eigs = mp.eigsy(M, eigvals_only=True)
        return max(eigs)

    a4 = [mp.mpf(1), mp.mpf(2), mp.mpf(1), mp.mpf(2), mp.mpf(1)]
    x4 = [mp.mpf(4), mp.mpf(1) / 5, mp.mpf(1) / 5, mp.mpf(1) / 5]
    max_eig_4 = hess_power(4, 4, a4, x4)
    assert max_eig_4 > mp.mpf("100"), f"Expected large positive eig, got {max_eig_4}"

    for n, p in [(5, 4), (5, 5), (6, 4), (6, 5), (6, 6)]:
        poly = [mp.mpf(1), mp.mpf(8), mp.mpf(6), mp.mpf(8), mp.mpf(1)]
        for _ in range(p - 4):
            nxt = [mp.mpf(0)] * (len(poly) + 1)
            for idx, val in enumerate(poly):
                nxt[idx] += p * val
                nxt[idx + 1] += val
            poly = nxt
        a_vec = [poly[k] / mp.binomial(n, k) for k in range(p + 1)]
        x_vec = [mp.mpf(20)] + [mp.mpf(1) / 100] * (n - 1)
        me = hess_power(n, p, a_vec, x_vec)
        assert me > mp.mpf("1e-5"), f"Expected positive eig at n={n}, p={p}, got {me}"

    test_points = [
        [mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("2.3"), mp.mpf("11.7"), mp.mpf("40.2")],
        [mp.mpf("100"), mp.mpf("0.01"), mp.mpf("0.01"), mp.mpf("0.01"), mp.mpf("0.01")],
        [mp.mpf("1"), mp.mpf("2"), mp.mpf("3"), mp.mpf("4"), mp.mpf("5")],
    ]
    for n, p in [(4, 3), (4, 4), (5, 3), (5, 4), (5, 5)]:
        c_vec = [mp.mpf(2)] * p + [mp.mpf(1)]
        a_vec = [c_vec[k] * mp.binomial(p, k) / mp.binomial(n, k) for k in range(p + 1)]
        for xp in test_points:
            me = hess_power(n, p, a_vec, xp[:n])
            assert me < mp.mpf("1e-40"), f"ULC tuple failed concavity at n={n}, p={p}: {me}"
    print("[OK] 50-digit Hessian eigenvalues verified (positive for counterexamples, nonpositive for ULC tuples).")


def check_minkowski_midpoint_50dps() -> None:
    """Verify Minkowski-midpoint root inclusion Z(R_{P,Q}) subseteq 1/2 conv(Z(P)) + 1/2 conv(Z(Q)) at 50 digits."""
    def poly_from_roots(roots):
        coeffs = [mp.mpc(1)]
        for r in roots:
            nxt = [mp.mpc(0)] * (len(coeffs) + 1)
            for i, c in enumerate(coeffs):
                nxt[i] += c
                nxt[i + 1] -= c * r
            coeffs = nxt
        return coeffs

    def poly_deriv(coeffs, k: int):
        c = list(coeffs)
        for _ in range(k):
            deg = len(c) - 1
            if deg <= 0:
                return [mp.mpc(0)]
            c = [c[i] * (deg - i) for i in range(deg)]
        return c

    def poly_mul(a, b):
        res = [mp.mpc(0)] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                res[i + j] += ca * cb
        return res

    def poly_add(a, b):
        m = max(len(a), len(b))
        aa = [mp.mpc(0)] * (m - len(a)) + a
        bb = [mp.mpc(0)] * (m - len(b)) + b
        return [x + y for x, y in zip(aa, bb)]

    test_cases = [
        ([mp.mpc(1, 2), mp.mpc(-3, 1)], [mp.mpc(2, -1), mp.mpc(0, 4)]),
        ([mp.mpc(0, 0), mp.mpc(2, 3), mp.mpc(-1, 5)], [mp.mpc(4, -2), mp.mpc(1, 1), mp.mpc(-2, -3)]),
        ([mp.mpc(1, 0), mp.mpc(0, 1), mp.mpc(-1, 0), mp.mpc(0, -1)], [mp.mpc(3, 2), mp.mpc(4, 1), mp.mpc(5, 3), mp.mpc(2, 4)]),
        ([mp.mpc(-5, 1), mp.mpc(-2, 4), mp.mpc(0, 2), mp.mpc(1, -1), mp.mpc(3, 3)],
         [mp.mpc(2, -4), mp.mpc(3, -1), mp.mpc(6, 0), mp.mpc(4, 2), mp.mpc(1, -2)]),
        ([mp.mpc(-7, 0), mp.mpc(-2, 0), mp.mpc(1, 0), mp.mpc(5, 0)], [mp.mpc(-4, 0), mp.mpc(0, 0), mp.mpc(3, 0), mp.mpc(8, 0)]),
    ]
    dirs = [mp.exp(mp.mpc(0, 2 * mp.pi * j / 360)) for j in range(360)]

    for idx, (rP, rQ) in enumerate(test_cases):
        p = len(rP)
        cP = poly_from_roots(rP)
        cQ = poly_from_roots(rQ)
        R = [mp.mpc(0)]
        for k in range(p + 1):
            R = poly_add(R, poly_mul(poly_deriv(cP, k), poly_deriv(cQ, p - k)))
        rR = mp.polyroots(R, maxsteps=200, extraprec=30)
        assert len(rR) == p
        for u in dirs:
            sup_P = max(mp.re(mp.conj(u) * w) for w in rP)
            sup_Q = max(mp.re(mp.conj(u) * w) for w in rQ)
            sup_mid = (sup_P + sup_Q) / 2
            for z in rR:
                assert mp.re(mp.conj(u) * z) <= sup_mid + mp.mpf("1e-40"), f"Case {idx} violated midpoint hull!"
        if all(abs(mp.im(w)) == 0 for w in rP + rQ):
            for z in rR:
                assert abs(mp.im(z)) < mp.mpf("1e-45"), f"Real-rootedness failed: {z}"
    print("[OK] 50-digit Minkowski-midpoint Gauss-Lucas root inclusion verified across all complex and real test cases.")


def main() -> None:
    check_p4_roots_50dps()
    check_interior_hessian_eigenvalues_50dps()
    check_minkowski_midpoint_50dps()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
