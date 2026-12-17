#!/usr/bin/env python3
"""
Pytest verification suite with adversarial negative controls for:
  "Complete Resolution of Lachaume's Five Conjectures on Elementary
   Symmetric Concavity and Semi-Symmetric Hyperbolicity"
"""

from fractions import Fraction
import subprocess
import sys
from pathlib import Path
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_audit():
    assert vzf.ast_audit_self() == (0, 0, 0)


def test_verify_zero_float_script_passes():
    res = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "ZERO_FLOAT_ALL_PASS" in res.stdout


def test_hp_check_script_passes():
    res = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_adversarial_internal_zero_breaks_concavity():
    """Negative control: c = (1, 0, 0, 1) satisfies c_k^2 >= c_{k-1} c_{k+1} but has internal zeros and fails 1/3-concavity."""
    c = [Fraction(1), Fraction(0), Fraction(0), Fraction(1)]
    assert c[1] ** 2 >= c[0] * c[2] and c[2] ** 2 >= c[1] * c[3]
    # For n = 3, p = 3: a_k = c_k * C(3,k)/C(3,k) = c_k => f(x) = 1 + x1*x2*x3
    a = [Fraction(1), Fraction(0), Fraction(0), Fraction(1)]
    x = [Fraction(1), Fraction(1), Fraction(1)]
    v = [Fraction(1), Fraction(1), Fraction(1)]
    q = vzf.eval_directional_laguerre_exact(3, a, x, v)
    assert q > 0, f"Expected internal-zero tuple to violate 1/3-concavity, got {q}"


def test_adversarial_ulc_perturbation_breaks_concavity():
    """Negative control: perturbing c=(1,2,2,2,1) in L_4^4 to c=(1,2,199/100,2,1) breaks global 1/4-concavity."""
    # c2 = 199/100 => c2^2 = 39601/10000 < 4 = c1*c3
    c_bad = [Fraction(1), Fraction(2), Fraction(199, 100), Fraction(2), Fraction(1)]
    assert c_bad[2] ** 2 < c_bad[1] * c_bad[3]
    # For n = 4, p = 4: a_k = c_k; along the optimal balanced tangent v = (s * c_2 / c_1, 1, 1, 1)
    # matching the r = 1 asymptotic slice Q_1(t, 1)^{1/3} in Theorem 1!
    s = Fraction(1000)
    x = [s, Fraction(1, 1000), Fraction(1, 1000), Fraction(1, 1000)]
    alpha = s * c_bad[2] / c_bad[1]
    v = [alpha, Fraction(1), Fraction(1), Fraction(1)]
    q = vzf.eval_directional_laguerre_exact(4, c_bad, x, v)
    assert q > 0, f"Expected perturbed non-ULC tuple to fail 1/4-concavity, got {q}"


def test_adversarial_p4_coefficient_perturbation_breaks_laguerre():
    """Negative control: perturbing b_2 = 6 to b_2 = 5 in P_4 breaks Laguerre nonpositivity at t = 1."""
    t = sp.Symbol("t")
    P_bad = t**4 + 8 * t**3 + 5 * t**2 + 8 * t + 1
    L_bad = sp.expand(P_bad * sp.diff(P_bad, t, 2) - sp.Rational(3, 4) * sp.diff(P_bad, t) ** 2)
    assert L_bad.subs(t, 1) > 0


def test_boundary_cases_p1_and_ap_zero():
    """Edge cases: p=1 (always concave) and a_p=0 (e.g. p=3, c=(1,1,1,0) in L_3^3)."""
    # p=1, n=1: f(x) = 3 + 5*x is affine => 1*f*f'' - 0*(f')^2 = 0 <= 0
    q1 = vzf.eval_directional_laguerre_exact(1, [Fraction(3), Fraction(5)], [Fraction(2)], [Fraction(1)])
    assert q1 == 0
    # p=3, n=3, a_3 = 0: c = (1, 1, 1, 0) has contiguous support {0,1,2} and ULC => in L_3^3 = K_3^3
    a_deg = [Fraction(1), Fraction(1), Fraction(1), Fraction(0)]
    for x, v in [
        ([Fraction(2), Fraction(5), Fraction(11)], [Fraction(1), Fraction(-2), Fraction(3)]),
        ([Fraction(100), Fraction(1, 10), Fraction(1, 10)], [Fraction(0), Fraction(1), Fraction(1)]),
    ]:
        assert vzf.eval_directional_laguerre_exact(3, a_deg, x, v) <= 0


def test_adversarial_unequal_degrees_warning():
    """Negative control: exact degree equality deg P = deg Q = p is needed for leading coeff p! 2^p a_p b_p."""
    z = sp.Symbol("z")
    P = z**3 + 1
    Q = z**2 + 1  # deg Q = 2 != 3
    R = sp.expand(sum(sp.diff(P, z, k) * sp.diff(Q, z, 3 - k) for k in range(4)))
    assert sp.Poly(R, z).degree() == 2 < 3
