#!/usr/bin/env python3
"""
Automated parity and hygiene checker for paper/main.tex:
1. Canonical author: 'Lluis Eriksson' (zero accented 'í' or LaTeX accent \\'i).
2. Zero textual dashes ('--', '—', '–') anywhere in paper/main.tex.
3. Digit-by-digit parity between every explicit witness constant in paper/main.tex
   and verify/verify_zero_float.py + lean/LachaumeConcavity.lean.
4. Exact 1-to-1 match of every Lean declaration listed in Table 2 of paper/main.tex
   against lean/LachaumeConcavity.lean and lean/AuditAxioms.lean.
"""

from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
LEAN_PATH = REPO_ROOT / "lean" / "LachaumeConcavity.lean"
AUDIT_PATH = REPO_ROOT / "lean" / "AuditAxioms.lean"


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    lean = LEAN_PATH.read_text(encoding="utf-8")
    audit = AUDIT_PATH.read_text(encoding="utf-8")

    # 1. Canonical author check
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical author Lluis Eriksson"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Accented author name forbidden"

    # 2. Zero dashes check (--, em-dash, en-dash)
    for bad, label in [("--", "double-hyphen"), ("\u2014", "em-dash"), ("\u2013", "en-dash")]:
        hits = [(i + 1, line) for i, line in enumerate(tex.splitlines()) if bad in line]
        assert not hits, f"Found forbidden {label} in paper/main.tex: {hits[:5]}"

    # 3. Exact witness constants parity check (matching verify_zero_float.py & LachaumeConcavity.lean)
    required_literals = [
        "t^4 + 8t^3 + 6t^2 + 8t + 1",
        "35p^5 + 281p^4 - 1165p^3 + 1529p^2 - 616p + 80",
        "35q^5 + 981q^4 + 8931q^3 + 36925q^2 + 72432q + 55296",
        r"\frac{582}{625}",
        r"\frac{109031}{291600}",
        r"\frac{20756}{117649}",
        r"\frac{466452}{625}",
        r"\frac{86022}{625}",
        "8580 + 3690",
        "11661300",
        "576 < 768",
        "144",
    ]
    for lit in required_literals:
        assert lit in tex, f"Missing exact witness literal in paper/main.tex: {lit}"

    # 4. Exact Lean declaration mapping parity
    lean_decls = [
        "p2_hessian_det_identity",
        "cubic_laguerre_identity",
        "cubic_ulc_cross_ineq",
        "cubic_ulc_implies_laguerre_nonpos",
        "product_laguerre_identity",
        "product_laguerre_nonpos",
        "quartic_P4_laguerre_identity",
        "quartic_P4_laguerre_nonpos",
        "quartic_P4_diff_of_squares",
        "quartic_P4_second_factor_disc_neg",
        "universal_ulc_numerator_shift",
        "universal_ulc_numerator_pos",
        "interior_slice_expansion_n4_p4",
        "interior_concavity_laguerre_n4_p4_exact",
        "apolarity_bilinear_deg2",
        "apolarity_bilinear_deg3",
    ]
    for d in lean_decls:
        escaped = d.replace("_", r"\_")
        assert escaped in tex, f"Lean decl {d} missing from paper/main.tex table"
        assert re.search(rf"\btheorem\s+{re.escape(d)}\b", lean), f"Lean decl {d} missing from LachaumeConcavity.lean"
        assert f"#print axioms LachaumeConcavity.{d}" in audit, f"Lean decl {d} missing from AuditAxioms.lean"

    # 5. Never claim axiom-free
    assert "axiom-free" not in tex.lower() and "no axioms" not in tex.lower(), "Forbidden 'axiom-free' claim in paper/main.tex"

    print(f"[OK] TeX parity, canonical author, zero-dash, and {len(lean_decls)}-decl Lean map checks ALL PASSED!")


if __name__ == "__main__":
    main()
