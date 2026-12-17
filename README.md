# Exact Characterization of 1/p-Concave Elementary Symmetric Combinations and Sharp Degree Thresholds for Lachaume's Conjectures

**Author:** Lluis Eriksson

This repository contains the manuscript and four-layer verification suite accompanying the exact characterization of the $1/p$-concavity cone $\mathcal{K}_n^p$ of nonnegative elementary symmetric linear combinations for all $1 \le p \le n$ and sharp degree thresholds for Xavier Lachaume's conjectures (2017, arXiv:1712.10327).

## Summary of Main Results

1. **Exact characterization of $\mathcal{K}_n^p$ (Theorem 1.1):** For all $1 \le p \le n$ and $\vec{a} \in \mathbb{R}_+^{p+1} \setminus \{0\}$, $f_{\vec{a}}^{1/p}$ is concave on $\Gamma_n = (0,\infty)^n$ if and only if its degree-$p$ homogenization $F_{\vec{a}}(x,y)$ is Lorentzian, equivalently if and only if the normalized coefficients $c_k = \binom{n}{k}\binom{p}{k}^{-1} a_k$ have contiguous support and satisfy $c_k^2 \ge c_{k-1}c_{k+1}$ for all $1 \le k \le p-1$. In particular, $\Xi_n^p \subseteq \mathcal{L}_n^p = \mathcal{K}_n^p$ (with strict inclusion for all $n \ge p \ge 3$).
2. **Sharp phase transition for Conjecture 1 (Theorem 1.2):** $\mathcal{K}_n^p = \mathcal{X}_n^p$ holds for all $p \in \{1,2,3\}$ and $n \ge p$ (settling the previously open cubic case $p = 3$), and fails uniformly for all $n \ge p \ge 4$, lifting the base quartic of Kang (2026) via $P_p(t) = (p+t)^{p-4}(t^4+8t^3+6t^2+8t+1)$.
3. **Uniform all-degree refutation of Conjecture 3 (Theorem 1.3 & Lemma 3.1):** Via a universal product Laguerre identity, $P_n(t)$ extends the degree-$4$ counterexample of Zaimi (2016) and Kang (2026) to every degree $n \ge 4$.
4. **Apolarity account and spectral localization for Conjectures 4 and 5 (Proposition 1.4 & Corollary 1.5):** Self-contained Grace-apolarity exposition situating the Walsh/Takagi-Marden root bound and establishing an explicit spectral root interval for $s_{n,p}$.

## Verification Layers

- `verify/verify_zero_float.py`: AST-audited `(0, 0, 0)` zero-float exact symbolic and rational verification (`ZERO_FLOAT_ALL_PASS`).
- `verify/hp_check.py`: 50-digit `mpmath` numerical cross-check (`HP_ALL_PASS`).
- `verify/check_tex_parity.py`: Digit-by-digit parity, canonical author, zero-dash, and 16-declaration Lean mapping check.
- `tests/test_all.py`: `pytest -W error` suite including adversarial negative controls.
- `lean/LachaumeConcavity.lean` & `lean/AuditAxioms.lean`: Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`, standard axioms subset of `{propext, Quot.sound}`).
- `paper/main.tex` & `paper/main.pdf`: Full manuscript.
