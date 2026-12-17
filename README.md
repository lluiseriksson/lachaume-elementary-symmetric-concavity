# Complete Resolution of Lachaume's Five Conjectures on Elementary Symmetric Concavity and Semi-Symmetric Hyperbolicity

**Author:** Lluis Eriksson

This repository contains the complete manuscript and five-layer verification suite resolving all five open conjectures posed by Xavier Lachaume (2017, arXiv:1712.10327) across all dimensions $1 \le p \le n$.

## Summary of Results

1. **Exact characterization of $\mathcal{K}_n^p$ and Conjecture 2 (Theorem 1.1):** For all $1 \le p \le n$ and $\vec{a} \in \mathbb{R}_+^{p+1} \setminus \{0\}$, $f_{\vec{a}}^{1/p}$ is concave on $\Gamma_n = (0,\infty)^n$ if and only if its homogenization $F_{\vec{a}}(x,y)$ is Lorentzian, equivalently if and only if the normalized coefficients $c_k = \binom{n}{k}\binom{p}{k}^{-1} a_k$ have contiguous support and satisfy $c_k^2 \ge c_{k-1}c_{k+1}$ for all $1 \le k \le p-1$. In particular, $\Xi_n^p \subseteq \mathcal{L}_n^p = \mathcal{K}_n^p$ (proving Conjecture 2, with strict inclusion for all $n \ge p \ge 3$).
2. **Sharp phase transition for Conjecture 1 (Theorem 1.2):** $\mathcal{K}_n^p = \mathcal{X}_n^p$ holds for all $p \in \{1,2,3\}$ and $n \ge p$, and fails for all $n \ge p \ge 4$, witnessed by $\bar{f}(t) = P_p(t) = (p+t)^{p-4}(t^4+8t^3+6t^2+8t+1)$.
3. **Sharp threshold for Conjecture 3 (Theorem 1.3):** The converse of Laguerre's inequality on $\mathbb{R}$ holds for $n \le 3$ and fails for every $n \ge 4$, witnessed by the same integer family $P_n(t)$.
4. **Minkowski-midpoint root bound and Conjectures 4 and 5 (Theorem 1.4 and Corollary 1.5):** For all $P,Q \in \mathbb{C}[z]$ of exact degree $p \ge 1$, $\frac{1}{p!}\sum_{k=0}^p P^{(k)}(z)Q^{(p-k)}(z) = (P \boxplus_p Q)(2z)$ has all roots in $\frac{1}{2}\operatorname{conv}(\mathcal{Z}(P)) + \frac{1}{2}\operatorname{conv}(\mathcal{Z}(Q))$. Hence $s_{n,p}$ is $\mathbf{1}$-hyperbolic for all $1 \le p \le n$.

## Verification Layers

- `verify/verify_zero_float.py`: AST-audited `(0, 0, 0)` zero-float exact symbolic and rational verification (`ZERO_FLOAT_ALL_PASS`).
- `verify/hp_check.py`: 50-digit `mpmath` cross-check (`HP_ALL_PASS`).
- `verify/check_tex_parity.py`: Digit-by-digit parity, canonical author, zero-dash, and Lean declaration mapping check.
- `tests/test_all.py`: `pytest -W error` suite including adversarial negative controls.
- `lean/LachaumeConcavity.lean` & `lean/AuditAxioms.lean`: Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, standard axioms subset of `{propext, Quot.sound}`).
- `paper/main.tex` & `paper/main.pdf`: Full self-contained manuscript.

## Quick Verification

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_tex_parity.py
pytest -v -W error tests/test_all.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
