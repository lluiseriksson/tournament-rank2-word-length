# Exact Minimum Rank-2 Word Length in Strong-Tournament Transformation Semigroups

Author: Lluis Eriksson  
License: MIT (code and data)

This repository accompanies the paper *"Exact Minimum Rank-2 Word Length in Strong-Tournament Transformation Semigroups: Proof of the n+1 Conjecture for All Odd n >= 5 and the n = 3 Erratum"*.

## Summary of Results

We resolve the rank-2 exact-value assertion of Conjecture 4.2 in Cameron, Castillo-Ramirez, Gadouleau, and Mitchell (*J. Algebraic Combin.* **45** (2017), 149-170; arXiv:1602.00935v1):

- **Theorem 1 (Universal Lower Bound):** For every `n >= 3` and every strong tournament `T` on `n` vertices, `ell(T, 2) >= n + 1`.
- **Theorem 2 (Circulant Upper Bound):** For every odd `n = 2m + 1 >= 5`, `ell(kappa_n, 2) <= n + 1` (constructive 4-case proof).
- **Corollary 3:** `ell_min^{Tour}(n, 2) = ell(kappa_n, 2) = n + 1` for every odd `n >= 5`, and at `n = 3` the unique strong tournament `kappa_3 = C_3` satisfies `ell_min^{Tour}(3, 2) = ell(kappa_3, 2) = 6 != 4` (witness `(0, 0, 2)`).

## Verification Layers

1. `src/verify_zero_float.py`: zero-float exact Python verifier (AST `(0, 0, 0)`) writing `data/cert_rank2.json`.
2. `src/hp_check.py`: 50-digit `mpmath` high-precision numerical cross-check (`data/hp_check.json`).
3. `tests/test_rank2.py`: `pytest -W error` test suite.
4. `lean/TourRank2.lean`: pure-`Init` Lean 4.36.0 formalization of 25 core modular-arithmetic, bridge, swap, potential-step, and `n = 3` witness lemmas (`warningAsError = true`, `leanchecker --fresh TourRank2`, axioms subset of `{propext, Classical.choice, Quot.sound}`).
5. `scripts/check_tex_parity.py`: checks table/declaration/ASCII parity of `paper/main.tex`.

## Reproduce

```bash
python3 src/verify_zero_float.py
python3 src/hp_check.py
pytest -W error -v
python3 scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh TourRank2
```
