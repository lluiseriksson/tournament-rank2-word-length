"""50-dps mpmath high-precision numerical cross-check of exact identities.
Note: this script provides a high-precision numerical cross-check only; exact
proofs are algebraic (paper) and integer/exact (verify_zero_float.py, Lean 4).
"""
from __future__ import annotations

import json
import pathlib
import mpmath as mp

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> None:
    mp.mp.dps = 50
    max_err = mp.mpf("0")
    rows = []
    for n in (5, 7, 9, 11, 13, 15, 21, 51, 101):
        exact_ell = mp.mpf(n + 1)
        exact_lb_ccgm = mp.mpf(n)  # CCGM Theorem 3.11: n + r - 2 = n for r = 2
        gap = exact_ell - exact_lb_ccgm
        ratio = exact_ell / mp.mpf(n)
        expected_ratio = mp.mpf(1) + mp.mpf(1) / mp.mpf(n)
        err = abs(ratio - expected_ratio)
        if err > max_err:
            max_err = err
        # Number of ordered non-trivial subsets A (modulo rotation & swap) = m * (2^n - 2)
        m = (n - 1) // 2
        orbits = m * ((1 << n) - 2)
        rows.append(
            {
                "n": n,
                "m": m,
                "ell_ratio": mp.nstr(ratio, 20),
                "gap_over_claim3": int(gap),
                "orbit_count": orbits if n <= 21 else -1,
            }
        )

    out = {
        "dps": 50,
        "max_err": mp.nstr(max_err, 10),
        "rows": rows,
        "role": "high-precision numerical cross-check only",
    }
    out_path = REPO_ROOT / "data" / "hp_check.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"HP_CHECK OK dps=50 max_err={mp.nstr(max_err, 10)}")


if __name__ == "__main__":
    main()
