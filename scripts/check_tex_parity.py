"""Parse real table cells in paper/main.tex and check parity with cert_rank2.json and Lean."""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> None:
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    cert = json.loads((ROOT / "data" / "cert_rank2.json").read_text(encoding="utf-8"))
    lean_src = (ROOT / "lean" / "TourRank2.lean").read_text(encoding="utf-8")
    audit_src = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")

    # 1. Zero non-ASCII and zero unicode dashes in main.tex
    non_ascii = [ch for ch in tex if ord(ch) >= 128]
    assert not non_ascii, f"Non-ASCII chars found: {non_ascii[:10]}"
    assert "\u2013" not in tex and "\u2014" not in tex
    assert tex.count(r"\documentclass") == 1

    # 2. Parse Table 1 (tab:small)
    t1_rows = re.findall(r"^\$(\d+)\$\s*&\s*\$(\d+)\$\s*&\s*\$(\d+)\$\s*&\s*\$(\d+)\$\s*&\s*\$(\d+)\$", tex, re.M)
    assert len(t1_rows) == 3, f"Expected 3 rows in tab:small, got {t1_rows}"
    for n_s, cnt_s, mn_s, mx_s, np1_s in t1_rows:
        st = cert["small_all_strong_tournaments"][n_s]
        assert int(cnt_s) == st["non_iso_strong_tournaments"]
        assert int(mn_s) == st["min_ell_r2"]
        assert int(mx_s) == st["max_ell_r2"]
        assert int(np1_s) == int(n_s) + 1

    # 3. Parse Table 2 (tab:constructive)
    t2_rows = re.findall(r"^\$(\d+)\$\s*&\s*(Exhaustive\s*|Sampled[^&]*)&\s*\$(\d+)\$\s*&\s*\$(\d+)\$\s*&\s*\$(\d+)\$", tex, re.M)
    assert len(t2_rows) == 7, f"Expected 7 rows in tab:constructive, got {t2_rows}"
    for n_s, mode, orbs_s, mlen_s, np1_s in t2_rows:
        if mode.startswith("Exhaustive"):
            st = cert["exhaustive_rank2_kappa"][n_s]
            assert int(orbs_s) == st["total_orbits_checked"]
        else:
            st = cert["sampled_rank2_kappa"][n_s]
            assert int(orbs_s) == st["sampled_checked"]
        assert int(mlen_s) == st["max_word_len"]
        assert int(np1_s) == st["bound_n_plus_1"]

    # 4. Parse Table 3 (tab:lean) declarations
    decls = re.findall(r"\\texttt\{(TourRank2\.[a-zA-Z0-9\\_]+)\}", tex)
    decls_clean = [d.replace(r"\_", "_") for d in decls]
    # Deduplicate while preserving order for tab:lean check
    table_sec = tex[tex.index(r"\label{tab:lean}"):]
    t3_decls = [d.replace(r"\_", "_") for d in re.findall(r"\\texttt\{(TourRank2\.[a-zA-Z0-9\\_]+)\}", table_sec)]
    audit_decls = re.findall(r"#print axioms (TourRank2\.[a-zA-Z0-9_]+)", audit_src)
    assert len(t3_decls) == 25, f"Expected 25 decls in tab:lean, got {len(t3_decls)}"
    assert t3_decls == audit_decls, "Mismatch between tab:lean and AuditAxioms.lean"
    for d in t3_decls:
        short = d.split(".", 1)[1]
        assert re.search(rf"^theorem\s+{re.escape(short)}\b", lean_src, re.M), f"Missing theorem {short}"

    # 5. Check AST line in cert
    assert cert["ast_zero_float"] == [0, 0, 0]
    print(f"PARITY OK: tab:small={len(t1_rows)} rows, tab:constructive={len(t2_rows)} rows, tab:lean={len(t3_decls)} decls, non_ascii=0")


if __name__ == "__main__":
    main()
