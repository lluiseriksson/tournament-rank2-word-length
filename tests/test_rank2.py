"""Pytest suite for tournament-rank2-word-length."""
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf


def test_ast_zero_float() -> None:
    res = vzf.check_ast_zero_float([ROOT / "src" / "verify_zero_float.py"])
    assert res == (0, 0, 0)


def test_kappa3_erratum() -> None:
    ranks = vzf.bfs_exact_ranks(3, vzf.kappa_edges(3))
    assert ranks == {"1": 2, "2": 6}
    assert vzf.bfs_min_length_for_target(3, vzf.kappa_edges(3), (0, 0, 2)) == 6


def test_kappa5_exact_bfs() -> None:
    ranks = vzf.bfs_exact_ranks(5, vzf.kappa_edges(5))
    assert ranks == {"1": 4, "2": 6, "3": 8, "4": 10}


def test_exhaustive_n5_n7() -> None:
    for n in (5, 7):
        m = (n - 1) // 2
        for b in range(1, m + 1):
            for mask in range(1, (1 << n) - 1):
                sa = {i for i in range(n) if (mask >> i) & 1}
                sb = set(range(n)) - sa
                w, _ = vzf.construct_rank2_word(n, sa, sb, b)
                tgt = tuple(0 if i in sa else b for i in range(n))
                assert vzf.exec_word(n, w) == tgt
                assert len(w) <= n + 1


def test_case1d_swap_family() -> None:
    for n in (5, 7, 9, 11, 13, 15, 25):
        m = (n - 1) // 2
        swap = [(m + 1, m + 2), (1, m + 1), (m + 1, 0), (m + 2, 1), (1, m)]
        for u, v in swap:
            assert vzf.kappa_arc(u, v, n)
        mp = {0: 0, m: m, 1: 1, m + 1: m + 1}
        for u, v in swap:
            for k in list(mp):
                if mp[k] == u:
                    mp[k] = v
        assert mp == {0: 0, m: m, 1: 0, m + 1: m}


def test_cert_json_parity() -> None:
    cert = json.loads((ROOT / "data" / "cert_rank2.json").read_text(encoding="utf-8"))
    assert cert["ast_zero_float"] == [0, 0, 0]
    assert cert["kappa_3_ranks"] == {"1": 2, "2": 6}
    assert cert["kappa_5_ranks"] == {"1": 4, "2": 6, "3": 8, "4": 10}
    assert cert["exhaustive_rank2_kappa"]["5"]["total_orbits_checked"] == 60
    assert cert["exhaustive_rank2_kappa"]["7"]["total_orbits_checked"] == 378
    assert cert["exhaustive_rank2_kappa"]["9"]["total_orbits_checked"] == 2040
    for k in ("5", "7", "9"):
        assert cert["exhaustive_rank2_kappa"][k]["sink_case2_bad"] == 0
        assert cert["exhaustive_rank2_kappa"][k]["sink_case4_bad"] == 0


def test_case2c_regression() -> None:
    reg_w = vzf.collapse_to({1}, 1, 5) + vzf.collapse_to({0, 2, 3, 4}, 4, 5) + [(1, 3), (4, 1), (3, 0)]
    assert len(reg_w) == 6
    assert vzf.exec_word(5, reg_w) == (1, 0, 1, 1, 1)
    cert = json.loads((ROOT / "data" / "cert_rank2.json").read_text(encoding="utf-8"))
    assert cert["case2c_all_roots_checked"]["5"] > 0
    assert cert["case2c_all_roots_checked"]["7"] > 0
    assert cert["case2c_all_roots_checked"]["9"] > 0
