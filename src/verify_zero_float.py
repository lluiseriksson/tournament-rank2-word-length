"""Zero-float exact verification for:
Exact Minimum Rank-2 Word Length in Strong-Tournament Transformation Semigroups.
"""
from __future__ import annotations

import ast
import collections
import itertools
import json
import pathlib
import random

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def kappa_arc(u: int, v: int, n: int) -> bool:
    m = (n - 1) // 2
    d = (v - u) % n
    return 1 <= d <= m


def kappa_edges(n: int) -> list[tuple[int, int]]:
    return [(u, v) for u in range(n) for v in range(n) if kappa_arc(u, v, n)]


def exec_word(n: int, word: list[tuple[int, int]]) -> tuple[int, ...]:
    state = list(range(n))
    for u, v in word:
        assert kappa_arc(u, v, n), f"Invalid arc ({u}, {v}) in kappa_{n}"
        for i in range(n):
            if state[i] == u:
                state[i] = v
    return tuple(state)


def sink_comp(subset: set[int], n: int) -> list[int]:
    verts = sorted(subset)
    k = len(verts)
    reach = [
        [1 if (i == j or kappa_arc(verts[i], verts[j], n)) else 0 for j in range(k)]
        for i in range(k)
    ]
    for mid in range(k):
        row_m = reach[mid]
        for i in range(k):
            if reach[i][mid]:
                row_i = reach[i]
                for j in range(k):
                    if row_m[j]:
                        row_i[j] = 1
    return [
        verts[i]
        for i in range(k)
        if all((not reach[i][j]) or reach[j][i] for j in range(k))
    ]


def collapse_to(subset: set[int], root: int, n: int) -> list[tuple[int, int]]:
    assert root in subset
    if len(subset) <= 1:
        return []
    parent: dict[int, int | None] = {root: None}
    order: list[int] = []
    q: collections.deque[int] = collections.deque([root])
    while q:
        v = q.popleft()
        for u in sorted(subset):
            if u not in parent and kappa_arc(u, v, n):
                parent[u] = v
                q.append(u)
                order.append(u)
    assert len(parent) == len(subset)
    return [(u, int(parent[u])) for u in reversed(order) if parent[u] is not None]


def collapse_to_pair(
    subset: set[int], r1: int, r2: int, n: int
) -> list[tuple[int, int]]:
    assert r1 in subset and r2 in subset and r1 != r2
    parent: dict[int, int | None] = {r1: None, r2: None}
    order: list[int] = []
    q: collections.deque[int] = collections.deque([r1, r2])
    while q:
        v = q.popleft()
        for u in sorted(subset):
            if u not in parent and kappa_arc(u, v, n):
                parent[u] = v
                q.append(u)
                order.append(u)
    assert len(parent) == len(subset)
    return [(u, int(parent[u])) for u in reversed(order) if parent[u] is not None]


def route_a_to_0(p_a: int, avoid: set[int], n: int) -> list[tuple[int, int]] | None:
    m = (n - 1) // 2
    if kappa_arc(p_a, 0, n):
        return [(p_a, 0)]
    for k in range(1, p_a + 1):
        w = m + k
        if w not in avoid:
            return [(p_a, w), (w, 0)]
    return None


def route_b_to_b(
    p_b: int, b: int, avoid: set[int], n: int
) -> list[tuple[int, int]] | None:
    m = (n - 1) // 2
    if kappa_arc(p_b, b, n):
        return [(p_b, b)]
    j = (p_b - b) % n
    assert 1 <= j <= m
    for k in range(1, j + 1):
        w = (b + m + k) % n
        if w not in avoid:
            return [(p_b, w), (w, b)]
    if b == m and p_b == m + 1 and avoid == {0}:
        return [(m + 1, m + 2), (m + 2, 1), (1, m)]
    return None


def construct_rank2_word(
    n: int, set_a: set[int], set_b: set[int], b: int
) -> tuple[list[tuple[int, int]], str]:
    """Pure-formula constructive proof of Theorem 2 (no search)."""
    assert n >= 5 and n % 2 == 1
    m = (n - 1) // 2
    assert 1 <= b <= m
    assert set_a and set_b and set_a.isdisjoint(set_b) and len(set_a) + len(set_b) == n

    ka = sink_comp(set_a, n)
    kb = sink_comp(set_b, n)

    if 0 in set_a and b in set_b:
        if 0 in ka and b in kb:
            return collapse_to(set_a, 0, n) + collapse_to(set_b, b, n), "1a"
        if 0 in ka:
            p_b = kb[0]
            rb = route_b_to_b(p_b, b, {0}, n)
            assert rb is not None
            return collapse_to(set_a, 0, n) + collapse_to(set_b, p_b, n) + rb, "1b"
        if b in kb:
            p_a = ka[0]
            ra = route_a_to_0(p_a, {b}, n)
            assert ra is not None
            return collapse_to(set_b, b, n) + collapse_to(set_a, p_a, n) + ra, "1c"
        p_a, p_b = ka[0], kb[0]
        base = collapse_to_pair(set_a, 0, p_a, n) + collapse_to_pair(set_b, b, p_b, n)
        if kappa_arc(p_a, 0, n):
            rb = route_b_to_b(p_b, b, {0}, n)
            assert rb is not None
            return base + [(p_a, 0)] + rb, "1d-i"
        if kappa_arc(p_b, b, n):
            ra = route_a_to_0(p_a, {b}, n)
            assert ra is not None
            return base + [(p_b, b)] + ra, "1d-ii"
        rb = route_b_to_b(p_b, b, {0, p_a}, n)
        if rb is not None:
            ra = route_a_to_0(p_a, {b}, n)
            assert ra is not None
            return base + rb + ra, "1d-iii"
        ra = route_a_to_0(p_a, {b, p_b}, n)
        if ra is not None:
            rb2 = route_b_to_b(p_b, b, {0}, n)
            assert rb2 is not None
            return base + ra + rb2, "1d-iv"
        assert (b, p_a, p_b) == (m, 1, m + 1)
        swap = [(m + 1, m + 2), (1, m + 1), (m + 1, 0), (m + 2, 1), (1, m)]
        return base + swap, "1d-swap"

    if 0 in set_b and b in set_a:
        p_a = next((x for x in ka if kappa_arc(x, 0, n)), None)
        p_b = next((x for x in kb if kappa_arc(x, b, n)), None)
        assert p_a is not None or p_b is not None
        if p_a is None:
            p_a = ka[0]
        if p_b is None:
            p_b = kb[0]
        base = collapse_to(set_a, p_a, n) + collapse_to(set_b, p_b, n)
        if kappa_arc(p_a, 0, n) and kappa_arc(p_b, b, n):
            if p_b != 0:
                return base + [(p_a, 0), (p_b, b)], "2a-i"
            return base + [(p_b, b), (p_a, 0)], "2a-ii"
        if kappa_arc(p_a, 0, n):
            assert p_a != b
            rb = route_b_to_b(p_b, b, {0}, n)
            assert rb is not None
            return base + [(p_a, 0)] + rb, "2b"
        w = m + 1
        return base + [(p_a, w), (p_b, b), (w, 0)], "2c"

    if 0 in set_a and b in set_a:
        if 0 in ka:
            p_b = kb[0]
            rb = route_b_to_b(p_b, b, {0}, n)
            assert rb is not None
            return collapse_to(set_a, 0, n) + collapse_to(set_b, p_b, n) + rb, "3a"
        p_b = next((x for x in kb if kappa_arc(x, b, n)), None)
        if p_b is not None:
            p_a = ka[0]
            base = collapse_to(set_b, p_b, n) + collapse_to(set_a, p_a, n)
            if p_a != b:
                ra = route_a_to_0(p_a, {b}, n)
                assert ra is not None
                return base + [(p_b, b)] + ra, "3b-i"
            return base + [(p_a, m + 1), (p_b, b), (m + 1, 0)], "3b-ii"
        assert len(ka) == 1 and len(kb) == 1
        x, y = ka[0], kb[0]
        assert b <= x <= m and m + 1 <= y <= b + m
        assert kappa_arc(x, y, n) and kappa_arc(y, 0, n)
        base = collapse_to_pair(set_a, 0, x, n) + collapse_to(set_b, y, n)
        j = (y - b) % n
        w = next(
            (b + m + k) % n for k in range(1, j + 1) if (b + m + k) % n not in (0, x)
        )
        return base + [(y, w), (x, y), (w, b), (y, 0)], "3c"

    # Case 4: 0 in B and b in B
    if b in kb:
        p_a = ka[0]
        ra = route_a_to_0(p_a, {b}, n)
        assert ra is not None
        return collapse_to(set_b, b, n) + collapse_to(set_a, p_a, n) + ra, "4a"
    p_a = next((x for x in ka if kappa_arc(x, 0, n)), None)
    assert p_a is not None
    p_b = kb[0]
    assert p_b != 0
    rb = route_b_to_b(p_b, b, {0}, n)
    assert rb is not None
    return collapse_to(set_a, p_a, n) + collapse_to(set_b, p_b, n) + [(p_a, 0)] + rb, "4b"


def bfs_exact_ranks(n: int, edges: list[tuple[int, int]]) -> dict[str, int]:
    dist: dict[tuple[int, ...], int] = {}
    q: collections.deque[tuple[int, ...]] = collections.deque()
    for u, v in edges:
        g = list(range(n))
        g[u] = v
        gt = tuple(g)
        if gt not in dist:
            dist[gt] = 1
            q.append(gt)
    max_by_rank: dict[int, int] = {}
    while q:
        s = q.popleft()
        d = dist[s]
        rk = len(set(s))
        if d > max_by_rank.get(rk, 0):
            max_by_rank[rk] = d
        for u, v in edges:
            ns = tuple(v if x == u else x for x in s)
            if ns not in dist:
                dist[ns] = d + 1
                q.append(ns)
    return {str(k): v for k, v in sorted(max_by_rank.items())}


def bfs_min_length_for_target(
    n: int, edges: list[tuple[int, int]], target: tuple[int, ...]
) -> int:
    start = tuple(range(n))
    if start == target:
        return 0
    seen = {start}
    q: collections.deque[tuple[tuple[int, ...], int]] = collections.deque([(start, 0)])
    while q:
        s, d = q.popleft()
        for u, v in edges:
            ns = tuple(v if x == u else x for x in s)
            if ns == target:
                return d + 1
            if ns not in seen:
                seen.add(ns)
                q.append((ns, d + 1))
    raise AssertionError("Target unreachable")


def check_ast_zero_float(py_paths: list[pathlib.Path]) -> tuple[int, int, int]:
    float_consts = 0
    float_calls = 0
    float_imports = 0
    banned_calls = {"float", "complex", "truediv"}
    banned_mods = {"numpy", "scipy", "math", "mpmath"}
    for p in py_paths:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)) or (isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div)):
                float_calls += 1
            elif isinstance(node, ast.Constant) and isinstance(
                node.value, (float, complex)
            ):
                float_consts += 1
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                    float_calls += 1
                elif (
                    isinstance(node.func, ast.Attribute)
                    and node.func.attr in banned_calls
                ):
                    float_calls += 1
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in banned_mods:
                        float_imports += 1
            elif isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in banned_mods:
                    float_imports += 1
    return (float_consts, float_calls, float_imports)


def main() -> None:
    ast_tuple = check_ast_zero_float([pathlib.Path(__file__)])
    assert ast_tuple == (0, 0, 0), f"AST check failed: {ast_tuple}"

    # 1. Exact BFS for kappa_3 (erratum!) and kappa_5
    k3_ranks = bfs_exact_ranks(3, kappa_edges(3))
    k3_witness = (0, 0, 2)
    k3_witness_len = bfs_min_length_for_target(3, kappa_edges(3), k3_witness)
    assert k3_ranks == {"1": 2, "2": 6}
    assert k3_witness_len == 6
    k3_len6 = sorted(
        s for s in [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
        if len({s[0], s[1], s[2]}) == 2 and bfs_min_length_for_target(3, kappa_edges(3), s) == 6
    )
    assert k3_len6 == [(0, 0, 2), (0, 1, 1), (2, 1, 2)]

    k5_ranks = bfs_exact_ranks(5, kappa_edges(5))
    assert k5_ranks == {"1": 4, "2": 6, "3": 8, "4": 10}

    # 2. Exhaustive pure-formula verification for ALL rank-2 partitions (modulo rot/swap) for n = 5, 7, 9
    exhaustive_stats: dict[str, dict[str, object]] = {}
    for n in (5, 7, 9):
        m = (n - 1) // 2
        total = 0
        max_len = 0
        case_counts: dict[str, int] = {}
        sink_case2_bad = 0
        sink_case4_bad = 0
        for b in range(1, m + 1):
            for mask in range(1, (1 << n) - 1):
                set_a = {i for i in range(n) if (mask >> i) & 1}
                set_b = set(range(n)) - set_a
                if 0 in set_b and b in set_a:
                    ka = sink_comp(set_a, n)
                    kb = sink_comp(set_b, n)
                    if (not any(kappa_arc(x, 0, n) for x in ka)) and (
                        not any(kappa_arc(x, b, n) for x in kb)
                    ):
                        sink_case2_bad += 1
                if 0 in set_b and b in set_b:
                    ka = sink_comp(set_a, n)
                    kb = sink_comp(set_b, n)
                    if (b not in kb) and (not any(kappa_arc(x, 0, n) for x in ka)):
                        sink_case4_bad += 1
                word, tag = construct_rank2_word(n, set_a, set_b, b)
                tgt = tuple(0 if i in set_a else b for i in range(n))
                assert exec_word(n, word) == tgt
                assert len(word) <= n + 1
                max_len = max(max_len, len(word))
                case_counts[tag] = case_counts.get(tag, 0) + 1
                total += 1
        assert sink_case2_bad == 0 and sink_case4_bad == 0
        exhaustive_stats[str(n)] = {
            "total_orbits_checked": total,
            "max_word_len": max_len,
            "bound_n_plus_1": n + 1,
            "sink_case2_bad": sink_case2_bad,
            "sink_case4_bad": sink_case4_bad,
            "case_counts": dict(sorted(case_counts.items())),
        }

    # 3. Deterministic sampled pure-formula checks for n = 11, 13, 15, 21
    rng = random.Random(20261219)
    sampled_stats: dict[str, dict[str, int]] = {}
    for n in (11, 13, 15, 21):
        m = (n - 1) // 2
        total = 0
        max_len = 0
        seen_pairs: set[tuple[int, int]] = set()
        while total < 1000:
            b = rng.randint(1, m)
            mask = rng.randrange(1, (1 << n) - 1)
            if (b, mask) in seen_pairs:
                continue
            seen_pairs.add((b, mask))
            set_a = {i for i in range(n) if (mask >> i) & 1}
            set_b = set(range(n)) - set_a
            word, _ = construct_rank2_word(n, set_a, set_b, b)
            tgt = tuple(0 if i in set_a else b for i in range(n))
            assert exec_word(n, word) == tgt
            assert len(word) <= n + 1
            max_len = max(max_len, len(word))
            total += 1
        sampled_stats[str(n)] = {
            "sampled_checked": total,
            "max_word_len": max_len,
            "bound_n_plus_1": n + 1,
        }

    # 4. Construct lower-bound witnesses and check requisite arc orientations for n = 3, 5, 7, 9
    lb_witnesses = {}
    for n in (3, 5, 7, 9):
        # alpha(1) = 0, alpha(i) = 1 for all i != 1; arc (0, 1) in kappa_n so d(1, 0) = 2
        alpha = tuple(0 if i == 1 else 1 for i in range(n))
        assert kappa_arc(0, 1, n) and not kappa_arc(1, 0, n)
        lb_witnesses[str(n)] = {
            "alpha": list(alpha),
            "expected_lower_bound": n + 1,
        }

    # 5. All 8 non-isomorphic strong tournaments across orders n = 3 (1), 4 (1), 5 (6) exact BFS
    small_all_strong: dict[str, dict[str, object]] = {}
    for n in (3, 4, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        perms = list(itertools.permutations(range(n)))
        seen_c: set[int] = set()
        min_r2 = 1000
        max_r2 = 0
        count = 0
        for mask in range(1 << len(pairs)):
            adj = [[0] * n for _ in range(n)]
            edges = []
            for k, (i, j) in enumerate(pairs):
                if (mask >> k) & 1:
                    adj[i][j] = 1
                    edges.append((i, j))
                else:
                    adj[j][i] = 1
                    edges.append((j, i))
            # check strong
            strong = True
            for dflag in (0, 1):
                vis = {0}
                stk = [0]
                while stk:
                    u = stk.pop()
                    for v in range(n):
                        if v not in vis and (adj[u][v] if dflag == 0 else adj[v][u]):
                            vis.add(v)
                            stk.append(v)
                if len(vis) < n:
                    strong = False
                    break
            if not strong:
                continue
            best = None
            for p in perms:
                bits = 0
                idx = 0
                for i in range(n):
                    for j in range(i + 1, n):
                        if adj[p[i]][p[j]]:
                            bits |= 1 << idx
                        idx += 1
                if best is None or bits < best:
                    best = bits
            assert best is not None
            if best in seen_c:
                continue
            seen_c.add(best)
            count += 1
            ranks = bfs_exact_ranks(n, edges)
            r2 = ranks["2"]
            assert r2 >= n + 1
            min_r2 = min(min_r2, r2)
            max_r2 = max(max_r2, r2)
        small_all_strong[str(n)] = {
            "non_iso_strong_tournaments": count,
            "min_ell_r2": min_r2,
            "max_ell_r2": max_r2,
        }

    # 6. Check unique exceptional 5-arc swap for n = 5, 7, 9, 11, 13
    swap_checks = {}
    for n in (5, 7, 9, 11, 13):
        m = (n - 1) // 2
        swap = [(m + 1, m + 2), (1, m + 1), (m + 1, 0), (m + 2, 1), (1, m)]
        for u, v in swap:
            assert kappa_arc(u, v, n)
        # check action on {0, m, 1, m+1}
        mp = {0: 0, m: m, 1: 1, m + 1: m + 1}
        for u, v in swap:
            for k in list(mp):
                if mp[k] == u:
                    mp[k] = v
        assert mp == {0: 0, m: m, 1: 0, m + 1: m}
        swap_checks[str(n)] = {"swap_arcs": [list(e) for e in swap], "verified": True}

    # 7. Regression test for repaired Case 2c (n=5, b=1, A={1}, B={0,2,3,4}, p_A=1, p_B=4)
    reg_w = collapse_to({1}, 1, 5) + collapse_to({0, 2, 3, 4}, 4, 5) + [(1, 3), (4, 1), (3, 0)]
    assert len(reg_w) == 6 and exec_word(5, reg_w) == (1, 0, 1, 1, 1)

    # 8. Exhaustive check over ALL admissible (p_A, p_B) root choices in Case 2c for n = 5, 7, 9
    all_roots_2c = {}
    for n in (5, 7, 9):
        m = (n - 1) // 2
        checked = 0
        for b in range(1, m + 1):
            for mask in range(1, (1 << n) - 1):
                set_a = {i for i in range(n) if (mask >> i) & 1}
                set_b = set(range(n)) - set_a
                if not (0 in set_b and b in set_a):
                    continue
                ka = sink_comp(set_a, n)
                kb = sink_comp(set_b, n)
                if all(kappa_arc(0, x, n) for x in ka) and any(kappa_arc(y, b, n) for y in kb):
                    for p_a in ka:
                        for p_b in kb:
                            if not kappa_arc(p_b, b, n):
                                continue
                            w = (
                                collapse_to(set_a, p_a, n)
                                + collapse_to(set_b, p_b, n)
                                + [(p_a, m + 1), (p_b, b), (m + 1, 0)]
                            )
                            tgt = tuple(0 if i in set_a else b for i in range(n))
                            assert exec_word(n, w) == tgt and len(w) == n + 1
                            checked += 1
        all_roots_2c[str(n)] = checked

    cert = {
        "ast_zero_float": list(ast_tuple),
        "kappa_3_ranks": k3_ranks,
        "kappa_3_boundary_witness": {"alpha": list(k3_witness), "length": k3_witness_len, "all_len6_maps": [list(x) for x in k3_len6]},
        "kappa_5_ranks": k5_ranks,
        "exhaustive_rank2_kappa": exhaustive_stats,
        "sampled_rank2_kappa": sampled_stats,
        "small_all_strong_tournaments": small_all_strong,
        "lower_bound_witnesses": lb_witnesses,
        "case1d_swap_checks": swap_checks,
        "case2c_all_roots_checked": all_roots_2c,
        "case2c_regression_n5": {"b": 1, "A": [1], "p_a": 1, "p_b": 4, "word": [list(e) for e in reg_w], "length": len(reg_w)},
    }
    out_path = REPO_ROOT.joinpath("data", "cert_rank2.json")
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"AST={ast_tuple} | WROTE {out_path}")
    for n, st in exhaustive_stats.items():
        print(
            f"  exhaustive kappa_{n}: {st['total_orbits_checked']} orbits, max_len={st['max_word_len']}, sink_bad=({st['sink_case2_bad']},{st['sink_case4_bad']})"
        )
    print(f"  kappa_3 erratum: ell(kappa_3, 2) = {k3_ranks['2']} (witness len={k3_witness_len})")


if __name__ == "__main__":
    main()
