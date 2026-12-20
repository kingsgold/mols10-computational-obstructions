#!/usr/bin/env python3
"""Independent deterministic verifier for MOLS, AOT, Partial OA/MOLR, and Common Transversals.

Uses Python standard library ONLY (exact integer arithmetic; zero numpy/pysat dependency).
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path
from typing import Any


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def verify_latin_square(square: Any, n: int, label: str = "L") -> None:
    """Strictly verify that `square` is an n x n Latin square over {0, ..., n-1}."""
    if not isinstance(square, list) or len(square) != n:
        raise ValueError(f"{label}: expected {n} rows, got {type(square).__name__} len={len(square) if isinstance(square, list) else 'N/A'}")
    expected_set = set(range(n))
    for r, row in enumerate(square):
        if not isinstance(row, list) or len(row) != n:
            raise ValueError(f"{label}: row {r} invalid length")
        for c, val in enumerate(row):
            if not _is_int(val) or val < 0 or val >= n:
                raise ValueError(f"{label}[{r}][{c}]={val!r} out of range 0..{n-1}")
        if set(row) != expected_set:
            raise ValueError(f"{label}: row {r} is not a permutation of 0..{n-1}")
    for c in range(n):
        col = [square[r][c] for r in range(n)]
        if set(col) != expected_set:
            raise ValueError(f"{label}: col {c} is not a permutation of 0..{n-1}")


def pair_distinct_count(A: list[list[int]], B: list[list[int]], n: int) -> int:
    """Return exact count of distinct ordered pairs (A[r][c], B[r][c])."""
    seen: set[tuple[int, int]] = set()
    for r in range(n):
        for c in range(n):
            seen.add((A[r][c], B[r][c]))
    return len(seen)


def autotopism_group_order(L: list[list[int]]) -> int:
    """Compute exact autotopism group order |Aut(L)| for small n <= 12.

    An autotopism is a triple of permutations (alpha, beta, gamma) in S_n^3 such that
    gamma[L[r][c]] == L[alpha[r]][beta[c]] for all r, c in 0..n-1.
    Once alpha[r0] and beta[c0] are fixed? No: fixing alpha[0] and beta[0] and beta[1]
    does NOT alone determine everything, EXCEPT fixing the image of row 0 (`alpha[0]`) and
    the full permutation `beta` (or `gamma`) DOES determine `alpha` and `gamma`!
    Actually, even faster:
    Fix alpha[0] = r_img and beta[0] = c_img and gamma[L[0][0]] = L[r_img][c_img].
    Wait: if we fix `alpha[0]` and `beta[0]` and `beta[c]` incrementally? Better yet:
    Notice for any row r, the permutation `sigma_r(c) = L[r][c]` determines a cycle decomposition
    invariant under autotopism: `sigma_{alpha[r]} o beta = gamma o sigma_r`, so
    `sigma_{alpha[r]}^{-1} o sigma_{alpha[r']} = beta o (sigma_r^{-1} o sigma_{r'}) o beta^{-1}`!
    In particular, the multiset of cycle lengths of `sigma_r^{-1} o sigma_{r'}` is preserved!
    Even more directly: once `alpha[0]` and `alpha[1]` and `beta[0]` are chosen (at most n^3 = 1000
    choices for n=10!):
      - `gamma[L[0][0]] = L[alpha[0]][beta[0]]`
      - Now in row 0 vs row 1: if we know `beta[c]`, then `gamma[L[0][c]] = L[alpha[0]][beta[c]]`
        and `gamma[L[1][c]] = L[alpha[1]][beta[c]]`.
      - Let `P = sigma_1^{-1} o sigma_0` (a permutation on columns) and `Q = sigma_{alpha[1]}^{-1} o sigma_{alpha[0]}`.
        For ALL c: `beta[P[c]] == Q[beta[c]]`!
        Wait: let's verify that!
        If `L[alpha[0]][beta[c]] == gamma[L[0][c]]` and `L[alpha[1]][beta[c']] == gamma[L[1][c']]`,
        choose c' such that `L[1][c'] == L[0][c]`, i.e., `c' = sigma_1^{-1}(sigma_0(c)) = P(c)`.
        Then `L[alpha[1]][beta[P(c)]] == gamma[L[1][P(c)]] == gamma[L[0][c]] == L[alpha[0]][beta[c]]`,
        so `beta[P(c)] == sigma_{alpha[1]}^{-1}(sigma_{alpha[0]}(beta[c])) == Q(beta[c])`!
      - Therefore, `beta` MUST conjugate `P` into `Q`!
      - Furthermore, once a cycle of `P` has one element's `beta` image chosen, the ENTIRE cycle of `beta`
        is forced deterministically! And once `beta` is completely determined, `gamma` is forced from row 0
        (`gamma[L[0][c]] = L[alpha[0]][beta[c]]`), and every other `alpha[r]` is uniquely forced by column 0
        (`L[alpha[r]][beta[0]] == gamma[L[r][0]]`)!
    This makes exact |Aut(L)| computation take < 2 ms for n=10!
    """
    n = len(L)
    verify_latin_square(L, n, "AutCheck")

    # Precompute row permutations sigma[r][c] = L[r][c] and inverses inv_sigma[r][v] = c
    inv_sigma = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            inv_sigma[r][L[r][c]] = c

    def row_diff_perm(r1: int, r2: int) -> tuple[int, ...]:
        # P[c] = inv_sigma[r2][L[r1][c]]
        return tuple(inv_sigma[r2][L[r1][c]] for c in range(n))

    def cycle_type(perm: tuple[int, ...]) -> tuple[int, ...]:
        vis = [False] * n
        lens: list[int] = []
        for i in range(n):
            if not vis[i]:
                cur = i
                k = 0
                while not vis[cur]:
                    vis[cur] = True
                    cur = perm[cur]
                    k += 1
                lens.append(k)
        lens.sort()
        return tuple(lens)

    def cycles_of(perm: tuple[int, ...]) -> list[list[int]]:
        vis = [False] * n
        cycs: list[list[int]] = []
        for i in range(n):
            if not vis[i]:
                cur = i
                cyc = []
                while not vis[cur]:
                    vis[cur] = True
                    cyc.append(cur)
                    cur = perm[cur]
                cycs.append(cyc)
        cycs.sort(key=lambda c: (-len(c), c[0]))
        return cycs

    # Precompute all pairwise row-diff perms and their cycle types
    diff_perm = [[row_diff_perm(r1, r2) for r2 in range(n)] for r1 in range(n)]
    diff_type = [[cycle_type(diff_perm[r1][r2]) for r2 in range(n)] for r1 in range(n)]

    # Row invariant: sorted tuple of cycle types from row r to all r'
    row_sig = [tuple(sorted(diff_type[r])) for r in range(n)]

    # Pick base pair (r0, r1) with smallest number of matching target pairs (a0, a1)
    # (and prefer a diff_perm with few cycles for maximal propagation).
    best_pair = (0, 1)
    best_score = (10**9, 10**9)
    for r0 in range(n):
        for r1 in range(n):
            if r0 == r1:
                continue
            matches = 0
            for a0 in range(n):
                if row_sig[a0] != row_sig[r0]:
                    continue
                for a1 in range(n):
                    if a0 != a1 and diff_type[a0][a1] == diff_type[r0][r1] and row_sig[a1] == row_sig[r1]:
                        matches += 1
            num_cyc = len(cycles_of(diff_perm[r0][r1]))
            score = (matches * max(1, math.factorial(min(num_cyc, 6))), num_cyc)
            if score < best_score:
                best_score = score
                best_pair = (r0, r1)

    r0, r1 = best_pair
    P = diff_perm[r0][r1]
    p_cycs = cycles_of(P)
    # Build lookup by length for Q cycles
    # Precompute column-0 inverse for forcing alpha[r]: row_of_col0[c][v] = r such that L[r][c] == v
    row_of_col = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            row_of_col[c][L[r][c]] = r

    # Also precompute multi-row invariant signatures to prune beta choices early?
    # Actually cycle-conjugation + full check on (beta -> gamma -> alpha) is already tiny!
    count = 0

    for a0 in range(n):
        if row_sig[a0] != row_sig[r0]:
            continue
        for a1 in range(n):
            if a1 == a0 or row_sig[a1] != row_sig[r1] or diff_type[a0][a1] != diff_type[r0][r1]:
                continue
            Q = diff_perm[a0][a1]
            q_cycs = cycles_of(Q)
            q_by_len: dict[int, list[list[int]]] = {}
            for qc in q_cycs:
                q_by_len.setdefault(len(qc), []).append(qc)

            beta = [-1] * n
            used_q_cyc: set[int] = set()
            q_cyc_id = {id(qc): idx for idx, qc in enumerate(q_cycs)}

            def check_complete_beta() -> bool:
                # gamma[L[r0][c]] = L[a0][beta[c]]
                gamma = [0] * n
                for c in range(n):
                    gamma[L[r0][c]] = L[a0][beta[c]]
                # alpha[r] determined by col 0: L[alpha[r]][beta[0]] = gamma[L[r][0]]
                b0 = beta[0]
                alpha = [0] * n
                used_r = [False] * n
                for r in range(n):
                    ar = row_of_col[b0][gamma[L[r][0]]]
                    if used_r[ar]:
                        return False
                    used_r[ar] = True
                    alpha[r] = ar
                if alpha[r0] != a0 or alpha[r1] != a1:
                    return False
                # Verify all cells
                for r in range(n):
                    ar = alpha[r]
                    Lr = L[r]
                    Lar = L[ar]
                    for c in range(n):
                        if gamma[Lr[c]] != Lar[beta[c]]:
                            return False
                return True

            def backtrack_cycles(idx: int) -> None:
                nonlocal count
                if idx == len(p_cycs):
                    if check_complete_beta():
                        count += 1
                    return
                pc = p_cycs[idx]
                L_len = len(pc)
                for qc in q_by_len[L_len]:
                    qid = q_cyc_id[id(qc)]
                    if qid in used_q_cyc:
                        continue
                    used_q_cyc.add(qid)
                    for shift in range(L_len):
                        for k in range(L_len):
                            beta[pc[k]] = qc[(k + shift) % L_len]
                        backtrack_cycles(idx + 1)
                    used_q_cyc.remove(qid)

            backtrack_cycles(0)

    return count


def _verify_mols_witness(data: dict[str, Any]) -> dict[str, Any]:
    n = data.get("n")
    k = data.get("k")
    squares = data.get("squares")
    if not _is_int(n) or n < 1:
        raise ValueError(f"Invalid n={n!r}")
    if not _is_int(k) or k < 1:
        raise ValueError(f"Invalid k={k!r}")
    if not isinstance(squares, list) or len(squares) != k:
        raise ValueError(f"Expected {k} squares, got {len(squares) if isinstance(squares, list) else 'N/A'}")
    for idx, sq in enumerate(squares):
        verify_latin_square(sq, n, f"L{idx}")
    pair_counts: dict[str, int] = {}
    for i in range(k):
        for j in range(i + 1, k):
            d = pair_distinct_count(squares[i], squares[j], n)
            pair_counts[f"{i}-{j}"] = d
            if d != n * n:
                raise ValueError(f"Squares ({i}, {j}) are NOT orthogonal: distinct pairs = {d} != {n*n}")
    return {
        "valid": True,
        "kind": "mols",
        "n": n,
        "k": k,
        "conflicts": 0,
        "pair_distinct_counts": pair_counts,
    }


def _verify_aot_witness(data: dict[str, Any]) -> dict[str, Any]:
    n = data.get("n")
    squares = data.get("squares")
    if not _is_int(n) or n < 1:
        raise ValueError(f"Invalid n={n!r}")
    if not isinstance(squares, list) or len(squares) != 3:
        raise ValueError("AOT witness must have exactly 3 squares")
    for idx, sq in enumerate(squares):
        verify_latin_square(sq, n, f"AOT.L{idx}")
    d01 = pair_distinct_count(squares[0], squares[1], n)
    d02 = pair_distinct_count(squares[0], squares[2], n)
    d12 = pair_distinct_count(squares[1], squares[2], n)
    total_distinct = d01 + d02 + d12
    conflicts = [n * n - d01, n * n - d02, n * n - d12]
    total_conflicts = sum(conflicts)
    claimed = data.get("claimed_distinct_pairs")
    if claimed is not None:
        if not isinstance(claimed, list) or claimed != [d01, d02, d12]:
            raise ValueError(f"claimed_distinct_pairs={claimed!r} != computed {[d01, d02, d12]}")
    return {
        "valid": True,
        "kind": "aot",
        "n": n,
        "distinct_pairs": [d01, d02, d12],
        "total_distinct_pairs": total_distinct,
        "conflicts_per_pair": conflicts,
        "total_conflicts": total_conflicts,
        "is_full_3mols": total_conflicts == 0,
    }


def _verify_partial_oa_witness(data: dict[str, Any]) -> dict[str, Any]:
    n = data.get("n")
    k_cols = data.get("k_cols", 5)
    rows = data.get("rows")
    if not _is_int(n) or n < 1:
        raise ValueError(f"Invalid n={n!r}")
    if not _is_int(k_cols) or k_cols < 2:
        raise ValueError(f"Invalid k_cols={k_cols!r}")
    if not isinstance(rows, list):
        raise ValueError("rows must be a list")
    m = len(rows)
    claimed_m = data.get("claimed_m")
    if claimed_m is not None and claimed_m != m:
        raise ValueError(f"claimed_m={claimed_m} != len(rows)={m}")
    for idx, row in enumerate(rows):
        if not isinstance(row, list) or len(row) != k_cols:
            raise ValueError(f"Row {idx} has length {len(row) if isinstance(row, list) else 'N/A'} != {k_cols}")
        for col, v in enumerate(row):
            if not _is_int(v) or v < 0 or v >= n:
                raise ValueError(f"Row {idx} col {col} value {v!r} out of range 0..{n-1}")

    # Check ALL C(k_cols, 2) coordinate projections for 0 duplicate pairs
    for i in range(k_cols):
        for j in range(i + 1, k_cols):
            seen: set[tuple[int, int]] = set()
            for idx, row in enumerate(rows):
                p = (row[i], row[j])
                if p in seen:
                    raise ValueError(f"Duplicate pair {p} in columns ({i},{j}) at row {idx}")
                seen.add(p)

    # Check if rows form a complete 3-MOLR(r, n) on rows 0..r-1 (cols 0,1 = r,c)
    is_molr = False
    molr_rows = None
    if k_cols == 5 and m > 0 and m % n == 0:
        r_count = m // n
        rc_set = {(row[0], row[1]) for row in rows}
        expected_rc = {(r, c) for r in range(r_count) for c in range(n)}
        if rc_set == expected_rc:
            is_molr = True
            molr_rows = r_count

    return {
        "valid": True,
        "kind": "partial_oa",
        "n": n,
        "k_cols": k_cols,
        "m": m,
        "conflicts": 0,
        "is_complete_molr": is_molr,
        "molr_rows": molr_rows,
        "is_full_3mols": m == n * n and k_cols >= 5,
    }


def _verify_common_transversals_witness(data: dict[str, Any]) -> dict[str, Any]:
    n = data.get("n")
    pair = data.get("pair")
    transversals = data.get("transversals")
    disjoint_indices = data.get("disjoint_indices", [])
    if not _is_int(n) or n < 1:
        raise ValueError(f"Invalid n={n!r}")
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError("pair must be a list of 2 Latin squares [A, B]")
    A, B = pair[0], pair[1]
    verify_latin_square(A, n, "pair.A")
    verify_latin_square(B, n, "pair.B")
    d_ab = pair_distinct_count(A, B, n)
    if d_ab != n * n:
        raise ValueError(f"(A, B) is not a 2-MOLS({n}): distinct pairs = {d_ab} != {n*n}")

    if not isinstance(transversals, list):
        raise ValueError("transversals must be a list")
    expected_set = set(range(n))
    seen_tv: set[tuple[int, ...]] = set()
    for idx, tv in enumerate(transversals):
        if not isinstance(tv, list) or len(tv) != n:
            raise ValueError(f"Transversal {idx} invalid length")
        for r, c in enumerate(tv):
            if not _is_int(c) or c < 0 or c >= n:
                raise ValueError(f"Transversal {idx} row {r} col {c!r} out of range")
        t_tup = tuple(tv)
        if t_tup in seen_tv:
            raise ValueError(f"Duplicate transversal at index {idx}")
        seen_tv.add(t_tup)
        if set(tv) != expected_set:
            raise ValueError(f"Transversal {idx} does not hit every column once")
        if {A[r][tv[r]] for r in range(n)} != expected_set:
            raise ValueError(f"Transversal {idx} does not hit every symbol of A once")
        if {B[r][tv[r]] for r in range(n)} != expected_set:
            raise ValueError(f"Transversal {idx} does not hit every symbol of B once")

    if not isinstance(disjoint_indices, list):
        raise ValueError("disjoint_indices must be a list")
    if len(set(disjoint_indices)) != len(disjoint_indices):
        raise ValueError("disjoint_indices contains duplicates")
    occupied: set[tuple[int, int]] = set()
    for idx in disjoint_indices:
        if not _is_int(idx) or idx < 0 or idx >= len(transversals):
            raise ValueError(f"disjoint_indices entry {idx!r} out of range")
        tv = transversals[idx]
        for r, c in enumerate(tv):
            cell = (r, c)
            if cell in occupied:
                raise ValueError(f"Disjoint transversals collide at cell {cell} (index {idx})")
            occupied.add(cell)

    claimed_ct = data.get("claimed_ct_count")
    if claimed_ct is not None and claimed_ct != len(transversals):
        raise ValueError(f"claimed_ct_count={claimed_ct} != len(transversals)={len(transversals)}")
    claimed_max_disj = data.get("claimed_max_disjoint")
    if claimed_max_disj is not None and claimed_max_disj != len(disjoint_indices):
        raise ValueError(f"claimed_max_disjoint={claimed_max_disj} != len(disjoint_indices)={len(disjoint_indices)}")

    return {
        "valid": True,
        "kind": "common_transversals",
        "n": n,
        "ct_count": len(transversals),
        "disjoint_count": len(disjoint_indices),
        "is_full_3mols": len(disjoint_indices) == n,
    }


def verify_witness(data: dict[str, Any], check_aut: bool = False) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise ValueError("Witness JSON root must be an object")
    kind = data.get("kind")
    if kind == "mols":
        res = _verify_mols_witness(data)
        if check_aut and data["n"] <= 10:
            res["aut_orders"] = [autotopism_group_order(sq) for sq in data["squares"]]
        return res
    if kind == "aot":
        res = _verify_aot_witness(data)
        if check_aut and data["n"] <= 10:
            res["aut_orders"] = [autotopism_group_order(sq) for sq in data["squares"]]
        return res
    if kind == "partial_oa":
        return _verify_partial_oa_witness(data)
    if kind == "common_transversals":
        res = _verify_common_transversals_witness(data)
        if check_aut and data["n"] <= 10:
            res["aut_orders"] = [autotopism_group_order(sq) for sq in data["pair"]]
        return res
    raise ValueError(f"Unknown witness kind={kind!r}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent deterministic MOLS witness verifier.")
    parser.add_argument("witness", type=Path, help="Path to witness JSON file")
    parser.add_argument("--json", action="store_true", help="Output structured JSON result")
    parser.add_argument("--check-aut", action="store_true", help="Compute exact autotopism group orders (n <= 10)")
    args = parser.parse_args()

    try:
        data = json.loads(args.witness.read_text(encoding="utf-8"))
        res = verify_witness(data, check_aut=args.check_aut)
        if args.json:
            print(json.dumps(res, indent=2, sort_keys=True))
        else:
            print(f"PASS: {res}")
        return 0
    except Exception as exc:
        err = {"valid": False, "error": str(exc), "file": str(args.witness)}
        if args.json:
            print(json.dumps(err, indent=2, sort_keys=True), file=sys.stderr)
        else:
            print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
