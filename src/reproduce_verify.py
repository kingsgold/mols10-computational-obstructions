#!/usr/bin/env python3
"""Standalone verification and DRAT proof-regeneration engine for 3-MOLS(10) obstructions.

Modes:
  --mode core      (default) Fast end-to-end verification (< 30s, < 512 MiB vmem):
                     1. Verifier positive + adversarial tamper self-tests.
                     2. All 41 packaged witnesses + 15 inputs via verify_mols.py --check-aut,
                        independent pair_distinct, 6B / C_2 OA symmetry invariance, and
                        exact 6-parastrophe (S_3 x S_10^3) non-paratopy of the novel |Aut|=[1,1,1]
                        candidate against all three r05 hubs and Turned-Z_10.
                     3. Live C++ Branch-and-Bound (build/exact_mate_bnb) exact mate ceilings (17 runs).
                     4. Live Pillar 2 exact group/orbit algebra & 40,320/40,320 bijection cover
                        plus syntactic CNF gauge automorphisms.
                     5. When python-sat (pysat) is installed: live regeneration, deletion-free trimming,
                        and cold verification of 13 representative DRAT proofs + n=7 Z_7 Totalizer SAT.
  --mode full-drat Complete regeneration & cold verification of all 5 Pillar 1 Totalizer DRATs
                   (U_drat = 82, 82, 84, 83, 83) + 5 Pillar 1 Totalizer SAT recoveries and all
                   39 Pillar 2 deletion-free DRAT leaves + 2 negative calibration DRATs.
"""

from __future__ import annotations

import os
import sys

os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True

import argparse
from collections import deque
from fractions import Fraction
import gc
import itertools
import json
import math
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

try:
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Cadical195, Glucose42

    HAS_PYSAT = True
except ImportError:
    HAS_PYSAT = False

ROOT = Path(__file__).resolve().parent.parent
VERIFIER_DIR = ROOT / "verifier"
DATA_DIR = ROOT / "data"
BUILD_DIR = ROOT / "build"

VERIFY_MOLS_PY = VERIFIER_DIR / "verify_mols.py"
VERIFY_UNSAT_PY = VERIFIER_DIR / "verify_sat_unsat.py"
SELF_TEST_PY = VERIFIER_DIR / "self_test.py"
DRAT_CHECK_BIN = VERIFIER_DIR / "drat_check"
BNB_BIN = BUILD_DIR / "exact_mate_bnb"
FAST_TRIM_BIN = BUILD_DIR / "fast_drat_trim"

MAX_CNF_BYTES = 1_900_000
MAX_DRAT_BYTES = 1_500_000


# ---------------------------------------------------------------------------
# Basic Combinatorial & I/O Helpers
# ---------------------------------------------------------------------------
def load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def save_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")


def is_latin_square(L: list[list[int]], n: int) -> bool:
    if len(L) != n:
        return False
    expected = set(range(n))
    for r in range(n):
        if len(L[r]) != n or set(L[r]) != expected:
            return False
    for c in range(n):
        if {L[r][c] for r in range(n)} != expected:
            return False
    return True


def pair_distinct(A: list[list[int]], B: list[list[int]]) -> int:
    n = len(A)
    return len({(A[r][c], B[r][c]) for r in range(n) for c in range(n)})


def enumerate_transversals(
    A: list[list[int]], B: list[list[int]]
) -> list[tuple[int, tuple[int, ...]]]:
    """Row-by-row bitmask DFS enumerating all transversals T(A) and their B-weights."""
    n = len(A)
    cur = [0] * n
    out: list[tuple[int, tuple[int, ...]]] = []

    def dfs(r: int, col_mask: int, sym_mask: int, b_mask: int) -> None:
        if r == n:
            out.append((b_mask.bit_count(), tuple(cur)))
            return
        Ar = A[r]
        Br = B[r]
        for c in range(n):
            cb = 1 << c
            if col_mask & cb:
                continue
            sb = 1 << Ar[c]
            if sym_mask & sb:
                continue
            cur[r] = c
            dfs(r + 1, col_mask | cb, sym_mask | sb, b_mask | (1 << Br[c]))

    dfs(0, 0, 0, 0)
    return out


def run_verify_mols(path: Path, check_aut: bool = True) -> dict[str, Any]:
    cmd = [sys.executable, "-B", str(VERIFY_MOLS_PY), str(path), "--json"]
    if check_aut:
        cmd.insert(-1, "--check-aut")
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=30)
    if proc.returncode != 0:
        raise RuntimeError(
            f"verify_mols.py failed on {path.relative_to(ROOT)} (rc={proc.returncode}): "
            f"{proc.stderr.strip() or proc.stdout.strip()}"
        )
    res = json.loads(proc.stdout)
    if not res.get("valid"):
        raise RuntimeError(f"verify_mols.py returned valid=False on {path}: {res}")
    return res


# ---------------------------------------------------------------------------
# Exact 6-Parastrophe (S_3 x S_n^3) Main-Class Checker
# ---------------------------------------------------------------------------
ALL_S3_PERMS: tuple[tuple[int, int, int], ...] = (
    (0, 1, 2),
    (0, 2, 1),
    (1, 0, 2),
    (1, 2, 0),
    (2, 0, 1),
    (2, 1, 0),
)


def apply_parastrophe(L: list[list[int]], perm: tuple[int, int, int]) -> list[list[int]]:
    n = len(L)
    if perm == (0, 1, 2):
        return [row[:] for row in L]
    P = [[0] * n for _ in range(n)]
    p0, p1, p2 = perm
    for r in range(n):
        Lr = L[r]
        for c in range(n):
            t = (r, c, Lr[c])
            P[t[p0]][t[p1]] = t[p2]
    return P


def apply_isotopism(
    L: list[list[int]], alpha: list[int], beta: list[int], gamma: list[int]
) -> list[list[int]]:
    n = len(L)
    Q = [[0] * n for _ in range(n)]
    for r in range(n):
        ar = alpha[r]
        Lr = L[r]
        Qr = Q[ar]
        for c in range(n):
            Qr[beta[c]] = gamma[Lr[c]]
    return Q


def _cyc_part(perm: list[int]) -> tuple[int, ...]:
    n = len(perm)
    vis = 0
    lens: list[int] = []
    for i in range(n):
        if not ((vis >> i) & 1):
            c, ln = i, 0
            while not ((vis >> c) & 1):
                vis |= 1 << c
                c = perm[c]
                ln += 1
            lens.append(ln)
    lens.sort()
    return tuple(lens)


def _cycles_of_perm(perm: list[int]) -> list[list[int]]:
    n = len(perm)
    vis = 0
    cycs: list[list[int]] = []
    for i in range(n):
        if not ((vis >> i) & 1):
            cur = i
            cyc: list[int] = []
            while not ((vis >> cur) & 1):
                vis |= 1 << cur
                cyc.append(cur)
                cur = perm[cur]
            cycs.append(cyc)
    cycs.sort(key=lambda c: (-len(c), c[0]))
    return cycs


def _iso_profile(L: list[list[int]]) -> dict[str, Any]:
    n = len(L)
    inv_sigma = [[0] * n for _ in range(n)]
    row_of_col = [[0] * n for _ in range(n)]
    for r in range(n):
        Lr = L[r]
        for c in range(n):
            v = Lr[c]
            inv_sigma[r][v] = c
            row_of_col[c][v] = r

    diff_perm = [[[0] * n for _ in range(n)] for _ in range(n)]
    diff_type: list[list[tuple[int, ...]]] = [[() for _ in range(n)] for _ in range(n)]
    for r1 in range(n):
        for r2 in range(n):
            if r1 == r2:
                dp = list(range(n))
                diff_perm[r1][r2] = dp
                diff_type[r1][r2] = (1,) * n
            else:
                inv2 = inv_sigma[r2]
                dp = [inv2[L[r1][c]] for c in range(n)]
                diff_perm[r1][r2] = dp
                diff_type[r1][r2] = _cyc_part(dp)
    row_sig = [tuple(sorted(diff_type[r])) for r in range(n)]

    col_diff_type: list[list[tuple[int, ...]]] = [[() for _ in range(n)] for _ in range(n)]
    for c1 in range(n):
        for c2 in range(n):
            if c1 == c2:
                col_diff_type[c1][c2] = (1,) * n
            else:
                roc2 = row_of_col[c2]
                col_diff_type[c1][c2] = _cyc_part([roc2[L[r][c1]] for r in range(n)])
    col_sig = [tuple(sorted(col_diff_type[c])) for c in range(n)]

    return {
        "L": L,
        "n": n,
        "row_of_col": row_of_col,
        "diff_perm": diff_perm,
        "diff_type": diff_type,
        "row_sig": row_sig,
        "row_sig_sorted": sorted(row_sig),
        "col_diff_type": col_diff_type,
        "col_sig": col_sig,
        "col_sig_sorted": sorted(col_sig),
    }


def _are_isotopic_profiles(px: dict[str, Any], py: dict[str, Any]) -> bool:
    n = px["n"]
    if n != py["n"]:
        return False
    if px["row_sig_sorted"] != py["row_sig_sorted"] or px["col_sig_sorted"] != py["col_sig_sorted"]:
        return False

    X, Y = px["L"], py["L"]
    rsx, rsy = px["row_sig"], py["row_sig"]
    dtx, dty = px["diff_type"], py["diff_type"]
    cdx, cdy = px["col_diff_type"], py["col_diff_type"]
    csx, csy = px["col_sig"], py["col_sig"]
    roc_y = py["row_of_col"]

    best_pair = (0, 1)
    best_score = (10**9, 10**9)
    for r0 in range(n):
        for r1 in range(n):
            if r0 == r1:
                continue
            dt = dtx[r0][r1]
            matches = sum(
                1
                for a0 in range(n)
                if rsy[a0] == rsx[r0]
                for a1 in range(n)
                if a0 != a1 and rsy[a1] == rsx[r1] and dty[a0][a1] == dt
            )
            if matches == 0:
                return False
            num_cyc = len(dt)
            score = (matches * max(1, math.factorial(min(num_cyc, 6))), num_cyc)
            if score < best_score:
                best_score = score
                best_pair = (r0, r1)

    r0, r1 = best_pair
    p_cycs = _cycles_of_perm(px["diff_perm"][r0][r1])
    Xr0 = X[r0]
    c_anchor = p_cycs[0][0]

    for a0 in range(n):
        if rsy[a0] != rsx[r0]:
            continue
        Ya0 = Y[a0]
        for a1 in range(n):
            if a1 == a0 or rsy[a1] != rsx[r1] or dty[a0][a1] != dtx[r0][r1]:
                continue
            q_cycs = _cycles_of_perm(py["diff_perm"][a0][a1])
            q_by_len: dict[int, list[tuple[int, list[int]]]] = {}
            for qid, qc in enumerate(q_cycs):
                q_by_len.setdefault(len(qc), []).append((qid, qc))

            beta = [-1] * n
            found = False

            def check_leaf() -> bool:
                gamma = [0] * n
                for c in range(n):
                    gamma[Xr0[c]] = Ya0[beta[c]]
                b0 = beta[0]
                roc_b0 = roc_y[b0]
                alpha = [0] * n
                used_r = 0
                for r in range(n):
                    ar = roc_b0[gamma[X[r][0]]]
                    if (used_r >> ar) & 1:
                        return False
                    used_r |= 1 << ar
                    alpha[r] = ar
                if alpha[r0] != a0 or alpha[r1] != a1:
                    return False
                for r in range(n):
                    Xr = X[r]
                    Yar = Y[alpha[r]]
                    for c in range(n):
                        if gamma[Xr[c]] != Yar[beta[c]]:
                            return False
                return True

            def bt(idx: int, used_q_mask: int) -> None:
                nonlocal found
                if found:
                    return
                if idx == len(p_cycs):
                    if check_leaf():
                        found = True
                    return
                pc = p_cycs[idx]
                ln = len(pc)
                b_anchor = beta[c_anchor] if idx > 0 else -1
                for qid, qc in q_by_len[ln]:
                    if (used_q_mask >> qid) & 1:
                        continue
                    nxt_mask = used_q_mask | (1 << qid)
                    for shift in range(ln):
                        ok_shift = True
                        for k in range(ln):
                            col_p = pc[k]
                            col_q = qc[(k + shift) % ln]
                            if csy[col_q] != csx[col_p]:
                                ok_shift = False
                                break
                            if idx > 0 and cdy[b_anchor][col_q] != cdx[c_anchor][col_p]:
                                ok_shift = False
                                break
                            beta[col_p] = col_q
                        if ok_shift:
                            bt(idx + 1, nxt_mask)
                            if found:
                                return

            bt(0, 0)
            if found:
                return True
    return False


def are_paratopic(A: list[list[int]], B: list[list[int]]) -> bool:
    """Exact 6-parastrophe (S_3 x S_n^3) paratopism test without heuristic fingerprint shortcuts."""
    if len(A) != len(B):
        return False
    prof_a = _iso_profile(A)
    for perm in ALL_S3_PERMS:
        B_p = apply_parastrophe(B, perm)
        if _are_isotopic_profiles(prof_a, _iso_profile(B_p)):
            return True
    return False


# ---------------------------------------------------------------------------
# Step 1: Verifier Positive + Negative Tamper Self-Tests
# ---------------------------------------------------------------------------
def step1_verifier_self_tests() -> dict[str, Any]:
    assert DRAT_CHECK_BIN.is_file(), f"Missing compiled DRAT checker: {DRAT_CHECK_BIN}"
    if HAS_PYSAT:
        cmd = [sys.executable, "-B", str(SELF_TEST_PY), "--json"]
        if not (ROOT / "baselines" / "unsat_2mols_n6.drat").is_file():
            cmd.insert(-1, "--init")
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=45)
        if proc.returncode != 0:
            raise RuntimeError(f"verifier/self_test.py failed: {proc.stderr or proc.stdout}")
        rep = json.loads(proc.stdout)
        assert rep.get("status") == "PASS"
        assert rep.get("positive_tests") == 8 and rep.get("negative_tests_rejected") == 4
        print(
            f"[Step 1/5] verifier/self_test.py PASS "
            f"({rep['positive_tests']} positive, {rep['negative_tests_rejected']} negative tamper checks rejected).",
            flush=True,
        )
        return {"mode": "full_self_test_py", "positive": 8, "negative": 4}

    # Stdlib-only fallback when python-sat is not installed
    pos_ok = 0
    neg_ok = 0
    v4 = run_verify_mols(DATA_DIR / "witnesses" / "p2_cals" / "calib_pos_3mols_n4_c2_sw0.json", check_aut=True)
    assert v4["valid"] and v4["conflicts"] == 0
    pos_ok += 1
    v10 = run_verify_mols(DATA_DIR / "inputs" / "orbit_4row_e3_00.json", check_aut=True)
    assert v10["valid"] and v10["conflicts"] == 0
    pos_ok += 1
    v7 = run_verify_mols(DATA_DIR / "inputs" / "n7_z7.json", check_aut=True)
    assert v7["valid"] and v7["aut_orders"] == [294, 294]
    pos_ok += 1

    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        # Positive + negative DRAT check on all eight 3-clauses over {1, 2, 3}
        cnf_p = tp / "unsat.cnf"
        drat_p = tp / "unsat.drat"
        bad_drat_p = tp / "bad.drat"
        cnf_lines = ["p cnf 3 8\n"]
        for s1 in (1, -1):
            for s2 in (2, -2):
                for s3 in (3, -3):
                    cnf_lines.append(f"{s1} {s2} {s3} 0\n")
        cnf_p.write_text("".join(cnf_lines), encoding="utf-8")
        drat_p.write_text("1 2 0\n1 -2 0\n1 0\n-1 2 0\n-1 -2 0\n-1 0\n0\n", encoding="utf-8")
        bad_drat_p.write_text("1 0\n0\n", encoding="utf-8")

        p_ok = subprocess.run([str(DRAT_CHECK_BIN), str(cnf_p), str(drat_p)], capture_output=True, text=True)
        assert p_ok.returncode == 0
        pos_ok += 1

        p_bad = subprocess.run([str(DRAT_CHECK_BIN), str(cnf_p), str(bad_drat_p)], capture_output=True, text=True)
        assert p_bad.returncode != 0
        neg_ok += 1

        # Tampered 2-MOLS(10)
        m10 = load_json(DATA_DIR / "inputs" / "orbit_4row_e3_00.json")
        m10["squares"][0][0][0], m10["squares"][0][0][1] = m10["squares"][0][0][1], m10["squares"][0][0][0]
        bm10 = tp / "bad_m10.json"
        save_json(bm10, m10)
        assert subprocess.run([sys.executable, "-B", str(VERIFY_MOLS_PY), str(bm10)], capture_output=True).returncode != 0
        neg_ok += 1

        # Tampered partial_oa
        boa = tp / "bad_oa.json"
        save_json(
            boa,
            {
                "kind": "partial_oa",
                "n": 4,
                "k_cols": 5,
                "rows": [[0, 0, 0, 0, 0], [0, 1, 1, 2, 3], [1, 0, 1, 3, 2], [2, 2, 0, 0, 1]],
                "claimed_m": 4,
            },
        )
        assert subprocess.run([sys.executable, "-B", str(VERIFY_MOLS_PY), str(boa)], capture_output=True).returncode != 0
        neg_ok += 1

        # Tampered common_transversals
        m4 = load_json(DATA_DIR / "witnesses" / "p2_cals" / "calib_pos_3mols_n4_c2_sw0.json")
        bct = tp / "bad_ct.json"
        save_json(
            bct,
            {
                "kind": "common_transversals",
                "n": 4,
                "pair": [m4["squares"][0], m4["squares"][1]],
                "transversals": [[0, 0, 2, 3]],
                "disjoint_indices": [0],
            },
        )
        assert subprocess.run([sys.executable, "-B", str(VERIFY_MOLS_PY), str(bct)], capture_output=True).returncode != 0
        neg_ok += 1

    print(
        f"[Step 1/5] Standalone verifier self-check PASS ({pos_ok} positive, {neg_ok} negative tamper checks rejected).",
        flush=True,
    )
    return {"mode": "standalone_stdlib", "positive": pos_ok, "negative": neg_ok}


# ---------------------------------------------------------------------------
# Pillar 2 Group/CNF Builders (Shared by Algebra Check & DRAT Prover)
# ---------------------------------------------------------------------------
def perm_comp(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a[b[i]] for i in range(len(a)))


def perm_inv(a: tuple[int, ...]) -> tuple[int, ...]:
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def perm_parity(p: tuple[int, ...]) -> int:
    seen = [False] * len(p)
    swaps = 0
    for i in range(len(p)):
        if not seen[i]:
            cur, cyc = i, 0
            while not seen[cur]:
                seen[cur] = True
                cur = p[cur]
                cyc += 1
            swaps += cyc - 1
    return swaps % 2


def perm_order(p: tuple[int, ...]) -> int:
    ident = tuple(range(len(p)))
    cur, k = p, 1
    while cur != ident:
        cur = perm_comp(cur, p)
        k += 1
    return k


def make_pi(n: int, sw: int) -> list[int]:
    pi = list(range(n))
    for i in range(sw):
        pi[2 * i], pi[2 * i + 1] = 2 * i + 1, 2 * i
    return pi


def make_q3(n: int, c3: int) -> list[int]:
    q = list(range(n))
    for i in range(c3):
        a, b, c = 3 * i, 3 * i + 1, 3 * i + 2
        q[a], q[b], q[c] = b, c, a
    return q


def _add_orbit_to_map(
    m: dict[tuple[int, int, int], int], orbit: list[tuple[int, int, int]], nxt: int
) -> int:
    pts = list(set(orbit))
    bad = any(
        (u[0] == v[0] and u[1] == v[1])
        or (u[0] == v[0] and u[2] == v[2])
        or (u[1] == v[1] and u[2] == v[2])
        for i, u in enumerate(pts)
        for v in pts[i + 1 :]
    )
    vid = 0 if bad else nxt
    for pt in pts:
        m[pt] = vid
    return nxt if bad else nxt + 1


def build_6b_formula(
    n: int,
    sw: int,
    c3: int,
    idem_set: set[int] | None = None,
    extra_units: list[tuple[str, int, int, int]] | None = None,
) -> dict[str, Any]:
    """Exact Type-6B orbit-compressed S_3 <= A_5 3-MOLS(n) CNF builder."""
    pi = make_pi(n, sw)
    q = make_q3(n, c3)
    x_map: dict[tuple[int, int, int], int] = {}
    nxt = 1
    for r in range(n):
        for c in range(n):
            for a in range(n):
                if (r, c, a) not in x_map:
                    orb = [
                        (r, c, a),
                        (c, a, r),
                        (a, r, c),
                        (pi[c], pi[r], pi[a]),
                        (pi[r], pi[a], pi[c]),
                        (pi[a], pi[c], pi[r]),
                    ]
                    nxt = _add_orbit_to_map(x_map, orb, nxt)

    y_map: dict[tuple[int, int, int], int] = {}
    for r in range(n):
        for c in range(n):
            for b in range(n):
                y_map[(r, c, b)] = nxt
                nxt += 1
    z_map = {(r, c, d): y_map[(pi[c], pi[r], d)] for r in range(n) for c in range(n) for d in range(n)}

    clauses: set[tuple[int, ...]] = set()
    cell_eo: set[tuple[int, ...]] = set()

    def add_cl(cl: list[int], is_cell: bool = False) -> None:
        seen: set[int] = set()
        out: list[int] = []
        for lit in cl:
            if -lit in seen:
                return
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        out.sort()
        t = tuple(out)
        clauses.add(t)
        if is_cell:
            cell_eo.add(t)

    def add_eo(raw: list[int], is_cell: bool = False) -> None:
        ls = [lit for lit in raw if lit > 0]
        add_cl(ls, is_cell)
        for i in range(len(ls)):
            for j in range(i + 1, len(ls)):
                if ls[i] != ls[j]:
                    add_cl([-ls[i], -ls[j]], is_cell)

    for m in (x_map, y_map):
        for r in range(n):
            for c in range(n):
                add_eo([m[(r, c, v)] for v in range(n)], True)
            for v in range(n):
                add_eo([m[(r, c, v)] for c in range(n)])
        for c in range(n):
            for v in range(n):
                add_eo([m[(r, c, v)] for r in range(n)])

    for r in range(n):
        for c in range(n):
            for a in range(n):
                xa = x_map[(r, c, a)]
                if not xa:
                    continue
                for b in range(n):
                    add_cl([-xa, -y_map[(r, c, b)], y_map[(c, a, q[b])]])

    w_maps: list[dict[tuple[int, int, int], int]] = []
    for m1, m2 in ((x_map, y_map), (y_map, z_map)):
        w = {(r, u, v): nxt + r * n * n + u * n + v for r in range(n) for u in range(n) for v in range(n)}
        nxt += n * n * n
        w_maps.append(w)
        for r in range(n):
            for u in range(n):
                add_eo([w[(r, u, v)] for v in range(n)])
            for v in range(n):
                add_eo([w[(r, u, v)] for u in range(n)])
        for u in range(n):
            for v in range(n):
                add_eo([w[(r, u, v)] for r in range(n)])
        for r in range(n):
            for c in range(n):
                for u in range(n):
                    l1 = m1[(r, c, u)]
                    if not l1:
                        continue
                    for v in range(n):
                        l2 = m2[(r, c, v)]
                        if l2:
                            add_cl([-l1, -l2, w[(r, u, v)]])

    if idem_set is not None:
        for r in range(n):
            xr = x_map[(r, r, r)]
            if r in idem_set:
                add_cl([] if xr == 0 else [xr])
                for b in range(3 * c3):
                    add_cl([-y_map[(r, r, b)]])
            elif xr:
                add_cl([-xr])

    for kind, r, c, v in extra_units or []:
        neg = kind.startswith("-")
        base_k = kind[1:] if neg else kind
        m = x_map if base_k == "x" else (y_map if base_k == "y" else z_map)
        lit = m[(r, c, v)]
        if neg:
            if lit > 0:
                add_cl([-lit])
        else:
            add_cl([] if lit == 0 else [lit])

    return {
        "n": n,
        "sw": sw,
        "c3": c3,
        "pi": pi,
        "q": q,
        "num_vars": nxt - 1,
        "clauses": [list(c) for c in sorted(clauses)],
        "cell_eo_clauses": [list(c) for c in sorted(cell_eo)],
        "x_map": x_map,
        "y_map": y_map,
        "z_map": z_map,
        "w_xy": w_maps[0],
        "w_yz": w_maps[1],
        "cell_maps": [("L0", x_map), ("L1", y_map)],
    }


def build_c2_formula(
    n: int,
    sw: int,
    extra_units: list[tuple[str, int, int, int]] | None = None,
) -> dict[str, Any]:
    """Exact Order-2 Parastrophe C_2 <= A_5 orbit-compressed 3-MOLS(n) CNF builder."""
    pi = make_pi(n, sw)
    x_map: dict[tuple[int, int, int], int] = {}
    nxt = 1
    for r in range(n):
        for c in range(n):
            for a in range(n):
                x_map[(r, c, a)] = nxt
                nxt += 1
    y_map = {(r, c, b): x_map[(c, r, b)] for r in range(n) for c in range(n) for b in range(n)}

    z_map: dict[tuple[int, int, int], int] = {}
    for r in range(n):
        for c in range(n):
            for d in range(n):
                if (r, c, d) not in z_map:
                    orb = [(r, c, d), (c, r, pi[d])]
                    nxt = _add_orbit_to_map(z_map, orb, nxt)

    clauses: set[tuple[int, ...]] = set()
    cell_eo: set[tuple[int, ...]] = set()

    def add_cl(cl: list[int], is_cell: bool = False) -> None:
        seen: set[int] = set()
        out: list[int] = []
        for lit in cl:
            if -lit in seen:
                return
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        out.sort()
        t = tuple(out)
        clauses.add(t)
        if is_cell:
            cell_eo.add(t)

    def add_eo(raw: list[int], is_cell: bool = False) -> None:
        ls = [lit for lit in raw if lit > 0]
        add_cl(ls, is_cell)
        for i in range(len(ls)):
            for j in range(i + 1, len(ls)):
                if ls[i] != ls[j]:
                    add_cl([-ls[i], -ls[j]], is_cell)

    for m in (x_map, z_map):
        for r in range(n):
            for c in range(n):
                add_eo([m[(r, c, v)] for v in range(n)], True)
            for v in range(n):
                add_eo([m[(r, c, v)] for c in range(n)])
        for c in range(n):
            for v in range(n):
                add_eo([m[(r, c, v)] for r in range(n)])

    for r in range(n):
        add_cl([x_map[(r, r, r)]])

    w_maps: list[dict[tuple[int, int, int], int]] = []
    for m1, m2 in ((x_map, y_map), (x_map, z_map)):
        w = {(r, u, v): nxt + r * n * n + u * n + v for r in range(n) for u in range(n) for v in range(n)}
        nxt += n * n * n
        w_maps.append(w)
        for r in range(n):
            for u in range(n):
                add_eo([w[(r, u, v)] for v in range(n)])
            for v in range(n):
                add_eo([w[(r, u, v)] for u in range(n)])
        for u in range(n):
            for v in range(n):
                add_eo([w[(r, u, v)] for r in range(n)])
        for r in range(n):
            for c in range(n):
                for u in range(n):
                    l1 = m1[(r, c, u)]
                    if not l1:
                        continue
                    for v in range(n):
                        l2 = m2[(r, c, v)]
                        if l2:
                            add_cl([-l1, -l2, w[(r, u, v)]])

    for kind, r, c, v in extra_units or []:
        neg = kind.startswith("-")
        base_k = kind[1:] if neg else kind
        m = x_map if base_k == "x" else (y_map if base_k == "y" else z_map)
        lit = m[(r, c, v)]
        if neg:
            if lit > 0:
                add_cl([-lit])
        else:
            add_cl([] if lit == 0 else [lit])

    return {
        "n": n,
        "sw": sw,
        "pi": pi,
        "num_vars": nxt - 1,
        "clauses": [list(c) for c in sorted(clauses)],
        "cell_eo_clauses": [list(c) for c in sorted(cell_eo)],
        "x_map": x_map,
        "y_map": y_map,
        "z_map": z_map,
        "w_xy": w_maps[0],
        "w_xz": w_maps[1],
        "cell_maps": [("L0", x_map), ("L2", z_map)],
    }


# ---------------------------------------------------------------------------
# Step 2: All Packaged Witnesses, Inputs, OA Symmetries & 6-Parastrophe Audit
# ---------------------------------------------------------------------------
def step2_verify_witnesses_and_novelty() -> dict[str, Any]:
    p1_sum = load_json(DATA_DIR / "summaries" / "p1_summary.json")
    p3_sum = load_json(DATA_DIR / "summaries" / "p3_summary.json")

    # 1. Verify all 15 input JSONs
    input_files = sorted((DATA_DIR / "inputs").glob("*.json"))
    assert len(input_files) == 15, f"Expected 15 input JSONs, found {len(input_files)}"
    orbit_inputs: dict[int, tuple[list[list[int]], list[list[int]]]] = {}
    for idx in range(10):
        ip = DATA_DIR / "inputs" / f"orbit_4row_e3_{idx:02d}.json"
        vm = run_verify_mols(ip, check_aut=True)
        assert vm["kind"] == "mols" and vm["n"] == 10 and vm["k"] == 2 and vm["conflicts"] == 0
        sq = load_json(ip)["squares"]
        orbit_inputs[idx] = (sq[0], sq[1])

    hub_specs = {
        "hub_2024": ("hub_2024_r05.json", 78, 2024),
        "hub_d80": ("hub_d80_r05.json", 80, 1840),
        "hub_c2": ("hub_c2_r05.json", 79, 1740),
    }
    hub_inputs: dict[str, tuple[list[list[int]], list[list[int]]]] = {}
    for hid, (fname, exp_d, exp_tv) in hub_specs.items():
        hp = DATA_DIR / "inputs" / fname
        vm = run_verify_mols(hp, check_aut=True)
        assert vm["distinct_pairs"] == [100, 100, exp_d] and vm["aut_orders"] == [1, 1, 1]
        sq = load_json(hp)["squares"]
        assert len(enumerate_transversals(sq[0], sq[1])) == exp_tv
        hub_inputs[hid] = (sq[0], sq[1])

    tz_path = DATA_DIR / "inputs" / "turned_z10_r04.json"
    tz_vm = run_verify_mols(tz_path, check_aut=True)
    tz_sq = load_json(tz_path)["squares"]
    tz_tvs = len(enumerate_transversals(tz_sq[0], tz_sq[1]))
    assert tz_vm["aut_orders"][0] == 8 and tz_tvs == 5504, (
        f"Turned-Z10 mismatch: aut={tz_vm['aut_orders']}, |T|={tz_tvs}"
    )

    n7_path = DATA_DIR / "inputs" / "n7_z7.json"
    n7_vm = run_verify_mols(n7_path, check_aut=True)
    n7_sq = load_json(n7_path)["squares"]
    assert n7_vm["aut_orders"] == [294, 294] and len(enumerate_transversals(n7_sq[0], n7_sq[1])) == 133

    # 2. Verify all 25 Pillar 1 witnesses
    p1_files = sorted((DATA_DIR / "witnesses" / "p1").glob("*.json"))
    assert len(p1_files) == 25, f"Expected 25 P1 witnesses, found {len(p1_files)}"
    p1_rows = {row["orbit_id"]: row for row in p1_sum["orbit_summary_table"]}
    for wp in p1_files:
        vm = run_verify_mols(wp, check_aut=True)
        wd = load_json(wp)
        S0, S1, S2 = wd["squares"]
        assert is_latin_square(S0, 10) and is_latin_square(S1, 10) and is_latin_square(S2, 10)
        d01, d02, d12 = pair_distinct(S0, S1), pair_distinct(S0, S2), pair_distinct(S1, S2)
        assert d01 == 100 and d02 == 100 and d12 == wd["d_bc"]
        assert vm["distinct_pairs"] == [100, 100, d12]

        stem = wp.stem  # aot_etl3_XX_{w7|tb_w1|ta_w1}
        parts = stem.split("_")
        idx = int(parts[2])
        tag = "_".join(parts[3:])
        A_in, B_in = orbit_inputs[idx]
        row = p1_rows[f"orbit_4row_e3_{idx:02d}"]
        if tag == "w7":
            assert wd["swap"] is False and wd["min_w"] == 7
            assert S0 == A_in and S1 == B_in and d12 == row["d_bc_opt_w7"]
        elif tag == "tb_w1":
            assert wd["swap"] is True and wd["min_w"] == 1
            assert S0 == B_in and S1 == A_in and d12 == row["d_bc_opt_tb_w1"]
        elif tag == "ta_w1":
            assert wd["swap"] is False and wd["min_w"] == 1
            assert S0 == A_in and S1 == B_in and d12 == row["ta_w1_d_bc_opt"]
        else:
            raise AssertionError(f"Unexpected P1 witness tag: {wp.name}")

    # 3. Verify all 6 Pillar 2 Positive Calibration 3-MOLS witnesses + 6B / C_2 OA symmetries
    p2_files = sorted((DATA_DIR / "witnesses" / "p2_cals").glob("*.json"))
    assert len(p2_files) == 6, f"Expected 6 P2 calibration witnesses, found {len(p2_files)}"
    cnt_6b, cnt_c2 = 0, 0
    for wp in p2_files:
        vm = run_verify_mols(wp, check_aut=True)
        wd = load_json(wp)
        n = wd["n"]
        L0, L1, L2 = wd["squares"]
        assert vm["kind"] == "mols" and vm["conflicts"] == 0
        assert pair_distinct(L0, L1) == n * n
        assert pair_distinct(L0, L2) == n * n
        assert pair_distinct(L1, L2) == n * n
        oa = {(r, c, L0[r][c], L1[r][c], L2[r][c]) for r in range(n) for c in range(n)}
        assert len(oa) == n * n

        if wd["type"] == "6B":
            cnt_6b += 1
            pi = make_pi(n, wd["sw"])
            q = make_q3(n, wd["c3"])
            q_inv = [0] * n
            for i, qv in enumerate(q):
                q_inv[qv] = i
            assert all((c, a, r, q[b], q_inv[d]) in oa for (r, c, a, b, d) in oa)
            assert all((pi[c], pi[r], pi[a], d, b) in oa for (r, c, a, b, d) in oa)
            assert all(L2[r][c] == L1[pi[c]][pi[r]] for r in range(n) for c in range(n))
            idems = [r for r in range(n) if L0[r][r] == r]
            assert idems == wd["idem"]
            fix_idems = [r for r in idems if pi[r] == r]
            assert len(fix_idems) >= 1
            for r0 in fix_idems:
                rho = L0[r0]
                assert all(pi[rho[pi[rho[c]]]] == c for c in range(n)), (
                    f"(pi o rho)^2 != id on row {r0} of {wp.name}"
                )
            for tag, r, c, v in wd.get("sb_units", []):
                if tag == "y":
                    assert L1[r][c] == v
        elif wd["type"] == "C2":
            cnt_c2 += 1
            pi = make_pi(n, wd["sw"])
            assert pi == wd["pi"]
            assert all(L0[r][r] == r for r in range(n))
            assert all(L1[r][c] == L0[c][r] for r in range(n) for c in range(n))
            assert all(L2[c][r] == pi[L2[r][c]] for r in range(n) for c in range(n))
            assert all((c, r, b, a, pi[d]) in oa for (r, c, a, b, d) in oa)
            diag_l2 = [L2[r][r] for r in range(n)]
            assert diag_l2 == wd["l2_diag"] and all(pi[v] == v for v in diag_l2)
        else:
            raise AssertionError(f"Unknown P2 witness type: {wd.get('type')}")
    assert cnt_6b == 3 and cnt_c2 == 3

    # 4. Verify all 10 Pillar 3 |Aut|=[1,1,1] witnesses + 6-parastrophe non-paratopy
    p3_files = sorted((DATA_DIR / "witnesses" / "p3").glob("*.json"))
    assert len(p3_files) == 10, f"Expected 10 P3 witnesses, found {len(p3_files)}"
    p3_by_name = {Path(w["file_rel"]).name: w for w in p3_sum["verified_witnesses"]}
    for wp in p3_files:
        vm = run_verify_mols(wp, check_aut=True)
        wd = load_json(wp)
        S0, S1, S2 = wd["squares"]
        d12 = pair_distinct(S1, S2)
        assert pair_distinct(S0, S1) == 100 and pair_distinct(S0, S2) == 100 and d12 == wd["d_bc"]
        assert vm["aut_orders"] == [1, 1, 1]
        srec = p3_by_name[wp.name]
        assert d12 == srec["d_bc"]
        assert len(enumerate_transversals(S0, S1)) == srec["n_tvs_sq0"]

        for hid, (A_hub, B_hub) in hub_inputs.items():
            if wp.name.startswith(hid + "_"):
                if wp.name.endswith("_tb_w1.json"):
                    assert wd["swap"] is True and S0 == B_hub and S1 == A_hub
                else:
                    assert wd["swap"] is False and S0 == A_hub and S1 == B_hub

    # Calibrate 6-parastrophe checker positively on all 6 parastrophes + isotopism of hub_2024
    h2024_a = hub_inputs["hub_2024"][0]
    alpha_t = [3, 0, 7, 1, 9, 2, 8, 4, 6, 5]
    beta_t = [5, 2, 9, 0, 4, 8, 1, 7, 3, 6]
    gamma_t = [6, 1, 8, 3, 0, 9, 4, 2, 7, 5]
    for perm in ALL_S3_PERMS:
        img = apply_isotopism(apply_parastrophe(h2024_a, perm), alpha_t, beta_t, gamma_t)
        assert are_paratopic(h2024_a, img) is True
    assert are_paratopic(hub_inputs["hub_2024"][0], hub_inputs["hub_d80"][0]) is False

    cand = load_json(DATA_DIR / "witnesses" / "p3" / "best_aot_aut1_candidate_r10.json")
    cand_a = cand["squares"][0]
    refs = {
        "hub_2024_r05": hub_inputs["hub_2024"][0],
        "hub_d80_r05": hub_inputs["hub_d80"][0],
        "hub_c2_r05": hub_inputs["hub_c2"][0],
        "turned_z10_r04": tz_sq[0],
    }
    for ref_name, ref_sq in refs.items():
        assert are_paratopic(cand_a, ref_sq) is False, (
            f"Candidate unexpectedly paratopic to {ref_name}!"
        )

    print(
        "[Step 2/5] Verified 41/41 witnesses + 15/15 inputs via verify_mols.py --check-aut, "
        "6B & C_2 OA invariances, and exact 6-parastrophe non-paratopy against 3 r05 hubs + Turned-Z10.",
        flush=True,
    )
    return {"inputs_verified": 15, "witnesses_verified": 41, "non_paratopy_refs_checked": 4}


# ---------------------------------------------------------------------------
# Step 3: Live Compiled C++ Exact Mate Branch-and-Bound Benchmarks
# ---------------------------------------------------------------------------
def _run_bnb_live(
    input_rel: str,
    min_w: int,
    swap: bool,
    expected_opt: int,
    init_lb: int = 0,
    time_limit: float = 30.0,
) -> dict[str, Any]:
    in_path = ROOT / input_rel
    with tempfile.TemporaryDirectory() as td:
        wit_p = Path(td) / "wit.json"
        cmd = [
            str(BNB_BIN),
            "--input",
            str(in_path),
            "--min-w",
            str(min_w),
            "--init-lb",
            str(init_lb),
            "--time-limit",
            f"{time_limit:.2f}",
            "--out-witness",
            str(wit_p),
        ]
        if swap:
            cmd.append("--swap")
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=int(time_limit) + 10)
        if proc.returncode != 0:
            raise RuntimeError(f"exact_mate_bnb failed on {input_rel}: {proc.stderr}")
        res = json.loads(proc.stdout)
        assert res["status"] == "PROVEN_OPTIMAL", f"Expected PROVEN_OPTIMAL on {input_rel}, got {res}"
        assert res["d_bc_opt"] == expected_opt, (
            f"{input_rel} (swap={swap}, min_w={min_w}): d_bc_opt={res['d_bc_opt']} != {expected_opt}"
        )
        wd = load_json(wit_p)
        n = wd["n"]
        S0, S1, S2 = wd["squares"]
        assert is_latin_square(S2, n)
        assert pair_distinct(S0, S1) == n * n
        assert pair_distinct(S0, S2) == n * n
        assert pair_distinct(S1, S2) == expected_opt
        return res


def step3_live_cpp_bnb() -> dict[str, Any]:
    assert BNB_BIN.is_file(), f"Missing compiled exact_mate_bnb binary: {BNB_BIN}"
    t0 = time.perf_counter()
    runs = 0

    # 1. n=7 Z_7 positive recovery (min_w=1 and min_w=6 -> 49)
    for mw in (1, 6):
        _run_bnb_live("data/inputs/n7_z7.json", min_w=mw, swap=False, expected_opt=49)
        runs += 1

    # 2. orbit_4row_e3_00..04: T(A) w>=7 -> [75, 75, 78, 80, 78], T(B) --swap w>=1 -> [59, 12, 10, 61, 57]
    ta_w7_targets = [75, 75, 78, 80, 78]
    tb_w1_targets = [59, 12, 10, 61, 57]
    for idx in range(5):
        rel = f"data/inputs/orbit_4row_e3_{idx:02d}.json"
        _run_bnb_live(rel, min_w=7, swap=False, expected_opt=ta_w7_targets[idx])
        _run_bnb_live(rel, min_w=1, swap=True, expected_opt=tb_w1_targets[idx])
        runs += 2

    # 3. hub_d80_r05 (T(A) w>=7 -> 80, T(A) w>=1 -> 80, T(B) --swap w>=1 -> 66)
    _run_bnb_live("data/inputs/hub_d80_r05.json", min_w=7, swap=False, expected_opt=80)
    _run_bnb_live("data/inputs/hub_d80_r05.json", min_w=1, swap=False, expected_opt=80)
    _run_bnb_live("data/inputs/hub_d80_r05.json", min_w=1, swap=True, expected_opt=66)
    runs += 3

    # 4. hub_2024_r05 (T(A) w>=7 -> 78, T(A) w>=1 -> 78)
    _run_bnb_live("data/inputs/hub_2024_r05.json", min_w=7, swap=False, expected_opt=78)
    _run_bnb_live("data/inputs/hub_2024_r05.json", min_w=1, swap=False, expected_opt=78)
    runs += 2

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"[Step 3/5] Live C++ exact_mate_bnb verified {runs}/{runs} PROVEN_OPTIMAL ceilings "
        f"(n7_z7=[49,49], orbits_00..04 T(A)=[75,75,78,80,78] & T(B)=[59,12,10,61,57], "
        f"hub_d80=[80,80,66], hub_2024=[78,78]) in {dt:.2f}s.",
        flush=True,
    )
    return {"bnb_runs": runs, "elapsed_sec": dt}


# ---------------------------------------------------------------------------
# Step 4: Live Pillar 2 Group Algebra, Involution Orbits & 40,320 Bijections
# ---------------------------------------------------------------------------
def _enumerate_involutions(m: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []
    cur = [-1] * m

    def bt(i: int) -> None:
        while i < m and cur[i] != -1:
            i += 1
        if i == m:
            res.append(tuple(cur))
            return
        cur[i] = i
        bt(i + 1)
        cur[i] = -1
        for j in range(i + 1, m):
            if cur[j] == -1:
                cur[i] = j
                cur[j] = i
                bt(i + 1)
                cur[i] = -1
                cur[j] = -1

    bt(0)
    return res


def _check_cnf_automorphism(
    clauses: list[list[int]], vmap: dict[int, int], cl_set: set[tuple[int, ...]] | None = None
) -> bool:
    if cl_set is None:
        cl_set = {tuple(c) for c in clauses}
    for c in clauses:
        mapped = tuple(sorted((vmap[lit] if lit > 0 else -vmap[-lit]) for lit in c))
        if mapped not in cl_set:
            return False
    return True


def step4_live_p2_algebra() -> dict[str, Any]:
    t0 = time.perf_counter()
    # 1. Exhaustive S_5 subgroup lattice & C_2 <= A_5 single conjugacy class
    elems = [tuple(p) for p in itertools.permutations(range(5))]
    idx_of = {p: i for i, p in enumerate(elems)}
    N = len(elems)
    mul = [[idx_of[perm_comp(elems[i], elems[j])] for j in range(N)] for i in range(N)]
    inv_idx = [idx_of[perm_inv(elems[i])] for i in range(N)]
    ident_i = idx_of[tuple(range(5))]

    cyc_gens: list[tuple[int, int]] = []
    seen_cyc: set[int] = set()
    for i in range(N):
        m, cur = 0, ident_i
        while not ((m >> cur) & 1):
            m |= 1 << cur
            cur = mul[cur][i]
        if m not in seen_cyc:
            seen_cyc.add(m)
            cyc_gens.append((m, i))

    def close_with_pair(base_mask: int, gen: int) -> int:
        m = base_mask
        if (m >> gen) & 1:
            return m
        items = [i for i in range(N) if (m >> i) & 1] + [gen]
        m |= 1 << gen
        q_bfs, qi = [gen], 0
        while qi < len(q_bfs):
            x = q_bfs[qi]
            qi += 1
            rx = mul[x]
            for y in list(items):
                for z in (rx[y], mul[y][x]):
                    if not ((m >> z) & 1):
                        m |= 1 << z
                        items.append(z)
                        q_bfs.append(z)
        return m

    all_mask = (1 << N) - 1
    sub_masks: set[int] = {1 << ident_i}
    bfs: deque[int] = deque([1 << ident_i])
    while bfs:
        hm = bfs.popleft()
        if hm == all_mask:
            continue
        for cm, gi in cyc_gens:
            if (hm & cm) == cm:
                continue
            km = all_mask if (hm | cm).bit_count() > 60 else close_with_pair(hm, gi)
            if km not in sub_masks:
                sub_masks.add(km)
                bfs.append(km)

    assert len(sub_masks) == 156
    even_mask = sum((1 << i) for i, p in enumerate(elems) if perm_parity(p) == 0)
    ord2_a5_elems = [i for i, p in enumerate(elems) if perm_parity(p) == 0 and perm_order(p) == 2]
    ord2_a5_subs = [m for m in sub_masks if m.bit_count() == 2 and (m & even_mask) == m]
    assert len(ord2_a5_elems) == 15 and len(ord2_a5_subs) == 15
    can_c2_i = idx_of[(1, 0, 3, 2, 4)]
    a5_elems = [i for i in range(N) if (even_mask >> i) & 1]
    conj_c2_in_a5 = {mul[mul[q][can_c2_i]][inv_idx[q]] for q in a5_elems}
    assert conj_c2_in_a5 == set(ord2_a5_elems)

    # 2. Centralizers C_{S_9}(pi), C_{S_10}(q), Stab_{C(q)}(0) & 2,620 involutions
    pi10 = tuple(make_pi(10, 4))
    pi9 = pi10[:9]
    q10 = tuple(make_q3(10, 3))

    c_pi9: list[tuple[int, ...]] = []
    for bp in itertools.permutations(range(4)):
        for flips in itertools.product((0, 1), repeat=4):
            p = [0] * 9
            for bi in range(4):
                t, f = bp[bi], flips[bi]
                p[2 * bi] = 2 * t + f
                p[2 * bi + 1] = 2 * t + (1 - f)
            p[8] = 8
            pt = tuple(p)
            assert perm_comp(pt, pi9) == perm_comp(pi9, pt)
            c_pi9.append(pt)
    assert len(set(c_pi9)) == 384
    c_pi9_set = set(c_pi9)
    c_pi9_inv = {g: perm_inv(g) for g in c_pi9}

    invs9 = _enumerate_involutions(9)
    assert len(invs9) == 2620
    invs8 = [t for t in invs9 if t[8] == 8]
    assert len(invs8) == 764

    seen_inv: set[tuple[int, ...]] = set()
    orbs_fix8: list[dict[str, Any]] = []
    orbs_move8_count = 0
    for tau in sorted(invs9):
        if tau in seen_inv:
            continue
        orb = {perm_comp(perm_comp(g, tau), c_pi9_inv[g]) for g in c_pi9}
        seen_inv.update(orb)
        rep = min(orb)
        rho = tuple(pi9[rep[c]] for c in range(9))
        pr = tuple(pi9[rho[c]] for c in range(9))
        assert pr == rep and perm_comp(pr, pr) == tuple(range(9))
        if rep[8] == 8:
            orbs_fix8.append(
                {
                    "tau": list(rep),
                    "rho": list(rho),
                    "orbit_size": len(orb),
                    "fixed_points_tau": [i for i in range(9) if rep[i] == i],
                    "tau8_fixed": True,
                }
            )
        else:
            orbs_move8_count += 1

    assert orbs_move8_count == 18 and len(orbs_fix8) == 20
    assert sum(o["orbit_size"] for o in orbs_fix8) == 764
    orbs_fix8.sort(key=lambda o: o["tau"])
    for idx, o in enumerate(orbs_fix8):
        o["orbit_id"] = f"orb{idx:02d}"

    ref_alg = load_json(DATA_DIR / "summaries" / "p2_algebra.json")
    assert orbs_fix8 == ref_alg["theorem_2a_6b_sw4_c3_3"]["canonical_orbits_tau8_fixed"]

    c_q10: list[tuple[int, ...]] = []
    for bp in itertools.permutations(range(3)):
        for sh in itertools.product(range(3), repeat=3):
            p = [0] * 10
            for bi in range(3):
                for j in range(3):
                    p[3 * bi + j] = 3 * bp[bi] + (j + sh[bi]) % 3
            p[9] = 9
            pt = tuple(p)
            assert perm_comp(pt, q10) == perm_comp(q10, pt)
            c_q10.append(pt)
    assert len(set(c_q10)) == 162
    stab_q0 = [h for h in c_q10 if h[0] == 0]
    assert len(stab_q0) == 18 and len(c_pi9) * len(stab_q0) == 6912
    stab_q0_set = set(stab_q0)

    # 3. Exhaustive 40,320 / 40,320 orb00 bijection cover (explicit witnesses + BFS cross-check)
    g_same_pair: dict[tuple[int, int], tuple[int, ...]] = {}
    g_diff_pair: dict[tuple[int, int], tuple[int, ...]] = {}
    for g in c_pi9:
        gi = c_pi9_inv[g]
        if (gi[0], gi[1]) not in g_same_pair:
            g_same_pair[(gi[0], gi[1])] = g
        if (gi[0], gi[2]) not in g_diff_pair:
            g_diff_pair[(gi[0], gi[2])] = g
    h_to_3: dict[int, tuple[int, ...]] = {}
    for h in stab_q0:
        for v in range(3, 9):
            if h[v] == 3 and v not in h_to_3:
                h_to_3[v] = h
    assert len(h_to_3) == 6

    cnt_a, cnt_b = 0, 0
    for f in itertools.permutations(range(1, 9)):
        c1, c2 = f.index(1), f.index(2)
        if pi9[c1] == c2:
            g = g_same_pair[(c1, c2)]
            gi = c_pi9_inv[g]
            h = h_to_3[f[gi[2]]]
            assert g in c_pi9_set and h in stab_q0_set
            fp = tuple(h[f[gi[c]]] for c in range(8))
            assert fp[:3] == (1, 2, 3)
            cnt_a += 1
        else:
            g = g_diff_pair[(c1, c2)]
            gi = c_pi9_inv[g]
            h = h_to_3[f[gi[1]]]
            assert g in c_pi9_set and h in stab_q0_set
            fp = tuple(h[f[gi[c]]] for c in range(8))
            assert fp[:3] == (1, 3, 2)
            cnt_b += 1
    assert cnt_a == 5760 and cnt_b == 34560 and cnt_a + cnt_b == 40320

    pi_gens = [
        (1, 0, 2, 3, 4, 5, 6, 7, 8),
        (2, 3, 0, 1, 4, 5, 6, 7, 8),
        (2, 3, 4, 5, 6, 7, 0, 1, 8),
    ]
    q0_gens = [
        (0, 1, 2, 4, 5, 3, 6, 7, 8, 9),
        (0, 1, 2, 6, 7, 8, 3, 4, 5, 9),
    ]

    def saturate_bijections(seeds: list[tuple[int, ...]]) -> set[tuple[int, ...]]:
        vis = set(seeds)
        dq = deque(seeds)
        pi_invs = [perm_inv(g) for g in pi_gens]
        while dq:
            cur = dq.popleft()
            for gi in pi_invs:
                nf = tuple(cur[gi[c]] for c in range(8))
                if nf not in vis:
                    vis.add(nf)
                    dq.append(nf)
            for h in q0_gens:
                nf = tuple(h[cur[c]] for c in range(8))
                if nf not in vis:
                    vis.add(nf)
                    dq.append(nf)
        return vis

    orb_a_set = saturate_bijections([(1, 2, 3) + tail for tail in itertools.permutations((4, 5, 6, 7, 8))])
    orb_b_set = saturate_bijections([(1, 3, 2) + tail for tail in itertools.permutations((4, 5, 6, 7, 8))])
    assert len(orb_a_set) == 5760 and len(orb_b_set) == 34560
    assert orb_a_set.isdisjoint(orb_b_set) and len(orb_a_set | orb_b_set) == 40320

    # 4. Syntactic CNF gauge automorphisms on 6b_sw4_c3_3 and C_2 <= A_5
    f_idem9 = build_6b_formula(10, 4, 3, idem_set={9})
    idem9_cl_set = {tuple(c) for c in f_idem9["clauses"]}
    for c in range(9):
        for a in range(9):
            assert f_idem9["x_map"][(9, c, a)] == f_idem9["x_map"][(9, pi10[a], pi10[c])]

    def verify_6b_gauge(fobj: dict[str, Any], cl_set: set[tuple[int, ...]], g10: tuple[int, ...], h10: tuple[int, ...]) -> None:
        vmap: dict[int, int] = {}
        xm, ym, wxy, wyz = fobj["x_map"], fobj["y_map"], fobj["w_xy"], fobj["w_yz"]
        for r in range(10):
            for c in range(10):
                for a in range(10):
                    v1, v2 = xm[(r, c, a)], xm[(g10[r], g10[c], g10[a])]
                    assert (v1 == 0) == (v2 == 0)
                    if v1 > 0:
                        vmap[v1] = v2
                for b in range(10):
                    vmap[ym[(r, c, b)]] = ym[(g10[r], g10[c], h10[b])]
        for r in range(10):
            for u in range(10):
                for v in range(10):
                    vmap[wxy[(r, u, v)]] = wxy[(g10[r], g10[u], h10[v])]
                    vmap[wyz[(r, u, v)]] = wyz[(g10[r], h10[u], h10[v])]
        assert len(vmap) == fobj["num_vars"] == len(set(vmap.values()))
        assert _check_cnf_automorphism(fobj["clauses"], vmap, cl_set)

    id10 = tuple(range(10))
    for g9 in pi_gens:
        verify_6b_gauge(f_idem9, idem9_cl_set, g9 + (9,), id10)
    for h10 in [
        (1, 2, 0, 3, 4, 5, 6, 7, 8, 9),
        (3, 4, 5, 0, 1, 2, 6, 7, 8, 9),
    ]:
        verify_6b_gauge(f_idem9, idem9_cl_set, id10, h10)

    fc2_sw4 = build_c2_formula(10, 4)
    c2_cl_set = {tuple(c) for c in fc2_sw4["clauses"]}
    for sig in [(1, 0, 2, 3, 4, 5, 6, 7, 8, 9), (1, 2, 3, 4, 5, 6, 7, 8, 9, 0)]:
        vmap_c2: dict[int, int] = {}
        xm, zm, wxy, wxz = fc2_sw4["x_map"], fc2_sw4["z_map"], fc2_sw4["w_xy"], fc2_sw4["w_xz"]
        for r in range(10):
            for c in range(10):
                for a in range(10):
                    vmap_c2[xm[(r, c, a)]] = xm[(sig[r], sig[c], sig[a])]
                for d in range(10):
                    v1, v2 = zm[(r, c, d)], zm[(sig[r], sig[c], d)]
                    assert (v1 == 0) == (v2 == 0)
                    if v1 > 0:
                        vmap_c2[v1] = v2
        for r in range(10):
            for u in range(10):
                for v in range(10):
                    vmap_c2[wxy[(r, u, v)]] = wxy[(sig[r], sig[u], sig[v])]
                    vmap_c2[wxz[(r, u, v)]] = wxz[(sig[r], sig[u], v)]
        assert _check_cnf_automorphism(fc2_sw4["clauses"], vmap_c2, c2_cl_set)

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"[Step 4/5] Pillar 2 exact algebra certified: |Sub(S_5)|=156, 15 order-2 in A_5 (1 class), "
        f"|C_S9(pi)|=384, |C_S10(q)|=162, |Stab(0)|=18, 2620 involutions -> 38 orbits (18+20/764), "
        f"40320/40320 orb00 cover (5760+34560 under 6912) & CNF gauges ({dt:.2f}s).",
        flush=True,
    )
    return {"orbits_fix8": orbs_fix8, "pi10": list(pi10), "elapsed_sec": dt}


# ---------------------------------------------------------------------------
# Step 5: Canonical Totalizer & P2 Deletion-Free DRAT Regeneration
# ---------------------------------------------------------------------------
def build_canonical_totalizer_cnf(
    A: list[list[int]], B: list[list[int]], w_min: int, D_target: int
) -> dict[str, Any]:
    n = len(A)
    nn = n * n
    max_miss = n - w_min
    scored = sorted(
        (item for item in enumerate_transversals(A, B) if item[0] >= w_min),
        key=lambda item: (-item[0], item[1]),
    )
    m = len(scored)
    cell_lits: list[list[int]] = [[] for _ in range(nn)]
    for iv, (_, tv) in enumerate(scored, 1):
        for r, c in enumerate(tv):
            cell_lits[r * n + c].append(iv)

    vpool = IDPool(start_from=m + 1)
    clauses: list[list[int]] = []
    for p in range(nn):
        lp = cell_lits[p]
        clauses.append(list(lp))
        if len(lp) <= 10:
            for i in range(len(lp)):
                for j in range(i + 1, len(lp)):
                    clauses.append([-lp[i], -lp[j]])
        else:
            clauses.extend(CardEnc.atmost(lits=lp, bound=1, vpool=vpool, encoding=EncType.ladder).clauses)

    miss: dict[tuple[int, int], int] = {}
    miss_lits: list[int] = []
    for c in range(n):
        for k in range(1, max_miss + 1):
            mv = vpool.id(("miss", c, k))
            miss[(c, k)] = mv
            miss_lits.append(mv)

    for c in range(n):
        for k in range(2, max_miss + 1):
            clauses.append([-miss[(c, k)], miss[(c, k - 1)]])
        for iv in cell_lits[c]:
            w_iv = scored[iv - 1][0]
            if w_iv < n:
                clauses.append([-iv, miss[(c, n - w_iv)]])

    K = nn - D_target
    if K < 0:
        clauses.append([])
    elif K < len(miss_lits):
        clauses.extend(CardEnc.atmost(lits=miss_lits, bound=K, vpool=vpool, encoding=EncType.totalizer).clauses)

    nvars = max([vpool.top, m] + [abs(lit) for cl in clauses for lit in cl])
    return {"n": n, "m": m, "K": K, "nvars": nvars, "clauses": clauses, "scored": scored}


def _extract_mate_from_model(
    n: int, scored: list[tuple[int, tuple[int, ...]]], model: list[int]
) -> list[list[int]]:
    m = len(scored)
    pos = [lit for lit in model if 0 < lit <= m]
    assert len(pos) == n
    chosen = sorted(scored[iv - 1][1] for iv in pos)
    C = [[-1] * n for _ in range(n)]
    for sym, tv in enumerate(chosen):
        for r, c in enumerate(tv):
            assert C[r][c] == -1
            C[r][c] = sym
    return C


def _format_dimacs_bytes(nvars: int, clauses: list[list[int]]) -> bytes:
    header = f"p cnf {nvars} {len(clauses)}\n"
    body = "".join(" ".join(map(str, cl)) + " 0\n" for cl in clauses)
    return (header + body).encode("ascii")


def _drat_has_deletions(drat_bytes: bytes) -> bool:
    for raw in drat_bytes.splitlines():
        s = raw.strip()
        if s == b"d" or s.startswith(b"d "):
            return True
    return False


def _trim_drat_rup(cnf_bytes: bytes, proof_lines: list[str]) -> bytes:
    assert FAST_TRIM_BIN.is_file(), f"Missing compiled fast_drat_trim: {FAST_TRIM_BIN}"
    lines = [ln.strip() for ln in proof_lines if ln.strip()]
    if not lines or lines[-1] != "0":
        lines.append("0")
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        rcnf, rdrat, odrat = tp / "in.cnf", tp / "in.drat", tp / "out.drat"
        rcnf.write_bytes(cnf_bytes)
        rdrat.write_bytes(("\n".join(lines) + "\n").encode("ascii"))
        proc = subprocess.run(
            [str(FAST_TRIM_BIN), str(rcnf), str(rdrat), str(odrat)],
            cwd=td,
            capture_output=True,
            timeout=60,
        )
        if proc.returncode != 0 or not odrat.is_file():
            return b""
        out = odrat.read_bytes()
        if _drat_has_deletions(out):
            return b""
        return out


def _cold_verify_unsat(cnf_path: Path, drat_path: Path) -> dict[str, Any]:
    for slv in ("g42", "kissat404", "cadical195"):
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(VERIFY_UNSAT_PY),
                str(cnf_path),
                "--drat",
                str(drat_path),
                "--cold-solver",
                slv,
                "--timeout",
                "60",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=70,
        )
        if proc.returncode == 0:
            res = json.loads(proc.stdout)
            if (
                res.get("valid") is True
                and res.get("drat_checked") is True
                and res.get("cold_replay", {}).get("unsat_confirmed") is True
            ):
                return {"solver": slv, "report": res}
    raise RuntimeError(f"Cold verification failed on {cnf_path.name}")


def _prove_and_cold_verify_clauses(
    stem: str,
    nvars: int,
    clauses: list[list[int]],
    out_dir: Path,
    conf_budget: int | None = None,
) -> dict[str, Any] | None:
    cnf_bytes = _format_dimacs_bytes(nvars, clauses)
    assert len(cnf_bytes) <= MAX_CNF_BYTES, f"CNF {stem} exceeds {MAX_CNF_BYTES} B"

    trimmed = b""
    if [] in clauses:
        trimmed = b"0\n"
    else:
        for mode in ("default", "plain", "g42"):
            proof: list[str] | None = None
            if mode in ("default", "plain"):
                with Cadical195(with_proof=True) as s:
                    if mode == "plain" and hasattr(s, "configure"):
                        s.configure("plain")
                    s.append_formula(clauses)
                    if conf_budget is not None:
                        s.conf_budget(conf_budget)
                        r = s.solve_limited()
                        if r is None:
                            return None
                        assert r is False, f"{stem} unexpectedly SAT!"
                    else:
                        assert s.solve() is False, f"{stem} unexpectedly SAT!"
                    proof = s.get_proof() or []
            else:
                with Glucose42(with_proof=True) as g:
                    g.append_formula(clauses)
                    if conf_budget is not None:
                        g.conf_budget(conf_budget)
                        r = g.solve_limited()
                        if r is None:
                            return None
                        assert r is False, f"{stem} unexpectedly SAT!"
                    else:
                        assert g.solve() is False, f"{stem} unexpectedly SAT!"
                    proof = [ln for ln in (g.get_proof() or []) if not ln.lstrip().startswith("d ")]

            if proof is not None:
                cand = _trim_drat_rup(cnf_bytes, proof)
                if cand and len(cand) <= MAX_DRAT_BYTES:
                    trimmed = cand
                    break

    if not trimmed or len(trimmed) > MAX_DRAT_BYTES:
        return None

    assert not _drat_has_deletions(trimmed), f"Deletion line found in {stem}.drat!"
    last_nonempty = [ln.strip() for ln in trimmed.splitlines() if ln.strip()][-1]
    assert last_nonempty == b"0", f"Missing terminal empty clause in {stem}.drat!"

    out_dir.mkdir(parents=True, exist_ok=True)
    cnf_p = out_dir / f"{stem}.cnf"
    drat_p = out_dir / f"{stem}.drat"
    cnf_p.write_bytes(cnf_bytes)
    drat_p.write_bytes(trimmed)
    cv = _cold_verify_unsat(cnf_p, drat_p)
    gc.collect()
    return {
        "stem": stem,
        "cnf_path": cnf_p,
        "drat_path": drat_p,
        "cnf_bytes": len(cnf_bytes),
        "drat_bytes": len(trimmed),
        "cold_solver": cv["solver"],
    }


def _build_all_p2_cases(orbs_fix8: list[dict[str, Any]], pi10: list[int]) -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = [
        {"case_id": "lemma_6b_sw4_no_swap_idem", "group": "6B", "sw": 4, "c3": 3, "idem": None, "extra": [("x", 0, 0, 0)]},
        {"case_id": "lemma_6b_sw4_no_two_fix_idem", "group": "6B", "sw": 4, "c3": 3, "idem": None, "extra": [("x", 8, 8, 8), ("x", 9, 9, 9)]},
        {"case_id": "lemma_6b_sw4_no_zero_idem", "group": "6B", "sw": 4, "c3": 3, "idem": None, "extra": [("-x", r, r, r) for r in range(10)]},
        {"case_id": "lemma_6b_sw4_tau8_fixed", "group": "6B", "sw": 4, "c3": 3, "idem": {9}, "extra": [("-x", 9, 8, 8)]},
    ]
    tau0 = orbs_fix8[0]["tau"]
    base_orb00_x = [("x", 9, c, pi10[tau0[c]]) for c in range(9)]
    cases.append(
        {
            "case_id": "6b_sw4_c3_3_orb00_a",
            "group": "6B",
            "sw": 4,
            "c3": 3,
            "idem": {9},
            "extra": base_orb00_x + [("y", 9, 8, 0), ("y", 9, 0, 1), ("y", 9, 1, 2), ("y", 9, 2, 3)],
        }
    )
    cases.append(
        {
            "case_id": "6b_sw4_c3_3_orb00_b",
            "group": "6B",
            "sw": 4,
            "c3": 3,
            "idem": {9},
            "extra": base_orb00_x + [("y", 9, 8, 0), ("y", 9, 0, 1), ("y", 9, 1, 3), ("y", 9, 2, 2)],
        }
    )
    for o in orbs_fix8[1:]:
        tau = o["tau"]
        cases.append(
            {
                "case_id": f"6b_sw4_c3_3_{o['orbit_id']}",
                "group": "6B",
                "sw": 4,
                "c3": 3,
                "idem": {9},
                "extra": [("x", 9, c, pi10[tau[c]]) for c in range(9)] + [("y", 9, 8, 0)],
            }
        )
    cases.append({"case_id": "c2_n10_sw5", "group": "C2", "sw": 5, "extra": []})
    for sw in range(5):
        cases.append(
            {
                "case_id": f"c2_n10_no_m8_sw{sw}",
                "group": "C2",
                "sw": sw,
                "extra": [("z", r, r, 9) for r in range(8)] + [("-z", 8, 8, 9), ("-z", 9, 9, 9)],
            }
        )
    return cases


def _choose_p2_cell_split(
    fobj: dict[str, Any], clauses: list[list[int]]
) -> tuple[tuple[int, int, int], list[int], list[int]]:
    n = fobj["n"]
    best: tuple[tuple[int, float], tuple[int, int, int], list[int]] | None = None
    with Cadical195(bootstrap_with=clauses) as s:
        for si, (_, m) in enumerate(fobj["cell_maps"]):
            for r in range(n):
                for c in range(n):
                    seen: set[int] = set()
                    dom: list[tuple[int, int]] = []
                    for v in range(n):
                        lit = m[(r, c, v)]
                        if lit <= 0 or lit in seen:
                            continue
                        seen.add(lit)
                        ok, props = s.propagate(assumptions=[lit])
                        if ok:
                            dom.append((len(props), lit))
                    if len(dom) >= 2:
                        avg = sum(p for p, _ in dom) / len(dom)
                        key = (len(dom), -avg)
                        if best is None or key < best[0]:
                            best = (key, (si, r, c), [lit for _, lit in sorted(dom, reverse=True)])
    if best is None:
        raise RuntimeError("No splittable cell with >= 2 surviving literals")
    _, cell, dom_sorted = best
    return cell, dom_sorted[0::2], dom_sorted[1::2]


def _prove_p2_case_tree(
    case_id: str,
    fobj: dict[str, Any],
    cur_clauses: list[list[int]],
    out_dir: Path,
    bits: str = "",
    depth: int = 0,
    max_depth: int = 8,
    cad_budget: int = 60000,
) -> list[dict[str, Any]]:
    stem = case_id if not bits else f"{case_id}_b{bits}"
    budget = cad_budget if depth < max_depth else None
    res = _prove_and_cold_verify_clauses(stem, fobj["num_vars"], cur_clauses, out_dir, conf_budget=budget)
    if res is not None:
        res["bits"] = bits
        res["depth"] = depth
        print(
            f"  [P2 DRAT] {stem}: cnf={res['cnf_bytes']}B drat={res['drat_bytes']}B ({res['cold_solver']})",
            flush=True,
        )
        return [res]
    if depth >= max_depth:
        raise RuntimeError(f"Exceeded max_depth={max_depth} on {stem}")
    cell, part_a, part_b = _choose_p2_cell_split(fobj, cur_clauses)
    print(f"  [P2 SPLIT] {stem} at cell={cell} (|A|={len(part_a)}, |B|={len(part_b)})", flush=True)
    lv0 = _prove_p2_case_tree(
        case_id, fobj, cur_clauses + [[-v] for v in part_b], out_dir, bits + "0", depth + 1, max_depth, cad_budget
    )
    lv1 = _prove_p2_case_tree(
        case_id, fobj, cur_clauses + [[-v] for v in part_a], out_dir, bits + "1", depth + 1, max_depth, cad_budget
    )
    return lv0 + lv1


def _verify_p2_split_tree_integrity(
    fobj: dict[str, Any], base_clauses: list[list[int]], leaves: list[dict[str, Any]]
) -> None:
    bs = sorted(str(lf["bits"]) for lf in leaves)
    for i in range(len(bs) - 1):
        assert not bs[i + 1].startswith(bs[i]), f"Non-prefix-free leaves: {bs}"
    mass = sum(Fraction(1, 2 ** int(lf["depth"])) for lf in leaves)
    assert mass == 1, f"Dyadic mass {mass} != 1"
    if len(leaves) == 1:
        return
    base_set = {tuple(c) for c in base_clauses}
    leaf_extra: list[list[int]] = []
    all_split: set[int] = set()
    for lf in leaves:
        lcls: list[list[int]] = []
        for raw in Path(lf["cnf_path"]).read_text(encoding="utf-8").splitlines():
            s = raw.strip()
            if s and not s.startswith(("c", "p")):
                lcls.append([int(t) for t in s.split() if t != "0"])
        diff = sorted({-c[0] for c in lcls if tuple(c) not in base_set and len(c) == 1 and c[0] < 0})
        assert diff
        leaf_extra.append(diff)
        all_split.update(diff)
    split_eo = [c for c in fobj["cell_eo_clauses"] if any(abs(lit) in all_split for lit in c)]
    touched = {abs(lit) for c in split_eo for lit in c}
    up_false: list[list[int]] = []
    with Cadical195(bootstrap_with=base_clauses) as s_up:
        for v in sorted(touched - all_split):
            ok, _ = s_up.propagate(assumptions=[v])
            if not ok:
                up_false.append([-v])
    with Cadical195(bootstrap_with=split_eo + up_false) as s_sat:
        assert s_sat.solve() is True
    with Cadical195(bootstrap_with=split_eo + up_false + leaf_extra) as s_amo:
        assert s_amo.solve() is False


def step5_sat_and_drat(mode: str, orbs_fix8: list[dict[str, Any]], pi10: list[int]) -> dict[str, Any]:
    if not HAS_PYSAT:
        if mode == "full-drat":
            raise RuntimeError("--mode full-drat requires python-sat (pip install python-sat).")
        print("[Step 5/5] python-sat (pysat) not installed; skipping live SAT/DRAT proof regeneration.", flush=True)
        return {"skipped": True, "drat_verified": 0, "sat_recoveries": 0}

    t0 = time.perf_counter()
    p1_out = BUILD_DIR / "proofs" / "p1"
    p2_out = BUILD_DIR / "proofs" / "p2"
    sat_recoveries = 0
    drat_verified = 0

    # 1. n=7 Z_7 Totalizer d_BC >= 49 SAT Positive Recovery
    n7_sq = load_json(DATA_DIR / "inputs" / "n7_z7.json")["squares"]
    cnf7 = build_canonical_totalizer_cnf(n7_sq[0], n7_sq[1], w_min=6, D_target=49)
    with Cadical195(bootstrap_with=cnf7["clauses"]) as s7:
        assert s7.solve() is True, "n=7 Z_7 Totalizer d_BC >= 49 failed SAT!"
        m7 = s7.get_model() or []
        m7_set = set(m7)
        assert all(any(lit in m7_set for lit in cl) for cl in cnf7["clauses"])
        C7 = _extract_mate_from_model(7, cnf7["scored"], m7)
    with tempfile.TemporaryDirectory() as td:
        p7 = Path(td) / "n7_tot_sat.json"
        save_json(p7, {"kind": "mols", "n": 7, "k": 3, "squares": [n7_sq[0], n7_sq[1], C7]})
        vm7 = run_verify_mols(p7, check_aut=True)
        assert vm7["valid"] and vm7["conflicts"] == 0
    sat_recoveries += 1

    # 2. Negative UNSAT calibrations (n=4 C_2 sw=1 and n=4 6B sw=1 c3=1)
    for stem, fobj in [
        ("calib_neg_3mols_n4_c2_sw1", build_c2_formula(4, 1)),
        ("calib_neg_3mols_n4_6b_sw1_c3_1", build_6b_formula(4, 1, 1)),
    ]:
        rec = _prove_and_cold_verify_clauses(stem, fobj["num_vars"], fobj["clauses"], p2_out)
        assert rec is not None, f"Failed to prove negative calibration {stem}"
        drat_verified += 1

    # 3. Pillar 2 UNSAT DRAT leaves (11 representative in core; all 39 leaves across 31 cases in full-drat)
    all_p2_cases = _build_all_p2_cases(orbs_fix8, pi10)
    core_p2_ids = {
        "c2_n10_sw5",
        *(f"c2_n10_no_m8_sw{sw}" for sw in range(5)),
        "lemma_6b_sw4_no_swap_idem",
        "lemma_6b_sw4_no_two_fix_idem",
        "lemma_6b_sw4_no_zero_idem",
        "lemma_6b_sw4_tau8_fixed",
        "6b_sw4_c3_3_orb00_a",
    }
    selected_p2 = all_p2_cases if mode == "full-drat" else [c for c in all_p2_cases if c["case_id"] in core_p2_ids]
    p2_leaves_total = 0
    for tc in selected_p2:
        if tc["group"] == "6B":
            fobj = build_6b_formula(10, tc["sw"], tc["c3"], tc["idem"], tc["extra"])
        else:
            fobj = build_c2_formula(10, tc["sw"], tc["extra"])
        if mode == "core":
            rec = _prove_and_cold_verify_clauses(tc["case_id"], fobj["num_vars"], fobj["clauses"], p2_out)
            assert rec is not None, f"Failed to prove {tc['case_id']}"
            p2_leaves_total += 1
            drat_verified += 1
        else:
            leaves = _prove_p2_case_tree(tc["case_id"], fobj, fobj["clauses"], p2_out)
            _verify_p2_split_tree_integrity(fobj, fobj["clauses"], leaves)
            p2_leaves_total += len(leaves)
            drat_verified += len(leaves)

    if mode == "full-drat":
        assert len(selected_p2) == 31 and p2_leaves_total == 39, (
            f"Expected 31 P2 cases / 39 leaves, got {len(selected_p2)} / {p2_leaves_total}"
        )

    # 4. In --mode full-drat: all 5 Pillar 1 Totalizer SAT recoveries + 5 Totalizer UNSAT DRATs
    p1_drat_verified = 0
    if mode == "full-drat":
        p1_targets = [
            (0, 75, 83, 82),
            (1, 75, 83, 82),
            (2, 78, 85, 84),
            (3, 80, 84, 83),
            (4, 78, 84, 83),
        ]
        for idx, opt_w7, d_unsat, u_drat in p1_targets:
            assert d_unsat - 1 == u_drat
            sq = load_json(DATA_DIR / "inputs" / f"orbit_4row_e3_{idx:02d}.json")["squares"]
            A, B = sq[0], sq[1]

            # Positive SAT recovery at D_target = opt_w7
            cnf_sat = build_canonical_totalizer_cnf(A, B, w_min=7, D_target=opt_w7)
            with Cadical195(bootstrap_with=cnf_sat["clauses"]) as s_pos:
                s_pos.conf_budget(35000)
                sat = s_pos.solve_limited()
                if sat is None:
                    w7_wit = load_json(DATA_DIR / "witnesses" / "p1" / f"aot_etl3_{idx:02d}_w7.json")
                    C_w7 = w7_wit["squares"][2]
                    wit_tvs = {
                        tuple(next(c for c in range(10) if C_w7[r][c] == sym) for r in range(10))
                        for sym in range(10)
                    }
                    s_pos.set_phases([iv if tv in wit_tvs else -iv for iv, (_, tv) in enumerate(cnf_sat["scored"], 1)])
                    sat = s_pos.solve()
                assert sat is True, f"P1 Totalizer SAT recovery failed on orbit {idx:02d} at D={opt_w7}"
                mod = s_pos.get_model() or []
                mset = set(mod)
                assert all(any(lit in mset for lit in cl) for cl in cnf_sat["clauses"])
                C_rec = _extract_mate_from_model(10, cnf_sat["scored"], mod)
            with tempfile.TemporaryDirectory() as td:
                pw = Path(td) / "p1_sat.json"
                save_json(
                    pw,
                    {
                        "kind": "aot",
                        "n": 10,
                        "k": 3,
                        "claimed_distinct_pairs": [100, 100, opt_w7],
                        "squares": [A, B, C_rec],
                    },
                )
                assert run_verify_mols(pw, check_aut=True)["valid"]
            sat_recoveries += 1

            # Cold-verified deletion-free UNSAT DRAT at D_target = d_unsat (certifying d_BC <= u_drat)
            cnf_ub = build_canonical_totalizer_cnf(A, B, w_min=7, D_target=d_unsat)
            stem = f"unsat_etl3_{idx:02d}_w7_d{d_unsat}_root"
            rec = _prove_and_cold_verify_clauses(stem, cnf_ub["nvars"], cnf_ub["clauses"], p1_out)
            assert rec is not None, f"Failed to regenerate P1 Totalizer DRAT {stem}"
            print(
                f"  [P1 DRAT] orbit_4row_e3_{idx:02d}: certified d_BC <= {u_drat} "
                f"(D_unsat={d_unsat}, drat={rec['drat_bytes']}B, {rec['cold_solver']})",
                flush=True,
            )
            p1_drat_verified += 1
            drat_verified += 1
        assert p1_drat_verified == 5

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"[Step 5/5] Live SAT/DRAT regeneration PASS ({mode}): "
        f"{drat_verified} deletion-free DRAT proofs cold-verified (P2={p2_leaves_total}+2 neg_cals, P1={p1_drat_verified}), "
        f"{sat_recoveries} Totalizer SAT positive recovery/recoveries ({dt:.2f}s).",
        flush=True,
    )
    return {
        "skipped": False,
        "drat_verified": drat_verified,
        "p2_main_leaves": p2_leaves_total,
        "p1_totalizer_leaves": p1_drat_verified,
        "sat_recoveries": sat_recoveries,
        "elapsed_sec": dt,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify witnesses, exact B&B bounds, group algebra, and DRAT proofs for 3-MOLS(10) obstructions."
    )
    parser.add_argument("--mode", choices=["core", "full-drat"], default="core")
    args = parser.parse_args()

    t_all = time.perf_counter()
    print(f"=== 3-MOLS(10) Computational Obstructions Verification (--mode {args.mode}) ===", flush=True)
    s1 = step1_verifier_self_tests()
    s2 = step2_verify_witnesses_and_novelty()
    s3 = step3_live_cpp_bnb()
    s4 = step4_live_p2_algebra()
    s5 = step5_sat_and_drat(args.mode, s4["orbits_fix8"], s4["pi10"])
    total_sec = round(time.perf_counter() - t_all, 3)

    print(
        f"=== ALL VERIFICATION CHECKS PASSED (--mode {args.mode}, {total_sec:.2f}s): "
        f"self_test={s1['positive']}+{s1['negative']}neg, "
        f"witnesses={s2['witnesses_verified']} (+{s2['inputs_verified']} inputs), "
        f"live_bnb={s3['bnb_runs']}, "
        f"orb00_cover=40320/40320, "
        f"drat_cold_verified={s5['drat_verified']}, "
        f"sat_recoveries={s5['sat_recoveries']} ===",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
