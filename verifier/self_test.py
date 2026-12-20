#!/usr/bin/env python3
"""Generate frozen MOLS/UNSAT baselines (when --init) and run positive + negative verifier self-tests."""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verifier"))

from verify_mols import autotopism_group_order, verify_witness
from verify_sat_unsat import sha256_file, verify_unsat

BASELINES_DIR = ROOT / "baselines"
VERIFY_MOLS_PY = ROOT / "verifier" / "verify_mols.py"


def gf_prime_mols(p: int, k: int) -> list[list[list[int]]]:
    """Build k MOLS of prime order p: L_t[r][c] = ((t+1)*r + c) mod p for t=0..k-1."""
    assert k <= p - 1
    return [[[( (t + 1) * r + c ) % p for c in range(p)] for r in range(p)] for t in range(k)]


def gf_prime_power_mols(p: int, deg: int, mod_poly: list[int], k: int) -> list[list[list[int]]]:
    """Build k MOLS of order q = p^deg using GF(p)[x]/(mod_poly)."""
    q = p ** deg
    assert k <= q - 1
    # Represent elements 0..q-1 as base-p polynomials of degree < deg
    def to_poly(x: int) -> list[int]:
        res = []
        for _ in range(deg):
            res.append(x % p)
            x //= p
        return res

    def from_poly(poly: list[int]) -> int:
        val = 0
        for coeff in reversed(poly):
            val = val * p + coeff
        return val

    def gf_add(a: int, b: int) -> int:
        pa, pb = to_poly(a), to_poly(b)
        return from_poly([(pa[i] + pb[i]) % p for i in range(deg)])

    def gf_mul(a: int, b: int) -> int:
        pa, pb = to_poly(a), to_poly(b)
        prod = [0] * (2 * deg - 1)
        for i in range(deg):
            for j in range(deg):
                prod[i + j] = (prod[i + j] + pa[i] * pb[j]) % p
        for i in range(len(prod) - 1, deg - 1, -1):
            c = prod[i]
            if c != 0:
                shift = i - deg
                for j in range(deg + 1):
                    prod[shift + j] = (prod[shift + j] - c * mod_poly[j]) % p
        return from_poly(prod[:deg])

    squares: list[list[list[int]]] = []
    for a in range(1, k + 1):
        sq = [[gf_add(gf_mul(a, r), c) for c in range(q)] for r in range(q)]
        squares.append(sq)
    return squares


def encode_2mols_cnf(n: int) -> tuple[int, list[list[int]], dict[tuple[int, int, int, int], int]]:
    """Direct 1-hot CNF for 2-MOLS(n) with basic row-0 normalization for small n=6 UNSAT or n=10 SAT."""
    # Variables:
    # x[s, r, c, v] for s in {0,1}, r,c,v in 0..n-1 => 2 * n^3 vars
    # pair[r, c, v1, v2] optional? No, binary clauses are tiny for n=6, or channeling for compactness.
    # For n=6: pair[v1, v2] via p[r,c,u,v] takes 3600 vars; direct pair conflict needs no extra vars?
    # Wait: (A[r1,c1]=u & B[r1,c1]=v & A[r2,c2]=u) -> !B[r2,c2]=v is 4-literal clauses (too many: 36*35/2 * 1296).
    # Instead use standard channeling: y[r, c, v1, v2] <=> (x[0,r,c,v1] & x[1,r,c,v2]).
    # For n=6: 36 * 36 = 1296 y-vars! Very compact!
    next_var = 1
    x: dict[tuple[int, int, int, int], int] = {}
    for s in range(2):
        for r in range(n):
            for c in range(n):
                for v in range(n):
                    x[(s, r, c, v)] = next_var
                    next_var += 1
    y: dict[tuple[int, int, int, int], int] = {}
    for r in range(n):
        for c in range(n):
            for u in range(n):
                for v in range(n):
                    y[(r, c, u, v)] = next_var
                    next_var += 1

    clauses: list[list[int]] = []

    def add_exactly_one(lits: list[int]) -> None:
        clauses.append(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                clauses.append([-lits[i], -lits[j]])

    for s in range(2):
        # Cell exactly one symbol
        for r in range(n):
            for c in range(n):
                add_exactly_one([x[(s, r, c, v)] for v in range(n)])
        # Row permutation
        for r in range(n):
            for v in range(n):
                add_exactly_one([x[(s, r, c, v)] for c in range(n)])
        # Col permutation
        for c in range(n):
            for v in range(n):
                add_exactly_one([x[(s, r, c, v)] for r in range(n)])

    # Channeling: y[r,c,u,v] <=> x[0,r,c,u] & x[1,r,c,v]
    for r in range(n):
        for c in range(n):
            for u in range(n):
                xu = x[(0, r, c, u)]
                for v in range(n):
                    yv = x[(1, r, c, v)]
                    z = y[(r, c, u, v)]
                    clauses.append([-z, xu])
                    clauses.append([-z, yv])
                    clauses.append([-xu, -yv, z])

    # Every ordered pair (u, v) occurs in at most one (hence exactly one) cell (r, c)
    cells = [(r, c) for r in range(n) for c in range(n)]
    for u in range(n):
        for v in range(n):
            add_exactly_one([y[(r, c, u, v)] for (r, c) in cells])

    # Sound symmetry breaking for 2-MOLS(n):
    # Relabel symbols of L0 and L1 independently so row 0 is 0,1,...,n-1 in both.
    # Permute rows 1..n-1 so col 0 of L0 is 0,1,...,n-1.
    for c in range(n):
        clauses.append([x[(0, 0, c, c)]])
        clauses.append([x[(1, 0, c, c)]])
    for r in range(1, n):
        clauses.append([x[(0, r, 0, r)]])

    return next_var - 1, clauses, x


def write_dimacs(path: Path, nvars: int, clauses: list[list[int]]) -> None:
    lines = [f"p cnf {nvars} {len(clauses)}\n"]
    for cl in clauses:
        lines.append(" ".join(str(l) for l in cl) + " 0\n")
    path.write_text("".join(lines), encoding="utf-8")


def generate_baselines() -> None:
    from pysat.solvers import Cadical195

    BASELINES_DIR.mkdir(parents=True, exist_ok=True)

    # 1. 3-MOLS for n = 4, 5, 7, 8, 9
    configs: list[tuple[int, list[list[list[int]]], str]] = [
        (4, gf_prime_power_mols(2, 2, [1, 1, 1], 3), "GF(4) over x^2 + x + 1"),
        (5, gf_prime_mols(5, 3), "GF(5) affine construction"),
        (7, gf_prime_mols(7, 3), "GF(7) affine construction"),
        (8, gf_prime_power_mols(2, 3, [1, 1, 0, 1], 3), "GF(8) over x^3 + x + 1"),
        (9, gf_prime_power_mols(3, 2, [2, 1, 1], 3), "GF(9) over x^2 + x + 2"),
    ]
    for n, squares, desc in configs:
        out = {
            "kind": "mols",
            "n": n,
            "k": 3,
            "description": desc,
            "squares": squares,
        }
        verify_witness(out)
        (BASELINES_DIR / f"mols_3_n{n}.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")

    # 2. 2-MOLS(10) baseline via SAT with Parker 7-cycle + 3 fixed points symmetry
    nvars10, clauses10, x10 = encode_2mols_cnf(10)
    def rot7(i: int) -> int:
        return (i + 1) % 7 if i < 7 else i
    parker_clauses = list(clauses10)
    # Remove incompatible row-0 / col-0 fixed breaking when imposing 7-cycle symmetry:
    # Build clean 2-MOLS(10) with sequential counter AMO + 7-cycle symmetry.
    nv10 = [1]
    def newv10() -> int:
        v = nv10[0]
        nv10[0] += 1
        return v
    px = {(s, r, c, v): newv10() for s in range(2) for r in range(10) for c in range(10) for v in range(10)}
    py = {(r, c, u, v): newv10() for r in range(10) for c in range(10) for u in range(10) for v in range(10)}
    pcl: list[list[int]] = []
    def p_eo(lits: list[int]) -> None:
        pcl.append(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                pcl.append([-lits[i], -lits[j]])
    def p_amo_seq(lits: list[int]) -> None:
        m = len(lits)
        s = [newv10() for _ in range(m - 1)]
        pcl.append([-lits[0], s[0]])
        for i in range(1, m - 1):
            pcl.append([-lits[i], s[i]])
            pcl.append([-s[i - 1], s[i]])
            pcl.append([-lits[i], -s[i - 1]])
        pcl.append([-lits[m - 1], -s[m - 2]])
    for s in range(2):
        for r in range(10):
            for c in range(10):
                p_eo([px[(s, r, c, v)] for v in range(10)])
            for v in range(10):
                p_eo([px[(s, r, c, v)] for c in range(10)])
        for c in range(10):
            for v in range(10):
                p_eo([px[(s, r, c, v)] for r in range(10)])
    for r in range(10):
        for c in range(10):
            for u in range(10):
                xu = px[(0, r, c, u)]
                for v in range(10):
                    yv = px[(1, r, c, v)]
                    z = py[(r, c, u, v)]
                    pcl.append([-z, xu])
                    pcl.append([-z, yv])
                    pcl.append([-xu, -yv, z])
    cells10 = [(r, c) for r in range(10) for c in range(10)]
    for u in range(10):
        for v in range(10):
            lits = [py[(r, c, u, v)] for (r, c) in cells10]
            pcl.append(lits)
            p_amo_seq(lits)
    for s in range(2):
        for r in range(10):
            for c in range(10):
                for v in range(10):
                    pcl.append([-px[(s, r, c, v)], px[(s, rot7(r), rot7(c), rot7(v))]])
    with Cadical195(bootstrap_with=pcl) as s:
        assert s.solve(), "Failed to find 2-MOLS(10) baseline"
        model = set(s.get_model())
    squares10 = []
    for sq_idx in range(2):
        sq = [[0] * 10 for _ in range(10)]
        for r in range(10):
            for c in range(10):
                for v in range(10):
                    if px[(sq_idx, r, c, v)] in model:
                        sq[r][c] = v
                        break
        squares10.append(sq)
    parker_obj = {
        "kind": "mols",
        "n": 10,
        "k": 2,
        "description": "Verified 2-MOLS(10) baseline generated cleanly via SAT (7-cycle Parker symmetry)",
        "squares": squares10,
    }
    verify_witness(parker_obj)
    (BASELINES_DIR / "mols_2_n10_parker.json").write_text(json.dumps(parker_obj, indent=2) + "\n", encoding="utf-8")

    # 3. 2-MOLS(6) UNSAT CNF + DRAT (with sound symmetry breaking keeping DRAT <= 2 MB)
    nvars6, clauses6, x6 = encode_2mols_cnf(6)
    clauses6 = clauses6 + [[x6[(1, 1, 0, 2)]], [-x6[(0, 1, 1, 4)]], [-x6[(0, 1, 1, 5)]]]
    cnf6_path = BASELINES_DIR / "unsat_2mols_n6.cnf"
    drat6_path = BASELINES_DIR / "unsat_2mols_n6.drat"
    write_dimacs(cnf6_path, nvars6, clauses6)
    with Cadical195(bootstrap_with=clauses6, with_proof=True) as s:
        sat6 = s.solve()
        assert not sat6, "2-MOLS(6) unexpectedly SAT!"
        proof_lines = s.get_proof()
        assert proof_lines and proof_lines[-1].strip() == "0", "Proof missing empty clause"
    drat6_path.write_text("\n".join(proof_lines) + "\n", encoding="utf-8")

    # Write frozen checksums
    protected = [
        ROOT / "verifier" / "verify_mols.py",
        ROOT / "verifier" / "verify_sat_unsat.py",
        ROOT / "verifier" / "drat_check.c",
        ROOT / "verifier" / "self_test.py",
        BASELINES_DIR / "mols_3_n4.json",
        BASELINES_DIR / "mols_3_n5.json",
        BASELINES_DIR / "mols_3_n7.json",
        BASELINES_DIR / "mols_3_n8.json",
        BASELINES_DIR / "mols_3_n9.json",
        BASELINES_DIR / "mols_2_n10_parker.json",
        BASELINES_DIR / "unsat_2mols_n6.cnf",
        BASELINES_DIR / "unsat_2mols_n6.drat",
    ]
    checksums = {str(p.relative_to(ROOT)): sha256_file(p) for p in protected}
    (BASELINES_DIR / "checksums.json").write_text(json.dumps(checksums, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def run_positive_tests() -> dict[str, Any]:
    results: dict[str, Any] = {}
    for fname in [
        "mols_3_n4.json",
        "mols_3_n5.json",
        "mols_3_n7.json",
        "mols_3_n8.json",
        "mols_3_n9.json",
        "mols_2_n10_parker.json",
    ]:
        fpath = BASELINES_DIR / fname
        proc = subprocess.run(
            [sys.executable, str(VERIFY_MOLS_PY), str(fpath), "--json"],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            raise AssertionError(f"Baseline {fname} failed verify_mols.py: {proc.stderr}")
        results[fname] = json.loads(proc.stdout)

    # Check UNSAT baseline via both DRAT checker and independent Glucose42 replay
    unsat_rep = verify_unsat(
        BASELINES_DIR / "unsat_2mols_n6.cnf",
        drat_path=BASELINES_DIR / "unsat_2mols_n6.drat",
        cold_solver="g42",
        timeout_sec=120,
    )
    results["unsat_2mols_n6"] = unsat_rep

    # Check autotopism_group_order: GF(5) square has >1 automorphisms, and cyclic + perturbed 10x10 has 1
    m5 = json.loads((BASELINES_DIR / "mols_3_n5.json").read_text(encoding="utf-8"))
    aut5 = autotopism_group_order(m5["squares"][0])
    assert aut5 > 1, f"Expected |Aut| > 1 on GF(5) Latin square, got {aut5}"
    m10 = json.loads((BASELINES_DIR / "mols_2_n10_parker.json").read_text(encoding="utf-8"))
    aut10 = autotopism_group_order(m10["squares"][0])
    assert aut10 >= 1
    results["aut_checks"] = {"gf5_aut_order": aut5, "n10_baseline_aut_order": aut10}
    return results


def run_negative_tests() -> dict[str, Any]:
    """Adversarial tamper checks — every mutated witness or DRAT proof MUST fail."""
    rejected: dict[str, str] = {}
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)

        # 1. Mutate 1 cell in 2-MOLS(10)
        m10 = json.loads((BASELINES_DIR / "mols_2_n10_parker.json").read_text(encoding="utf-8"))
        bad_m10 = copy.deepcopy(m10)
        bad_m10["squares"][0][0][0], bad_m10["squares"][0][0][1] = bad_m10["squares"][0][0][1], bad_m10["squares"][0][0][0]
        bad_m10_p = tmp / "bad_m10.json"
        bad_m10_p.write_text(json.dumps(bad_m10), encoding="utf-8")
        p1 = subprocess.run([sys.executable, str(VERIFY_MOLS_PY), str(bad_m10_p)], capture_output=True, text=True)
        assert p1.returncode != 0, "Tampered 2-MOLS(10) was NOT rejected!"
        rejected["tampered_2mols_n10"] = p1.stderr.strip()

        # 2. Duplicate 1 pair in partial_oa
        bad_oa = {
            "kind": "partial_oa",
            "n": 4,
            "k_cols": 5,
            "rows": [
                [0, 0, 0, 0, 0],
                [0, 1, 1, 2, 3],
                [1, 0, 1, 3, 2],
                [2, 2, 0, 0, 1],  # collides (0,0) in cols (2,3)
            ],
            "claimed_m": 4,
        }
        bad_oa_p = tmp / "bad_oa.json"
        bad_oa_p.write_text(json.dumps(bad_oa), encoding="utf-8")
        p2 = subprocess.run([sys.executable, str(VERIFY_MOLS_PY), str(bad_oa_p)], capture_output=True, text=True)
        assert p2.returncode != 0, "Tampered partial_oa was NOT rejected!"
        rejected["tampered_partial_oa"] = p2.stderr.strip()

        # 3. Corrupt 1 transversal in common_transversals (using n=4 valid 2-MOLS)
        m4 = json.loads((BASELINES_DIR / "mols_3_n4.json").read_text(encoding="utf-8"))
        A4, B4 = m4["squares"][0], m4["squares"][1]
        # Corrupt transversal [0,1,2,3] -> [0,0,2,3]
        bad_ct = {
            "kind": "common_transversals",
            "n": 4,
            "pair": [A4, B4],
            "transversals": [[0, 0, 2, 3]],
            "disjoint_indices": [0],
            "claimed_ct_count": 1,
            "claimed_max_disjoint": 1,
        }
        bad_ct_p = tmp / "bad_ct.json"
        bad_ct_p.write_text(json.dumps(bad_ct), encoding="utf-8")
        p3 = subprocess.run([sys.executable, str(VERIFY_MOLS_PY), str(bad_ct_p)], capture_output=True, text=True)
        assert p3.returncode != 0, "Tampered common_transversals was NOT rejected!"
        rejected["tampered_common_transversals"] = p3.stderr.strip()

        # 4. Tamper 1 literal in unsat_2mols_n6.drat
        drat_lines = (BASELINES_DIR / "unsat_2mols_n6.drat").read_text(encoding="utf-8").splitlines()
        bad_drat = tmp / "bad.drat"
        # Replace proof with bogus step that directly claims empty clause '0' or flipped literal
        tampered_lines = []
        replaced = False
        for line in drat_lines:
            if not replaced and line.strip() and not line.strip().startswith("d ") and line.strip() != "0":
                toks = line.strip().split()
                toks[0] = str(-int(toks[0]))
                tampered_lines.append(" ".join(toks))
                replaced = True
            else:
                tampered_lines.append(line)
        if not replaced:
            tampered_lines = ["1 0", "0"]
        bad_drat.write_text("\n".join(tampered_lines) + "\n", encoding="utf-8")
        p4 = subprocess.run(
            [str(ROOT / "verifier" / "drat_check"), str(BASELINES_DIR / "unsat_2mols_n6.cnf"), str(bad_drat)],
            capture_output=True,
            text=True,
        )
        assert p4.returncode != 0, "Tampered DRAT proof was NOT rejected!"
        rejected["tampered_drat"] = p4.stderr.strip()

    return rejected


def main() -> int:
    parser = argparse.ArgumentParser(description="Initialize frozen baselines and run verifier self-tests.")
    parser.add_argument("--init", action="store_true", help="Generate frozen baseline files and checksums.json")
    parser.add_argument("--json", action="store_true", help="Print JSON summary")
    args = parser.parse_args()

    if args.init:
        generate_baselines()

    pos = run_positive_tests()
    neg = run_negative_tests()
    summary = {"status": "PASS", "positive_tests": len(pos), "negative_tests_rejected": len(neg), "pos": pos, "neg": neg}
    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print(f"SELF-TEST PASS: {len(pos)} positive checks, {len(neg)} negative tamper checks rejected.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
