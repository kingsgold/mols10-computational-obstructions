#!/usr/bin/env python3
"""Independent UNSAT verifier: DRAT proof verification + cold solver replay (rc=20)."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DRAT_BIN = ROOT / "verifier" / "drat_check"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run_cold_replay(cnf_path: Path, solver_name: str, timeout_sec: int = 120) -> dict[str, Any]:
    """Run an independent cold SAT replay in a fresh subprocess, returning exit code (20 = UNSAT, 10 = SAT)."""
    solver_map = {
        "g42": "Glucose42",
        "cadical195": "Cadical195",
        "kissat404": "Kissat404",
    }
    if solver_name not in solver_map:
        raise ValueError(f"Unsupported cold solver: {solver_name}")
    cls_name = solver_map[solver_name]

    inline_code = (
        "import sys; "
        "from pysat.formula import CNF; "
        f"from pysat.solvers import {cls_name}; "
        "cnf = CNF(from_file=sys.argv[1]); "
        f"s = {cls_name}(bootstrap_with=cnf.clauses); "
        "sat = s.solve(); "
        "s.delete(); "
        "sys.exit(10 if sat else 20)"
    )
    try:
        proc = subprocess.run(
            [sys.executable, "-B", "-c", inline_code, str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
        return {
            "solver": cls_name,
            "returncode": proc.returncode,
            "unsat_confirmed": proc.returncode == 20,
            "stderr": proc.stderr.strip(),
        }
    except subprocess.TimeoutExpired:
        return {
            "solver": cls_name,
            "returncode": 124,
            "unsat_confirmed": False,
            "stderr": f"Cold replay timed out after {timeout_sec}s",
        }


def verify_unsat(
    cnf_path: Path,
    drat_path: Path | None = None,
    cold_solver: str = "g42",
    timeout_sec: int = 120,
) -> dict[str, Any]:
    if not cnf_path.is_file():
        raise FileNotFoundError(f"CNF file not found: {cnf_path}")
    result: dict[str, Any] = {
        "valid": False,
        "cnf": str(cnf_path),
        "cnf_sha256": sha256_file(cnf_path),
        "cnf_bytes": cnf_path.stat().st_size,
        "drat_checked": False,
        "cold_replay": None,
    }

    if drat_path is not None:
        if not drat_path.is_file():
            raise FileNotFoundError(f"DRAT file not found: {drat_path}")
        if not DRAT_BIN.is_file():
            raise FileNotFoundError(f"Compiled DRAT checker not found: {DRAT_BIN}")
        proc = subprocess.run(
            [str(DRAT_BIN), str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
        result["drat"] = str(drat_path)
        result["drat_sha256"] = sha256_file(drat_path)
        result["drat_bytes"] = drat_path.stat().st_size
        result["drat_stdout"] = proc.stdout.strip()
        result["drat_stderr"] = proc.stderr.strip()
        if proc.returncode != 0:
            raise RuntimeError(f"DRAT verification failed (rc={proc.returncode}): {proc.stderr.strip()}")
        result["drat_checked"] = True

    replay = run_cold_replay(cnf_path, cold_solver, timeout_sec=timeout_sec)
    result["cold_replay"] = replay
    if not replay["unsat_confirmed"]:
        raise RuntimeError(
            f"Cold replay with {replay['solver']} did NOT return rc=20 (got rc={replay['returncode']}): {replay['stderr']}"
        )

    result["valid"] = True
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify UNSAT CNF via DRAT checker and independent cold replay.")
    parser.add_argument("cnf", type=Path, help="Path to DIMACS CNF file")
    parser.add_argument("--drat", type=Path, default=None, help="Optional DRAT proof file")
    parser.add_argument("--cold-solver", choices=["g42", "cadical195", "kissat404"], default="g42")
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()

    try:
        report = verify_unsat(args.cnf, drat_path=args.drat, cold_solver=args.cold_solver, timeout_sec=args.timeout)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0
    except Exception as exc:
        print(json.dumps({"valid": False, "error": str(exc)}, indent=2, sort_keys=True), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
