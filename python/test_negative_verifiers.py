#!/usr/bin/env python3
"""
Automated Negative Regression & Tamper Suite across Python, Julia, and C99 Verifiers.

Uses ONLY Python's standard library with ZERO floating-point arithmetic.

Verifies that all three independent verifiers strictly reject:
  1. The forged N=2 boundary certificate (`mu = -1/10`, `c_g1 = 1`, recomputed
     `w1_eff >= 0`, `c0_no_lb`, `c0_with_lb`, and valid `SHA256SUMS.txt`) where
     `v_0 + v_1 - c_g1 >= 0` holds, while `v_1 - c_g1 < 0` and
     `c0_no_lb + 2*c1 < 0` fail — asserting each verifier exits non-zero AND
     explicitly reports the N=2 weight/denominator violation.
  2. SHA256SUMS manifest bijection violations (extra unindexed JSON on disk, or
     missing JSON file referenced in manifest).
  3. Lean 4 structural synchronization tamper (mutating a field in `cert_mu_m1_clean`
     while keeping the original literal inside a Lean comment).
  4. LaTeX paper synchronization tamper (mutating a certified constant in Table 1).
"""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction


def write_sha256sums(data_dir: str) -> None:
    lines = []
    for fname in sorted(os.listdir(data_dir)):
        if fname.endswith(".json"):
            fpath = os.path.join(data_dir, fname)
            with open(fpath, "rb") as bf:
                digest = hashlib.sha256(bf.read()).hexdigest()
            lines.append(f"{digest}  {fname}\n")
    with open(os.path.join(data_dir, "SHA256SUMS.txt"), "w", encoding="utf-8") as fp:
        fp.writelines(lines)


def build_forged_n2_data_dir(src_data: str, dst_data: str) -> None:
    shutil.copytree(src_data, dst_data)
    target_path = os.path.join(dst_data, "all_n_hypoconvex_mu_m1_10.json")
    with open(target_path, "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    bnd = cert["boundary"]
    v = [Fraction(x) for x in cert["v"]]
    c1 = Fraction(cert["c_slope_exact"])
    c_g0 = Fraction(bnd["c_g0"])
    c_g1_forged = Fraction(1)
    w1_eff_forged = v[0] + v[1] - c_g1_forged
    c0_no_forged = -(c1 + Fraction(2) * (c_g0 + c_g1_forged))
    c0_lb_forged = c0_no_forged + Fraction(1)

    # Confirm the forged certificate satisfies w1_eff >= 0 yet violates N=2 edge conditions
    assert w1_eff_forged >= 0, "Forged w1_eff must be nonnegative"
    assert v[1] - c_g1_forged < 0, "Forged v[1] - c_g1 must be negative"
    assert c0_no_forged + Fraction(2) * c1 < 0, "Forged N=2 denominator must be negative"

    bnd["c_g1"] = str(c_g1_forged)
    bnd["w1_eff"] = str(w1_eff_forged)
    bnd["c0_no_lb"] = str(c0_no_forged)
    bnd["c0_with_lb"] = str(c0_lb_forged)
    with open(target_path, "w", encoding="utf-8") as fp:
        json.dump(cert, fp, indent=2)
        fp.write("\n")
    write_sha256sums(dst_data)


def run_cmd(cmd: list[str]) -> tuple[int, str]:
    proc = subprocess.run(cmd, capture_output=True, text=True)
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def main() -> int:
    parser = argparse.ArgumentParser(description="Negative tamper regression suite for all 3 verifier chains.")
    parser.add_argument(
        "--chains",
        default="python,c99,julia",
        help="Comma-separated verifier chains to test for forged N=2 rejection (python,c99,julia)",
    )
    parser.add_argument(
        "--c99-bin",
        default="",
        help="Optional precompiled C99 verifier binary path (if omitted and c99 enabled, compiles to temp dir)",
    )
    args = parser.parse_args()
    chains = [c.strip().lower() for c in args.chains.split(",") if c.strip()]

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    src_data = os.path.join(repo_root, "data")
    py_script = os.path.join(repo_root, "python", "verify_pep_sos.py")
    jl_script = os.path.join(repo_root, "julia", "verify_pep_sos.jl")
    c_src = os.path.join(repo_root, "c99", "verify_pep_sos.c")

    with tempfile.TemporaryDirectory() as tmp:
        # 1. Forged N=2 boundary certificate across all requested chains
        forged_dir = os.path.join(tmp, "forged_data")
        build_forged_n2_data_dir(src_data, forged_dir)

        if "python" in chains:
            rc, out = run_cmd([sys.executable, py_script, "--data-dir", forged_dir])
            assert rc != 0, f"Python verifier unexpectedly accepted forged N=2 certificate!\n{out}"
            assert "Invalid N=2 weight or denominator" in out, (
                f"Python rejected forged N=2 cert for wrong reason:\n{out}"
            )
            print("[NEG-1 PYTHON] PASS: strictly rejected forged N=2 certificate (Invalid N=2 weight or denominator).")

        if "c99" in chains:
            c_bin = args.c99_bin
            if not c_bin:
                c_bin = os.path.join(tmp, "verify_pep_sos_c99")
                cc = shutil.which("gcc") or shutil.which("clang") or "cc"
                rc_cc, out_cc = run_cmd([cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", c_src, "-o", c_bin])
                assert rc_cc == 0, f"Failed to compile C99 verifier:\n{out_cc}"
            rc, out = run_cmd([c_bin, forged_dir])
            assert rc != 0, f"C99 verifier unexpectedly accepted forged N=2 certificate!\n{out}"
            assert "Invalid N=2 weight or denominator" in out, (
                f"C99 rejected forged N=2 cert for wrong reason:\n{out}"
            )
            print("[NEG-1 C99]    PASS: strictly rejected forged N=2 certificate (Invalid N=2 weight or denominator).")

        if "julia" in chains:
            rc, out = run_cmd(["julia", "--startup-file=no", jl_script, forged_dir])
            assert rc != 0, f"Julia verifier unexpectedly accepted forged N=2 certificate!\n{out}"
            assert "Invalid N=2 weight or denominator" in out, (
                f"Julia rejected forged N=2 cert for wrong reason:\n{out}"
            )
            print("[NEG-1 JULIA]  PASS: strictly rejected forged N=2 certificate (Invalid N=2 weight or denominator).")

        if "python" in chains:
            # 2a. Extra unindexed JSON file on disk
            extra_dir = os.path.join(tmp, "extra_json_data")
            shutil.copytree(src_data, extra_dir)
            shutil.copyfile(
                os.path.join(extra_dir, "nc_hb_N2_with_lb.json"),
                os.path.join(extra_dir, "unindexed_extra.json"),
            )
            rc, out = run_cmd([sys.executable, py_script, "--data-dir", extra_dir])
            assert rc != 0 and "manifest bijection failed" in out, (
                f"Python failed to reject extra unindexed JSON file:\n{out}"
            )
            print("[NEG-2A MANIFEST] PASS: strictly rejected extra unindexed JSON file.")

            # 2b. Dropped JSON file missing from disk
            drop_dir = os.path.join(tmp, "dropped_json_data")
            shutil.copytree(src_data, drop_dir)
            os.remove(os.path.join(drop_dir, "nc_hb_N2_with_lb.json"))
            rc, out = run_cmd([sys.executable, py_script, "--data-dir", drop_dir])
            assert rc != 0 and "manifest bijection failed" in out, (
                f"Python failed to reject dropped JSON file:\n{out}"
            )
            print("[NEG-2B MANIFEST] PASS: strictly rejected dropped JSON file.")

            # 3. Lean structural sync tamper (mutated field + original literal in comment)
            tamper_repo = os.path.join(tmp, "tamper_repo")
            shutil.copytree(src_data, os.path.join(tamper_repo, "data"))
            shutil.copytree(
                os.path.join(repo_root, "lean", "NonconvexHBPEP"),
                os.path.join(tamper_repo, "lean", "NonconvexHBPEP"),
            )
            shutil.copytree(
                os.path.join(repo_root, "paper"),
                os.path.join(tamper_repo, "paper"),
            )
            alln_path = os.path.join(tamper_repo, "lean", "NonconvexHBPEP", "AllNNonconvexHB.lean")
            with open(alln_path, "r", encoding="utf-8") as fp:
                alln_src = fp.read()
            mutated_alln = alln_src.replace(
                "  c₁ := (77007 / 50000)",
                "  c₁ := (77008 / 50000) -- (77007 / 50000)",
                1,
            )
            assert mutated_alln != alln_src
            with open(alln_path, "w", encoding="utf-8") as fp:
                fp.write(mutated_alln)
            rc, out = run_cmd([
                sys.executable,
                py_script,
                "--data-dir", os.path.join(tamper_repo, "data"),
                "--repo-root", tamper_repo,
                "--check-lean",
            ])
            assert rc != 0 and "Lean sync failed" in out, (
                f"Python --check-lean failed to reject mutated Lean constant:\n{out}"
            )
            print("[NEG-3 LEAN SYNC] PASS: strictly rejected mutated Lean field (even with original literal in comment).")

            # 4. LaTeX paper sync tamper
            tex_path = os.path.join(tamper_repo, "paper", "Nonconvex_HB_PEP_Lean4.tex")
            with open(tex_path, "r", encoding="utf-8") as fp:
                tex_src = fp.read()
            mutated_tex = tex_src.replace(r"\frac{77007}{50000}", r"\frac{77008}{50000}")
            assert mutated_tex != tex_src
            with open(tex_path, "w", encoding="utf-8") as fp:
                fp.write(mutated_tex)
            rc, out = run_cmd([
                sys.executable,
                py_script,
                "--data-dir", os.path.join(tamper_repo, "data"),
                "--repo-root", tamper_repo,
                "--check-paper",
            ])
            assert rc != 0 and "Paper sync failed" in out, (
                f"Python --check-paper failed to reject mutated LaTeX constant:\n{out}"
            )
            print("[NEG-4 PAPER SYNC] PASS: strictly rejected mutated LaTeX paper constant.")

    print("[NEGATIVE REGRESSION SUITE] ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
