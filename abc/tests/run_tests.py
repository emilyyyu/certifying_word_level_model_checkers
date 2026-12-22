#!/usr/bin/env python3
"""Comprehensive end-to-end test suite for abc-cert (BTOR2 -> ABC -> Cerbtora/BtorSim)."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TESTS = {
    # 1. Cerbtora example: 2-bit toggle counter, non-inductive property (UNSAT)
    "01_cerbtora_example": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 2
3 zero 1
4 zero 2
5 state 1 transition
6 init 1 5 3
7 neg 1 5
8 next 1 5 7
9 state 2 data
10 init 2 9 4
11 not 2 9
12 ite 2 5 9 11
13 next 2 9 12
14 const 2 10
15 eq 1 14 9
16 bad 15
""",
    ),
    # 2. Non-zero constant init (const, consth, ones) (UNSAT)
    "02_nonzero_const_init": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 const 2 1010
4 state 2 x
5 init 2 4 3
6 not 2 4
7 next 2 4 6
8 consth 2 5
9 eq 1 4 3
10 eq 1 4 8
11 or 1 9 10
12 not 1 11
13 bad 12
""",
    ),
    # 3. Uninitialized state with next (exercises f_init + init_pi) (UNSAT)
    "03_uninit_state": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 zero 2
4 one 2
5 state 2 a
6 state 2 b
7 init 2 6 3
8 add 2 5 4
9 next 2 5 5
10 next 2 6 6
11 eq 1 6 4
12 bad 11
""",
    ),
    # 4. Non-constant / symbolic init: init(a) = seed (uninit state), init(b) = seed + 1, both increment together, bad: b == a (UNSAT)
    "04_nonconst_symbolic_init": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 one 2
4 state 2 seed
5 state 2 a
6 init 2 5 4
7 add 2 5 3
8 next 2 5 7
9 add 2 4 3
10 state 2 b
11 init 2 10 9
12 add 2 10 3
13 next 2 10 12
14 eq 1 5 10
15 bad 14
""",
    ),
    # 5. Constrained model: safety ONLY holds because of constraint (exercises c_viol) (UNSAT)
    "05_constraints": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 zero 2
4 one 2
5 constd 2 2
6 input 2 step
7 state 2 cnt
8 init 2 7 3
9 add 2 7 6
10 next 2 7 9
; Constrain step to always be even (bit 0 == 0)
11 slice 1 6 0 0
12 not 1 11
13 constraint 12
; Property: cnt is never odd (bit 0 == 1)
14 slice 1 7 0 0
15 bad 14
""",
    ),
    # 6. State with no init and no next (free state = input) + constraint (UNSAT)
    "06_free_state": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 zero 2
4 state 2 free_in
5 state 2 acc
6 init 2 5 3
7 add 2 5 4
8 next 2 5 7
9 eq 1 4 3
10 constraint 9
11 neq 1 5 3
12 bad 11
""",
    ),
    # 7. State with init and no next (init at cycle 0, free afterwards) (UNSAT)
    "07_init_no_next": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 zero 2
4 one 2
5 state 2 x
6 init 2 5 3
7 state 1 started
8 init 1 7 1
9 one 1
10 zero 1
11 init 1 7 10
12 next 1 7 9
; If not started (cycle 0), x must be 0
13 not 1 7
14 neq 1 5 3
15 and 1 13 14
16 bad 15
""",
    ),
    # 8. Word-level arithmetic, shifts, rotations, signed comparisons, negative IDs (UNSAT)
    "08_bv_arithmetic_ops": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 zero 2
4 one 2
5 constd 2 2
6 state 2 x
7 init 2 6 3
8 rol 2 6 4
9 next 2 6 8
; x stays 0 forever; check (x + 2) * 2 == 4 and udiv(x, 0) == 15 and srem(x, 0) == 0
10 add 2 6 5
11 mul 2 10 5
12 constd 2 4
13 eq 1 11 12
14 udiv 2 6 3
15 ones 2
16 eq 1 14 15
17 srem 2 6 3
18 eq 1 17 3
19 and 1 13 16
20 and 1 19 18
21 not 1 20
22 bad 21
""",
    ),
    # 9. Multiple bad properties (all safe) (UNSAT)
    "09_multiple_bads": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 3
3 zero 2
4 constd 2 2
5 constd 2 3
6 constd 2 5
7 state 2 x
8 init 2 7 3
9 add 2 7 4
10 next 2 7 9
11 eq 1 7 5
12 eq 1 7 6
13 bad 11
14 bad 12
""",
    ),
    # 10. Small-index array with read, write, array state (UNSAT)
    "10_array_model": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 2
3 sort bitvec 4
4 sort array 2 3
5 zero 2
6 zero 3
7 constd 3 2
8 input 2 idx
9 state 4 mem
10 zero 1
11 one 1
12 state 1 written
13 init 1 12 10
14 next 1 12 11
; Always write even value to slot 0 on every step
15 read 3 9 5
16 ite 3 12 15 6
17 add 3 16 7
18 write 4 9 5 17
19 next 4 9 18
; After first write (written == 1), mem[0] is always even
20 slice 1 15 0 0
21 and 1 12 20
22 bad 21
""",
    ),
    # 11. Combinational (0-state) safe model (UNSAT)
    "11_combinational_safe": (
        "unsat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 input 2 a
4 input 2 b
5 add 2 3 4
6 add 2 4 3
7 neq 1 5 6
8 bad 7
""",
    ),
    # 12. Unsafe sequential counter reaching target (SAT, checked by btorsim)
    "12_unsafe_counter": (
        "sat",
        """\
1 sort bitvec 1
2 sort bitvec 3
3 zero 2
4 one 2
5 constd 2 5
6 input 1 en
7 state 2 cnt
8 init 2 7 3
9 add 2 7 4
10 ite 2 6 9 7
11 next 2 7 10
12 eq 1 7 5
13 bad 12
""",
    ),
    # 13. Unsafe with uninitialized state (SAT, checked by btorsim)
    "13_unsafe_uninit": (
        "sat",
        """\
1 sort bitvec 1
2 sort bitvec 4
3 constd 2 7
4 state 2 x
5 next 2 4 4
6 eq 1 4 3
7 bad 6
""",
    ),
}

# Fix test 07 duplicate init on state 7
TESTS["07_init_no_next"] = (
    "unsat",
    """\
1 sort bitvec 1
2 sort bitvec 4
3 zero 2
4 one 2
5 state 2 x
6 init 2 5 3
7 zero 1
8 one 1
9 state 1 started
10 init 1 9 7
11 next 1 9 8
12 not 1 9
13 neq 1 5 3
14 and 1 12 13
15 bad 14
""",
)


def check_cerbtora_bitwuzla(cerbtora_bin, py_bitwuzla, model_path, wit_path, tmpdir):
    checks = ["reset", "transition", "property", "base", "step"]
    out_files = [str(Path(tmpdir) / f"{c}.btor2") for c in checks]
    r = subprocess.run(
        [cerbtora_bin, model_path, wit_path] + out_files,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"cerbtora failed:\n{r.stdout}\n{r.stderr}")

    script = """
import sys, bitwuzla as bz
for name, path in zip(sys.argv[1::2], sys.argv[2::2]):
    tm = bz.TermManager()
    opts = bz.Options()
    p = bz.Parser(tm, opts, "btor2")
    p.parse(path, parse_only=False)
"""
    args = []
    for c, f in zip(checks, out_files):
        args.extend([c, f])
    r2 = subprocess.run([py_bitwuzla, "-c", script] + args, capture_output=True, text=True)
    if r2.returncode != 0:
        raise RuntimeError(f"bitwuzla failed:\n{r2.stdout}\n{r2.stderr}")
    unsat_count = r2.stdout.count("unsatisfiable.")
    if unsat_count != 5:
        raise RuntimeError(f"expected 5 unsatisfiable checks, got {unsat_count}:\n{r2.stdout}\n{r2.stderr}")


def check_btorsim(btorsim_bin, model_path, trace_path):
    r = subprocess.run(
        [btorsim_bin, "-c", model_path, trace_path],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"btorsim failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--abc-cert", required=True)
    ap.add_argument("--abc", required=True)
    ap.add_argument("--btor2abc", required=True)
    ap.add_argument("--cerbtora", required=True)
    ap.add_argument("--btorsim", required=True)
    ap.add_argument("--python-bitwuzla", required=True)
    ap.add_argument("--preproc", default="")
    args = ap.parse_args()

    passed = 0
    failed = 0
    for name, (expected, btor_src) in TESTS.items():
        with tempfile.TemporaryDirectory(prefix=f"test_{name}_") as tmp:
            model_path = os.path.join(tmp, f"{name}.btor2")
            sat_path = os.path.join(tmp, f"{name}.cex")
            unsat_path = os.path.join(tmp, f"{name}.wit.btor2")
            with open(model_path, "w") as f:
                f.write(btor_src)

            cmd = [
                args.abc_cert,
                model_path,
                sat_path,
                unsat_path,
                "--abc", args.abc,
                "--btor2abc", args.btor2abc,
            ]
            if args.preproc:
                cmd += ["--preproc", args.preproc]
            res = subprocess.run(cmd, capture_output=True, text=True)
            verdict = res.stdout.strip().splitlines()[-1] if res.stdout.strip() else "error"
            try:
                if res.returncode != 0 or verdict != expected:
                    raise RuntimeError(
                        f"expected {expected}, got {verdict} (rc={res.returncode})\n"
                        f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
                    )
                if expected == "unsat":
                    check_cerbtora_bitwuzla(
                        args.cerbtora, args.python_bitwuzla, model_path, unsat_path, tmp
                    )
                else:
                    check_btorsim(args.btorsim, model_path, sat_path)
                print(f"[PASS] {name} ({expected}, certified)")
                passed += 1
            except Exception as e:
                print(f"[FAIL] {name}: {e}")
                failed += 1

    print(f"\nSummary: {passed}/{passed + failed} tests passed.")
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
