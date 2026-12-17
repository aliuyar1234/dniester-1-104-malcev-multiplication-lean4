#!/usr/bin/env python3
"""Check five ambient signatures and a collection of changed signatures.

Run after building the project. The script enters the Lake environment.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
NAMES = ("problem_1_104", "strong_pair", "bijective_brachymorphism",
         "not_always_additive", "scalar_target")
IMPORTS = """import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.InvariantBasisNumber

set_option autoImplicit false
universe u

"""
ORIGINS = """import Malcev
import Lean
open Lean
set_option autoImplicit false

#eval show CoreM Unit from do
  let env ← getEnv
  let mut project : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Malcev).isPrefixOf mod then
      for n in data.constNames do
        project := project.insert n
  for n in [TARGETS] do
    let info ← getConstInfo n
    unless info.isTheorem do throwError "expected a theorem {n}"
    let uses := info.type.getUsedConstants
    for c in uses do
      if project.contains c then throwError "type of {n} depends on {c}"
    IO.println s!"{n}   {uses.size} ambient constants, 0 project constants"
""".replace("TARGETS", ", ".join(f"`Malcev.{name}" for name in NAMES))
CHANGES = (
    # Dniester 1.104
    (0, "Nonempty (A ≃* B)", "Nonempty (A ≃+* B)"),
    (0, "Nonempty (A ≃* B)", "Nonempty (A →* B)"),
    (0, "A ≃* B", "B ≃* A"),
    (0, "i : A →+* K", "i : B →+* K"),
    (0, "i : A →+* K", "i : A →ₙ+* K"),
    (0, "Function.Injective i", "Function.Surjective i"),
    (0, "DivisionRing K", "Field K"),
    (0, "DivisionRing L", "Field L"),
    (0, "j : B →+* L", "j : A →+* L"),
    (0, "j : B →+* L", "j : B →ₙ+* L"),
    (0, "¬ Function.Injective j", "Function.Injective j"),
    (0, "∀ (L : Type u) [DivisionRing L]", "∃ (L : Type u) (_ : DivisionRing L)"),
    # Simultaneous witness
    (1, "Bool ≃+* A", "Bool ≃* A"),
    (1, "ε : B →+* ZMod 2", "ε : B →ₙ+* ZMod 2"),
    (1, "Countable A", "Finite A"),
    (1, "Infinite A", "Finite A"),
    (1, "Infinite B", "Finite B"),
    (1, "IsDomain A", "IsDomain B"),
    (1, "IsDomain B", "IsDomain A"),
    (1, "CharP A 2", "CharP A 3"),
    (1, "CharP B 2", "CharP B 3"),
    (1, "X.Finite ∧", "X.Nonempty ∧"),
    (1, "Y.Finite ∧", "Y.Nonempty ∧"),
    (1, "Subring.closure X = ⊤", "Subring.closure X = ⊥"),
    (1, "Subring.closure Y = ⊤", "Subring.closure Y = ⊥"),
    (1, "f (x * y)", "f (y * x)"),
    (1, "f x * f y", "f y * f x"),
    (1, "f (x + 1)", "f (x + 0)"),
    (1, "= f x + 1", "= f x + 0"),
    (1, "¬ (∀ x y", "(∀ x y"),
    (1, "f (x + y)", "f (x * y)"),
    (1, "f x + f y", "f x * f y"),
    (1, "∀ b, ε", "∃ b, ε"),
    (1, "b))) = 0", "b))) = 1"),
    (1, "false) + ι", "true) + ι"),
    (1, "true))) = 1", "true))) = 0"),
    (1, "i : A →+* K", "i : B →+* K"),
    (1, "Function.Injective i", "Function.Surjective i"),
    (1, "[StrongRankCondition L]", "[RankCondition L]"),
    (1, "j : B →ₙ+* L", "j : B →+* L"),
    (1, "¬ Function.Injective j", "Function.Injective j"),
    # Bijection and failure of additivity
    (2, "Function.Bijective f", "Function.Injective f"),
    (2, "Function.Bijective f", "Function.Surjective f"),
    (2, "f (x * y)", "f (x + y)"),
    (2, "f x * f y", "f y * f x"),
    (2, "f (x + 1)", "f (x + 0)"),
    (2, "= f x + 1", "= f x + 0"),
    (2, "¬ (∀ x y", "(∀ x y"),
    (2, "f (x + y)", "f (y + x)"),
    # Original question
    (3, "¬ ∀ (R S", "∀ (R S"),
    (3, "[Ring R]", "[CommRing R]"),
    (3, "[Ring S]", "[CommRing S]"),
    (3, "f (x * y)", "f (x + y)"),
    (3, "f (1 + x)", "f (0 + x)"),
    (3, "= 1 + f x", "= 0 + f x"),
    (3, "f (x + y)", "f (y * x)"),
    # Binary field test
    (4, "h (x * y)", "h (y * x)"),
    (4, "h (1 + x)", "h (0 + x)"),
    (4, "∀ b, h", "∃ b, h"),
    (4, "b) = 0", "b) = 1"),
    (4, "false + FreeAlgebra", "true + FreeAlgebra"),
    (4, "true) = 1", "true) = 0"),
)


def make_checks(interface):
    blocks = interface.split("example :", len(NAMES) + 1)[1:1 + len(NAMES)]
    if len(blocks) != len(NAMES) or interface.count("example :") != len(NAMES):
        raise ValueError("Unexpected number of signatures")
    originals = []
    for block, name in zip(blocks, NAMES, strict=True):
        statement, marker, _ = block.partition(" :=\n  @Malcev." + name)
        if not marker or "Malcev" in statement or ":=" in statement:
            raise ValueError(f"Unable to isolate the expected signature for {name}")
        originals.append(statement)
    expected = IMPORTS
    bridge = "import Expected\nimport Malcev\n\nset_option autoImplicit false\nuniverse u\n\n"
    controls = bridge
    first_control_line = controls.count("\n") + 1
    # Keep the target universe arbitrary on both sides of each comparison.
    def compare(head, i):
        levels = ".{u}" if i in (0, 1) else ""
        return f"example : {head}{levels} := @Malcev.{NAMES[i]}{levels}\n"

    for i, body in enumerate(originals):
        expected += f"def Claim{i} : Prop :={body}\n\n"
        bridge += compare(f"Claim{i}", i)
    for j, (i, old, new) in enumerate(CHANGES):
        if originals[i].count(old) != 1:
            raise ValueError(f"Missing or ambiguous test fragment {old}")
        body = originals[i].replace(old, new)
        expected += f"def Change{j} : Prop :={body}\n\n"
        controls += compare(f"Change{j}", i)
    return (expected, bridge, controls, ORIGINS), first_control_line


def check():
    root = ROOT
    if not (root / "Malcev.lean").is_file() or "LEAN_PATH" not in os.environ:
        raise SystemExit("Missing Malcev project or Lake environment")
    original_path = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    deps = (root / ".lake/packages").resolve()
    # Restrict the first compilation to pinned dependencies and the Lean sysroot.
    dependency_paths = [p for p in original_path if deps in p.parents]
    if not dependency_paths:
        raise SystemExit("Cannot find dependency paths")
    sources, first_line = make_checks((root / "Interface.lean").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, body in zip(("Expected", "Bridge", "Controls", "Origins"), sources, strict=True):
            (work / f"{name}.lean").write_text(body, encoding="utf-8")

        def lean(paths, *args, **kwargs):
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
            return subprocess.run(
                ["lean", "-DwarningAsError=true", "-DautoImplicit=false", *args],
                env=env, cwd=work, **kwargs
            )

        lean(dependency_paths, "-o", "Expected.olean", "Expected.lean", check=True)
        print(f"Elaborated {len(NAMES)} signatures and {len(CHANGES)} variants with Mathlib alone",
              flush=True)
        lean(original_path, "Origins.lean", check=True)
        combined = [work, *original_path]
        lean(combined, "Bridge.lean", check=True)
        print(f"All {len(NAMES)} proof terms accepted at the independent types", flush=True)
        result = lean(combined, "Controls.lean", capture_output=True, text=True)
        log = result.stdout + result.stderr
        errors = re.findall(r"Controls\.lean:(\d+):\d+: error[^:]*: Type mismatch", log)
        expected_lines = [str(first_line + i) for i in range(len(CHANGES))]
        if result.returncode != 1 or errors != expected_lines or log.count(": error") != len(CHANGES):
            raise SystemExit("The negative controls did not fail as expected\n" + log)
        print(f"All {len(CHANGES)} changed signatures rejected with type mismatches")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lake-env"]:
        check()
    else:
        # Use the pinned project environment even if the caller has a LEAN_PATH.
        os.chdir(ROOT)
        os.execvp("lake", ["lake", "env", sys.executable, "-B", "check_interface.py", "--lake-env"])
