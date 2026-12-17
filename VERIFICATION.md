# Verification of Mal’cev’s Dniester Problem 1.104

17 December 2026 · [Interface](Interface.lean) · [Proof map](README.md#proof-map) · [Runner](verify.py) · [Statement tests](check_interface.py)

The results below come from the original Linux audit of proof revision `8aefea39f82b8f3b042caf75aeed79bcb649b7bc`. The 61 inputs, including the runner and statement tests, matched byte for byte across that revision, the development tree and the independent source archive. The 55 Lean files, Lake configuration, manifest and toolchain pin here are byte-for-byte copies of the audited sources. The standalone scripts select Malcev directly and use repository-relative paths. See [Reproduction](#reproduction) to run them here.

## Checks

| Check | Both runs unless specified |
|---|---|
| Lean | Stable 4.37.0, Linux x86-64, release commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Mathlib | [28abb374316851c5ad0d846fde4dd78a8d818faf](https://github.com/leanprover-community/mathlib4/tree/28abb374316851c5ad0d846fde4dd78a8d818faf), nine pinned repositories including Mathlib |
| Build | 3,593 Lake jobs in development, 3,600 in the clean tree. No warnings or errors. Project settings `warningAsError = true` and `autoImplicit = false` |
| Source scan | 55 Lean files including the interface, 6,206 lines. Zero matches for the runner’s 21 forbidden patterns |
| Axiom audit | 1,372 declarations in 54 proof modules, including 188 private names. The inventory also matched an explicit `import all` of every project module |
| Export | All 1,372 names present with transitive dependencies. No unsafe or partial declaration records |
| `leanchecker-paranoid --from-export` | `Lean default kernel accepts the solution` |
| Nanoda | `Checked 17519 declarations with no errors`, with unlisted axioms treated as hard errors |
| Lean4Lean | `checked 16389 declarations` |
| `leanchecker --fresh -v Malcev` | Replayed the root and its imports from an empty kernel environment |
| `leanchecker -v Malcev` | Replayed all 54 project modules separately against their imports |
| Independent signatures | All five expected types accepted. All 62 modified types rejected at their designated lines. No project constants in the five exported types |

### Clean build and byte comparisons

The development tree had existing checkouts at the pinned revisions. The independent build began with a Git archive of the proof revision and no `.lake` directory. It received its own detached checkouts of the nine [manifest](lake-manifest.json) revisions by fetching commits from local Git object stores. Each origin URL, commit and clean working tree was checked. There were zero pre-existing `.olean`, `.ilean`, `.ir`, `.o`, `.a` or `.so` files in the new project and dependency trees. The Mathlib binary cache was disabled. The Lean release supplied the compiler and standard library.

The comparison checked six compiled outputs per module built in the clean tree against the corresponding development files. The suffixes were `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` and `.ir.sig`.

| Scope | Modules | Files | Bytes | Differences |
|---|---:|---:|---:|---:|
| Project | 54 | 324 | 18,315,357 | 0 |
| Dependencies | 1,730 | 10,380 | 1,370,353,200 | 0 |

The two separate declaration exports were also identical. Both sets of dependency checkouts remained clean at the expected revisions.

### Declaration inventory and export

The runner obtains the names from the module data, checks coverage against the source tree and applies `Lean.collectAxioms` to each declaration. This includes generated declarations regardless of namespace. Each of the five public statements was also checked separately by `#print axioms` and used exactly `propext`, `Classical.choice` and `Quot.sound`.

| Axioms used | Declarations |
|---|---:|
| None | 219 |
| `propext` | 35 |
| `Quot.sound` | 49 |
| `propext` and `Quot.sound` | 80 |
| `propext` and `Classical.choice` | 44 |
| All three | 945 |
| **Total** | **1,372** |

Sorted in byte order with a final newline, the tab-separated module, declaration and axiom records have SHA-256 `2eee420381ef43ab4724c96d9b15a1fd9fcd2980c96be7f755f970b6ff9538a7`. The export orders the five theorems as in the table below, then the remaining names in sorted order. Its size is **94,188,145 bytes**, with SHA-256 `a467964a81d64d42cc6461477984306b1ad58d0c5f31db32b220b3702b422c23`.

The three export checkers read the same stream and count different units. The export contains 11,089 theorem, 4,775 definition, 519 inductive, 4 quotient, 3 axiom and 2 opaque records. The inductive records cover 519 types, 606 constructors and 521 recursors. Only the three allowed axioms occur.

An additional set of tests required rejection of an absent export target, an unlisted axiom, an unsafe flag, a partial definition and 21 temporary interfaces, one per forbidden source pattern. All 25 tests triggered rejection. These tests and their deliberately altered inputs were kept outside the proof project.

## What the interface checks

The five examples in [Interface.lean](Interface.lean) give their types explicitly. Each proof is just the corresponding theorem constant.

| Declaration in `Malcev` | Content | Ambient constants | Changed signatures rejected |
|---|---|---:|---:|
| [`problem_1_104`](Malcev.lean) | Multiplicative equivalence, a division ring embedding of the first ring and no such embedding of the second | 16 | 12 |
| [`strong_pair`](Malcev/Answer.lean) | Free source, both finitely generated domains, one equivalence preserving successor and failing additivity, scalar witness, embedding and stronger obstruction | 65 | 29 |
| [`bijective_brachymorphism`](Malcev.lean) | Bijectivity, product and successor identities and negated additivity for the same function | 19 | 8 |
| [`not_always_additive`](Malcev.lean) | Negation of the general left-successor assertion | 16 | 7 |
| [`scalar_target`](Malcev.lean) | The map from the full free algebra to the binary field with prescribed values on the two generators and their sum | 36 | 6 |

The positive ring is identified by a ring equivalence `j` from `FreeAlgebra (ZMod 2) Bool`. In `strong_pair` the ring structures, `j`, the multiplicative equivalence `f` and the augmentation `π` all precede the conjunction of conclusions. Finite generation is expressed by a finite subset whose subring closure is the whole ring. The obstruction quantifies over domains satisfying `StrongRankCondition` in arbitrary target universe `u` and uses `→ₙ+*` so the map need not preserve the unit. Specialization to a division ring and forgetting preservation of the unit on any proposed embedding gives the exact negative clause of `problem_1_104`.

[check_interface.py](check_interface.py) first compiles the expected propositions and all 62 variants in a temporary directory with only the dependency search paths and Lean’s sysroot. It imports Mathlib modules on the free algebra, characteristic, subrings, modular integers and invariant basis number. It then matches each proof term against the independently compiled proposition, keeping the target universe explicit where applicable. Each negative control must be well typed in isolation. Supplying the actual theorem at the altered type must give a type mismatch on the expected line and no other error. This tests the proof term’s precise type, without asserting falsity of each variant.

The test intersects the constants used by each theorem type with the inventory from every project module. A second traversal of the type expressions in both NDJSON exports followed binders, applications, let expressions and projections. It gave the same five counts and empty intersections.

### Independent comparisons

No matching statement for Dniester 1.104 was found in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/e7cc25ef7907e85531f9d50f775cf9f341359c46). The [source review](SOURCES.md) compares the two texts of the question.

For the related Wehrung question, the body of the [Left to Solve statement](https://lefttosolve.com/api/problems/mo-478169) was elaborated separately as the following proposition in `MXExternalClaims.lean`. No external proof was imported.

```lean
import Mathlib.Algebra.Ring.Defs
set_option autoImplicit false
def ExternalQuestion : Prop :=
    ∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ x y : R, f (x * y) = f x * f y) →
      (∀ x : R, f (1 + x) = 1 + f x) →
        ∀ x y : R, f (x + y) = f x + f y
```

A second file `MXExternalBridge.lean` checks the external negation and specializes the combined result to the literal Mathlib free algebra. The same equivalence fails additivity on the two displayed generators.

```lean
import MXExternalClaims
import Malcev

set_option autoImplicit false

theorem externalNegative : ¬ ExternalQuestion := @Malcev.not_always_additive

universe u

theorem literalFree :
    ∃ (S : Type) (_ : Ring S) (e : FreeAlgebra (ZMod 2) Bool ≃* S),
      (∀ a, e (a + 1) = e a + 1) ∧
      e (FreeAlgebra.ι (ZMod 2) false + FreeAlgebra.ι (ZMod 2) true) ≠
        e (FreeAlgebra.ι (ZMod 2) false) + e (FreeAlgebra.ι (ZMod 2) true) ∧
      (∃ (D : Type) (_ : DivisionRing D)
        (g : FreeAlgebra (ZMod 2) Bool →+* D), Function.Injective g) ∧
      ∀ (K : Type u) [DivisionRing K] (h : S →ₙ+* K), ¬ Function.Injective h := by
  obtain ⟨R,S,_,_,j,f,π,_,_,_,_,_,_,_,_,_,_,_,hs,_,hv,hw,⟨D,d,g,hg⟩,neg⟩ :=
    Malcev.strong_pair.{u}
  refine ⟨S,inferInstance,j.toMulEquiv.trans f,?_,?_,
    ⟨D,d,g.comp j.toRingHom,hg.comp j.injective⟩,fun K _ h => neg K h⟩
  · intro a
    change f (j (a + 1)) = f (j a) + 1
    rw [map_add,map_one,hs]
  · let X := FreeAlgebra.ι (ZMod 2) false
    let Y := FreeAlgebra.ι (ZMod 2) true
    change f (j (X + Y)) ≠ f (j X) + f (j Y)
    rw [map_add]
    intro he
    have h := congrArg π he
    rw [map_add π,hw,hv,hv,zero_add] at h
    exact one_ne_zero h

#print axioms externalNegative
#print axioms literalFree
```

Both supplementary theorems and named copies of all five interface examples were checked in each tree. The seven axiom reports gave the three standard axioms. The two modules containing those proofs passed `leanchecker`, and all three temporary modules produced byte-identical `.olean` files in the two runs. They are additional tests outside the 54 proof modules.

## Reproduction

Use Python 3.10 or later (tested with 3.12.14) and the [stable Lean 4.37.0 Linux release](https://github.com/leanprover/lean4/releases/tag/v4.37.0) with the release `bin` directory on `PATH`. The archive `lean-4.37.0-linux.tar.zst` had SHA-256 `7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43`. All 18,711 regular files in it matched the installed distribution byte for byte, including `lean`, `lake`, `leanexport`, `leanchecker-paranoid`, `nanoda_bin`, `lean4lean` and `leanchecker`.

For a standard build and interface check, run the following from the repository root.

```sh
lake build && lake env lean -DwarningAsError=true Interface.lean
```

For the full audit, run these commands from the repository root. For a clean build from source, start in a fresh checkout before running any Lake command. The first run requires Git and access to the pinned dependencies.

```sh
set -eu
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=3
python3 -B verify.py --fresh --lean4lean
python3 -B check_interface.py
```

The [runner](verify.py) scans the sources, builds the library and checks the interface. It audits the declaration inventory, checks the export and runs `leanchecker-paranoid` and Nanoda. The `--lean4lean` option adds the Lean-in-Lean checker. The `--fresh` option runs both `leanchecker --fresh -v Malcev` and `leanchecker -v Malcev`. It controls kernel replay and leaves the Lake build cache intact. The [statement tests](check_interface.py) enter the project’s Lake environment automatically.

These scripts check one build at a time. The comparison between builds, toolchain archive comparison, independent traversal of exported types, tests of the runner and supplementary statement comparisons were separate steps in the original audit.

### Supplementary statements

To replay the two extra checks in this section, save the two Lean blocks under their indicated names in a fresh directory. From the repository root after building `Malcev`, pass the absolute path of that directory as the first argument to a shell script containing

```sh
set -eu
lake env bash -eu -c '
  cd "$1"
  lean -DwarningAsError=true -DautoImplicit=false -o MXExternalClaims.olean MXExternalClaims.lean
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -DwarningAsError=true -DautoImplicit=false -o MXExternalBridge.olean MXExternalBridge.lean
  leanchecker -v MXExternalBridge
' bridge "$1"
```

## Manuscript

Compile the [LaTeX source](PAPER.tex) with `tectonic PAPER.tex` from the repository root. The [paper](PAPER.pdf) has twelve letter-size pages. The [source review](SOURCES.md) documents the historical attributions and the limits of the literature search. The formal checks cover the Lean statements. Independent human peer review is pending.

[Project page](https://aliuyar.dev/math/malcev-multiplication-division-rings/) · [Repository](https://github.com/aliuyar1234/dniester-1-104-malcev-multiplication-lean4)
