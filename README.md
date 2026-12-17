# Multiplication and embeddings into division rings

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · 17 December 2026 · Lean 4.37.0 · [Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [doi:10.5281/zenodo.25311745](https://doi.org/10.5281/zenodo.25311745)

Can two rings have the same multiplication table up to relabelling, even though only one embeds in a division ring? L. A. Bokut’ reported this question of A. I. Mal’cev as [Problem 1.104 of the *Dniester Notebook*](https://math.nsc.ru/LBRT/a1/files/dnestr93.pdf#page=14).

**Yes.** Both rings can be finitely generated domains of characteristic two. The bijection can even preserve addition of one. It fails to preserve addition on the two free generators.

## One pair of rings

Let $R=\mathbb F_2\langle X,Y\rangle$ be the free associative algebra on two generators. There is a countably infinite, finitely generated domain $S$ of characteristic two and a bijection $f\colon R\to S$ such that

$$
 f(ab)=f(a)f(b),\qquad f(a+1)=f(a)+1.
$$

The ring $R$ embeds in a division ring by a binary word encoding in a skew polynomial ring followed by left Ore localization. The ring $S$ admits no embedding, even with preservation of the identity dropped, in any domain satisfying the left strong rank condition. This includes every division ring.

If $f$ preserved addition, its inverse would carry an embedding of $R$ to one of $S$. We can see the failure directly. For a suitable choice of $f$ there is a ring homomorphism $\varepsilon\colon S\to\mathbb F_2$ with

$$
 \varepsilon f(X)=\varepsilon f(Y)=0,\qquad \varepsilon f(X+Y)=1 .
$$

Since $0+0\ne 1$ in $\mathbb F_2$, we have $f(X+Y)\ne f(X)+f(Y)$. The joint theorem [`Malcev.strong_pair`](Malcev/Answer.lean#L42) gives all these conclusions for one pair and one map.

## Why the multiplication agrees

An embedding of the nonzero multiplicative semigroup of a domain into a group does not give an isomorphism onto the multiplication of a second ring. The task is to preserve all equalities of products and to reach every element of that second ring.

Theorem 3 of the paper extends bijections between suitable sets of representatives in filtered domains. A bordered matrix records an expression together with the earlier terms available for addition. Two expressions giving the same value satisfy a matrix comparison. Refining rows and columns simultaneously forces a solution of that comparison with entries in the binary field. The comparison then survives changing the representatives. Induction on degree supplies surjectivity.

For the second ring, coefficients are read on words subject to a local orthogonality condition in three dimensions. A sum of two rank-one bilinear forms that vanishes on all orthogonal pairs is zero. The dot product has rank three, which permits a nonzero diagonal of order four to factor through three columns. These two facts yield the division property used by Theorem 3 and the obstruction to embedding $S$, respectively.

## Relation to Wehrung’s question

The same $f$ is a bijective, nonadditive brachymorphism in the terminology of [Wehrung](https://arxiv.org/abs/2405.08364v3). The scalar composite above realizes his §11.4, Problem 2 for $\mathbb F_2$ on the full free algebra. There is no assertion here for an arbitrary field.

The unrestricted additivity question already had a counterexample in [Left to Solve PR #224109](https://github.com/lefttosolve2/open-math-agents/pull/224109), merged on 8 December 2026. That map takes values in the dual numbers. Its reduction to the field is additive. The [source comparison](SOURCES.md) explains the scope and priority of the two results.

## Lean statements

The five expected types in [Interface.lean](Interface.lean) use only Lean and Mathlib. [Malcev.lean](Malcev.lean) is the root module.

| Declaration | Conclusion |
|---|---|
| [`Malcev.problem_1_104`](Malcev.lean#L20) | The exact existential question, using `MulEquiv` for the whole multiplication and injective ring homomorphisms for embeddings |
| [`Malcev.strong_pair`](Malcev/Answer.lean#L42) | A single pair with a free source, a successor-preserving multiplicative bijection, explicit failure of additivity, a scalar witness and the two embedding properties |
| [`Malcev.bijective_brachymorphism`](Malcev.lean#L29) | A bijection preserving multiplication and successor which fails to preserve addition |
| [`Malcev.not_always_additive`](Malcev.lean#L37) | The negation of the general additivity question in the left-successor convention |
| [`Malcev.scalar_target`](Malcev.lean#L46) | A map on all of `FreeAlgebra (ZMod 2) Bool` preserving products and successor with values $0,0,1$ at $X,Y,X+Y$ |

In `strong_pair` the source is identified by a ring equivalence `j`, the multiplicative bijection is `f` and the augmentation is `π`. The scalar witness is their composite `π ∘ f ∘ j`. The obstruction excludes even nonunital injective maps to domains satisfying the strong rank condition. The target universe is arbitrary.

## Proof map

Sections 2–4 of the [paper](PAPER.pdf) prove the matrix comparison. Section 5 uses it to extend the bijection. Sections 6–7 construct the two rings and establish their embedding properties.

| Step | Modules |
|---|---|
| Derive `joint_division` from the two-term condition `Slide.step`. Define traces and the letters they cannot produce from smaller labels. | [Height](Malcev/Height.lean), [Division](Malcev/Division.lean), [Leading](Malcev/Leading.lean), [Trace](Malcev/Trace.lean) |
| The argument for Proposition 4 reduces the degrees of a pair solving $XA+BY=0$ by adding $(CY,XC)$. It preserves the two border equations. The last step of `Frame.compare` invokes rigidity of the reduced pair. | [Normalize](Malcev/Normalize.lean), [Comparison](Malcev/Comparison.lean) |
| Transpose over the opposite ring to use the same argument for rows and columns. Select the least positive degree gap. A pivot is an actual entry, including its lower terms. | [Mirror](Malcev/Mirror.lean), [Sides](Malcev/Sides.lean), [Shadow](Malcev/Shadow.lean), [Pivots](Malcev/Pivots.lean), [Pieces](Malcev/Pieces.lean) |
| Expand both matrices at once. The leading terms agree wherever both sides are tight. On the common rectangle one joint division per cell makes both new bounds strict. | [Expansion](Malcev/Expansion.lean), [Alignment](Malcev/Alignment.lean), [Extras](Malcev/Extras.lean), [Corners](Malcev/Corners.lean), [Matching](Malcev/Matching.lean) |
| Recover the remainder from the zero pivot entry. Simulate the original trace as the sum of excess degrees drops. A nonscalar entry would give a trace for a letter in smaller degrees. | [Remainders](Malcev/Remainders.lean), [Routes](Malcev/Routes.lean), [Refine](Malcev/Refine.lean), [Simulate](Malcev/Simulate.lean), [Rigidity](Malcev/Rigidity.lean) |
| Read a pair of values from the inverse of a bordered matrix. Join two borders to multiply the values while retaining the required prefixes and suffixes. | [Realization](Malcev/Realization.lean), [Splice](Malcev/Splice.lean), [Skips](Malcev/Skips.lean) |
| The binary comparison from Proposition 4 transfers equality from either factor to the product. | [Projection](Malcev/Projection.lean), [Uniqueness](Malcev/Uniqueness.lean) |
| Every element occurs by induction on degree. The two projections are bijective, giving `Marking.extend`, Theorem 3. | [Coverage](Malcev/Coverage.lean), [Total](Malcev/Total.lean), [Correspondence](Malcev/Correspondence.lean) |
| Use finite-support coefficients on words with a local legality condition. The product sums over cuts of a legal word. The ambient rings share an alphabet. The final subrings use only finitely many symbols. | [Words](Malcev/Words.lean), [Convolution](Malcev/Convolution.lean), [Algebra](Malcev/Algebra.lean), [Cuts](Malcev/Cuts.lean) |
| A bilinear sum of two products that vanishes on all orthogonal pairs in dimension three vanishes everywhere. Complete the missing evaluations at an equal cut and deduce that degrees add. | [Orthogonal](Malcev/Orthogonal.lean), [Highest](Malcev/Highest.lean) |
| At unequal cuts split an initial vector linearly between two admissible prefixes. The division property descends to subrings closed under these slices. | [Sampler](Malcev/Sampler.lean), [ShiftCut](Malcev/ShiftCut.lean), [WordDivision](Malcev/WordDivision.lean) |
| Define the length-one generators and show that the two subrings they generate are stable under slicing. | [Generators](Malcev/Generators.lean), [SliceRules](Malcev/SliceRules.lean), [FiniteRings](Malcev/FiniteRings.lean) |
| At any strict cut the top part of $X^n+Y^n$ contains an identity matrix of order two. A product of two positive-degree leading forms has rank at most one there. This yields infinitely many letter classes in each subring. | [TopSplit](Malcev/TopSplit.lean), [Runs](Malcev/Runs.lean), [ManyLetters](Malcev/ManyLetters.lean) |
| A product of a $4\times3$ and a $3\times4$ matrix is diagonal with four nonzero diagonal entries. An embedding would give an injective map from a free left module of rank four into one of rank three. | [Obstruction](Malcev/Obstruction.lean) |
| The binary word code gives distinct monomials in a skew polynomial ring over $\mathbb F_2(t)$. A left division argument verifies the Ore hypothesis for the division ring of fractions. | [Code](Malcev/Code.lean), [WordSum](Malcev/WordSum.lean), [SkewDegree](Malcev/SkewDegree.lean), [Fractions](Malcev/Fractions.lean), [Positive](Malcev/Positive.lean) |
| The embedding, the rank obstruction, the choice of representatives and the free algebra identification hold for the same pair. | [FinitePair](Malcev/FinitePair.lean), [FreeSource](Malcev/FreeSource.lean), [Answer](Malcev/Answer.lean) |

## Check the proof

From the repository root, with Git and the [pinned Lean toolchain](lean-toolchain), run

```sh
lake build && lake env lean -DwarningAsError=true Interface.lean
```

The 55 Lean files contain 6,206 lines. Mathlib is the only direct dependency. The [manifest](lake-manifest.json) pins all nine dependency revisions.

For the full audit, use Python 3.10 or later with the [Lean 4.37.0 Linux release](https://github.com/leanprover/lean4/releases/tag/v4.37.0) binaries on your path.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=3
python3 -B verify.py --fresh --lean4lean
python3 -B check_interface.py
```

The [original Linux audit](VERIFICATION.md) covered 1,372 declarations in 54 proof modules. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. The clean rebuild ran 3,600 jobs. All compared outputs and the declaration export matched the development build byte for byte.

Both builds passed `leanchecker-paranoid`, Nanoda (17,519 declarations) and Lean4Lean (16,389 declarations), followed by a fresh kernel replay and separate replays of all 54 modules. All five independent signatures were accepted with zero project constants. All 62 negative controls were rejected.

## Provenance

[Sources and prior work](SOURCES.md) document Mal’cev’s question, the earlier results on embeddings and Wehrung’s general question, and the limits of the literature search. AI coding agents operated by Ali Uyar assisted with mathematical development, Lean formalization, computation, testing and exposition. Independent human peer review is pending.

[Project page](https://aliuyar.dev/math/malcev-multiplication-division-rings/) · [Repository](https://github.com/aliuyar1234/dniester-1-104-malcev-multiplication-lean4) · [Metadata](metadata.json)

Copyright © 2026 Ali Uyar. Released under the [MIT License](LICENSE).
