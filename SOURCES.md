# Dniester 1.104 and prior work

[Project page](https://aliuyar.dev/math/malcev-multiplication-division-rings/) · [Repository](https://github.com/aliuyar1234/dniester-1-104-malcev-multiplication-lean4) · [Paper](PAPER.pdf) · [Verification](VERIFICATION.md)

The problem and its nearest relatives were screened on 16 December 2026 before formalization. The comparison with Wehrung, the primary references and the current registries was revisited on 17 December 2026. The searches described here found no earlier answer to **Dniester 1.104** or short deduction of its answer from the results below. This is a literature assessment. Formal verification establishes the theorems, and independent review of priority remains appropriate.

## The question

V. T. Filippov, V. K. Kharchenko and I. P. Shestakov, eds., [Dniester Notebook, fourth Russian edition](https://math.nsc.ru/LBRT/a1/files/dnestr93.pdf#page=14), Institute of Mathematics, Novosibirsk, 1993, printed p. 12, scan p. 14, [Zbl 0868.16001](https://zbmath.org/0868.16001). The text of 1.104, with line-break hyphenation removed, reads

> 1.104 (Мальцев А.И.). Существуют ли два ассоциативных кольца с изоморфными мультипликативными полугруппами, одно из которых вложимо в тело, а другое не вложимо? (Сообщил Л.А.Бокуть)

M. R. Bremner and M. V. Kochetov give the following translation on p. 13 of their [standalone text](https://web.archive.org/web/20230326033939/https://math.usask.ca/~bremner/research/publications/dniester.pdf#page=13), also published in [Non-Associative Algebra and Its Applications](https://doi.org/10.1201/9781420003451.axb), 2006, [Zbl 1288.16001](https://zbmath.org/1288.16001).

> 1.104. (A. I. Malcev, reported by L. A. Bokut) Do there exist two associative rings with isomorphic multiplicative semigroups one of which is embeddable in a division ring and the other is not?

The fourth edition is the latest Russian edition located. The translators say that the notebook first appeared in 1969 and warn that some open statuses are out of date. The 1993 printing itself establishes a pre-2000 source. We do not assign a date of first appearance to this individual question.

The [Lean interface](Interface.lean) uses `Ring`, so both examples even have identities. The equivalence `A ≃* B` preserves multiplication on the whole carrier. The positive embedding preserves the identity. The joint statement rules out injective maps from the second ring even for `NonUnitalRingHom`. The quantified target may live in any universe.

The SHA-256 digests of the consulted copies are

| Document | SHA-256 |
|---|---|
| Russian scan | `c4218a846e49253feee3c6d3e070dde8353b649cb4f40f202cca19a09974ec56` |
| English translation | `e28ceca51ea671561a36b4c2c31bc9ed832519e241b34d6909d00669e4f58ee1` |

## Why the known embedding results do not give the pair

The decisive distinction is between an injection of a multiplicative semigroup into a group and an isomorphism onto the multiplication of a ring that embeds in a division ring. In the latter case the image of the nonzero elements, with zero adjoined, is closed under the addition of that division ring.

* **Embedding in a group.** A. A. Klein, [Rings nonembeddable in fields with multiplicative semigroups embeddable in groups](https://doi.org/10.1016/0021-8693%2867%2990070-1), and A. J. Bowtell, [On a question of Mal’cev](https://doi.org/10.1016/0021-8693%2867%2990071-3), J. Algebra 7 (1967), 100–125 and 126–139, give the classical separation. L. A. Bokut’, [On a problem of Mal’tsev](https://doi.org/10.1007/BF00971649), Siberian Math. J. 10 (1969), 706–739, separates group embeddability from simultaneous invertibility in an overring. See also the [1969 Russian volume](https://gdz.sub.uni-goettingen.de/id/PPN394039319_0010), in particular the introductory statements at pp. 246–250, 744–745 and 800–801.
* **What the separations establish.** Bokut’s [1987 survey](https://doi.org/10.1070/RM1987v042n04ABEH001443) and [P. M. Cohn’s review](https://zbmath.org/0632.16001) distinguish domains, domains whose nonzero elements embed in a group, those whose nonzero elements become units in a common overring, and those embeddable in a division ring. The proper inclusions concern the properties of individual rings. Neither adjoining formal inverses nor forming a group algebra makes the original image with zero closed under addition. Passing to the generated subring generally introduces further elements.
* **Matrix criteria and factorization.** The adjacent Problem 1.103 is marked solved by Cohn. His [Free Rings and Their Relations](https://zbmath.org/0232.16003) (1971) and [Free Ideal Rings and Localization in General Rings](https://doi.org/10.1017/CBO9780511542794) (2006) give the weak algorithm, factorization theory and criteria for homomorphisms to division rings. Matrix ideals involve sums. Factorization up to similarity does not specify which individual products agree after relabelling factors. For example, the two products $(1+ab)a$ and $a(1+ba)$ must still coincide after transport. È. G. Koshevoĭ’s [1966 paper on multiplicative semigroups](https://zbmath.org/0201.36201) concerns factorization inside proper prime ideals of weak Bézout rings. It supplies no comparison of all products across such a pair.
* **Group algebras.** N. Mghirbi and S. Douglas, [arXiv:2611.36189v1](https://arxiv.org/abs/2611.36189v1), Theorem A, construct group algebras that are domains and admit no division ring embedding in specified characteristics. Their obstruction uses a nontrivial group element killed by every map to the units of a division ring in that characteristic. It does not exhibit an isomorphism onto the multiplication of an embeddable domain. In our pair the only unit is one, by the additive degree and the ground field $\mathbb F_2$.

### The step that gives surjectivity and equality of products

The comparison in [Sections 3–5](PAPER.pdf#page=3) is the additional ingredient. In a filtered algebra with the two-term property, a bordered matrix describes an element built from selected representatives. Two such descriptions of the same element yield a solution of

$$
 XA+BY=0,\qquad vA=v',\qquad Bu'=u .
$$

First normalize the degrees of both unknowns. If a nonscalar entry remains, split all rows and columns attaining the least positive degree gap. The actual pivot entry must be retained, since its reduction to exactly zero is what puts a new remainder back in the span of the allowed corrections. At termination one of the original representatives would be expressible by lower-degree factors, a contradiction. Consequently binary comparison matrices suffice. They transfer equality under the chosen bijection of representatives. The inverse formula for joining two borders and induction on degree independently give coverage of **every** element on both sides. The rank obstruction for one ring alone would not answer Mal’cev.

## Wehrung’s question and the earlier general disproof

F. Wehrung, [Is addition definable from multiplication and successor?](https://doi.org/10.1515/forum-2024-0245), Forum Math. 37 (2025), no. 4, 1233–1252, [Zbl 1581.16019](https://zbmath.org/1581.16019), [arXiv:2405.08364v3](https://arxiv.org/pdf/2405.08364v3), §1.1 and §11.4. Wehrung calls a map preserving products and successor a **brachymorphism**. The unrestricted question also appears as [MathOverflow 478169](https://mathoverflow.net/questions/478169), 4 September 2024.

There was already a general counterexample before this work. The [Left to Solve record](https://lefttosolve.com/p/mo-478169) points to [open-math-agents PR 224109](https://github.com/lefttosolve2/open-math-agents/pull/224109), submitted by @AaronChapman and merged on 8 December 2026. The [file at the merge commit](https://github.com/lefttosolve2/open-math-agents/blob/e9b3b9b5581efa7dcbff5ef8a875a35beacc1d86/proofs/mo-478169.lean) credits @pmaster. This is a dated prior record, without a claim about the first discovery date. The proof uses a valuation and a Schur complement. Its map is

$$
 \mathbb F_2\langle X,Y\rangle \longrightarrow
 \mathbb F_2[\epsilon]/(\epsilon^2),\qquad
 a\longmapsto\operatorname{aug}(a)+d(a)\epsilon .
$$

The target has four elements and a nonzero element of square zero. Its reduction to the field is the additive augmentation, since the earlier construction takes both generators to zero in the first coordinate. It therefore supplies neither a bijective map between domains nor the scalar witness below. The absence of an answer on the MathOverflow page would have been misleading.

Here the **same** multiplicative equivalence used for Mal’cev can be chosen to preserve successor and to violate additivity on the free generators. For the empty-word map $\pi$ on the second ring, $g=\pi\circ f$ on the free algebra satisfies $g(X)=g(Y)=0$ and $g(X+Y)=1$. This is the test of §11.4, Problem 2 **over the binary field**, in all degrees. It is not a claim for an arbitrary field. Related public searches include a [degree-five computation](https://github.com/FlareZ123/sniper/commit/b088fbd224a39a9f5341b894702ef94fbb10e759) and [scalar-field reductions](https://github.com/FlareZ123/sniper/commit/960714b2cfe8c8d61144e20623f39002e51f743a). We make no priority claim for the general disproof.

The external [statement](https://lefttosolve.com/api/problems/mo-478169) uses $1+x$. The theorem `Malcev.not_always_additive` matches its negation directly. The other two statements `strong_pair` and `bijective_brachymorphism` give the right-successor identity and failure of additivity explicitly. The proof project imports no solution from Left to Solve.

## Search coverage and access limits

The queries included Malcev, Mal’cev, Mal'tsev, Мальцев, Dniester, Dnestr, Днестровская тетрадь, the pair of terms “1.104” and “Dniester”, “isomorphic multiplicative semigroups”, “изоморфными мультипликативными полугруппами”, “division ring”, “skew field”, “multiplicative monoid”, “2-fir”, “weak algorithm”, “free associative algebra”, “brachymorphism”, “Wehrung”, “2405.08364” and “478169”. Searches also followed citations and checked nearby results irrespective of the problem number.

| Source | What was checked |
|---|---|
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/e7cc25ef7907e85531f9d50f775cf9f341359c46) and GitHub | Source tree, [issues and pull requests](https://github.com/google-deepmind/formal-conjectures/issues?q=Malcev+OR+Dniester), global code, issues, PRs, commits and repository searches. No matching Mal’cev statement located. A problem about group embeddability alone is different. |
| [Left to Solve](https://lefttosolve.com/), [Palomar](https://palomar-registry.org/) | Solved feed of 66,778 records, indexed Dniester and division ring questions, Palomar ring theory entries and search API. The positive prior hit for Wehrung is described above. |
| [Nilradical](https://nilradical.ai/) and [alunik/kourovka-lean](https://github.com/alunik/kourovka-lean/tree/65eafd745000fab01a7d73759f66fc9b88544efb) | Group embedding and ring references, checked separately from the primary Dniester text. |
| [Erdős Problems](https://www.erdosproblems.com/), [teorth/erdosproblems](https://github.com/teorth/erdosproblems/tree/2bb9b0a7fc35e6881f7eed1b60e5d6178bda84f9), [Erdős Problem A Day](https://erdosproblemaday.com/) | The main site returned HTTP 403. Checked the [15 December 2026 capture](https://web.archive.org/web/20261215133922/https://www.erdosproblems.com/), an [older all-problems capture](https://web.archive.org/web/20250809150817/https://www.erdosproblems.com/all), the GitHub index, board and submissions. |
| [arXiv](https://arxiv.org/), [zbMATH](https://zbmath.org/), [OpenAlex](https://openalex.org/), [Crossref](https://www.crossref.org/) | English and Russian variants, historical and current literature, reviews and citing works. The closest positive matches are distinguished above. |
| [DataCite](https://commons.datacite.org/) and [Zenodo](https://zenodo.org/) | Both general DOI searches and the [Zenodo client feed](https://api.datacite.org/dois?client-id=cern.zenodo&query=titles.title:%22Dniester%22) were checked. The Dniester results found concerned 1.27, 2.34, 2.70, 2.104, 3.32, 3.38, 3.72 and 3.105. In particular 2.104 is a different problem. Direct requests to Zenodo returned HTTP 403. |

One broad title merited an extra check. T. T. Huynh, [On the Embedding of Noncommutative Domains into Division Rings](https://doi.org/10.5281/zenodo.23607794), has no abstract in the [DataCite record](https://api.datacite.org/dois/10.5281/zenodo.23607794). [OpenAlex](https://openalex.org/W7223473502) indexed the full text. Its full-text filter returned the record for “division” and no record for “semigroup OR monoid OR Dniester”. The PDF itself could not be inspected, and broader supplementary OpenAlex searches hit the shared rate limit. This item is a metadata and index check only.

The checks above distinguish the scope of the results located. They cannot certify that no other proof exists.
