# Six- and seven-sets with no four pairwise disjoint members

**Javi Lopez** · 15 December 2026 · [How to cite](CITATION.cff) · External peer review pending

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Six-sets in Lean](formal/Completo.lean) · [Seven-sets in Lean](additional/Conclusion.lean) · [Restricted case from 31](additional/Remate31.lean) · [Guide to the proofs](formal/LEEME.md)

**The result in one example.** From 25 people, how many different groups of six can you list if every choice of four groups must include two with someone in common? The maximum is **102,487**. Choose three people and list every group containing at least one of them. Every optimal list arises this way. If every choice of three people must miss at least one group, the answer drops to **100,947**. Then every optimal list consists of all the groups of six among a fixed set of 23 people.

We prove two all-n cases of [Erdős Problem 1020](https://www.erdosproblems.com/1020) with four forbidden disjoint sets. Write r for the size of one set and n for the number of labelled points. A triple covers a family if it meets every member. The additional covering restriction requires that every triple miss some member.

| n | Maximum for six-sets | Maximum when no triple covers |
| --- | ---: | ---: |
| 24 | 100,947 | 100,947 |
| 25 | 102,487 | 100,947 |
| 26 | 129,283 | 123,096 |
| n ≥ 27 | C(n,6) − C(n−3,6) | C(n,6) − C(n−3,6) + 1 − C(n−9,5) |

For n < 24 the entire sixth layer is allowed in the ordinary problem. For n ≥ 25 its only maximizers are the families of all six-sets meeting a fixed triple. In the restricted problem the only type at 24 or 25 points consists of all six-sets on a fixed set of 23 points. From 26 points on, take all six-sets meeting a fixed pair L. Add a six-set E disjoint from L, then all six-sets containing a fixed point c outside L and E and meeting E.

### Seven-sets

The ordinary maximum for seven-sets is C(n,7) for n < 28, C(27,7) at n = 28, and C(n,7) − C(n−3,7) for n ≥ 29. At n = 28 the extremizers are complete families on 27 points. At n ≥ 29 they consist of all seven-sets meeting a fixed triple.

| n | Maximum for seven-sets | Maximum when no triple covers |
| --- | ---: | ---: |
| 28 | 888,030 | 888,030 |
| 29 | 902,980 | Between 888,030 and 902,979 |
| 30 | 1,147,770 | Between 1,109,011 and 1,123,629 |
| 31 | 1,445,535 | 1,391,272 |
| 32 | 1,805,076 | 1,730,464 |
| n ≥ 33 | C(n,7) − C(n−3,7) | C(n,7) − C(n−3,7) + 1 − C(n−10,6) |

The last formula and the construction using a fixed pair L apply from n = 31. The intervals for 29 and 30 refer only to the **additional cover restriction**. This paper leaves these two restricted maxima undecided. The ordinary maxima are exact for both sizes.

### Where the two constructions cross

The clique has size K = C(4r−1,r). The family of all r-sets meeting a fixed triple has size D(n) = C(n,r) − C(n−3,r). In both ranks D(n) first exceeds K at **n = 4r+1**. It stays ahead because D(n+1) − D(n) = C(n,r−1) − C(n−3,r−1) > 0 for n ≥ 4r. This gives the two branches of the conjectured maximum.

| r | K | D(4r) | D(4r+1) | Between the bounds below | Frankl's bound applies from |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 100,947 | 80,332 | 102,487 | **25 ≤ n ≤ 38** | n = 39 |
| 7 | 888,030 | 703,340 | 902,980 | **29 ≤ n ≤ 45** | n = 46 |

At n = 4r, a uniformly random partition into four r-sets contains at most three members of the family. Averaging gives [Kleitman's bound](https://www.erdosproblems.com/1020) of ¾ C(4r,r) = K. At the other end, [Frankl's Theorem 1.1 (2013)](https://doi.org/10.1016/j.jcta.2013.01.008) gives D(n) as the maximum for n ≥ (2s+1)r − s = 7r−3, where s = 3 is the matching number allowed here.

The two highlighted ranges are covered by this proof and fall between those classical bounds for the ordinary problem. This comparison does not establish priority for each value. The paper discusses an earlier [announcement for n = 29](https://czupor.me/research/erdos-matching-29-point-case/). See also the [provenance notes](#priority-and-provenance) on a broader claim.

### Counts and stability

The paper counts labelled maximizers and families in specified upper layers. For example, on 25 points there are exactly **2300 C(102487,m) + 300 C(100947,m)** families of m six-sets with no four pairwise disjoint members, for every m ≥ 100800. A binomial coefficient with bottom index exceeding its top index is zero. On 30 points we count all families of at least 1,123,630 seven-sets. This covers the top 24,141 admissible sizes. On 31 points we count all families of at least 1,391,272 seven-sets. Exactly 15,966,779,400 families of that size have no covering triple.

For ranks 3 to 6 we determine the sharp uniform constants for distance to a union of three stars. For a relaxation on an ordered ground set, the optimizer is unique. The sum of the absolute deviations from that optimizer is at most 200 times the loss of objective value, for every n. At n = 4r we only need the constraints on partitions and on lists consisting of four copies of the same set. For this weaker program we prove a quadratic stability estimate for every positive r. The optimal factors at ranks 3, 4, 5, 6 and 7 are 187/37, 7, 9, 11 and 13. The paper does not settle the matching conjecture in full generality.

## Statements to inspect

* For a statement close to the example, see [StatementCheck in Completo](formal/Completo.lean). Give any four indices a group each. Some two indices must have a person in common. Repeated groups cause no problem since each group has six members. The lemmas `overlap_iff` and `no_three_iff` relate these conditions to the matching and cover predicates. The theorems `six_sets` and `six_restricted` state greatest attainable sizes.
* [Cierre](formal/Cierre.lean) gives Four.erdos_1020_6_4 in the [reference formulation](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean), whose range starts at n = 23. Four.erdos6 includes the smaller values.
* [Completo](formal/Completo.lean) gives Four.frankl_kupavskii, Four.six_table, Four.six_pair and Four.six_classification. The last theorem writes out the extremal families in both directions. It imposes no shiftedness assumption. Four.conjecture_three additionally requires a matching of size three as in equation (21) of [Frankl and Kupavskii](https://arxiv.org/abs/1607.06122v2). The values and maximizers do not change.
* [PreguntaJung](formal/PreguntaJung.lean) answers the equality question in the final paragraph of Section 7 of [Jung's paper](https://doi.org/10.5281/zenodo.25082789). With the cover restriction on five-sets, every maximizer at n = 22 consists of all five-sets using at least two of a distinguished seven points. The only type from n = 23 on is the corresponding two-centre Hilton–Milner construction.
* [Articulo](formal/Articulo.lean) and [Corolarios](formal/Corolarios.lean) give the sharp distance bounds, equality conditions and counts near the complete example. [Exactitud](formal/Exactitud.lean) deals with arbitrary real weights under the ordered list constraints. [DistanciaTotal](formal/DistanciaTotal.lean) proves Four.LP.global_stability.
* [Cuadratica](formal/Cuadratica.lean) proves the bound for all ranks at n = 4r. [FactorParticion](formal/FactorParticion.lean) proves Four.LP.optimal_partition for the reduced program. [TestigoDoce](formal/TestigoDoce.lean) verifies the exceptional rank-three construction. The lower bounds are specific to the reduced program.
* [Conclusion](additional/Conclusion.lean) gives the ordinary formula and equality cases for seven-sets, the restricted result at 28 and from 32, and the two counts at 30 and 31.
* [Remate31](additional/Remate31.lean) lowers the restricted threshold from 32 to 31, counts every maximizer at 31, and extends the count on 30 points by 5,577 sizes. See [the guide](additional/README.md) for the finite check on 29 points and [CuentasTotales](additional/CuentasTotales.lean) for the count on 25 points.

## Reproduction

### Public Lean build

[Rank-seven statements and axioms](ci/results/49543757657/rank-seven.txt) · [All 539 axiom queries](ci/results/49543757657/all-axioms.txt) · [Build inventory](ci/results/49543757657/build.json) · [Summary](ci/results/49543757657/summary.txt)

All 20 jobs in the [public run](https://github.com/Javilop/erdos-1020-six-sets/actions/runs/49543757657) passed on 15 December 2026 at [commit 2191758](https://github.com/Javilop/erdos-1020-six-sets/commit/2191758237a9c33f36eb29c2670edd63911321a3). The Lean sources match [v1.0.0](https://github.com/Javilop/erdos-1020-six-sets/releases/tag/v1.0.0). Each of the 15 rank-seven declarations checked in the final job uses only `propext`, `Classical.choice` and `Quot.sound`. The four files above are unmodified copies of the `axiom-report` artifact.

The [GitHub Actions workflow](.github/workflows/lean.yml) rebuilds the 1,502 project modules from source. It uses the official Lean 4.33.1 release, the pinned Mathlib dependencies and the upstream library cache. No project objects are reused from earlier runs. Jobs share compiled modules within one run. The build checks their source and object hashes before using them.

The final job compiles [Conclusion](additional/Conclusion.lean) and [Remate31](additional/Remate31.lean), then replays both modules with `leanchecker`. It prints the types and axioms of `Four.Article.seven_literal`, `Four.Article.erdos_1020_7_4`, `Four.Article.seven_cases` and all twelve theorems in `Remate31`. The run summary contains the axiom lists. The `axiom-report` artifact also includes the full project inventory. The separate local procedure below replays every module.

[Erdős Problem a Day](https://erdosproblemaday.com/submission/h3tfed) independently rebuilt the ordinary rank-six result. Its 15 December 2026 review marked that case verified and left rank seven, the covering variant and the counts unchecked. This is a partial result on #1020. The general conjecture remains open.

### Local checks

Use Python 3.11 or later with assertions enabled. Start at the package root.

For a first check with the Python standard library alone, run the critical 25-point calculation.

    python3 -B cuatro/criterio.py 6 cuatro/k4r6m.txt.gz

Compare the output with [criterio6m.txt](cuatro/criterio6m.txt). The checker accounts for 177,100 sets in 23,653 profiles. It verifies all 58,347 weighted rows. The minimum reported slack is zero **after** reserving 500,000 units per set. This gives the factor 200 for shifted families in this base case. Sections 4–7 of the paper explain how the rows and induction work. The separate Lean proof covers every n.

For the full set of arithmetic checks, run

    python3 -B check.py --files
    python3 -B check.py

The second command includes the first. It compiles the three C++17 checkers and one C++20 checker in a temporary directory, runs the Python checks, compares the results with the stored outputs, tests 435 corrupted inputs and regenerates the large Lean declarations for comparison. The two sets of additional certificates can be checked separately with `python3 -B seven/reproduce.py` and `python3 -B link/reproduce.py`. [A separate enumeration](cuatro/model_audit.py) checks matching and cover conditions, sizes, distances to the union of three stars and relabelling counts for 118 concrete candidate families. It is a check on the examples. The formal proof establishes that the lists of maximizers are exhaustive. The compiler must support signed 128-bit integers. All these checks run offline. The mathematical proof in Lean uses no external oracle, numerical solver or unverified input file.

Install Elan and use a clean copy. From the repository root, the following commands fetch the needed Mathlib cache and check the **ordinary rank-six result**. This shorter build includes 79 project modules, with no dependency on the auxiliary cover-restriction tables.

    cd formal
    lake exe cache get $(cat MathlibModules.txt)
    LEAN_NUM_THREADS=2 lake build +Cierre
    python3 -B cotejar.py

The initial fetch needs network access. The last command checks the three reference definitions against an exact upstream revision. It is optional and can also read a directory containing Finite.lean and 1020.lean. In a shell without command substitution, use `lake exe cache get` to fetch the full Mathlib cache.

For a clean build of the **entire paper**, start in the `formal` directory with the dependencies installed. Use a fresh working directory.

    work="$(mktemp -d)"
    lake env python3 -B verify_lean.py --jobs 2 --build "$work/base"
    lake env python3 -B negative_lean.py --build "$work/base"
    lake env python3 -B replay_lean.py --jobs 2 --build "$work/base"
    lake env python3 -B ../additional/audit.py --jobs 2 --base "$work/base" --build "$work/extra"

The [base project](formal/LEEME.md) has 706 modules. [The extension](additional/README.md) adds 796, for **1,502 distinct Lean modules**. Each module is compiled and then replayed by Lean's own kernel against its imports. This can take hours. The PDF uses Tectonic and TeX Gyre Pagella.

The included [build record](verification.json) and [additional record](verification7.json) identify the source files, dependencies, axiom queries and verification passes by SHA-256. The file check verifies that these records agree with this copy. Repeat the Lean runs to check the proofs independently.

## Priority and provenance

[Henry Chan Jung, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25082789), 11 December 2026, already gives the ordinary and restricted maxima for five-sets. The restricted classification there goes through 21 points. Our calculations also establish the classification from 22 points on.

The ordinary rank-five bound also follows from two earlier contributions by jaredsaintaubin to [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/252876) and [the rank-five certificate](https://github.com/lefttosolve2/open-math-agents/pull/253987). Our proof includes it as an induction base. Section 33 and [ks53.py](antecedentes/ks53.py) record the other route. The optional script checks the earlier source as data using its SHA-256 digest. The main formal proof has no dependency on that source.

A broader formula appears in [Blinovsky, Lemma 1](https://arxiv.org/pdf/1402.1505v4#page=2) and was already stated in the first version in 2014. We could not justify the reduction to one-step weights in that paper. [Precedente](formal/Precedente.lean) checks its numerical implication and two finite observations. [The reading note in Spanish](antecedentes/Blinovsky.md) explains the scope of these observations. We make no claim to disprove that lemma.

For a related count of missing members with two fixed centres, see Sven Benson’s [first case](https://github.com/Svyable/500/pull/93) and [both regimes](https://github.com/Svyable/500/pull/102). Section 26 uses a three-centre inequality where the blocking sets and the members may have different sizes.

The shift module adapts work by Daniel-Antoniu Bence-Muk under the included MIT notice. The definitions from Formal Conjectures retain their Apache 2.0 notice. See the references in the manuscript for original results and methods. OpenAI Codex developed the proofs, computations, formalizations and draft under the direction of Javi Lopez. External peer review is pending. This package makes no claim of historical priority.

## Citation and licenses

Javi Lopez (2026). *Six- and seven-sets with no four pairwise disjoint members*. Working paper, version 1.0.0. [Archived manuscript at AIRR](https://airr.science/papers/ARR-2026-0GVZZ1QN729CJ8KD/versions/v1/).

Please identify the version or commit when citing a calculation. The [citation file](CITATION.cff) gives the preferred reference to the paper. No peer review or journal acceptance is implied.

* [CC BY 4.0](LICENSE-DATA) applies to the manuscript, explanatory notes and original standalone numerical material where applicable.
* [MIT](LICENSE) applies to the original verification software and Lean proofs as code.
* [Third-party notices](THIRD-PARTY-NOTICES.md) identify the MIT- and Apache-licensed material reused here.
