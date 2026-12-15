# Proofs for seven-sets and exact counts

The root of this supplement is [Remate31.lean](Remate31.lean). It imports [Conclusion.lean](Conclusion.lean) for the ordinary result, then adds the restricted case on 31 points. Its theorems use the namespace `Four.Article`. The hypotheses used during the reduction are discharged there. The assertion for every rank and matching number in Erdős Problem 1020 remains outside the scope of this paper.

| Statement | Theorem or module |
| --- | --- |
| The ordinary value in the formulation of Formal Conjectures | `erdos_1020_7_4` |
| The same problem written as a greatest attainable size | `seven_literal` |
| Equality for n ≥ 29 and the number of equality cases for every n | `seven_cases`, `seven_population` |
| Maximum under the cover restriction and all equality cases from 31 | `value_from31`, `classify_from31` |
| Frankl and Kupavskii with matching number exactly three | `three_from31` |
| Sharp minimum loss with four marked points | [PromedioMarcas](PromedioMarcas.lean), `Four.Next.MarkSharp.optimal` |
| Counts for the top layers | `labelled30`, `labelled31`, `count_from31`, [CuentasTotales](CuentasTotales.lean) |
| The two values at 32 points and the number of restricted maximizers | `numbers32` |

## The finite step

[The two certificates](../seven/certificados) concern shifted families on 29 points. The exterior sets avoid the first three points. With zero-based labels, the case split uses the seven-set P = {5, 6, 13, 14, 19, 20, 25}.

* [PresentResult](PresentResult.lean) proves an upper bound of 900,928 when P is present.
* [AbsentResult](AbsentResult.lean) proves an upper bound of 902,979 when P is absent and some exterior member is present. The strict step is in [MargenTestigo](MargenTestigo.lean).
* `finite29` combines these implications using [FronteraSiete](FronteraSiete.lean). In the case of just one exterior, the separate count of missing members suffices. The construction meeting a fixed triple has size 902,980.

The two branches share 33 grid files and one file for the strict inequality. Together they use 612 distinct modules. A further 32 carry the counting and reduction arguments. [Conclusion](Conclusion.lean) brings the total at this stage to 645.

### The restricted boundary on 31 points

[The link certificates](../link/certificados) concern shifted six-uniform families on 29 points. They do not require seven-uniformity. With U = {3, 4, 5, 6, 11, 12} present, the size is at most 220,650. [LinkHighResult](LinkHighResult.lean) handles the presence of Y = {3, 4, 9, 10, 15, 16}, and [LinkLowResult](LinkLowResult.lean) handles the absence of Y together with the presence of U.

[PrefijosBase](PrefijosBase.lean), [PrefijosMedia](PrefijosMedia.lean) and [HuecosSiete](HuecosSiete.lean) formalize the lower bounds from seven marked points. [Exceso31](Exceso31.lean) combines the deletion and link deficits. [Remate31](Remate31.lean) discharges both hypotheses, using the ordinary result and the two link certificates. The 143 generated modules and eight further files bring the total to 796. The theorem `restricted_upper30` also reduces the upper bound without a covering triple at 30 points to 1,123,629. The theorem `labelled30` gives the count for every larger size. The ordinary threshold for the three-star classification is 29, and the proved threshold for the restricted formula is 31.

## Reproduction

The [root guide](../README.md) gives complete commands, including the base build. For the arithmetic and source generation alone, run the following from the repository root.

    python3 -B seven/reproduce.py
    python3 -B link/reproduce.py

The first command enumerates 1,560,780 individual sets, verifies the profile tests and expanded row inequalities and checks that both implementations reject 24 corrupted inputs. It also regenerates 611 Lean sources and two JSON receipts. The second command rechecks 85,377 rows for the auxiliary rank-six case on 29 points, tests 26 altered inputs and regenerates 143 Lean sources and two more receipts. Use `--mode tables` to skip generation, `--mode sources` to run only the generation, and `--sanitize` to add undefined-behaviour checks with a compatible C++ compiler. The link checker uses C++20.

For the additional Lean proofs, first run a clean base build and replay. From the `formal` directory, with the same shell variable `work` as in the root guide, run

    lake env python3 -B ../additional/audit.py --jobs 2 --base "$work/base" --build "$work/extra"

Set `--jobs` to the number of simultaneous Lean processes your machine can sustain. Both compilation and replay can need several GiB per process. Start with two and check memory use before raising it. More processes help only when the modules have independent imports.

Use a new directory for the extension. To resume an interrupted process after it has shut down cleanly, use the same command with `--resume`. It checks the source, dependencies, completed objects and logs. A process killed without cleanup may leave a lock. In that case use a fresh directory. The lower-level [driver](verifySplit.py) also supports split jobs. The one-directory command rechecks every additional source from scratch.

Compilation checks the proof terms. Kernel replay reads the resulting Lean object files against their declared imports. Both use the same Lean kernel. The published checksums refer to the author's build. Different platforms can produce different object files. Reproduction compares sources, pinned dependencies, selected statements and axiom reports, without requiring the author's compiled files.

For a quick integrity check of this part, run `python3 -B additional/audit.py` from the repository root. This checks the recorded evidence against the supplied sources. The full command above is needed to run Lean.
