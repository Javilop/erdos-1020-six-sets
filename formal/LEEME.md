# Reading and checking the Lean proofs

Start with [Completo.lean](Completo.lean). Its imports cover all 705 other modules in the base. Labels start at zero. In the formalization the family is a finite set of finite subsets of Fin n. A forbidden matching is a subfamily of four pairwise disjoint members. The problem permits an empty family. Uniformity is stated separately from the prohibition of a matching.

This guide covers the 706-module base. The other 796 modules belong to [the extension](../additional/README.md). Its root, [Remate31.lean](../additional/Remate31.lean), covers the proofs for seven-sets and the exact counts of all families in specified upper layers. The [full build instructions](../README.md) cover both parts.

## Mathematics

For the most direct reading, see the namespace StatementCheck in [Completo.lean](Completo.lean). `overlap` quantifies over functions assigning a group to each of four indices. For some two distinct indices there must be a person in both groups. `no_three` asks that every choice of at most three people miss some group. The theorems `six_sets` and `six_restricted` use `IsGreatest`, which includes attainment. The equivalences are proved in the same file.

| Part of the paper | Lean entry points |
| --- | --- |
| Ordinary maximum for every n and the four ranks | Textos.ordinary. Compare Enunciado and Cierre with the reference source. |
| Ordinary equality | Textos.ordinary_equality above 4r, Borde.boundary_clique at 4r and NumeroOrdinario.count_ordinary for the labelled counts. |
| Cover restriction | Lectura.coveredOut defines the supremum. Articulo.restricted_matching gives a maximum with a witness and all equality cases. Completo.frankl_kupavskii also compares it with every candidate in Conjecture 3 of Frankl and Kupavskii. Saturadas proves that every maximal family has three disjoint members in this range. Completo.conjecture_three gives the result also for matching number exactly three. |
| Stability | Estabilidad.preliminary proves the factor 200 for shifted families and the general gap under the cover restriction. Articulo.sharp_stability proves sharp constants for arbitrary families. FactorReal translates the cross-multiplied rational bounds into the assertion for every real constant in Completo.real_factor. Completo.real_equality explicitly treats the attained minimum. Corolarios.stability_equality treats equality. |
| Enumeration | Recuento.labelled_count uses a unique support. Rango25.layers25 specializes it at n = 25. This module imports no calculation for 26 points with six-sets. Rango25.count25 and Rango25.second25 give 300 and 30,284,100 respectively. Numero counts the models. Completo.restricted_counts gives their number at the extremum. |
| Relaxation | Envolvente.Local states the constraints on real weights. Indicador relates the program to indicator vectors. CotasLP covers the distance estimate, CensoReal and ExtremoReal the boundary, and Exactitud.exact_local every n. DistanciaTotal.global_stability and DistanciaTotal.partition_stability give the quantitative estimates for every n and at the partition size. The proof through MargenParticion independently gives the coarser factor 91 at n = 4r. |
| Partitions at n = 4r | Tasa.PartitionTests requires just the box bounds, partition sums and fourfold test. Cuadratica.polynomial_stability holds at all ranks. CasiCompleta.near_ratio is the lower example omitting the penultimate point. TestigoDoce treats rank three. FactorParticion.optimal_partition gives the sharp real constants through rank seven. |
| Symmetrization and 2,750 rows | Franjas through CuatroFranjas give the orbit sizes and joint averages. Cuaderno to Ejecutar turn the row checks into inequalities between total losses and weights. Partir2 through Partir6 apply these checks. For rank seven the data and two checks are split across Recibos7, Inicio7 and Salida7 to bound memory use. Recreate these eight sources with `python3 -B ../cuatro/partition.py --compare . --selftest`. |

The first dotted component in this table is the source file. The table uses declarations in the namespaces Four and Four.LP. See [Axiomas.txt](Axiomas.txt) for their fully qualified names. The compiled results are relative to Lean 4.33.1 and the Mathlib revision in lake-manifest.json.

## Verification

The ordinary case needs only `lake build +Cierre` after obtaining the dependencies. The main entry points below give successively different scopes of verification. Their module counts include imports within the project and exclude Mathlib.

| What to check | Command inside formal | Project modules |
| --- | --- | ---: |
| Six-sets, ordinary problem and equality for n ≥ 25 | `lake build +Cierre` | 79 |
| Sharp factors in the partition program | `lake build +FactorParticion` | 181 |
| Equality question for five-sets | `lake build +PreguntaJung` | 219 |
| Restricted count and near-maximum structure at 25 points | `lake build +Rango25` | 319 |
| Base through rank six, plus the partition results | `lake build +Completo` | 706 |

Only one checkout is needed. The counts overlap. A Lake build reuses earlier results in the same project. To fetch the cache for the 22 direct Mathlib imports and their dependencies, run `lake exe cache get $(cat MathlibModules.txt)` in a POSIX shell. The command `lake exe cache get` without arguments fetches the whole Mathlib cache.

For a separate clean check, the commands below use the same toolchain and dependency cache. Run from this directory. The output path must be new. A path outside this source tree is recommended.

    work="$(mktemp -d)"
    python3 -B verify_lean.py
    lake env python3 -B verify_lean.py --jobs 2 --build "$work/clean"
    lake env python3 -B negative_lean.py --build "$work/clean"
    lake env python3 -B replay_lean.py --jobs 2 --build "$work/clean"

The first check compares source digests, the import closure, disallowed placeholders and the declared axiom report. The build reads pinned Git revisions and cached dependencies from .lake/packages and compiles fresh local sources in dependency order. A pre-existing package directory can be passed explicitly with --packages. Use the same one throughout. Pins, logs, SHA-256 digests and completed modules are recorded in the output directory. If a trusted build was interrupted cleanly, use --resume with the same arguments. No compiled file from another version of this project is required.

The mutation test runs two positive controls, including a change to an irrelevant masked bit. Eight negative controls change a profile, multiplier, reference, orientation, credit, cap, hypothesis or conclusion. The ordinary leanchecker replay rechecks each module against its imports. This is a separate pass of the Lean kernel. It is not a second implementation of type theory. Neither successful computation nor an axiom report guarantees that the statements express the intended mathematics. Please check the definitions and quantifiers.

[The build record](../verification.json) records the source digest, build and replay results, and control outcomes. The release checks include the SHA-256 of the distribution archive, the Lean and leanchecker binaries, and the dependency revisions and Git trees used on the test machine. This is a record of one run. Object digests and diagnostic text can depend on the platform. Anyone with the sources can produce a new record, so the file alone cannot establish priority or verify the proof. For a fresh run compare the source and axiom digests and verify success in both passes.

## From the tables to closed terms

[reconstruct.py](reconstruct.py) runs the generators in a fresh temporary directory and compares their output byte for byte with 500 submitted Lean files. It needs the sibling directory cuatro and the standard Python library. Run it from this directory with `python3 -B reconstruct.py`. Do not invoke the generators directly in the proof directory.

The main arithmetic checks include eight ordinary tables and 43 tables with membership conditions. The formal proof uses the four ordinary tables with suffix m, a rank-two construction and 35 conditional tables. In eight branches the stronger Plus certificates and the support argument suffice. The eight earlier tables are retained for independent comparison. The translation makes implicit comparisons explicit, raising the number of conditional rows from 673,377 to 689,251. The verifier derives the bounds from the translated rows inside Lean. The generation procedure is outside the logical assumptions.

The included notices cover the upstream definitions and the shift code. The optional [source comparison](cotejar.py) may read a local directory as its only argument.
