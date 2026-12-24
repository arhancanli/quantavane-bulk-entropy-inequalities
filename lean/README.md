# Lean 4 proof of Theorem 9 for entropy tables, without Step 3

Lean 4.35.0 (`lean-toolchain`), Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (`lakefile.toml`, `lake-manifest.json`).
No `sorry`, no `native_decide`, no added axiom. `EntAxioms.lean` prints the main statements, the definitions and the axioms they use:
`propext`, `Classical.choice`, `Quot.sound`.

**The theorems are about entropy tables, not about quantum states.** The paper shows by hand, in Step 3 of the proof of Theorem 9, that the bulk
table is the entropy table of a stabiliser state. That step is not formalised. Proved here is only that the table is a finite sum of tables of
GHZ states, Bell pairs and stars (`Built`).

**Credit.** The toric inequalities are a theorem of Czech, Shuai, Wang and Zhang ([arXiv:2309.15145](https://arxiv.org/abs/2309.15145)).
`EntToric` uses their contraction map: one marked vertex in each component that does not wrap the torus, and a parity bit. Which vertex is marked
is free (their Supplement C; Czech and Shuai, [arXiv:2501.17222](https://arxiv.org/abs/2501.17222), Section 3.2); here it is the first one in a fixed
order, as in Section 3.1 there, written as a leading position of the solutions of a linear system. The published proofs that we have read (the one above, and Bao, Furuya and
Naskar, [arXiv:2408.04741](https://arxiv.org/abs/2408.04741)) count loops; here the condition is checked with linear equations.
The method of proof by contraction is due to Bao, Nezami, Ooguri, Stoica, Sully and Walter ([arXiv:1505.07839](https://arxiv.org/abs/1505.07839)).
That a contraction map implies the inequality for minimal cuts (here `contraction`) was proved in Lean before by
[Dayawansa](https://github.com/KDayawansa/hec-facet-family), [Petkov](https://github.com/SamPetkov/hec-ladder-facets) and
[Stapleton](https://github.com/drakestapleton/omega-principia). Q4 of Stapleton is the toric inequality of type (3, 3); a text there
reports a contraction map for it that a program found and checked, not in Lean. We have not read all files there.
The search for earlier work is not complete; Section 6.5 of the paper lists what was not searched. Conjecture 2 was first refuted, for n = 5, by Yifeng Li
([doi:10.5281/zenodo.25553826](https://doi.org/10.5281/zenodo.25553826)) with proofs in Lean 4. The step that two of n + 2 sites get the same label is Li's.

## The statements

Tables, groupings, graphs and minimal cuts are those of Section 1.3 of the paper. The n + 1 labels are the n parties and the purifier.

`table_for_every_n`: for every n >= 5 there are a table S on n + 2 bulk sites and a weighted graph on the sites and the labels such that

* S is 0 on the empty set, has the same value on a set and its complement, and obeys strong subadditivity; it is `Built`;
* for every map of the sites to the labels the grouped table is a table of minimal cuts;
* for some odd l >= 3 and some grouping of the labels into l + 3 nonempty groups, the toric form of type (3, l) of the boundary table
  X -> min over W of S(W) + cut(W u X) is -1.

`nine` is the same with the parameters of Theorem 9: l = 2k + 1 >= 3, 1 <= f <= 3l, n = l + 1 + f.

`toric_general`: the toric inequalities (4) of arXiv:2309.15145 hold for all tables of minimal cuts, for all odd m = 2a + 1 and n = 2k + 1.

`conjecture_two_false`: for every n >= 5 there are a table S as above and a graph such that every linear inequality that is valid for all tables of
minimal cuts on the n + 1 labels holds for every grouping of S, and one of these inequalities fails for the boundary table. (Here the value -1 only
means that it is negative, because a valid inequality may be multiplied by a positive number. The normalised statement is `table_for_every_n`.)

These theorems have no hypothesis except n >= 5 or the ranges of the parameters. (`conjecture_two_fails` is an intermediate form that has the toric
inequalities as a hypothesis.)

## Table

| statement | Lean name (file) |
| --- | --- |
| tables, grouping, graphs, minimal cuts, boundary table | `IsTable`, `grouped`, `WGraph`, `IsRT`, `bdry` (EntDefs) |
| minimal cuts: grouping, sums, multiples >= 0, strong subadditivity | `IsRT.group`, `IsRT.add`, `IsRT.smul`, `IsRT.isTable` (EntDefs) |
| the table "Q against c" is a sum of Bell pairs minus a star; a star is a table of minimal cuts | `sepTab_eq`, `isRT_starQ` (EntForm) |
| coefficients of a linear form from its values on these tables | `co_eq_zero`, `co_pair` (EntForm) |
| Lemma 12, the pairs with value 0 (the value 2 on the free site and its partner is not included) | `theta_bell`, `J_bell` (EntFam) |
| Proposition 13 (a) | `kerA` (EntKerA) |
| the part of Proposition 13 (b) that Step 1 needs | `kerB` (EntKerB) |
| Step 1: after two sites are united the GHZ table is a real combination of the null tables | `key1`, `key2` (EntKerB), `in_span` (EntMain) |
| Step 2: every grouping of the bulk table is a table of minimal cuts | `exists_N` (EntMain) |
| Step 4: the boundary value -1 | `boundary_value`, `theta_bulk` (EntMain) |
| Theorem 9 for tables, with its parameters | `nine` (EntThm) |
| Theorem 9 for tables, every n >= 5; the case n = 5 | `table_for_every_n`, `table_for_five` (EntThm) |
| proof by contraction | `contraction`, `hd_of_steps` (EntContr) |
| the toric inequalities (4) of arXiv:2309.15145 for tables of minimal cuts | `toric_general` (EntToric) |
| Corollary 7 (2) for n >= 5, for tables | `conjecture_two_false` (EntToric) |

## Not in Lean

* Step 3 of the proof of Theorem 9: that the bulk table is the entropy table of a stabiliser state.
* That the boundary table is itself a table (symmetric, with strong subadditivity). It follows from these properties of S and of cuts, but no theorem here says it.
* That the n - l - 2 labels not used by the toric form are isolated.
* Conjecture 2 for n <= 4, where it is true, and parts (1) and (3) of Corollary 7.
* All other theorems of the paper, and the explicit states.

## Differences from the paper

* The matchings are arcs {j, ..., j+k-1} of the cycle (the edges in the order e_0, e_2, e_4, ...). The proof uses four properties of them (`Fam`).
* Proposition 13 (b) is used through coefficients only: at a set that contains an element of L other than the partner of the free site, and misses
  one, a form that vanishes on the null tables has a fixed multiple of the coefficient of J.
* Step 4 does not use strong subadditivity: the two weights are 2M + 6Mf and 2M, where M is a bound for |S|.
* The validity of the toric inequalities is proved (`toric_general`), not cited.

## To check

`./check.sh` prints the versions of Lean and Mathlib, searches the files for gaps, builds them, prints the statements and the axioms, and replays all
files with `leanchecker`, the checker that comes with Lean; it uses the same kernel as Lean. The last line is `RESULT ALL LEAN CHECKS PASSED`, or
`RESULT FAILED` with the reason and exit code 1. The workflow `lean.yml` runs the same script.

That the definitions are those of the paper was compared by the project only; nobody outside has checked it. The files were written with AI tools.
Licence: MIT (`../LICENSE-CODE`).
