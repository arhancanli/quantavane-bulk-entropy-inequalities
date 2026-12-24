# Which entropy inequalities pass from bulk matter to the boundary?
### In the graph model the complete set of n-party holographic inequalities passes only for n ≤ 4

**Arhan Canli** (Quantavane). Preprint, version 3.0, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

**Credit.** The conjectures of Akers, Hernández-Cuenca and Rath ([arXiv:2108.07280](https://arxiv.org/abs/2108.07280), Section 5) were refuted first, in the graph model, by **Yifeng Li** ([doi:10.5281/zenodo.25553826](https://doi.org/10.5281/zenodo.25553826), 23 December 2026, with proofs in Lean 4): Conjecture 1 with a four-party state, which covers every n ≥ 4; Conjecture 2 for n = 5 with a state of 76 qutrits; and Conjecture 3 for k = 5 in the reading in which its range of n is not empty. The refutation is Li's. What we add to it is n = 3 in Conjecture 1, every n ≥ 6 in Conjecture 2, a proof by hand for all n ≥ 5, and the consequences for Conjecture 3. The step that two of n + 2 sites get the same label is Li's, and so is the use of star graphs for the united sites (for n = 5). The question for a single inequality goes back to Akers, Engelhardt, Penington and Usatyuk ([arXiv:1912.02799](https://arxiv.org/abs/1912.02799), Section 4.3); in the graph model Li's examples answer it in the negative. We also ask which single inequalities do pass.

## The question
In quantum gravity with a holographic boundary, the entropy of a boundary region is the least value of area plus entropy of bulk matter. The areas alone obey special inequalities, such as monogamy of mutual information. An inequality *passes* if it holds for boundary regions whenever it holds, with strong subadditivity (SSA), for all disjoint bulk regions. A bulk region is a union of sites; the qudits on one site are never separated.

## Results
All statements are about the graph model of a fixed slice.

**Main result (complete in 3.0; n = 5 is Li's). Conjecture 2 is true for n ≤ 4 and false for every n ≥ 5.** For every n ≥ 5 there is a stabiliser state on n + 2 bulk sites such that after every grouping of the sites into n parties and a purifier the entropies are the minimal cuts of a graph. So the bulk obeys every n-party holographic inequality, known or unknown, for all disjoint regions that are unions of sites. On the boundary the toric inequality of type (3, ℓ) of Czech, Shuai, Wang and Zhang ([arXiv:2309.15145](https://arxiv.org/abs/2309.15145)) fails by exactly log p, with ℓ = n − 2 for odd n and ℓ = n − 3 for even n. The proof is by hand and the same for all n. For even n the violated inequality has n − 1 parties; it is one of the n-party inequalities, but we do not show a violated one that needs all n parties. With more free sites the same inequality gives more: even all inequalities for up to 13 parties in the bulk do not imply all five-party inequalities on the boundary.

1. **A finite criterion.** One free bulk region decides whether an inequality passes. This is a finite list of linear programs.
2. **Three parties, complete.** Sums of mutual informations pass trivially. Every other valid inequality is, up to a factor, −I₃ + Σ c_ij I(i:j) ≥ 0 with c_ij ≥ 0 over the six pairs of {A, B, C, O}. It passes exactly if Σ c ≥ 1, or if in each of the four triangles the largest weight is at least the sum of the other two. Monogamy passes, as was known. But I₃ ≤ t [I(A:B) + I(A:C) + I(B:C)] fails for every 0 < t < 1/3. For t = 1/7 an explicit state of 14 qutrits shows it.
3. **Ingleton's inequality passes**, also with hyperedges. This is inequality (5.1) of arXiv:2108.07280.
4. **The cyclic inequalities pass for 3, 5 and 7 parties and fail for every odd number of parties from 9 on.** The proof for 3, 5 and 7 is half a page. For the failure there is one explicit state: 268 qudits of dimension 7 on 11 bulk sites. It obeys all cyclic inequalities, of every length, for all disjoint bulk regions. On the boundary the 9-party inequality would need 723 ≥ 724, so it fails.
   Why 9: the boundary may use a free bulk region for any independent set of vertices of an n-cycle. The bulk inequality controls the sets with (n−1)/2 vertices. In a 9-cycle the set {0, 3, 6} is the first one that cannot be enlarged to such a set.
5. **Five parties.** Of the five new classes of inequalities, two pass and three fail, with explicit states, even if the bulk obeys all five-party inequalities. One of the three (F4) is Li's.

Consequences for the three conjectures. (The source lists them without numbers: 1 is for a single n-party inequality, 2 for the complete set of n-party inequalities, 3 for sets with different numbers of parties.)
- Conjecture 1 is true for n = 2 and false for every n ≥ 3 (n ≥ 4: Li).
- Conjecture 2 is true for n ≤ 4 and false for every n ≥ 5 (n = 5: Li).
- Conjecture 3, if n_k ≥ k is required, is true for k ≤ 4, with largest n_k = 2, 2, 4, 4 for k = 1, 2, 3, 4, and false for every k ≥ 5 (k = 5: Li).

The positive results carry over from graphs to the minimum of area plus entropy on one fixed slice, with a cutoff (Section 5).

## Limits
- Time-dependent geometries are not covered.
- The counterexamples are states and graphs. The qudits on one site are never separated; if they could be regions of their own, a GHZ state would already violate monogamy in the bulk. We know no local matter fields with such entropies.
- Nothing here says that a holographic theory violates monogamy.
- For a violation at order G^0 the areas alone must saturate the inequality at order 1/G; competing surfaces need not have equal areas. Section 7 gives a geometry with this property for the state of result 4 (a wormhole with three horizons and seven copies of AdS, violation log 7). It is an argument with stated assumptions, not a proof.
- The states are not claimed to be small. For general n the state of the main result is explicit only up to a multiplicity, for which we have a crude bound. For n = 5, 6, 7, 8 there are explicit states of 1235, 2976, 10397 and 23994 qudits, checked by a program.
- We have not found the main result for n ≥ 6 or results 1 to 5, apart from monogamy and F4, in earlier work. Searched on 23 and 24 December 2026: citing papers on INSPIRE, arXiv titles of October to December 2026, Zenodo, HAL, DataCite, Crossref, GitHub, hexagonmath.org. OpenAlex answered one query and refused the others; Semantic Scholar and OSF refused all. Of Li's record we read the version of 23 December, 10:34 UTC, and searched the version of 21:03 UTC for statements on more than five parties. So the search is not complete.

## How each statement is proved
| Statement | Proof | Program |
|---|---|---|
| **Theorem 9 (every n ≥ 5)**, Lemma 12, Proposition 13 | by hand; uses the validity of the toric inequality from arXiv:2309.15145 | `check_five_or_more.py` (tests of every step) |
| Explicit states for n = 5, 6, 7, 8 (Section 6.4) | computer, exact, from the state to the boundary | `check_state_n.py` |
| Theorem 1 (criterion), Proposition 8 (slice), Corollary 7 (conjectures) | by hand; Corollary 7 uses Li, earlier papers and Theorem 9 | none |
| Theorem 2, Corollary 3 (three parties) | by hand | `check_three.py` (a test), `check_states.py` (14 qutrits) |
| Theorem 4 (Ingleton) | 14 identities, printed in the paper | `check_certificates.py` |
| Theorem 5(a) (cyclic, 3, 5, 7), Theorem 10 (independent sets) | by hand | `check_cyclic.py`, `check_certificates.py` (tests) |
| Theorem 5(b) (cyclic, from 9 on) | boundary by hand; bulk by computer, exact, two programs, 58 808 464 instances | `check_enum.py` with `enum_cyclic.c`; `check_state9.py` |
| Theorem 6(a) (F1, F2 pass) | computer, exact: 56 identities for F1 | `check_certificates.py` |
| Theorem 6(b) (F3, F4, F5 fail) | computer, exact: explicit stabiliser states | `check_states.py` |
| Last paragraph of Section 6.4 (the cyclic inequality for nine parties) | by hand, except one matrix rank (1021), two programs | `check_stars9.py`; `check_rank.py` |
| Section 7 (geometry) | an argument with assumptions, not a proof | `check_wormhole.py` (the numbers) |

Statements 1 to 11 keep the numbers of version 2.0. Theorem 9, there for n = 9 only, now holds for every n ≥ 5; Lemma 12 and Proposition 13 are new.

Python 3.9 or newer, exact arithmetic only. `check_cyclic.py`, `check_enum.py`, `check_state9.py`, `check_rank.py`, `check_five_or_more.py` and `check_state_n.py` need numpy, `check_state_n.py` also python-flint, and `check_enum.py` a C compiler; the others need only the standard library. Each program ends with one line `RESULT ALL CHECKS PASSED`. Details are in `programs/README.txt`.

## Status
Not peer reviewed, and nobody outside the project has checked it. The proofs have not been formalized in a proof assistant. AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs and data files: MIT (`LICENSE-CODE`).
