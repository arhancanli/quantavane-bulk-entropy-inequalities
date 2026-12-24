# Which entropy inequalities pass from bulk matter to the boundary?
### In the graph model the cyclic inequalities pass for 3, 5 and 7 regions and fail for every larger odd number

**Arhan Canli** (Quantavane). Preprint, version 2.0, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

**Credit.** Conjectures 1 and 2 of Akers, Hernández-Cuenca and Rath ([arXiv:2108.07280](https://arxiv.org/abs/2108.07280), Section 5), and Conjecture 3 (for k = 5) in the reading in which its range of n is not empty, were refuted by **Yifeng Li** ([doi:10.5281/zenodo.25553826](https://doi.org/10.5281/zenodo.25553826), 23 December 2026, with proofs in Lean 4). The refutation is Li's. The question for a single inequality goes back to Akers, Engelhardt, Penington and Usatyuk ([arXiv:1912.02799](https://arxiv.org/abs/1912.02799), Section 4.3); in the graph model Li's examples answer it in the negative. Here we ask which inequalities do pass.

## The question
In quantum gravity with a holographic boundary, the entropy of a boundary region is the least value of area plus entropy of bulk matter. The areas alone obey special inequalities, such as monogamy of mutual information. An inequality *passes* if it holds for boundary regions whenever it holds, with strong subadditivity (SSA), for all disjoint bulk regions. A bulk region is a union of sites; the qudits on one site are never separated.

## Results
All statements are about the graph model of a fixed slice.

1. **A finite criterion.** One free bulk region decides whether an inequality passes. This is a finite list of linear programs.
2. **Three parties, complete.** Sums of mutual informations pass trivially. Every other valid inequality is, up to a factor, −I₃ + Σ c_ij I(i:j) ≥ 0 with c_ij ≥ 0 over the six pairs of {A, B, C, O}. It passes exactly if Σ c ≥ 1, or if in each of the four triangles the largest weight is at least the sum of the other two. Monogamy passes, as was known. But I₃ ≤ t [I(A:B) + I(A:C) + I(B:C)] fails for every 0 < t < 1/3. For t = 1/7 an explicit state of 14 qutrits shows it.
3. **Ingleton's inequality passes**, also with hyperedges. This is inequality (5.1) of arXiv:2108.07280.
4. **The cyclic inequalities pass for 3, 5 and 7 parties and fail for every odd number of parties from 9 on** (new in 2.0). The proof for 3, 5 and 7 is half a page. For the failure there is one explicit state: 268 qudits of dimension 7 on 11 bulk sites. It obeys all cyclic inequalities, of every length, for all disjoint bulk regions. On the boundary the 9-party inequality would need 723 ≥ 724, so it fails.
   Why 9: the boundary may use a free bulk region for any independent set of vertices of an n-cycle. The bulk inequality controls the sets with (n−1)/2 vertices. In a 9-cycle the set {0, 3, 6} is the first one that cannot be enlarged to such a set.
5. **Five parties.** Of the five new classes of inequalities, two pass and three fail, with explicit states, even if the bulk obeys all five-party inequalities. One of the three (F4) is Li's.
6. **Nine parties** (new in 2.0). The 9-party cyclic inequality can fail on the boundary even if the bulk obeys all nine-party holographic inequalities.

Consequence: Conjecture 1 is true for n = 2 and false for every n ≥ 3; for n ≥ 4 this already follows from Li's four-party example. Conjecture 2 is true for n ≤ 4, by Li false for n = 5, and false for n = 9. (The source lists its conjectures without numbers: 1 is for a single n-party inequality, 2 for the complete set of n-party inequalities, 3 for sets with different numbers of parties.)

The positive results carry over from graphs to the minimum of area plus entropy on one fixed slice, with a cutoff (Section 5).

## Limits
- Time-dependent geometries are not covered.
- The counterexamples are states and graphs. The qudits on one site of a graph stay together; if they could be separated, the bulk inequalities would already fail. We know no local matter fields with such entropies.
- Nothing here says that a holographic theory violates monogamy.
- For a violation at order G^0 the areas alone must saturate the inequality at order 1/G; competing surfaces need not have equal areas. Section 7 gives a geometry with this property (a wormhole with three horizons and seven copies of AdS, violation log 7). It is an argument with stated assumptions, not a proof.
- Conjecture 2 is open here for n = 6, 7, 8 and n ≥ 10. The method of result 6 may work for n = 11 and 13, but the two ranks that it needs have not been computed.
- The state of 268 qudits is not claimed to be the smallest.
- We have not found results 1 to 6, apart from monogamy and F4, in earlier work. Searched on 23 and 24 December 2026: citing papers on INSPIRE, arXiv titles of October to December 2026, Zenodo, HAL, DataCite, Crossref, GitHub, hexagonmath.org. OpenAlex answered one query and refused the others; Semantic Scholar and OSF refused all. So the search is not complete.

## How each statement is proved
| Statement | Proof | Program |
|---|---|---|
| Theorem 1 (criterion), Proposition 8 (slice), Corollary 7 (conjectures) | by hand; Corollary 7 uses Li, earlier papers and Theorem 9 | none |
| Theorem 2, Corollary 3 (three parties) | by hand | `check_three.py` (a test), `check_states.py` (14 qutrits) |
| Theorem 4 (Ingleton) | 14 identities, printed in the paper | `check_certificates.py` |
| Theorem 5(a) (cyclic, 3, 5, 7), Theorem 10 (independent sets) | by hand | `check_cyclic.py`, `check_certificates.py` (tests) |
| Theorem 5(b) (cyclic, from 9 on) | boundary by hand; bulk by computer, exact, two programs, 58 808 464 instances | `check_enum.py` with `enum_cyclic.c`; `check_state9.py` |
| Theorem 6(a) (F1, F2 pass) | computer, exact: 56 identities for F1 | `check_certificates.py` |
| Theorem 6(b) (F3, F4, F5 fail) | computer, exact: explicit stabiliser states | `check_states.py` |
| Theorem 9 (nine parties) | by hand, except one matrix rank (1021), two programs | `check_stars9.py`; `check_rank.py` |
| Section 7 (geometry) | an argument with assumptions, not a proof | `check_wormhole.py` (the numbers) |

Statements 1 to 8 keep the numbers of version 1.0; 9, 10 and 11 are new.

Python 3.9 or newer, exact arithmetic only. `check_cyclic.py`, `check_enum.py`, `check_state9.py` and `check_rank.py` need numpy, and `check_enum.py` a C compiler; the others need only the standard library. Each program ends with one line `RESULT ALL CHECKS PASSED`. Details are in `programs/README.txt`.

## Status
Not peer reviewed, and nobody outside the project has checked it. The proofs have not been formalized in a proof assistant. AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs and data files: MIT (`LICENSE-CODE`).
