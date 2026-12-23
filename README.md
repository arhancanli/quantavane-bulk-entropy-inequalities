# Which entropy inequalities pass from bulk matter to the boundary?
### A finite criterion, three parties, and Ingleton's inequality

**Arhan Canli** (Quantavane). Preprint, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

**Credit.** Conjectures 1 and 2 of Akers, Hernández-Cuenca and Rath ([arXiv:2108.07280](https://arxiv.org/abs/2108.07280), Section 5), and Conjecture 3 (for k = 5) in the reading in which its range of n is not empty, were refuted by **Yifeng Li** ([doi:10.5281/zenodo.25553826](https://doi.org/10.5281/zenodo.25553826), 23 December 2026, with proofs in Lean 4). The refutation is Li's. The question for a single inequality goes back to Akers, Engelhardt, Penington and Usatyuk ([arXiv:1912.02799](https://arxiv.org/abs/1912.02799), Section 4.3); in the graph model Li's examples answer it in the negative. Here we ask which inequalities do pass.

## The question
In quantum gravity with a holographic boundary, the entropy of a boundary region is the least value of area plus entropy of bulk matter. The areas alone obey special inequalities, such as monogamy of mutual information. An inequality *passes* if it holds for boundary regions whenever it holds, with strong subadditivity (SSA), for all disjoint bulk regions.

## Results
All statements are about the graph model of a fixed slice.

1. **A finite criterion.** One free bulk region decides whether an inequality passes. This is a finite list of linear programs.
2. **Three parties, complete.** Sums of mutual informations pass trivially. Every other valid inequality is, up to a factor, −I₃ + Σ c_ij I(i:j) ≥ 0 with c_ij ≥ 0 over the six pairs of {A, B, C, O}. It passes exactly if Σ c ≥ 1, or if in each of the four triangles the largest weight is at least the sum of the other two. Monogamy passes, as was known. But I₃ ≤ t [I(A:B) + I(A:C) + I(B:C)] fails for every 0 < t < 1/3. For t = 1/7 an explicit state of 14 qutrits shows it.
3. **Ingleton's inequality passes**, also with hyperedges. This is inequality (5.1) of arXiv:2108.07280.
4. **The cyclic inequalities for 3, 5 and 7 parties pass.** For 9 parties our argument leaves 3 of 512 cases open.
5. **Five parties.** Of the five new classes of inequalities, two pass and three fail, with explicit states, even if the bulk obeys all five-party inequalities. One of the three (F4) is Li's.

Consequence: Conjecture 1 is true for n = 2 and false for every n ≥ 3; for n ≥ 4 this already follows from Li's four-party example. Conjecture 2 is true for n ≤ 4 and, by Li, false for n = 5.

The positive results carry over from graphs to the minimum of area plus entropy on one fixed slice, with a cutoff (Section 5).

## Limits
- Time-dependent geometries are not covered.
- The counterexamples are states and graphs. The qudits on one site of a graph stay together; if they could be separated, the bulk inequalities would already fail. No geometry with such bulk matter is constructed.
- Nothing here says that a holographic theory violates monogamy.
- Nothing is shown for the cyclic inequalities with 9 or more parties, or for Conjecture 2 with n ≥ 6.
- We have not found results 1 to 5, apart from monogamy and F4, in earlier work. Searched on 23 and 24 December 2026: citing papers on INSPIRE, arXiv titles of October to December 2026, Zenodo, HAL, DataCite, Crossref, GitHub, hexagonmath.org. OpenAlex, Semantic Scholar and OSF refused our queries, so the search is not complete.

## How each statement is proved
| Statement | Proof | Program |
|---|---|---|
| Theorem 1 (criterion), Proposition 8 (slice), Corollary 7 (conjectures) | by hand; Corollary 7 uses Li and earlier papers | none |
| Theorem 2, Corollary 3 (three parties) | by hand | `check_three.py` (a test), `check_states.py` (14 qutrits) |
| Theorem 4 (Ingleton) | 14 identities, printed in the paper | `check_certificates.py` |
| Theorem 5 (cyclic) | by hand up to 30 exact identities | `check_certificates.py` |
| Theorem 6(a) (F1, F2 pass) | computer, exact: 56 identities for F1 | `check_certificates.py` |
| Theorem 6(b) (F3, F4, F5 fail) | computer, exact: explicit stabiliser states | `check_states.py` |

Python 3.9 or newer, standard library only, integers and fractions only. Each program ends with one line `RESULT ALL CHECKS PASSED`. Details are in `programs/README.txt`.

## Status
Not peer reviewed, and nobody outside the project has checked it. The proofs have not been formalized in a proof assistant. AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs and data files: MIT (`LICENSE-CODE`).
