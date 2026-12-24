Programs for "Which entropy inequalities pass from bulk matter to the boundary? In the graph model the complete set
of n-party holographic inequalities passes only for n <= 4" (Arhan Canli, Quantavane), version 3.1
https://github.com/arhancanli/quantavane-bulk-entropy-inequalities

Python 3.9 or newer, exact arithmetic only. Programs 1, 2, 3, 7 and 9 need only the standard library, 4, 5, 6, 8, 10 and 11 also numpy, 11 also
python-flint, 5 a C compiler.
Run them inside this folder; each needs less than two minutes. Programs 1 to 3 are those of version 1.0, 4 to 9 of
version 2.0; 10 and 11 of version 3.0. Version 3.1 has the same programs; its Lean files are in ../lean.
The last line is RESULT ALL CHECKS PASSED, or the number of failed checks and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Each program contains controls: wrong statements that it has to reject.

1. python3 check_certificates.py            data: certificates.json, inequalities.json
   Theorems 4, 5 and 6(a). The program only adds up the rows that are listed in the data file and compares the sum with the form
   required by Theorem 1(b). It searches for nothing. Ingleton: 14 identities for 32 choices. Cyclic inequalities for 3, 5 and 7
   parties: 4, 8 and 18 identities for 8, 32 and 128 choices; since version 2.0 this is a check of Theorem 5(a), which has a proof by hand. F1: 56 identities for 128 choices.
   Controls: a changed weight, a changed choice, a missing term, strong subadditivity alone, negative weights.

2. python3 check_states.py                  data: states.json, inequalities.json
   The state of 14 qutrits (Theorem 2) and the three states of Table 2 (Theorem 6(b)). The program builds the stabiliser generators of
   each block, checks that they commute and are independent, computes the entropies of all regions as ranks, checks strong
   subadditivity and all bulk instances of all eight classes of five-party inequalities, and evaluates the boundary value.
   python3 check_states.py 0 checks the first state only; 1, 2, 3 the others. The state for F4 is an example of our own; the failure of
   F4 was shown by Yifeng Li, doi:10.5281/zenodo.25553826, with a much smaller state. In the program and its output "sites" counts
   qudits; in the paper a site is one of the regions b, A, B, ..., O, and its qudits are never separated.
   Controls: monogamy fails in the bulk of the first state; an altered table, an altered tableau and a code that is not a perfect
   tensor are rejected.

3. python3 check_three.py
   Theorem 2 and Corollary 3, which are proved by hand in the paper; this is a test. The identity of the first half for seven affinely
   independent weights (it is affine in the weights), the construction of the second half for 40 random weights with all 1024 bulk
   instances, and Corollary 3 for six values of t.
   Controls: weights without a strict triangle, a wrong identity, the 14-qutrit state for t = 1/8.

4. python3 check_cyclic.py
   Theorem 10, Lemma 11 and Theorem 5(a), which are proved by hand: tests of all identities on random integer tables for n = 5, 7, 9, of the
   graph with contact areas, of the maximal independent sets for n = 3 to 19, and of the rule for empty parties up to n = 21.
   Control: two empty parties side by side do not give back the inequality for nine parties.

5. cc -O3 -shared -fPIC -o libenum.so enum_cyclic.c ; python3 check_enum.py                data: state9.json
   Theorem 5(b), bulk: the cyclic inequalities for 3, 5, 7 and 9 parties on all 58 808 464 groupings of the 11 sites into nonempty groups.
   Control: the GHZ state alone gives -1.

6. python3 check_state9.py                                                               data: state9.json
   Theorem 5(b), written separately: entropies of the blocks from ranks of Reed-Solomon codes over GF(7), strong subadditivity, the same
   groupings in another form, the boundary entropies and the sides of the inequality for n = 9, 11, .., 21.
   Controls: the GHZ state alone, and states with one perfect tensor left out, violate the bulk inequalities.

7. python3 check_stars9.py                                                               data: stars9.json
   Section 6.4, last paragraph (cyclic inequality for nine parties): 1021 stars with J = 0 and I(b:O) = 0, tables of rank 1021 modulo 1000003.
   Controls: a dependent table does not raise the rank, two other tables do; a star with J different from 0 is recognised.

8. python3 check_rank.py 9 3 3 3
   The same rank, written separately: finds its own stars and computes the rank modulo 32749 in another elimination order.

9. python3 check_wormhole.py                                                             data: state9.json
   Section 7 and the contact areas of Section 6.3: the violation is -1 for equal areas from 11 on and for large unequal areas that obey the
   triangle inequalities; the areas alone saturate the inequality; random entropies of fields on the wormhole cancel. It checks the numbers of
   Section 7, not its physical assumptions. Control: areas without a triangle give no violation.

10. python3 check_five_or_more.py
   Theorem 9 for every n from 5 on, Lemma 12 and Proposition 13, which are proved by hand: tests of every step. The facts on matchings and sides
   (length 3 to 15); Lemma 12 for all triples; Proposition 13 as a matrix rank for lengths 3, 5, 7; step 1 as a statement on spans, for all pairs
   of sites (n = 5, 6, 7) and for two free sites with all choices of the second triple for length 3 and four choices for length 5; step 4 for n = 5, .., 13 with one five-party inequality
   and for n = 7, .., 10 with a seven-party one. Controls: a wrong partner, a form without the free site, and the null tables of one free site
   alone are rejected.

11. python3 check_state_n.py [n ...]                                                     data: inequalities.json
   The explicit states for n = 5, 6, 7, 8 of Section 6.4, written separately and without Proposition 13. Entropies from ranks of Reed-Solomon
   codes; for every pair of sites an exact decomposition of the united table into stars and Bell pairs with positive coefficients, checked on
   every region; the boundary table as the minimum over all sets of sites; for n = 5 also all eight classes of five-party inequalities for all
   6^7 maps. The program uses Bell pairs in place of the edges of a free site; the boundary table is the same.
   Controls: without the GHZ state there is no violation; the GHZ state alone violates the bulk inequalities.
