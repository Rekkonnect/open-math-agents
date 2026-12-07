DEAD END / FRONTIER REPORT — Erdős 713(ii), unrestricted target remains open.

I did not prove or refute the target. The following routes were checked and did not close it:

1. OPEN REDUCTION TREE. R1.H2, R2.H2, R3.H1, R3.H2 and the deeper leaves (R1.H2.R1.H2.R1.H1/H2, R1.H2.R1.H2.R1.H2.R1/H2, R3.H1.R1.H1/H2, R3.H2.R1.H1/H2) were read in full. Every leaf is the open problem in different vocabulary: connected bipartite min-degree-2 cores with alpha in (3/2,5/3) and K33-free, or alpha in (5/3,2) with a degree>=4 vertex on both sides, plus minimality and dependent-random-choice side conditions. No leaf follows from the merged lemmas. R1.H2.R1.H1 (disconnected split) is already open PR #4036; not duplicated.

2. SIDE<=3 PACKAGE. The MBimrose side<=3 theorem is not merged into OMAReductions (no `side_three` in the repo), so it cannot be imported as a black box. Re-proving its 3000-line C4/C6/K33 classification was out of scope; instead the frontier was extended with theta(3,3) (see the DONE note).

3. K_{4,7} / ARS. The next degree-side family with both sides >=4 is K_{4,7} (and K_{s,t} for t > (s-1)!), exponent 7/4. The upper bound is available (merged degree-side/dependent-random-choice lemma), but the lower bound needs the Alon-Ronyai-Szabo norm graph: finite field F_{q^3}, norm to F_q, edge (a,b)~(c,d) iff N(a+c)=bd, K_{4,7}-freeness for t>3!=6. Mathlib has the norm API but the K_{4,7}-free algebraic lemma (norm fibers and the (s-1)! path bound) is a substantial independent formalization. Not done.

4. C8. ex(n,C8) is not known to be Theta(n^alpha): upper 5/4 (Bondy-Simonovits), lower 4/3 (generalized quadrangles / Moore bound). No exponent to pin, no counterexample.

5. DOUBLING/INTEGRALITY. The only correct general analytic lemmas are: n^a = O(n^b) implies a <= b (formalized), and integer-valued + IsEquivalent does NOT imply rationality (round(c n^alpha) is a countermodel). No fixed bipartite G with a provable exact q-scaling identity ex(qn,G)=q^p ex(n,G) was found.

6. COUNTEREXAMPLE SEARCH. No fixed bipartite G with a proved irrational exponent and positive equivalent exists in the literature checked (C8, K_{4,4}, Heawood, theta graphs all have unknown or rational exponents).

EXACT REMAINING GAP: a proof of R1.H2 / R2.H2 / R3.H1 / R3.H2, i.e. rationality for connected bipartite min-degree-2 cores in the (3/2,2) range, or a counterexample. The theta(3,3) theorem is a verified special case only. A mechanical next step is generalizing the Bukh-Tait counting from 3 to t paths (theta(3,t), infinite family, exponent 4/3); the larger next target is K_{4,7}/ARS (exponent 7/4).

ARTIFACT AND VERIFICATION: scratch/ii_deep/RESULT.md and Theta33Final.lean in worktree erdos713-ii-deep; commits on worker/erdos713-ii-deep; all claims kernel-checked with only propext, Classical.choice, Quot.sound.
