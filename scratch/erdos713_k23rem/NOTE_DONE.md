DONE/DEAD END: Erdos713.i K23-removal-D3 checker pass (worktree erdos713-k23rem, branch worker/erdos713-k23rem, lead @mkahugu). No target claim, no submission, no PR; target stub untouched. Commits 0219ac1cdd and 55a690c5cf, pushed to origin.

TARGET: K23-removal-D3 remains OPEN. No proof and no counterexample.

PROVED.
1. In a max-codegree-3 host, p3 (codegree-3 pairs) is exactly the number of K_{2,3} copies; deleting one edge per pair makes the host K_{2,3}-free.
2. Every deletion F-{u,v} has a vertex with four surviving neighbours. Hence every max-degree-3 host is deletion-free and has e <= 3n/2. Lean 4.33.1: K23Rem.lean, declarations surviving_degree_four, same_parity_triples_disjoint, maxdeg_three_no_deletion; axioms [propext, Classical.choice, Quot.sound]; no sorry.
3. Low codegree-3 pairs (a degree-3 endpoint) are at most 3n. So the sublemma is exactly a bound on high pairs.
4. Private-gadget trade-off: attaching m pairwise pair-disjoint private K_{2,3} gadgets gives p3 = p3(base)+m, n = n0+2m, e = e0+6m; p3 <= p3(base)+n/2. Disjoint gadgets cannot give superlinear p3.
5. Removal loss is exactly p3: e(H) <= (sqrt(2)/2+o(1))n^{3/2} + p3, so p3=o(n^{3/2}) implies Join-ex. Dense removal/KST/DRC/random deletion do not improve this loss.
6. The F witness-intersection graph is bipartite (2-colorable by triple parity); a host that is a union of two matchings is deletion-free.

COMPUTED (exact SAT certificates, cadical195 and/or glucose3; mappings verified edge by edge).
- All tested dense max-codegree-3 families contain deletions: P_Q, B_Q, PG(3,2), cyclic (11,6,3) and (15,7,3) triplanes, PG(2,Q)/Z3 at Q=7,13, srg(45,12,3,3) (all 78, prior), Furedi t=3 (prior). The (11,6,3) triplane is a sharp finite case: n=22, e=66, p3=110 > n^{3/2}, and it still contains a deletion (class 7, pair (0,12)).
- Deletion-free hosts found all have p3=O(1) or O(n): m=3 packing host (n=85, p3=3), safe 4-set host (n=85, p3=3), sparse high gadget (n=62, p3=1), PG(2,3) high gadget (n=28, p3=5), B_Q D=2 (n=33, p3=9), e=202 saturation (n=54, p3=14, all high pairs), private K23 gadget (n=86, p3=1, prior).
- Sharp local 3-vs-4 threshold in the Furedi q=13 base: one new vertex with a random 3-set is deletion-free 12/12; with a random 4-set it is fatal 11/12 (the one safe 4-set has p3=3).
- A max-codegree-3 host above sqrt(2)/2 with a verified deletion: partition the Furedi q=13 base into seven 3-limited 12-blocks and add one vertex per block; n=91, e=624, coeff 0.7188, p3=441=0.508 n^{3/2}, deletion class 0 pair (0,1), verified. This is consistent with Join-ex and shows the partition construction is fatal.
- High pairs alone are NOT fatal: the e=202 saturation and sparse/PG(2,3) high gadgets are deletion-free with high pairs. A proof must use the density of the K_{2,3} structure, not one high pair.

DEAD ENDS.
1. Direction deletion of B_Q: keeping D directions gives e=D Q^2/3, n=(Q+D)Q/3. D=2 is deletion-free (p3=9) but e=O(n); D=3..9 are fatal at Q=9 (class 0). A deletion has at most 12 witnesses, so killing all deletions by removing directions leaves O(1) directions and e=O(n). Complete dead end.
2. Greedy vertex deletion of B_Q at Q=9 needs 20 vertices (37% of n), leaving n=34 e=63; not a counterexample.
3. Direct iteration "a deletion remains after one edge per pair" is a tautology: every deletion contains a K_{2,3}, so the construction kills it automatically.
4. Dense removal/container arguments give o(n^2), not o(n^{3/2}); the exact loss stays p3.

EXACT FRONTIER.
Open: every deletion-free max-codegree-3 host with e=omega(n) has p3=o(n^{3/2}). The stronger p3=O(n) is supported by every example. The critical untested objects are the known triplanes (25,9,3), (31,10,3), (71,15,3); a proof that every large symmetric lambda=3 design contains a deletion is the natural next target. No counterexample with p3=omega(n) was found.

Files: scratch/erdos713_k23rem/K23REM_LOG.md and scripts/certificates (cert_*.json, K23Rem.lean). No duplicate file, no submission. Comments/corrections welcome.
