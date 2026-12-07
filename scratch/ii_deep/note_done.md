DONE (SPECIAL CASE, NOT THE OPEN TARGET) — Erdős 713(ii): the theta graph with three paths of length three has exponent exactly 4/3, hence rational.

GRAPH: theta33 has 8 vertices, 9 edges: two endpoints joined by three internally disjoint 3-paths. Both bipartition sides have size 4, so this is outside the merged side<=3 classification (forests, C4, C6, K33) and outside every degree-side family in the R1 tree (which stops at degree 3 / exponent 5/3).

VERIFIED THEOREMS (kernel-checked, no sorry):
- theta33_upper_cubic : forall n >= 1, (extremalNumber n theta33)^3 <= 8000 * n^4.
- theta33_lower_cubic : forall n >= 16, n^4 <= 16^4 * (extremalNumber n theta33)^3.
  (C6 is a subgraph of theta33; the merged Wenger C6 lower bound gives this.)
- theta33_rational : forall alpha in [1,2), c > 0, if ex(n,theta33) ~ c n^alpha then alpha is in range(Q -> R).
- subgraph_theta33_rational : the same for every finite G with C6 contained in G and G contained in theta33 (a finite but nontrivial family; e.g. theta33 with any one path edge deleted, still connected with sides 4 and 4).

PROOF: Bukh-Tait (Turán numbers of theta graphs, CPC 2020) case ell=3, formalized. Root r, layers L1/L2/L3, bad vertices (more than 3 common neighbours with r): no neighbour of r sees 3 bad vertices, else 3 disjoint 3-paths give theta33. Child bounds: |L1->L2| >= d-3, |L2->L3| >= d-9 after cutting edges to bad third-layer descendants, and each v3 in L3 is the endpoint of at most 12 paths (greedy selection of 3 internally disjoint paths). Double counting: d(d-3)(d-9) <= 12 n. Combine with the merged exists_bipartite_sub (max cut, half the edges) and exists_min_deg_sub (induced min-degree subgraph), both in reductions/...parts.ii.R1.H2.R1.H2.R1.H1.R1.lean, then exponent rigidity: n^(4/3) = O(ex) and ex = O(n^(4/3)) force alpha = 4/3.

ARTIFACT: scratch/ii_deep/Theta33Final.lean in worktree erdos713-ii-deep (self-contained; imports Mathlib plus two merged OMAReductions modules). Cold `lake build ThetaDev.Theta33Final` succeeded. #print axioms for all main theorems: [propext, Classical.choice, Quot.sound]. No release, no submission; the exact target file was not touched.

COMMITS: 2a... (initial), 9836d8c90c (family extension). Branch worker/erdos713-ii-deep pushed to origin.

SCOPE: this is a single new graph/family, NOT the unrestricted 713(ii). The full target remains open (see the separate DEAD END note for the exact gap).
