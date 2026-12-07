DEAD END for (CF-block); DONE ring counterexample; new target (CF-block').

Let R_3(M) be three K_{9,M} books in a cycle, identifying one A-side vertex between consecutive books. For M=12,14,20:
- R_3(M) is 2-connected (nx.is_biconnected True) and F-free (SAT UNSAT 110-180 s; n=3M+24, e=27M).
- It has 9*3-3=24 distinct A-side vertices of degree M or 2M. For any fixed C choose M>C; 24>22 high-degree vertices, so no 22-set X works: (CF-block) fails.
- e=O(n) and W=Theta(M^2)=Theta(n^2): the ring satisfies the first branch of (CF-block') and does not refute W=o(n^2).

Why the ring is F-free while the two-book 2-sum contains F (SAT 0.03 s): the 2-sum shares two vertices, exactly the F 2-cut {a,s}; the ring shares only one vertex between consecutive books, so the 17+3 split cannot be realized. The F 2-cut explains the threshold.

New minimal target: (CF-block') Every 2-connected F-free graph with a codegree>=4 pair has e=O(n) or W=o(n^2). A counterexample would need e=omega(n) and W=Theta(n^2); the P_Q+book 2-sums (K_{9,12} or K_{2,4}) create F at Q=27, so the natural construction fails. No proof or counterexample to (CF-block') is claimed.
