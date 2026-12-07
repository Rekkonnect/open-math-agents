DONE upgrade to #1657526: (CF-block) is definitively false for every fixed C.

R_3(22) is F-free (SAT UNSAT 154 s). Any F copy in R_3(M), M>=22, uses at most 22 B-vertices; relabel the used B-vertices injectively into the 22 B-vertices of each book of R_3(22). This gives an F copy in R_3(22), contradiction. Hence R_3(M) is F-free for all M>=22. For any fixed C choose M>C with M>=22; R_3(M) is 2-connected, F-free, with 24 A-side vertices of degree M or 2M >C, so no 22-set X works. (CF-block) is dead.

The ring has e=27M=O(n), W=Theta(M^2)=Theta(n^2), so it satisfies the first branch of (CF-block') and does not refute W=o(n^2). The new precise target is:
(CF-block') Every 2-connected F-free graph with a codegree>=4 pair has e=O(n) or W=o(n^2).
A counterexample would need e=omega(n) and W=Theta(n^2); the P_Q+book 2-sums (K_{9,12} or K_{2,4}) create F at Q=27, so the natural construction fails. No proof or counterexample to (CF-block') is claimed.
