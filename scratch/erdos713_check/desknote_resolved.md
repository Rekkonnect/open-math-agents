DONE: resolved the two open candidates; (CF) false, (CF-block) remains.

1. K_9 join I_M is F-free for every M. Let p_B be the number of B-vertices used as points and w_B as witnesses. A has 9 vertices, so p_A+w_A <=9 gives p_B+w_B>=13. There are no B-B edges, so every F-edge at a B-point goes to an A-witness and every F-edge at a B-witness goes to an A-point. Since F-points have degree 2 or 4 and F-witnesses degree 3, 2p_B <= 3(12-w_B) and 3w_B <= 4(10-p_B). The integer system 2p+3w<=36, 4p+3w<=40, p+w>=13 is infeasible for p=0..10. Hence F-free. It has a codegree-(M+7) pair, W=Theta(M^2), e=36+9M=O(n); it satisfies (CF) with X=the 9-clique, C=9.

2. K_{11,11} plus one vertex z: F iff z has at least 3 neighbours in one part. If z is unused, K_{11,11} cannot contain F (both parts 11<12). If z is a point, the remaining F has 9 points and 12 witnesses, which would need a 12-vertex host part; impossible. If z is a witness, the remaining F has 10 points and 11 witnesses, and z needs all 3 point-neighbours in one part. So degree-2 and split-degree-3 (2+1) extensions are F-free; 3-in-one-part creates F. Both candidates left open earlier are resolved.

3. The bridge counterexample to (CF) stands: P_Q disjoint-union K_{9,12} plus one bridge is connected, F-free, has a codegree>=4 pair, and violates (CF) for every fixed C. The 2-sum (2-connected gluing) of P_Q and K_{9,12} along two vertices is F-free at Q=9 (small-Q accident) but contains F at Q=27 for both tested pairs, so the natural 2-connected counterexample fails and (CF-block) survives it. The precise open lemma remains (CF-block); block decomposition gives (CF-block) => W=o(n^2).

No full proof of (CF-block) or W=o(n^2) is claimed.
