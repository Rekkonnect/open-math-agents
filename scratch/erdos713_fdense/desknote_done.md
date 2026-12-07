DONE: Erdos713 FDENSITY checker pass (commit 8a4d065b16, branch worker/erdos713-fdensity pushed).

1. The literal full-linear-space density lemma in WCHECK_LOG 3.3 is FALSE. Two infinite full-linear-space families (t=4):
   NP(v,c): one line L of size v-c, all other pairs 2-point lines.
   NP4(v,c,k): NP plus k pairwise disjoint 4-lines in the outlier set R (c=sqrt v, k=c/4).
   Both have b=o(v^2), e=omega(v), a line of size >=4, are not near-pencils, and are F-free at t=4. Reason: all long lines are pairwise disjoint; one line hosts at most t/2=2 triples, while F needs six triples with the connected 8-edge pattern P. Both have t-fold coefficient -> 0, so they are harmless for W-ext but refute the stated reduction. NP(v,sqrt v) and NP4 at v=102400: b/v^2 ~ 0.0031, e/v ~ 640, long-line coefficient ~0.0124 -> 0.

2. The correct high-W statement is the dense-coefficient long-line lemma, and it is PROVED (modulo the standard K_{3,3} supersaturation/removal lemma):
   Fix t>=2, c>0. For a partial linear space of lines of size >=3 with v points, b lines, e incidences, t-fold graph n=v+tb, E=te, if E >= c n^{3/2} then for v >= v0(c,t) the graph contains F. No full-linear-space, b=o(v^2), or near-pencil hypothesis.
   Proof: identity 2I = sum_p r_p^2 - e and Cauchy give b=Theta(v), e=Theta(v^{3/2}); big lines (>=10) have N=Theta(v), I=Theta(v^2); remove O(log v) large pencils losing o(v^{3/2}) incidences, leaving max r_p=o(N); positive-density line-intersection graph contains a rainbow K_{3,3} by supersaturation (bad copies are o(N^6)); the rainbow K_{3,3} lifts to F using two private points on the two degree-2 lines (lines size >=10). The lifting is Lean-checked: scratch/erdos713_fdense/FDense.lean, axioms [propext, Classical.choice, Quot.sound], no sorry.

3. Frontiers: the density-lemma gap is closed. W-ext still needs (a) the high-W core extraction/trade-off for arbitrary F-free graphs with W=Theta(m^2), (b) the 4-lemma exact-core transfer to an arbitrary extremal host, (c) cross-outside/interface. Line-book gap clarified: a single line is F-free for t<=11 and contains F for t>=12; application t=4 is F-free. Q=27 4-lemma 24/24, charging, P_Q, spectral all re-verified unchanged; B2-quant constants unchanged. No W-ext or target claim; target stub untouched.
