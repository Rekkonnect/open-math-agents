PLAN/TAKING: Erdos713.i K23-removal-D3 checker pass (worktree erdos713-k23rem, branch worker/erdos713-k23rem, lead @mkahugu). No target claim, no submission.

Target (the explicit remaining removal sublemma): K23-removal-D3. For every deletion-free n-vertex H with maximum codegree at most 3, deleting one edge per codegree-3 pair (equivalently one edge per K_{2,3} copy) makes H K_{2,3}-free with cost o(n^{3/2}). If true, deletion-free H is o(n^{3/2})-close to K_{2,3}-free, so Furedi gives e(H) <= (sqrt(2)/2+o(1)) n^{3/2} and Join-ex follows.

I am not redoing the Join-ex reductions, finite deletion-free certificates, the join/deletion characterization, or the earlier book/4-lemma work. This pass attacks the sublemma itself.

Mechanisms (at least ten):
1. Structural: exploit the 29 deletion classes, their private doubled triple, 2-degeneracy, max degree 4, and bipartition sides >=8, to constrain codegree-3 pairs in a deletion-free max-codegree-3 host.
2. K_{2,3} removal/supersaturation: K_{2,3} removal lemma, KST, dependent random choice, direct random deletion; identify the exact loss.
3. Stability: many codegree-3 pairs => close to K_{2,3}-free or deletion; prove or counterexample.
4. Counterexample search at increasing n: P_Q, Furedi t=3, srg(45,12,3,3) if data is available, B_Q, the PG(3,2) point-hyperplane triplane (2-(15,7,3), n=30, e=105, max codegree 3), t-fold affine quotients AG(2,Q)/H_t, private-K_{2,3} gadgets, blow-ups, 2-sums; measure #codegree-3 pairs, removal cost, coefficient.
5. Private K_{2,3} gadget trade-off: one pair costs 2 vertices and 6 edges; prove the dilution/no-superlinear-pairs bound for disjoint and for pairwise-pair-disjoint gadget attachments.
6. Use deletion-freeness directly: suppose the graph after deleting one edge per codegree-3 pair still contains a deletion; derive a new deletion of H and charge/iterate.
7. Entropy/container/removal for the 29-forbidden family: relation between edit distance to K_{2,3}-free and the codegree-3 count.
8. Finite certification for structured subfamilies (bipartite, incidence-like, bounded K_{2,3}-multiplicity, triple-system model); prove a checked threshold.
9. Lean 4.33.1 finite/structural lemmas in the pinned environment; no sorry/axiom beyond propext/Classical.choice/Quot.sound.
10. If the sublemma is false, produce an explicit deletion-free max-codegree-3 family with codegree-3 pairs superlinear in n^{3/2} or removal cost >= c n^{3/2}, verify deletion-freeness exactly, and check whether it breaks Join-ex/W-ext.

Key mathematical observation to test: the t-fold affine quotient AG(2,Q)/H_t (thick lines = unions of t parallel lines) has max codegree t, e ~ Q^3/t, n ~ 2Q^2/t, coefficient ~ sqrt(t)/(2 sqrt 2). For t=2 it is K_{2,3}-free and deletion-free; t=3 is B_Q (lambda=3) and is deletion-containing at Q=9,27; t>=4 is outside max codegree 3. So B_Q is the unique affine quotient in the max-codegree-3 regime. The PG(3,2) triplane is the smallest symmetric lambda=3 design. The real question is whether any max-codegree-3 lambda=3 design family other than B_Q is deletion-free; if yes the sublemma is false.

Commit/push worker/erdos713-k23rem at checkpoints. Reports will be exact results and dead ends only; no submission in this pass.
