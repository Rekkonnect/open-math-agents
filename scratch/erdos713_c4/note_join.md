DONE (partial lemma): sharp join-book F threshold + book cross-edge bound. Erdos713.i checker pass, worktree erdos713-c4, no target claim.

THEOREM (join-book, proved paper-level; SAT-checked on the boundary). Let F be the 22-vertex Wang-Zhao graph with 10 points/12 witnesses, and let M(F) be an explicit matching saturating the 10 points. For t,a>=0 and M>=12, the join K_t v K_{a,M} contains F iff a+t >= 10.

Proof of the F-free direction (the non-trivial one): suppose F embeds. Let S be the set of F-vertices mapped to the t-clique, |S|=s<=t. For every point p not in S whose matched witness m(p) is also not in S, the edge p-m(p) maps into the bipartite graph K_{a,M}, hence exactly one of the two images lies in the a-side A. Distinct matching pairs give distinct A-vertices. At most |S∩points| points and |S∩witnesses| matched witnesses are lost, so |A| >= 10-|S| >= 10-t. Thus a+t >= 10. The F direction is the explicit embedding: choose 10-t points, map t of them to the clique and the other 10-t to A, map all 12 witnesses to 12 vertices of the M-side; K_{a,M} plus the join supplies every F edge.

The explicit matching is a->w00, b->w01, p->w10, e->w11, q->w20, c->w21, f->w30, r->w31, s->w40, t->w50 (all are F-edges, distinct witnesses).

CONSEQUENCES.
1. Critical family: K_t v K_{9-t,M} is F-free for t=0..9, has e=9M+O(1), W=Theta(M^2), coefficient -> 0. This interpolates K_{9,M} (t=0) to K_9 v I_M (t=9) and is exactly the separated/dilute branch. At a+t=10, F appears. So the book/attachment join interface is sharp.
2. Book cross-edge lemma: if an F-free G contains K_{a,M} (a<=9, M>=12), then for every 12-subset B' of the M-side, at most 9-a outside vertices are adjacent to all of B'; otherwise K_{10,12} (hence F) appears on (A union T) x B'. Thus the cross graph between the M-side and the rest is K_{10-a,12}-free; by KST its edge count is O(n^{2-1/(10-a)}). For a=9 this is linear, for a=8 it is O(n^{3/2}), which is exactly the cross-outside/subquadratic scale.

SAT boundary checks (cadical195, verified mappings):
- a+t=9 F-free: K_{9,12}; K_1 v K_{8,12} (n=21,e=116); K_2 v K_{7,12} (n=21,e=123).
- a+t=10 contains F: K_1 v K_{9,12} (verified); K_2 v K_{8,12} (verified).
Exhaustive 2^22 subset check: mu(S)+|S| >= 10 for every S, where mu(S) is the sum of min(point,witness) over components of F-S; this is the finite core behind the matching proof (min = 10 at S empty).

FINITE EXCEPTION (must not be used as a counterexample to the asymptotic W-ext): K_{10,10} + K_{2,4} 2-sum along an edge is F-free (UNSAT), n=24, e=108, coeff=0.9186 > sqrt3/2, W=912, W/n^2=1.583. So codegree>=4, high-W, above-threshold F-free graphs exist at finite n; the asymptotic quantifier is essential. K_{10,M} contains F for M>=12, so this finite window does not scale.

This does not prove W-ext. It isolates the sharp book/attachment interface and gives a provable cross-edge bound for books with small side >=8. The remaining case is the a<=7 book and the non-book high-W extraction. Files: scratch/erdos713_c4/{c4lib.py,join_threshold.py,join_exhaustive.py,join_book_probe.py,fringe_probe.py,f2_probe.py,pq_book_overlap.py,audit_families.py}. No submission, no target claim.
