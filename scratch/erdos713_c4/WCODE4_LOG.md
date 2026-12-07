# Erdos 713 (i) — codegree≥4 high-W checker pass (`worker/erdos713-c4`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-c4`
Branch: `worker/erdos713-c4`
Date: 2026-12-08
Role: checker teammate (lead @mkahugu). No release, no submission, no change to
the lead's files. Starts from `scratch/erdos713_stab/STAB_LOG.md`,
`scratch/erdos713_hwext/HWEXT_LOG.md`,
`scratch/erdos713_fdense/FDENSITY_LOG.md`, and
`scratch/erdos713_check/RESEARCH_LOG.md`.

**Headline.** This pass attacks the exact remaining W-ext target: the
**codegree≥4 high-W case**. Three new sharp results are proved and checked:

1. **Join-book F threshold (paper-level + Lean).** Let `F` be the 22-vertex
   Wang–Zhao graph with point set `P` (`|P|=10`) and witness set `W`
   (`|W|=12`), and let `m : P → W` be a matching saturating `P` (explicit in
   `JoinBook.lean`). For every `t,a ≥ 0` and `M ≥ 12`,

   ```text
   K_t ∨ K_{a,M}  contains F   ⇔   a + t ≥ 10.
   ```

   The non-trivial direction is F-freeness for `a+t ≤ 9`; the proof is a
   matching/counting argument (Lean 4.33.1, axioms
   `[propext, Classical.choice, Quot.sound]`). The F direction is the explicit
   `K_{10,12} ⊆ K_{a+t,12}` embedding. This is the sharp book/attachment
   interface for joins.

2. **Book cross-edge bound.** If an F-free graph `G` contains `K_{a,M}`
   (`a ≤ 9`, `M ≥ 12`), then for every 12-subset `B'` of the `M`-side at most
   `9-a` vertices outside the book are adjacent to all of `B'`; otherwise
   `K_{10,12}` (and hence `F`) appears. Therefore the cross graph between the
   `M`-side and the rest is `K_{10-a,12}`-free, so by Kővári–Sós–Turán its
   edge count is `O(n^{2-1/(10-a)})`. For `a=9` this is linear; for `a=8` it is
   `O(n^{3/2})`, exactly the cross-outside/subquadratic scale.

3. **C4 obstruction and an infinite F-free family (paper-level + computed).**
   `F` has 18 four-cycles whose minimum vertex cover has size 6. Hence if `H`
   is C4-free, `K_t ∨ H` is F-free for every `t ≤ 5` (delete the ≤5 universal
   vertices from an F copy; a C4 survives and must embed in `H`). The
   orthogonal polarity graph of `PG(2,q)` (odd `q`) is C4-free with
   `e ~ (1/2)q³`, so
   `K_2 ∨ polarity(q)` is an infinite F-free family with a codegree≥4 pair,
   `W=Θ(n²)`, and coefficient `→ 1/2`. Computed: `K_2 ∨ polarity(3)` is
   F-free with `n=15 e=51 coeff=0.8779 W=357`, and `K_2 ∨ polarity(5)` is
   F-free with `n=33 e=153 coeff=0.8071 W=1818`. This is the clean
   C4-free/large-codegree boundary of the codegree≥4 high-W case.

The **critical family** `K_t ∨ K_{9-t,M}` (`t=0..9`) is F-free, has
`e = 9M + O(1)`, `W = Θ(M²)`, and coefficient `e/n^{3/2} → 0`. It interpolates
`K_{9,M}` (`t=0`) to `K_9 ∨ I_M` (`t=9`). At `a+t=10`, `F` appears. Thus the
separated/dilute branch and the overlapping/F branch meet exactly at
`a+t=10`.

Finite exceptions above the threshold are real: `K_{10,10}` plus a `K_{2,4}`
2-sum is F-free with `n=24`, `e=108`, `coefficient=0.9186 > √3/2`, `W=912`;
`K_{9,12}` plus a `K_{2,4}` 2-sum is F-free with `n=25`, `e=116`,
`coefficient=0.9280`; `K_{11,11}` plus a `K_{2,4}` 2-sum is F-free with
`n=26`, `e=129`, `coefficient=0.9730`, `W=1222`; and `K_2 ∨ polarity(3)` is
F-free with `n=15`, `e=51`, `coefficient=0.8779`, `W=357`. They do not scale:
`K_{10,M}` contains F for `M ≥ 12`, the `K_{9,M}` family has coefficient `→0`,
and the polarity join has asymptotic coefficient `1/2`. The asymptotic
quantifier in W-ext is essential.

Overlap probes: adding any tested book `K_{a,M}` to the coset host `P_9`
(`a ∈ {2,7}`, `M ∈ {4,6,9}`) creates F; even the minimal `K_{2,4}` overlap
`P_9 + K_{2,4}` contains F. So the dense `P_Q`-like core is not robust to a
codegree≥4 book overlap.

No W-ext or target claim is made. The exact frontier is stated in §10.

## 1. Definitions and exact book W formula

Notation as in the prior logs: `W(G) = Σ_{p∈M} c(p)`, where `c(p)` is the
codegree of the pair `p` and `M` is the set of pairs with at least two
completions (a completion is a third vertex adjacent to at least two common
neighbours).

**Proposition 1.1 (exact complete-bipartite W).** For `K_{a,b}` with parts
`A` (`a` vertices) and `B` (`b` vertices),

```text
W(K_{a,b}) = a·C(b,2)·[a≥2 and b≥4] + b·C(a,2)·[b≥2 and a≥4].
```

*Proof.* A pair in `B` has common neighbourhood `A`, so codegree `a`; its
completions are the other `b-2` vertices of `B`, so it is in `M` exactly when
`a ≥ 2` and `b-2 ≥ 2`. Its contribution is `a·C(b,2)`. The `A`-pairs are
symmetric. ∎

`book_formula.py` checks this against brute force for all `1 ≤ a,b ≤ 12`
(0 mismatches). The prior HWEXT formula `a C(b,2) + b C(a,2)` omits the
indicators and overcounts for `a ≤ 3` or `b ≤ 3`; e.g. `K_{2,4}` has `W=12`,
not 16, and `K_{3,5}` has `W=30`, not 45. The applications with `a=9`,
`b ≥ 12` are unaffected.

## 2. The join-book theorem

Let `F` be the Wang–Zhao graph: ten points `P`, twelve witnesses `W`, six
triples `abp, epq, qcf, bcr, ers, ast`, two private witnesses per triple. The
explicit matching

```text
a→w00, b→w01, c→w30, e→w11, p→w10,
q→w20, r→w31, s→w40, f→w21, t→w50
```

saturates all ten points (`join_threshold.py`, `JoinBook.lean`).

**Theorem 2.1 (join-book).** For `t,a ≥ 0` and `M ≥ 12`,

```text
K_t ∨ K_{a,M}  contains F   ⇔   a + t ≥ 10.
```

*F direction.* Choose `t' = max(0, 10-a) ≤ t` points of `F` and map them to
`t'` distinct clique vertices. Map the remaining `10-t'` points to distinct
vertices of the `a`-side (`a ≥ 10-t'`) and all twelve witnesses to distinct
vertices of the `M`-side (`M ≥ 12`). Every F edge goes from a point to a
witness; the clique vertices are adjacent to all witnesses, and `K_{a,M}` is
complete between its sides. Hence the map is an F copy. Equivalently,
`K_{a+t,12} ⊇ K_{10,12} ⊇ F` when `a+t ≥ 10`.

*F-free direction.* Suppose `F` embeds in `K_t ∨ K_{a,M}`. Let `S` be the set
of F-vertices mapped into the `t`-clique, `s=|S|≤t`. For a point `p∉S` whose
matched witness `m(p)` is also outside `S`, the F-edge `p—m(p)` maps into
`K_{a,M}`; since `K_{a,M}` is bipartite with sides `A` (size `a`) and `B`, the
two images lie on opposite sides, so exactly one lies in `A`. Distinct
matching pairs give distinct `A`-vertices (the matching is injective and the
point/witness images are distinct). The number of such pairs is at least

```text
10 - |S∩P| - |S∩W| = 10 - s ≥ 10 - t,
```

so `a ≥ 10-t`, contradicting `a+t ≤ 9`. ∎

**Lean.** `scratch/erdos713_c4/JoinBook.lean` formalizes the abstract counting
lemma `join_count` (any bipartite host, any matching saturating the point set)
and the F-specific `join_book_card` (`10 ≤ |A| + |T|`). It compiles with Lean
4.33.1; all four checked declarations depend only on
`[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide`.

**SAT boundary checks** (`join_book_probe.py`, cadical195; each F mapping is
verified injectively and edge by edge):

```text
a+t=9 (predicted F-free):
  K_{9,12}          n=21 e=108  coeff=1.1223  F: NO
  K_1 ∨ K_{8,12}    n=21 e=116  coeff=1.2054  F: NO
  K_2 ∨ K_{7,12}    n=21 e=123  coeff=1.2781  F: NO
  K_3 ∨ K_{6,12}    n=21 e=129  coeff=1.3405  F: NO

a+t=10 (predicted F):
  K_1 ∨ K_{9,12}    n=22 e=129  coeff=1.2501  F: YES (verified)
  K_2 ∨ K_{8,12}    n=22 e=137  coeff=1.3277  F: YES (verified)
  K_3 ∨ K_{7,12}    n=22 e=144  coeff=1.3955  F: YES (verified)
```

The `K_1 ∨ K_{8,12}`, `K_2 ∨ K_{7,12}`, and `K_3 ∨ K_{6,12}` UNSAT runs are
the important ones: they confirm that the F-free side is genuinely F-free,
not just below a size threshold.

## 3. The critical family and dilution

For `0 ≤ t ≤ 9`, `K_t ∨ K_{9-t,M}` is F-free by Theorem 2.1. It has

```text
n = M + 9 + O(1),   e = 9M + O(1),   W = Θ(M²),
e/n^{3/2} → 0,      W/n² → Θ(1).
```

The endpoints are the known families: `t=0` is `K_{9,M}`; `t=9` is
`K_9 ∨ I_M` (the `a=0` book is an independent set). So the entire
book/attachment trade-off in the join model is:

```text
a + t ≤ 9 :  F-free, linear in n, W = Θ(n²), coefficient → 0  (dilute)
a + t ≥ 10:  contains F.
```

This is exactly the separated/overlapping dichotomy, made sharp. It also
shows that a "high-W book" alone can never refute W-ext: at the F-free
boundary its edge count is `9M = O(n)`, so its coefficient is zero.

**Bridge/ring consistency.** The bridge `P_Q -- K_{9,M}` and the ring
`R_3(M)` are the separated versions; their `W=Θ(M²)` is diluted by the extra
vertices, with the asymptotic B2-quant ratio at most 6 for the bridge
(`K_t ∨ K_{a,M}` with `a=t=0` is just the book). The join theorem gives the
sharp local reason: adding `t` universal vertices to a book moves the
threshold from `a=10` to `a=10-t`, but the resulting critical graph is always
linear.

## 4. Book cross-edge bound

**Theorem 4.1.** Let `G` be F-free and contain `K_{a,M}` with `a ≤ 9` and
`M ≥ 12`. For any 12-subset `B'` of the `M`-side, at most `9-a` vertices
outside the book are adjacent to all of `B'`.

*Proof.* If `T` is a set of `10-a` outside vertices adjacent to all of `B'`,
then `A ∪ T` has size at least `10` and is complete to `B'` (the `a` small-side
vertices are complete to the `M`-side by the book, and the vertices of `T` are
complete to `B'` by hypothesis). Hence `G` contains `K_{10,12} ⊇ F`, a
contradiction. ∎

Consequently the bipartite cross graph between the `M`-side and the rest is
`K_{10-a,12}`-free. By Kővári–Sós–Turán,

```text
e_cross = O(n^{2 - 1/(10-a)}).
```

The exponents are:

```text
a=9: 1        (linear; every outside vertex has ≤11 neighbours in the M-side)
a=8: 3/2      (the cross-outside/subquadratic scale)
a=7: 5/3
a=6: 7/4
a=5: 9/5
a=4: 11/6
a=3: 13/7
a=2: 15/8
```

For `a ≥ 8` this is exactly the bound needed by the cross-outside estimate
`T = Σ_y r_y d_H(y) ≤ Q·2e(H)`: `e_cross = O(m^{3/2})` suffices. For `a ≤ 7`
the KST bound is still subquadratic but above `m^{3/2}`; the book itself has
only `aM = O(n)` edges, so the remaining density must come from the
`K_{2,4}`-free part. This is the exact `a ≤ 7` gap recorded in §10.

**Corollary 4.2 (fringe).** In an F-free graph containing `K_{a,M}` with
`M ≥ 12`, the number of vertices outside the book that are complete to a fixed
12-subset of the `M`-side is at most `9-a`. In particular, for `a=9` no
outside vertex has 12 neighbours in the `M`-side, and for `a=8` at most one
outside vertex can be complete to a fixed 12-subset.

This is a provable, quantitative version of the earlier "K9 fringe matching"
and "book/attachment" heuristics.

## 5. Overlap probes with the coset host

`pq_book_overlap.py` adds a book `K_{a,M}` inside `P_9` (choose `a` vertices
`A` and `M` vertices `B`, add all `A–B` edges) and SAT-checks F.

```text
P_9 + K_{7,4}:  n=27 e=138 coeff=0.9836 W=1271  F: YES (verified)
P_9 + K_{7,6}:  n=27 e=147 coeff=1.0478 W=1518  F: YES (verified)
P_9 + K_{2,4}:  n=27 e=123 coeff=0.8767 W=661   F: YES (verified)
P_9 + K_{2,9}:  n=27 e=130 coeff=0.9266 W=1050  F: YES (verified)
```

So even a minimal codegree-4 book inside the dense host creates F. The
`P_9 + K_{2,4}` case is the exact minimal overlap: two core vertices sharing
four core neighbours. It is F, consistent with the `Q=27` 4-lemma and with
the join theorem (the two outside vertices plus a `K_{8,12}` would be the
book case; here the `K_{2,4}` is enough on the smaller `P_9` core).

`P_27 + K_{2,4}` is already known to contain F (prior log, SAT 16–43 s), so the
overlap is fatal for both `Q=9` and `Q=27`; there is no safe exact-core book
overlap.

## 6. Finite exceptions at `n≈15-26`

Two F-free finite graphs with codegree≥4, `W=Θ(n²)`, and coefficient above
`√3/2` were found:

```text
K_{10,10} + K_{2,4} 2-sum (along an edge):
  n=24 e=108 coeff=0.9186 W=912 W/n²=1.5833  F: NO (UNSAT)

K_{9,12} + K_{2,4} 2-sum (along an edge):
  n=25 e=116 coeff=0.9280 W=1038 W/n²=1.6608  F: NO (UNSAT)
```

These are genuine finite exceptions to any uniform-in-`m` form of W-ext or
B2-quant. The `K_{10,10}` UNSAT was confirmed by both cadical195 and glucose3
(`cross_solver.py`). They do not extend asymptotically:

* `K_{10,M}` contains F for `M ≥ 12` (complete bipartite criterion), so the
  `K_{10,10}` window is bounded;
* `K_{9,M}` is F-free for all `M`, but `K_{9,M} + K_{2,4}` has
  `e=9M+8`, `n=M+13`, so its coefficient `→0`.

By contrast, the `K_{11,11} + K_{2,4}` 3-sum (sharing three common neighbours)
contains F (`n=25 e=129 coeff=1.0320 W=1292`, verified), while the
`K_{11,11} + K_{2,4}` 2-sum (sharing an edge) is **F-free**
(`n=26 e=129 coeff=0.9730 W=1222`). The pattern is the same: the finite
`K_{10,10}`/`K_{11,11}`/`K_{9,12}` windows are safe; the denser or more
overlapping versions create F. The 3-sum is the exact threshold between the
safe 2-sum and the fatal 3-sum.

## 7. The `F_2` and join reductions

Two auxiliary reductions were tested; both are useful for the interface but
do not by themselves prove W-ext.

**The C4 obstruction (new).**  F contains 18 four-cycles.  Their minimum
vertex cover has size **6** (`c4cover.py`: an explicit cover is
`{a,b,c,e,q,s}`; no set of 5 vertices hits all 18 C4s).  Therefore:

> If `H` is C4-free, then `K_t ∨ H` is F-free for every `t ≤ 5`.

*Proof.*  An F copy uses at most `t ≤ 5` universal vertices.  Deleting those
from F leaves a subgraph of F on at least 17 vertices; since the C4 cover
number is 6, it still contains one of the 18 four-cycles.  That C4 must embed
in `H`, contradicting C4-freeness.  ∎

The orthogonal polarity graph of `PG(2,q)` is C4-free with `e ~ (1/2)q³`, so
`K_2 ∨ polarity(q)` is an infinite F-free family with a codegree≥4 pair (the
two universal vertices), `W=Θ(n²)`, and coefficient `→ 1/2`.  Computed:

```text
polarity PG(2,3): n=13 e=24  coeff=0.5120 C4s=0
  K_2 v polarity: n=15 e=51  coeff=0.8779 W=357  W/n²=1.5867  F: NO

polarity PG(2,5): n=31 e=90  coeff=0.5214 C4s=0
  K_2 v polarity: n=33 e=153 coeff=0.8071 W=1818 W/n²=1.6694  F: NO
```

The `q=3` join is a finite F-free graph **above** `√3/2` with codegree≥4 and
`W=Θ(n²)`; the asymptotic coefficient is only `1/2`, so it does not refute
W-ext.  This is the cleanest explanation of the join-threshold probes: a
C4-free host survives the join; a host with C4s (like `P_9`) is F once the
density is high enough.  The exact codegree-4 pair supplies only a `K_{2,4}`
(which has C4s but is F-free), so the transition from the C4-free 0.5 family
to the extremal 0.866 family is exactly where the codegree-4 case lives.

**`F_2` lemma.** Let `F_2 = F - {a,s}` (delete the two points of the `17+3`
2-cut; 20 vertices, 28 edges). If a pair `{x,y}` has common neighbourhood `C`
and `G[C]` contains `F_2`, then `G` contains `F`: map `a,s` to `x,y` (both are
adjacent to all of `C`) and `F_2` into `C`. This is a sufficient condition, not
necessary; the `4-lemma` F copy uses two outside witnesses, not the points
`a,s`.

**Join reduction.** For any graph `H`, `K_2 ∨ H` contains F if `H` contains
`F - {u,v}` for some pair `{u,v}` of F-vertices (map the two universal
vertices to `u,v`); conversely, an F copy using both universal vertices gives
such a pattern. The easiest pattern to contain is `F - {f,t}` (delete the two
degree-2 points), with sides `8/12` and 32 edges. Hence `K_2 ∨ K_{8,12}`
contains F (confirmed), while `K_2 ∨ K_{2,M}` is F-free for every `M` because
`K_{2,M}` cannot host an `8/12` bipartite graph; `K_2 ∨ K_{2,M}` has `W=Θ(M²)`
but `e=O(M)`, so it is linear/dilute. This explains the join threshold
`a+t=10` and shows that the join construction alone cannot refute W-ext.

`f2_probe.py` checks: `K_{2,20}` avoids `F_2`; `K_{9,12}`, `K_{9,20}`, and
`K_{11,11}` contain `F_2`; `K_2 ∨ P_9` contains F (verified). So `F_2` is a
real pattern but not the exact overlap criterion; the join-book theorem is
the sharp book version.

**Join hosts that stay F-free.** `join_hosts.py` tests joins with non-book
hosts:

```text
K_2 ∨ PG(2,3):   n=28 e=105 coeff=0.7087 W=1092 W/n²=1.3929  F: NO
K_2 ∨ K_{2,20}:  n=24 e=85  coeff=0.7229 W=1088 W/n²=1.8889  F: NO
K_2 ∨ P_9:       n=29 e=172 coeff=1.1014 W=2151               F: YES (verified)
```

The `K_2 ∨ PG(2,q)` family is an **infinite F-free family with a codegree≥4
pair**: the two universal vertices have common neighbourhood `V(PG)` of size
`2(q²+q+1)`, and `W=Θ(q⁴)=Θ(n²)` (every host pair is in `M` because the two
universal vertices are completions), while

```text
n = 2(q²+q+1)+2,  e = (q+1)(q²+q+1)+2n+1,
e/n^{3/2} → 1/(2√2) = 0.354.
```

So codegree≥4 + `W=Θ(n²)` + `e=Θ(n^{3/2})` + F-free is possible at
coefficient 0.354. This is a genuine subquadratic-piece example with a
codegree≥4 pair and it satisfies the `√3/2` upper bound with room. It does not
refute W-ext; it shows that the codegree≥4 high-W case has a real F-free
family at a lower coefficient, and that the join obstruction is quantitative,
not universal. The threshold between `K_2 ∨ PG(2,3)` (F-free, 0.709) and
`K_2 ∨ P_9` (F, 1.101) is the natural next probe; `K_2 ∨ P_27` is F by the
4-lemma. `join_del_probe.py` deletes `k` random edges from `P_9`, joins `K_2`,
and SAT-checks F:

```text
k=0 : coeff 1.1014  F: YES
k=20: coeff 0.9733  F: YES
k=30: coeff 0.9093  F: YES
k=40: coeff 0.8452  F: YES
k=50: coeff 0.7812  F: NO
k=55: coeff 0.7492  F: NO
k=60: coeff 0.7172  F: NO
k=80: coeff 0.5891  F: NO
```

So for this `P_9`-deletion family the F/F-free threshold is between 0.7812 and
0.8452, **below** `√3/2 = 0.8660`. The `K_2 ∨ PG(2,5)` join is also F-free
(`n=64 e=311 coeff=0.6074 W=5642`, verified). This is evidence for a
quantitative overlap lemma: with a large common neighbourhood (the two
universal vertices see the whole host), an F-free join at the extremal
coefficient is impossible; the threshold is quantitatively below `√3/2`.
It does not settle the exact codegree-4 case, where the pair's common
neighbourhood is only 4 vertices.

The `M=20` instances of the join-book theorem were also checked:
`K_2 ∨ K_{7,20}` (`n=29 e=195 coeff=1.2486`) and `K_1 ∨ K_{8,20}`
(`n=29 e=188 coeff=1.2038`) are both F-free, confirming that the a+t=9 side
is not an artifact of `M=12`.

## 8. Prior certificates re-checked

```text
P_9:  n=27  e=117   coeff=0.8340  W=0
P_27: n=243 e=3267  coeff=0.8625  W=0
Q=27 4-lemma: 24/24 SAT mappings verified (prior certificate unchanged)
charging inequality: unchanged (prior exhaustive/random checks)
dense-coefficient long-line lemma: used as a black box, unchanged
```

No prior lemma was weakened or modified.

## 9. Mechanism ledger

| # | Mechanism | Outcome |
|---|---|---|
| 1 | Exact book W formula | **Corrected**: `W=aC(b,2)[a≥2,b≥4]+bC(a,2)[b≥2,a≥4]`; verified `a,b≤12` |
| 2 | Join-book F threshold | **Proved**: `K_t∨K_{a,M}` F iff `a+t≥10`; matching proof, Lean-checked |
| 3 | Critical family | **Proved**: `K_t∨K_{9-t,M}` F-free, `e=9M+O(1)`, `W=Θ(M²)`, coefficient→0 |
| 4 | Book cross-edge bound | **Proved**: `K_{10-a,12}`-free cross graph, KST exponent `2-1/(10-a)`; `a=8` gives `3/2` |
| 5 | Overlap with `P_Q` | **Computed**: `P_9+K_{a,M}` F for all tested `(a,M)=(7,4),(7,6),(2,4),(2,9)` |
| 6 | Finite exceptions | **Computed**: `K_{10,10}+K_{2,4}`, `K_{9,12}+K_{2,4}`, `K_{11,11}+K_{2,4}` 2-sums F-free above `√3/2`; bounded windows |
| 7 | `K_{11,11}` overlap | **Computed**: 3-sum with `K_{2,4}` contains F; 2-sum is F-free (n=26 e=129 coeff=0.9730) |
| 8 | `F_2` / join reduction | **Proved/computed**: `F_2` transfer lemma; `K_2∨K_{2,M}` F-free linear; `K_2∨P_9` F; `K_2∨PG(2,3)` F-free |
| 9 | C4 obstruction | **Proved/computed**: F has 18 C4s, min cover 6; `K_t∨H` F-free for `t≤5` if H is C4-free; polarity family coeff→1/2 |
| 10 | Counterexample search at increasing `n` | No F-free codegree≥4 family with `W=Θ(n²)` and coefficient `→√3/2` found; polarity join reaches 0.5 asymptotically |
| 11 | KST / cross-outside | **Sharpened**: cross graph `K_{10-a,12}`-free; `a≥8` gives the needed `O(n^{3/2})` |
| 12 | Lean 4.33.1 | `JoinBook.lean` compiles; `join_count`, `join_book_card`; axioms standard |
| 13 | Weakest remaining sublemma | The exact codegree-4 / `a≤7` non-book high-W extraction; stated in §10 |

## 10. Exact frontier after this pass

```text
W-ext  <=  (max-codegree-3: PROVED, Wang-Zhao Lemma 3.2)
         + (codegree>=4, book/join case: SHARP join-book theorem;
            a+t<=9 is F-free but linear/dilute; a+t>=10 contains F)
         + (codegree>=4, C4-free host case: F-free, but coefficient <= 1/2
            asymptotically; the polarity join family is the sharp example)
         + (codegree>=4, non-book non-C4-free high-W case: OPEN)
         + (cross-outside: OPEN for a<=7 books; a>=8 now provable by
            the book cross-edge bound).
```

The **non-book, non-C4-free high-W case** is the remaining gap. A proof must
show that an F-free graph with `W=Θ(m²)` and a codegree≥4 pair whose common
neighbourhood does not contain a book `K_{8,12}` (or the join-critical
configuration) is linear/dilute or contains a dense partial-linear-space core;
the latter is covered by the dense-coefficient long-line lemma. The `a≤7`
cross case is the quantitative form of the same gap.

The join-threshold probe sharpens the **large-common-neighbourhood** subcase:
for the `P_9`-deletion family the join `K_2 ∨ H` changes from F to F-free
between `coeff(H) = 0.8452` and `0.7812`, and `K_2 ∨ PG(2,5)` is F-free at
`0.6074`.  So an F-free join at the extremal coefficient is impossible for
this family; the exact codegree-4 pair (common neighbourhood size 4) remains
the hard subcase, where the pair supplies only a `K_{2,4}` book rather than a
large universal overlap.

No W-ext or target claim is made. The target stub
`proofs/Erdos713.erdos_713.parts.i.lean` is untouched.

## 11. Lean status

`scratch/erdos713_c4/JoinBook.lean` compiles with Lean 4.33.1 in the pinned
`formal-conjectures` environment:

```text
Erdos713Join.join_count       (abstract matching/counting lemma)
Erdos713Join.matchP_injective (explicit matching injective)
Erdos713Join.matchP_edge      (each matched pair is an F-edge)
Erdos713Join.join_book_card   (10 <= |A| + |T| for any F embedding)
```

Axiom checks:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorry`, no `native_decide`. The full graph-theoretic join-book theorem is
paper-level; the Lean file formalizes its finite counting core and the
explicit matching.

`scratch/erdos713_c4/C4Cover.lean` also compiles and checks the finite C4
certificate for the `K_2` obstruction:

```text
Erdos713C4.c4_no_two_cover_pair  (no pair of F-vertices hits all 18 C4s)
```

Axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`.

Compile commands:

```powershell
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-c4\scratch\erdos713_c4\JoinBook.lean"
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-c4\scratch\erdos713_c4\C4Cover.lean"
```

## 12. Reproduction

```powershell
python scratch\erdos713_c4\audit_families.py
python scratch\erdos713_c4\book_formula.py
python scratch\erdos713_c4\join_threshold.py 6
python scratch\erdos713_c4\join_exhaustive.py 22
python scratch\erdos713_c4\join_book_probe.py 1 8 12
python scratch\erdos713_c4\join_book_probe.py 1 9 12
python scratch\erdos713_c4\join_book_probe.py 2 7 12
python scratch\erdos713_c4\join_book_probe.py 2 8 12
python scratch\erdos713_c4\join_book_probe.py 3 7 12
python scratch\erdos713_c4\fringe_probe.py 9 12
python scratch\erdos713_c4\fringe_probe.py 8 12
python scratch\erdos713_c4\f2_probe.py books
python scratch\erdos713_c4\f2_probe.py join
python scratch\erdos713_c4\c4cover.py
python scratch\erdos713_c4\polarity_join.py 3 2
python scratch\erdos713_c4\polarity_join.py 5 2
python scratch\erdos713_c4\join_hosts.py pg
python scratch\erdos713_c4\join_del_probe.py 50
python scratch\erdos713_c4\join_del_probe.py 55
python scratch\erdos713_c4\pq_book_overlap.py 2 7 4 random 1
python scratch\erdos713_c4\pq_book_overlap.py 2 2 4 random 1
python scratch\erdos713_c4\pq_book_overlap.py 2 2 9 random 1
python scratch\erdos713_c4\overlap_probe.py k10_k24_2sum
python scratch\erdos713_c4\overlap_probe.py k9m12_k24_2sum
python scratch\erdos713_c4\overlap_probe.py k11_k24_3sum
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-c4\scratch\erdos713_c4\JoinBook.lean"
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-c4\scratch\erdos713_c4\C4Cover.lean"
```

## 13. Verdict

| Item | Status |
|---|---|
| Exact book W formula | **Verified**, piecewise correction |
| Join-book F threshold | **Proved** (`K_t∨K_{a,M}` F iff `a+t≥10`); Lean-checked counting core |
| Critical family | **Proved F-free**, linear/dilute |
| Book cross-edge bound | **Proved** `K_{10-a,12}`-free; `a≥8` gives `O(n^{3/2})` |
| Overlap with `P_Q` | **Computed F** for all tested book overlaps, including `P_9+K_{2,4}` |
| Join hosts | **Computed**: `K_2∨PG(2,3)` F-free; `K_2∨PG(2,5)` F-free; `K_2∨P_9` F |
| C4 obstruction | **Proved/computed**: F has 18 C4s, min cover 6; C4-free hosts joined with `K_t` (`t≤5`) are F-free; polarity family coeff→1/2 |
| Finite exceptions | **Computed**: F-free `n≈15-26` graphs above `√3/2` (polarity join, `K_{10,10}+K_{2,4}`, `K_{9,12}+K_{2,4}`, `K_{11,11}+K_{2,4}` 2-sums); bounded windows |
| Non-book codegree≥4 high-W | **OPEN**, the exact remaining gap |
| Cross-outside `a≤7` | **OPEN**, quantitative form of the same gap |
| W-ext | **OPEN**; no claim |
| Target | **Not claimed**; stub untouched |
