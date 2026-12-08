# Erdos 713 (i) — K23-removal-D3 checker pass (`worker/erdos713-k23rem`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-k23rem`
Branch: `worker/erdos713-k23rem`
Date: 2026-12-08
Role: checker teammate (lead @mkahugu). No release, no submission, no change to
the lead's files. Starts from `scratch/erdos713_joinex/JOINEX_LOG.md`,
`scratch/erdos713_k2join/K2JOIN_LOG.md`, `scratch/erdos713_c4/WCODE4_LOG.md`,
and `scratch/erdos713_check/RESEARCH_LOG.md`. The Join-ex reductions, the finite
deletion-free certificates, the join/deletion characterization, and the earlier
book/4-lemma work are settled input and are not redone.

**Headline.** This pass attacks the explicit remaining sublemma

```text
(K23-removal-D3)  For every deletion-free n-vertex H with maximum codegree at
                  most 3, deleting one edge per codegree-3 pair (the number of
                  K_{2,3} copies) makes H K_{2,3}-free with cost o(n^{3/2}).
```

No proof or refutation is claimed. The pass produces:

1. **The exact count and a low/high split (proved).**  In a max-codegree-3 host,
   `p3` (the number of codegree-3 pairs) is exactly the number of `K_{2,3}`
   copies.  A codegree-3 pair whose two endpoints include a degree-3 vertex
   ("low") can be charged to that vertex; there are at most `3n` low pairs.
   The sublemma is therefore exactly a bound on the **high pairs** (both
   endpoints of degree at least 4) in a deletion-free host.
2. **Every deletion survives a degree-four vertex (proved, Lean-checked).**
   For every pair `{u,v}`, the deletion `F - {u,v}` has a vertex with four
   surviving neighbours.  Hence every host with maximum degree at most 3 is
   deletion-free, and such hosts have `e <= 3n/2 = O(n)`.
3. **The private-gadget trade-off (proved).**  Attaching `m` pairwise
   pair-disjoint private `K_{2,3}` gadgets to a base adds `2m` vertices, `6m`
   edges and exactly `m` codegree-3 pairs.  Gadget-only families have
   `p3 <= p3(base) + n/2`, never superlinear.  This is the exact sense in which
   "many disjoint gadgets dilute".
4. **A sharp local 3-vs-4 threshold (computed).**  In the Furedi `K_{2,3}`-free
   base at `q = 13`, adding one new vertex adjacent to a random 3-set is
   deletion-free in 12/12 trials; adjacent to a random 4-set it creates a
   deletion in 11/12 trials (the one safe 4-set has only 3 codegree-3 pairs).
   A partition of the base into seven 3-limited 12-blocks gives a
   max-codegree-3 host with `n = 91`, `e = 624`, coefficient `0.7188` and
   `p3 = 441 = 0.508 n^{3/2}`; it contains a verified deletion.  So the
   high-`p3` constructions built from the extremal base are fatal.
5. **A broad design / counterexample audit (computed).**  Every tested dense
   max-codegree-3 family contains a deletion: `P_Q`, `B_Q`, the `PG(3,2)` and
   cyclic `(11,6,3)`/`(15,7,3)` triplanes, the `PG(2,Q)/Z_3` quotients at
   `Q = 7, 13`, the 78 `srg(45,12,3,3)` graphs (prior pass), and Furedi `t = 3`
   (prior pass).  The deletion-free hosts found all have `p3 = O(1)` or
   `p3 = O(n)`; no deletion-free host with `p3 = omega(n)` was found.
6. **Two new deletion-free hosts with high pairs.**  The `n = 54, e = 202`
   saturation has 14 high pairs; a sparse 3-regular high-girth base plus a
   two-witness high gadget gives a deletion-free host with a high pair at
   `n = 62`, `e = 98`; a high gadget on `PG(2,3)` gives one at `n = 28`,
   `e = 60`.  So "a high pair forces a deletion" is FALSE.  A proof of the
   sublemma must use the density of the `K_{2,3}` structure, not merely the
   existence of a high pair.
7. **A new finite host above `sqrt(2)/2` with a verified deletion.**  The
   partition host of Section 5 has `e/n^{3/2} = 0.7188 > sqrt(2)/2` and contains
   deletion class 0 (pair `(0,1)`), verified edge by edge.  This is consistent
   with Join-ex (the implication is only that above the threshold a deletion
   must exist) and is a useful boundary example.
8. **Lean 4.33.1.**  `scratch/erdos713_k23rem/K23Rem.lean` compiles; it
   formalizes `surviving_degree_four` and `maxdeg_three_no_deletion`; axioms
   `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`.

The exact frontier is stated in Section 13.  No target claim, no W-ext claim,
no submission.

## 1. Definitions and the exact sublemma

Notation as in the prior logs.  `F` is the 22-vertex Wang--Zhao graph: ten
points `a,b,c,e,f,p,q,r,s,t`, six triples

```text
abp, epq, qcf, bcr, ers, ast,
```

and two private witnesses on each triple; `V(F) = P ⊔ W`, `|P| = 10`,
`|W| = 12`, 36 point--witness edges.  `F` is bipartite, 2-connected, has max
codegree 3, and contains 18 four-cycles.

A host `H` is **deletion-free** if it contains none of the 231 graphs
`F - {u,v}`; these fall into 29 isomorphism classes.  For a pair `p` of
vertices, `c(p)` is its codegree (the number of common neighbours).

**Definition (`p3`).**  `p3(H)` is the number of unordered pairs `{x,y}` with
`c(x,y) = 3`.

**Lemma 1.1 (p3 = K_{2,3} count).**  If `H` has maximum codegree at most 3,
then every codegree-3 pair has exactly one triple of common neighbours, and
the map `{x,y} -> {x,y} ∪ (N(x) ∩ N(y))` is a bijection between codegree-3
pairs and copies of `K_{2,3}` in `H`.  Consequently `p3(H)` is the number of
`K_{2,3}` copies, and deleting one edge from each codegree-3 pair's `K_{2,3}`
makes `H` `K_{2,3}`-free.

*Proof.*  A `K_{2,3}` has a 2-side (two vertices with three common neighbours)
and a 3-side.  With maximum codegree 3, the 2-side is exactly a codegree-3
pair, and the 3-side is exactly its common-neighbour triple.  Distinct
codegree-3 pairs give distinct `K_{2,3}` copies because the 2-side is
recovered from the copy.  ∎

The sublemma is therefore exactly:

```text
(K23-removal-D3)  Every deletion-free max-codegree-3 H with e = omega(n)
                  has p3(H) = o(n^{3/2}).
```

(If `e = O(n)`, deleting all edges costs `O(n) = o(n^{3/2})`, so the sublemma
holds trivially in that branch.)

## 2. Structural facts

### 2.1 Every deletion survives a degree-four vertex (Lean)

`F` has 8 points of degree 4 (all points except `f,t`) and 12 witnesses of
degree 3.  Deleting two vertices can remove at most two witnesses from the
neighbourhood of any point, and the two deleted witnesses lie in at most two
triples, covering at most 6 of the 8 degree-four points.  A direct finite check
over the 231 pairs gives the stronger statement:

**Lemma 2.1 (`surviving_degree_four`, Lean).**  For every pair `u ≠ v` of
vertices of `F`, there is a vertex `x ∉ {u,v}` with four neighbours in
`F - {u,v}`:

```text
∀ u v : Fin 22, u ≠ v →
  ∃ x : Fin 22, x ≠ u ∧ x ≠ v ∧
    (Finset.univ.filter (fun y => Fedge x y ∧ y ≠ u ∧ y ≠ v)).card = 4.
```

*Certification.*  `K23Rem.lean`, checked by `decide`; axioms
`[propext, Classical.choice, Quot.sound]`.

**Corollary 2.2 (`maxdeg_three_no_deletion`, Lean).**  If a host graph has
maximum degree at most 3, then no deletion `F - {u,v}` embeds in it.  The four
surviving neighbours of Lemma 2.1 map to four distinct neighbours of `ψ x`,
contradicting maximum degree 3.

**Consequence.**  Every deletion-free host with maximum degree at most 3 has
`e <= 3n/2 = O(n)` and `p3 <= 3n` (Section 2.2).  This is the trivial branch of
K23-removal-D3.

### 2.2 Low pairs are at most 3n

Call a codegree-3 pair **low** if at least one of its two endpoints has degree
3; otherwise it is **high**.

**Lemma 2.3.**  In any max-codegree-3 host, the number of low codegree-3 pairs
is at most `3n`.

*Proof.*  If `x` has degree 3 with neighbourhood `{a,b,c}`, the only
codegree-3 pairs having `x` as an endpoint are the three pairs among
`{a,b,c}` (because `x` has no other neighbours).  Each low pair has at least
one degree-3 endpoint, so summing the at most three pairs per degree-3 vertex
overcounts by at most 2.  ∎

So the sublemma reduces to bounding **high** pairs.  High pairs exist in
deletion-free hosts (Section 5), but only `O(1)` per gadget in every example
found; no deletion-free host with `omega(n)` high pairs is known.

### 2.3 The private-gadget trade-off

**Definition (private `K_{2,3}` gadget).**  Two new vertices `x,y` adjacent to
the same three old vertices `a,b,c`, with `a,b,c` pairwise non-adjacent and
having no common neighbour in the old host, and with the gadget using no old
pair twice.

**Lemma 2.4 (gadget trade-off).**  Let `H0` be a max-codegree-3 host with
`p3(H0) = p0`, and let `H` be obtained by attaching `m` pairwise pair-disjoint
private `K_{2,3}` gadgets.  Then:

```text
n(H) = n0 + 2m,   e(H) = e0 + 6m,   p3(H) = p0 + m.
```

In particular `p3(H) <= p0 + n(H)/2`, and a gadget-only family has
`p3 = O(n)`.

*Proof.*  Each gadget's two new vertices have degree 3.  A pair of new vertices
has the old triple as its common neighbourhood (codegree 3), and this is the
only new codegree-3 pair: a pair of an old point and a new vertex has codegree
at most 2 (the old point is adjacent to at most two of the three old points, by
the no-common-neighbour hypothesis); a pair of old points inside the triple
gains the two new vertices but had codegree 0 before, so ends at codegree 2;
pairs of old points not inside a gadget's triple gain nothing
(pair-disjointness); and pairs of new vertices from different gadgets share no
common neighbour.  Max codegree stays 3 by the hypotheses.  ∎

This is the exact quantification of Mechanism 5: disjoint gadgets dilute and
cannot produce superlinear `p3`.

### 2.4 The witness-intersection graph of `F` is bipartite

The six triples of `F` are `T0=abp, T1=epq, T2=qcf, T3=bcr, T4=ers,
T5=ast`.  Two witnesses share a point exactly when their triples share a point
(and the point survives).  The triple-intersection graph has edges

```text
T0-T1 (p), T1-T2 (q), T2-T3 (c), T3-T4 (r), T4-T5 (s), T5-T0 (a),
T0-T3 (b), T1-T4 (e),
```

which is bipartite with parts `{T0,T2,T4}` and `{T1,T3,T5}`.  Therefore the
12 witnesses of `F` can be 2-colored so that witnesses of the same color never
share a point (Lean: `same_parity_triples_disjoint`).  A host that is a union
of two matchings (each color class a matching) has maximum degree at most 2 and
is deletion-free by Corollary 2.2; this is the clean explanation of the `B_Q`
two-direction host of Section 6.4.

## 3. Mechanism 1: structural use of the 29 deletion classes

The 29 classes are the settled input (K2JOIN pass).  The new structural use in
this pass is the degree-four survival of Lemma 2.1 and the low/high split of
Lemma 2.3.

* Every deletion contains a private doubled triple, hence a `K_{2,3}`.  So
  deletion-freeness is a condition on how the `K_{2,3}`s of the host can
  combine, not merely on the existence of one.
* Every deletion contains a vertex with four surviving neighbours, so
  maximum degree 3 is a sufficient condition for deletion-freeness.  This is
  the first exact structural dichotomy on the degree scale.
* The 29 classes all have maximum codegree 3, are 2-degenerate, have maximum
  degree at most 4, both bipartition sides at least 8, and a private doubled
  triple (JOINEX pass).  They do not by themselves give a bound on `p3`; the
  finite patterns are too small relative to `n`.

**Dead end.**  Trying to derive a contradiction from "after deleting one edge
per pair, a deletion remains" is a tautology: the deletion's private `K_{2,3}`
is one of the pairs, and one of its six edges was deleted by the construction,
so the deletion cannot remain.  The only issue is the *number* of pairs, i.e.
the removal cost; the direct iteration gives no new bound.  (Mechanism 6 is
this tautology.)

## 4. Mechanism 2: removal / supersaturation, and the exact loss

Let `H` be deletion-free with max codegree 3 and `p3 = p3(H)`.  Delete one edge
per codegree-3 pair; by Lemma 1.1 the result `H'` is `K_{2,3}`-free.  Furedi's
theorem gives

```text
e(H') <= (sqrt(2)/2 + o(1)) n^{3/2}.
```

Since `e(H) <= e(H') + p3`:

```text
e(H) <= (sqrt(2)/2 + o(1)) n^{3/2} + p3.                       (4.1)
```

So K23-removal-D3 at `p3 = o(n^{3/2})` implies Join-ex at `sqrt(2)/2`.  The
exact loss is `p3`; no removal/supersaturation theorem in the literature gives
a better loss for this sparse regime:

* the dense graph removal lemma gives `o(n^2)` edges, not `o(n^{3/2})`;
* the `K_{2,3}` removal lemma in the sparse setting is not quantitative enough
  (the host has `e = Theta(n^{3/2})`, far below the dense regime);
* KST applies to `K_{2,4}`-freeness (which is exactly max codegree 3) and gives
  the known `e <= (sqrt(3)/2 + o(1)) n^{3/2}`, but does not control the number
  of `K_{2,3}`s;
* dependent random choice / the standard sparse removal arguments lose a
  constant fraction at this density;
* a random deletion of each edge with probability `p` leaves a `K_{2,3}` with
  probability `(1-p)^6`, not `p^6`.  With `p3 = Theta(n^2)` one needs `p` a
  constant, i.e. `Theta(n^{3/2})` deletions, not `o(n^{3/2})`.

Thus the removal route is sharp only if `p3 = o(n^{3/2})`; that is the whole
content of K23-removal-D3.

## 5. Mechanism 3: stability, and the sharp 3-vs-4 local threshold

### 5.1 The Furedi base and the 3-limited packing condition

Let `H0` be the Furedi `K_{2,3}`-free graph at `q = 13` (`n0 = 84`, `e0 = 540`,
coefficient `0.7014`, max codegree 2).  Add one new vertex `x` adjacent to a
set `S` of base vertices.  The pair `{x,w}` has codegree `|S ∩ N(w)|`, so max
codegree stays 3 exactly when

```text
|S ∩ N(w)| <= 3   for every base vertex w.                       (5.1)
```

Call such an `S` a **3-limited packing**.  For `|S| <= 3` the condition is
automatic; for `|S| = 4` it means no base vertex is adjacent to all four
vertices of `S`.

### 5.2 The 3-vs-4 threshold (computed)

Random sets `S` at `q = 13`, one new vertex, all 29 classes checked:

```text
|S| = 3:  12/12 deletion-free; p3 = 1..4; each UNSAT run 33-47 s.
|S| = 4:  11/12 contain a deletion (class 1, pair (0,2), 1.6-2.3 s);
          one safe set S = [55,73,61,33] with p3 = 3, deletion-free
          (cadical195 40.8 s; glucose3 51.3 s, all 29 classes UNSAT).
```

The greedy 3-limited packing at `q = 13` has size 13.  Testing its prefixes
`S[:m]`:

```text
m = 3:  n=85 e=543 p3=3  deletion-free (cadical195 + glucose3)
m = 4:  n=85 e=544 p3=7  deletion class 1, pair (0,2)
m = 5..13: p3 = 10..97, all deletion class 1, pair (0,2)
```

So a vertex with 3 base neighbours is safe, and a vertex with 4 base
neighbours is usually fatal.  The safe 4-set has only 3 codegree-3 pairs; the
fatal 4-sets have 4-8.  The exact criterion is not proved.

### 5.3 The partition host above `sqrt(2)/2`

Partition the Furedi `q = 13` base into seven blocks of size 12, each a
3-limited packing (found by simulated annealing; violation 0 in 1.9 s).  Add
one new vertex per block.  Then:

```text
n = 91, e = 624, e/n^{3/2} = 0.7188 > sqrt(2)/2,
max codegree 3, p3 = 441 = 0.508 n^{3/2},
deletion class 0, pair (0,1), verified edge by edge.
```

The internal codegree-2 pairs of each block become codegree-3 pairs (adding the
block's new vertex), and the base's C4 structure completes a deletion.  The
host is a new finite max-codegree-3 host **above** `sqrt(2)/2` with a verified
deletion.  It does not refute Join-ex (the implication is only that above the
threshold a deletion must exist), but it shows that the partition construction
cannot be used to build a deletion-free high-`p3` counterexample.

### 5.4 The `e = 202` saturation has high pairs

The prior deletion-free saturation `saturate_bq9best_e202.json` (`n = 54`,
`e = 202`, max codegree 3) has

```text
p3 = 14, all 14 from triples with exactly 2 common neighbours;
endpoints of all 14 pairs have degree >= 4 (high pairs);
max edge multiplicity 3, average 1.31.
```

So high pairs alone do not force a deletion.  The dense designs have much
larger edge multiplicity (Section 6.2), and the partition/high-gadget
constructions have a dense extremal base.  The missing structural statement is
a density condition on the `K_{2,3}` hypergraph, not the degree of one pair.

## 6. Mechanism 4: counterexample search

### 6.1 Table of tested families

All deletion checks use the exact 29-class finder; UNSAT means all 29 classes
UNSAT.  `coeff` is `e/n^{3/2}`.

```text
family                                   n      e     coeff   maxc  p3      deletion
----------------------------------------------------------------------------------------
Furedi t=2 q=7                            24     80    0.680    2    0       NONE (K23-free)
Furedi t=2 q=13 (base)                    84    540    0.701    2    0       NONE (K23-free)
Furedi t=2 q=13 + m=3 packing vertex      85    543    0.693    3    3       NONE (both solvers)
Furedi t=2 q=13 + safe 4-set              85    544    0.694    3    3       NONE (both solvers)
Furedi t=2 q=13 + fatal 4-set             85    544    0.694    3    8       class 1 (0,2)
Furedi t=2 q=13 + high 2-vertex gadget    86    548    0.687    3    6       class 11 (1,3)
Furedi t=2 q=13 7x12 partition + 7 verts  91    624    0.7188   3    441     class 0 (0,1)
Furedi t=3 q=13 (q=19 prior)              56    358    0.854    3    --      contains F (prior)
B_Q Q=9 (prior)                           54    243    0.612    3    648     class 0 (0,1)
B_Q Q=9 D=2 directions                    33     54    0.285    3    9       NONE
B_Q Q=9 D=3..9 directions                 36..54 81..243 0.375..0.612 3 54..648 class 0 (0,1)
B_Q Q=9 sat e=202 (prior)                 54    202    0.509    3    14      NONE
B_Q Q=9 bip sat e=165 (prior)             54    165    0.416    4    16      NONE
PG(3,2) triplane (2-(15,7,3))             30    105    0.639    3    210     class 0 (0,1)
cyclic (11,6,3) triplane                  22     66    0.640    3    110     class 7 (0,12)
PG(2,4)/Z3 generic part                   12     24    0.577    3    12      NONE (n<20)
PG(2,7)/Z3 quotient                       42    144    0.529    3    156     class 0 (0,1)
PG(2,7)/Z3 generic part                   36    126    0.583    3    156     class 0 (0,1)
PG(2,13)/Z3 generic part                 120    780    0.593    3    2352    class 0 (0,1)
srg(45,12,3,3), all 78 (prior)             45    270    0.894    3    990     all contain F
P_Q Q=9 (prior)                           27    117    0.834    3    270     class 0 (prior)
P_Q Q=27 (prior)                         243   3267    0.863    3    27756   class 0 (prior)
K5, disjoint K5, K5 windmills              5k   10k    --       3    O(n) (10/K5) NONE (e=O(n))
private K23 gadget on Furedi q=13 (prior) 86    546    0.685    3    1       NONE
sparse 3-regular base + high pair         62     98    0.201    3    1       NONE (both solvers)
PG(2,3) incidence graph + high pair       28     60    0.405    3    5       NONE (both solvers)
```

Notes:

* The `srg(45,12,3,3)` row is the prior STAB pass: all 78 graphs contain `F`,
  and `F` contains every deletion `F - {u,v}` as a subgraph, so all 78 contain
  deletions.  Each `srg(45,12,3,3)` has every pair of codegree 3, hence
  `p3 = C(45,2) = 990`; the coefficient is `270/45^{3/2} = 0.8944`.
* The `P_Q` rows are deletion-containing with `p3 = 270` (`Q=9`) and
  `p3 = 27756` (`Q=27`), i.e. `Theta(n)`: the codegree-3 pairs are the
  two-witness pairs of the triples of the coset host.  Thus
  "deletion-containing" does not require `p3 = omega(n)`; the content of
  K23-removal-D3 is the converse (deletion-free implies small `p3`), not
  "small `p3` implies deletion-free".
* The `(11,6,3)` triplane is the smallest nontrivial symmetric `lambda = 3`
  design; it has `p3 = 110 > n^{3/2} = 103` and still contains a deletion.
  This is a sharp finite data point: `p3` slightly above `n^{3/2}` does not
  prevent deletions.
* The `PG(3,2)` triplane has `p3 = 210 > n^{3/2} = 164` and contains a
  deletion.  Both are consistent with the sublemma (which is asymptotic).
* The `e = 165` bipartite saturation has one codegree-4 pair, so the formula
  `p3 = N2 + 3N3` of Section 1 does not apply; its codegree histogram is
  `{0:846, 1:322, 2:246, 3:16, 4:1}`, so `p3 = 16`.

### 6.2 Edge multiplicities

For a max-codegree-3 host, the **edge multiplicity** of an edge is the number
of codegree-3 pairs whose `K_{2,3}` contains it.  Computed:

```text
host                         p3    max edge mult   avg edge mult
------------------------------------------------------------------
B_Q Q=9                      648   16              16.00
PG(3,2) triplane             210   12              12.00
(11,6,3) triplane            110   10              10.00
B_Q9 sat e=202                14    3               1.31
B_Q Q=9 D=2                    9    1               1.00
```

The dense designs have uniform high multiplicity (every edge in 10-16 copies)
and contain deletions; the deletion-free saturations have low multiplicity.
This is a quantitative signature of the design-like structure, but it is not a
proof: the fatal 4-set host has low multiplicity and still contains a deletion.

### 6.3 Designs

Every tested symmetric `lambda = 3` design contains a deletion:

```text
PG(3,2) / Singer (15,7,3):  n=30 e=105 p3=210, class 0 (0,1), 0.4 s
cyclic (11,6,3):            n=22 e=66  p3=110, class 7 (0,12), 53.4 s
PG(2,7)/Z3:                 n=42 e=144 p3=156, class 0 (0,1)
PG(2,13)/Z3 generic:        n=120 e=780 p3=2352, class 0 (0,1), 0.1 s
```

The `(25,9,3)`, `(31,10,3)`, and `(71,15,3)` triplanes are known to exist
(Rukavina, "Some new triplanes of order twelve", lists the known parameters)
but no explicit construction was used in this pass, so they are **untested**.
The cyclic `(25,9,3)` and `(31,10,3)` difference-set searches failed/timed out;
a non-cyclic construction is the natural next test.

### 6.4 `B_Q` with directions removed (a dead end with a proof)

`B_Q(Q)` is the quotient `AG(2,Q)/F_3` (`Q = 3^j`): points and blocks are
`(x, Ybar)`, `x ∈ F_Q`, `Ybar ∈ F_Q/F_3`; incidence `Ybar + Bbar = a x`.
A **direction** `a` consists of the `Q/3` blocks `(a, Bbar)`, and every point
has exactly one neighbour in each direction.

Keeping `D` directions gives

```text
n = (Q + D) Q/3,   e = D Q^2/3.
```

For fixed `D`, `e = O(n)`.  The computed `p3` values at `Q = 9` are

```text
D = 2: p3 = 9 = (Q/3)^2 = O(n)   (only the block pairs of the two directions)
D = 3: p3 = 54
D = 9: p3 = 648
```

The exact threshold at `Q = 9`:

```text
D = 2: n=33 e=54  p3=9   deletion-free (all 29 classes UNSAT)
D = 3: n=36 e=81  p3=54  class 0 (0,1)
D = 4..9: deletion class 0 (0,1)
```

A deletion has at most 12 witness vertices (`F` has 12 witnesses), so any
direction-removal that kills all deletions leaves at most 11 directions, hence
`e = O(n)`.  This is a complete dead end for the direction-deletion route.  It
is also the cleanest explanation of the 2-vs-3 direction threshold: with two
directions the **point side** of `B_Q` has degree at most 2, while both sides
of `F` contain a vertex of degree at least 3 (8 points have degree 4, all 12
witnesses have degree 3); whichever side of `F` is mapped to the degree-2 point
side gives an immediate degree contradiction.

### 6.5 Vertex hitting of `B_Q`

Greedy vertex deletion from `B_Q` at `Q = 9`:

```text
20 vertex removals -> n=34 e=63 coefficient 0.318, deletion-free.
Before that, class 0 and class 1 deletions persist down to n=35.
```

So the greedy needs about 20 vertices (37% of `n`) and destroys the density.
This is evidence that a small vertex hitting set cannot keep `e = omega(n)`,
but it is not a lower bound on the minimum vertex transversal.

## 7. Mechanism 5: private `K_{2,3}` gadgets (quantified)

Lemma 2.4 is the exact trade-off.  The private gadget on the Furedi `q = 13`
base (`n = 86`, `e = 546`, `p3 = 1`, deletion-free, prior pass) is the
canonical example: two new vertices of degree 3, one codegree-3 pair, and no
deletion.  Attaching `m` disjoint such gadgets gives `p3 = p3(base) + m` and
`n = n0 + 2m`; hence `p3 <= p3(base) + n/2`.  A gadget family can never reach
`p3 = omega(n^{3/2})` while keeping the base density: to get `m` gadgets one
spends `2m` vertices, and if `m = omega(n0)` the gadget edges dominate and the
coefficient drops to zero.

The experiments confirm the trade-off: the m=3 packing host and the safe 4-set
host are deletion-free with `p3 = 3`; the fatal 4-set host has `p3 = 8` and a
deletion; the 7x12 partition host has `p3 = 441` and a deletion.  The
transition is not a simple function of `m`, but the direction is clear:
superlinear `p3` requires sharing vertices (a design), not adding gadgets.

## 8. Mechanism 6: using deletion-freeness directly

As noted in Section 3, the direct iteration is a tautology.  A deletion
contains a private `K_{2,3}`; deleting one edge from every `K_{2,3}` destroys
all deletions automatically.  The only question is the number of pairs.  No
new counting contradiction was found from "a deletion remains after one edge
per pair"; the reduced graph is `K_{2,3}`-free by construction.

## 9. Mechanism 7: entropy / container / removal for the 29-forbidden family

The 29 deletion graphs are 20-vertex graphs of max degree 4.  The graph
removal lemma for a fixed 20-vertex pattern in an `n`-vertex host says that a
host with `o(n^{20})` copies can be made pattern-free with `o(n^2)` edge
deletions.  At `e = Theta(n^{3/2})` the host is far too sparse for this dense
removal lemma to give an `o(n^{3/2})` bound; the lemma's deletion budget is
`o(n^2)` in the dense regime, not `o(n^{3/2})` here.  The container lemma is a
dense-graph tool and does not apply.  The exact loss remains `p3`
(Section 4).

**Dead end.**  No entropy/container argument at this density improves the
`p3` loss.

## 10. Mechanism 8: finite certification

The following finite statements are certified (SAT, cadical195 and/or
glucose3; every found mapping verified edge by edge):

```text
(1) Furedi q=13 + 3-limited m=3 vertex:
    n=85 e=543 p3=3 max codeg 3, deletion-free (cadical 33.5 s, glucose3 45.4 s).
(2) Furedi q=13 + safe 4-set [55,73,61,33]:
    n=85 e=544 p3=3 max codeg 3, deletion-free (cadical 40.8 s, glucose3 51.3 s).
(3) Furedi q=13 + fatal 4-set [60,4,39,43]:
    n=85 e=544 p3=8 max codeg 3, deletion class 1 pair (0,2), verified.
(4) Furedi q=13 + 7x12 partition + 7 vertices:
    n=91 e=624 coeff=0.7188 p3=441, deletion class 0 pair (0,1), verified.
(5) Sparse 3-regular bipartite girth>=6 base + high pair:
    n=62 e=98 p3=1 max codeg 3, deletion-free (cadical + glucose3).
(6) PG(2,3) incidence graph + high pair:
    n=28 e=60 p3=5 max codeg 3, deletion-free (cadical + glucose3).
(7) PG(3,2) triplane:
    n=30 e=105 p3=210, deletion class 0 pair (0,1).
(8) cyclic (11,6,3) triplane:
    n=22 e=66 p3=110, deletion class 7 pair (0,12).
(9) B_Q Q=9 D=2:
    n=33 e=54 p3=9, deletion-free (all 29 classes UNSAT).
```

Certificates are the JSON files `cert_*.json` in this directory; each contains
the edge list, the codegree histogram, `p3`, and (for the fatal cases) the
verified deletion mapping.  `verify_claims.py` independently re-checks the
specific mappings quoted above for the `PG(3,2)` triplane, the `(11,6,3)`
triplane, `B_Q` D=3, and the Furedi high gadget; all four verify.

## 11. Mechanism 9: Lean 4.33.1

`scratch/erdos713_k23rem/K23Rem.lean` compiles with Lean 4.33.1 in the pinned
`formal-conjectures` environment:

```text
Erdos713K23Rem.surviving_degree_four
  (for every deleted pair, a surviving vertex with four surviving neighbours)
Erdos713K23Rem.same_parity_triples_disjoint
  (triples of the same parity are disjoint; the witness graph is bipartite)
Erdos713K23Rem.maxdeg_three_no_deletion
  (a max-degree-3 host admits no deletion F - {u,v})
```

Axiom checks:

```text
'surviving_degree_four'          [propext, Classical.choice, Quot.sound]
'same_parity_triples_disjoint'   [propext, Classical.choice, Quot.sound]
'maxdeg_three_no_deletion'       [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `native_decide`.  Compile command:

```powershell
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-k23rem\scratch\erdos713_k23rem\K23Rem.lean"
```

The file also records the F encoding (10 points, 12 witnesses, six triples)
used by the K2JOIN pass, so the finite statements are self-contained.

## 12. Mechanism 10: falsification attempts

No counterexample to K23-removal-D3 was found.  The strongest candidates and
their outcomes:

* **Dense designs.**  All tested `lambda = 3` symmetric designs contain
  deletions (Section 6.3).  The designs have `p3 = Theta(n^2)`, edge
  multiplicity 10-16, and coefficient `0.53-0.64`, exactly the dangerous
  sub-`sqrt(2)/2` range.  A deletion-free triplane family would refute the
  sublemma; none was found.
* **Partition / high-gadget constructions.**  The 7x12 partition host reaches
  `0.7188 n^{3/2}` and `p3 = 0.508 n^{3/2}` but contains a verified deletion.
  The local 4-set threshold is the obstruction.
* **Sparse-base high gadgets.**  These are deletion-free with high pairs
  (`n = 62, e = 98`; `n = 28, e = 60`), but `e = O(n)` and `p3 = O(1)`.  They
  show high pairs are not fatal, but they do not refute the sublemma.
* **B_Q modifications.**  Removing directions or greedily removing vertices
  either leaves a deletion or destroys the density; no deletion-free subgraph
  with `p3 = omega(n)` was found.  The `e = 202` saturation has `p3 = 14`
  (high pairs) and is deletion-free; the `e = 165` bipartite saturation has
  `p3 = 16` and max codegree 4 (one pair).
* **Blow-ups / 2-sums.**  Prior passes: blow-ups of the bipartite saturation
  contain deletions at `t = 2`; 2-sums of `P_Q`/books contain deletions for
  large `Q`; the ring of books is `F`-free but has `e = O(n)`.

What a counterexample would need: a deletion-free max-codegree-3 host with
`e = omega(n)` and `p3 = omega(n^{3/2})`.  In every construction attempted, a
large `p3` came from a design-like sharing of vertices, which also produced a
deletion within the first SAT check.  The missing proof is the converse:
design-like sharing always produces a deletion.

### 12.1 Mechanism ledger (the ten requested attacks)

| # | Mechanism | Outcome |
|---|---|---|
| 1 | Structural: 29 deletion classes, private doubled triple, 2-degeneracy, max degree 4 | **Proved:** every deletion has a vertex with 4 surviving neighbours (Lean); max-degree-3 hosts are deletion-free and linear; low codegree-3 pairs are at most `3n`. No general `p3` bound. |
| 2 | `K_{2,3}` removal / supersaturation, KST, DRC, random deletion | **Exact loss:** `e(H) <= (sqrt(2)/2)n^{3/2} + p3`. The dense removal lemma gives `o(n^2)`, KST controls `K_{2,4}`-freeness but not `p3`, DRC loses a constant fraction, and random deletion needs `p` constant when `p3 = Theta(n^2)`. |
| 3 | Stability: many `p3` close to `K_{2,3}`-free or to a deletion | **Computed threshold:** 3 neighbours in the Furedi base safe (12/12); 4 neighbours fatal (11/12); the 7x12 partition host has `p3=0.508n^{3/2}` and a verified deletion. No general stability theorem. |
| 4 | Counterexample search at increasing `n` | **No counterexample.** All tested dense designs (`P_Q`, `B_Q`, triplanes, `PG(2,Q)/Z3`, `srg(45,12,3,3)`, Furedi `t=3`) contain deletions. Deletion-free examples have `p3<=14` or `p3=O(n)`. |
| 5 | Private `K_{2,3}` gadget trade-off | **Proved:** `p3=p3(base)+m`, `n=n0+2m`, `e=e0+6m`; `p3<=p3(base)+n/2`. Disjoint gadgets dilute and cannot give superlinear `p3`. |
| 6 | Use deletion-freeness directly: iterate/charge | **Dead end / tautology:** one edge per codegree-3 pair automatically kills every deletion, because every deletion contains a `K_{2,3}`. No new counting contradiction. |
| 7 | Entropy / container / removal for the 29-forbidden family | **Dead end:** the dense removal lemma gives `o(n^2)` deletions, not `o(n^{3/2})`; the container lemma is dense-only. The exact loss stays `p3`. |
| 8 | Finite certification of structured subfamilies | **Certified (SAT, both solvers):** m=3 packing host, safe 4-set host, sparse high gadget, `PG(2,3)` high gadget, `B_Q` D=2 are deletion-free with `p3=O(1)`/`O(n)`; fatal 4-set, partition host, triplanes have verified deletions. |
| 9 | Lean 4.33.1 finite/structural lemmas | **Compiles:** `surviving_degree_four`, `same_parity_triples_disjoint`, `maxdeg_three_no_deletion`; axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`. |
| 10 | Falsification: explicit deletion-free family with `p3=omega(n)` or cost `Omega(n^{3/2})` | **Not found.** Every high-`p3` construction (partition, designs, `B_Q` modifications) contains a deletion. The open statement is that every large dense `lambda=3` design / every dense design-like core contains a deletion. |
| 11 | Extra: direction deletion of `B_Q` | **Dead end with proof:** `D=2` is deletion-free but `e=O(n)`; `D>=3` is fatal at `Q=9`; any deletion has at most 12 witnesses, so killing all deletions leaves `O(1)` directions and `e=O(n)`. |

## 13. Exact verified frontier

```text
K23-removal-D3 is OPEN.

Proved:
  * In a max-codegree-3 host, p3 = #codegree-3 pairs = #K_{2,3} copies;
    deleting one edge per codegree-3 pair makes the host K_{2,3}-free
    (Lemma 1.1).
  * Every deletion has a vertex with four surviving neighbours; hence a
    max-degree-3 host is deletion-free and has e <= 3n/2 (Lemma 2.1,
    Corollary 2.2; Lean-checked).
  * Low codegree-3 pairs (a degree-3 endpoint) are at most 3n (Lemma 2.3).
  * Private-gadget trade-off: p3(H) = p3(H0) + m, n = n0 + 2m, e = e0 + 6m;
    p3 <= p3(H0) + n/2 (Lemma 2.4).
  * K23-removal-D3 at p3 = o(n^{3/2}) implies Join-ex via Furedi:
    e(H) <= (sqrt(2)/2 + o(1)) n^{3/2} + p3 (Section 4).
  * The F witness-intersection graph is bipartite; a host that is a union of
    two matchings is deletion-free (Section 2.4).

Computed (exact SAT certificates, both solvers where noted):
  * All tested dense max-codegree-3 families have deletions: P_Q, B_Q,
    PG(3,2)/(11,6,3)/(15,7,3) triplanes, PG(2,Q)/Z3 at Q=7,13,
    srg(45,12,3,3) (all 78, prior), Furedi t=3 (prior).
  * Deletion-free examples all have p3 = O(1) or O(n):
    m=3 packing host (n=85, p3=3), safe 4-set host (n=85, p3=3),
    sparse high gadget (n=62, p3=1), PG(2,3) high gadget (n=28, p3=5),
    B_Q D=2 (n=33, p3=9), e=202 saturation (n=54, p3=14 high pairs),
    private K23 gadget (n=86, p3=1, prior).
  * A max-codegree-3 host above sqrt(2)/2 with a deletion:
    the 7x12 partition host (n=91, e=624, 0.7188, p3=441, class 0).
  * Sharp local 3-vs-4 threshold in the Furedi q=13 base: 3 neighbours
    deletion-free 12/12; 4 neighbours fatal 11/12 (one safe 4-set, p3=3).
  * B_Q direction threshold at Q=9: D=2 deletion-free (p3=9); D>=3 fatal.

Open:
  * The core bound: every deletion-free max-codegree-3 host with
    e = omega(n) has p3 = o(n^{3/2}) (equivalently, the removal cost of
    K23-removal-D3).  The stronger p3 = O(n) is supported by every example.
  * A proof that every sufficiently large symmetric lambda=3 design (triplane)
    contains a deletion.  The (25,9,3), (31,10,3), (71,15,3) triplanes are
    untested here.
  * The exact characterization of safe 4-sets in the Furedi base (the safe
    set has p3=3; the fatal sets have p3>=4 in the sample).
  * A lower bound on the vertex/edge transversal of B_Q; the greedy needs 20
    vertices at Q=9 and destroys the density, but this is not a proof.
  * W-ext and the target.  No target claim is made.

Numerical summary:
  deletion-free max-codegree-3 hosts found: p3 <= 14 (e=202 saturation),
    p3/n <= 0.26 (e=202), p3/n^{3/2} <= 0.035 (e=202);
  deletion-containing dense hosts: p3 = Theta(n^2) (designs), p3/n^{3/2}
    up to 0.508 (partition host, n=91).
```

The gap between `p3 = O(n)` and `p3 = Theta(n^2)` is real: no deletion-free
host with `p3` between these scales was found.  If the sublemma is true, the
most likely form is the strong **p3 = O(n)** bound for deletion-free
max-codegree-3 hosts with `e = omega(n)`.

## 14. Reproduction

```powershell
python scratch\erdos713_k23rem\triplane.py
python scratch\erdos713_k23rem\triplane_small.py all
python scratch\erdos713_k23rem\triplane_g25.py
python scratch\erdos713_k23rem\bq_dirs.py 9 1
python scratch\erdos713_k23rem\bq_dirs.py 9 7
python scratch\erdos713_k23rem\pg_quot.py 4
python scratch\erdos713_k23rem\pg_quot.py 7
python scratch\erdos713_k23rem\pg_quot_generic.py 7
python scratch\erdos713_k23rem\pg_quot_generic.py 13
python scratch\erdos713_k23rem\limited_pack.py 13 200
python scratch\erdos713_k23rem\pack_prefix.py
python scratch\erdos713_k23rem\high_gadget.py 13 300
python scratch\erdos713_k23rem\sparse_high.py 30
python scratch\erdos713_k23rem\high_gadget_pg23.py
python scratch\erdos713_k23rem\random_sets.py 13 12
python scratch\erdos713_k23rem\partition_add.py 13 7
python scratch\erdos713_k23rem\boundary_certs.py
python scratch\erdos713_k23rem\make_certs.py
python scratch\erdos713_k23rem\verify_claims.py
python scratch\erdos713_k23rem\invariants.py
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-k23rem\scratch\erdos713_k23rem\K23Rem.lean"
```

The deletion checks use `cadical195` and `glucose3` from `python-sat`; every
found mapping is verified injectively and edge by edge (`cert_*.json`,
`boundary_certs.py`, `make_certs.py`).  UNSAT results are solver answers, not
Lean theorems.

## 15. Commits and limitations

Commits on `worker/erdos713-k23rem` (pushed to origin):

```text
0219ac1cdd  K23REM: degree-four survival, low-pair bound, gadget trade-off,
            deletion-free/design boundary certificates, Lean core
<final>     K23REM: research log, mechanism ledger, exact frontier
```

The first push created the branch `worker/erdos713-k23rem` on `origin`
(`Rekkonnect/open-math-agents`).  No PR was opened.  The exact final log commit
is recorded in the DONE desk note and in the session report.

Limitations recorded explicitly:

* No proof or refutation of K23-removal-D3 or Join-ex.  The sublemma remains
  open; the strong `p3 = O(n)` form is supported by every example but not
  proved.
* The 3-vs-4 threshold and the partition-host deletion are computational
  results, not Lean theorems.  The safe 4-set is one finite exception; no
  asymptotic family of safe 4-sets was constructed.
* The `(25,9,3)`, `(31,10,3)`, and `(71,15,3)` triplanes are known to exist
  but were not constructed/tested.  A cyclic `(25,9,3)` or `(31,10,3)`
  difference set was not found (search failed/timed out); the known designs may
  be non-cyclic.
* The SAT certificates are finite; UNSAT is a solver answer, not a proof.
  The Lean file formalizes only the finite degree-four survival, the
  parity 2-coloring of the triples, and the max-degree-3 consequence.
* The direction deletion and greedy vertex deletion of `B_Q` are dead ends,
  not lower bounds on the minimum transversal.
* No W-ext or target claim is made; the target stub
  `proofs/Erdos713.erdos_713.parts.i.lean` is untouched.  No submission, no
  duplicate file, no PR.

Desk notes: PLAN/TAKING 1839390; DONE/DEAD END posted at the end of the pass.
