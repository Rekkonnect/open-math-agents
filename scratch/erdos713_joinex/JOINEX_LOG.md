# Erdos 713 (i) — Join-ex checker pass (`worker/erdos713-joinex`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-joinex`
Branch: `worker/erdos713-joinex`
Date: 2026-12-08
Role: checker teammate (lead @mkahugu). No release, no submission, no change to
the lead's files. Starts from `scratch/erdos713_k2join/K2JOIN_LOG.md`,
`scratch/erdos713_c4/WCODE4_LOG.md`, `scratch/erdos713_stab/STAB_LOG.md`, and
`scratch/erdos713_check/RESEARCH_LOG.md`.  The join/deletion characterization,
the `K_{2,3}`-free lower-bound family, the book/join threshold, and the
max-codegree-3 / 4-lemma work are settled input and are not redone.

**Headline.**  This pass attacks the remaining concrete sublemma

```text
(Join-ex)  For every eps > 0 there is n0 such that every n-vertex H with
           n >= n0 and e(H) >= (sqrt(2)/2 + eps) n^{3/2}
           contains F - {u,v} for some pair {u,v}.
```

No proof or refutation of Join-ex is claimed.  The pass produces:

1. **Two clean reductions of Join-ex (proved).**
   (a) If every bipartite deletion-free host satisfies
   `e <= (1/(2 sqrt 2) + o(1)) n^{3/2}` (call this **Bip-ex**), then Join-ex
   follows by taking a maximum cut.  The implication is one-directional; the
   bipartite threshold may be larger.  The finite bipartite deletion-free
   graph of Section 3 has coefficient 0.4158, well above 0.3536, so the
   maximum-cut route should be treated as a sufficient condition, not as a
   sharp strategy.
   (b) If every deletion-free host can be made `K_{2,3}`-free by deleting
   `o(n^{3/2})` edges (**K23-removal**), then Join-ex follows directly from
   Furedi's `K_{2,3}` bound, without a bipartiteness assumption.  This is the
   cleaner removal form of the problem (Section 2.2).
2. **The exact finite fragility of the sharp example.**  On the Furedi
   `K_{2,3}`-free graph at `q = 13` (`n = 84`, `e = 540`), adding one random
   edge keeps the host deletion-free (`e = 541`, coefficient 0.7027); adding
   two random edges (including far-apart choices) already creates a deletion
   (class 1, pair `(0,2)`, `e = 542`, coefficient 0.7040; mapping verified
   edge by edge).  At `q = 7` the exhaustive orbit check is stronger: 1,302
   of 1,305 pair orbits are fatal, the three exceptional safe pairs have no
   safe third edge, so **every three-edge addition is fatal** and the maximum
   deletion-free edge count in that family is 82 (coefficient 0.6974, below
   `sqrt(2)/2`).  The pattern is stable at `q = 17` for random edges
   (`+1` safe, `+2` fatal), but not proved for `q -> infinity`.
3. **Finite large deletion-free graphs.**  A greedy edge set followed by
   saturation on the bipartite coset host `B_Q` at `Q = 9` gives a 2-connected
   bipartite deletion-free graph with `n = 54`, `e = 151`, coefficient
   **0.3805** (verified deletion-free by cadical195 and glucose3).  A
   bipartite-only saturation reaches `n = 54`, `e = 165`, coefficient
   **0.4158**, still bipartite 2-connected deletion-free.  An unrestricted
   saturation reaches `n = 54`, `e = 202`, coefficient **0.5091**, still
   deletion-free (the added edges leave the B_Q bipartition, so this one is
   non-bipartite).  The literal finite Bip-ex at `0.3536` is far from true;
   the asymptotic statement remains open.
4. **A private-`K_{2,3}` family.**  Attaching two new vertices to three
   vertices of the Furedi `K_{2,3}`-free graph at `q = 13` gives a
   deletion-free host with a codegree-3 pair, `n = 86`, `e = 546`, coefficient
   **0.6845** (cadical195 and glucose3 UNSAT).  Hence a codegree-3 pair in a
   dense deletion-free host is not by itself fatal.  Attaching more disjoint
   gadgets dilutes (`2` vertices and `6` edges per gadget), so this family
   approaches `sqrt(2)/2` from below and does not refute Join-ex.
5. **A finite structural lemma, Lean-checked.**  Every deletion
   `F - {u,v}` contains an intact triple whose two witnesses have degree
   exactly 3 (their only surviving F-neighbours are the three points):
   a **private doubled triple**.  All 29 deletion classes are 2-degenerate,
   have maximum degree at most 4, and have bipartition sides at least 8.
   `scratch/erdos713_joinex/Jex.lean` compiles with Lean 4.33.1; axioms
   `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`.
6. **Dead ends recorded.**  The P_9 `k = 17` edge-transversal CEGAR did not
   converge (thousands of clauses, no UNSAT and no valid hitting set); the
   naive statement "any 2-connected bipartite host with a `K_{2,3}` and
   `e = omega(n)` contains a deletion" is false (the `PG(2,3)` incidence graph
   plus a private `K_{2,3}` 2-sum is deletion-free); the 4-fold Tutte
   12-cage / hexagon `H(2)` is deletion-containing (class 11), so it is not a
   deletion-free high-`W` example; and the `K_{2,3}`-free bipartite leading
   term is not the finite deletion-free threshold at `n = 54`.

The exact frontier after this pass is stated in Section 10.  The target stub
`proofs/Erdos713.erdos_713.parts.i.lean` is untouched; no W-ext or target claim
is made.

## 1. Definitions and the exact join interface

Notation as in the prior logs.  `F` is the 22-vertex Wang--Zhao graph: ten
points `a,b,c,e,f,p,q,r,s,t`, six triples

```text
abp, epq, qcf, bcr, ers, ast,
```

and two private witnesses on each triple; `V(F) = P ⊔ W`, `|P| = 10`,
`|W| = 12`, 36 point--witness edges.  `F` is bipartite, 2-connected, has max
codegree 3, and contains 18 four-cycles.

`W(G) = sum_{p in M} c(p)` is the weighted completion count of the prior logs.
For the join model `G = K_2 v H` with universal pair `{x,y}`:

```text
K_2 v H contains F  <=>  H contains F - {u,v} for some pair {u,v} of F.
```

This is Theorem 1.1 of `K2JOIN_LOG.md` (exact join/deletion characterization).
For `t = 2` the obstruction family is the 231 deletion graphs `F - {u,v}`,
falling into **29 isomorphism classes**.  A host `H` is called
**deletion-free** if it contains none of them; then `K_2 v H` is `F`-free.

## 2. Join-ex for bipartite hosts: the maximum-cut reduction

**Definition (Bip-ex).**

```text
(Bip-ex)  For every eps > 0 there is n0 such that every bipartite
          n-vertex H with n >= n0 and e(H) >= (1/(2 sqrt 2) + eps) n^{3/2}
          contains F - {u,v} for some pair {u,v}.
```

**Theorem 2.1 (maximum-cut reduction).**  `Bip-ex => Join-ex`.

*Proof.*  Let `H` be an `n`-vertex graph containing no `F - {u,v}`.  Take a
maximum cut `(A,B)` of `H`; the bipartite subgraph `H' = H[A,B]` has
`e(H') >= e(H)/2`.  A subgraph of a deletion-free graph is deletion-free
(deleting edges cannot create a copy), so `H'` is bipartite deletion-free.
By Bip-ex, for every `eps > 0` and large `n`,

```text
e(H') <= (1/(2 sqrt 2) + eps/2) n^{3/2}.
```

Hence

```text
e(H) <= 2 e(H') <= (1/sqrt 2 + eps) n^{3/2}
      = (sqrt(2)/2 + eps) n^{3/2}.
```

So every graph above `(sqrt(2)/2 + eps) n^{3/2}` contains a deletion. ∎

The reduction is one-directional: Bip-ex is a sufficient statement for
Join-ex, not a consequence of it.  The bipartite threshold can be larger than
`1/(2 sqrt 2)` without refuting Join-ex.  The finite examples of Section 3
show that the literal finite form of Bip-ex at `1/(2 sqrt 2)` is false, so the
reduction is only useful if the bipartite threshold is asymptotically
`1/(2 sqrt 2)`.

**Why `1/(2 sqrt 2)` is the natural bipartite constant.**  The ordinary
`K_{2,3}`-free Furedi graph has `e/n^{3/2} -> sqrt(2)/2 = 0.7071` and is
non-bipartite (computed: `bipartition` returns `None` for `q = 7,13`,
`t = 2`).  Its maximum cut has `e/2 -> 0.3536 n^{3/2}`, which is the
bipartite `K_{2,3}`-free extremal scale.  Thus the sharp ordinary example is
exactly twice a bipartite `K_{2,3}`-free graph at the max cut, and
`1/(2 sqrt 2)` is the only constant for which the maximum-cut argument is
sharp.

### 2.1 The three easy regimes

The codegree of a pair is the number of its common neighbours.  Three regimes
are already understood:

```text
max codegree <= 1  (C4-free):
  KST gives e <= (1/2) n^{3/2} + O(n) < 0.7071 n^{3/2};
  every C4-free host is deletion-free, so Join-ex holds with room.

max codegree <= 2  (K_{2,3}-free):
  Furedi gives e <= (sqrt(2)/2 + o(1)) n^{3/2};
  every K_{2,3}-free host is deletion-free, so this is the sharp lower-bound
  family (the ordinary Furedi graph is non-bipartite).

some pair has codegree >= 3:
  this is the only regime that can exceed sqrt(2)/2.
  The private-K_{2,3} gadget of Section 5.2 is a deletion-free example with a
  codegree-3 pair at coefficient 0.6845, so a single codegree-3 pair is not
  enough; the open case is a positive-density codegree-3 structure at
  coefficient above sqrt(2)/2.
```

The deletion patterns all contain a doubled triple (a `K_{2,3}`), so
deletion-free hosts can contain codegree-3 pairs only in configurations that
do not extend to the full 20-vertex pattern.  This is why the finite
bipartite saturation can go above 0.3536 while the `K_{2,3}`-free leading
term stays fixed.

### 2.2 The `K_{2,3}`-removal reduction

**Definition (`K23-removal`).**

```text
(K23-removal)  For every eps > 0 there is n0 such that every deletion-free
               n-vertex H with n >= n0 can be made K_{2,3}-free by deleting
               at most eps n^{3/2} edges.
```

**Theorem 2.2.**  `K23-removal => Join-ex`.

*Proof.*  Let `H` be deletion-free and `n` large.  Delete at most
`eps n^{3/2}` edges to obtain a `K_{2,3}`-free graph `H'`.  Furedi's theorem
for `K_{2,3}` gives

```text
e(H') <= (sqrt(2)/2 + o(1)) n^{3/2}.
```

Hence

```text
e(H) <= e(H') + eps n^{3/2}
      <= (sqrt(2)/2 + eps + o(1)) n^{3/2}.
```

So every graph above `(sqrt(2)/2 + eps) n^{3/2}` contains a deletion. ∎

This is the sharp form of the removal/supersaturation attack: the 29 deletion
patterns are avoided, and the task is to show that the codegree-3 structure
they force can be removed without losing a positive fraction of the edges.
It does **not** require the host to be bipartite, so it is a cleaner route
than Bip-ex.  The finite deletion-free certificates are consistent:

```text
n=54,e=202:  14 codegree-3 pairs, so <=14 edge deletions make it K_{2,3}-free;
n=54,e=165:  16 codegree-3 pairs and one codegree-4 pair; removal cost
             16*1 + 1*2 = 18 edge deletions (bipartite saturation);
n=86,e=546:  1 codegree-3 pair (the private K_{2,3} gadget);
q=7,e=82:    the two added edges create only the codegree-3 pairs they must;
books K_{2,M}: cost M-2 = O(n) but e = O(n);
doubled partial STS: cost O(n) and e = O(n).
```

The open case is exactly: a deletion-free host with `e = omega(n)` whose
codegree-3 structure cannot be removed by `o(n^{3/2})` edges.  No such host
was found.

**The max-codegree-3 special case.**  If every pair has at most 3 common
neighbours, the removal cost is exactly the number of codegree-3 pairs (each
such pair is one `K_{2,3}`, and deleting one edge per pair makes the graph
`K_{2,3}`-free).  All finite deletion-free max-codegree-3 examples have
`O(n)` codegree-3 pairs:

```text
n=54,e=202: 14 pairs (max codegree 3);
n=86,e=546: 1 pair (the private K_{2,3});
K5: 10 pairs, n=5;
disjoint K5: 2n pairs, e=O(n);
doubled partial STS: b pairs = O(n) when e=O(n);
books K_{2,M}: codegree M, not max 3; cost O(n) and e=O(n).
```

The known max-codegree-3 hosts with many codegree-3 pairs (`P_Q`, the
Furedi `t=3` graph, the 78 `srg(45,12,3,3)` graphs, `B_Q`) are all
**deletion-containing**.  So the intermediate sublemma

```text
(K23-removal-D3)  A deletion-free host with max codegree <= 3 has
                  o(n^{3/2}) codegree-3 pairs (or e = O(n)).
```

is a plausible first step.  It would prove K23-removal for max-codegree-3
hosts; hosts with codegree >= 4 still need a separate argument (the books
`K_{2,M}` have removal cost O(n) but the general high-codegree interactions
are open).

## 3. Finite large deletion-free hosts: the literal Bip-ex constant is not finite

The bipartite coset host `B_Q` (Wang--Zhao) is

```text
V = F_Q x (F_Q/F_3), two copies; (x,Y) ~ (a,B) iff Y + B = a x,
n = 2 Q^2/3, e = Q^3/3, e/n^{3/2} = sqrt(3)/(2 sqrt 2) = 0.6124,
max codegree 3.
```

`B_Q` is `F`-free (Wang--Zhao Proposition 2.1) but **not** deletion-free: at
`Q = 9` and `Q = 27` the deletion finder returns class 0 (pair `(0,1)`).

**Finite bipartite certificate.**  `hitset_bq2_random_3.json` records 92 edges
of `B_Q` at `Q = 9` (`n = 54`, `e = 243`); deleting them leaves a graph with

```text
n = 54, e = 151, coefficient e/n^{3/2} = 0.3805,
2-connected, bipartite, codegree histogram {0: 915, 1: 320, 2: 185, 3: 11},
deletion-free (cadical195 and glucose3, 2.9 s / 2.7 s).
```

The bipartite `K_{2,3}`-free leading term at `n = 54` is
`0.3536 * 54^{3/2} = 140.3`, so this graph is **10.7 edges above** the leading
term.  It is a genuine finite counterexample to the literal statement
`e <= (1/(2 sqrt 2)) n^{3/2} + O(1)` with a small absolute `O(1)`, and it
shows that the asymptotic quantifier in Bip-ex is essential.  The excess is
consistent with a lower-order `O(n)` correction; it does not refute the
asymptotic Bip-ex.

**Saturation, unrestricted.**  `saturate.py` adds missing edges one at a time
while the deletion check stays UNSAT.  Starting from the above graph, 200
checks added 39 edges and reached `e = 190` (coefficient 0.4788); a further
400 checks from that state added 12 more edges and reached

```text
n = 54, e = 202, coefficient 0.5091, deletion-free,
codegree histogram {0: 449, 1: 636, 2: 332, 3: 14} (at e=190:
{0: 544, 1: 595, 2: 278, 3: 14}), 2-connected.
```

The added edges include intra-part edges of the B_Q bipartition, so this
saturated graph is non-bipartite; it is an ordinary deletion-free graph with
finite coefficient 0.5091 at `n = 54`.  Certificate:
`saturate_bq9best_e202.json` (verified deletion-free by cadical195 10.9 s and
glucose3 8.5 s).

**Saturation, bipartite only.**  `saturate_bip.py` starts from the 151-edge
bipartite graph and only adds missing cross-part edges of the B_Q bipartition.
400 checks added 14 edges and reached

```text
n = 54, e = 165, coefficient 0.4158, bipartite, 2-connected,
deletion-free (cadical195 4.8 s; glucose3 4.0 s).
```

Certificate: `saturate_bip_1.json`.  So the finite bipartite deletion-free
threshold at `n = 54` is at least 0.4158, well above `1/(2 sqrt 2) = 0.3536`.

These finite numbers do **not** give an asymptotic family and do not prove the
bipartite threshold is above 0.3536 asymptotically.  They do show that the
literal finite Bip-ex at 0.3536 is far from true, that a proof of Bip-ex cannot
be a simple small-excess statement, and that the maximum-cut route is only
sharp if the bipartite threshold is asymptotically exactly `1/(2 sqrt 2)`.
The finite data makes that sharpness unlikely; the maximum-cut reduction is
therefore a sufficient route, not a proof strategy that matches the observed
threshold.

## 4. The sharp finite boundary in the Furedi `K_{2,3}` family

Let `H_q` be the Furedi `K_{2,3}`-free graph (`t = 2`):

```text
q = 13: n = 84, e = 540, e/n^{3/2} = 0.7014, max codegree 2.
```

Adding `k` random missing edges (seed 1) and running the exact deletion
finder:

```text
k = 1: e = 541, coefficient 0.7027, deletion NONE
k = 2: e = 542, coefficient 0.7040, deletion class 1, pair (0,2)  [verified]
k = 3: e = 543, coefficient 0.7053, deletion class 0, pair (0,1)
k = 4: e = 544, coefficient 0.7066, deletion class 0
k = 5: e = 545, coefficient 0.7079, deletion class 0
```

The `k = 2` deletion mapping was verified injectively and edge by edge
(`verify_results.py`).  Thus the finite deletion-free graph is one edge below
the `k = 2` graph; the first deletion appears at `e = 542`, only 2 edges above
the extremal `K_{2,3}`-free graph at this `q`.  At `q = 17` (`n = 144`,
`e = 1216`, coefficient 0.7037) the same seed gives

```text
k = 1: e = 1217, coefficient 0.7043, deletion NONE
k = 2: e = 1218, coefficient 0.7049, deletion class 1, pair (0,2)
k = 3: e = 1219, coefficient 0.7054, deletion class 0, pair (0,1)
```

so the random-edge pattern is stable: one extra edge is safe, two create a
deletion.

### 4.1 Exhaustive finite saturation at `q = 7`

The `q = 7` Furedi graph has `n = 24`, `e = 80`, coefficient 0.6804,
automorphism group 16 (networkx), 196 missing edges, 19,110 unordered pairs
of missing edges, and 1,305 pair orbits under the automorphism group.
`pair_orbits.py 7` checks one representative per orbit:

```text
1,302 pair orbits fatal (a deletion is found);
3 pair orbits safe:
  (0,19),(0,20);   (0,20),(11,20);   (1,5),(5,21)
  (each safe pair shares a vertex; each gives e = 82, coefficient 0.6974).
```

For each of the three safe pairs, all 194 possible third-edge additions were
checked and **all are fatal** (no solver budget exhausted).  Therefore every
set of at least three added edges contains a deletion; the maximum
deletion-free graph in this add-edges family has `e = 82`, coefficient
`0.6974`, below `sqrt(2)/2 = 0.7071` (the threshold at `n = 24` is `e >= 84`).
This is a finite exhaustive certificate, not an asymptotic theorem.  It shows
that the naive "any two edges are fatal" statement is false (there are three
exceptional safe pairs), but **every three-edge set is fatal** at `q = 7`.

At `q = 13` the safe pairs are rare: 30 random **star pairs** (two missing
edges sharing a vertex, the pattern of the three q=7 safe pairs) were all
fatal (class 1).  So the q=7 safe pairs are a small-q exception in the
sampled q=13 star-pair family; a full q=13 orbit enumeration (about 180,000
pair orbits under the 24 automorphisms) was not attempted.

**Conjecture 4.1 (Furedi 3-edge saturation).**  For every prime power `q`
with `2 | q-1`, every set of three missing edges added to the Furedi
`K_{2,3}`-free graph `H_q` creates a copy of `F - {0,2}` (or some other
deletion).  Equivalently, the deletion-free maximum in the add-edges family
is `e(H_q) + 2`.  The conjecture is **proved exhaustively for q = 7** and
supported by random/star-pair tests at `q = 13, 17`; it is not proved for
general `q`.  If true, it shows the natural extremal family cannot be boosted
above `sqrt(2)/2` by more than two edges, and any counterexample to Join-ex
must be a genuinely different host.

## 5. Private doubled triples and the private-`K_{2,3}` family

### 5.1 Every deletion contains a private doubled triple

A doubled triple in a deletion `D = F - {u,v}` is a triple of points with both
witnesses surviving.  It is **private** if both witnesses have degree exactly 3
in `D`, i.e. their only surviving `F`-neighbours are the three points of the
triple.

**Theorem 5.1 (private doubled triple).**  For every pair of distinct vertices
`{u,v}` of `F`, `F - {u,v}` contains a private doubled triple.

This is a finite check over the 231 pairs.  It is Lean-checked in
`Jex.lean` as `private_triple_pair` and `private_witness_nbrs` (the latter also
states that every surviving `F`-neighbour of a private witness is one of the
three points).  The Python profile `deletion_profiles.py` shows the same
statement class by class; every class has at least one triple with witness
external degree 0.

Consequences for a deletion-free host: every `K_{2,3}` in the host that could
be the private triple of a deletion must avoid the rest of the deletion
pattern.  A private `K_{2,3}` alone is not a deletion; Section 5.2 gives a
dense deletion-free host containing one.

### 5.2 The private-`K_{2,3}` gadget is not fatal

Take the Furedi `K_{2,3}`-free graph at `q = 13` (`n = 84`, `e = 540`) and add
two new vertices `x,y`, both adjacent exactly to three existing vertices
`a,b,c` (a private `K_{2,3}` on `x,y`).  Then

```text
n = 86, e = 546, coefficient 0.6845,
deletion-free (cadical195 43.4 s; glucose3 58.0 s, both UNSAT).
```

This is a **non-bipartite** deletion-free host with a codegree-3 pair, at a
coefficient close to `sqrt(2)/2`.  It shows that a codegree-3 pair in a dense
host does not by itself force a deletion.  Attaching more disjoint gadgets
costs 2 vertices and 6 edges each and dilutes the coefficient, so this family
converges to `sqrt(2)/2` from below and does not refute Join-ex.

### 5.3 All 29 deletions are 2-degenerate, max degree 4, both sides at least 8

Computed on the 29 classes (`deletion_profiles.py`; Lean-checked side counts
in `Jex.lean`):

```text
degeneracy 2 for all 29 classes;
maximum degree at most 4 in every deletion;
the 10/12 bipartition of F leaves at least 8 points and at least 8 witnesses
after deleting any two vertices (so every deletion has both sides >= 8);
every deletion contains a private doubled triple.
```

The 2-degeneracy is the hypothesis of the Alon--Krivelevich--Sudakov theorem
`ex(n, D) = O(n^{3/2})`, but that theorem does not give the sharp constant
`1/(2 sqrt 2)`.

## 6. Hitting-set / removal experiments (dead ends and bounds)

### 6.1 P_9

`P_9` is the ordinary coset host (`n = 27`, `e = 117`, coefficient 0.834) and
is `F`-free but deletion-containing.  Greedy edge deletion gives a
deletion-free subgraph with

```text
n = 27, e = 78, coefficient 0.556 (39 deletions, mode max);
n = 27, e = 73, coefficient 0.520 (44 deletions, mode min).
```

The budget for keeping coefficient above `sqrt(2)/2` is
`117 - 0.7071 * 27^{3/2} = 117 - 99.2 = 17.8`, so these greedy hitting sets
are far above the budget.

**CEGAR dead end.**  `cegar_hit.py pq9 17` adds one clause per deletion copy
found and solves a cardinality-constrained SAT instance.  It ran for thousands
of rounds (6,800+ clauses) without reaching UNSAT or a valid hitting set; the
deletion copies are too numerous for this clause-learning direction.  This is
recorded as a dead end, not a lower bound.

### 6.2 B_Q at Q = 9 and Q = 27

Greedy deletion from `B_Q` (`n = 54`, `e = 243`, coefficient 0.6124) gives
deletion-free graphs in the range `e = 135..151` (coefficient 0.34..0.3805)
depending on the seed.  The best (`hitset_bq2_random_3.json`, `e = 151`) is
the certificate of Section 3.  The greedy is not optimal; the saturation in
Section 3 adds 39 edges back.

At `Q = 27` (`n = 486`, `e = 6561`, coefficient 0.6124) the same random
greedy (seed 11) was run for 2,060 deletions in a one-hour budget, still
finding class 0 at the stop:

```text
deletions = 2060 (31.4% of the edges), e = 4500, coefficient 0.4200,
last class found = 0 (pair (0,1)).
```

So the greedy path used 2,060 deletions (31.4% of the edges) and was still
finding class 0 at the time budget; this is an upper-bound trajectory, not a
lower bound on the minimum transversal.  The coefficient trajectory is
consistent with a finite coefficient around 0.4, but it does not settle the
asymptotic bipartite threshold.  The partial state is
`hitset_bq3_random_11.json` (300 deletions, `e = 6261`); the 2,060-deletion
state was not saved because the run was killed by its time budget before
`max_steps`.

### 6.3 The 4-fold hexagon is deletion-containing

The 4-fold Tutte 12-cage / split Cayley hexagon `H(2)` (points 63, four copies
of each line, `n = 315`, `e = 756`, coefficient 0.1352) contains a deletion:
the finder returns class 11 (pair `(1,3)`) immediately.  Its codegree histogram
is `{0: 45864, 1: 3024, 3: 378, 4: 189}`.  So the F-free hexagon family is not
a deletion-free high-`W` example; it reinforces that F-freeness does not imply
deletion-freeness.

### 6.4 The 2-connected block counterexample

The 2-sum of the `PG(2,3)` incidence graph (`n = 26`, `e = 52`,
coefficient 0.3922) with a private `K_{2,3}` gadget along an edge gives

```text
n = 29, e = 57, coefficient 0.3650, deletion NONE.
```

This is a 2-connected bipartite deletion-free host with a `K_{2,3}` and
`e = omega(n)` (for the scaled `PG(2,q)` family), so the naive block statement
"2-connected + `K_{2,3}` + `e = omega(n)` => deletion" is false.  The graph
stays at the bipartite `K_{2,3}`-free leading coefficient plus `O(1)`; it is a
bounded gadget, not a positive-density `K_{2,3}` structure.

### 6.5 Blow-ups of the finite bipartite saturation contain deletions

The natural attempt to turn the `n = 54`, `e = 165` bipartite deletion-free
graph `S` into an asymptotic family is the lexicographic blow-up `S[I_t]`
(replace each vertex by an independent set of size `t`, complete bipartite
between adjacent classes).  It has `n = 54t`, `e = 165 t^2`, coefficient
`0.4158 sqrt(t)`, so `t = 3` would already exceed `sqrt(2)/2`.

The `t = 2` blow-up (`n = 108`, `e = 660`, coefficient 0.5880) contains a
deletion: class 0, pair `(0,1)`, found by cadical195 in 0.5 s.  So the blow-up
route is dead; the twin classes create the codegree structure that the
deletion pattern needs.  This is another instance of the
"small gadget / blow-up dilutes or creates a deletion" pattern.

## 7. The `c = 4` small-overlap branch (status only)

The separate `c = 4` branch is not attacked in this pass.  The prior facts
stand: `W(K_{2,4}) = 12`; the `P_9 + K_{2,4}` 2-sum is `F`-free at `n = 31`,
coefficient 0.7242; the `P_27 + K_{2,4}` 2-sum contains `F`.  The pair is a
bounded defect, and any proof must show that the quadratic `W` comes from the
rest of the host or dilutes.  A new finite data point: the `n = 54`, `e = 165`
bipartite deletion-free saturation graph has one codegree-4 pair and is
deletion-free at coefficient 0.4158, so a codegree-4 pair alone is not fatal;
the c=4 branch needs the high-`W`/density interaction.  Join-ex does not
remove this branch; it only removes the universal-pair model if Join-ex is
proved.

## 8. Lean

`scratch/erdos713_joinex/Jex.lean` compiles with Lean 4.33.1 in the pinned
`formal-conjectures` environment:

```text
Erdos713Jex.private_triple_pair      (every deletion has a private doubled triple)
Erdos713Jex.private_witness_nbrs      (the private witnesses' only F-neighbours are the 3 points)
Erdos713Jex.deletion_maxdeg_le_four   (max degree <= 4 in every deletion)
Erdos713Jex.points_left_ge_eight      (at least 8 points survive)
Erdos713Jex.wits_left_ge_eight        (at least 8 witnesses survive)
```

Axiom checks:

```text
'private_triple_pair'      [propext, Classical.choice, Quot.sound]
'private_witness_nbrs'     [propext, Classical.choice, Quot.sound]
'deletion_maxdeg_le_four'  [propext, Classical.choice, Quot.sound]
'points_left_ge_eight'     [propext, Quot.sound]
'wits_left_ge_eight'       [propext, Quot.sound]
```

No `sorry`, no `native_decide`.  The previous
`scratch/erdos713_k2join/K2Join.lean` (`intact_triple_pair`,
`k23_free_no_deletion`) remains valid and is the `K_{2,3}`-free core.

Compile command:

```powershell
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-joinex\scratch\erdos713_joinex\Jex.lean"
```

## 9. Mechanism ledger (the ten requested attacks)

| # | Mechanism | Outcome |
|---|---|---|
| 1 | Supersaturation/removal for the 231 deletions | **Conditional reduction**: `K23-removal` (every deletion-free H can be made K_{2,3}-free by deleting o(n^{3/2}) edges) implies Join-ex directly via Furedi; a dense deletion-free bipartite host with the analogous property gives Bip-ex. No general removal theorem proved. The private-triple lemma and the 2-degeneracy of all 29 classes are the new finite inputs. The finite bipartite threshold is at least 0.4158 at `n=54`, so Bip-ex at 0.3536 is not a finite-excess statement |
| 2 | Stability of the Furedi `K_{2,3}` extremal | **Finite fragility**: at `q = 13`, random `+1` edge is deletion-free, `+2` edges create a deletion (class 1, verified); at `q = 7`, exhaustive 1,305 pair orbits give 1,302 fatal and 3 safe pairs, and all three safe pairs have no safe third edge, so every 3-edge set is fatal; no asymptotic stability proof |
| 3 | Exact `K_{2,3}` supersaturation comparison | Compared the `K_{2,3}`-free (0.7071, deletion-free), `K_{2,4}`-free (0.8660, deletion-containing at `q=13,19`), `B_Q` (0.6124, deletion-containing) and `P_Q` (0.8660, deletion-containing) families; the finite bipartite excess is quantified |
| 4 | Counterexample search at increasing `n` | No deletion-free host above `sqrt(2)/2` found. Best non-bipartite deletion-free: Furedi `K_{2,3}` at 0.7071 (asymptotic), private-`K_{2,3}` gadget at 0.6845 (finite), and the unrestricted saturation at `n=54,e=202` with 0.5091. Best finite bipartite: 0.4158 at `n=54,e=165` |
| 5 | Deletion classes: 29 classes, max codegree 3, doubled triples | **Proved/computed**: all 29 are 2-degenerate, max degree 4, both sides >= 8, and contain a private doubled triple; Lean-checked |
| 6 | Join normalization | The sharp threshold `sqrt(2)/2` is conjectural; lower bound is the Furedi `K_{2,3}` family (non-bipartite), upper bound `sqrt(3)/2` is Wang--Zhao Lemma 3.1. The maximum-cut reduction isolates Bip-ex at `1/(2 sqrt 2)` |
| 7 | KST/removal/DRC | CEGAR at `P_9`, `k = 17` did not converge (dead end); the `K_{2,3}`-free bipartite constant is `1/(2 sqrt 2)` but the finite deletion-free graph at `n = 54` exceeds it by 10.7 edges |
| 8 | Finite certification | `n = 54, e = 151` 2-connected bipartite deletion-free (cadical195 + glucose3); `n = 54, e = 165` bipartite and `e = 202` ordinary after saturation; `n = 86, e = 546` private-`K_{2,3}` deletion-free; `q = 7` exhaustive: every 3-edge addition to the Furedi host is fatal, max 82 (0.6974); `q = 13/17` random `+1` safe, `+2` fatal; `+2`-edge Furedi deletion mapping verified |
| 9 | `c = 4` `K_{2,4}` branch | Not attacked; prior `W = 12`, `P_9+K_{2,4}` 2-sum F-free at 0.7242, `P_27+K_{2,4}` contains F. Remains open |
| 10 | Lean 4.33.1 | `Jex.lean` compiles; five finite declarations; axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`/`native_decide` |
| 11 | Blow-up/lift constructions | **Dead end**: the lexicographic blow-up of the `n=54,e=165` bipartite deletion-free graph contains a deletion already at `t=2` (class 0, 0.5 s); lifts dilute by `1/sqrt(t)` |

## 10. Exact verified frontier

```text
Join-ex  <=>  every deletion-free n-vertex H has
             e(H) <= (sqrt(2)/2 + o(1)) n^{3/2}.

Proved:
  * K_{2,3}-free H => deletion-free, and the Furedi K_{2,3}-free family is
    non-bipartite with e/n^{3/2} -> sqrt(2)/2 = 0.7071 (lower bound);
  * deletion-free => F-free, and Wang-Zhao Lemma 3.1 gives
    e(H) <= (sqrt(3)/2 + o(1)) n^{3/2} = 0.8660 (upper bound);
  * maximum-cut reduction: Bip-ex => Join-ex;
  * K23-removal reduction: every deletion-free H can be made K_{2,3}-free by
    deleting o(n^{3/2}) edges => Join-ex (directly, via Furedi);
  * every deletion is 2-degenerate, has max degree <= 4, both bipartition
    sides >= 8, and contains a private doubled triple (Lean);
  * finite certificates: n=54,e=151 bipartite deletion-free (0.3805);
    n=54,e=165 bipartite deletion-free after bipartite saturation (0.4158);
    n=54,e=202 ordinary deletion-free after unrestricted saturation (0.5091);
    n=86,e=546 private-K_{2,3} deletion-free (0.6845); Furedi q=13 +1 edge
    deletion-free (0.7027), +2 edges deletion-containing (0.7040, verified).

Open:
  * K23-removal: every deletion-free H with e=omega(n) can be made
    K_{2,3}-free by deleting o(n^{3/2}) edges (sufficient for Join-ex
    directly, without a bipartiteness assumption; the main removal form);
  * K23-removal-D3: the same for max-codegree-3 hosts, where the cost is the
    number of codegree-3 pairs; all known dense max-codegree-3 hosts
    (`P_Q`, Furedi t=3, srg(45,12,3,3), `B_Q`) are deletion-containing;
  * Bip-ex at 1/(2 sqrt 2): every bipartite deletion-free H has
    e <= (1/(2 sqrt 2)+o(1)) n^{3/2}.  The finite lower bound 0.4158 at
    n=54 makes this sufficient route unlikely to be sharp, but does not
    refute the asymptotic statement;
  * Join-ex at sqrt(2)/2 (equivalently, the general deletion-free extremal
    constant is sqrt(2)/2);
  * the c=4 K_{2,4} small-overlap branch;
  * Furedi 3-edge saturation (Conjecture 4.1): every three missing edges
    added to H_q create a deletion; proved exhaustively at q=7, open for
    general q;
  * W-ext and the target.

The literal finite Bip-ex at n=54 is far from true (the 151- and 165-edge
graphs), so the asymptotic statement is essential.  No W-ext or target claim
is made.
```

## 11. Reproduction

```powershell
python scratch\erdos713_joinex\bq.py 2
python scratch\erdos713_joinex\bq.py 3
python scratch\erdos713_k2join\add_edges.py 13 1 2 3 4 5
python scratch\erdos713_k2join\add_edges.py 17 1 2 3
python scratch\erdos713_joinex\batch_edges.py 13 2 10 3000
python scratch\erdos713_joinex\pair_orbits.py 7 3000
python scratch\erdos713_joinex\star_pairs.py 13 30
python scratch\erdos713_joinex\join_ex_probe.py furedi 7 6
python scratch\erdos713_joinex\private_k23.py furedi 7
python scratch\erdos713_joinex\private_k23.py furedi 13
python scratch\erdos713_joinex\greedy_hit.py pq9 max 1
python scratch\erdos713_joinex\greedy_hit.py bq2 random 3
python scratch\erdos713_joinex\greedy_hit.py bq3 random 11 3000
python scratch\erdos713_joinex\saturate.py bq9best 1 200
python scratch\erdos713_joinex\saturate_bip.py 1 400
python scratch\erdos713_joinex\deletion_profiles.py
python scratch\erdos713_joinex\pg_k23.py 3
python scratch\erdos713_joinex\hexagon_deletion.py
python scratch\erdos713_joinex\blowup_sat.py 2
python scratch\erdos713_joinex\verify_results.py
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-joinex\scratch\erdos713_joinex\Jex.lean"
```

The deletion checks use `cadical195` (and `glucose3` for the two independent
verifications); every found mapping is verified injectively and edge by edge
by `verify_results.py` or the probe's verifier.  UNSAT results are solver
answers, not Lean theorems.

## 12. Commits, certificates, and limitations

Certificates in `scratch/erdos713_joinex/`:

```text
hitset_pq9_max_1.json, hitset_pq9_min_1.json       P_9 greedy deletion sets
hitset_bq2_random_3.json                           92-edge B_Q certificate (e=151)
hitset_bq2_max_1.json, hitset_bq2_random_2.json, ...  other seeds
saturate_bq9best_1.json                            e=190 unrestricted saturation
saturate_bq9best_e202.json                         e=202 unrestricted saturation
saturate_bip_1.json                                e=165 bipartite saturation
hitset_bq3_random_11.json                          partial Q=27 greedy (300 deletions)
copies_pq9.json                                    (empty; the VF2 enumeration of
                                                    all P_9 copies did not finish)
```

Limitations recorded explicitly:

* No proof or refutation of Join-ex or Bip-ex.  The maximum-cut reduction is
  one-directional and does not bound the bipartite threshold.
* The `n = 54, e = 151`, `e = 165` and `e = 202` graphs are finite; no
  infinite family above `1/(2 sqrt 2)` (bipartite) or above `sqrt(2)/2`
  (ordinary) was found.
* The `K_{2,3}`-removal/CEGAR route did not converge; no lower bound on the
  `P_9` transversal beyond the greedy upper bounds is claimed.
* The private-`K_{2,3}` gadget family is finite (`q = 13`); the asymptotic
  dilution is computed, not formalized.
* The 4-fold hexagon deletion check is a SAT answer (class 11), not a Lean
  theorem.
* The finite structural lemmas are Lean-checked; the asymptotic theorems
  (Furedi, Wang--Zhao) are paper-level and not formalized.

Commits on `worker/erdos713-joinex` (pushed to origin):

```text
ecf1ff2d1c  Join-ex attack, max-cut Bip-ex reduction, finite certificates,
            private-triple Lean core
b416e4d36d  exhaustive q=7 three-edge saturation, bipartite/unrestricted
            saturation certificates, exact frontier update
0bb768363c  K23-removal reduction, max-codegree-3 removal sublemma,
            addendum note
e18c3bc147  correct e=165 codegree profile, c=4 finite data point
bf3e30b6bd  Furedi 3-edge saturation conjecture and final frontier
```

Desk notes: PLAN/TAKING 1830267, addendum 1835537, DONE/DEAD END 1836171.
No target submission, no duplicate file.
