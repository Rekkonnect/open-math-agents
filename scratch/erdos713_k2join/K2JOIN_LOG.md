# Erdos 713 (i) — K_2-join trade-off checker pass (`worker/erdos713-k2join`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-k2join`
Branch: `worker/erdos713-k2join`
Date: 2026-12-08
Role: checker teammate (lead @mkahugu). No release, no submission, no change to
the lead's files. Starts from `scratch/erdos713_c4/WCODE4_LOG.md`,
`scratch/erdos713_stab/STAB_LOG.md`, `scratch/erdos713_hwext/HWEXT_LOG.md`,
`scratch/erdos713_check/RESEARCH_LOG.md`. The max-codegree-3, join-book,
C4-obstruction and 4-lemma work is settled input and is not redone.

**Headline.** The pass attacks the exact remaining frontier, the non-book
non-C4-free codegree>=4 high-W case, through the K_2-join model

```text
G = K_2 v H,   the pair {x,y} is universal, C = N(x) cap N(y) = V(H).
```

Three results change the frontier.

1. **Exact join/deletion characterization (proved).**
   `K_t v H` contains `F` iff `H` contains `F - S` for some `S` subset of
   `V(F)` with `|S| <= t`.  For `t = 2` this is exactly the 231 deletion
   graphs `F - {u,v}`.  The C4 pass's statement "the join is F-free only if
   the host is C4-free" is a sufficient condition, not a characterization:
   `K_2 v K_{7,M}` is F-free and `K_{7,M}` has C4s.

2. **The `1/2` conjecture is FALSE (proved, infinite family).**
   Every `F - {u,v}` contains an *intact triple*: three points with both
   witnesses present, i.e. a doubled triple / a `K_{2,3}` on the witness
   pair.  Hence every `K_{2,3}`-free host `H` (max codegree at most 2) gives
   an F-free join `K_2 v H`.  Furedi's extremal `K_{2,3}`-free graphs
   (`n = (q^2-1)/2`, degree `q` or `q-1`) then give

   ```text
   G_q = K_2 v H_q:  F-free, codegree(x,y) = n_H,  W(G_q) = Theta(n^2),
                     e/n^{3/2} -> sqrt(2)/2 = 0.7071...
   ```

   So an F-free `K_2 v H` with `W = Theta(n^2)` can have
   `e(H) = (sqrt(2)/2 - o(1)) n_H^{3/2}`, not `(1/2+o(1)) n_H^{3/2}`.  The
   explicit finite witness `K_2 v` (biplane 2-(11,5,2) incidence graph) is
   F-free with `n = 24`, `e = 100`, coefficient `0.8505` (SAT verified).
   This is the first infinite F-free codegree>=4 high-W family above the
   polarity join's `1/2`; it is not a book and not C4-free.

3. **The corrected threshold conjecture is `sqrt(2)/2`, with `sqrt(3)/2` the
   trivial upper limit (evidence, not proof).**  The checked boundary:
   Furedi `K_{2,3}`-free `+1` random edge is F-free; `+2` edges create a
   deletion.  One twin is F-free; two twins create a deletion.  Furedi's
   `K_{2,4}`-free graph at `q = 13` (`H`-coefficient `0.8543`) has an F-join
   (verified), and so does `q = 19`.  The trivial upper limit is
   `sqrt(3)/2` (Wang--Zhao Lemma 3.1), so `T` is in `[sqrt(2)/2, sqrt(3)/2]`;
   the Furedi `K_{2,4}`-free family does **not** witness `T >= 0.854`.  The
   natural sharp value is `sqrt(2)/2`.

The **weakest remaining sublemma** is now:

```text
(Join-ex)  For every eps > 0 there is n0 such that every n-vertex H with
           n >= n0 and e(H) >= (sqrt(2)/2 + eps) n^{3/2} contains
           F - {u,v} for some pair {u,v} subset of V(F).
```

`Join-ex` would prove that the universal-pair model cannot reach the extremal
coefficient, hence would remove the join branch of the codegree>=4 W-ext
gap.  It does **not** prove W-ext: the case of a codegree-4 pair with a small
common neighbourhood (`c = 4`, the `K_{2,4}` book) remains the separate hard
subcase; there the pair itself contributes only `W = 12`.

No W-ext or target claim is made.  The target stub is untouched.

## 1. Definitions and the exact join characterization

Notation as in the prior logs.  `F` is the 22-vertex Wang--Zhao graph: ten
points `a,b,c,e,f,p,q,r,s,t`, six triples

```text
abp, epq, qcf, bcr, ers, ast,
```

and two private witnesses on each triple; 36 point--witness edges,
`V(F) = P ⊔ W`, `|P| = 10`, `|W| = 12`.  `F` is bipartite, 2-connected, max
codegree 3 (two witnesses of one triple have the three points as common
neighbours), and has 18 four-cycles organised as 6 triples x 3 point-pairs.

`W(G) = sum_{p in M} c(p)`, `c(p)` the codegree, `M` the pairs with at least
two completions (a completion is a vertex adjacent to at least two common
neighbours of the pair).

**Theorem 1.1 (join characterization).**  For every graph `H` and every
`t >= 0`,

```text
K_t v H contains F  <=>  there is S subset of V(F) with |S| <= t
                         such that F - S is a subgraph of H.
```

*Proof.*  (`<=`)  Map `S` into the clique (injectively; `|S| <= t`) and
`F - S` into `H`.  Every edge of `F` either has both ends outside `S` (mapped
into `H`) or at least one end in `S` (mapped to a clique vertex, adjacent to
everything).  Extra host edges are allowed, so this is an embedding.

(`=>`)  Let `phi` be an injective edge-preserving map `V(F) -> V(K_t) ⊔ V(H)`.
Let `S = phi^{-1}(V(K_t))`; then `|S| <= t`.  For an edge `uv` of `F` with
`u,v ∉ S`, both images lie in `H` and the edge is present in `H`.  Hence
`F - S` embeds in `H`.  ∎

For `t = 2`, `K_2 v H` is F-free iff `H` avoids all 231 graphs `F - {u,v}`.
This is the exact finite interface.  The C4 obstruction (F has 18 C4s, min
vertex cover 6) gives a sufficient condition: if `H` is C4-free then every
`F - {u,v}` contains a C4, so `K_2 v H` (indeed `K_t v H`, `t <= 5`) is
F-free.  The polarity join is the extremal instance at coefficient `1/2`.

**Correction to the prior dead-end note.**  The C4 pass's note
(`scratch/erdos713_c4/note_deadend.md` §2) says the join "can be F-free only
if the host is C4-free".  That is false as a characterization; the correct
statement is Theorem 1.1.  Concrete counterexample: `K_2 v K_{7,M}` is
F-free (`K_{7,M}` has `min side 7 < 8`, the minimum side of any `F - {u,v}`),
while `K_{7,M}` has C4s.  Verified: `K_{7,12}` contains no deletion, and the
join is F-free (SAT, `n = 21`, 25.7 s UNSAT).

## 2. The K_{2,3} route: every deletion has an intact triple

**Lemma 2.1 (intact triple).**  For every two vertices `u,v` of `F` there is a
triple `T` of `F` such that none of the three points of `T` and neither of its
two witnesses is in `{u,v}`.

*Proof.*  `F` has six triples.  A point lies on at most two triples (eight
points lie on two, `f` and `t` on one); a witness lies on exactly one triple.
A triple fails to be intact only if one of its points or one of its witnesses
is deleted.  Hence the number of non-intact triples is at most
`2 |{u,v} cap P| + |{u,v} cap W| <= 4`, so at least two triples are intact.
(Deleting one point hits at most two triples; deleting one witness hits one;
deleting two points hits at most four; any other pair hits at most three.)
∎

The finite statement is Lean-checked in `K2Join.lean` for all 231 pairs
(`intact_triple_pair`, `by decide`).

**Corollary 2.2 (K_{2,3}-free hosts are safe).**  If `H` has max codegree at
most 2 (every pair of vertices has at most two common neighbours), then
`K_2 v H` is F-free.

*Proof.*  Suppose `K_2 v H` contains `F`.  By Theorem 1.1 there is a pair
`{u,v}` with `F - {u,v} ⊆ H`.  By Lemma 2.1, `F - {u,v}` contains an intact
triple `T`: its three points and both witnesses survive, and all six
point--witness edges are present in `H`.  The two witness images are distinct
and have the three point images as common neighbours, so `H` has a pair with
three common neighbours, contradiction. ∎

This is Lean-checked in `K2Join.lean` (`k23_free_no_deletion`): in a simple
graph with max codegree at most two, no injective edge-preserving map of
`F - {u,v}` exists.  Axioms `[propext, Classical.choice, Quot.sound]`; no
`sorry`, no `native_decide`.

**Remark 2.3 (why this is not the end of the story).**  Corollary 2.2 is a
sufficient condition; F-free joins exist whose host has codegree 3.  The
smallest is `Furedi(q=7) + one twin` (`n = 25`, `e = 87`, `H`-coefficient
`0.696`, deletion-free).  So the threshold is at least the K_{2,3} extremal
constant, and the exact threshold question is whether codegree-3 structure can
push it higher.

## 3. The exact value of W on a K_2-join

For `G = K_2 v H` with universals `x,y` and `n = |H| >= 4`, and at least two
non-isolated vertices in `H`:

```text
W(G) = n
     + n(n-1) + sum_{h in H} C(d(h),2)            (pairs inside H)
     + 2 * sum_{h : {x,h} in M} (d(h)+1)           (pairs x,h and y,h)
```

where a pair `{h,h'}` inside `H` is always in `M` (every other vertex of `H`
is adjacent to both `x,y`, hence is a completion), and `{x,y} in M` with
codegree `n`.  A pair `{x,h}` has codegree `d(h)+1` and is in `M` iff it has
at least two completions; every `z in H - {h}` with `c_H(z,h) >= 1` is one,
and `y` is one when `d(h) >= 2`.  In particular, for a host with minimum
degree at least 1 and `n >= 4`,

```text
W(K_2 v H) = n^2 + O(n) + 2 sum_h (d(h)+1) + sum_h C(d(h),2),
```

so `W = Theta(n^2)` whenever `H` has a positive fraction of its pairs in
books, and always `W >= n(n-1)` (the internal pairs).  This is why the
`W = Theta(n^2)` hypothesis is automatic in the join model, and why the join
model alone can never refute W-ext: the W condition is free and the edge
coefficient is the only gate.

## 4. The deletion family: 29 isomorphism classes

`deletions.py` enumerates the 231 graphs `F - {u,v}`, classifies them up to
isomorphism (networkx), and computes bipartition sizes, connectivity, the C4
count, and the number of triples with at least two common neighbours
("doubled triples").  Result: **29 classes**.  Table (one representative per
class; counts are numbers of ordered pairs; `bip` is the bipartition,
`C4s` the number of four-cycles, `dt` the doubled triples):

```text
 [16x] pair(a,w10) n=20 e=29 conn bip 9/11  C4s=22 dt=3 maxdeg=4 mindeg=2
 [16x] pair(b,w00) n=20 e=30 conn bip 9/11  C4s=26 dt=4 maxdeg=4 mindeg=2
 [16x] pair(b,w10) n=20 e=29 conn bip 9/11  C4s=22 dt=3 maxdeg=4 mindeg=2
 [16x] pair(b,w20) n=20 e=29 conn bip 9/11  C4s=22 dt=3 maxdeg=4 mindeg=1
 [16x] pair(w00,w10) n=20 e=30 conn bip 10/10 C4s=24 dt=4 maxdeg=4 mindeg=2
 [16x] pair(w00,w20) n=20 e=30 conn bip 10/10 C4s=24 dt=4 maxdeg=4 mindeg=1
 [16x] pair(w00,w50) n=20 e=30 conn bip 10/10 C4s=24 dt=4 maxdeg=4 mindeg=1
 [ 8x] pair(a,b)   n=20 e=28 conn bip 8/12  C4s=22 dt=3 maxdeg=4 mindeg=1
 [ 8x] pair(a,e)   n=20 e=28 conn bip 8/12  C4s=20 dt=2 maxdeg=4 mindeg=2
 [ 8x] pair(a,w00) n=20 e=30 conn bip 9/11  C4s=26 dt=4 maxdeg=4 mindeg=2
 [ 8x] pair(a,w20) n=20 e=29 conn bip 9/11  C4s=22 dt=3 maxdeg=4 mindeg=1
 [ 8x] pair(a,w40) n=20 e=29 conn bip 9/11  C4s=22 dt=3 maxdeg=4 mindeg=2
 [ 8x] pair(a,w50) n=20 e=30 conn bip 9/11  C4s=26 dt=4 maxdeg=4 mindeg=1
 [ 8x] pair(b,f)   n=20 e=30 conn bip 8/12  C4s=24 dt=3 maxdeg=4 mindeg=2
 [ 8x] pair(f,w00) n=20 e=31 conn bip 9/11  C4s=26 dt=4 maxdeg=4 mindeg=2
 [ 8x] pair(f,w10) n=20 e=31 conn bip 9/11  C4s=26 dt=4 maxdeg=4 mindeg=2
 [ 8x] pair(w00,w40) n=20 e=30 conn bip 10/10 C4s=24 dt=4 maxdeg=4 mindeg=2
 [ 4x] pair(a,c)   n=20 e=28 conn bip 8/12  C4s=20 dt=2 maxdeg=4 mindeg=2
 [ 4x] pair(a,f)   n=20 e=30 conn bip 8/12  C4s=24 dt=3 maxdeg=4 mindeg=2
 [ 4x] pair(a,t)   n=20 e=30 conn bip 8/12  C4s=26 dt=4 maxdeg=4 mindeg=1
 [ 4x] pair(b,p)   n=20 e=28 conn bip 8/12  C4s=22 dt=3 maxdeg=4 mindeg=1
 [ 4x] pair(f,w20) n=20 e=32 conn bip 9/11  C4s=30 dt=5 maxdeg=4 mindeg=2
 [ 4x] pair(f,w50) n=20 e=31 conn bip 9/11  C4s=26 dt=4 maxdeg=4 mindeg=1
 [ 4x] pair(w00,w01) n=20 e=30 conn bip 10/10 C4s=30 dt=5 maxdeg=4 mindeg=2
 [ 4x] pair(w20,w50) n=20 e=30 conn bip 10/10 C4s=24 dt=4 maxdeg=4 mindeg=1
 [ 2x] pair(a,s)   n=20 e=28 disconnect 17+3 bip 8/12 C4s=22 dt=3 maxdeg=4 mindeg=1
 [ 2x] pair(b,e)   n=20 e=28 conn bip 8/12  C4s=20 dt=2 maxdeg=4 mindeg=2
 [ 2x] pair(w20,w21) n=20 e=30 disconnect 19+1 bip 10/10 C4s=30 dt=5 maxdeg=4 mindeg=0
 [ 1x] pair(f,t)   n=20 e=32 conn bip 8/12  C4s=28 dt=4 maxdeg=4 mindeg=2
```

Facts (verified):
- max codegree of every deletion is 3 (witness pairs of one triple); no
  deletion contains a `K_{2,4}`;
- every deletion has at least 2 doubled triples (minimum at `pair(a,e)`,
  `pair(a,c)`, `pair(b,e)`); this is the input to Corollary 2.2;
- 27 classes are connected; the two disconnected ones are exactly the
  known 2-cuts `{a,s}` (17+3) and `{w20,w21}` (19+1), with `{c,q}` and
  `{w50,w51}` isomorphic to them;
- minimum edge count 28, maximum 32; maximum C4 count 30.

`F - {a,e}` is the sparsest pattern in the "doubled triples" sense: deleting
the points `a,e` leaves the two full triples `qcf`, `bcr` and the four
doubled pairs `{b,p},{p,q},{r,s},{s,t}`.  This is the `F - {u,v}` used by
`K_2 v H` to create F via five books plus two free witnesses.

## 5. The new infinite family: `K_2 v Furedi_{K_{2,3}}`

Furedi's theorem (JCTA 75 (1996) 141--144): for fixed `t >= 1`,

```text
ex(n, K_{2,t+1}) = (1/2) sqrt(t) n^{3/2} + O(n^{4/3}).
```

The construction: `q` a prime power with `t | q-1`, `H <= F_q^*` the order-`t`
subgroup, vertices the orbits of `F_q^2 \ {(0,0)}` under scaling by `H`
(`n = (q^2-1)/t`), and adjacency `[a,b] ~ [x,y]` iff `a x + b y in H`.  Each
vertex has degree `q` or `q-1`, so `e/n^{3/2} -> sqrt(t)/2`; every pair of
vertices has at most `t` common neighbours, so the graph is `K_{2,t+1}`-free.

Take `t = 2` (the `K_{2,3}`-free extremal family, coefficient `sqrt(2)/2`):

```text
H_q: n = (q^2-1)/2, degree q or q-1, max codegree 2,
     e/n^{3/2} -> sqrt(2)/2,
G_q = K_2 v H_q: F-free (Corollary 2.2),
     codegree(x,y) = n -> codegree >= 4 pair,
     W(G_q) = Theta(n^2) (Section 3),
     e(G_q)/|G_q|^{3/2} -> sqrt(2)/2,  W(G_q)/|G_q|^2 -> Theta(1).
```

Computed (max codegree verified for all three; `W` measured on the join):

```text
t=2 q=7 : H n=24  e=80   coeff=0.6804  max codeg=2   join n=26 e=129 F: NO  W=1400 W/n^2=2.071
t=2 q=13: H n=84  e=540  coeff=0.7014  max codeg=2   join n=86 e=709 W=15792 W/n^2=2.135
t=2 q=17: H n=144 e=1216 coeff=0.7037  max codeg=2   join n=146 e=1505 coeff=0.8531 W=45216 W/n^2=2.121
```

So `K_2 v H_q` is an infinite F-free family with a codegree>=4 pair,
`W = Theta(n^2)` (numerically `W/n^2 -> ~2.1`, as the exact formula of
Section 3 predicts), and `e = (sqrt(2)/2 - o(1)) n^{3/2}`.  It is **not** a
book (`H_q` is `K_{2,3}`-free and has `e = omega(n)`), **not** C4-free (the
join has many C4s), and it is above the polarity join's asymptotic `1/2`.

**Finite explicit refutation of the `1/2` conjecture.**  The incidence graph of
the biplane `2-(11,5,2)` (points `Z_11`, blocks the translates of the quadratic
residues `{1,3,4,5,9}`) is `K_{2,3}`-free with

```text
H: n=22 e=55 coeff=0.5330 max codeg=2
K_2 v H: n=24 e=100 coeff=0.8505 W=968 W/n^2=1.681 F: NO (verified)
```

This is a finite F-free join with `e(H) = 55 > (1/2) 22^{3/2} = 51.6`, so
`e(H) <= (1/2+o(1)) n^{3/2}` is false already at `n = 22` (and no `o(1)`
convention rescues it at fixed `n`).  The infinite family above is the
asymptotic refutation.

## 6. Boundary probes: where the join acquires F

`frontier.py`/`add_edges.py`/`twin_furedi.py` probe the boundary starting from
the `K_{2,3}`-free extremal graph at `q = 7` (`n = 24`, `e = 80`).

Random single edges added to `H` (seed 1), then the join checked against all
29 deletion classes:

```text
+1 edge : n=24 e=81 coeff=0.6889  deletion NONE   (join F-free)
+2 edges: n=24 e=82 coeff=0.6974  deletion class 1 (pair (0,2))
+3 edges: n=24 e=83 coeff=0.7059  deletion class 0 (pair (0,1))
+4 edges: n=24 e=84 coeff=0.7144  deletion class 0
```

Twinning vertices of `H` (a twin has the same neighbourhood, creating
codegree-3 books):

```text
0 twins: n=24 e=80  coeff=0.6804  deletion NONE
1 twin : n=25 e=87  coeff=0.6960  deletion NONE   (join F-free)
2 twins: n=26 e=95  coeff=0.7166  deletion class 1
3 twins: n=27 e=103 coeff=0.7342  deletion class 0
```

The Furedi `K_{2,4}`-free extremal family (`t = 3`, coefficient `sqrt(3)/2`)
does **not** stay F-free in the join:

```text
H: t=3 q=13 n=56 e=358 coeff=0.8543 max codeg=3
K_2 v H: n=58 e=471 ... F: YES (verified mapping)
```

So the `K_{2,4}`-free extremal construction itself is not a counterexample;
along this family the join fails already at `q = 13`.  This is evidence that
the join threshold is strictly below `sqrt(3)/2`, but it is not a proof: a
specific failing graph does not upper-bound the supremum over F-free joins.
The proved bounds remain

```text
sqrt(2)/2 = 0.7071 <= T <= sqrt(3)/2 = 0.8660,
```

with `sqrt(3)/2` the trivial F-free upper limit (Wang--Zhao Lemma 3.1).

At `q = 19` (`H`: `n = 120`, `e = 1130`, coefficient `0.8596`) the join also
contains `F` (`n = 122`, `e = 1371`, verified).  Directly, `H` at `q = 13`
contains the deletion class `0` (pair `(0,1)`): the join F-copy is a genuine
`F - {u,v}` inside `H`, not an artifact of the join encoding.

## 7. The P_9 probes: a normalization correction

The C4 pass reported `K_2 v (P_9 - k edges)` F-free for `k = 50` with
"coefficient 0.7812" and F for `k = 40` with "coefficient 0.8452", and
concluded the threshold lies between `0.5` and `0.781`.  Those coefficients
are **join-normalized**: `e_join/(n_H+2)^{3/2}` at the fixed size `n_H = 27`.
The join-normalized coefficient of an infinite family tends to the
`H`-normalized coefficient `e_H/n_H^{3/2}`, but at `n_H = 27` the two differ
by the factor `(29/27)^{3/2} = 1.113` plus the `2n+1` join edges:

```text
k=40: e_H = 132 - 55 = 77,  e_H/n_H^{3/2} = 0.5488  -> join 0.8452  F: YES
k=50: e_H = 122 - 55 = 67,  e_H/n_H^{3/2} = 0.4775  -> join 0.7812  F: NO
```

So the P_9 probes straddle the `H`-coefficient `1/2`, not `0.781`; they are
consistent with the old `1/2` picture only because they are far below the true
threshold `sqrt(2)/2`.  The "0.781 threshold" is a finite-size artifact of
the join normalization and must not be used as the K_2-join threshold.

## 8. What is still open: the `K_{2,4}` book (`c = 4`) case

The task's remaining hard case is the non-universal pair with a small common
neighbourhood: `{x,y}` has `C = N(x) cap N(y)`, `|C| = c >= 4`, and the pair
supplies only the `K_{2,c}` book.  The exact book formula (C4 pass) gives

```text
W(K_{2,4}) = 12
```

(from `a C(b,2)[a>=2,b>=4] + b C(a,2)[b>=2,a>=4]`), so for `c = 4` the pair
itself cannot carry `W = Theta(n^2)`.  In the join model `c = n` and the
internal pairs carry the quadratic W; that is exactly why the join threshold
moved from `1/2` to `sqrt(2)/2`.  For `c = 4` the quadratic W must come from
the rest of the host, and the pair is a bounded defect.  The W-ext branch is:

```text
G F-free, e(G) >= (sqrt(3)/2 - o(1)) n^{3/2}, {x,y} with codegree c >= 4.
Show W(G) = o(n^2).
```

Known: if all codegree>=4 pairs contain a common vertex `x`, then `G - x` is
`K_{2,4}`-free, so Wang--Zhao Lemma 3.2 gives `W(G-x) = o(n^2)`; but the
pairs inside `G - x` can gain `x` as an extra common neighbour and a
completion, so `W(G)` is not bounded by `W(G-x) +` (pairs through `x`).  The
join is the extreme case of exactly this effect.  A proof for `c = 4` needs a
new "small-overlap" removal/stability argument; this pass does not supply it.

## 9. Mechanisms ledger (the ten requested attacks)

| # | Mechanism | Outcome |
|---|---|---|
| 1 | K_2-join trade-off upper bound | **Refuted at `1/2`**: exact join/deletion characterization; `K_{2,3}`-free hosts give F-free joins at `sqrt(2)/2`; corrected threshold conjecture `sqrt(2)/2` |
| 2 | Counterexample search, increasing `n` | **New infinite family** `K_2 v Furedi_{K_{2,3}}` (coeff `-> sqrt(2)/2`); explicit biplane join `n=24 e=100 coeff=0.8505` F-free; Furedi `K_{2,4}`-free join `q=13` contains F |
| 3 | Exact `K_{2,4}` book interaction | `W(K_{2,4}) = 12` unchanged; exact `W(K_2 v H)` formula derived; the universal pair is not a bounded defect (it changes codegrees/completions). The `c=4` branch remains open |
| 4 | Wang--Zhao global `K_{2,4}`-free structure | Applies to `G-x` when all high pairs contain `x`; the join shows `W(G-x) = o(n^2)` does not control `W(G)`. The `K_{2,3}`-free (max codegree 2) case is strictly stronger and is new |
| 5 | Overlap / 4-lemma | Join characterization says overlap is exactly deletion containment; C4-free sufficient, not necessary. 4-lemma unchanged. The new family has no `P_Q` core |
| 6 | Book/join boundary `a+t=10` | Sharp for books and unchanged; the new family is not a book (`H` is `K_{2,3}`-free), so the book threshold does not bound the join threshold |
| 7 | Cross-outside `K_{10-a,12}`-free | Not applicable to the new family (no large book, max codegree 2); unchanged for the `P_Q` interface |
| 8 | Spectral / additive / DRC | Not needed for the construction; the finite-field construction is explicit and W is computed exactly |
| 9 | Lean 4.33.1 | `K2Join.lean` compiles: `intact_triple_pair`, `k23_free_no_deletion`; axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide` |
| 10 | Weakest sublemma | **`Join-ex`** (Section 10): every `H` above `(sqrt(2)/2+eps)n^{3/2}` contains some `F-{u,v}`. Checked special case: the whole `K_{2,3}`-free class (Theorem 2.2), and the finite `K_{2,4}`-free join at `q=13` (F verified) |

## 10. Exact frontier after this pass

```text
W-ext  <=  (max-codegree-3: PROVED, Wang-Zhao Lemma 3.2)
         + (codegree>=4, BOOK/JOIN model:
              exact characterization K_t v H iff H contains F-S, |S|<=t;
              the OLD 1/2 threshold conjecture is FALSE;
              K_{2,3}-free H gives F-free joins up to sqrt(2)/2 (PROVED,
              infinite family, W=Theta(n^2), codegree>=4);
              corrected threshold conjecture T = sqrt(2)/2;
              T is in [sqrt(2)/2, sqrt(3)/2]; the Furedi K_{2,4} family
              fails at 0.854 (a failing instance, not an upper bound);
              the K_{2,4}-free extremal join (Furedi q=13) contains F)
         + (codegree>=4, c=4 SMALL-OVERLAP book: OPEN; the pair contributes
              only W=12; needs a new removal/stability argument)
         + (C4-free host: F-free but coefficient <= 1/2 asymptotically;
              dominated by the new sqrt(2)/2 family)
         + (cross-outside: OPEN for a<=7 books; unchanged).
```

The exact weakest sublemma this pass isolates:

```text
(Join-ex)  For every eps > 0 there is n0 such that, for n >= n0, every
           n-vertex graph H with e(H) >= (sqrt(2)/2 + eps) n^{3/2}
           contains F - {u,v} for some pair {u,v} subset of V(F).

Equivalently:  K_2 v H is F-free  =>  e(H) <= (sqrt(2)/2 + o(1)) n^{3/2}.
```

`Join-ex` is strictly stronger than what the W-ext join branch needs: that
branch only needs the threshold to be `< sqrt(3)/2` (any explicit `c < 0.866`
would do).  `Join-ex` at `sqrt(2)/2` is the natural sharp form, with the
K_{2,3}-free construction as the matching lower bound.

No W-ext or target claim is made.

## 11. Lean status

`scratch/erdos713_k2join/K2Join.lean` compiles with Lean 4.33.1 in the
pinned `formal-conjectures` environment:

```text
Erdos713K2Join.intact_triple_single   (every vertex misses a triple)
Erdos713K2Join.intact_triple_pair     (every pair misses a triple; `by decide`)
Erdos713K2Join.Fedge_of_mem           (intact triple edges are F-edges)
Erdos713K2Join.k23_free_no_deletion   (max codegree <=2 => no F-{u,v})
```

Axiom checks:

```text
'intact_triple_pair'      depends on axioms: [propext, Classical.choice, Quot.sound]
'k23_free_no_deletion'    depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `native_decide`.  The infinite-family statement (Furedi's
construction and its asymptotics) is paper-level and is not formalized.

Compile command:

```powershell
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-k2join\scratch\erdos713_k2join\K2Join.lean"
```

## 12. Reproduction

```powershell
python scratch\erdos713_k2join\deletions.py
python scratch\erdos713_k2join\furedi.py 2 7 13 17
python scratch\erdos713_k2join\furedi.py 3 7 13 19
python scratch\erdos713_k2join\frontier.py
python scratch\erdos713_k2join\add_edges.py 7 1 2 3 4
python scratch\erdos713_k2join\twin_furedi.py 7 0 1 2 3
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-k2join\scratch\erdos713_k2join\K2Join.lean"
```

The 29 deletion classes are rebuilt by `deletions.py`/`jlib.deletion_classes`;
the SAT checks use `cadical195` from `python-sat` and every found mapping is
verified edge by edge (`verify_F_mapping`), so a "PRESENT" result is a
certificate.  UNSAT results are solver answers, not Lean-checked.

## 13. Commits and limitations

Limitations recorded explicitly:

* The threshold `sqrt(2)/2` is conjectural.  The proved lower bound is
  `sqrt(2)/2` (Furedi construction, Corollary 2.2); the only proved upper
  bound is the trivial `sqrt(3)/2` from Wang--Zhao Lemma 3.1.  The Furedi
  `K_{2,4}`-free family is a *failing* family at `0.854` (its join contains
  F), which is evidence but not an upper bound on the threshold.
* The `c = 4` (small-overlap `K_{2,4}`) branch is not advanced beyond the
  exact book W value and the observation that the pair is a bounded defect
  whose removal does not control `W`.
* The new family's F-freeness proof uses the cited Furedi theorem
  (`K_{2,t+1}`-free construction) and its `t=2` instance; the finite-field
  construction and the max codegree 2 property were verified computationally
  for `q = 7, 13, 17`, not Lean-checked.
* No W-ext or target claim is made anywhere.

Commits on `worker/erdos713-k2join` (pushed to origin; the first push hit a
GitHub 5xx and succeeded on retry):

```text
ab1180d4ad  Erdos713 K2JOIN: join/deletion characterization, K23-free family
            at sqrt2/2, 29 deletion classes, Lean finite core
893ddb24af  Erdos713 K2JOIN: record t=3 q=19 join F and H-level deletion evidence
```

The desk note PLAN/TAKING was posted as note id 1808630.
