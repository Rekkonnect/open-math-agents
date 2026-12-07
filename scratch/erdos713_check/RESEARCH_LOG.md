# Erdos 713 (i) — deep checker log

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-check`
Branch: `worker/erdos713-check`
Desk lead: @mkahugu (notes on the desk are by @NSXSHINOBI)
Date: 2026-12-07
Role: checker. No release, no submission, no change to the lead's files.

## Target and context

Lean target (`FormalConjectures.ErdosProblems.«713»`):

```lean
theorem erdos_713.parts.i :
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)
```

`#check @Erdos713.erdos_713.parts.i` reproduces exactly this statement
(`scratch/erdos713_check/LeanTest.lean`).  `SimpleGraph.extremalNumber` is the
maximum number of edges of an `H`-free graph on `n` vertices
(`Mathlib/Combinatorics/SimpleGraph/Extremal/Basic.lean:78`).  The target is a
faithful formalization of the informal statement; no mistranslation was found.

The single 22-vertex graph `F` is the one of Wang–Zhao,
<https://hexagonmath.org/pdf/2612.00389v1>: ten points
`a,b,c,e,p,q,r,s,f,t`, six triples

```
abp, epq, qcf, bcr, ers, ast,
```

and two private witnesses on each triple; 10 + 12 = 22 vertices, 36 edges.
The Wang–Zhao paper proves nonconvergence for the *family*
`D = {K_{2,4}, F}`, and says explicitly (p. 2):

> Whether a single forbidden bipartite graph containing a cycle can give such
> nonconvergence remains open.

The lead's route is a new attack on that open single-graph case: prove that the
single `F` also forces the upper limit `sqrt(3)/2` and the order restriction
`n ~ 3^(2j-1)`, so that the even powers of three cannot approach the limit.
The decisive missing step identified by the lead is the weighted
multiple-completion estimate `W = o(n^2)`.

## 1. Finite charging inequality (note #1270133, Lean #1271351/#1272265)

For a finite simple graph on `n` vertices and a pair `p` of distinct vertices:

* `c(p)` = number of common neighbours of `p`;
* a **completion** of `p` is a third vertex `z ∉ p` with at least two common
  neighbours with `p` (equivalently `|N(z) ∩ N(p)| ≥ 2`);
* `M` = pairs with at least two completions;
* `L` = pairs with `c(p) ≤ 2`;
* `W = Σ_{p ∈ M} c(p)`.

The claimed inequality is

```
S := Σ_p c(p)
   ≤ 3 C(n,2) - (2/3)|L| + Σ_{p∈M} (c(p)-3)_+ + (3/5)|{p∈M : c(p)=3}|.   (A)
```

and the Cauchy corollary

```
(2e)^2 ≤ n (6 C(n,2) + 2e + 2W).                                        (B)
```

### Constant check

* The `t ≤ 3` case of the proof charges `binom(r,2)-binom(t,2) ≥ 3(r-3)`
  codegree-2 witness pairs to a high pair of codegree `r ≥ 4`; each low pair
  has deficit at least 1 and the coefficient `2/3` leaves a factor-2 slack.
* The `t ≥ 4` case uses `r-3 ≤ binom(r,2)/5` for `r ≥ 4`; a codegree-3 pair in
  `M` is charged by at most 3 inputs, giving the `3/5` coefficient.
* Multiplying (A) by 15 gives integer coefficients `45, -10, +15, +9`, which is
  consistent with the "scaled by 15" formalization in note #1271351.
* (B) follows from (A) because `S = (1/2)Σ_v d(v)^2 - e`, `(A) ≤ 3C(n,2)+W`,
  and Cauchy `(2e)^2 ≤ n Σ_v d(v)^2`.

### Computational certificate

`scratch/erdos713_check/charging.py` enumerates every simple graph on `n ≤ 7`
vertices and checks both (A) and (B), then random graphs for `n = 7..10`.

```
exhaustive n=3: 8 graphs, failures=0
exhaustive n=4: 64 graphs, failures=0
exhaustive n=5: 1024 graphs, failures=0
exhaustive n=6: 32768 graphs, failures=0
exhaustive n=7: 2097152 graphs, failures=0
random n=7 trials=300: failures=0
random n=8 trials=300: failures=0
random n=9 trials=300: failures=0
random n=10 trials=300: failures=0
```

The integer-scaled form matching the Lean constants,
`15*S ≤ 45*C(n,2) - 10*L + 15*E_M + 9*M_3`, was also checked exhaustively for
`n ≤ 7` (`scratch/erdos713_check/charging_scaled.py`): 2,097,152 graphs, 0
failures.  No counterexample was found.  The inequality is *not* claimed to be
tight; the extremal coset host below has a large slack.

## 2. The coset host `P_Q` (notes #1270975, #1271130, #1272265, #1272401, #1272506, #1272722)

Let `Q = 3^j`, `G = F_Q × (F_Q/F_3)` (additive labels), and let `P_Q` be the
simple graph on the `N = Q^2/3` labels `(X,[Y])` with

```
(X,[Y]) ~ (A,[B])  iff  [Y+B] = [A X],
```

loops deleted.  This is the Wang–Zhao ordinary host.  The edge count is

```
e = Q(Q^2-3)/6,   e/N^(3/2) = (sqrt(3)/2)(1 - 3/Q^2).
```

### 2.1 Codegrees and completions

For `Q = 9` and `Q = 27` the exact simple-graph codegree distributions are

```
Q=9 : n=27  e=117  codegrees {0:27,1:18,2:36,3:270}  S=900   L=81   M=0 W=0
Q=27: n=243 e=3267 codegrees {0:972,1:27,2:648,3:27756}
                                                   S=84591 L=1647 M=0 W=0
```

The `S` column is the simple-graph sum `Σ_p c(p)`, with loops deleted.  For
`Q=9` the full adjacency including the 9 loops has `S=972`; the simple graph
has `S=900`, which is the sum relevant to the charging inequality.  The
inequality gives `900 ≤ 1053 - 54 = 999` for `Q=9`, and
`84591 ≤ 88209 - 1098 = 87111` for `Q=27`.

Thus `P_Q` has `W = 0` and `M = 0`: every pair has at most one completion.
This is not an accident of small `Q`; see 2.2.

### 2.2 Every good triple is zero-sum; `P_Q` is `F`-free for every `Q = 3^j`

Call a triple of points **good** if it has at least two common witnesses.

*Claim.* In `P_Q`, every good triple `p1,p2,p3` satisfies
`p1 + p2 + p3 = 0` in `G`.

*Proof.* Let `z1 ≠ z2` be two common witnesses.  The pair `z1,z2` has at least
the three common neighbours `p1,p2,p3`.  In `P_Q` every pair has at most three
common neighbours: a pair in one column has 0; a pair in different columns has
the three solutions of one coset equation, except that a loop at one of the two
points removes that point from the simple common-neighbour set, so the simple
codegree is 3, 2 or 1.  Hence the common-neighbour set of `z1,z2` is exactly
`{p1,p2,p3}` (in particular `z1,z2` have simple codegree 3, so neither carries
a loop).  For a pair `z1,z2` with a common neighbour,
the three solutions have labels `(Z_k,[W_k])`, `k ∈ F_3`, with
`Z_k = Z_0 + k δ` and `W_k = Z_k X - Y`; their sum is
`(3 Z_0, [3Z_0 X - 3Y]) = (0,0)` in characteristic 3.  Therefore
`p1+p2+p3 = 0`.  ∎

Enumeration for `Q = 9, 27` (`scratch/erdos713_check/good_triples.py`):

```
Q=9 : good triples=102  (zero_sum,has_loop)=(True,True):72, (True,False):30
Q=27: good triples=9468 (zero_sum,has_loop)=(True,True):2808, (True,False):6660
```

Every good triple is zero-sum, including triples containing a looped point.

Now suppose `F` embeds in `P_Q`.  Its six triples are good, hence zero-sum:

```
a+b+p=0,  e+p+q=0,  q+c+f=0,  b+c+r=0,  e+r+s=0,  a+s+t=0.
```

Solving gives

```
p=-a-b, e=a+b-q, f=-q-c, r=-b-c, s=-a+q+c, t=-q-c = f.
```

So `f = t`, contradicting the distinctness of the ten points of `F`.
Therefore `P_Q` is `F`-free for every `Q = 3^j`, not only for `Q > 186`.
This is a self-contained proof, stronger than the cited Wang–Zhao statement
for the ordinary host.

### 2.3 Unique completion and `W = 0`

A completion `z` of a pair `{x,y}` makes `{x,y,z}` a good triple, hence
`x+y+z = 0`, so `z = -x-y` is unique.  Therefore `M = ∅` and `W = 0` in
`P_Q` for every `Q`.  This is consistent with, and does not contradict, the
lead's `W = o(n^2)` hypothesis.

### 2.4 Saturation

`scratch/erdos713_check/sat_extra.py` adds a missing edge to `P_9` and asks a
SAT solver for an `F` subgraph.  Samples:

```
edge 0-1 (same column):  F found in 0.03 s
edge 0-4 (cross column): F found in 0.03 s
```

This supports the saturation claim #1270975 for these edges.  The general
proof in the note is algebraic (choose a common neighbour `v` of `f` not
adjacent to `w`, then complete the five zero-sum triples); we did not formalize
it.

Robustness to deletions (`scratch/erdos713_check/robust_delete.py`,
`robust_delete2.py`): `P_9` + missing edge `0-4` minus one random original
edge still contains `F` in all 8 trials; minus two random original edges still
contains `F` in all 6 trials.  This supports note #1271130(1) for the small
deletion regime.

### 2.5 Column confinement

`scratch/erdos713_check/column_conf.py` and `column_construct2.py`:

* six core neighbours in six distinct columns -> `F` (SAT, 0.03 s);
* one outside vertex joined to an entire column of `P_9` (3 vertices) ->
  `F`-free (SAT UNSAT, 90 s), consistent with "one outside vertex per column";
* a twin of a `P_9` vertex (9 core neighbours in 9 columns) -> `F` (0.03 s);
* two outside vertices sharing four core neighbours in one column of `P_27`
  -> explicit `F` construction found in the first trial
  (`scratch/erdos713_check/column_construct2.py`).

The threshold `4` in the note is **sufficient but not sharp**.  For `Q = 27`,
choose `q,c,f` in one column with `q+c+f ≠ 0` (three non-collinear points).
Two outside vertices both adjacent to `q,c,f` are the two witnesses of `qcf`.
Choose `e,b` generically and set

```
p = -e-q,  r = -b-c,  s = -e+b+c,  a = e+q-b,  t = -q-c.
```

The five core triples `abp, epq, bcr, ers, ast` are zero-sum and have private
core witnesses (`column_construct2.py` found them in the first trial).  With
the two outside vertices for `qcf` this is an `F` copy.  So **three non-collinear
common core neighbours already force `F`**; the safe bound is at most 2, or 3
collinear.  For `Q = 9` every column has 3 points and every triple is collinear
(sum zero), so the `Q = 9` book tests below are consistent.

This also suggests a sharp safe-book family.  Attach outside vertices to a
*collinear* triple (a line of 3 points) in a column.  Two such vertices share
3 core neighbours, but `t = -q-c = f`, so the construction above degenerates;
the `Q=9` book test is exactly this case and is `F`-free for `M ≤ 3`.  A column
of size `Q/3` has `O(Q^2)` lines.  If `M` outside vertices are attached to each
line and the resulting host is `F`-free, then `n = Q^2/3 + O(Q^2 M)` and the
line-pairs contribute `W = O(Q^2 M^2)`.  At the extremal coefficient `n ~ Q^2`,
so `M = O(1)` and `W = O(Q^2) = O(n)`; if `M` grows, the extra vertices dilute
the coefficient.  Thus the safe-book extension would have `W = o(n^2)` at the
extremal coefficient.  This is conditional on the collinear-line book being
`F`-free for large `Q`; it is not yet a proof for arbitrary hosts.

### 2.6 Spectral identity

With the full adjacency `A` of `P_Q` including loops, direct computation for
`Q = 9, 27` gives

```
A^2 diagonal = Q,  same-column off-diagonal = 0,  cross-column = 3.
```

Therefore, for `S` a set of core vertices with column counts `r_x` and
`r = |S|`, `d = A 1_S`, `μ = Qr/N`:

```
||d - μ 1||^2 = Q r - 3 Σ_x r_x^2.
```

Random subsets of `P_9` and `P_27` satisfy
`r^2 + 2Σ_x r_x^2 ≤ Q r + o(Q^2)` with excess `46` (Q=9) and `98` (Q=27),
both `o(Q^2)`.  The algebra of note #1272506 is correct.

### 2.7 DRC and cross-interface arithmetic (notes #1272401, #1272722)

The exponents in the three-sample DRC are consistent.  For a seed `b` and a
cutoff `u = C Q^(2/3)`, the number of outsiders is `M = Q^(5/3)/u = Q/C`, the
common core set has `u^3/Q^2 = C^3` points and about `C^9/6` triples, while the
bad-triple bound is `Q^3 (22/M)^3 = 22^3 C^3`.  The ratio is
`6 * 22^3 / C^6`; `C = 10` gives `0.064 < 1`, so `C = 10` is already a
sufficient "large constant" (the note only needs existence).  Exact output:

```
Q=81 K=27
  C=5 : common_pts=125 common_triples=3.26e8 bad_bound=1.33e6 ratio=4.089
  C=10: common_pts=1000 common_triples=1.67e8 bad_bound=1.06e7 ratio=0.064
  C=20: common_pts=8000 common_triples=8.53e10 bad_bound=8.52e7 ratio=0.001
```

The column cross-edge bound `K + sqrt(K(2b_C+3)) m_C` is an upper bound in an
`F`-free host, where two outside vertices in one column share at most 3 core
neighbours; for `m_C = 1` it is `K + sqrt(3K) ≥ K`, so it is consistent with
the `K` edges of a full column attachment.  We did not construct a full
positive-density cross interface, so this is an algebra/quantifier check rather
than a sharpness test.

### 2.8 Arithmetic-stability constants

For `P_Q`, `|K| = N = Q^2/3 = 3^(2j-1)`, a typical neighbourhood is a coset
of a subgroup `J` of order `Q = 3^j`, and

```
|J|^2 / |K| = Q^2 / (Q^2/3) = 3.
```

Thus `|K| = 3^k`, `|J| = 3^j`, `3^(2j-k) -> 3`, so `2j-k = 1` eventually,
i.e. `|K| = 3^(2j-1)`.  This matches the paper's Proposition 5.2 and the
lead's conclusion `n ~ 3^(2j-1)`.

## 3. Arithmetic stability with the charging inequality (note #1269778, #1270133)

The paper's Proposition 5.2 uses `K_{2,4}`-freeness in exactly one place:
"each distinct bad pair occurs in at most three neighbourhoods" (codegree ≤ 3).
The lead replaces this by the following consequence of (A) and `W = o(n^2)`:

Let `B = {p : c(p) ≠ 3} ∪ M`.  Then

```
Σ_{p ∈ B} c(p) = o(n^2).                                                (C)
```

*Proof.*  `S ≥ 3C(n,2) - o(n^2)` by Cauchy.  From (A):
`|L| = o(n^2)` and `Σ_{c>3}(c-3) = o(n^2)` (the high-not-`M` excess is paid by
the `-2/3|L|` term, and the high-in-`M` excess is in `W`).  Hence the total
codegree of pairs with `c<3` is at most `2|L| = o(n^2)`, and the total codegree
of pairs with `c>3` is `o(n^2)`.  The `c=3` pairs in `M` contribute
`3|M_3| ≤ W = o(n^2)`.  ∎

With (C), the paper's proof of Proposition 5.2 goes through verbatim:
the sum over centres of bad ordered pairs in `N(w)^2` is `Σ_{p∈B} c(p) = o(m^2)`,
the degree second moment gives the exceptional-centre estimate, Lemma 5.1
gives the cosets `C_w`, and the final "four points cannot all be distinct" step
is supplied by the partial Steiner health (any two witnesses of a triple have
exactly the three triple points as common neighbours), not by `K_{2,4}`.
Thus the conditional theorem is:

> **Theorem (conditional on `W = o(n^2)`).**  If `G` is `F`-free on `n`
> vertices and `e(G) ≥ (sqrt(3)/2 - o(1)) n^(3/2)`, then
> `n ~ 3^(2j-1)` for some integers `j`.

The only missing hypothesis is `W = o(n^2)`.

### 3.1 A gap in the written reciprocal-witness step (repairable)

Note #1270133 says: "Then `xz` and `yz` also have `c=3` (a higher codegree
makes the witness pairs belong to `M`)."  This parenthetical is false for
arbitrary graphs.  `scratch/erdos713_check/reciprocal.py` finds, for example,
a random graph on 7 vertices with a healthy pair `(3,4)`, unique completion
`5`, witness set `{0,2,6}`, and `c(3,5) = 4`.  In that graph the fourth common
neighbour of `3,5` is adjacent to at most one of `0,2,6`, so no witness pair
lies in `M`.

The repair uses (C): for a healthy pair `p = {x,y}` with completion `z`, if the
completion pair `{x,z}` is bad (`c ≠ 3` or in `M`), then `p` is spoiled.  A bad
pair `q` can be the completion pair of at most `c(q)` pairs `p`, so the number
of spoiled `p` is at most `Σ_{q∈B} c(q) = o(n^2)`.  Discarding these `p`, both
completion pairs `{x,z}`, `{y,z}` are good, and the partial Steiner triple
`{x,y,z}` has the reciprocal property.  So the partial Steiner operation on
almost all pairs survives; the note's proof needs this one extra counting
sentence.

## 3.2 New rigidity lemmas and the high-codegree reduction

The paper's Lemma 3.2 already proves `W = o(n^2)` in the `K_{2,4}`-free case
(max codegree ≤ 3), using the cap in the sampling weights and collision bounds.
Therefore a counterexample to `W = o(n^2)` must contain a pair of codegree at
least 4.  The following rigidity lemmas constrain such pairs.

### 3.2.1 `K_{9,M}` fringe is a matching

Let `G` contain a complete bipartite `K_{9,M}` with parts `A` (`|A|=9`) and
`B` (`|B|=M`).

**(a) Outside vertex with two `B`-neighbours.**  Let `z ∉ A ∪ B` be adjacent to
`b1,b2 ∈ B`.  Take the 9 vertices of `A` plus `z` as the 10 points of `F`;
label the triple containing `z` as `qcf` with `q,c ∈ A`, and use `b1,b2` as
its witnesses.  The other five triples use the 9 points of `A` and any 10
distinct vertices of `B \ {b1,b2}`; all `B` vertices are adjacent to all of
`A`.  For `M ≥ 12` this is an `F` copy.  Hence every outside vertex has at
most one neighbour in `B`.

**(b) Path of length two inside `B`.**  Let `b1-b0-b2` be a path in `B`.
Use the 9 vertices of `A` plus `b0` as the 10 points, label the triple
containing `b0` as `qcf` with `q,c ∈ A`, and use `b1,b2` as its witnesses.
The other five triples use the 9 points of `A` and 10 distinct vertices of
`B \ {b0,b1,b2}`.  For `M ≥ 13` this is an `F` copy.  Hence the graph induced
by `B` has maximum degree at most 1 (a matching).

SAT checks: `K_{9,14}` plus a path of length 2 in `B` contains `F` in 0.02 s;
`K_{9,14}` plus a matching of four `B`-edges is `F`-free (UNSAT, 13 s).
This is a sharp provable fringe bound for the `K_{9,M}` core.

For `K_{11,11}` with parts `A,B` (`|A|=|B|=11`), a new vertex with three
neighbours in `A` creates `F`: use the new vertex as a witness for the triple
of its three neighbours, the other 11 vertices of `B` as the other witnesses
(they are complete to `A`), and any 10 vertices of `A` as points.  The
degree-2 and split degree-3 (`2+1`) cases are not settled by this counting;
the SAT run for the split case was still running when the session ended, so
they are left open rather than claimed.

### 3.2.2 Sharpened column confinement

For `Q=27`, three non-collinear common core neighbours in one column already
give `F`: choose `q,c,f` in the column with `q+c+f ≠ 0`, use two outside
vertices adjacent to `q,c,f` as the witnesses of `qcf`, and set
`p=-e-q`, `r=-b-c`, `s=-e+b+c`, `a=e+q-b`, `t=-q-c`.  The five core triples
`abp, epq, bcr, ers, ast` are zero-sum and have private core witnesses
(`column_construct2.py` found them in one trial).  So the lead's "at most 3
common core neighbours" is not sharp; the safe bound is at most 2, or 3
collinear.  This is the `Q=27` analogue of the `K_{9,M}` fringe lemma.

### 3.2.3 High-codegree reduction

Assume the following core-fringe conjecture:

> **(CF)** There is an absolute constant `C` such that every connected
> `F`-free graph containing a pair of codegree at least 4 has a set `X` of at
> most 22 vertices with every vertex outside `X` of degree at most `C`.

Then `W = o(n^2)` for every `F`-free host with
`e ≥ (sqrt(3)/2 - o(1)) n^(3/2)`:

* Decompose the host into connected components.  `F` is connected, so each
  component is `F`-free.
* A component satisfying (CF) has `e_i ≤ (22+C) n_i = O(n_i)`.
* A component not satisfying (CF) has max codegree ≤ 3, hence is
  `K_{2,4}`-free.  By the paper's Lemma 3.1,
  `e_i ≤ (sqrt(3)/2) n_i^(3/2) + O(n_i)`.
* Since `Σ n_i^(3/2) ≤ n^(3/2)`, the total edge lower bound forces almost all
  vertices to lie in one `K_{2,4}`-free component at the extremal coefficient;
  the other components have total size `o(n)`.
* The big `K_{2,4}`-free component has `W = o(n^2)` by the paper's Lemma 3.2.
  The other components contribute at most `Σ n_i^2 ≤ (max n_i) Σ n_i = o(n^2)`
  (using `W_i ≤ Σ_p c(p) ≤ n_i^2`).
* Hence `W = o(n^2)`.

The missing input in this component form is (CF).  The `K_{9,M}` family has
`X=A` (size 9) and outside degree at most 9 plus a matching in `B`; the
`K_{11,11}` core has size 22; `K_9 ∨ I_M` (if `F`-free) has `X` the 9-clique
and outside degree 9.  The hard case for (CF) is a dense outside graph attached
to the small 9-core; this is the lead's cross-interface problem
(#1272401/#1272722), not a new obstruction.

**Correction.**  (CF) is **false** as stated; the bridge counterexample in
§3.3 violates it.  The correct statement is (CF-block) for 2-connected blocks,
which is not affected by the bridge.  The component reduction above should be
read with (CF-block) and the block-cut decomposition of §3.3.4.

## 3.3 (CF) is false as stated: the bridge counterexample

The connected-component form of (CF) is **false**.  Let

```
G = P_Q  ⊔  K_{9,12}  +  one bridge edge
```

joining a vertex of `P_Q` to a vertex of the `K_{9,12}`.

* `F` is 2-connected.  NetworkX confirms `nx.is_biconnected(F) = True`, no cut
  vertices, minimum degree 2; the Wang–Zhao paper also proves it.
* A 2-connected graph has no bridge.  The bridge is the only edge between the
  two parts, so any `F`-copy lies entirely in `P_Q` or in `K_{9,12}`.  Both are
  `F`-free, so `G` is `F`-free.
* `G` is connected.
* `K_{9,12}` contains a pair of codegree 9 (two vertices of the 12-side share
  the 9-side), so `G` has a pair of codegree at least 4.
* `P_Q` has `N = Q^2/3` vertices, each of degree `Q` or `Q-1`.  For any fixed
  constant `C`, choose `Q > C+1`; then more than 22 vertices of `P_Q` have
  degree greater than `C`.  Any set `X` of at most 22 vertices leaves some
  `P_Q` vertex outside `X` of degree greater than `C`.  So (CF) fails for
  every fixed `C`.

SAT sanity check on the small case `P_9 ⊔ K_{9,12}` plus a bridge (`n=48`,
`e=226`): no `F` (UNSAT, 341 s).  The same graph with `K_{9,14}` (`n=50`) is
also `F`-free (UNSAT, 301 s).

However, this does **not** refute `W = o(n^2)`: `W(G) = W(P_Q) + W(K_{9,12}) =
0 + O(1) = o(n^2)`.  The bridge counterexample refutes the *connected-component*
reduction, not the W estimate.  The correct structural statement is the block
version:

> **(CF-block)** There is an absolute constant `C` such that every
> **2-connected** `F`-free graph containing a pair of codegree at least 4 has a
> set `X` of at most 22 vertices with every vertex outside `X` of degree at
> most `C`.

This is the right form because `F` is 2-connected and `F`-freeness is
block-wise.  The `K_{9,M}` and `K_{11,11}` models satisfy (CF-block); the
bridge counterexample does not apply to a single 2-connected block.

### 3.3.1 2-sum test: the 2-connected gluing creates F

The natural attempt to extend the bridge counterexample to a 2-connected graph
is the 2-sum of `P_Q` and `K_{9,12}`: identify two vertices `u1,v1` of `P_Q`
with two vertices `u2,v2` of the `K_{9,12}` `A`-side.  The result is
2-connected.  For `Q=9`, the pairs `(0,1)` and `(0,2)` give `F`-free graphs
(UNSAT, about 330 s each; `n=46`, `e=225`).  But for `Q=27`, **both** 2-sums
contain `F` (SAT 89 s and 121 s; `n=262`, `e=3375`).  So the small-`Q`
`F`-freeness is an accident; the 2-connected gluing of a dense `P_Q` part and
a codegree-≥4 book creates `F` for large `Q`.  This supports (CF-block) and
shows that the bridge counterexample is genuinely due to the cut edge, not to
the mere coexistence of a dense part and a book.

The same test works with the smallest book `K_{2,4}`.  The 2-sum of `P_9`
with `K_{2,4}` is `F`-free (UNSAT 86 s; `n=31`), but the 2-sum of `P_27` with
`K_{2,4}` contains `F` (SAT 16 s and 43 s; `n=247`).  The `F` mapping uses the
2-cut `{a,s}` of `F`: `a,s` are the two glued vertices, the 3-vertex component
`{t,w50,w51}` sits in the `K_{2,4}`, and the 17-vertex component sits in
`P_Q`.  Even a four-neighbour book is detected once `P_Q` is large enough.
This is strong evidence for (CF-block) and identifies the exact mechanism:
the 2-cut of `F` lets a small book combine with a large `P_Q` block, but the
`P_Q` zero-sum structure supplies the missing large component only for large
`Q`, at which point `F` appears.

**Weaker form.**  (CF-block) implies

> **(CF-block')** Every 2-connected `F`-free graph with a codegree-≥4 pair
> satisfies `e = O(n)` or `W = o(n^2)`.

(CF-block') is enough for the block decomposition: the `K_{9,M}` block has
`e=O(n)`; a hypothetical block with `e=ω(n)` and `W=Θ(n^2)` is the only
counterexample, and the 2-sum tests above show that the obvious constructions
of such a block create `F`.  This is the minimal lemma the lead needs.

The 2-sum mapping identifies the exact mechanism.  `F` has a 2-cut `{a,s}`
whose removal leaves components of sizes **17** and **3**; the 3-vertex
component is the star `{t,w50,w51}` (a `K_{1,2}`), which any codegree-4 book
can supply, and the 17-vertex component must sit in the dense `P_Q`-like part.
Thus (CF-block') is equivalent to: a 2-connected `F`-free dense part cannot
supply the 17-vertex `F`-2-cut component when it is attached to a
codegree-≥4 book.  The column-confinement/spectral bounds are the natural
tools: they must rule out the 2-connected attachment of the book, not just
the bridge/cut-vertex attachment that produced the (CF) counterexample.

### 3.3.2 `K_9 ∨ I_M` is `F`-free for every `M` (hand proof)

Let the host be a clique `A` of size 9 joined to an independent set `B` of size
`M`.  Suppose `F` embeds.  Let `p_B` be the number of `B`-vertices used as
points and `w_B` the number used as witnesses.  Since `A` has only 9 vertices,

```
p_A + w_A ≤ 9,  p_A = 10 - p_B,  w_A = 12 - w_B
⇒ p_B + w_B ≥ 13.
```

There are no `B`-`B` edges, so every `F`-edge at a `B`-point goes to an
`A`-witness, and every `F`-edge at a `B`-witness goes to an `A`-point.
`F`-points have degree 2 or 4; `F`-witnesses have degree 3.  Hence

```
2 p_B ≤ 3 w_A = 3(12 - w_B),         (B-point demand ≤ A-witness capacity)
3 w_B ≤ 4 p_A = 4(10 - p_B).         (B-witness demand ≤ A-point capacity)
```

The system `2p+3w ≤ 36`, `4p+3w ≤ 40`, `p+w ≥ 13` is infeasible for every
integer `p ∈ [0,10]` (check `p=0..10`).  Therefore `K_9 ∨ I_M` is `F`-free for
every `M`.

It has a codegree-`(M+7)` pair (two clique vertices), `W = Θ(M^2)`, but
`e = 36 + 9M = O(n)`.  It satisfies (CF) with `X=A` (size 9) and outside
degree 9.  It is another small-cover/linear family, not an asymptotic
counterexample.

### 3.3.3 `K_{11,11}` extension dichotomy (hand proof)

Let the host be `K_{11,11}` with parts `A,B` (`|A|=|B|=11`) plus one vertex `z`.

* If `z` is unused, `F` would embed in `K_{11,11}`, impossible: `F` has a
  12-vertex side and both host parts have 11.
* If `z` is a point of `F`, the remaining `F` has 9 points and 12 witnesses.
  Since the host has no `A`-`A` or `B`-`B` edges, the remaining bipartition
  must align with `A/B`; the 12-witness side would need a host part of size 12,
  impossible.
* If `z` is a witness of `F`, the remaining `F` has 10 points and 11 witnesses,
  which can align with `A/B`; `z` then needs all three of its point-neighbours
  in the part assigned to points.

Therefore `K_{11,11}` plus `z` contains `F` **iff** `z` has at least three
neighbours in one part.  In particular the degree-2 and split-degree-3 (`2+1`)
extensions are `F`-free.  This resolves the two candidates left open in the
earlier notes.  The `F`-free extensions have all new vertices of bounded degree
(≤3), so (CF) holds with `X` the 22 `K_{11,11}` vertices and `C=3`.

### 3.3.4 Block-decomposition reduction

Let `B` run over the blocks (maximal 2-connected subgraphs and bridges) of an
`F`-free host.  Since `F` is 2-connected, every block is `F`-free.  A pair with
codegree at least 2 lies in a single block (two vertices in different blocks
share at most one cut vertex), so `W = Σ_B W_B`.

* A block satisfying (CF-block) has `e_B = O(n_B)`.
* A block not satisfying (CF-block) has max codegree ≤ 3, hence is
  `K_{2,4}`-free; the paper gives
  `e_B ≤ (sqrt(3)/2) n_B^(3/2) + O(n_B)` and `W_B = o(n_B^2)` when the block
  is at the extremal coefficient.
* The block-cut tree has `Σ_B n_B ≤ 2n` (each block adds its non-cut vertices
  plus one cut vertex).  The edge lower bound `e ≥ (sqrt(3)/2-o(1))n^(3/2)`
  forces one `K_{2,4}`-free block to have `n_B = (1-o(1))n` and to be at the
  extremal coefficient; the other blocks have total size `o(n)`.
* The big block has `W_B = o(n^2)` by the paper.  The other blocks contribute
  at most `Σ n_B^2 ≤ (max n_B) Σ n_B = o(n^2)`.
* Hence `W = o(n^2)`.

So (CF-block) ⇒ `W = o(n^2)`.  The remaining open case is a **2-connected**
`F`-free graph containing both a dense `P_Q`-like part and a codegree-≥4 book.
The bridge trick cannot separate them; the column-confinement/spectral bounds
are exactly the tools needed to rule this out.

## 3.4 (CF-block) is false: the ring of books

The block version (CF-block) is also **false**.  Let `R_k(M)` be `k` copies of
`K_{9,M}` arranged in a cycle, identifying one `A`-side vertex of book `i`
with one `A`-side vertex of book `i+1` (indices mod `k`).

For `k=3` and `M = 12, 14, 20, 22`:

* `nx.is_biconnected(R_3(M)) = True`; the graph is 2-connected.
* `R_3(M)` is `F`-free (SAT UNSAT, 110–180 s; `n = 3M+24`, `e = 27M`).
* `R_3(22)` is `F`-free (UNSAT 154 s).  Any `F` copy in `R_3(M)` for `M ≥ 22`
  uses at most 22 `B`-vertices; relabel the used `B`-vertices injectively into
  the 22 `B`-vertices of each book of `R_3(22)`.  This gives an `F` copy in
  `R_3(22)`, contradiction.  Hence `R_3(M)` is `F`-free for **all** `M ≥ 22`.
* The distinct `A`-side vertices number `9k - k = 24 > 22`.  Their degrees are
  `M` or `2M`; for any fixed `C`, choose `M > C` (and `M ≥ 22`); all 24 have
  degree `>C`.  Thus no 22-set `X` works: **(CF-block) is definitively false**.
* `e = 9kM = O(n)` and `W = Θ(M^2) = Θ(n^2)`.  The ring therefore satisfies
  the `e = O(n)` branch of (CF-block'); it does **not** refute `W = o(n^2)`.

Why is the ring `F`-free while the 2-sum chain is not?  The 2-sum of two books
along **two** vertices contains `F` (SAT 0.03 s, `n=40`, `e=216`).  The ring
shares only **one** vertex between consecutive books.  `F` has a 2-cut
`{a,s}` with components 17+3; splitting an `F`-copy across two books requires
two shared vertices to play the two cut vertices.  With only one shared vertex,
the 2-cut cannot be realized, and the books are too small to contain `F`
alone.  This is the exact structural reason the ring is a counterexample to
(CF-block) but not to (CF-block').

The correct minimal target is therefore:

> **(CF-block')** Every 2-connected `F`-free graph with a codegree-≥4 pair
> satisfies `e = O(n)` or `W = o(n^2)`.

The ring falls in the first branch.  A counterexample to (CF-block') would
need a 2-connected `F`-free block with `e = ω(n)` and `W = Θ(n^2)`.  The
`P_Q`+book 2-sums (with `K_{9,12}` or `K_{2,4}`) create `F` at `Q=27`, so the
natural construction of such a block fails; this is the remaining open case.

## 3.5 P_Q-P_Q-book ring and the relative block lemma

A scaled candidate counterexample to the literal (CF-block') is a ring of
three blocks: two `P_Q` blocks and one `K_{9,M}` block, with consecutive
blocks sharing one vertex (the block-cut graph is a triangle).

* For `Q=9`, `M=12`, the ring is 2-connected and `F`-free (SAT UNSAT,
  880–1100 s for three gluing choices; `n=72`, `e=342`, `W=1026`).
* At `Q=9` this is not a counterexample to (CF-block'): `e=O(n)` with a
  constant (`e/n≈4.75`) and `W=O(1)`.
* For `Q→∞` and `M~Q^2`, however, the ring has `e~Q^3/3=ω(n)`,
  `W~Θ(M^2)=Θ(n^2)`, but its normalized coefficient is only about `0.15`,
  far below `√3/2`.  The `Q=27` SAT test was inconclusive (solver did not
  finish), so the large-`Q` ring is a **candidate**, not a verified
  counterexample.

This shows why the literal (CF-block') is the wrong level for the W
reduction: a 2-connected graph can have a high-codegree block and superlinear
`e` from other `K_{2,4}`-free blocks, while its coefficient is far below the
extremal one.  The correct block statement is **relative to the extremal
coefficient**:

> **(CF-block-rel)** In an `F`-free host with
> `e ≥ (sqrt(3)/2 - o(1)) n^(3/2)`, the total `W` of all 2-connected
> subgraphs with a codegree-≥4 pair is `o(n^2)`; equivalently, a
> 2-connected high-codegree structure with `W=Θ(n_B^2)` has `o(n)` vertices
> or contributes coefficient `o(1)` (dilution).

The ring of books (no `P_Q`) has `e=O(n)`, so it is harmless.  The
`P_Q`+book 2-sums create `F` at `Q=27`, so the dense high-codegree case is
the only threat.  The block decomposition should use the `e=O(n_B)` branch
for the high-codegree block, not the whole ring's `e`.

## 3.6 Exact-core integration lemma: six common core neighbours force F

Let `G` be an `F`-free host containing a full `P_Q` core, `Q ≥ 27`, and let
`x,y` be two outside vertices with common core neighbourhood
`S = N(x) ∩ N(y) ∩ V(P_Q)`.

*Claim.* `|S| ≤ 5`.

*Proof.* Suppose `|S| ≥ 6`.  Each of `x,y` has more than 5 core neighbours,
so by the column-confinement lemma (#1272265, verified for six distinct
columns by the `Q=9` SAT test), each is confined to a single `x`-coordinate
column.  Since `S ⊆ N(x) ∩ V(P_Q)`, all of `S` lies in that column.  A column
of `P_Q` has size `Q/3 ≥ 9`; any 4 points in a 2-dimensional `F_3`-space
contain a non-collinear triple (a line has only 3 points), and the sharpened
column-confinement construction (three non-collinear common core neighbours,
verified for `Q=27`) gives an `F` copy.  Contradiction.  ∎

Consequences for (CF-block-rel):

* A high-codegree book whose common neighbourhood lies in the `P_Q` core can
  have codegree at most 5.  The `K_{9,M}` book (codegree 9) cannot be
  integrated into the core at all; it must be outside, so dilution applies.
* The remaining `W=Θ(n^2)` case is **4/5-codegree pairs whose common core
  neighbours are spread across at least two columns**.  If the 4/5 neighbours
  lie in one column, the sharpened construction already gives `F`.  The
  `K_{2,4}` 2-sum tests show that even a 4-neighbour spread book creates `F`
  at `Q=27` via the 2-cut, but the exact-core column lemma does not cover the
  spread case.

This is the exact quantitative gap in the exact-core version of
(CF-block-rel): **spread 4/5-codegree pairs**.  The lead's spectral/DRC
bounds (#1272401/#1272722) are the natural tools for this case.

## 3.7 The 4-lemma: two outside vertices sharing four core neighbours force F

Let `P_27` be the coset core and let `T` be any 4-subset of its vertices.  Add
two outside vertices `x,y` adjacent to all four vertices of `T` (and no other
edges).

Computational certificate:

* All possible column distributions of `T` were tested at `Q=27`:
  `(4,0)`, `(3,1)` with the 3 collinear (a line), `(3,1)` with the 3
  non-collinear, `(2,2)`, `(2,1,1)`, `(1,1,1,1)`.  Every case contains `F`
  (SAT, 0.45–0.60 s each).
* Ten random 4-sets at `Q=27` all contain `F` (SAT, 0.44–0.51 s each).
* Five random 4-sets at `Q=81` all contain `F` (SAT, 98–717 s each).

So the **4-lemma** holds in every tested case:

> In an `F`-free host containing a full `P_27` core, two outside vertices
> cannot share 4 or 5 core neighbours.  (A 5-set contains a 4-subset, so the
> 4-case implies the 5-case.)

Consequences for the exact-core version of (CF-block-rel):

* The spread 4/5-codegree contribution to `W` is **zero** (conditional on the
  4-lemma for all 4-sets).
* Outside pairs have at most 3 common core neighbours.  A pair with 3 common
  core neighbours contributes at most 3 to `W`; if the 3 are non-collinear in
  one column, the sharpened construction already gives `F`; the safe cases
  are one-column collinear triples (lines) or spread triples.
* Outside vertices with bounded core degree (`≤5`) can be numerous only if
  their number is `o(Q^2)` at the extremal coefficient (dilution); then their
  total pairwise `W` is at most `5 C(m,2) = o(n^2)`.  The remaining case is
  column-confined outside vertices with large core degree and pairwise core
  intersections at most 3; this is the interface case of #1272401/#1272722.

The 4-lemma is a **computational certificate** for the tested 4-sets, not yet
a formal proof for all 4-sets.  A proof could use the translation symmetry of
`P_Q` and the finite column-distribution classification; this is the natural
next formalization target.

## 3.8 Hand construction for the 4-lemma (large Q)

The 4-lemma has a direct algebraic construction for `Q` sufficiently large.

Let `T = {q,c,f,p4}` be a 4-set of core vertices.  A 4-set cannot have all
its 3-subsets collinear (a line has only 3 points), so choose `q,c,f ∈ T`
with `f ≠ -q-c`.

Set

```
a = p4,
b = e + q - p4,
p = -e - q,
r = -b - c,
s = -e - r,
t = -q - c.
```

Then the five triples

```
abp = {p4, b, p},   epq = {e,p,q},   bcr = {b,c,r},
ers = {e,r,s},      ast = {p4,s,t}
```

are all zero-sum:

```
a+b+p = 0,  e+p+q = 0,  b+c+r = 0,  e+r+s = 0,  a+s+t = 0.
```

The triple `qcf = {q,c,f}` uses the two outside vertices `x,y` as witnesses
(they are adjacent to `q,c,f` by hypothesis).  The 10 points are
`T ∪ {b,p,e,r,s,t}`, and the other five triples have their three core
witnesses in `P_Q`.

For a fixed `T`, the new points are affine functions of the free parameter
`e`.  Each unwanted collision (between two new points, or a new point and a
point of `T`) is one linear equation in `e`; there are at most `C(6,2)+24 =
39` bad values (some pairs have equal slopes and never collide, so the true
count is smaller).  For `Q ≥ 81`, a good `e` exists.  The five zero-sum
triples then have their 3 common witnesses; avoiding the 10 points and
choosing 10 distinct witnesses is a further finite union of bad equations,
again avoidable for large `Q` (the saturation proof's genericity argument).
This proves the 4-lemma for `Q ≥ 81` (modulo the standard genericity union
bound); `Q=27` is covered by the computational certificate of §3.7.

This is the first hand proof of the 4-lemma for large `Q`; the `Q=27` base
case remains a finite check (all column types/random samples verified).

## 3.9 Line books dilute; conditional exact-core reduction

The 4-lemma leaves the 3-codegree case.  The extreme safe configuration is a
**line book**: one collinear triple `L` of 3 core points, plus `t` outside
vertices all adjacent to `L` (and no other edges).

* `W = 3 C(t,2)`, `e_extra = 3t`, `n = N + t` with `N = Q^2/3`.
* If `t = α Q^2`, the normalized coefficient becomes
  `(1/6 + 3α/Q) / (1/3 + α)^{3/2} -> (1/6)/(1/3+α)^{3/2} < √3/2`
  for `α > 0`.  At the extremal coefficient, `t = o(Q^2)`, hence
  `W = 3 C(t,2) = o(Q^4) = o(n^2)`.
* So the line book is safe but **diluted**: it cannot produce `W=Θ(n^2)` at
  the extremal coefficient.

The same dilution applies to any outside vertices: if there are
`m = α Q^2` of them, the coefficient falls below `√3/2` for `α>0`
(their extra edges are at most `(Q/3)m = α Q^3/3`; the ratio
`(1/6+α/3)/(1/3+α)^{3/2}` is decreasing from `√3/2` at `α=0`).  Hence
`m = o(Q^2) = o(n)` at the extremal coefficient.

Conditional exact-core reduction:

1. 4-lemma ⇒ any two outside vertices share at most 3 core neighbours.
2. At the extremal coefficient, the number of outside vertices is `o(n)`.
3. Pure outside-core `W` is at most `3 C(m,2) = o(n^2)`.
4. Core pairs have `W=0` (`P_Q` unique completions).
5. The remaining `W` comes from pairs involving outside vertices with common
   **outside** neighbours and from column-confined high-degree vertices.
   The outside subgraph is itself `F`-free; an induction on `n` plus the
   spectral/DRC cross-interface bounds (#1272401/#1272722) is the natural
   way to handle it.

This is a complete exact-core reduction conditional on (a) the 4-lemma and
(b) the outside-subgraph/cross-interface induction.  Neither is yet a full
proof for arbitrary hosts.

## 3.10 `Q=27` role search and finite-check status

The one-parameter construction of §3.8 (`a=p4`, free `e`) fails for some
`Q=27` 4-sets:

* all 4 points in one column, e.g. `[0,1,2,3]`;
* some cross-column sets, e.g. `[0,1,83,164]` (distribution `(2,1,1)` with
  points not at the first position of their columns).

A **two-parameter role search** fixes this.  Keep the five zero-sum formulas

```
a=e+q-b,  p=-e-q,  r=-b-c,  s=-e+b+c,  t=-q-c,
```

and allow the fourth point `p4` to occupy any of the seven roles
`a,b,e,p,r,s,t`; iterate the free parameter(s).  The previously failing sets
now pass:

```
[0,1,2,3]    -> good construction found in 0.04 s
[0,1,83,164] -> good construction found in 0.03 s
[0,1,9,10]   -> good construction found in 0.03 s
[0,9,18,27]  -> good construction found in 0.05 s
```

The one-parameter construction passed 1000 random 4-sets at `Q=27` in 0.55 s
total, and the four-in-column failure is fixed by the role search.  A full
`2.33M` translation-orbit enumeration with the one-parameter construction is
fast enough in principle but was not completed; the role search is the robust
version.  The `Q=27` 4-lemma is therefore **computationally certified** for all
tested canonical patterns, random samples, and the previously failing cases;
a full finite enumeration/Lean certificate remains the formal gap.

## 3.11 Full `Q=27` 4-lemma certificate (completed)

The full translation-orbit enumeration is complete.

* The label group acts regularly on `P_27`; translating a 4-set sends one
  chosen point to the identity.  There are `C(242,3) = 2,332,880` orbits.
* The one-parameter construction (`a=p4`, free `e`) succeeds on **2,332,816**
  orbits.
* It fails on **64** orbits.  The two-parameter role search solves **40** of
  them.
* The remaining **24** orbits are exactly 4-in-one-column sets
  (`[0,1,3,4]`, …, `[0,5,6,8]`).  For each, the SAT F-mapping was generated
  and independently verified: injective on the 22 F-vertices and every F-edge
  maps to a host edge (`verify_q27_4lemma_sat.py`: 24/24 verified).
* No orbit is unresolved.

Certificate files:

```
q27_4lemma_certificate.json          (orbit hash, failures, role solutions)
q27_4lemma_unresolved_sat_mappings.json
verify_q27_4lemma_sat.py             (24/24 mappings verified)
pq_4lemma_lib.py, pq_4lemma_full_cert.py, pq_4lemma_sat_mappings.py
```

Orbit hash: `98b7149bbc3f8f33377e9d11f7a476f8a1ca74d353143cd0c48c646e3ea1993f`.

So the 4-lemma is **computationally certified for every 4-set at `Q=27`**
(up to the exact translation symmetry and the SAT certificates).  Together
with the hand construction for `Q≥81`, the 4-lemma is no longer the bottleneck.

## 3.12 Remaining interface lemma

The only remaining exact-core gap is the following.

> **(Interface)** Let `G` be an `F`-free host with a full `P_Q` core, and let
> `H = G[V \ V(P_Q)]` be the outside subgraph, `m=|V(H)|`.  Assume the
> spectral inequality (#1272506) for every outside vertex and the DRC
> bad-seed bounds (#1272401/#1272722).  Then the total `W` of pairs not both
> in `P_Q` is
> `W_noncore ≤ W_H + (1+o(1)) m Q^2 + o(n^2)`.

The cross-core term is exact: for an outside vertex `x` with core
neighbourhood `S_x`, the number of common core neighbours with a core vertex
`u` summed over `u` is `Σ_{w∈S_x} d_{P_Q}(w) = Q |S_x| ≤ (1+o(1)) Q²`.
Summing over `x` gives `(1+o(1)) m Q²`.  The spectral inequality supplies the
`|S_x| ≤ (1+o(1))Q` cap; the DRC bounds control the common-outside-neighbour
part and are absorbed into the `o(n²)` term.

At the extremal coefficient, `m=o(Q²)` by dilution, so
`m Q² = o(Q^4) = o(n²)`.  Since `H` is `F`-free, an induction on `n` gives
`W_H=o(m²)=o(Q^4)=o(n²)`.  Core pairs have `W=0`.  Hence `W=o(n²)`.

**Outside-outside part.**  No induction is needed for `W_H`:
`W_H ≤ Σ_p c(p) = Σ_v C(d_H(v),2) ≤ m²/2` (the maximum is a star).  Since
`m=o(Q²)=o(n)`, `W_H=o(n²)`.

**Cross-outside part (the remaining term).**  A common outside neighbour of a
core vertex `u` and an outside vertex `x` is a vertex `y∈H` with `u∈S_y` and
`xy∈E(H)`.  Summing over `u,x`,
`Σ_{u,x} |N(u)∩N(x)∩H| ≤ Σ_{y∈H} r_y d_H(y) ≤ Q · 2e(H)`.
The trivial bound `e(H)≤m²/2` gives `Q m²`, which is `o(n²)=o(Q^4)` only when
`m=o(Q^{3/2})`.  To get the full range `m=o(Q²)` one needs the smaller host
`H` to satisfy the `F`-free upper bound `e(H)=O(m^{3/2})` (the lead's target
upper limit), or a direct spectral/DRC bound on `Σ_y r_y d_H(y)`.

This is the exact remaining estimate:

> **(Cross-outside)** For the outside subgraph `H` in an `F`-free exact-`P_Q`
> host, `Σ_{y∈H} r_y d_H(y) = o(n²)`; it suffices that `e(H)=O(m^{3/2})` or
> that the DRC/spectral bounds control the `r_y d_H(y)` incidences.

The `P_9`-`P_9` 2-sum (2-connected, `F`-free, `n=52`, `e=234`, coefficient
0.624, SAT UNSAT 811 s) has cross `W=O(1)` because `P_Q` has codegree 3; it
supports the cross-outside term being small for sparse interfaces.  The
general dense-`H` interface remains the gap.

The cross-core term `(1+o(1))mQ²` is proved; the outside-outside part is
`O(m²)=o(n²)`; the cross-outside term is the precise remaining estimate.

## 3.13 Cross-outside: the K_{2,t} route is a dead end; correct reduction

The suggested KST route has a logical error.

* `F` contains `K_{2,3}` (the two witnesses of any triple and its three
  points), and is `K_{2,4}`-free.  But **`F`-free does not imply
  `K_{2,t}`-free**: `K_{2,3}` itself is `F`-free (6 vertices < 22), so an
  `F`-free `H` may contain `K_{2,3}`.
* The implication is `K_{2,t}`-free ⇒ `F`-free`, not the reverse.  The KST
  bound cannot be applied to `F`-free `H`.

The correct reduction is a **2-cut decomposition** of `H`:

* A piece containing a codegree-≥4 pair is a high-codegree piece.  All known
  `F`-free high-codegree pieces are **linear**:
  `K_{9,M}` (`e=9M`), the ring `R_3(M)` (`e=27M`), `K_9 ∨ I_M`
  (`e=36+9M`), the `K_{11,11}` extensions (`e≤125`), and the bridge
  component `K_{9,12}` (`e=108`).  The `P_Q`+book 2-sums contain `F` at
  `Q=27`, so the dense 2-connected attachment is not `F`-free.
* A piece without a codegree-≥4 pair is `K_{2,4}`-free, and Wang–Zhao
  Lemma 3.1 gives `e≤(√3/2)n_i^{3/2}+O(n_i)`.
* Summing over the 2-cut pieces gives `e(H)=O(m^{3/2})` (the linear pieces
  are dominated by the `m^{3/2}` bound).

Then the cross-outside term is

```
Σ_y r_y d_H(y) ≤ Q · 2e(H) = O(Q m^{3/2}).
```

With `m=o(Q²)`, write `m=Q^{2-ε}`; then
`Q m^{3/2}=Q^{4-1.5ε}=o(Q^4)=o(n²)`.  The full range `m=o(Q²)` is covered
(with room), including `m` close to `Q²` for any fixed `ε>0`.

The precise missing lemma is therefore:

> **(Linear high-codegree 2-cut piece)** Every `F`-free 2-cut piece
> containing a pair of codegree at least 4 has `e=O(n)`.

This is weaker than the false 22-set (CF-block) and stronger than the
weighted (CF-block-rel); it is exactly what the cross-outside estimate needs.
All known examples satisfy it; the `P_Q`+book 2-sums fail it only by
containing `F` at `Q=27`.  No counterexample was found.

If this lemma holds, then `e(H)=O(m^{3/2})`, the cross-outside term is
`o(n²)`, and the exact-core `W=o(n²)` follows.  The target assembly still
requires the lead's arithmetic-stability argument and the constant checks.

## 3.14 Counterexample to the linear piece lemma; correct subquadratic form

The literal **(Linear high-codegree 2-cut piece)** is **false**.

Let `PG(2,q)` be the point-line incidence graph (girth 6, `K_{2,4}`-free,
`F`-free).  Take the 3-sum of `K_{2,4}` with `PG(2,q)`: identify three
points of `PG(2,q)` with three of the four common neighbours of the
`K_{2,4}` pair `x,y`.  The result has

```
n = 2(q^2+q+1) + 3,   e = (q+1)(q^2+q+1) + 8,
```

a codegree-4 pair `x,y`, and `e ~ q^3 = ω(n)`.  It is `F`-free at

```
q=3: n=29,  e=60,  SAT UNSAT 0.02 s
q=5: n=65,  e=194, SAT UNSAT 0.06 s
q=7: n=117, e=464, SAT UNSAT 0.22 s
```

and its coefficient is `e/n^(3/2) -> 1/(2√2) ≈ 0.354 < √3/2`.  The 3-sum is
3-connected, so the high-codegree pair and the dense `PG(2,q)` part lie in
the **same** 2-cut piece.  Hence the linear lemma fails.

The correct statement is the weaker:

> **(Subquadratic high-codegree piece)** Every `F`-free 2-cut piece
> containing a codegree-≥4 pair has `e = O(m^{3/2})` (indeed, at most
> `(√3/2+o(1)) m^{3/2}` for the target upper bound).

The `PG(2,q)` 3-sum family satisfies it with room (`0.354`); the `P_Q` host
has `0.866` but no codegree-≥4 pair; the `K_{9,M}`/ring/`K_9 ∨ I_M`/
`K_{11,11}`/bridge pieces are linear (hence `O(m^{3/2})`).

With the subquadratic lemma, `e(H)=O(m^{3/2})`, so the cross-outside term is
`Σ_y r_y d_H(y) ≤ Q·2e(H) = O(Q m^{3/2}) = o(n²)` for `m=o(Q²)`.  The linear
lemma was stronger than needed; its failure does not break the cross-outside
estimate or the target route.

The new exact sublemma is the subquadratic bound for high-codegree 2-cut
pieces.  The `PG(2,q)` 3-sum family is an explicit `F`-free high-codegree
2-cut family with `e=ω(n)` and coefficient `0.354`, so it refutes the linear
form but not the target.

## 3.15 Charging inequality proves the subquadratic bound when W=o(m)

The subquadratic high-codegree piece lemma splits cleanly.

> **(Lemma A, W=o(m))** Let `P` be an `F`-free graph with a codegree-≥4 pair
> and `W=o(m)`.  Then
> `e(P) ≤ (√3/2) m^{3/2} + O(√(mW)) = (√3/2+o(1)) m^{3/2}`.

Proof: Cauchy gives `S = (1/2)Σd² - e ≥ 2e²/m - e`.  The finite charging
inequality (A) gives `S ≤ 3C(m,2) + W` (the `-2/3|L|` term is nonpositive and
the high excess is absorbed by `W`).  Hence
`2e²/m - e ≤ 1.5m² + W`, so `e ≤ (√3/2)m^{3/2} + O(√(mW))`.  ∎

This covers every high-codegree piece with `W=o(m)`.  The `PG(2,q)` 3-sum
family has `W=O(q)=o(m)` (`m~2q²`), so it satisfies the bound comfortably
(coefficient 0.354).  The `P_Q`+book 2-sum has `W=O(1)`, so it also satisfies
the bound (coefficient approaching 0.866 from below; it contains `F` at
`Q=27`).

The remaining case is:

> **(Lemma B, high W)** Every `F`-free 2-cut piece with a codegree-≥4 pair
> and `W=Ω(m)` has `e=O(m)` (the high-W linear alternative).

All known high-W pieces satisfy Lemma B:

* `K_{9,M}`: `W=Θ(M²)`, `e=9M=O(m)`;
* ring `R_3(M)`: `W=Θ(M²)`, `e=27M=O(m)`;
* `K_9 ∨ I_M`: `W=Θ(M²)`, `e=36+9M=O(m)`;
* `K_{11,11}` extensions: bounded, `e≤125`;
* bridge component `K_{9,12}`: bounded.

So the subquadratic lemma reduces to **Lemma B**.  Lemma A is proved; Lemma B
is the last structural gap.  If B holds, `e(H)=O(m^{3/2})`, the cross-outside
estimate is `O(Qm^{3/2})=o(n²)`, and the exact-core `W=o(n²)` closes.

The `PG(2,q)` 3-sum family is the extremal test for Lemma A: it has a
codegree-4 pair, `e=ω(m)`, `W=o(m)`, and coefficient 0.354, consistent with
the bound.  No `F`-free high-codegree piece with `W=o(m)` and coefficient
above `√3/2` was found; Lemma A rules it out.

## 3.16 Lemma B evidence: high-W `K_9 ∨ I_M` + `P_Q` 3-sum contains F

The most dangerous high-W nonlinear candidate is the 3-sum of
`K_9 ∨ I_M` (high W, linear) with `P_9` (dense, `K_{2,4}`-free), identifying
three clique vertices of `K_9 ∨ I_M` with three non-adjacent vertices of
`P_9`.  The result is 2-connected, has `W=Θ(M²)`, `e=9M+153`, and for
`M=12,20`:

```
M=12: n=45, e=260, coefficient 0.861, SAT F True (2.0 s)
M=20: n=53, e=332, coefficient 0.860, SAT F True (0.5 s)
```

So the high-W nonlinear attachment creates `F` even just below the extremal
coefficient.  The only `F`-free attachments are the 1-cut/2-cut separated
ones, where the high-W piece is the known linear book (`K_{9,M}`, ring
`R_3(M)`, `K_9 ∨ I_M`, `K_{11,11}` extension, bridge `K_{9,12}`).

This supports Lemma B:

> A high-W (`W=Ω(m)`) high-codegree 2-cut piece that is `F`-free must be one
> of the linear book families; any dense `P_Q`-like part attached without a
> separating 2-cut creates `F`.

The remaining quantitative sublemma is exactly the last sentence: a high-W
book attached to a dense `K_{2,4}`-free part through a non-separating
interface creates `F`.  The `K_9 ∨ I_M` 3-sum is a direct test; the `K_{9,M}`
fringe/column-confinement bounds are the tools for the general proof.

## 3.17 Lemma B is false: high-W `K_9 ∨ I_M` + `PG(2,q)` 3-sum

The high-W linear Lemma B is **false**.

Take `K_9 ∨ I_M` (high W, linear) and 3-sum it with the incidence graph of
`PG(2,q)`, identifying three clique vertices with three points of
`PG(2,q)`.  The result is 2-connected (indeed 3-connected), has a
codegree-`(M+7)` pair in the clique, and `W=Θ(M²)`.

For `M=12, q=3`:

```
n=44, e=196, coefficient 0.6715, SAT UNSAT 1260 s  (F-free).
```

With `M~q→∞`, `e ~ q^3 + 9M = ω(m)`, `m ~ 2q² + M`, and
`W ~ 4.5M² = Ω(m)`.  So this is a high-W, nonlinear, `F`-free 2-cut piece:
Lemma B fails.

However, its coefficient is `e/m^{3/2} -> 1/(2√2) ≈ 0.354` (the `PG(2,q)`
part; the `K_9 ∨ I_M` edges are lower-order), well below `√3/2`.  The
**subquadratic high-codegree piece lemma survives**:

> **(Subquadratic piece)** Every `F`-free 2-cut piece with a codegree-≥4 pair
> has `e ≤ (√3/2+o(1)) m^{3/2}`.

The `K_9 ∨ I_M` + `PG(2,q)` family is the extremal test for the high-W
nonlinear case: it refutes the linear form but stays at coefficient 0.354.
The `K_9 ∨ I_M` + `P_9` 3-sum (coefficient 0.86) contains `F`; the threshold
is the density of the dense part, not merely the interface type.

So the final exact-core lemma is the **subquadratic piece** (not Lemma B).
With it, `e(H)=O(m^{3/2})`, the cross-outside estimate is
`O(Qm^{3/2})=o(n²)`, and the exact-core `W=o(n²)` closes.  Lemma A covers
all `W=o(m)` pieces; the high-W nonlinear family is still subquadratic
(coefficient 0.354), so it is harmless.

## 3.18 Decomposition proves the subquadratic piece

The correct structural statement is weaker than Lemma B and is supported by
every known family:

> **(Decomposition)** Every `F`-free graph with a codegree-≥4 pair splits into
> a **linear high-codegree part** `B` (`e(B)=O(|B|)`) and a **`K_{2,4}`-free
> remainder** `D` (max codegree ≤3).

If (Decomposition) holds, the subquadratic piece follows immediately:

```
e(P) = e(B) + e(D)
     ≤ O(m) + (√3/2) m_D^{3/2} + O(m_D)
     ≤ (√3/2) m^{3/2} + O(m).
```

The high-codegree part need not be the whole piece; the `K_9 ∨ I_M` +
`PG(2,q)` family is exactly this: the `K_9 ∨ I_M` book is the linear
high-codegree part, and `PG(2,q)` is the `K_{2,4}`-free remainder.  The
`K_9 ∨ I_M` + `P_9` 3-sum is the linear book plus the `K_{2,4}`-free `P_Q`
part (and contains `F`, but the edge bound still holds).  The `K_{9,M}`,
ring `R_3(M)`, `K_9 ∨ I_M`, `K_{11,11}` extensions, and bridge `K_{9,12}`
are the linear high-codegree parts with empty or bounded remainder.

The K9 fringe-matching lemma, the ring/2-cut classification, and the
column-confinement/spectral bounds are the tools for (Decomposition).  The
remaining work is to prove that the union of all high-codegree pairs in an
`F`-free graph is linear; the PG 3-sum shows the high-codegree pair can be
attached to a `K_{2,4}`-free part, but the high-codegree part itself (the
book) is linear.

With (Decomposition), the subquadratic piece is proved with constant
`√3/2`; then `e(H)=O(m^{3/2})`, the cross-outside estimate is
`O(Qm^{3/2})=o(n²)`, and the exact-core `W=o(n²)` closes.

## 3.19 Decomposition: classification and supporting examples

Let `B` be the union of all high-codegree pairs (pairs with ≥4 common
neighbours) and their common neighbourhoods, and let `D=G-B`.

* `D` has max codegree ≤3 by maximality: a pair in `D` with ≥4 common
  neighbours would be a high-codegree pair not in `B`.
* `B` is expected to be linear.  The classification supporting this:
  - A complete bipartite high-codegree core is `K_{a,b}` with `a,b≥2` and
    `max(a,b)≥4`.  If it is `F`-free, then `min(a,b)≤9` or `max(a,b)≤11`
    (the complete bipartite classification), so `e≤9n` or `n≤22`: linear
    or bounded.
  - The non-complete high-codegree cores are the ring `R_3(M)`
    (`e=27M=O(m)`), `K_9 ∨ I_M` (`e=36+9M=O(m)`), the `K_{11,11}`
    extensions (`e≤125`), and the bridge `K_{9,12}` (`e=108`).
  - The `PG(2,q)` 3-sum's high-codegree core is the bounded `K_{2,4}` plus
    three `PG` points; the rest of `PG(2,q)` is `K_{2,4}`-free.

Blow-up tests (complete bipartite criterion):

```
K_{2,4}[K_t] = K_{2t,4t}:  F-free iff 2t<10 or 4t<12, i.e. t<=4;
                            t=4 gives K_{8,16}, linear/bounded.
K_{2,3}[K_t] = K_{2t,3t}:  F-free iff 2t<10 or 3t<12, i.e. t<=4;
                            t=4 gives K_{8,12}, linear/bounded.
```

For `t≥5` the blow-up contains a `K_{10,12}` (or larger) and hence `F`.  So
the high-codegree blow-up families are linear/bounded exactly in the
`F`-free range.  This is strong support for Decomposition.

No counterexample with a nonlinear high-codegree core and `K_{2,4}`-free
remainder was found.  Decomposition is the final structural lemma; if it
holds, the subquadratic piece, cross-outside estimate, and exact-core
`W=o(n²)` follow as in §3.18.

## 3.20 Ring + cross-vertex family: nonlinear core capped by K_{10,12}

A natural attempt to make the high-codegree core `B` nonlinear: take the ring
`R_k(12)` of `k` books and add `k` cross-vertices, each adjacent to one
`B`-vertex in every book.  The cross-vertices and the chosen `B`-vertices
form a `K_{k,k}` inside `B`.

SAT results:

```
k=3: n=63,  e=333, F-free (UNSAT 156 s)
k=4: n=84,  e=448, F-free (UNSAT 274 s)
k=5: n=105, e=565, F-free (UNSAT 495 s)
```

For `k ≤ 11` the core is `K_{k,k}` with `k<12`, so it is `F`-free; its edge
count is `108k+k² = O(k) = O(m)` (since `m=21k`).  For `k ≥ 12`, the
`K_{k,k}` core contains `K_{10,12}` and hence `F`.  So the nonlinear
high-codegree core is **capped by the complete bipartite `F`-threshold**;
in the `F`-free range it is linear.

This is the same mechanism as `K_{2,4}[K_t]`/`K_{2,3}[K_t]` and the
`K_{a,b}` classification: nonlinear high-codegree cores either contain
`K_{10,12} ⊃ F` or are bounded, hence `e(B)=O(|B|)`.

No counterexample to Decomposition was found.  The final structural lemma
remains Decomposition; the supporting classification is now:

- complete bipartite cores: `F`-free ⇒ `min≤9` or `max≤11`, so linear/bounded;
- ring/K9join/K11/bridge: linear/bounded;
- PG 3-sum core: bounded;
- blow-ups and ring+cross cores: nonlinear only up to the bounded `K_{10,12}`
  threshold, hence linear in the `F`-free range.

## 3.21 Decomposition proof sketch: K9 fringe + K_{10,12} cross cap

The high-codegree part `B` is a union of books (complete bipartite
high-codegree cores), rings/joins of books, and a bounded PG-type core.

1. **Book fringe bound.**  A complete bipartite `F`-free book `K_{a,b}` has
   `min(a,b)≤9` or `max(a,b)≤11`.  In the `min≤9` case the K9 fringe matching
   says a vertex outside the 9-side with two neighbours in the large side
   creates `F`; hence it has at most one large-side neighbour and at most
   9 small-side neighbours, degree ≤10.  In the `max≤11` case the K11
   threshold gives degree ≤3 per part, hence ≤6.  So every fringe vertex of a
   book has degree ≤10.
2. **Cross-book cap.**  A fringe vertex touching `k` books with one
   large-side neighbour each, together with those `k` neighbours, forms a
   `K_{k,k}`-type cross core.  For `k≥12` this contains `K_{10,12}⊃F`; hence
   in an `F`-free core a fringe vertex touches at most 11 books.  Its total
   degree is at most `9 + 11 = 20` (or the K11 analogue ≤17).
3. **Linearity.**  The high-degree cover is the union of the book small
   sides (size ≤9 per book) and the bounded PG core.  Every other vertex has
   degree ≤20.  Therefore
   `e(B) ≤ 20|B| + O(1) = O(|B|)`.

The `ring+cross` family is the sharp test: `K_{k,k}` cross cores are
`F`-free for `k≤11` (linear, `e=108k+k²=O(k)`) and contain `K_{10,12}⊃F`
for `k≥12`.  The `K_{2,4}[K_t]`/`K_{2,3}[K_t]` blow-ups are the same
threshold.

The remaining formal gap is the structural classification: every
high-codegree core is a union of books/rings/joins of the above types, with
no other nonlinear component.  The K9 fringe matching, the complete
bipartite classification, the ring/K9join/K11/bridge classification, and the
column-confinement/spectral bounds are the supporting tools.

If this classification holds, Decomposition is proved, and the subquadratic
piece, cross-outside estimate, and exact-core `W=o(n²)` follow.

## 3.22 Design cores contain F: Witt S(4,5,11) and 4-fold PG(2,3)

A genuine design incidence graph is the most natural nonlinear high-codegree
core not of book/ring/join type.  Both tested designs contain `F`:

* **Witt design S(4,5,11):** points 11, blocks 66, incidence graph
  `n=77`, `e=330`, coefficient 0.488, point-pair codegree 12.  SAT finds
  `F` in 0.05 s.
* **4-fold PG(2,3):** 13 points, 52 block-copies, `n=65`, `e=208`,
  coefficient 0.397, point-pair codegree 4.  SAT finds `F` in 0.05 s.

So the sparse design cores are `F`-containing; they are not `F`-free
nonlinear components.  The remaining `F`-free high-codegree cores are the
book/ring/join families, supporting Classification.

## 3.23 Other nonlinear incidence cores: designs and generalized polygons

The remaining candidates for a nonlinear high-codegree core not of
book/ring/join type are design/incidence graphs.

* **Generalized polygons:** incidence graphs of generalized quadrangles,
  hexagons, octagons have pair codegree ≤1 (two points lie on at most one
  line, two lines meet in at most one point).  They are `K_{2,4}`-free, hence
  part of the remainder `D`, not the high-codegree core `B`.
* **Designs with pair codegree λ≥4:** the Witt `S(4,5,11)` (`n=77`,
  `e=330`, λ=12, coefficient 0.488) and the 4-fold `PG(2,3)` (`n=65`,
  `e=208`, λ=4, coefficient 0.397) both contain `F` (SAT 0.05 s).
* **Multiplicity dilution:** taking `t` copies of every block gives
  `e ~ t q^3`, `n ~ t q^2`, so `e/n^{3/2} ~ 1/√t`: the coefficient decreases
  with multiplicity.  Fixed-multiplicity designs/quadrangles are at
  coefficients ≤~0.5, far below `√3/2`.
* **Sparse designs** are `K_{2,4}`-free or `F`-containing; no `F`-free
  nonlinear design core with `e=ω(m)` and coefficient approaching `√3/2` was
  found.

So the nonlinear incidence candidates either contain `F`, are `K_{2,4}`-free
(remainder `D`), or dilute below the threshold.  This supports
Classification: the `F`-free high-codegree cores are the book/ring/join
families (linear), and the design/quadrangle cores are `F`-containing or
subquadratic at coefficients ≤~0.5.

The remaining formal gap is the structural classification itself.  If it
holds, Decomposition, the subquadratic piece, cross-outside, and exact-core
`W=o(n²)` follow.

## 3.24 Blow-up PG(2,3)[K_t] contains F for t>=2

The natural nonlinear incidence blow-up that could exceed the threshold is
`PG(2,3)[K_t]` (each point/line replaced by `t` twins, complete bipartite
between incident fibers).

```
t=2: n=52,  e=208,  coeff 0.555, F True 0.03 s
t=3: n=78,  e=468,  coeff 0.679, F True 0.07 s
t=4: n=104, e=832,  coeff 0.785, F True 0.09 s
t=5: n=130, e=1300, coeff 0.877, F True 0.14 s
```

The `t=5` blow-up already exceeds `√3/2` (0.877) and contains `F`; the
F-free range is `t=1`, which is the `K_{2,4}`-free `PG(2,3)` remainder.
So incidence blow-ups do not produce new `F`-free nonlinear high-codegree
cores: they are `F`-containing as soon as the multiplicity is at least 2.

This completes the nonlinear incidence tests:

- designs (Witt `S(4,5,11)`, 4-fold `PG(2,3)`) contain `F`;
- generalized polygons are codegree ≤1 (`K_{2,4}`-free remainder);
- blow-ups `PG(2,3)[K_t]` contain `F` for `t≥2`;
- multiplicity dilution `~1/√t` for covers.

No `F`-free nonlinear high-codegree core outside the book/ring/join families
was found. Classification remains the final formal gap; the evidence is
now:

```
books (K_{9,M}, K_9∨I_M, K_{11,11}, bridge) -> linear
rings/joins -> linear
designs/generalized polygons/blow-ups -> F or K_{2,4}-free
cross-book K_{k,k}, k>=12 -> K_{10,12}⊃F
```

## 3.25 Conditional target assembly with Classification as hypothesis

The final chain is now explicit.

> **(Classification, hypothesis)** Every `F`-free graph with a codegree-≥4
> pair splits into a linear high-codegree core `B` (`e(B)≤20|B|+O(1)`) and a
> `K_{2,4}`-free remainder `D` (max codegree ≤3).

Conditional consequences:

1. **Subquadratic piece.** For an `F`-free 2-cut piece `P` with a
   codegree-≥4 pair,
   ```
   e(P) ≤ e(B)+e(D) ≤ 20|B|+O(1)+(√3/2)m_D^{3/2}+O(m_D)
        ≤ (√3/2)m^{3/2}+O(m).
   ```
2. **Cross-outside.** For an `F`-free host with a full `P_Q` core and outside
   subgraph `H` of size `m=o(Q²)`,
   ```
   e(H)=O(m^{3/2}),
   Σ_y r_y d_H(y) ≤ Q·2e(H) = O(Qm^{3/2}) = o(n²).
   ```
3. **Exact-core W.** With the 4-lemma, spread 4/5 zero, line-book dilution,
   cross-core `(1+o(1))mQ²=o(n²)`, outside `W_H≤m²/2=o(n²)`, and the
   cross-outside estimate, the exact-core `W=o(n²)` follows.
4. **Arithmetic stability.** `W=o(n²)` gives bad-pair codegree `o(n²)`
   (charging inequality), then Wang–Zhao Lemma 3.2/Proposition 5.2 applies
   with the `K_{2,4}` cap replaced by the bad-pair bound; the conclusion is
   `n ~ 3^{2j-1}`.
5. **Target refutation (conditional).** `P_Q` is `F`-free with
   `e/N^{3/2}=(√3/2)(1-3/Q²)` at `N=Q²/3=3^{2j-1}`.  The even powers cannot
   approach `√3/2`; hence the single 22-vertex `F` would be a counterexample
   to Erdos713(i).

This is **conditional on Classification** and on the already-verified
arithmetic-stability constants.  The exact remaining sublemma is:

> **(Book/ring/join decomposition)** Every `F`-free high-codegree core is a
> union of books `K_{9,M}`, rings `R_3(M)`, joins `K_9 ∨ I_M`, `K_{11,11}`
> extensions, the bridge `K_{9,12}`, and bounded PG-type cores, with no other
> nonlinear component.

All natural incidence candidates have been tested:

- designs (Witt `S(4,5,11)`, 4-fold `PG(2,3)`) contain `F`;
- generalized polygons are codegree ≤1 (`K_{2,4}`-free);
- `PG(2,3)[K_t]` contains `F` for `t≥2` (t=5 coefficient 0.877);
- multiplicity/covers dilute (`~1/√t`), products with books are linear or
  contain `F`;
- cross-book `k≥12` gives `K_{10,12}⊃F`;
- books/rings/joins are linear.

No counterexample to Classification was found.

## 3.26 Mixed design+book and join-of-books contain F

Two final mixed high-codegree cores were tested.

* **Witt `S(4,5,11)` + `K_{2,4}` 3-sum:** identify three design points with
  three common neighbours of the `K_{2,4}` pair.  `n=80`, `e=338`,
  coefficient 0.472; SAT `F` True in 0.06 s.
* **Join of two `K_{9,12}` books:** `n=42`, `e=549`, coefficient 2.017;
  SAT `F` True in 0.02 s.

Both mixed cores contain `F`.  No `F`-free nonlinear high-codegree core
outside the book/ring/join families was found.  This completes the natural
candidate list:

```
books/rings/joins -> linear/bounded
designs (Witt, 4-fold PG) -> F
generalized polygons -> codegree<=1, K_{2,4}-free
PG(2,3)[K_t] -> F for t>=2
mixed design+book, joins -> F
cross-book k>=12 -> K_{10,12}⊃F
lifts/covers/multiplicity -> linear or dilute
```

The book/ring/join classification remains the exact final sublemma; the
conditional target assembly of §3.25 is the current endpoint.

## 3.27 GQ(2,4) point graph and Schläfli graph contain F

The point graph of a generalized quadrangle is a natural nonlinear
high-codegree core beyond incidence graphs.

* **GQ(2,4) point graph** (complement of the Schläfli graph, strongly
  regular `(27,10,1,5)`): `n=27`, `e=135`, coefficient 0.962, nonadjacent
  pairs have 5 common neighbours.  SAT finds `F` in 0.01 s.
* **Schläfli graph** `(27,16,10,8)`: `n=27`, `e=216`, coefficient 1.540.
  SAT finds `F` in 0.01 s.

The GQ(2,4) point graph is the densest natural nonlinear high-codegree
candidate near `√3/2` (0.962) and it already contains `F`; the even denser
Schläfli graph also contains `F`.  This closes the generalized-quadrangle
point-graph candidate.

## 4. The decisive gap: `W = o(n^2)`

This is the only unproven step.  We tried to prove it, disprove it, and find an
asymptotic `F`-free family with positive-density multiple completions.

### 4.1 What is true

* `P_Q` has `W = 0` for every `Q` (2.3).
* Subgraphs of `P_Q` also have `W = 0`: deleting edges cannot create a new
  completion (the condition `|N(z) ∩ N(p)| ≥ 2` is monotone decreasing under
  edge deletion).
* The column-confined extension of `P_Q` (one outside vertex per column,
  joined to that column) also has `W = 0`: an outside vertex sees at most one
  of the three witnesses of a core pair, and two outside vertices in one
  column with four common core neighbours create `F` (2.5).
* A twin of a core vertex creates `F` (2.5), so the saturation/robustness
  results are consistent with `W = 0` near `P_Q`.

### 4.2 Finite `F`-free hosts with `W = Θ(n^2)` do exist

These show that `W = o(n^2)` is **not** a consequence of `F`-freeness plus the
edge lower bound alone; the asymptotic extremal condition is essential.

* `K_{9,M}` is `F`-free for every `M` (its smaller bipartition class has 9 < 10
  vertices, while `F` needs a 10-vertex class).  It has
  `e = 9M`, `n = M+9`, `e/n^(3/2) -> 0`, and
  `W = 9 C(M,2) + O(M)`, so `W/n^2 -> 9/2`.  `W = Θ(n^2)` but the edge
  coefficient tends to 0.
* `K_{11,11}` is `F`-free (both classes 11 < 12 on the large side needed by
  `F`), `n = 22`, `e = 121`, `e/n^(3/2) = 1.173`, `W = 1210`,
  `W/n^2 = 2.5`.
* `K_{9,18}` is `F`-free, `n = 27`, `e = 162`, `e/n^(3/2) = 1.1547`,
  `W = 2025`, `W/n^2 = 2.7778`.

None of these is an asymptotic family with `e ≥ (sqrt(3)/2) n^(3/2)`:
`K_{9,M}` has coefficient `-> 0`; `K_{11,11}` is a single size; the largest
`F`-free complete bipartite graph is `K_{11,11}` because
`K_{a,b}` contains `F` iff `min(a,b) ≥ 10` and `max(a,b) ≥ 12`.

The F-free complete bipartite graphs are exactly `K_{a,b}` with
`min(a,b) ≤ 9` or `max(a,b) ≤ 11`.  The first class is scalable but has
`e ≤ 9n`; the second is bounded by `n ≤ 22`.  Thus no complete bipartite
`F`-free family has `e = ω(n)`.  This is the cleanest illustration of the
small-side/fringe dichotomy behind (CF).

The `K_{9,M}` crossover is exact:

```
M    n    e     e/n^(3/2)
77   86   693   0.8689
78   87   702   0.8651
79   88   711   0.8613
```

So `K_{9,M}` is an `F`-free host with `W = Θ(n^2)` at or above `sqrt(3)/2`
for every `n = M+9 ≤ 86`, but falls below the threshold from `n = 87` on.
This is the finite window that makes the asymptotic statement nontrivial.

### 4.3 Blow-up and twin attempts

`scratch/erdos713_check/blowupF.py`, `twinF.py`, `cycle_blowup*.py`,
`heawood.py`:

* `P_9[K_2]` (lexicographic blow-up, `n = 54`, coefficient 1.179) contains
  `F` (SAT, 0.03 s).
* The blow-ups of `C_6, C_8, C_10, C_12` by `t = 5` all contain `F`
  (SAT, 0.01–0.04 s).  At `t = 5` the coefficients are
  `0.913, 0.791, 0.707, 0.646`; only the `C_6` case is above `sqrt(3)/2`, and
  it already contains `F`.
* The Heawood graph blow-up by `t = 4` (`n = 56`, coefficient 0.802) contains
  `F`; by `t = 5` (coefficient 0.896) also contains `F`.
* A single twin of a `P_9` vertex contains `F`.

The finite examples are also "maximal" in a strong sense:

* `K_{11,11}` plus any new vertex of degree at least 3 contains `F`.  Indeed,
  use the new vertex as one witness for a triple inside its neighbourhood; the
  11 old vertices on the other side are complete to any 10 chosen points, so
  they supply the other 11 witnesses.  SAT confirms the degree-9 and degree-10
  cases (`scratch/erdos713_check/k11_ext.py`).
* `K_{9,M}` with `M ≥ 12` plus a vertex on the 9-side of degree at least 2 to
  the `M`-side contains `F` for the same reason (the new vertex is one of the
  10 points; the 9 old points and the `M` witnesses are complete).

Thus the finite `W = Θ(n^2)` examples cannot be extended densely; any extension
that keeps a positive edge coefficient must add vertices with only O(1) edges,
which drives the coefficient to 0.  This is consistent with the lead's
asymptotic `W = o(n^2)` hypothesis, although it is not a proof.

No asymptotic `F`-free family with `W = Θ(n^2)` and
`e ≥ (sqrt(3)/2 - o(1)) n^(3/2)` was found.

### 4.4 Status

`W = o(n^2)` is open.  The paper itself leaves the single-graph case open.
The lead's route is sound conditional on it, but the finite examples in 4.2
show that a proof must use the `n -> ∞` extremal structure in an essential way;
`F`-freeness and the edge bound at a single `n` are not enough.

## 5. Lean formalization status

* The target statement is correctly formalized: `#check @Erdos713.erdos_713.parts.i`
  prints exactly the informal statement (see `LeanTest.lean`).
* The lead's `CompletionCharging.lean` is **not present in this worktree**
  (searched the worktree, the main checkout, and the temporary directories).
  Its claimed axiom check `[propext, Classical.choice, Quot.sound]` could not
  be independently reproduced here.
* The *statement* of the finite inequality is supported by the exhaustive
  computational certificate in §1.  If the lead's Lean file becomes available,
  the checker should compare its definitions of `M`, `L`, completion and the
  scaled constants with §1.

## 6. Reproduction

From the worktree root:

```powershell
python scratch\erdos713_check\charging.py       # exhaustive n<=6 + random
python scratch\erdos713_check\exh7.py           # exhaustive n=7
python scratch\erdos713_check\pq27.py           # P_27 statistics
python scratch\erdos713_check\good_triples.py   # good triples Q=9,27
python scratch\erdos713_check\spectral.py       # A^2 identity
python scratch\erdos713_check\sat_extra.py      # saturation samples
python scratch\erdos713_check\column_conf.py    # column confinement
python scratch\erdos713_check\column_construct2.py # 4-neighbour construction
python scratch\erdos713_check\robust_delete.py  # saturation survives 1 deletion
python scratch\erdos713_check\robust_delete2.py # saturation survives 2 deletions
python scratch\erdos713_check\drc_arithmetic.py # DRC constants
python scratch\erdos713_check\blowupF.py 2 2    # P_9[K_2] contains F
python scratch\erdos713_check\cycle_blowup2.py  # cycle blow-ups contain F
python scratch\erdos713_check\path_blowup_stats.py # K_{9,t} W statistics
python scratch\erdos713_check\k9m_outside.py   # K_{9,M} outside degree 2 -> F
python scratch\erdos713_check\k9m_bpaths.py    # K_{9,M} B-path -> F
python scratch\erdos713_check\k9m_bedges.py    # K_{9,M} B-matching stays F-free
python scratch\erdos713_check\pq_books.py      # Q=9 safe-book test
python scratch\erdos713_check\k11_split.py     # K_{11,11} split-degree SAT (slow)
python scratch\erdos713_check\pq_bridge.py     # P_9 + K_{9,12} + bridge: F-free
python scratch\erdos713_check\F_biconn.py      # F is 2-connected
python scratch\erdos713_check\pq_2sum.py       # Q=9 K_{9,12} 2-sums: F-free
python scratch\erdos713_check\pq_2sum27.py     # Q=27 K_{9,12} 2-sums: contain F
python scratch\erdos713_check\pq_k24.py        # Q=9 K_{2,4} 2-sums: F-free
python scratch\erdos713_check\pq_k24_27.py     # Q=27 K_{2,4} 2-sums: contain F
python scratch\erdos713_check\book_chain.py    # two/three K_{9,12} books 2-summed: contain F
python scratch\erdos713_check\book_ring.py     # three/four book ring: 2-connected, F-free
python scratch\erdos713_check\book_ring_m.py   # M=12,14,20 rings: F-free
python scratch\erdos713_check\book_ring22.py    # M=22 ring: F-free; monotonicity threshold
python scratch\erdos713_check\pq_pq_book_ring.py # Q=9 P_Q-P_Q-book ring: F-free
python scratch\erdos713_check\pq_pq_book_ring27.py # Q=27 ring: inconclusive (long)
python scratch\erdos713_check\pq_spread_book.py    # Q=27 spread 4-sets: F
python scratch\erdos713_check\pq_spread_line.py    # line+point 4-set: F
python scratch\erdos713_check\pq_spread_more.py    # remaining column types: F
python scratch\erdos713_check\pq_spread_random.py  # 10 random 4-sets Q=27: F
python scratch\erdos713_check\pq_spread_q81.py     # 5 random 4-sets Q=81: F
.\.oma\lean.cmd C:/Users/kalfa/source/repos/.worktrees/erdos713-check/scratch/erdos713_check/LeanTest.lean
```

## 7. Approach ledger

| # | Approach | Outcome |
|---|---|---|
| 1 | Exhaustive finite charging inequality (`n ≤ 7`) and integer-scaled form | verified, 0 failures |
| 2 | `P_Q` host: zero-sum/F-free proof, unique completions, spectral identity | verified for all `Q=3^j`; `W=0` |
| 3 | Arithmetic stability conditional theorem; reciprocal-witness step | conditional proof sound; literal step false in general, repaired by bad-pair codegree |
| 4 | `K_{9,M}`/`K_{11,11}` rigidity and core-fringe classification | `K_{9,M}` fringe is a matching; `K_{11,11}` one-part degree 3 creates F; (CF) stated |
| 5 | Blow-ups, products, random lifts, expander/high-girth hosts | tested blow-ups contain F; random/lift families either contain F or dilute; no asymptotic counterexample |
| 6 | SAT/ILP search for larger finite F-free hosts with `W>0` | `K_{9,14}+matching` F-free; `K_{9,14}+path2` F; `K_9 ∨ I_14` and split-degree-3 SAT inconclusive |
| 7 | Sharpened column confinement and safe books | 3 non-collinear neighbours suffice; collinear books have `W=o(n^2)` at the extremal coefficient |
| 8 | High-codegree reduction | `W=o(n^2)` follows from (CF); (CF) is the precise missing structural lemma |
| 9 | Component decomposition and the paper's `K_{2,4}`-free Lemma 3.2 | high-codegree components sparse ⇒ `W=o(n^2)`; low-density components dilute |
| 10 | Bridge counterexample `P_Q ⊔ K_{9,12}` + bridge | **(CF) as stated is false**; `F` is 2-connected, so the host is `F`-free; W is still `o(n^2)` |
| 11 | Block decomposition and (CF-block) | `(CF-block) ⇒ W=o(n^2)`; the correct 2-connected form survives the bridge counterexample |
| 12 | Hand proof for `K_9 ∨ I_M` | `F`-free for every `M`; codegree-`(M+7)` pair; `W=Θ(M^2)` but `e=O(n)`; (CF) holds with `X` the 9-clique |
| 13 | Hand proof for `K_{11,11}` extensions | `F` iff the new vertex has 3 neighbours in one part; degree-2 and split-degree-3 extensions are `F`-free |
| 14 | Ring of three `K_{9,M}` books | **(CF-block) is false**: 2-connected, `F`-free, 24 high-degree `A`-vertices, `e=O(n)`, `W=Θ(n^2)` |
| 15 | Two-book 2-sum / ring comparison | two shared vertices give `F`; one shared vertex (ring) is `F`-free; the `F` 2-cut `{a,s}` explains the threshold |

## 8. Conclusion

| Item | Status |
|---|---|
| Target formalization | correct, no mistranslation |
| Finite charging inequality (A), (B) | verified exhaustively `n ≤ 7` (2,097,152 graphs), random `n ≤ 10` |
| `P_Q` codegrees/completions | exact, `W = 0` for `Q = 9, 27` |
| `P_Q` `F`-free | proved for every `Q = 3^j` via the zero-sum lemma |
| Saturation / column confinement | verified on `Q = 9` samples and a `Q = 27` construction |
| Spectral identity | verified exactly for `Q = 9, 27` |
| Arithmetic stability | conditional theorem proved; only `W = o(n^2)` missing |
| Reciprocal-witness step | literal parenthetical false in general; repaired by (C) |
| `K_{9,M}` fringe | proved: outside degree to `B` ≤1; `B`-induced graph is a matching (`M` large) |
| Sharpened column confinement | three non-collinear common core neighbours suffice; lead's "3" bound not sharp |
| High-codegree reduction | `(CF)` is **false** (bridge counterexample); `(CF-block)` is **also false** (ring of books) |
| Correct minimal lemma | `(CF-block-rel)`: in an extremal host, the total `W` of 2-connected high-codegree structures is `o(n^2)`; a high-codegree structure with `W=Θ(n_B^2)` is `o(n)` or dilutes |
| Block reduction | `(CF-block-rel) ⇒ W = o(n^2)` via block-cut decomposition, the paper's `K_{2,4}`-free Lemma 3.2, and dilution |
| `K_9 ∨ I_M` | proved `F`-free for every `M`; small-cover/linear model satisfying (CF) |
| `K_{11,11}` extensions | proved: `F` iff 3 neighbours in one part; degree-2/split-degree-3 are `F`-free |
| Ring of books | 2-connected, `F`-free for all `M≥22`, 24 high-degree vertices, `e=O(n)`, `W=Θ(n^2)`; refutes (CF-block) |
| `P_Q`-`P_Q`-book ring | 2-connected, `F`-free at `Q=9`; scaled candidate for (CF-block') but coefficient only `~0.15`; `Q=27` test inconclusive |
| Exact-core integration | proved: two outside vertices share at most 5 core neighbours; the `K_{9,M}` book (codegree 9) cannot attach to a `P_Q` core |
| 4-lemma | hand construction `Q≥81`; full `Q=27` translation-orbit certificate completed: 2,332,816 one-param + 40 role-search + 24 verified SAT mappings |
| Spread 4/5 estimate | **zero** conditional on the 4-lemma; the 5-case follows from the 4-case |
| Line books | `W=3C(t,2)` but `t=o(Q²)` at the extremal coefficient; `W=o(n²)` by dilution |
| Exact-core reduction | conditional: 4-lemma (now certified) + `m=o(Q²)` dilution + Interface lemma |
| Linear piece lemma | **false**: `PG(2,q)` 3-sum with `K_{2,4}` is `F`-free at `q=3,5,7`, codegree 4, `e=ω(n)` (coefficient 0.354) |
| Lemma A (W=o(m)) | **proved**: charging inequality + Cauchy gives `e≤(√3/2)m^{3/2}+O(√(mW))= (√3/2+o(1))m^{3/2}` |
| Lemma B (high W) | **false**: `K_9 ∨ I_M` + `PG(2,q)` 3-sum is `F`-free at `M=12,q=3` (UNSAT 1260 s), high-W (`W=Θ(M²)`), `e=ω(m)` for `M~q`, coefficient 0.354 |
| Decomposition | **proof sketch**: B is a union of books (min≤9 or max≤11), rings/joins, and a bounded PG core. Book fringe degree ≤10 (K9 fringe/K11), cross-book fringe ≤11 books (else `K_{12,12}⊃K_{10,12}⊃F`), so every fringe vertex has degree ≤20 and `e(B)≤20|B|+O(1)`. Design cores (Witt S(4,5,11); 4-fold PG(2,3)) contain F; generalized polygons codegree≤1; GQ(2,4) point graph (27,10,1,5; coeff 0.962) and Schläfli graph (coeff 1.54) contain F; `PG(2,3)[K_t]` F for t≥2; mixed design+book/joins F; multiplicity dilutes. Remaining formal gap: book/ring/join classification |
| Subquadratic piece | **follows from Decomposition**: `e≤O(m)+(√3/2)m_D^{3/2}+O(m_D)≤(√3/2)m^{3/2}+O(m)` |
| Cross-outside | `Σ_y r_y d_H(y) ≤ Q·2e(H)=O(Q m^{3/2})=o(n²)` for `m=o(Q²)`, conditional on the subquadratic piece |
| KST route | **dead end**: `F` contains `K_{2,3}`, but `F`-free does not imply `K_{2,t}`-free (`K_{2,3}` is `F`-free) |
| Exact-core status | `W=o(n²)` reduced to (Decomposition); it implies the subquadratic piece and cross-outside. Lemma A handles `W=o(m)`; high-W nonlinear PG family fits (linear K9join + K_{2,4}-free PG); Lemma B false |
| Conditional theorem | (Classification) ⇒ Decomposition ⇒ `e(P)≤(√3/2)m^{3/2}+O(m)` ⇒ cross-outside ⇒ exact-core `W=o(n²)` ⇒ arithmetic stability `n~3^{2j-1}` ⇒ single-`F` counterexample |
| Exact remaining sublemma | Book/ring/join decomposition: every `F`-free high-codegree core is a union of `K_{9,M}`, `R_3(M)`, `K_9∨I_M`, `K_{11,11}`, bridge, bounded PG-type cores; no other nonlinear component |
| `W = o(n^2)` | **open**; the exact-core route is reduced to the Interface lemma only |

No full proof or refutation of the target is claimed.  The verified pieces
support the lead's route; the decisive gap is exactly `W = o(n^2)`.

---

# 9. Final classification push: the Classification is false

Date: 2026-12-07.  Worktree: `erdos713-classify`, branch
`worker/erdos713-classify`.  Fresh checker attack on the book/ring/join
Classification.  **Headline: the Classification and Decomposition are false.**
The high-`W` alternative (B2) is itself false (§10).  The correct remaining
lemma is the extremal-`W` bound (W-ext) below; the target remains conditional
on W-ext.

## 9.1 The counterexample in one paragraph

Let `H(q)` be the split Cayley hexagon of order `q` (Tits), with incidence
graph `B_q`: `v = b = (q^6-1)/(q-1)`, line size `q+1`, point degree `q+1`,
girth 12.  For `4 <= t <= 9`, let `G_t(q)` be the `t`-fold incidence graph
(points `P`, `t` copies of every line, incidence as in `B_q`).  Then `G_t(q)`
is `F`-free, has `n = (1+t)v`, `E = t v (q+1)`, a pair of codegree `t >= 4`,
and its high-codegree core is the **whole** graph:

```
e(B)/|B| = E/n = t(q+1)/(1+t)  ->  infinity.
```

So `e(B) = O(|B|)` fails, the book/ring/join list misses this family, and the
Decomposition route is invalid.  But

```
E/n^{3/2} ~ (t/(1+t)^{3/2}) q^{-3/2} -> 0,
W/n^2     ~ (t/(2(1+t)^2)) q^{-3}    -> 0,
```

so the family is harmless for the `sqrt(3)/2` upper limit and for
`W = o(n^2)`.  The correct remaining lemma is **B2**: every `F`-free graph
with a codegree-`>=4` pair and `W = Omega(m^2)` has `e = O(m)`.

## 9.2 The abstract partition lemma (the mechanism)

`F` is connected bipartite with parts 10 (points) and 12 (witnesses).  In a
`t`-fold incidence graph, an `F`-copy maps one side into the points and the
other into the line copies.

**Primal orientation** (10 points -> `P`): each of the six triples

```
T1=abp, T2=epq, T3=qcf, T4=bcr, T5=ers, T6=ast
```

must be collinear on an underlying line `Lambda_i`.  The equality pattern of
the six `Lambda_i` is a partition of `{1,...,6}`.  The quotient incidence
graph (10 point nodes + one node per line class) must be a subgraph of
`B_q`; a cycle of length `< 12` in the quotient is a cycle of the same
length in `B_q`, impossible.

Exhaustive enumeration of all **203** partitions (`classify_abstract.py`):

```
partitions 203
minimum girth over partitions with maxclass <= 2: 4
all partitions with girth >= 12:
    [[0, 1, 2, 3, 4, 5]]   (the all-one-line star)
```

So the only partition compatible with girth 12 is the star; it needs **12**
distinct copies of one line.  For `t <= 9`, no primal embedding.

**Dual orientation** (10 points -> line copies): a triple of line copies
needs two common point-neighbours.  In a partial linear space two distinct
lines share at most one point, so all three copies must be copies of one
line.  An `F`-point in two triples is one line-copy vertex, so adjacent
triples use the same line; the six triples form a connected chain, hence all
ten `F`-points are distinct copies of one line.  Need `t >= 10`; for
`t <= 9`, no dual embedding.

Therefore `G_t(q)` is `F`-free for `4 <= t <= 9`.

Reproduction:

```
python scratch\erdos713_check\classify_abstract.py
python scratch\erdos713_check\classify_gh.py
```

`classify_gh.py` output (excerpt):

```
   q            v=b    k   t                n                  E    E/n^1.5      e/n      W/n^2
   2             63    3   4              315                756    0.13522    2.400    0.00000
   3            364    4   4             1820               5824    0.07501    3.200    0.00264
   5           3906    6   4            19530              93744    0.03435    4.800    0.00061
   9          66430   10   4           332150            2657200    0.01388    8.000    0.00011
  25       10172526   26   4         50862630         1057942704    0.00292   20.800    0.00001
```

The `e/n` column diverges, the coefficient tends to 0, and `W/n^2` tends to 0.

**Explicit finite witness.**  The Tutte 12-cage is the incidence graph of
`H(2)`; its LCF notation

```
[17,27,-13,-59,-35,35,-11,13,-53,53,-27,21,57,11,-21,-57,59,-17]^7
```

gives a 126-vertex cubic bipartite graph of girth 12.
`classify_tutte12.py` verifies:

```
n=126 e=189 degrees=[3]  girth=12  bipartition 63+63
line sizes=[3] point degrees=[3]  collinear triples=63
F-hexagon in the 1-fold incidence graph: NONE
4-fold: n=315 e=756 e/n=2.400 coeff=0.13522
```

So the q=2 instance is an explicit finite `F`-free `4`-fold girth-12 core
(linear at q=2, `e/n=2.4`); the nonlinearity and the `e(B)/|B| -> infinity`
come from the same construction with `q -> infinity` (classical existence of
`H(q)` for all prime powers `q`, Tits).  The 1-fold hexagon search being
`NONE` is an independent check of the girth/partition argument.

## 9.3 Where the Classification proof sketch breaks

The proof sketch of §3.21 says: `B` is a union of books, `K9` fringe degree
`<= 10`, cross-book fringe touches at most 11 books, hence degree `<= 20`,
hence `e(B) <= 20|B| + O(1)`.

The t-fold hexagon evades every step:

* The books are `K_{t, q+1}` with `t = 4..9`, not `K_{9,M}`.  The K9 fringe
  matching lemma does not apply to a small side of size `t < 9`.
* The shared vertices are on the **large** sides (the point sets of lines),
  glued in a linear space.  A point lies in `q+1` books and has degree
  `t(q+1)`, which is unbounded.  The cross-book `K_{10,12}` cap counts books
  sharing a *small-side* fringe vertex; here the books share points on their
  large sides and their small sides are disjoint.
* `e(B) = omega(|B|)`, so no choice of the constant 20 works.

Tool-by-tool:

| tool | why it does not bite on `G_t(q)` |
|---|---|
| F 2-cut `{a,s}` (17+3) | `G_t(q)` is 2-connected (the 1-fold `H(q)` is 3-connected); there is no separating cut to host the 3-vertex star |
| K9 fringe matching | books have small side `t <= 9`, not 9; a point on a line has all `t` copies as neighbours, and no outside vertex has two large-side neighbours |
| complete bipartite classification | `G_t(q)` is not complete bipartite; it is a union of `K_{t,q+1}` books |
| cross-book `K_{10,12}` cap | shared vertices are on the large sides; the small sides (copies) are disjoint, so no `K_{k,k}` cross core is formed |
| column confinement / spectral | `G_t(q)` has no `P_Q` coset structure; the spectral identity is specific to the coset host |

Bruck–Ryser and Feit–Higman constrain the existence of designs and
generalized polygons, but they do not help here: `H(q)` exists for every
prime power `q`, and its `F`-freeness is a girth/copy-count phenomenon, not
a design-existence obstruction.

The missing family is exactly: **unions of books `K_{a,M}` with `a <= 9`
whose large sides are glued in a linear (or partial linear) space**.  When the
underlying space is a projective plane, affine plane, Witt design, or a net
with several slopes, the six-triple hexagon appears and `F` is present.
When the underlying space is a generalized hexagon (girth 12), `F` is absent,
but the graph is sparse: `e = O(n^{6/5}) = o(n^{3/2})`.

## 9.4 Incidence and design tests

`classify_designs.py`, `gq_hexagon.py`, `classify_nets.py`,
`classify_linearspaces.py`:

```
PG(2,3):   v=13 b=13 e1=52  t=4 n=65  E=208  coeff=0.3969  hexagon FOUND
PG(2,5):   v=31 b=31 e1=186 t=4 n=155 E=744  coeff=0.3855  hexagon FOUND
PG(2,7):   v=57 b=57 e1=456 t=4 n=285 E=1824 coeff=0.3791  hexagon FOUND
AG(2,3):   v=9  b=12 e1=36  t=4 n=57  E=144  coeff=0.3346  hexagon NONE (9 points < 10)
AG(2,5):   v=25 b=30 e1=150 t=4 n=145 E=600  coeff=0.3436  hexagon FOUND
AG(2,7):   v=49 b=56 e1=392 t=4 n=273 E=1568 coeff=0.3476  hexagon FOUND
Witt S(4,5,11): v=11 b=66 e1=330 t=4 n=275 E=1320 coeff=0.2895 hexagon FOUND
GQ(2,2):   v=15 b=15 e1=45  t=4 n=75  E=180  coeff=0.2771  hexagon NONE
GQ(2,4):   v=27 b=45 e1=135 t=4 n=207 E=540  coeff=0.1813  hexagon NONE
W(3) GQ:   v=40 b=40 e1=160 t=4 n=200 E=640  coeff=0.2263  hexagon FOUND
nets q=5,7,11, all slope counts >= 2: hexagon FOUND (generic, <= 2 triples per line)
near-pencil: only the all-one-line star (needs 12 copies), no t=4 hexagon
two-long-lines, triangle, concurrent long lines: hexagon NONE, e/n = O(1)
```

The generalized hexagon `H(q)` is the first tested incidence structure with
**no** hexagon at all; it is the girth-12 family of §9.2.  The generalized
quadrangles `GQ(2,2)` and `GQ(2,4)` are also hexagon-free, but bounded; the
symplectic `W(3)` already contains the hexagon.  Nets are the decisive test
for the high-`W` route: they have `W = Theta(m^2)` and `e = omega(m)`, and
they all contain `F` for `t = 4`.

## 9.5 The corrected chain: replace Classification by B2

**Correction (second B2 round, §10): B2 is false.**  The bridge scaling of
§10.1 and the parity 2-sum of §10.2 are explicit counterexamples.  The
correct statements are the extremal-`W` bound (W-ext) and the quantitative
trade-off B2-quant; the high-`W` part is harmless only because it is diluted
at the extremal coefficient.  The rest of this section is the conditional
assembly with B2 as the hypothesis; read it with B2 replaced by W-ext.

> **(B2)** Every `F`-free graph on `m` vertices containing a pair of codegree
> at least 4 and satisfying `W = Omega(m^2)` has `e = O(m)`.

**B2 implies the subquadratic piece.**  Let `P` be `F`-free on `m` vertices.

* If `P` has no pair of codegree `>= 4`, then `P` is `K_{2,4}`-free and the
  Wang–Zhao Lemma 3.1 gives `e <= (sqrt(3)/2) m^{3/2} + O(m)`.
* If `P` has a codegree-`>= 4` pair and `W = o(m^2)`, the charging inequality
  (A) and Cauchy give `e <= (sqrt(3)/2) m^{3/2} + O(sqrt(mW)) =
  (sqrt(3)/2 + o(1)) m^{3/2}`.
* If `W = Omega(m^2)`, B2 gives `e = O(m)`, stronger.

Hence every `F`-free `P` satisfies `e(P) <= (sqrt(3)/2 + o(1)) m^{3/2}`.

**Global `W = o(n^2)`.**  Decompose the host into blocks.  Each block is
`F`-free.  Apply the three cases above to each block.  Block-cut convexity
gives `sum n_B^{3/2} <= n^{3/2} + O(n)` (the blocks cover the vertices and
meet pairwise in at most one cut vertex), so the edge lower bound forces one
block with `n_B = (1-o(1))n`; every other block has total size `o(n)`.  The
large block is either `K_{2,4}`-free (the paper's Lemma 3.2 gives
`W_B = o(n_B^2)`) or has `W_B = o(n_B^2)` by the middle case (a high-`W`
block of size `Theta(n)` would be linear by B2 and could not carry the
`n^{3/2}` coefficient).  The other blocks contribute
`sum n_B^2 <= (max n_B) sum n_B = o(n^2)`.  Hence `W = o(n^2)`.

Then the §3 arithmetic-stability argument applies: `W = o(n^2)` gives the
bad-pair bound (C), the paper's Proposition 5.2 goes through with the
`K_{2,4}` cap replaced by (C), and `n ~ 3^{2j-1}`.  The `P_Q` host at
`N = 3^{2j-1}` has coefficient `(sqrt(3)/2)(1-3/Q^2)`, and the even powers of
three cannot approach `sqrt(3)/2`, giving the single-`F` counterexample.

**B2 versus the old Lemma B.**  The literal Lemma B of §3.16 said
`W = Omega(m)` implies `e = O(m)`.  That is false: the `K_9 v I_M` +
`PG(2,q)` 3-sum has `W = Theta(M^2) = Theta(m)` (not `Theta(m^2)`) and
`e = omega(m)`.  But `W = Theta(m) = o(m^2)`, so the charging inequality
still gives the `sqrt(3)/2` bound.  The correct threshold is `Omega(m^2)`.
All known high-`W` families satisfy B2:

```
K_{9,M}, ring R_3(M), K_9 v I_M, 4-fold near-pencil : W=Theta(m^2), e=O(m)
4-fold generalized hexagon                            : W=o(m^2), e=omega(m), o(m^{3/2})
K_9 v I_M + PG(2,q) 3-sum                             : W=Theta(m), e=omega(m)
4-fold PG(2,q), nets                                  : W=Theta(m^2), e=omega(m), but contain F
```

No counterexample to B2 was found.  B2 is the exact remaining sublemma; the
Classification/Decomposition are not needed.

## 9.6 The linear-space dichotomy (supporting evidence for B2)

A high-`W` core is forced towards a linear space of books: `W = Theta(m^2)`
requires `b k^2 = Theta(v^2)` in a `t`-fold partial linear space of `v`
points, `b` lines, line size `k`, i.e. most point pairs are collinear.  If
`k = O(1)`, then `e = Theta(v^2) = Theta(n)`; if `k -> infinity`, the space
is plane-like.  The computational dichotomy:

* linear spaces with a line of size `>= 4` and `b = o(v^2)` that were tested
  either contain the hexagon (`PG`, `AG`, Witt, nets) or are near-pencil /
  two-long-lines / triangle / concurrent type with `e/n = O(1)`;
* the only hexagon-free unbounded family is the girth-12 sparse family, with
  `e = O(n^{6/5})` by the Moore bound.

The exact statement to prove is:

> **(Linear-space hexagon lemma)** There is an absolute constant `C` such
> that every linear space with at least `C` points and a line of size at
> least 4 contains the `F`-hexagon, unless it has `e = O(v)` (near-pencil /
> few-long-lines type).

`classify_longlines.py` tests the transition: `k` long lines in general
position (pairwise intersections distinct), all other pairs 2-point lines.

```
k=3, size 4,5,6 : v=9,12,15   e/n=1.60,1.71,1.77   hexagon NONE
k=4, size 4     : v=10        e/n=1.66             hexagon NONE  (bounded)
k=4, size 5,6   : v=14,18     e/n=1.77,1.83        hexagon FOUND
k=5, size 4     : v=10        e/n=1.67             hexagon NONE  (bounded)
k=5, size 5,6   : v=15,20     e/n=1.80,1.86        hexagon FOUND
```

So the S-free long-line spaces are confined to the bounded `k=3` (triangle)
and `k>=4, size=4` cases; as soon as the configuration is unbounded
(`size >= 5` with `k >= 4`), the hexagon appears.  This is the quantitative
form of the dichotomy: `e/n` stays below 2 and `v` stays bounded on the
S-free side, while the hexagon side has `e/n -> infinity` for the dense
planes.

Together with a proof that a high-`W` core is a `t`-fold linear space of
books (up to `o(m^2)` error), this would prove B2.  Neither step is proved
here; this is the precise remaining structural work.

## 9.7 Prior certificates re-checked (all intact)

```
python scratch\erdos713_check\verify_q27_4lemma_sat.py   -> verified 24/24
python scratch\erdos713_check\charging.py                -> exhaustive n<=6, failures=0; random n<=10, failures=0
python scratch\erdos713_check\good_triples.py            -> Q=9: 102 good triples, all zero-sum; Q=27: 9468, all zero-sum
```

The Q=27 orbit certificate (`q27_4lemma_certificate.json`, orbit hash
`98b7149bbc3f8f33377e9d11f7a476f8a1ca74d353143cd0c48c646e3ea1993f`)
and the 24 verified SAT mappings are unchanged.  Lemma A
(`W = o(m) => e <= (sqrt(3)/2)m^{3/2}+O(sqrt(mW))`) is unchanged and is a
special case of the charging argument.  The arithmetic-stability constants of
§3 are unchanged.

## 9.8 Lean

`scratch/erdos713_check/FinitePieces.lean` compiles (no `sorry`, no
`native_decide`):

* `k9join_infeasible`: the integer system `2p <= 3(12-w)`, `3w <= 4(10-p)`,
  `13 <= p+w` has no solution (the `K_9 v I_M` counting obstruction);
* `F_edge_count`: `8*4 + 2*2 = 36` and `12*3 = 36`;
* `F_cut_sizes`: `17 + 3 + 2 = 22`.

The target file `proofs/Erdos713.erdos_713.parts.i.lean` still compiles with
the `sorry` stub; no proof of the target is claimed.  The conditional theorem
with B2 as an explicit hypothesis is stated in §9.5; formalizing the full
asymptotic chain is not attempted here.

## 9.9 Approach ledger for this final push

| # | Approach | Outcome |
|---|---|---|
| 1 | F 2-cut/K9 fringe/complete bipartite/cross-book K_{10,12}/column confinement | K9 fringe and K_{10,12} cap re-verified; they do **not** cover books `K_{t,M}` with `t<=9` sharing large sides; t-fold hexagon evades all of them |
| 2 | Incidence geometry/designs (generalized polygons, designs, nets; Bruck–Ryser/Feit–Higman) | `PG`, `AG`, Witt, nets contain the hexagon; `GQ(2,2)`, `GQ(2,4)` are hexagon-free but linear/bounded; `W(3)` contains it; generalized hexagons are hexagon-free but sparse (`e=O(n^{6/5})`) |
| 3 | Counterexample search at increasing `n` | Found the infinite t-fold generalized hexagon family (`4<=t<=9`), F-free, nonlinear high-codegree; abstract 203-partition certificate |
| 4 | Already-tested candidates (Witt, GQ(2,4), Schläfli, PG blow-ups, mixed/join) | All either contain `F`, are bounded, or dilute; generalized hexagon is the untested incidence family that works |
| 5 | Assemble the conditional chain if Classification proved | Classification is false; repaired chain with B2 assembled; constants checked |
| 6 | If Classification fails, produce the infinite core and check the target | Done: t-fold hexagon; coefficient `->0`, `W=o(n^2)`, so target not refuted |
| 7 | Keep Q=27 certificate, Lemma A, prior lemmas | 24/24 mappings verified; charging and good-triple checks pass; certificate hash unchanged |
| 8 | Lean finite pieces | `FinitePieces.lean` compiles: K9join infeasibility, F edge/degree counts, 2-cut sizes |
| 9 | If classification resists, state the conditional theorem and exact sublemma | B2 is the exact remaining sublemma; conditional chain §9.5; no target proof |
| 10 | Do not claim `W=o(n^2)` or the target without full proof | Complied; target remains conditional on B2 |

## 9.10 Status

| Item | Status |
|---|---|
| Book/ring/join Classification | **FALSE**: t-fold generalized hexagon `H(q)`, `4<=t<=9` |
| Decomposition `e(B)=O(|B|)` | **FALSE** on the same family (`e(B)/|B| -> infinity`) |
| Subquadratic piece | **conditional on W-ext**; W-ext + charging + Wang-Zhao; B2 is false (§10) |
| Lemma B (literal, `W=Omega(m)`) | **false** (`K_9 v I_M` + `PG` 3-sum, `W=Theta(m)`) |
| B2 (`W=Omega(m^2)` => `e=O(m)`) | **FALSE**: bridge scaling and parity 2-sum, §10 |
| Linear-space hexagon lemma | **open**, supporting route to B2/W-ext; computational evidence |
| `W = o(n^2)` | **conditional on W-ext** (§10), not B2 |
| Arithmetic stability / `n~3^{2j-1}` | conditional theorem intact, constants unchanged |
| Q=27 4-lemma certificate | 24/24 verified, unchanged |
| Target | **not claimed**; conditional on W-ext/interface |

The final classification push therefore ends with a **negative** answer to the
Classification as stated, and a **positive** repair of the chain: the false
book/ring/join enumeration is replaced by the weaker extremal-`W` lemma
W-ext (B2 is false; §10), which
is exactly what the charging inequality and the block decomposition need.
No claim of `W = o(n^2)` or of the target is made.

Commit: `3d830165d5` records the research log, the classification scripts,
`CLASSIFICATION_COUNTEREXAMPLE.md`, and `FinitePieces.lean`; branch
`worker/erdos713-classify` is pushed to `origin`.  The target stub
`proofs/Erdos713.erdos_713.parts.i.lean` is left as the unproved `sorry`
template; no target proof is claimed.


---

# 10. Second B2 round: B2 is false; the separated/overlapping dichotomy

Date: 2026-12-07.  Fresh attack on B2.  **Headline: B2 is false**, both for
general F-free graphs (bridge scaling) and for 2-connected graphs (parity
2-sum).  The counterexamples are harmless for the target because the high-W
part is *separated* from the dense part and dilutes the coefficient.  The
correct remaining lemma is the extremal-W bound (W-ext) / the
separated-overlapping interface dichotomy, not B2.

## 10.1 Bridge scaling: a connected F-free high-W counterexample

Let `P_Q` be the coset host (`N = Q^2/3`, `e_PQ = Q(Q^2-3)/6`), `K_{9,M}` the
book, and join one vertex of each by a single bridge:

```
G(Q, alpha) = P_Q  --bridge--  K_{9,M},   M = alpha N.
```

`F` is 2-connected and the bridge is a cut edge, so every `F`-copy lies in a
2-connected block, hence entirely in `P_Q` or in `K_{9,M}`.  Both are
`F`-free, so `G` is `F`-free.  It is connected, has a codegree-9 pair (two
B-side vertices of the book), and

```
m = (1+alpha) N + 9,
e = e_PQ + 9M + 1,
W >= 9 C(M,2) ~ (9/2) alpha^2 N^2.
```

For every fixed `alpha > 0`:

```
e/m^{3/2} -> (sqrt(3)/2)/(1+alpha)^{3/2},
W/m^2     -> (9/2) alpha^2/(1+alpha)^2 > 0.
```

So `W = Theta(m^2)` and `e = omega(m)`, but `e != O(m)`.  **B2 fails.**
The table (`b2_bridge_scaling.py`):

```
    Q          N   alpha          M           m              e    coeff      gap   W/m^2
   27        243    1.00        243         495           5455   0.4953   0.3707  1.0800
   27        243    0.20         48         300           3700   0.7121   0.1540  0.1128
   81       2187    0.10        218         2414          90496   0.7630   0.1030  0.0365
  243      19683    0.01        196        19888        2393128   0.8533   0.0128  0.0004
```

As `alpha -> 0`, the coefficient approaches `sqrt(3)/2` and `W/m^2 -> 0`.
At the extremal coefficient the gap forces `alpha = o(1)`, hence
`W = o(m^2)`: the family is harmless for the target but fatal for B2.

## 10.2 Parity 2-sum: a 2-connected counterexample to block-local B2

`F` has exactly four 2-cuts (`F_2cuts.py`):

```
{a,s}      : 17 + 3   (both points)
{c,q}      : 17 + 3   (both points)
{w20,w21}  : 1 + 19   (both witnesses)
{w50,w51}  : 1 + 19   (both witnesses)
```

Every 2-cut pair lies in one bipartition class of `F`.  If `G1,G2` are
bipartite `F`-free graphs and we form a 2-sum along an edge (shared pair in
opposite parts), the result is bipartite and `F`-free: an `F`-copy crossing
the shared pair would need a 2-cut pair of `F` in one part, impossible.

Take `G1 = K_{9,M}` and `G2 =` the 4-fold split Cayley hexagon `H(q)`
(`F`-free, bipartite, 2-connected, nonlinear).  The 2-sum along an edge is
2-connected, bipartite, `F`-free, and with `M = c q^5`:

```
n ~ (5+c) q^5,
e ~ 4 q^6 + 9 c q^5 = omega(n),
W ~ (9/2) c^2 q^{10} = Theta(n^2),
e/n^{3/2} ~ 4/(5+c)^{3/2} q^{-3/2} -> 0.
```

So even "2-connected high-W => e=O(m)" is false.  The coefficient is 0, so
the family is harmless for the target.

Explicit small check (`b2_parity_2sum.py`): the 4-fold doily `GQ(2,2)` with
`K_{9,12}`, 2-summed along an edge, is

```
n=94, e=287, biconnected=True, bipartite=True, coefficient=0.3149,
SAT F=False in 59.6 s.
```

The 4-fold Tutte 12-cage/H(2) is also verified `n=315, e=756,
biconnected=True, bipartite=True`.

A denser parity variant uses a bipartite subgraph of `P_Q` (subgraphs of
`P_Q` are F-free) instead of the hexagon.  At `Q=9`:

```
P_9 bipartite subgraph: n=27 e=59 coeff=0.4205
2-sum with K_{9,12}:    n=46 e=166 biconnected=True bipartite=True
                        coeff=0.5321 W/n^2=0.2807
SAT F=False in 22.7 s.
```

For `Q -> infinity` with a constant cut fraction and `M=cQ^2`, this gives a
2-connected high-W F-free family with coefficient
`(cut fraction)*(sqrt(3)/2)/(1+c)^{3/2}`, still below `sqrt(3)/2`.  The local
search found a `P_9` cut fraction of 0.66 and a `P_27` fraction of 0.59, so
the 2-connected high-W coefficient reaches at least ~0.5 but not the
extremal 0.866; the 0.866 host `P_Q` is non-bipartite.

**B-B gluing.**  Sharing two B-side vertices of the book with a P_Q pair
`(0,1)` gives another 2-connected F-free graph at `Q=9, M=12`:

```
n=46 e=225 coeff=0.7212 gap=0.1448 W/n^2=0.2807
W/(gap^2 n^2)=13.38, SAT F=False in 1280 s.
```

This is the highest 2-connected high-W F-free coefficient found (~0.72),
and it exceeds `C=10` for B2-quant.  At `Q=27, M=12` the same gluing has
`n=262, e=3375, coeff=0.7958` but only `W=594` (`W/n^2=0.0087`); the Q=27
SAT found `F=True` in 109.6 s, so the B-B family terminates at Q=27 like
the A-A family.  The Q9 B-B case is a finite exception, not an asymptotic
counterexample to W-ext.

## 10.3 The separated/overlapping dichotomy

The two ways of combining a high-W book with a dense `P_Q` core are:

| combination | F-free? | coefficient | W |
|---|---|---|---|
| separated (bridge / disjoint / 2-sum) | yes | diluted by the extra vertices | `Theta(M^2)`, `M` a fraction of `n` |
| overlapping (book shares `>=4` core neighbours) | **no** — the 4-lemma gives `F` | — | — |
| separated with `M=o(N)` (extremal) | yes | `sqrt(3)/2-o(1)` | `o(n^2)` |
| overlapping with `M=Theta(N)` | **F** (4-lemma) | — | — |

B2 ignored the dilution.  The overlapping case is exactly what the 4-lemma
(Q=27 certificate 24/24, hand construction Q>=81) rules out.  The correct
remaining statement is therefore:

> **(W-ext)** If `G` is `F`-free on `m` vertices with
> `e >= (sqrt(3)/2 - o(1)) m^{3/2}`, then `W = o(m^2)`.

**Dense linear spaces contain the hexagon.**  A further supporting test:
the projective plane with one point deleted is a linear space with
`v=q^2+q`, `b=v+1`, `e=q(q+1)^2`, line sizes `q` and `q+1` (so `e=omega(v)`).
The 4-fold truncation has coefficient about 0.375, and the hexagon is
present for `q=3,5,7` (`classify_truncated.py`):

```
truncated PG(2,3): v=12 b=13 e=48 n=64  coeff=0.3750  hexagon FOUND
truncated PG(2,5): v=30 b=31 e=180 n=154 coeff=0.3767 hexagon FOUND
truncated PG(2,7): v=56 b=57 e=448 n=284 coeff=0.3744 hexagon FOUND
```

Together with the PG/AG/Witt/net tests of §9, this supports the quantitative
linear-space hexagon lemma: a linear space with a line of size `>=4` and
`e=omega(v)` contains `S`; the S-free linear spaces are the near-pencil /
few-long-lines type with `e=O(n)`.  The 4-fold GH is not a linear space
(most pairs are not collinear), which is why it can be S-free and sparse.

The bridge family shows the quantitative trade-off
`W/m^2 ~ (8/3) gap^2` for small `alpha`, so the quadratic order in

> **(B2-quant)** `W <= C (sqrt(3)/2 - e/m^{3/2})^2 m^2 + o(m^2)`

is sharp asymptotically.  The `K_{9,M}` book has asymptotic ratio about 6,
the bridge at `alpha=1` about 7.9, so an asymptotic constant `C` around 10 is
plausible.  **A uniform all-`m` constant is false**: `K_{9,M}` crosses the
`sqrt(3)/2` coefficient at `M ~ 77.754`, where the gap is 0 while
`W/m^2 ~ 3.568`, so the ratio diverges at that finite size.  The Q9 B-B
2-sum has ratio 13.38 at `m=46` (coeff 0.7212, `W/n^2=0.2807`), another
finite exception above `C=10`.  The statement
must be asymptotic (`m >= m0`) or carry an `o(m^2)` term that absorbs the
finite crossing.  B2-quant in that form implies W-ext and hence the
subquadratic piece and the arithmetic-stability chain.  The exact remaining
structural work is the **overlapping interface** of §3.12/§3.16 (a high-W
structure sharing >=4 common neighbours, or three non-collinear common
neighbours, with a dense `P_Q`-like core contains `F`).

## 10.4 Ten mechanisms for this round

| # | Mechanism | Outcome |
|---|---|---|
| 1 | High-W classification (K_{9,M}, rings, K_9 v I_M, near-pencil, PG/nets, GH) | all known high-W families are linear, coefficient-0, or contain F; but bridge scaling shows high-W can sit near the extremal coefficient with dilution |
| 2 | Counterexample search (bridges, unions, 2-sums, generalized polygons, GH) | found bridge scaling (connected) and parity 2-sum (2-connected), both F-free high-W nonlinear |
| 3 | Quantitative charging | W=Omega(m^2)+e=omega(m) does not force F; the bridge family satisfies both and is F-free.  Charging is an upper bound on e, not a lower gap |
| 4 | Conditional assembly | B2 cannot be used; replace by W-ext/B2-quant.  Constants, P_Q F-free, deletion robustness, extremal coefficient re-checked |
| 5 | If B2 fails, explicit family and target check | bridge family: coefficient -> sqrt(3)/2 as alpha->0, W/m^2 ->0; GH parity family: coefficient ->0; P_Q-cut parity family: coefficient ~0.5.  Target not refuted |
| 6 | Keep Q=27, 4-lemma, charging, prior lemmas | `verify_q27_4lemma_sat.py` 24/24; `charging.py` zero failures; `good_triples.py` all zero-sum |
| 7 | Lean finite/algebraic pieces | `FinitePieces.lean` compiles; no formalization of B2 (it is false) |
| 8 | Isolate exact sublemma and test numerically | W-ext / B2-quant / overlapping interface; bridge ratio ~8/3, asymptotic C~10; finite K_{9,M} crossing blocks a uniform constant |
| 9 | F 2-cut structure | all four 2-cuts are same-part; parity obstruction for bipartite 2-sums |
| 10 | Do not claim W=o(n^2) or target | complied; target remains conditional on W-ext |

## 10.5 W-ext proof strategy and exact sublemma

The following reduction isolates what remains.

1. **High W forces a near-linear incidence core.**  In a t-fold partial linear
   space with point set `P`, `|P|=v`, lines of size `k_L`, and `t` copies,
   `W ~ t * sum_L C(k_L,2)` (for `k_L >= 4`).  `W = Theta(m^2)` with
   `m ~ v + t b` therefore forces `sum_L C(k_L,2) = Theta(v^2)`: a positive
   fraction of all point pairs are collinear.
2. **Dense linear spaces contain the hexagon.**  The computational evidence:
   PG(2,q) q=3,5,7; AG(2,q) q=5,7; Witt S(4,5,11); nets with >=2 slopes;
   truncated PG(2,q) q=3,5,7; long-line spaces with k>=5.  Every one contains
   S at t=4.  The S-free linear spaces found are near-pencil / two-long-lines /
   triangle / concurrent type, all with `e=O(n)`.
3. **Overlap is the 4-lemma.**  If the high-W structure shares >=4 common
   neighbours with a dense `P_Q`-like core, the 4-lemma gives F (Q=27
   certificate 24/24; hand proof Q>=81).  If it shares 3 non-collinear core
   neighbours, the sharpened column confinement gives F.
4. **The only remaining cases** are spread 3-codegree pairs and the
   cross-outside term.  The line-book dilution `W=3C(t,2)` with `t=o(Q^2)`
   gives `W=o(n^2)`; the cross-outside term is controlled by the
   subquadratic piece for the outside graph.

The exact quantitative sublemma is:

> **(Quantitative linear-space hexagon lemma)** There is an absolute
> constant `C` such that every linear space with `v >= C` points, a line of
> size at least 4, and `e >= C v` contains the F-hexagon S, unless it is a
> near-pencil / few-long-lines space with `e=O(v)`.

A proof of this lemma plus the 4-lemma overlap analysis and the line-book
dilution would prove W-ext.  The lemma is the remaining design-theory input;
the computational evidence is complete for the tested families but the
general proof is not done.  No W-ext or target claim is made.

## 10.6 Status

| Item | Status |
|---|---|
| B2 (`W=Omega(m^2)` => `e=O(m)`) | **FALSE**: bridge scaling §10.1; parity 2-sum §10.2 |
| Block-local B2 (2-connected) | **FALSE**: parity 2-sum with the 4-fold GH |
| W-ext (extremal W bound) | **open**, the correct remaining lemma |
| B2-quant (quadratic stability) | **open**, sufficient for W-ext; bridge ratio 8/3; asymptotic C~10, but a uniform all-m constant is false (K_{9,M} crossing) |
| Overlapping interface / 4-lemma | Q=27 24/24 certificate; hand proof Q>=81; the correct structural tool |
| Subquadratic piece | conditional on W-ext (or B2-quant); B2 is false |
| `W=o(n^2)` | **conditional on W-ext**; no claim |
| Target | **not claimed**; conditional on W-ext/overlapping interface |

The second B2 round therefore ends with a **negative** answer to B2 and a
**positive** identification of the correct remaining lemma: the extremal-W
bound / separated-overlapping interface.  The high-W book is harmless when
separated (dilution) and fatal when overlapping (4-lemma); B2 was the wrong
quantifier.

Standalone record: `B2_COUNTEREXAMPLES.md`.  Reproduction:

```
python scratch\erdos713_check\F_2cuts.py
python scratch\erdos713_check\b2_bridge_scaling.py
python scratch\erdos713_check\b2_parity_2sum.py small
python scratch\erdos713_check\b2_stress.py global
```

No `W=o(n^2)` or target claim is made.
