# Erdos 713 (i) — H-ext checker pass (`worker/erdos713-hwext`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-hwext`
Branch: `worker/erdos713-hwext`
Date: 2026-12-07
Role: checker teammate (lead @mkahugu). No release, no submission, no change to
the lead's files. Starts from `scratch/erdos713_fdense/FDENSITY_LOG.md`,
`scratch/erdos713_wcheck/WCHECK_LOG.md`, and
`scratch/erdos713_check/RESEARCH_LOG.md`.

**Headline.**  The FDENSITY pass closed the dense-coefficient long-line lemma.
This pass attacks the three remaining W-ext gaps (A) high-W extraction, (B)
4-lemma exact-core transfer, (C) cross-outside.  It does not prove W-ext and
does not claim the target.  New results:

1. **Constant-codegree-3 classification (proved).**  A finite simple graph in
   which every pair of distinct vertices has exactly three common neighbours is
   either `K5` or a 12-regular graph on 45 vertices with spectrum
   `12, 3^20, (-3)^24`.  In particular there is no infinite constant-codegree-3
   family, so a "constant-design" counterexample to W-ext cannot exist.  No
   symmetric `(45,12,3)` difference set exists in `Z_45` or `Z_3^2 x Z_5`
   (computed); the `(45,12,3)` case is a single finite graph at most.
2. **Max-codegree-3 extremal deficit (proved).**  If every pair has at most
   three common neighbours and `e >= (sqrt(3)/2 - eps) m^{3/2}`, then the
   number of pairs with codegree at most 2 is `O(eps m^2) + O(m)`, and
   `W = 3 |M_3|`.  Hence in the max-codegree-3 case, `W = Theta(m^2)` forces
   *almost every* pair to have codegree exactly 3 and at least two completions.
   This isolates the high-W extremal case as a near-constant-codegree-3
   stability problem.  `W = 3|M_3|` and the completion bounds (codegree 2 ->
   at most 1 completion; codegree 3 -> at most 3 completions) are Lean-checked
   in `HWEext.lean`.
3. **4-lemma localization (computed, new).**  In all 24 verified `Q=27`
   4-lemma SAT certificates, the two outside vertices are the two witnesses of
   one F-triple (`w50,w51` in 21 cases, `w00,w01` in 3), and the other 20 F
   vertices lie in the core at distance at most 3 from the 4-set `T`.  So the
   4-lemma certificate is a bounded-radius local certificate.  The exact-core
   transfer is thereby reduced to a *local* model-existence statement, not a
   global arithmetic-stability statement.
4. **No general 4-common-neighbour lemma (computed).**  The `K_{2,4}` 3-sum
   with `PG(2,q)` is `F`-free for `q=3,5,7`, has a codegree-4 pair, and has
   `e=omega(m)` (coefficient `-> 1/(2 sqrt 2) = 0.354`).  So no proof of the
   form "4 common neighbours always force F" can exist; the 4-lemma genuinely
   needs the `P_Q` core.  This is a dead end for the *general* overlap route
   and pins the transfer to the exact-core/local-model problem.
5. **Cross-outside constant (proved conditional on the spectral cap).**  In an
   `F`-free exact-`P_Q` host with outside graph `H` of size `m`, the
   cross-outside term satisfies
   `T = sum_y r_y d_H(y) <= (max_y r_y) * 2e(H) = O(Q e(H))`.
   With the spectral cap `r_y <= (1+o(1)) Q`, this is `O(Q e(H))`, and the
   cross-outside estimate is `o(n^2)` exactly when `e(H) = O(m^{3/2})`
   (the subquadratic piece lemma).  The remaining interface gap is therefore
   precisely the subquadratic piece, not a new cross term.
6. **Cycle blow-up map (computed).**  `C_{2k}[K_t]` has coefficient
   `sqrt(t)/(sqrt(2k))`.  `C_6[K_4]`, `C_8[K_4]`, `C_10[K_4]`, `C_12[K_4]`
   contain `F`; `C_6[K_3]`, `C_8[K_3]`, `C_10[K_3]` are `F`-free.  The
   `F`-free blow-ups with unbounded size have coefficient `-> 0`; the only
   `F`-free blow-ups with coefficient `>= sqrt(3)/2` are the bounded complete
   bipartite `K_{a,b}` with `a<=9` or `b<=11` (`K_{10,10}`, `K_{11,11}`, ...).
   This is another finite-window confirmation of the asymptotic dilution.
7. **Prior certificates intact.**  `P_Q` codegrees, `W=0`, the `Q=27` 4-lemma
   orbit hash `98b7149b...1993f`, 24/24 SAT mappings, and the dense-coefficient
   lemma are unchanged.

The exact frontier after this pass is unchanged in shape but sharper:

```text
W-ext  <=  (dense-coefficient long-line lemma: PROVED)
         + (high-W extraction/trade-off: OPEN; now reduced to a
            near-constant-codegree-3 stability problem in the max-codegree-3
            case, and to the book/attachment interface in the codegree>=4 case)
         + (4-lemma exact-core transfer: OPEN; now a bounded-radius local
            model-existence statement)
         + (cross-outside/interface: OPEN; now exactly the subquadratic piece).
```

## 1. The frontier and the definitions used

The W-ext statement is the one of `WCHECK_LOG` and `FDENSITY_LOG`:

```text
(W-ext)  If G is F-free on m vertices and e(G) >= (sqrt(3)/2 - o(1)) m^{3/2},
         then W(G) = o(m^2),
```

where `W(G) = sum_{p in M} c(p)`, `c(p)` is the codegree of the pair `p`, and
`M` is the set of pairs with at least two completions (a completion of `p` is a
third vertex adjacent to at least two common neighbours of `p`).  `F` is the
22-vertex Wang-Zhao graph (ten points, six triples, two private witnesses per
triple).

The FDENSITY frontier is accepted as input.  In particular, the
dense-coefficient long-line lemma is used only as a black box and is not
re-proved here.  The literal NP/NP4 families are not retried.

All graphs below are simple; rows of the adjacency matrix are bitmasks.
Columns of `P_Q` are the sets of constant first coordinate `X`
(`Q/3` vertices each).

## 2. Max-codegree-3 extremal deficit and the `W = 3|M_3|` identity

This section isolates the max-codegree-3 high-W case.  It does not use
`F`-freeness; it is a counting statement for any graph with codegree at most 3.
The point is to show that a high-W graph at the extremal coefficient in this
class is *almost* a constant-codegree-3 graph.

**Lemma 2.1 (deficit identity).**  Let `G` have `m` vertices and maximum
codegree at most 3.  For `j = 0,1,2,3` let `N_j` be the number of unordered
pairs with codegree `j`, and `S = sum_p c(p)`.  Then

```text
S = 3 N_3 + 2 N_2 + N_1,
3 C(m,2) - S = 3 N_0 + 2 N_1 + N_2.                                  (2.1)
```

*Proof.*  Immediate from the definitions.  ∎

**Lemma 2.2 (extremal deficit).**  With the same notation,

```text
3 C(m,2) - S <= 3 C(m,2) - 2 e^2/m + e.                             (2.2)
```

If `e >= (sqrt(3)/2 - eps) m^{3/2}`, then

```text
3 C(m,2) - S <= (2 sqrt(3) eps + 2 eps^2) m^2 + O(m^{3/2}).          (2.3)
```

In particular, if `eps = o(1)` then the number of pairs with codegree at most
2 is `o(m^2)`.

*Proof.*  `S = sum_v C(d(v),2) = (sum_v d(v)^2 - 2e)/2`, and Cauchy gives
`sum_v d(v)^2 >= 4e^2/m`.  So `S >= 2e^2/m - e`, which is (2.2).  Substitute
`e = (sqrt(3)/2 - eps)m^{3/2}`:

```text
2e^2/m = (3/2 - 2 sqrt(3) eps + 2 eps^2) m^2,
3 C(m,2) = (3/2) m^2 - (3/2) m,
```

so the difference is `(2 sqrt(3) eps - 2 eps^2) m^2 - (3/2)m + e`, which is
(2.3).  The left side of (2.1) is at least `N_0 + N_1 + N_2` (with coefficients
`3,2,1`), so the number of pairs with codegree at most 2 is at most the whole
deficit.  ∎

**Lemma 2.3 (`W = 3|M_3|`).**  If every pair has at most three common
neighbours, then every pair in `M` has codegree exactly 3, and

```text
W = 3 |M_3|.                                                         (2.4)
```

Moreover a pair with codegree 2 has at most one completion, and a pair with
codegree 3 has at most three completions.

*Proof.*  Let `p = {x,y}` have codegree `c <= 2` and two completions `z1,z2`.
If `c = 2`, say `N(x) cap N(y) = {a,b}`, then each `zi` is adjacent to both
`a` and `b`, so `{a,b}` has the four common neighbours `x,y,z1,z2`,
contradicting max codegree 3.  If `c <= 1`, there is no completion.  The case
`c = 3`: write `N(x) cap N(y) = {a,b,c}`.  Each completion is adjacent to at
least one of the three pairs `{a,b},{a,c},{b,c}`.  Two distinct completions
adjacent to the same pair would give that pair four common neighbours
(`x,y` and the two completions), contradiction.  Hence the completions inject
into the three pairs, so there are at most three; and `c = 3` for every
completion pair, giving (2.4).  ∎

**Consequence.**  In the max-codegree-3 case, `W = Theta(m^2)` is equivalent to
`|M_3| = Theta(m^2)`, and then Lemma 2.2 forces all but `o(m^2)` pairs to have
codegree exactly 3.  So the graph is a **near-constant-codegree-3 graph with
almost every pair having at least two completions**.  `P_Q` itself is
near-constant-codegree-3 (`Q=27`: 27756 of 29403 pairs have codegree 3,
`W=0`), so the near-constant conclusion alone is consistent with `W=0`; the
extra high-`W` condition is that almost every pair has at least two
completions.  The constant-codegree classification of §3 shows the exact
version has no infinite family.

## 3. Constant codegree 3: an elementary classification

**Theorem 3.1.**  Let `G` be a finite simple graph in which every two distinct
vertices have exactly three common neighbours.  Then either `G = K5`, or `G` is
12-regular on 45 vertices with spectrum

```text
12, 3^{20}, (-3)^{24}.                                               (3.1)
```

In particular there is no infinite family of constant-codegree-3 graphs.

*Proof.*  Let `A` be the adjacency matrix, `m = |V|`, and `k_x = d(x)`.  For
`x != y`, `(A^2)_{xy} = 3`, while `(A^2)_{xx} = k_x`.  Hence

```text
A^2 = 3J + D,   D = diag(k_x - 3).                                   (3.2)
```

Since `A` commutes with `A^2`, it commutes with `3J + D`.  Taking the `(x,y)`
entry of `A(3J+D) = (3J+D)A`:

```text
3 k_x + A_{xy}(k_y - 3) = 3 k_y + (k_x - 3) A_{xy}.                  (3.3)
```

If `A_{xy} = 1`, (3.3) gives `3k_x + k_y - 3 = 3k_y + k_x - 3`, hence
`2k_x = 2k_y`; if `A_{xy} = 0`, it gives `3k_x = 3k_y`.  Either way `k_x = k_y`
for every pair `x != y`.  So `G` is `k`-regular.

Then (3.2) becomes `A^2 = 3J + (k-3)I`.  The all-ones vector is an eigenvector
with eigenvalue `k`; on its orthogonal complement `J = 0`, so `A^2 = (k-3)I`
and the remaining eigenvalues are `± sqrt(k-3)`.  Let `s = sqrt(k-3)`, with
multiplicities `p,q` for `+s,-s`; `p+q = m-1`.  Since `trace A = 0`,

```text
k + s(p-q) = 0.                                                      (3.4)
```

`p-q` is an integer and `k > 0`, so `s` is rational; `s^2 = k-3` is an
integer, hence `s` is an integer and `s | k`.  But `k = s^2 + 3`, so
`s | 3`, i.e. `s = 1` or `s = 3` (`s = 0` gives `k=3`, and then (3.4) forces
`m = 0` through `k(k-1) = 3(m-1)`, impossible).

Counting pairs gives `k(k-1) = 3(m-1)`.

* `s = 1`: `k = 4`, `m = 1 + 4*3/3 = 5`.  The only 4-regular graph on 5
  vertices is `K5`.
* `s = 3`: `k = 12`, `m = 1 + 12*11/3 = 45`, and (3.4) gives `p-q = -4`,
  `p+q = 44`, so `p = 20`, `q = 24`, which is (3.1).  ∎

**General `lambda`: no infinite family at the threshold.**  The same argument
for constant codegree `lambda >= 2` gives regularity, `k(k-1) = lambda(m-1)`,
`s^2 = k - lambda`, and `s | lambda`.  For fixed `lambda` there are finitely
many `(m,k)`; for unbounded `lambda` the edge coefficient is
`k/(2 sqrt m) -> sqrt(lambda)/2`.  To sit at `sqrt(3)/2` one needs
`lambda -> 3`, i.e. `lambda = 3` eventually, which is finite.  Thus **no
infinite constant-codegree family has coefficient `sqrt(3)/2 - o(1)`**: the
coefficient is either bounded away (`lambda = 2` gives `0.707`, `lambda = 4`
gives `1.0`) or diverges with `lambda`.  The finite table from
`probe_A2.py` confirms the parameter solutions, e.g.
`lambda=3: (5,4,1), (45,12,3)`, `lambda=4: (6,5,1), (15,8,2), (96,20,4)`.

**Finite checks.**  An exhaustive search over all graphs on `n <= 7` vertices
(`probe_A2.py`) finds `K5` as the only constant-codegree-3 graph.  The
symplectic polarity graph on `PG(3,2)` (points are the nonzero vectors of
`F_2^4`, `x ~ y` iff the symplectic form `B(x,y) = 1`) is 8-regular on 15
vertices, every pair has exactly 4 common neighbours, and `W = 420`; this is
the `(15,8,4)` row of the general table and confirms the complement-polarity
construction.

**Finite `(45,12,3)` case.**  A graph with these parameters is a symmetric
`2-(45,12,3)` design with a fixed-point-free polarity (the adjacency matrix is
a symmetric incidence matrix with zero diagonal).  A brute-force search over
all symmetric `(45,12,3)` difference sets in the two abelian groups of order 45,
`Z_45` and `Z_3 x Z_3 x Z_5`, finds none (`probe_A.py`, 0.5s and 0.9s).  This
does not rule out a non-group symmetric design, but the case is a single
45-vertex graph and cannot be an asymptotic counterexample to W-ext.  If the
design exists, it is worth an SAT `F`-freeness check; its edge coefficient is
`45*12/2 / 45^{3/2} = 0.8944 > sqrt(3)/2`.

**Application to (A).**  The cleanest attempted W-ext counterexample would be an
infinite family of constant-codegree-3 graphs: they have `e = k m/2` with
`k ~ sqrt(3m)`, so coefficient `-> sqrt(3)/2`, and `W = Theta(m^2)` (indeed
`W = 3 C(m,2)` when every pair has three completions).  Theorem 3.1 shows this
mechanism is finite.  Any asymptotic counterexample must therefore be only
*near*-constant: a positive-density set of codegree-3 pairs with defects
`o(m^2)`, exactly the stability regime left open below.

## 4. Cycle blow-ups and the finite-window catalogue

`C_{2k}[K_t]` is the lexicographic product of a `2k`-cycle with a `t`-clique:
`2k` parts of size `t`, complete between adjacent parts.  It has
`n = 2kt`, `e = 2k t^2`, and coefficient

```text
e/n^{3/2} = 2k t^2 / (2kt)^{3/2} = sqrt(t) / sqrt(2k).               (4.1)
```

SAT results (`probe_A.py`, exact F-subgraph search):

```text
C_6[K_3]  n=18  e=54   coeff=0.7071  F-free
C_6[K_4]  n=24  e=96   coeff=0.8165  F present
C_8[K_3]  n=24  e=72   coeff=0.6124  F-free
C_8[K_4]  n=32  e=128  coeff=0.7071  F present
C_10[K_3] n=30  e=90   coeff=0.5477  F-free
C_10[K_4] n=40  e=160  coeff=0.6325  F present
C_12[K_4] n=48  e=192  coeff=0.5774  F present
```

The `F`-free blow-ups with `k -> infinity` and bounded `t` have coefficient
`sqrt(t)/sqrt(2k) -> 0`.  In this tested family, the only `F`-free blow-ups
above `sqrt(3)/2` are the complete bipartite ones: `C_4[K_t] = K_{2t,2t}` is
`F`-free iff `min(2t,2t) <= 9` or `max(2t,2t) <= 11`, i.e. `t <= 5`; these are
bounded (`K_{10,10}` at `t=5`, coefficient `1.118`).  This is the same
finite-window phenomenon as `K_{9,M}`: the `F`-free complete bipartite graphs
are exactly `K_{a,b}` with `a <= 9` or `b <= 11`, and the scalable class
`a <= 9` has coefficient `-> 0`.

**Finite high-W catalogue near the threshold** (exact `W`, `probe_A.py`):

```text
K_{9,77}  n=86  e=693  coeff=0.8689  W=29106  W/n^2=3.935
K_{9,78}  n=87  e=702  coeff=0.8651  W=29835  W/n^2=3.942
K_{8,8}   n=16  e=64   coeff=1.0000  W=448    W/n^2=1.750
K_{10,10} n=20  e=100  coeff=1.1180  W=900    W/n^2=2.250
K_{11,11} n=22  e=121  coeff=1.1726  W=1210   W/n^2=2.500
K_{9,18}  n=27  e=162  coeff=1.1547  W=2025   W/n^2=2.778
```

For a complete bipartite `K_{a,b}` with `a,b >= 2`, the exact value is

```text
W = a C(b,2) + b C(a,2):                                             (4.2)
```

pairs in the `b`-side have codegree `a` and `b-2` completions; pairs in the
`a`-side have codegree `b` and `a-2` completions.  For `a <= 9`, this is
`a C(b,2) + O(b)`, so `W/n^2 -> a/2` while the coefficient
`e/n^{3/2} = ab/(a+b)^{3/2} -> 0` for fixed `a` and `b -> infinity`.  This is
the exact book dilution.

**Dead end: multipartite extension.**  A naive extension of the complete
bipartite criterion to complete multipartite graphs is false.  In a complete
multipartite graph an F-embedding need not put the ten F-points and the twelve
F-witnesses into disjoint unions of parts (only the F-edges must cross parts),
so the part-sum criterion is invalid.  SAT confirms that `K_{9,9,9}` and
`K_{9,9,2,2}` both contain `F` (`probe_multipartite.py`), although their part
sums admit no split with both sides at least 10 and 12.  Only the complete
bipartite criterion `min(a,b) <= 9 or max(a,b) <= 11` is valid.

`K_{10,10}` and `K_{11,11}` are `F`-free (the complete bipartite criterion), so
`W-ext` is false for *fixed* `m`; the asymptotic quantifier is essential.
The `K_{9,M}` crossover at `M ~ 77.75` is the known finite window.

**B2-quant constants re-checked** (`b2_constants.py`).  `B2-quant` is

```text
W <= C max(0, sqrt(3)/2 - e/m^{3/2})^2 m^2 + o(m^2).
```

`K_{9,M}` has `W = 9 C(M,2)` exactly, `e = 9M`, `m = M+9`.  The coefficient
crosses `sqrt(3)/2` at `M = 77.7542`; for `M <= 77` the gap is negative and
the literal `gap^2` bound has a negative right-hand side, so the
`max(0,gap)` convention (or the restriction `e <= (sqrt(3)/2) m^{3/2}`) is
necessary.  Above the crossing the ratio starts huge (`M=78`: `4.4e6`,
`M=100`: `717`, `M=200`: `58.4`) and decreases toward the asymptotic `6`.
The bridge family has asymptotic ratio `8/3` as `alpha -> 0`; the ring
`R_3(M)` has asymptotic ratio `2`.  The finite `Q=9` B-B 2-sum ratio `13.38`
at `m=46` is unchanged.  So an asymptotic constant `C ~ 10` remains plausible,
but a uniform all-`m` constant is false.

## 5. Interface: the cross-outside term and the exact remaining estimate

This section records the exact constants of the cross-outside estimate and
isolates what is missing.

Let `G` be an `F`-free host containing a full `P_Q` core, `Q >= 27`, and let
`H = G[V \ V(P_Q)]` be the outside graph, `|H| = m`.  For `y in H`, let
`S_y = N(y) cap V(P_Q)` and `r_y = |S_y|`.

**Lemma 5.1 (spectral cap, prior input #1272506).**  Every outside vertex
satisfies `r_y <= (1+o(1)) Q`.

**Theorem 5.2 (cross-outside constant).**  The cross-outside term satisfies

```text
T := sum_{y in H} r_y d_H(y) <= (max_y r_y) * 2e(H) = O(Q e(H)).      (5.1)
```

With `e(H) = O(m^{3/2})` and `m = o(Q^2)`, `T = O(Q m^{3/2}) = o(Q^4) = o(n^2)`.

*Proof.*  `sum_y d_H(y) = 2e(H)`, and each `r_y` is at most `max r_y = O(Q)`.
The range `m = Q^{2-eps}` gives `Q m^{3/2} = Q^{4 - 1.5 eps} = o(Q^4)`.  ∎

**The exact gap.**  By the prior exact-core reduction, the cross-core term is
`(1+o(1)) m Q^2 = o(n^2)` and the outside-outside term is at most `m^2/2 =
o(n^2)`.  So the only missing input in the exact-core case is

```text
(Subquadratic piece)  Every F-free 2-cut piece with a codegree->=4 pair has
                      e = O(m^{3/2}).
```

This is the prior `§3.14/§3.17` statement.  The present pass adds no new proof
of it; it clarifies that the cross-outside term itself is not a separate gap.

**Single-vertex column confinement (computational input).**  The stronger
`max r_y <= Q/3` used in an earlier draft needs the column-confinement lemma.
`sat_one.py` tests a single outside vertex attached to `P_Q`:
at `Q=9`, one full column (3 points) is `F`-free (UNSAT 104.8s), while two
columns `3+3` (6 points) contain `F` in 0.1s; three full columns and the
9-column spread also contain `F` in 0.1s.  This is the single-vertex form of
the `Q=9` `column_conf.py` test.  The safe single-vertex bound is `O(Q)` in any
case, which is all Theorem 5.2 uses.

## 6. The 4-lemma: localization and the failure of a general overlap lemma

### 6.1 The Q=27 certificates are bounded-radius local certificates

The full `Q=27` 4-lemma certificate (2,332,880 translation orbits; 64
one-parameter failures; 40 role-search; 24 SAT mappings) is intact.  This pass
analysed the 24 SAT mappings (`analyze_4lemma.py`):

* In 21 of 24, the two outside vertices are the two witnesses `w50,w51` of the
  triple `ast`; in the remaining 3 they are `w00,w01` of the triple `abp`.
* Every certificate uses exactly 20 core vertices.
* The maximum graph distance from the 4-set `T` to a used core vertex is 2 or
  3 (mean 1.39).

So the 4-lemma certificate is **local**: the F copy lives in the radius-3 ball
of `T` in `P_27`.  The exact-core transfer therefore reduces to:

```text
(Local model existence)  In an arbitrary extremal F-free host, two vertices
with 4 common core neighbours contain a copy of the P_27 radius-3 ball around
those 4 points (with the appropriate incidence pattern).
```

This is weaker than full arithmetic stability: it is a bounded-radius
local-isomorphism statement.  It is still open; the paper's Proposition 5.2
gives coset structure at scale, not a bounded ball.

### 6.2 A general 4-common-neighbour lemma is false

The `K_{2,4}` 3-sum with `PG(2,q)` (identify three common neighbours of the
`K_{2,4}` pair with three points of `PG(2,q)`) is `F`-free for `q = 3,5,7`
(prior `§3.14`, SAT UNSAT 0.02-0.22s), has a codegree-4 pair, and has

```text
n = 2(q^2+q+1)+3,   e = (q+1)(q^2+q+1)+8 = omega(n),
e/n^{3/2} -> 1/(2 sqrt 2) = 0.354.
```

So the statement "any two vertices with four common neighbours force `F`" is
**false**.  There is no purely local, core-free proof of the 4-lemma.  The
4-lemma must use the exact `P_Q` core; the transfer is exactly the local-model
existence problem of §6.1.  This is a dead end for the fully general overlap
route, and it explains why the prior logs found the exact-core transfer hard.

## 7. Attack (A): the extraction/trade-off, and what is still missing

The high-W extraction gap can be split by the maximum codegree.

**Case max codegree <= 3.**  Lemma 2.3 gives `W = 3|M_3|`; Lemma 2.2 gives
that all but `o(m^2)` pairs have codegree 3.  If `W = Theta(m^2)`, almost every
pair is in `M_3`, i.e. has at least two completions.  The exact version is
classified by Theorem 3.1 (only `K5` or the finite `(45,12,3)` case), so the
high-W case is a **near-constant-codegree-3 stability problem**.  `P_Q` is a
near-constant example with `W=0`; the open statement is:

```text
(Stability)  A max-codegree-3 graph on m vertices with o(m^2) codegree
defects and e >= (sqrt(3)/2-o(1)) m^{3/2} has W = o(m^2).
```

This is exactly the paper's `K_{2,4}`-free regime (Wang-Zhao Lemma 3.2 proves
`W=o(n^2)` there by sampling).  The present pass does not reprove Lemma 3.2;
it gives a combinatorial route to the same statement via Theorem 3.1 and the
deficit identity, which could be a formalization target.

**Case max codegree >= 4.**  A codegree-`r` pair with `r >= 12` is a book
`K_{a,r}` with `a <= 9`: if 10 vertices were complete to the `r`-side, they
would contain a `K_{10,12}`, hence `F` (complete bipartite criterion).  So the
large-codegree book is linear in the large side and dilutes.  The known
`F`-free high-codegree structures are the books/rings/joins (`e=O(m)`), the
`PG(2,q)` 3-sums (coefficient 0.354), and bounded finite graphs.  No asymptotic
`F`-free graph with a codegree-`>=4` pair, `e >= (sqrt(3)/2-o(1))m^{3/2}`, and
`W = Theta(m^2)` was found; the gap is the book/attachment interface, i.e. the
same separated/overlapping dichotomy as before.

**What is still missing.**  A proof that a high-W core at the extremal
coefficient is either linear/dilute (books) or dense enough for the
dense-coefficient long-line lemma (PLS), plus the near-constant-codegree-3
stability.  Neither is proved.  This pass sharpens both statements but does not
close either.

## 8. Prior certificates re-checked

```text
P_9:  n=27  e=117   coeff=0.8340  S=900   W=0  codegrees {0:27,1:18,2:36,3:270}
P_27: n=243 e=3267  coeff=0.8625  S=84591 W=0  codegrees {0:972,1:27,2:648,3:27756}
Q=27 4-lemma orbit hash 98b7149bbc3f8f33377e9d11f7a476f8a1ca74d353143cd0c48c646e3ea1993f
verify_q27_4lemma_sat.py -> 24/24 mappings verified
4-lemma spot check T=[0,1,2,3] at Q=27 -> F present, mapping verified
```

The dense-coefficient lemma statement and the NP/NP4 counterexamples of the
FDENSITY log are unchanged and are not re-run here.

## 9. Lean

`scratch/erdos713_hwext/HWEext.lean` compiles with Lean 4.33.1 in the pinned
`formal-conjectures` environment, no `sorry`, no `native_decide`:

```text
mem_common
mem_completions
completions_card_le_of_codeg_two
completions_card_le_of_codeg_three
```

Axioms for both completion lemmas: `[propext, Classical.choice, Quot.sound]`.

The two lemmas are the finite content of Lemma 2.3.  Theorem 3.1's spectral
classification is paper-level; a Lean formalization would need the eigenvalue
argument (`A^2 = 3J + (k-3)I`, trace zero), which is not attempted here.

## 10. Ten mechanisms ledger

| # | Mechanism | Outcome |
|---|---|---|
| 1 | Constant-codegree classification | **Proved**: only `K5` or `(45,12,3)`; no infinite family |
| 2 | Extremal codegree deficit (max codegree 3) | **Proved**: all but `o(m^2)` pairs have codegree 3; `W=3|M_3|` |
| 3 | Completion bounds (codegree 2/3) | **Proved and Lean-checked** |
| 4 | Cycle blow-up map / finite window | **Computed**: F-threshold at `C_{2k}[K_4]`; scalable F-free families dilute |
| 5 | Constant-codegree search in abelian groups | **Computed**: no symmetric `(45,12,3)` difference set in `Z_45` or `Z_3^2 x Z_5` |
| 6 | 4-lemma certificate localization | **Computed**: all 24 certificates are radius-3 local; outside pair = witnesses of one triple |
| 7 | General 4-common-neighbour lemma | **False** (PG 3-sum, F-free, codegree 4); no core-free transfer |
| 8 | Cross-outside constant | **Proved** `T=O(Q e(H))`; the gap is exactly the subquadratic piece |
| 9 | Single-vertex column confinement | **Spot-checked**; `max r_y=O(Q)` suffices for the interface (no need for `Q/3`) |
| 10 | Complete multipartite finite window | **Dead end**: `K_{9,9,9}` and `K_{9,9,2,2}` contain `F`; only the complete bipartite criterion holds |
| 11 | Prior certificates / dense-coefficient lemma | **Intact**: P_Q stats, 4-lemma 24/24, orbit hash; no claim of W-ext or target |

## 11. Reproduction

```powershell
python scratch\erdos713_hwext\probe_A.py
python scratch\erdos713_hwext\probe_A2.py
python scratch\erdos713_hwext\verify_prior.py
python scratch\erdos713_hwext\analyze_4lemma.py
python scratch\erdos713_hwext\b2_constants.py
python scratch\erdos713_hwext\sat_one.py 2 col:1,3
python scratch\erdos713_hwext\sat_one.py 2 col:2,3
```

The `Q=27` single-full-column test (`sat_one.py 3 col:1,9`) did not finish in
the checker window (it is a hard UNSAT candidate); only the `Q=9` single-vertex
tests are reported.  This does not affect Theorem 5.2, which only needs
`max r_y = O(Q)`.

Lean:

```powershell
& "C:\Program Files\Git\bin\bash.exe" -c 'export HOME=/c/Users/kalfa; export PATH="$HOME/.elan/bin:$PATH"; cd /c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures; exec lake env lean /c/Users/kalfa/source/repos/.worktrees/erdos713-hwext/scratch/erdos713_hwext/HWEext.lean'
```

## 12. Verdict

| Item | Status |
|---|---|
| Constant-codegree-3 graphs | **Classified**: `K5` or `(45,12,3)` spectrum; no infinite family |
| Max-codegree-3 extremal deficit | **Proved**: `o(m^2)` defective pairs; `W=3|M_3|` |
| Completion bounds | **Proved and Lean-checked**, axioms standard |
| Cycle blow-up F-threshold | **Computed**; scalable F-free families have coefficient `-> 0` |
| 4-lemma Q=27 | **Intact**, 24/24, bounded-radius local certificate |
| General 4-common-neighbour lemma | **False**; transfer needs the exact core |
| Cross-outside | **Reduced exactly** to the subquadratic piece |
| High-W extraction (A) | **OPEN**; max-codegree-3 case reduced to near-constant-codegree stability, codegree>=4 case to the book/attachment interface |
| W-ext | **OPEN**; not claimed |
| Target | **Not claimed**; target stub untouched |

No full proof or refutation of the target is claimed.  The exact verified
frontier is the one displayed at the top: the dense-coefficient lemma is
proved; the constant-codegree and max-codegree-3 structure is now classified
and Lean-checked at the finite level; the remaining gaps are the
near-constant-codegree-3 stability, the bounded-radius local model existence
for the 4-lemma, and the subquadratic piece for the cross-outside estimate.

## 13. Commits and limitations

Commits on `worker/erdos713-hwext` (pushed to `origin`):

```text
9dca321cd6  Erdos713 H-ext: checker setup, Lean completion bounds, first high-W probes
bb1bfeb259  Erdos713 H-ext: constant-codegree classification, 4-lemma localization, B2 and interface constants
```

Limitations of this pass, recorded explicitly:

* The `(45,12,3)` graph is not ruled out; only its symmetric difference-set
  realizations in the two abelian groups of order 45 are.  It is a single
  finite case and cannot be an asymptotic counterexample.
* The `Q=27` single-full-column SAT test did not finish in the window; the
  column-confinement input is used only in the weak form `r_y = O(Q)`, which
  does not need the full `Q/3` cap.
* No counterexample to (A) was found.  The constant-codegree mechanism is
  dead; the remaining near-constant and codegree>=4 mechanisms are precisely
  the open stability/interface problems.
* The near-constant-codegree-3 stability and the bounded-radius local model
  existence are not proved; they are reductions, not closures.
* No W-ext or target claim is made anywhere in this worktree.
