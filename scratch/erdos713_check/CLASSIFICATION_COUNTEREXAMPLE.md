# Classification is false: the t-fold generalized hexagon

Status: checker result, 2026-12-07.  This refutes the book/ring/join
Classification and the Decomposition `e(B) = O(|B|)`.  It does **not** refute
the `sqrt(3)/2` upper limit or the target, because the family has coefficient
`-> 0` and `W = o(n^2)`.

## The family

Let `H(q)` be the split Cayley hexagon of order `q` (Tits), with incidence
graph `B_q`:

```
v = b = (q^6 - 1)/(q - 1) = q^5 + q^4 + q^3 + q^2 + q + 1,
every line has q+1 points,
every point is on q+1 lines,
B_q is bipartite and has girth 12.
```

For `4 <= t <= 9`, let `G_t(q)` be the **t-fold incidence graph**: keep the
points `P`, replace each line `L` by `t` distinct copies `(L,1),...,(L,t)`,
and join `p` to `(L,i)` iff `p` is on `L`.

Then:

```
n = v + t b = (1+t) v,
E = t b (q+1) = t v (q+1).
```

## Theorem: `G_t(q)` is `F`-free for `4 <= t <= 9`

`F` is connected and bipartite with parts of sizes 10 (points) and 12
(witnesses).  An embedding of `F` into the bipartite graph `G_t(q)` maps one
part into `P` and the other into the line copies.

### Primal orientation: 10 points -> `P`, 12 witnesses -> line copies

Each of the six triples of `F` must be collinear, so it lies on a unique
underlying line `Lambda_i`, `i = 1..6`.  The six triples are

```
T1=abp, T2=epq, T3=qcf, T4=bcr, T5=ers, T6=ast.
```

The equality pattern of the lines `Lambda_i` is a partition of `{1,...,6}`.
For each partition, form the quotient incidence graph on the 10 points and
the line classes.  A cycle of length `< 12` in this quotient is a cycle of
the same length in `B_q`, impossible.  Exhaustive enumeration of all 203
partitions (`classify_abstract.py`) gives:

> the only partition whose quotient has girth at least 12 is the
> all-one-line partition (all six `Lambda_i` equal).

In the all-one-line case, the 12 witnesses are 12 distinct copies of one
line, which requires `t >= 12`.  For `t <= 9` this is impossible.

### Dual orientation: 10 points -> line copies, 12 witnesses -> `P`

A triple of line copies needs two common point-neighbours.  In a partial
linear space two distinct lines share at most one point, so three line copies
have at least two common points only if all three are copies of the same
line.  An `F`-point lying in two triples is a single line-copy vertex, so the
two triples must use the same underlying line; the six triples form a
connected chain, hence all use one line.  The 10 `F`-points are then 10
distinct copies of that line, requiring `t >= 10`.  For `t <= 9` this is
impossible.

Therefore `G_t(q)` is `F`-free for `4 <= t <= 9`.

An explicit finite witness: the Tutte 12-cage is the incidence graph of
`H(2)`, with LCF notation

```
[17,27,-13,-59,-35,35,-11,13,-53,53,-27,21,57,11,-21,-57,59,-17]^7.
```

`classify_tutte12.py` verifies `n=126`, `e=189`, cubic bipartite, girth 12,
63 points + 63 lines, each line 3 points, no `F`-hexagon in the 1-fold graph,
and `n=315`, `e=756` for the 4-fold.  The `q -> infinity` family uses the
classical split Cayley hexagons `H(q)`.

## The high-codegree core is the whole graph

Two points on a common line have exactly `t` common neighbours (the `t` copies
of that line), so for `t >= 4` they are a codegree-`>=4` pair.  Every point is
in such a pair, and every line copy is a common neighbour of a point pair on
its line, so the high-codegree core `B` is the whole vertex set:

```
e(B) = E = t v (q+1),   |B| = n = (1+t) v,
e(B)/|B| = t(q+1)/(1+t)  ->  infinity.
```

Thus `Decomposition` (`e(B) = O(|B|)`) is false.  The graph is outside the
book/ring/join list: it is a union of books `K_{t, q+1}` whose **large** sides
(the point sets of lines) are glued in a linear space; the small sides (the
`t` copies) are disjoint.  The K9-fringe lemma and the `K_{10,12}` cross-book
cap do not apply, because the small side is `t <= 9`, not 9, and the shared
vertices are on the large side.  The F 2-cut does not split it (the graph is
2-connected), and the column-confinement/spectral identities are specific to
the `P_Q` coset host.

Tool-by-tool:

| tool | why it does not bite |
|---|---|
| F 2-cut `{a,s}` (17+3) | `G_t(q)` is 2-connected; no separating cut |
| K9 fringe matching | small side `t <= 9`, not 9 |
| complete bipartite classification | not complete bipartite |
| cross-book `K_{10,12}` cap | shared vertices are on the large sides; small sides disjoint |
| column confinement / spectral | no `P_Q` coset structure |

## Why the target is not refuted

```
E / n^{3/2}
  = t(q+1) / ((1+t)^{3/2} sqrt(v))
  ~ (t/(1+t)^{3/2}) q^{-3/2}  ->  0.
```

For `q >= 3`, the multiple-completion weight is

```
W = t b C(q+1,2)  ~  (t/2) q^7,     n^2 ~ (1+t)^2 q^10,
W/n^2 ~ (t/(2(1+t)^2)) q^{-3}  ->  0.
```

So the family satisfies `W = o(n^2)` and is far below `sqrt(3)/2`; it does not
threaten the upper limit, the cross-outside estimate, or the target.

## The correct remaining lemma

The false statement was `e(B) = O(|B|)` for every F-free high-codegree core.
The chain only needs the high-`W` alternative:

> **(B2)** Every `F`-free graph on `m` vertices with a pair of codegree at
> least 4 and `W = Omega(m^2)` satisfies `e = O(m)`.

Why this suffices: the charging inequality (A) plus Cauchy gives

```
e <= (sqrt(3)/2) m^{3/2} + O(sqrt(mW)).
```

If `W = o(m^2)`, the error is `o(m^{3/2})` and the `sqrt(3)/2` constant is
preserved.  If `W = Omega(m^2)`, B2 gives `e = O(m)`, which is stronger.  If
there is no codegree-`>=4` pair, the graph is `K_{2,4}`-free and the
Wang--Zhao Lemma 3.1 gives the same bound.  Hence B2 implies the subquadratic
piece for every `F`-free graph.

All known F-free families satisfy B2:

| family | W | e |
|---|---|---|
| `K_{9,M}` | `Theta(M^2)` | `O(m)` |
| ring `R_3(M)` | `Theta(M^2)` | `O(m)` |
| `K_9 v I_M` | `Theta(M^2)` | `O(m)` |
| 4-fold near-pencil | `Theta(m^2)` | `O(m)` |
| `K_9 v I_M` + `PG(2,q)` 3-sum | `Theta(m)` | `omega(m)` |
| 4-fold generalized hexagon | `o(m^2)` | `omega(m)`, `o(m^{3/2})` |
| 4-fold `PG(2,q)` | `Theta(m^2)` | `omega(m)` — but contains `F` |

The last row is the extremal high-W nonlinear design; it contains `F`
(verified for `q=3,5,7`, and the general hexagon construction works for every
projective plane of order `q >= 3`).  Nets (affine partial linear spaces with
several slopes) also contain the hexagon for every tested `q=5,7,11` and every
number of slopes `>= 2`.

The remaining structural task is exactly B2.  A plausible route is the
**linear-space dichotomy**: a high-W core is (close to) a linear space of
books, and every linear space with a line of size `>= 4` either contains the
`F`-hexagon or has `e = O(n)` (near-pencil / few-long-lines type).  The
computational tests support this dichotomy; it is not proved here.
