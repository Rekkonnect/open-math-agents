# B2 is false: separated high-W books dilute; overlapping books trigger the 4-lemma

Status: checker result, 2026-12-07, second B2 round.  The literal lemma

> **(B2)** Every F-free graph on `m` vertices with a codegree-`>=4` pair and
> `W = Omega(m^2)` has `e = O(m)`

is **false**, in two independent ways: a connected bridge construction and a
2-connected parity 2-sum.  Both are harmless for the target because the
high-`W` part is *separated* from the dense part and dilutes the coefficient.
The correct remaining statement is the extremal-`W` bound (W-ext), or the
interface dichotomy below.

## 1. Bridge scaling (connected counterexample)

Let `P_Q` be the Wang--Zhao coset host with `N = Q^2/3` vertices and
`e_PQ = Q(Q^2-3)/6 ~ (sqrt(3)/2) N^{3/2}`.  Let `K_{9,M}` be the book, and
join one vertex of `P_Q` to one vertex of the book by a single bridge:

```
G(Q, alpha) = P_Q  --bridge--  K_{9,M},   M = alpha N.
```

**`F` is 2-connected; the bridge is a cut edge.**  Every `F`-copy lies in a
2-connected block, hence entirely in `P_Q` or in `K_{9,M}`.  Both are
`F`-free, so `G` is `F`-free.  It is connected, has a codegree-`9` pair (two
`B`-side vertices of the book), and

```
m = N + M + 9 = (1+alpha) N + 9,
e = e_PQ + 9M + 1,
W >= 9 C(M,2) ~ (9/2) alpha^2 N^2.
```

For every fixed `alpha > 0`:

```
e/m^{3/2} -> (sqrt(3)/2) / (1+alpha)^{3/2},
W/m^2     -> (9/2) alpha^2 / (1+alpha)^2 > 0.
```

So `W = Theta(m^2)` and `e = omega(m)`, but `e != O(m)`: **B2 fails**.
As `alpha -> 0`, the coefficient approaches `sqrt(3)/2` while `W/m^2 -> 0`.
The family interpolates between the pure `P_Q` host (`alpha=0`, `W=0`) and a
heavily diluted book (`alpha` large, coefficient far below `sqrt(3)/2`).

Numerical table (`b2_bridge_scaling.py`):

```
    Q          N   alpha          M           m              e    coeff      gap   W/m^2
   27        243    1.00        243         495           5455   0.4953   0.3707  1.0800
   27        243    0.20         48         300           3700   0.7121   0.1540  0.1128
   27        243    0.10         24         276           3484   0.7598   0.1062  0.0326
   81       2187    0.10        218         2414          90496   0.7630   0.1030  0.0365
  243      19683    0.01        196        19888        2393128   0.8533   0.0128  0.0004
```

For `alpha = Theta(1)`, `W = Theta(m^2)`; at the extremal coefficient the
gap forces `alpha = o(1)`, hence `W = o(m^2)`.  This is exactly the dilution
that the final chain needs.

## 2. Parity 2-sum (2-connected counterexample to block-local B2)

`F` has exactly four 2-cuts (`F_2cuts.py`):

```
{a,s}      : components 17 + 3   (both points)
{c,q}      : components 17 + 3   (both points)
{w20,w21}  : components 1 + 19   (both witnesses)
{w50,w51}  : components 1 + 19   (both witnesses)
```

**Every 2-cut pair lies in one bipartition class of `F`.**

Let `G1` and `G2` be bipartite `F`-free graphs, and form a 2-sum along an
edge (the shared pair is in opposite parts in both).  The result is bipartite.
An `F`-copy crossing the shared pair would need a 2-cut pair of `F` in one
part, but the shared pair is in opposite parts; impossible.  An `F`-copy
lying entirely in a side is excluded by `F`-freeness.  Hence the 2-sum is
`F`-free.  It is 2-connected when both sides are.

Take

```
G1 = K_{9,M}  (high W, linear),
G2 = the 4-fold split Cayley hexagon H(q)  (F-free, bipartite, 2-connected,
     nonlinear, coefficient -> 0).
```

The 2-sum along an edge is 2-connected, bipartite, `F`-free, and

```
n ~ (5+c) q^5,   e ~ 4 q^6 + 9 c q^5   (M = c q^5),
W ~ (9/2) c^2 q^{10} = Theta(n^2),   e = omega(n),
e/n^{3/2} ~ 4/(5+c)^{3/2} q^{-3/2} -> 0.
```

So even the block-local form

> every 2-connected F-free high-W graph has `e = O(m)`

is false.  The coefficient is 0, so the family is harmless for the target.

Explicit small verification (`b2_parity_2sum.py`): the same parity 2-sum with
the 4-fold doily `GQ(2,2)` and `K_{9,12}` has

```
n=94, e=287, biconnected=True, bipartite=True, coefficient=0.3149,
SAT F=False in 59.6 s.
```

The 4-fold Tutte 12-cage (H(2)) is also verified `n=315, e=756,
biconnected=True, bipartite=True`.

A denser variant uses a bipartite subgraph of `P_Q` instead of the hexagon.
A subgraph of `P_Q` is F-free (monotonicity), and a bipartition keeps it
bipartite; the parity 2-sum with `K_{9,12}` is 2-connected, bipartite,
F-free, and reaches coefficient about 0.53 at `Q=9`:

```
P_9 bipartite subgraph: n=27 e=59 coeff=0.4205
2-sum with K_{9,12}:    n=46 e=166 biconnected=True bipartite=True
                        coeff=0.5321 W/n^2=0.2807
SAT F=False in 22.7 s.
```

For `Q -> infinity` with a constant cut fraction and `M = c Q^2`, this gives
a 2-connected high-W F-free family with coefficient
`(cut fraction) * (sqrt(3)/2)/(1+c)^{3/2}`, still below `sqrt(3)/2`, and
`W = Theta(n^2)`.  The maximum cut fraction of `P_Q` was about 0.59 at
`Q=27` in the local-search test, so the coefficient is bounded well below
`sqrt(3)/2`; the extremal 0.866 host remains the non-bipartite `P_Q` itself.

The B-B gluing (shared pair on the B-side of the book) at `Q=9, M=12` is
also 2-connected and F-free:

```
n=46 e=225 coeff=0.7212 gap=0.1448 W/n^2=0.2807
W/(gap^2 n^2)=13.38, SAT F=False in 1280 s.
```

This is the highest 2-connected high-W F-free coefficient found (~0.72),
and it already exceeds the proposed `C=10` for B2-quant.  A Q=27 B-B test
found `F=True` in 109.6 s, so the B-B family terminates at Q=27 like A-A;
the Q9 case is a finite exception, not an asymptotic W-ext counterexample.

**B2-quant constant caveat.**  The Q9 B-B ratio 13.38, the Q9 A-A ratio
13.38, and the finite `K_{9,M}` crossing (gap 0 with `W/m^2=3.57` at
`M~77.75`) show that a uniform all-`m` constant `C=10` is false.  The
asymptotic ratio is about 6 for `K_{9,M}` and 8/3 for the bridge; an
asymptotic B2-quant with `m>=m0` and `C` around 10-15 remains plausible, but
the finite exceptions must be absorbed by the `o(m^2)` term or an `m>=m0`
restriction.

## 3. Why the target is not refuted

The bridge family has `e/m^{3/2} -> (sqrt(3)/2)/(1+alpha)^{3/2}` and
`W/m^2 -> (9/2)alpha^2/(1+alpha)^2`.  For any fixed `alpha>0` the coefficient
is below `sqrt(3)/2` by a constant gap.  At the extremal coefficient
`e >= (sqrt(3)/2 - o(1)) m^{3/2}`, necessarily `alpha = o(1)`, hence
`W = o(m^2)`.  The parity 2-sum has coefficient `-> 0`.  Neither family
exceeds `sqrt(3)/2` or creates a nonconvergent sequence of coefficients.

The two ways of combining a high-`W` book with a dense `P_Q` core are:

| combination | F-free? | coefficient | W |
|---|---|---|---|
| separated (bridge / disjoint / 2-sum) | yes | diluted by the extra vertices | `Theta(M^2)` but `M` is a fraction of `n` |
| overlapping (book shares `>=4` core neighbours) | **no** — the 4-lemma gives `F` | — | — |
| separated with `M = o(N)` (extremal) | yes | `sqrt(3)/2 - o(1)` | `o(n^2)` |
| overlapping with `M = Theta(N)` | **F** (4-lemma) | — | — |

This is the real interface dichotomy.  B2 failed because it ignored the
dilution in the separated case; the overlapping case is exactly what the
4-lemma (Q=27 certificate 24/24, hand construction for Q >= 81) rules out.

## 4. Corrected remaining statements

> **(W-ext)** If `G` is `F`-free on `m` vertices with
> `e >= (sqrt(3)/2 - o(1)) m^{3/2}`, then `W = o(m^2)`.

This is the statement the final chain needs.  The bridge family shows it is
sharp: the gap and `W` trade off quadratically,
`W/m^2 ~ (8/3) gap^2` for small `alpha`, so `gap = o(1)` gives `W = o(m^2)`.

A quantitative version, consistent with all known examples:

> **(B2-quant)** There is an absolute constant `C` such that every `F`-free
> graph on `m` vertices with a codegree-`>=4` pair satisfies
> `W <= C (sqrt(3)/2 - e/m^{3/2})^2 m^2 + o(m^2)`.

The bridge family has ratio `W/(gap^2 m^2) -> 8/3` as `alpha -> 0`; the
`K_{9,M}` book has asymptotic ratio about `6`, and the bridge at `alpha=1`
about `7.9`, so an asymptotic constant `C` around 10 is plausible.  **A
uniform all-`m` constant is false:** `K_{9,M}` crosses the `sqrt(3)/2`
coefficient at `M ~ 77.754`, where the gap is 0 while `W/m^2 ~ 3.568`, so the
ratio diverges at that finite size.  The quantitative statement must be
asymptotic (`m >= m0`) or include an `o(m^2)` term that absorbs the finite
crossing.  B2-quant in that asymptotic form would imply W-ext, and hence the
subquadratic piece and the arithmetic-stability chain, without the false B2.

The exact remaining structural work is the **overlapping interface**: a
high-`W` structure sharing `>=4` common neighbours (or three non-collinear
common neighbours) with a dense `P_Q`-like core contains `F` by the 4-lemma /
column confinement.  This is the lead's exact-core interface lemma of
§3.12/§3.16, and it is the correct target, not B2.

## 5. Reproduction

```
python scratch\erdos713_check\F_2cuts.py              # four 2-cuts, all one-part
python scratch\erdos713_check\b2_bridge_scaling.py    # bridge table
python scratch\erdos713_check\b2_parity_2sum.py small # n=94 F-free SAT check
python scratch\erdos713_check\b2_stress.py global     # bridge/union stats
```

No `W=o(n^2)` or target claim is made.
