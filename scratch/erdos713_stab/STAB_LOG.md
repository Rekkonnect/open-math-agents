# Erdos 713 (i) — STAB checker pass (`worker/erdos713-stab`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-stab`
Branch: `worker/erdos713-stab`
Date: 2026-12-07
Role: checker teammate (lead @mkahugu). No release, no submission, no change to
the lead's files. Starts from `scratch/erdos713_hwext/HWEXT_LOG.md`,
`scratch/erdos713_fdense/FDENSITY_LOG.md`,
`scratch/erdos713_wcheck/WCHECK_LOG.md`, and
`scratch/erdos713_check/RESEARCH_LOG.md`.

**Headline.**  This pass attacks the two remaining W-ext sub-targets of the
HWEXT pass: (A) near-constant-codegree-3 stability and (B) the 4-lemma
exact-core transfer.  The main finding is **negative for both as independent
gaps**:

1. **The exact constant-codegree-3 case is completely closed in the F-free
   setting.**  The constant-codegree-3 graphs are `K5` and the 78 strongly
   regular `(45,12,3,3)` graphs (Coolsaet–Degraer–Spence classification).  I
   SAT-checked all 78 graphs: **all of them contain F**.  Hence the F-free
   constant-codegree-3 graphs are exactly `K5`.  The HWEXT statement "the
   `(45,12,3)` case is not fully excluded" is superseded: it is excluded, and
   there are 78 graphs, not one.
2. **The literal "stability to a constant-codegree-3 graph" is false.**  The
   coset host `P_Q` is near-constant-codegree-3 (`o(n^2)` defective pairs),
   F-free, and has `W=0`, but it has **no** induced subgraph of size `ω(n)`
   that is constant-codegree-3: every column contributes a codegree-0 pair, so
   such a subgraph has at most `Q=o(n)` vertices.  The correct structural
   extraction is the partial Steiner triple system / group model of Wang–Zhao
   Lemma 3.2, not closeness to a constant-codegree-3 graph.
3. **(A) is already Wang–Zhao Lemma 3.2.**  In the max-codegree-3 case the
   paper's Lemma 3.2 explicitly proves "only `o(m^2)` ordered pairs have more
   than one completion".  That is exactly `W=o(m^2)`.  So the max-codegree-3
   case of W-ext is a literature theorem; it is not an independent open gap.
   The finite `(45,12,3)` graphs have `W=Θ(m^2)`, but all contain F, so
   F-freeness is essential and the paper's conclusion survives.
4. **(B) localization is vacuous.**  `P_27` has diameter **3**.  For the 24
   certificate 4-sets the distance histogram is `{0:4, 1:107, 2:130, 3:2}`:
   the radius-2 ball has 241 of 243 vertices and the radius-3 ball is the whole
   core.  "All 20 core vertices lie at distance ≤3 from `T`" is therefore
   vacuous; the 4-lemma certificate is a global 243-vertex certificate, not a
   bounded-radius local one.
5. **The general local model is false.**  The `K_{2,4}` 3-sum with `PG(2,q)`
   is F-free at `q=3,5,7`, has a codegree-4 pair, and its radius-3 ball around
   the 4-set is the whole host.  The `P_9 + K_{2,4}` 2-sum is F-free at `n=31`,
   coefficient 0.724, and its radius-3 ball is again the whole host.  So 4
   common neighbours plus F-freeness do not force any local `P_27` model.
6. **The exact-core transfer is a tautology or circular.**  If the host
   contains a full `P_27` core, the 4-lemma is the certified finite statement
   about `P_27`; if it does not, the PG/P_9 hosts show 4 common neighbours do
   not force the model.  Getting a `P_27`-like core from extremality is
   arithmetic stability (Proposition 5.2), which is downstream of `W=o(n^2)`.
   So (B) cannot be used to prove W-ext.
7. **Finite probes.**  Greedy F-hitting in the 78 `(45,12,3,3)` graphs finds
   F-free induced subgraphs up to `n=35`, `e=168`, coefficient **0.8113**
   (below `√3/2=0.8660`), with `W=180`.  No finite max-codegree-3 F-free graph
   above the threshold was found.  This is evidence, not proof.
8. **Prior certificates intact.**  Q=27 4-lemma 24/24 mappings verified;
   `P_27` statistics `W=0`; the dense-coefficient lemma and the charging
   inequality are unchanged.

The exact frontier after this pass:

```text
W-ext  <=  (max-codegree-3 case: PROVED by Wang-Zhao Lemma 3.2;
            W = o(m^2), not an independent gap)
         + (codegree >= 4, high-W case: OPEN; this is the real remaining gap)
         + (cross-outside/interface: OPEN; exactly the subquadratic piece).
```

(A) is removed from the frontier.  (B) is removed as a viable reduction: it is
either the exact-core assumption itself or false in general.  No W-ext or
target claim is made.

## 1. Definitions and inputs

`W-ext` is the statement of `WCHECK_LOG`/`FDENSITY_LOG`:

```text
(W-ext)  If G is F-free on m vertices and e(G) >= (sqrt(3)/2 - o(1)) m^{3/2},
         then W(G) = o(m^2),
```

where `W(G) = sum_{p in M} c(p)`, `c(p)` is the codegree of the pair `p`, and
`M` is the set of pairs with at least two completions.  A completion of `p` is
a third vertex adjacent to at least two common neighbours of `p`.

`F` is the 22-vertex Wang–Zhao graph: ten points
`a,b,c,e,p,q,r,s,f,t`, six triples

```text
abp, epq, qcf, bcr, ers, ast,
```

and two private witnesses on each triple; 36 edges, bipartite, 2-connected.
The paper is Wang–Zhao, `hexagon:2612.00389v1`
(<https://hexagonmath.org/pdf/2612.00389v1>); its Lemma 3.2 and Proposition
5.2 are the source of the max-codegree-3 conclusion used below.

All computations in this pass are in `scratch/erdos713_stab/`.  The prior
checker files under `scratch/erdos713_check/` and the lead's
`scratch/erdos713_hwext/` files are read-only inputs; nothing there was
modified.

## 2. (A1) The exact constant-codegree-3 case is closed: K5 only

### 2.1 The classification input

HWEXT Theorem 3.1 (paper-level) shows that a finite simple graph in which
every pair of distinct vertices has exactly three common neighbours is either
`K5` or 12-regular on 45 vertices with spectrum `12, 3^20, (-3)^24`.  A graph
with the latter parameters is a strongly regular `(45,12,3,3)` graph, i.e. a
symmetric `2-(45,12,3)` design with a fixed-point-free polarity.  The
classification of Coolsaet–Degraer–Spence (Electron. J. Combin. 13 (2006),
#R32) shows there are exactly **78** such graphs up to isomorphism.  Spence's
page <https://www.maths.gla.ac.uk/~es/SRGs/45-12-3-3> lists all 78 adjacency
matrices; `srg45.py` parses them.

The HWEXT log said "the `(45,12,3)` case is a single finite graph at most" and
"no symmetric `(45,12,3)` difference set exists in `Z_45` or `Z_3^2 x Z_5`".
The group-difference-set search is correct for those two abelian groups but
does not exhaust the case: the 78 graphs exist, and the abelian
difference-set search is only a small subfamily.  The finite case is a
78-element family, and it is now fully checked.

### 2.2 Verification and F-search

`srg45.py` verifies for each of the 78 matrices:

* symmetric, zero diagonal, 12-regular;
* every pair of distinct vertices has exactly three common neighbours;
* the spectrum is `12, 3^20, (-3)^24` (checked independently with
  `numpy.linalg.eigvalsh` for all 78);
* a SAT search for `F` as a (not necessarily induced) subgraph.

The SAT encoding uses variables `x[v][h]` (F vertex `v` maps to host vertex
`h`), exactly-one per F vertex, injectivity per host vertex, and forbids every
F edge on a non-edge of the host.  Every found mapping is checked injectively
and edge by edge (`verify_mapping`).

### 2.3 Result

```text
graphs parsed: 78
all 78: codegree distribution {3: 990}; spectrum 12, 3^20, (-3)^24
all 78: F = YES
W range: 810 (graphs 4, 8) ... 2646 (graph 77)
completion profiles: only 1-completion and 3-completion pairs occur
```

Every 45-vertex graph is above the extremal coefficient:
`e/n^{3/2} = 270/45^{3/2} = 0.8944 > sqrt(3)/2 = 0.8660`.  So each of them is
a *finite* example of a constant-codegree-3 graph above the threshold with
`W=Θ(n^2)`.  All contain F, so none is a finite counterexample to the upper
bound.  The SAT witnesses are in `srg45.out` (one verified mapping per graph).

**Theorem 2.1 (F-free constant-codegree-3 classification).**  Let `G` be a
finite simple graph in which every pair of distinct vertices has exactly three
common neighbours.  If `G` is F-free, then `G = K5`.

*Proof.*  HWEXT Theorem 3.1 gives `K5` or an srg(45,12,3,3).  The latter are
the 78 graphs of Coolsaet–Degraer–Spence; §2.2 gives an explicit F copy in
each.  `K5` is F-free because `|V(K5)|=5<22`.  ∎

This closes the finite `(45,12,3)` case completely.  The constant-codegree-3
mechanism is dead as a W-ext counterexample: the only F-free member is `K5`,
of bounded size.

## 3. (A2) The literal stability statement is false: P_Q

`P_Q` is the Wang–Zhao coset host: `V = F_Q x (F_Q/F_3)`,
`(X,[Y]) ~ (A,[B])` iff `[Y+B] = [A X]`, loops deleted.  The facts used are
from Wang–Zhao Proposition 2.1:

* two distinct vertices in the same column (same first coordinate `X`) have
  **no** common neighbour, hence codegree 0;
* two vertices in different columns have exactly **three** common neighbours.

`stability_counterexample.py` verifies these with exact `F_Q` arithmetic for
`Q=9,27`:

```text
Q=9 : n=27  e=117  codegrees {0:27, 3:324}
      completions {0:27, 1:324}  |M|=0  W=0
      same-column defect fraction = 27/351 = 0.076923 = (Q-3)/(Q^2-3)
Q=27: n=243 e=3267 codegrees {0:972, 3:28431}
      completions {0:972, 1:28431} |M|=0  W=0
      same-column defect fraction = 972/29403 = 0.033058
```

The defect fraction is `(Q-3)/(Q^2-3) -> 0`, so `P_Q` is
near-constant-codegree-3.  It is F-free for every `Q=3^j` (Wang–Zhao Prop.
2.1; independently proved in the prior `RESEARCH_LOG` §2.2), and `W=0` (unique
completion `z=-x-y`).

**Theorem 3.1 (no structural stability).**  Every induced subgraph of `P_Q`
that is constant-codegree-3 has at most `Q` vertices.  Since `Q/n = 3/Q -> 0`,
`P_Q` has no constant-codegree-3 induced subgraph of size `ω(n)`.

*Proof.*  If a subset `S` contains two vertices in the same column, that pair
has codegree 0 in `P_Q`, hence codegree 0 in `G[S]`.  A constant-codegree-3
graph has no such pair, so `S` has at most one vertex per column; there are
`Q` columns.  ∎

The same argument applies to (not necessarily induced) subgraphs: deleting
edges cannot increase a codegree, so a constant-codegree-3 subgraph still
cannot contain a same-column pair.

**Consequence.**  The HWEXT formulation "prove stability to a
constant-codegree-3 graph (or an equivalent structural extraction)" cannot be
proved in the first form.  `P_Q` is the counterexample: it is
near-constant-codegree-3 at the extremal coefficient, F-free, `W=0`, but not
close to any constant-codegree-3 graph on a large subset.  The only viable
form is the paper's partial Steiner triple system / group extraction
(§4).

## 4. (A3) The max-codegree-3 case is Wang–Zhao Lemma 3.2

The paper's Lemma 3.2 is stated for a `K_{2,4}`-free graph (max codegree ≤3)
which also contains no `F`, in the setting of Lemma 3.1 (a sequence
approaching the upper coefficient).  Its conclusion includes:

> There is a partial Steiner triple system on `S` whose completions `(x,y)` is
> defined on all but `o(m^2)` ordered pairs. ... For all but `o(m)` choices of
> `e in S`, the rows `(e,·)` have `o(m)` missing entries and
> `u o v = s(e,s(u,v))` is a symmetric partial operation with injective rows.

The key step in the proof is explicit (quoted from the paper):

> Condition on the generators and all choices except the slot for `f`.  If
> the other expressions are defined and `|T(q,c)| >= 2`, some output different
> from `t` has probability at least `1/3`.  It follows that the probability
> that `q` is defined and `|T(q,c)| >= 2` is `o(1)`. ... As `c` is independent
> of `q`, only `o(m^2)` ordered pairs have more than one completion.

Then the paper defines the triples as all three-point sets with three common
neighbours, proves they form a partial Steiner triple system, and shows the
partial operation is defined on all but `o(m^2)` pairs.

**Corollary 4.1 (max-codegree-3 W-ext).**  If `G` is F-free, every pair has at
most three common neighbours, and `e(G) >= (sqrt(3)/2-o(1)) m^{3/2}`, then
`W(G) = o(m^2)`.

*Proof.*  Such a `G` is `K_{2,4}`-free and F-free, so Lemma 3.2 applies.  The
set `M` of pairs with at least two completions is the set of ordered pairs
with more than one completion, hence `|M| = o(m^2)`.  Every pair has codegree
at most 3, so `W = sum_{p in M} c(p) <= 3|M| = o(m^2)`.  ∎

The direction is a literature reduction, not a new proof: the paper's proof is
the source of Corollary 4.1.  The finite verification in this pass checks the
finite structural facts behind the key step:

* a completion of a codegree-3 pair that sees all three common neighbours is
  the unique completion (the paper's weight-1 case);
* if there are two completions, every completion sees exactly two common
  neighbours (all weights `1/3`, so an alternative output has probability at
  least `1/3`);
* two distinct completions cannot see the same pair of common neighbours.

These are formalized in `Stab.lean` (§8).  The finite `(45,12,3)` graphs have
`W=Θ(m^2)`, but they all contain F, so the F-freeness hypothesis in Lemma 3.2
is essential and the paper's conclusion is consistent.

**What this does to (A).**  (A) is not an independent gap.  The HWEXT
"near-constant-codegree-3 stability" is weaker than what Lemma 3.2 already
proves.  The correct statement to record is:

```text
(A, corrected)  max codegree <= 3 + F-free + extremal coefficient
                => W = o(m^2)          (Wang-Zhao Lemma 3.2).
```

No new proof of W-ext is obtained; the open case is codegree ≥4.

## 5. (A4) K5 gadgets: infinite max-codegree-3 F-free families with W=Θ(n)

The exact classification leaves `K5` as the only F-free constant-codegree-3
graph.  `K5` can be used as a block gadget without creating F:

* **Windmill** `W_t`: `t` copies of `K5` sharing one common vertex.
  Every pair has at most 3 common neighbours (pairs in different blades share
  only the centre; centre–blade pairs share the other 3 blade vertices), and
  each centre–blade pair has 3 completions.  `n=4t+1`, `e=10t`,
  `W=30t`.
* **Disjoint union** of `t` copies of `K5`: `n=5t`, `e=10t`, `W=30t`.
* **`P_Q` plus one `K5` sharing one vertex**: max codegree 3, `W=30`,
  coefficient close to `sqrt(3)/2`.

`gadgets.py` verifies for `t=1..8` that the windmill has max codegree 3 and
contains no F; the disjoint unions are F-free for `t=1..5`; the `P_9 + K5`
shared-vertex graph is F-free (`n=31`, `e=127`, coefficient 0.7358, `W=30`).

The infinite F-freeness has a hand proof: `F` is 2-connected, so any `F` copy
lies in a single block; the blocks of the windmill/disjoint union are `K5`, of
size 5 < 22, so no block contains F.  (The 2-connectedness of F is in the
prior logs; the block argument is standard.)  These families have
`W=Θ(n)=o(n^2)` and coefficient `-> 0` (windmill) or `O(1/n)` (disjoint), so
they are harmless for W-ext.  They show that 3-completion gadgets alone are
not an F obstruction; only a large 2-connected block can carry `W=Θ(n^2)`.

## 6. (A5) Finite F-free induced-subgraph probe

The 45-vertex graphs are F-containing, but induced subgraphs can be F-free.
I searched for dense F-free induced subgraphs, which are finite
max-codegree-3 F-free graphs.

`greedy45.py` starts from a full 45-vertex graph, finds an F copy, deletes a
vertex of it, and repeats until F-free (random / low-degree / high-degree
deletion modes).  `hill45.py` then tries single additions and add-then-repair
swaps around the best set.

Best results:

```text
graph 4, S = [8,12,13,...,44]: n=34, e=160, coeff=0.8071, W=120, F-free
graph 4, S + {1}:             n=35, e=168, coeff=0.8113, W=180, F-free
graph 20, random:             n=32, e=133, coeff=0.7347, W=324, F-free
graph 47, lowdeg:             n=30, e=126, coeff=0.7668, W=318, F-free
```

At `n=35`, coefficient `0.8660` would need `e >= 0.8660*35^{3/2} = 179.3`,
i.e. 180 edges; the best F-free set has 168.  Adding any of the deleted
vertices that raise the edge count (`5,6,7,9,10,11`) creates F immediately.
The search found **no** finite max-codegree-3 F-free graph above the
threshold.  This is consistent with W-ext and with Theorem 2.1; it is not a
proof.

## 7. (B1) The 4-lemma certificates and the vacuous radius bound

The Q=27 4-lemma certificate is intact.  `analyze_4lemma.py` and
`verify_q27_4lemma_sat.py` reproduce:

```text
outside-vertex roles: {w50,w51: 21, w00,w01: 3}
core vertices used per certificate: 20
max distance from T over used core vertices: 2 or 3
mean distance: 1.39375
verify_q27_4lemma_sat.py -> verified mappings 24 / 24
```

The HWEXT log concluded that this is a "bounded-radius local certificate".
It is not, in any meaningful sense.  `local_radius.py` computes:

```text
P_27: N=243 diameter=3
ball around one vertex: {0:1, 1:26, 2:208, 3:8}
24 certificate 4-sets T: distance histogram {0:4, 1:107, 2:130, 3:2}
   (all 24 have the same histogram, by translation symmetry)
```

So the radius-2 ball already has **241 of 243** vertices, and the radius-3
ball is the **whole core**.  "All 20 core vertices lie at distance ≤3 from
`T`" is vacuous: every vertex does.  The certificate uses 20 of 243 core
vertices spread over the whole core (mean distance 1.39, max 3 = diameter).
There is no small local model in `P_27`; the 4-lemma is a global finite
certificate.

This removes the claimed localization reduction.  The exact-core transfer is
not reduced to a bounded-radius local statement.

## 8. (B2) The general local model is false

The general statement "two vertices with four common neighbours force F"
is false (prior log: the `K_{2,4}` 3-sum with `PG(2,q)`).  This pass makes the
failure quantitative at the level of the local ball.

`fourlemma_hosts.py` builds:

* **PG3SUM(q):** the `K_{2,4}` 3-sum with the incidence graph of `PG(2,q)`;
  the `K_{2,4}` pair `x,y` has the four common neighbours `T`, three of which
  are identified with PG points.
* **`P_Q + K_{2,4}` 2-sum:** identify two vertices of a `K_{2,4}` 4-side with
  two vertices of `P_Q`; `x,y` again have four common neighbours
  `T = {u,v,c,d}`.

Results:

```text
PG3SUM(q=3): n=29  e=60   coeff=0.3842  F=NO (0.02s)
             ball3 size=29  (whole host)  F_in_ball=NO
PG3SUM(q=5): n=65  e=194  coeff=0.3702  F=NO (0.19s)
             ball3 size=65  (whole host)  F_in_ball=NO
PG3SUM(q=7): n=117 e=464  coeff=0.3666  F=NO (1.10s)
             ball3 size=117 (whole host)  F_in_ball=NO
P9+K24 2-sum: n=31  e=125 coeff=0.7242  F=NO (86.6s)
             ball3 size=31  (whole host)  F_in_ball=NO
P27+K24 2-sum: n=247 e=3275 coeff=0.8437 F=not re-run (prior log: YES)
             ball3 size=247 (whole host)
```

The PG3SUM hosts have a codegree-4 pair, are F-free, and the radius-3 ball
around the 4-set is the entire host.  Since the host is F-free, the ball
cannot contain the P_27 4-lemma model (which does contain F).  The
`P_9+K_{2,4}` host is a denser (coefficient 0.724) counterexample of the same
kind.  The `P_27+K_{2,4}` host is at 0.844 and does contain F (prior log:
`pq_k24_27.py`, SAT YES 16–43 s), so the transition to F happens between the
Q=9 and Q=27 attachments; it is a density/size threshold, not a local
property of the 4-set.

**Conclusion.**  The bounded-radius local model existence is false as a
general statement.  Any extremal version must use the extremal edge count
globally; it is not a finite local lemma.  This is the reason (B) cannot be a
reduction of W-ext.

## 9. (B3) The exact-core transfer is a tautology or circular

The 4-lemma is a true finite statement about the exact coset core:

```text
(4-lemma, Q=27)  If a host contains a full P_27 core and two outside vertices
                 share 4 or 5 core neighbours, then the host contains F.
```

It is certified for Q=27 (24/24 SAT mappings) and sketched for Q≥81.  The
"transfer" problem is to get from an arbitrary extremal F-free host to such a
core.  The logical situation is:

* If the host contains a full `P_27` core, the 4-lemma is the certified
  statement about `P_27`; no transfer is needed.
* If it does not, the PG3SUM and `P_9+K_{2,4}` hosts show that 4 common
  neighbours plus F-freeness do not force any `P_27`-like local model.
* To prove that an extremal F-free host contains a `P_27`-like core is
  arithmetic stability (Wang–Zhao Proposition 5.2: `m ~ 3^{2j-1}` and coset
  neighbourhoods).  That proposition is downstream of `W=o(n^2)`, which is
  what W-ext is trying to prove.  Using it to prove W-ext is circular.

So (B) is not a reduction: the exact-core version is the assumption itself,
and the general version is false.  The only non-circular route is a direct
proof of W-ext in the codegree-≥4 case.

## 10. Lean

`scratch/erdos713_stab/Stab.lean` compiles with Lean 4.33.1 in the pinned
`formal-conjectures` environment, no `sorry`, no `native_decide`:

```text
mem_common
mem_completions
mem_common_inter_neighbor
completion_full_unique
completion_card_two_of_two
completion_pair_injective
```

Meanings:

* `completion_full_unique`: under max codegree 3, if a completion of a
  codegree-3 pair sees all three common neighbours, it is the unique
  completion.  This is the paper's weight-1 case.
* `completion_card_two_of_two`: if a codegree-3 pair has two distinct
  completions, every completion sees exactly two common neighbours.  This is
  the paper's "alternative output has probability at least 1/3" finite fact.
* `completion_pair_injective`: two distinct completions cannot see the same
  pair of common neighbours; completions inject into the three 2-subsets of
  the common neighbourhood.

Axiom check for all three:

```text
[propext, Classical.choice, Quot.sound]
```

Compile command:

```powershell
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-stab\scratch\erdos713_stab\Stab.lean"
```

The target file `proofs/Erdos713.erdos_713.parts.i.lean` remains the untouched
`sorry` stub; no target proof is claimed.

## 11. Prior certificates re-checked

```text
srg45.py: 78/78 graphs srg(45,12,3,3), spectrum 12,3^20,(-3)^24, all F=YES
stability_counterexample.py: Q=9/27 codegrees {0,3}, W=0, defect ~1/Q
analyze_4lemma.py: roles {w50,w51:21, w00,w01:3}, 20 core vertices, max dist 3
verify_q27_4lemma_sat.py: 24/24 verified
local_radius.py: P_27 diameter 3, radius-3 ball = whole core
gadgets.py: windmill t=1..8 F-free, max codegree 3, W=30t
greedy45.py / hill45.py: best F-free induced subgraph coeff 0.8113
fourlemma_hosts.py: PG3SUM q=3,5,7 F-free; P9+K24 F-free; ball3 = whole host
```

The dense-coefficient long-line lemma, the charging inequality, the Q=27
orbit hash `98b7149bbc3f8f33377e9d11f7a476f8a1ca74d353143cd0c48c646e3ea1993f`,
and the P_Q `W=0` proof are unchanged.

## 12. Mechanism ledger

| # | Mechanism | Outcome |
|---|---|---|
| 1 | Exact constant-codegree-3 classification | **Closed**: 78 srg(45,12,3,3) graphs, all contain F; F-free constant-codegree-3 = K5 |
| 2 | Literal stability to constant codegree 3 | **False**: P_Q is near-constant, F-free, W=0, but no constant-codegree-3 induced subgraph on `ω(n)` vertices |
| 3 | Max-codegree-3 W=o(m²) | **Proved in the literature**: Wang–Zhao Lemma 3.2, explicit "only o(m²) pairs have >1 completion" step |
| 4 | Completion structure / weights | **Lean-checked**: full completion unique; two completions force weight 1/3; completions inject into witness pairs |
| 5 | Finite (45,12,3) case | **Computed**: 78/78 contain F; W range 810–2646; coefficient 0.8944 |
| 6 | K5 gadgets (windmill, disjoint, P_Q+K5) | **Computed**: infinite max-codegree-3 F-free families, W=Θ(n), coefficient →0 |
| 7 | Finite F-free induced-subgraph probe | **Computed**: best F-free induced subgraph n=35, e=168, coeff 0.8113, below 0.866; no finite counterexample |
| 8 | 4-lemma certificate re-check | **Intact**: 24/24, 20 core vertices, mean distance 1.39 |
| 9 | Bounded-radius localization | **Vacuous**: P_27 diameter 3; radius-2 ball 241/243, radius-3 ball = whole core |
| 10 | General local model | **False**: PG3SUM q=3,5,7 and P9+K24 are F-free with a codegree-4 pair; ball3 = whole host |
| 11 | Exact-core transfer | **Tautology or circular**: P_27 core assumption is the statement; extremal transfer is arithmetic stability (Prop 5.2), downstream of W-ext |
| 12 | Prior certificates / no target claim | **Intact**: Q=27 24/24, P_Q W=0, dense-coefficient lemma, charging |

## 13. Verdict and exact frontier

| Item | Status |
|---|---|
| F-free constant-codegree-3 graphs | **Classified**: exactly K5; all 78 srg(45,12,3,3) contain F |
| Literal stability to constant codegree 3 | **False**: P_Q |
| Max-codegree-3 W-ext | **Proved in Wang–Zhao Lemma 3.2**; not an independent gap |
| (A) near-constant-codegree-3 stability | **Removed from the frontier**: subsumed by Lemma 3.2; the literal stability form is false |
| 4-lemma Q=27 | **Intact**: 24/24, but the certificate is global, not bounded-radius local |
| General 4-common-neighbour lemma | **False**: PG3SUM and P9+K24 |
| (B) exact-core transfer | **Not a reduction**: tautological with the P_27 assumption, or circular via arithmetic stability |
| Codegree-≥4 high-W W-ext | **OPEN**: the real remaining gap |
| Cross-outside / subquadratic piece | **OPEN**, unchanged; exactly the subquadratic piece |
| W-ext | **OPEN**; not claimed |
| Target | **Not claimed**; target stub untouched |

The exact verified frontier is:

```text
W-ext  <=  (max-codegree-3: PROVED, Wang-Zhao Lemma 3.2)
         + (codegree >= 4 and W = Theta(m^2): OPEN)
         + (cross-outside/interface: OPEN, exactly the subquadratic piece).
```

(A) and (B) are not independent gaps.  The next productive target is the
codegree-≥4 high-W case: a pair of codegree at least 4 in an F-free graph at
the extremal coefficient, with `W=Θ(m²)`.  All known such structures either
contain F, are linear (`K_{9,M}`, rings, `K_9 ∨ I_M`), or dilute
(`PG`/hexagon/design cores).  A proof must show that a high-W codegree-≥4
structure is either separated (dilute) or overlapping with the dense
`K_{2,4}`-free part (which creates F).  This is exactly the prior
book/attachment interface; this pass does not close it.

## 14. Reproduction

```powershell
python scratch\erdos713_stab\srg45.py
python scratch\erdos713_stab\stability_counterexample.py
python scratch\erdos713_stab\gadgets.py
python scratch\erdos713_stab\local_radius.py
python scratch\erdos713_stab\fourlemma_hosts.py
python scratch\erdos713_stab\greedy45.py 2
python scratch\erdos713_stab\hill45.py
python scratch\erdos713_hwext\analyze_4lemma.py
python scratch\erdos713_check\verify_q27_4lemma_sat.py
cmd /c ".oma\lean.cmd C:\Users\kalfa\source\repos\.worktrees\erdos713-stab\scratch\erdos713_stab\Stab.lean"
```

The 78 srg adjacency matrices are in
`scratch/erdos713_stab/srg45_raw.html` (downloaded from Spence's page), so the
check is reproducible without network access.

## 15. Commits and limitations

Limitations recorded explicitly:

* The 78-graph F-check is a SAT computation over the published classification;
  it is not Lean-checked.  The classification itself (Coolsaet–Degraer–Spence)
  is a cited computational result.  The conclusion "F-free constant-codegree-3
  = K5" is therefore paper-level + computational, not a kernel theorem.
* Wang–Zhao Lemma 3.2 is a preprint theorem; this pass verifies its finite
  structural content and the reduction, not the full sampling proof.
* The PG3SUM/P9+K24 hosts are F-free but not extremal, so they refute the
  *general* local model, not the extremal version.  The extremal version
  remains open and is exactly the codegree-≥4 W-ext gap.
* The finite F-free induced-subgraph probe found coefficient 0.8113, below
  the threshold; it is evidence, not a proof that no finite counterexample
  exists.
* No W-ext or target claim is made anywhere in this worktree.

Commits on `worker/erdos713-stab` are listed in the desk note and the final
report.
