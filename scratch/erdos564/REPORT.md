# Erdos 564 deep attack: verified no-goes and the exact remaining gap

Target: `∃ c > 0, ∀ᶠ n in atTop, (2:ℝ)^(2:ℝ)^(c*n) ≤ hypergraphRamsey 3 n`.

Status of this report: **no full proof and no disproof is claimed.** The
deliverable is (i) a map of the existing checked reductions, (ii) two
kernel-checked finite no-go statements (the tournament statement formalizes a
known obstruction; the symmetric subcube statement is elementary), and (iii)
the exact open input in the strongest existing reduction.

All Lean files below were compiled with Lean 4.33.1 and Mathlib at the
formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

---

## 1. The existing reduction tree

### R3: integer core

`reductions/Erdos564.erdos_564.R3.lean`

* `H1` (proved): the integer double-exponential bound
  `2^(2^(n/c)) ≤ R_3(n)` (truncated division) implies the real target.
* `H2` (open): there is an integer `c > 0` and `N` with
  `2^(2^(n/c)) ≤ R_3(n)` for all `n ≥ N`.

`R3.H1` is a short monotonicity/bridge argument. `R3.H2` is exactly the
integer form of the target.

### R2: four colours versus two

`reductions/Erdos564.erdos_564.R2.lean`

* `H1` (proved, kernel-accepted): if every 4-colouring of the triples of
  `Fin m` has a monochromatic `k`-set, then
  `m ≥ 2^(2^(a*k))` for some absolute `a > 0`. The checked proof is
  `proofs/Erdos564.erdos_564.R2.H1.lean`; the verified constant is `a = 1/16`.
* `H2` (open): at `N = R_3(n)` (two colours), every 4-colouring of the
  triples of `Fin N` has a monochromatic set of size at least `d*n` for some
  absolute `d > 0`.

`H1 + H2` gives the target with constant `a*d`. The status of `H1` was
rechecked in this environment:

```
verdict accepted: kernel accepted; axioms within propext, Classical.choice, Quot.sound
file proofs/Erdos564.erdos_564.R2.H1.lean
```

### R1: three colours versus two

`reductions/Erdos564.erdos_564.R1.lean`

* `H1` (open): the three-colour tower lower bound. The best published
  three-colour bound is only `2^(n^(c log n))` (Conlon--Fox--Sudakov), so this
  is strictly weaker than the 4-colour input.
* `H2` (open): the 3-colour versus 2-colour linear comparison.

`R1` has two open inputs and is dominated by `R2`.

### The weakest existing open input

**R2.H2** is the strongest reduction currently in the repository: one proved
tower input and one open comparison. It is not weaker than the target: the
known Erdos--Rado upper bound `R_3^4(k) ≤ 2^(2^(C k))`, together with the
target at constant `c`, implies `H2` with `d = c/C`. Thus, up to the known
4-colour upper bound, `H2` is equivalent to the target rather than a strictly
weaker statement. No weaker sufficient statement is known here.

---

## 2. What the earlier notes establish

The brief's notes from @Magicalliuning contain several genuine partial
results. Their scope, checked against the statements:

| Result | Status | What it gives | Why it does not close the target |
|---|---|---|---|
| `monochromatic_set` (normal basis) | kernel-checked fragment | fixed subspace of a normal basis of `F_{2^(3m)}` has `2^m` vertices; a Boolean residue decoder forces `r+1` mono vertices when `2r ≤ m` | only decoders of `wt((x+y+z)^3) mod 3` in a normal basis; arbitrary output bases open |
| `all_weights_zero_iff`, `three_mul_dimension_le` | kernel-checked | a linear code with all word weights divisible by 3 is a triple of a smaller code; dimension ≤ d/3 | applies to linear output spaces, not a nonlinear image or one colour of a general decoder |
| `cube_count_bound` | kernel-checked | for `A` in a finite abelian group, the density of affine `k`-cubes in `A` is at least `(|A|/|G|)^(2^k)` | a density tool, not a construction of a good pair correction |
| pair-switch / quartet parity reduction | kernel-checked finite fragments | an `n`-set is switch-monochromatic iff all quartet parities vanish; good switches form an affine coset; rank/cover lower bound | no unrestricted construction; the rank argument bounds covers, it does not produce a switch that avoids all mono sets |
| random pair correction for XOR squares | paper proof | for random `g`, every phase `F` has a mono `n`-set for `n ≈ sqrt(d log d)`; survives adaptive changes of `N^(1+δ)` pairs | this is an **obstruction** to the XOR-square family at `n ≈ sqrt(d log d)`, not a lower-bound colouring; the target needs `n ≈ log d`, far below the obstruction scale |
| Janson / flat packing | paper proof | quantitative `exp(-2^((1+θ)d))` failure bounds for fixed `F` | probabilistic upper bounds on failure, not an explicit good `g` |
| 3-colour extension of Z/100 | finite certificate | `R_3(5) ≥ 101` from a new colouring of `Z_100` (Lysenstøen) | finite `n = 5`; no uniform family |
| binary-tree decoder no-go | paper proof | a depth-`d` binary tree with `q` pair labels avoiding a mono `n`-set needs `q ≥ log n - 2 log log n - O(1)` | rules out bounded-palette LCA/tree decoders; does not rule out a general two-colour LCA colouring with unbounded pair data |

The common failure point: none of these produces a **uniform two-colour
colouring of `2^(2^(c n))` vertices with no monochromatic `n`-set**. The
checked finite lemmas are structural or density statements, and the paper
arguments are either obstructions to a specific family or conditional on a
random correction.

---

## 3. Checked no-go I: tournaments are capped at `d+1`

### Attribution

The mathematical statement is **not new**.  The same tournament obstruction,
with the same recursive-word proof, appears in the Erdos Problem a Day report
on problem #562 (2026-07-27), including an audit for all tournaments with
`2 ≤ m ≤ 5`.  What is contributed here is a Lean 4.33.1 kernel-checked
formalization for every `d`, every tournament, and both colours, together with
the `d+1 < n` corollary used in the reduction analysis.  The formalization was
not found in the existing repository or in the public Lean indexes checked.

### Statement

Let `V d = Fin d → Bool`. For distinct `x y : V d`, let `level x y` be the
highest coordinate at which they differ. Order `V d` by reverse lexicographic
order (highest coordinate first). For a tournament
`G : Fin d → Fin d → Bool` (so `G u v = !G v u` for `u ≠ v`) and a colour
`b`, colour a triple `x < y < z` by

```
chi x y z = G (level x y) (level y z).
```

**Theorem (`Erdos564LCA.tournament_lca_mono`).** For every `d`, every
tournament `G`, and every `b`, this colouring has a `b`-monochromatic set of
size `d + 1`.

**Corollary (`Erdos564LCA.tournament_lca_no_mono_free`).** If the colouring
has no `b`-monochromatic `n`-set, then `d + 1 < n`. Hence a tournament-LCA
colouring with no monochromatic `n`-set has at most `2^(n-2)` vertices.

### Proof

The proof is a recursive construction. For a finite set `S` of free
coordinates and a fixed base vector `base` that is `false` on `S`:

1. If `S = ∅`, output `{base}`.
2. Let `v = max S`. Split `S \ {v}` into
   `L = {u : G u v = b}` and `R = {u : G v u = b}`. Antisymmetry makes this a
   partition.
3. Recursively build `T_L` on `L` with base `base`, and `T_R` on `R` with base
   `mid = base xor indicator(L ∪ {v})`.
4. Output `T_L ∪ T_R`.

The construction flips bit `v` exactly between the two halves, so every
vertex of `T_L` is below every vertex of `T_R` in the reverse lex order.
Inductively:

* triples inside one half are handled by the induction hypothesis;
* two left and one right have levels `(u, v)` with `u ∈ L`, hence
  `G u v = b`;
* one left and two right have levels `(v, w)` with `w ∈ R`, hence
  `G v w = b`.

The cardinals add because the two halves differ at bit `v`. Starting from
`S = univ` and `base = 0` gives `d + 1` vertices.

### Why this matters

The standard two-colour stepping-up attempt uses a tournament (or an
orientation derived from a pair colouring). This theorem says that **no**
tournament on the `d` levels can make the stepping-up avoid monochromatic
`n`-sets once `d ≥ n - 1`; the construction is capped at `d+1` vertices, not
`2^d` in the mono-free sense. The familiar four-colour stepping-up escapes
because its palette is `(flag, colour)`, not a tournament: the flag is a
second bit and the relation on ordered pairs is not antisymmetric, so the
`L/R` partition argument fails.

### Lean artifact

`scratch/erdos564/Erdos564LCA.lean`, theorems
`tournament_lca_mono` and `tournament_lca_no_mono_free`. Compiles with no
warnings via `.oma/lean.cmd`.

---

## 4. Checked no-go II: symmetric graphs give a `2^t` subcube

### Statement

**Theorem (`Erdos564LCA.symmetric_lca_subcube`).** Let
`G : Fin d → Fin d → Bool`, let `T ⊆ Fin d`, and suppose `G u v = b` for all
`u, v ∈ T` (the diagonal included). Then the LCA colouring has a
`b`-monochromatic set of size `2^|T|`.

The proof takes the subcube of all binary vectors supported on `T`. For any
two vertices in the subcube, every differing coordinate lies in `T`; hence
both LCA levels lie in `T`, and the colour is `G u v = b`.

### Consequence

For a symmetric pair colouring (a two-coloured graph), a monochromatic
clique of size `t` gives a monochromatic subcube of size `2^t`. Every
two-colouring of `K_d` has a monochromatic clique of size at least
`(1/2) log_2 d` (from `R(t,t) ≤ 4^t`). Therefore the symmetric LCA colouring
has a monochromatic set of size at least `sqrt(d)`. If it has no
monochromatic `n`-set, then `d < n^2`, so it has at most `2^(n^2)` vertices.

For the target, `2^(n^2)` is far below `2^(2^(c n))` once `n` is large, so the
symmetric family cannot prove the target either. This also explains why the
four-colour construction needs the flag: without it, a clique on the levels
is a subcube and the degree of freedom collapses.

### Lean artifact

Same file, theorem `symmetric_lca_subcube`.

---

## 5. The mixed case: what is left inside the LCA family

A general `G` is neither antisymmetric nor symmetric. The two no-goes above
are the two extremes. For a general `G` and colour `b`, call a pair `{u,v}`
`b`-bad if `G u v = G v u = 1-b`.

* If a set `T` has no `b`-bad pair, choose one `b`-direction for each pair;
  this is a tournament on `T`, and the tournament theorem gives a `b`-mono
  set of size `|T|+1`.
* If a set `T` is a `b`-bad clique, then `G` is `1-b` on all pairs of `T`,
  and the subcube is `(1-b)`-mono of size `2^|T|`.

By Ramsey on the good/bad pair relation, one of these has size at least
`(1/2) log_2 d`. Thus every LCA colouring has a monochromatic set of size at
least `(1/2) log_2 d + 1`. This is only linear in `log d`; for `d = 2^(c n)`
it is `(c/2) n`, which is below `n` when `c < 2`. So the Ramsey trichotomy
does **not** rule out a mixed construction for small `c`. This is the exact
remaining region inside the LCA family.

### Finite computational evidence

Scripts in `scratch/erdos564/`:

* `sat_general_d5.py 5 6`: **SAT**. There is a general `G` on 5 levels with
  no monochromatic 6-set on 32 vertices (max mono 5). This beats the
  tournament bound `d+1 = 6`, so a mixed `G` is genuinely different.
* `sat_general_d5.py 5 5`: **SAT**. A symmetric C5-like `G` on 5 levels with
  no monochromatic 5-set on 32 vertices (max mono 4).
* `sat_general_zero.py 6 5`: **UNSAT**. Every general `G` on 6 levels has a
  monochromatic 5-set on 64 vertices. Since `R_3(5) ≥ 88`, colourings with no
  mono 5-set on 64 vertices exist in general, but the LCA family does not
  realize one at `d = 6`.
* `sat_general_zero.py 6 6`: **SAT**. There is a general `G` on 6 levels with
  no monochromatic 6-set on 64 vertices (max mono 5). The witness is

  ```
  [[0,0,1,1,0,1],
   [0,0,0,1,1,1],
   [1,0,0,0,1,1],
   [1,1,0,0,0,1],
   [0,1,1,0,0,1],
   [0,0,0,0,0,0]]
  ```

  Its upper-left `5 × 5` block is the symmetric C5-like colouring with max
  mono 4, and the last level has `G(v,u) = 0` and `G(u,v) = 1` for every old
  level `u`.  This is the **oriented-vertex extension**: if the old
  construction has maximum monochromatic size `m` in both colours, adding a
  new top level with `G(v,u) = 0`, `G(u,v) = 1` gives maximum at most `m + 1`.
  Indeed, a monochromatic set with at least two old and two new vertices has
  both a two-old-one-new triple (colour 1) and a one-old-two-new triple
  (colour 0); a mixed set must therefore have exactly one vertex on one side,
  and its size is at most `m + 1`.  Starting from the 5-level colouring with
  max mono 4, this gives, for every `d ≥ 5`, a general `G` on `d` levels with
  max mono at most `d - 1`.

The oriented-vertex construction is a paper-level induction (the finite base
is the 5-level SAT witness; the induction step is elementary). It shows that
the mixed LCA family can reach `d - 1` monochromatic vertices, so the
tournament bound `d + 1` is not tight, but it also shows that this particular
construction is **linear** in `d`, not logarithmic. For
`d = 2^(c n)`, `d - 1` is far above `n`; the LCA family therefore cannot prove
the target with this construction.  The CEGIS script independently found a
`d = 6` witness in 466 iterations, confirming the direct SAT result.

A CEGIS (lazy-constraint) search at `d = 7, k = 6` is the next finite test:
a good `G` there would give max mono at most 5 at `d = 7`, below the linear
`d - 1 = 6` value.  The cyclic subfamily (all `G(u,v)` depending only on
`(v-u) mod 7`) was checked exhaustively for `d = 7, k = 6` and has no good
member (`cyclic76.log`).  The general CEGIS run is in `cegis76.log`; a
success would not prove the target but would show that the linear construction
is not optimal and would make a logarithmic mixed construction plausible.

The first general CEGIS run ended with the accumulated necessary-clause CNF
**UNSAT** after 4685 iterations (`cegis76.log`).  This is stronger than a
failed search: every clause added by CEGIS is a necessary condition for a
good `G` (it forbids one observed monochromatic 6-set), so if the conjunction
of the clauses is unsatisfiable, no good `G` can exist.  The statement is
therefore a lazy UNSAT certificate for `d = 7, k = 6`, modulo trust in the
Glucose3 UNSAT answer and the encoding.  Two independent seeds are running
to confirm the result and save the CNF for an independent solver check.  If
confirmed, the minimum max mono is `4, 5, 6` at `d = 5, 6, 7`, exactly the
linear `d - 1` pattern.

### Confirmed d = 7 finite bound (computational)

The CEGIS run was repeated with seeds 0, 1, and 2; all three ended with the
outer necessary-clause CNF UNSAT after 4685, 4717, and 4688 iterations.  The
seed-2 run saved the full certificate:

* `cegis_unsat_d7_k6_seed2.cnf`: 42 variables and 4730 clauses (42
  tautologies plus 4688 blocking clauses).
* `cegis_sets_d7_k6_seed2.txt`: 4688 explicit witness sets and their
  colours (the inner solver asks for "at least 6"; the first six vertices,
  which are exactly the ones used in the clause, are the audited 6-set).

`verify_certificate.py` audits every blocking clause against its set: the
clause must be exactly the disjunction "this 6-set is not monochromatic of
this colour" over its triples.  After the audit, Glucose3, Minisat22, and
Glucose4 all return **UNSAT**.  Therefore, no `G` on 7 levels avoids all
4688 listed mono 6-sets, and hence every `G` on 7 levels has a mono 6-set.
The oriented-vertex extension of the `d = 6` witness has no mono 7-set, so
the minimum at `d = 7` is exactly 6.

This is a computational proof, not a Lean theorem.  The only trust beyond the
explicit clause audit is the correctness of the three SAT solvers, which
agree.  The exact finite table is:

| `d` | minimum max mono | evidence |
|---|---|---|
| 4 | 4 | `R_3(4) = 13` forces ≥ 4 on 16 vertices; symmetric C4 attains 4 |
| 5 | 4 | SAT witness with no 5-set; `R_3(4)` forces ≥ 4 |
| 6 | 5 | UNSAT `k=5`; SAT witness with no 6-set |
| 7 | 6 | lazy UNSAT `k=6` (4688 clauses, three solvers); oriented extension has no 7-set |

The table supports the sharp finite conjecture `min max mono = d - 1` for
`d ≥ 5`.  It does not prove the general conjecture.


---

## 6. The exact open input

The target is not proved. The strongest checked reduction remains R2:

> **Open input (R2.H2).** There is an absolute `d > 0` such that for all
> sufficiently large `n`, every 4-colouring of the triples of
> `Fin (hypergraphRamsey 3 n)` has a monochromatic set of size at least
> `d n`.

Equivalently, in the notation of the reduction file:

```lean
∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, d * n ≤ k ∧
  ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 4,
    ∃ S : Finset (Fin (hypergraphRamsey 3 n)), S.card = k ∧
      ∃ b : Fin 4, ∀ e ⊆ S, e.card = 3 → f e = b
```

Together with the kernel-checked R2.H1 (`4` colours give a tower
`2^(2^(k/16))`), this yields the target. The known Erdos--Rado upper bound
for four colours shows the target implies this input up to constants, so this
is the sharp comparison at the current frontier.

A second, more concrete sufficient statement is the **LCA construction
problem**:

> **LCA(d,n).** There is a map `G : Fin d → Fin d → Bool` such that the LCA
> colouring `chi x y z = G (level x y) (level y z)` on `2^d` vertices has no
> monochromatic `n`-set.

`LCA(2^(c n), n)` implies the target. The two theorems above rule out
`G` a tournament and `G` a symmetric graph with a large clique. The mixed
case is open; the `d=6, k=5` UNSAT is a finite obstruction to the most naive
mixed search, not a proof.

The `d=6, k=5` UNSAT and the `d=6, k=6` SAT pin the minimum at exactly
`d = 6` to 5.  Together with the `d=5` minimum 4 and the `d=4` minimum 4,
this is consistent with the following sharp finite conjecture.

> **Conjecture (LCA linear lower bound).** For every `d ≥ 5` and every
> `G : Fin d → Fin d → Bool`, the LCA colouring on `2^d` vertices has a
> monochromatic set of size at least `d - 1`.

The oriented-vertex construction attains `d - 1`, so the conjecture would be
sharp.  A proof would close the **entire** LCA family: for `d = 2^(c n)` it
would give a monochromatic set of size `2^(c n) - 1`, far above `n`, so no
LCA colouring could witness the target.  The conjecture is open; the finite
evidence is `d = 4, 5, 6` and the construction.  This is the natural next
lemma for anyone continuing the LCA route.

---

## 7. Approaches attempted (materially different)

1. **Naive symmetric two-colour stepping-up** `c(level(x,y), level(y,z))`:
   fails. A monochromatic clique in `c` gives a subcube of size `2^t`; Ramsey
   forces `t ≥ (1/2) log_2 d`, hence max mono `≥ sqrt(d)`.
2. **Tournament stepping-up** (antisymmetric `G`): fails by the checked
   `d+1` theorem. This includes all signed/flag encodings that reduce to a
   tournament on ordered pairs.
3. **Signed flag `c(u,v) xor [u<v]`**: this is the tournament
   `G(u,v) = c(u,v) xor [u<v]`; covered by (2).
4. **Three-colour seed plus a two-colour compression of the flag**: bounded
   information per pair; the binary-tree no-go requires palette
   `≥ log n - 2 log log n`, and a two-colour compression cannot supply it.
5. **Partitioned/signed level constructions**: reduce to a tournament on each
   part or to a symmetric clique; the no-goes apply part-wise.
6. **Four-colour stepping-up**: works; kernel-checked R2.H1 with constant
   `1/16`. The palette is the obstruction to compressing to two colours.
7. **Four-to-two colour reduction by cloud blow-up**: a monochromatic set in
   the lift either projects to a four-colour monochromatic set or is blocked
   by intra-cloud two-colour constraints; no linear-loss reduction is known.
   This is essentially R2.H2.
8. **Random two-colouring**: first moment reaches only `2^(c n^2)`. For a
   fixed `n`-set the probability is `2^(1 - C(n,3))`, so the union bound
   needs `log_2 N < n^2/6`; it cannot reach `2^(2^(c n))`.
9. **Random pair corrections on XOR squares** (`F(x+y+z) + g(x,y)+...`):
   the paper result forces a mono `n`-set for `n ≈ sqrt(d log d)` for every
   phase `F`, so this family is an obstruction at the wrong scale and cannot
   reach `n ≈ log d`.
10. **Cube-count/density increment**: kernel-checked affine cube bound; used
    inside the Janson random-correction argument. It is an upper-bound tool,
    not a construction of a good correction.
11. **Pair-switch / quartet parity rank method**: kernel-checked finite
    fragments and the surjective-avoidance step (`Erdos564Switch.lean`).
    The rank/cover bound constrains switch-rigid colourings; it does not
    produce a switch avoiding all mono sets for the unrestricted problem.
12. **Normal basis / three-divisibility**: fixed-subspace monochromatic sets;
    rules out that decoder family but does not cover arbitrary bases or a
    general two-colour construction.
13. **Finite XOR-square certificates**: explicit 16-, 256-, and 65,536-point
    tables with max mono 7 and 12 for the fixed seed; no uniform growth over
    iterations.
14. **Mixed LCA SAT search**: small-`d` examples and the `d=6, k=5` UNSAT;
    no asymptotic construction or impossibility proof.
15. **Direct algebraic constructions over finite fields / quadratic forms**:
    no candidate survived the `sqrt(d)` or `d+1` barriers; the known
    quadratic/XOR phase results are obstructions, not witnesses.
16. **Ordered Ramsey / monotone stepping-up**: the ordered version can be
    double-exponential, but the ordinary complete hypergraph has no order;
    the flag/order information is exactly what the two-colour LCA family
    cannot encode (the tournament theorem).

---

## 8. Verification record

* Lean 4.33.1, Mathlib pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
* `scratch/erdos564/Erdos564LCA.lean`: compiles with no warnings via
  `.oma/lean.cmd`.
* `scratch/erdos564/Erdos564Switch.lean`: compiles with no warnings via
  `.oma/lean.cmd`.
* `proofs/Erdos564.erdos_564.R2.H1.lean`: rechecked in this environment,
  verdict `accepted`, axioms `[propext, Classical.choice, Quot.sound]`.
* Python/SAT: `pysat 1.9.dev25`, Glucose3; scripts and exact commands in
  `scratch/erdos564/`.  The `d=6, k=6` witness was checked exhaustively over
  all `C(64,6)` six-sets by `sat_general_zero.py` (378.9 s); the other SAT
  and UNSAT results are solver-verified and are not accompanied by a DRAT
  certificate.  They are stated as computational evidence, not as Lean
  theorems.
* The d=6, k=6 zero-anchored SAT run is recorded separately when it finishes.

No `sorry`, `axiom`, or `native_decide` is used in the new Lean files. The
main target file `proofs/Erdos564.erdos_564.lean` is untouched and still has
the lead's placeholder; no claim of the target is made.

---

## 9. What would close the problem

Either:

1. prove R2.H2 (a linear-size monochromatic set in every 4-colouring at the
   two-colour threshold), or
2. produce a mixed `G` on `d = 2^(c n)` levels whose LCA colouring has no
   monochromatic `n`-set, or
3. find a genuinely different two-colour construction not of LCA/tree type.

Conversely, a proof of the LCA linear lower bound (Conjecture in Section 5)
would rule out option 2 entirely and show that the LCA route cannot work.
The checked no-goes show that option 2 cannot use a tournament on the levels
or a symmetric graph with a large clique; the mixed case is the remaining
possibility. The finite SAT at `d = 6, k = 5` and the oriented-vertex
construction are evidence that the mixed case may also be capped linearly in
`d`, but this is not proved.
