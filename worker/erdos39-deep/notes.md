# Erdos39.erdos_39 — deep attack notes

Status: **open target not proved**.  One verified reduction and one verified
upper bound are committed.  The exact remaining input is isolated below.

Files:

- `worker/erdos39-deep/Reduction.lean` — verified compactness reduction,
  converse, and the Lindström/Erdős–Turán finite upper bound.  No `sorry`;
  axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.
- `worker/erdos39-deep/experiments/constructions.py` — greedy, Singer,
  Bose–Chowla, two-dimensional, block-gluing, and random-alteration probes.
- `worker/erdos39-deep/experiments/cilleruelo_check.py` — small truncations
  of the Cilleruelo discrete-log construction.

## PLAN

Prove the target by proving the finite-prefix input R1.H1:

> There is an unbounded envelope `f : ℕ → ℝ` with
> `(fun N => N^(1/2-ε)) =O[atTop] f` for every `ε > 0`, such that for every
> horizon `K` there is a finite Sidon set `S ⊂ {1, …, K}` whose prefixes
> satisfy `f N ≤ |S ∩ {1, …, N}|` for all `N ≤ K`.

The reduction `exists_infinite_sidon_of_prefix_domination` takes an
ultrafilter limit of the finite prefixes and produces the required infinite
Sidon set.  The converse `envelope_of_erdos_39` shows that the target produces
such an envelope, so the reduction is exact.

## DONE

### 1. Verified compactness reduction (commit `a2d83f1671`)

`Reduction.lean` proves, with no `sorry`:

- `exists_infinite_sidon_of_prefix_domination`:
  `PrefixDomination f → Tendsto f atTop atTop →`
  `∃ A, A.Infinite ∧ IsSidon A ∧ ∀ N, f N ≤ |A ∩ [1,N]|`.
- `erdos_39_of_envelope`: adds the Big-O envelope hypothesis and concludes
  `type_of% @Erdos39.erdos_39`.
- `envelope_of_erdos_39`: the converse, so the reduction is an equivalence.
- `finite_sidon_upper`: the Lindström/Erdős–Turán bound
  `|S| ≤ √N + N^{1/4} + 1` for a finite Sidon `S ⊆ {1, …, N}`.
- `PrefixDomination.le_upper`: any finite-prefix envelope obeys the same
  bound.

The ultrafilter step is the only place where compactness is used.  It reads
off the stable value `T N` of `S K ∩ {1, …, N}` along an ultrafilter extending
`atTop`, and proves `A ∩ {1, …, N} = T N`.  This is the R1.H1 ⇔ target bridge
in machine-checked form.

### 2. Finite constructions verified computationally

- Greedy/Mian–Chowla: the first 400 terms satisfy `a_n ≈ n^{2.33}` at
  `n=400`, consistent with `a_n ≪ n³`; exponent `1/3`.
- Singer difference sets for `q = 3,5,7,11,13`: size `q`–`q+1`, Sidon in
  `Z_{q²−1}`; finite-optimal but prefix counts are linear, not `√n`.
- Bose–Chowla quadratic sets for `q ≤ 17`: size `q`, Sidon in `[1, 2q²]`.
- Two-dimensional grid sets `{(x, x² mod p)}` mapped by `x + (2p+1)y`:
  size `p` in `[1, ~2p²]`, Sidon; finite exponent `1/2`.
- Dyadic block gluing: for `α ≤ 0.49` and `K=9` the greedy fills the target
  blocks, but the last block is already short (7 of 21 at `α=0.49`), showing
  the onset of saturation; the asymptotic obstruction is the cross-difference
  count, not a small-case failure.

## DEAD ENDS (ten materially different approaches)

1. **Greedy / Mian–Chowla.**  `a_n ≤ (n−1)³+1`, so `A(x) ≫ x^{1/3}`.
   The forbidden set at each step has ~n³ elements; no refinement of the
   greedy rule removes the cubic loss.  Computed `log a_n / log n` rises from
   2.17 at `n=50` to 2.33 at `n=400`, toward 3.

2. **Singer difference sets.**  A Singer set of size `q+1` in `Z_{q²−1}` is
   finite-optimal in `[1,q²−1]`.  But its prefixes grow linearly (`~n/q`), so
   it is far from the prefix-extremal curve `√n`.  Taking a random shift does
   not change the linear prefix growth.  Finite optimality does not address
   the infinite prefix condition.

3. **Bose–Chowla finite sets.**  Size `q` in `[1,2q²]`; same finite-optimal
   and same prefix obstruction.  Verified for `q ≤ 17`.

4. **Ruzsa/Cilleruelo block construction.**  The base construction has
   exponent `c`; a repeated sum forces the two block indices `k₂ ≤ k₁` to
   satisfy
   `(1−c)k₁² < k₂² < (c/(1−c))k₁²`.
   The base is guaranteed Sidon for `c ≤ (3−√5)/2 ≈ 0.381966`; above that,
   repeats are possible and deletion is needed.  Deleting the largest element
   of every repeat keeps a positive fraction exactly when the bad-fraction
   exponent `c−1+2c²/(1−c)` is `≤ 0`, i.e. `c ≤ √2−1 ≈ 0.414214`.  At
   equality the bad fraction is a constant below 1; beyond `√2−1` the bad set
   is asymptotically larger than the block, so deletion cannot work.  This is
   the record and the exact barrier of the method.

5. **Probabilistic alteration / Erdős–Rényi.**  A random subset of `[1,N]`
   of density `N^{−1/2+ε}` has `~N^{1+4ε}` additive quadruples, more than its
   `~N^{1/2+ε}` elements; deleting one element per collision destroys the
   set.  Erdős–Rényi constructed, for every `ε`, a set with
   `|A∩[1,N]| ≫ N^{1/2−ε}` and bounded convolution `1_A * 1_A ≪_ε 1`, but not
   a Sidon set.  The gap between bounded convolution and Sidon is exactly
   this problem.  Computations at `N ≤ 2000` confirm the collapse of random
   alteration.

6. **Block/lacunary gluing.**  The counting function at scale `2^{k²}` needs
   a dense block at every index `≤ k`; spacing blocks by a factor `λ` divides
   the exponent by `λ²`.  Consecutive dense blocks create `~m_k²` cross
   differences, saturating the available range.  Optimizing the two-scale
   count recovers the same equation `2/(β−1)−1 = 1/β`, `β=1+√2`, exponent
   `√2−1`.  No choice of dyadic gaps avoids this without losing count.

7. **Higher-dimensional Sidon sets.**  In `[1,n]^d` there are Sidon sets of
   size `~n^{d/2}`; a linear map to `[1,n^d]` gives finite exponent `1/2`.
   But a uniform grid set has linear prefix counts, and gluing blocks suffers
   the same cross-collision obstruction.  Number-field variants of the
   Gaussian-integer construction introduce unit-group ambiguities; no
   rigorous exponent improvement is known or claimed here.

8. **Compactness / finite-prefix reduction.**  This is the verified
   reduction.  R1.H1 is not a weaker statement: by the converse, the target
   implies it for the counting function of the witness.  The finite-prefix
   condition is therefore the exact open input, not a formal artifact.

9. **Greedy with density increments / self-similar repair.**  Adding elements
   at density `N^{−1/2+ε}` and repairing collisions costs at least the number
   of new additive quadruples, which is superlinear in the added count.  No
   repair schedule found that keeps a positive fraction at exponent
   `> √2−1`.

10. **Refutation / upper bounds.**  Erdős proved
    `liminf |A∩[1,N]|/√N = 0` for every infinite Sidon set, and the finite
    Lindström/Erdős–Turán bound is `√N + O(N^{1/4})`.  Neither forbids
    `N^{1/2−ε}`; the target lies strictly below the finite upper bound.  The
    verified bound is `PrefixDomination.le_upper` in `Reduction.lean`.  No
    refutation.

## EXACT REMAINING GAP

Prove `PrefixDomination f` for one unbounded envelope `f` with
`f(N) ≫_ε N^{1/2−ε}` for every `ε > 0` (for example
`f(N) = N^{1/2}/log(N+2)`, or `f(N) = N^{1/2−1/log log(N+3)}`).

Equivalently: construct an infinite Sidon set with counting function
`N^{1/2−o(1)}`.  The best known exponent is `√2−1 ≈ 0.414214`; the gap is
the open interval `(√2−1, 1/2]`.  No step in this work closes it, and no
claim of the full target is made.
