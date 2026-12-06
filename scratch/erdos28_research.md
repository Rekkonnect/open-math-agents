# Erdős 28 — independent verification and attack log

Worktree: `worker/erdos28-deep` (branch `worker/erdos28-deep`).
Target: `Erdos28.erdos_28` — if `(A+A)ᶜ` is finite then
`limsup (sumRep A n : ℕ∞) = ⊤`.

This log records an independent check of the lead's Abel/Taylor cap-7 argument
and of the finite SDP certificate, then a series of attacks on the full
statement.  All numeric claims below were produced by the scripts in this
directory; the exact certificate checks use Python integers / `Fraction`
only (no floating point in the final comparison).

---

## 0. Bottom line

1. **The finite certificate is correct.**  For N = 24 the exact rational dual
   certificate proves

   `k ≥ 1.0740302532215458...`

   and for N = 40 it proves

   `k ≥ 1.079388102847249...`.

   The required comparison constant is `10739/10000 = 1.0739`, and
   `8 − 4√3 = 1.0717967697244908...`.  Both certified bounds strictly exceed
   both constants.  The N = 24 certificate is the one the lead quoted; the
   margin over `8 − 4√3` is about `2.23e−3`.

   This is an exact statement about the SDP; the corrected Abel/Taylor transfer
   in `scratch/erdos28_abel_transfer.md` connects it to an asymptotic basis
   (the earlier "normalization gap" in §2.1 was an arithmetic error:
   `E|F|²=F(e^{−2t})`, not `F(e^{−2t})²`).  The certificate itself is
   unconditional; the paper-level transfer uses only the standard uniform
   Abel/deletion estimates listed in that document.

2. **The argument proves `limsup r ≥ 8`, not `limsup r = ∞`.**  The cap
   calculation is: if `b ≤ r ≤ a` eventually then the normalised barrier `k`
   satisfies `k ≤ (√a − √b)²`.  With `b = 2` (r is even off the diagonal) and
   cap 7 one has `a = 6`, so `k ≤ 8 − 4√3 = 1.07179... < 1.07403...`, a
   contradiction.  For cap 9 one has `a = 8` and `(√8 − √2)² = 2`, which is
   *above* the certificate, so cap 9 is not excluded.  The threshold in `a` is

   `a*(k) = (√2 + √k)²`.

   With the strongest certified value `k = 1.0793881` this is `6.018...`, so
   the method excludes exactly the even caps `a ≤ 6`, i.e. eventual cap 7.

3. **The fourth-order Taylor-moment hierarchy is saturated at `k ≤ 2`.**  The
   entire infinite hierarchy (all lags `d`, not just `d ≤ 2N`) admits an
   explicit feasible point with `k = 2`: the Gaussian moment sequence
   `a_i` i.i.d. complex Gaussian with `E|a_i|² = c_i = C(2i,i)/4^i`.  For it
   `H_n` is diagonal, every `C_d` is positive semidefinite, `v'H_nv = 2` for
   every n, and the radial trace bound holds with room (`∑ s^n tr H_n ≈ 14.98
   ≤ 2/(1−s) = 50`).  Consequently:

   * no extension of the fourth-order hierarchy (higher degree, more lags,
     higher-degree 4th-order PSD matrices) can certify `k > 2`;
   * since excluding cap 9 needs `k > 2`, the method can never prove more than
     `limsup r ≥ 8` (cap 7) — in particular it cannot reach `limsup ≥ 10`.

   Extensions that add *sixth/eighth-moment* constraints see `1_A^{*(p−2)} * r`
   (e.g. `1_A * r` for p=3), which the cap on `r` does not control (§5 A2);
   they do not give a cap-dependent barrier from the support of `r` alone.
   This is a statement about the method, not about the truth of the
   conjecture.

4. **The cap bound is sharp for support-only information.**  For any
   `0 < b < a` the maximum of the Fano factor `Var/mean` over probability
   distributions supported on `[b,a]` is `(√a − √b)²`, attained by the
   two-point distribution.  Algebraically,

   `(a−μ)(μ−b) ≤ (√a−√b)² μ`, with equality iff `μ = √(ab)`,

   because the difference is the perfect square `(μ − √(ab))²`.  Hence any
   argument that sees `r` only through its support `[b,a]` and moment
   inequalities valid for all such distributions cannot beat the two-point
   model, and cannot force a cap-dependent barrier above `(√a−√b)²`.  A proof
   of the full conjecture needs genuinely arithmetic information (the 0/1
   convolution structure, correlations between scales, or `r(n)` vs `r(2n)`).

5. **The finite interval-cover problem is equivalent to the conjecture**
   (compactness).  Complete/warm-started searches find cap-7 interval covers
   `[0,L] ⊆ S+S`, `r_S ≤ 7` for every `L ≤ 364` (cap 5 stops at `L = 70`,
   matching the published endpoint).  `L = 365` is the first unresolved
   instance: the L=364 witness covers 365 but has `r(365) = 12`; HiGHS MILP
   timed out at 900 s, CP-SAT returned UNKNOWN at 1200 s, and Cadical195 with
   proof ran for over 75 minutes without a verdict.  So the exact threshold
   is in `[365, 1313]`: the upper bound is the halving argument plus BCC's
   `E(7)` degree 328, checked in Lean.  The exact `L₀` and its DRAT proof are
   still open; the DRAT pipeline itself is validated (`L=70,g=5`: 950 KB
   proof, drat-trim VERIFIED, 656 KB core).

6. **The full target `limsup r = ∞` remains open.**  Eight materially
   different attacks F1–F8 (`scratch/erdos28_full_attacks.md`) found no
   growing barrier.  The precise obstruction: the fourth-order hierarchy is
   capped at `k ≤ 2` by the Gaussian relaxation; the support bound is
   maximized, and finitely realized, by the two-point law (g=4 exact
   threshold 69; g=6 two-valued covers through L=45); the sixth/eighth
   moments see `1_A*r` and diverge like `t^{−1/2}`.  Any proof must use a
   functional of the 0/1 convolution that is not a single-scale moment of
   `r` (cross-scale inequality or higher-order additive energy).  Corrected
   necessary condition for the first open case: a cap-8 counterexample must
   have Abel mean **inside** `(2.4835, 6.4425)` at every subsequential scale
   (the extremes lie below the barrier); the general cap-8 covers live in
   this interior, so this gives no finite threshold.  No claim of
   `limsup r = ∞` or `limsup r ≥ 9`.

---

## 1. The lead's argument, reconstructed

The construction (NONO6202 notes #1592595, #1593001, #1593045) samples a
random holomorphic function from the generating function of an asymptotic
basis and extracts a finite moment problem.

Let `A ⊆ ℕ`, `r(n) = #{(a,b) ∈ A² : a+b = n}`, and suppose `b ≤ r(n) ≤ a` for
all large n (with `b = 1` or `2`; `r` is even off the diagonal `2A`, so
`b = 2` effectively).  Put `F(z) = ∑_{a∈A} z^a` and `g = F² = ∑ r(n)z^n`.

Sampling.  For `t > 0` small, `θ ∈ ℝ/2πℤ`, define

`f(z) = (2t)^{1/4}(1−z)^{−1/2} F(e^{iθ} e^{−t(1+z)/(1−z)})`

(with the precise normalisation chosen so that the second-moment profile is
`E|f(z)|² = M/(1−|z|²)^{1/2}` and the fourth-moment profile is
`E|f(z)|⁴ = K/(1−|z|²)` in the limit).  Averages are over `θ` and over
`u ∈ [T, 1.1T]`, `t = e^{−u}`, followed by `T → ∞` and a subsequence.

Taylor coefficients.  Write `f(z) = ∑ a_i z^i` (the `a_i` are random).
Radial Parseval for `f` and `f²` gives

* `E|a_i|² = c_i = C(2i,i)/4^i`;
* `E|[z^n]f²|² = k` for every `n`, where `k = K/M²` (after dividing by `M`);
* the matrices `H_n[i,j] = E[a_i a_{n−i} \overline{a_j a_{n−j}}]`,
  `0 ≤ i,j ≤ ⌊n/2⌋`, are positive semidefinite Gram matrices;
* with `v_n = (2,...,2)` and `v_n[⌊n/2⌋] = 1` when n is even,
  `v_n^T H_n v_n = k`;
* for every lag `d ≥ 0` the matrix
  `C_d[i,j] = H_{i+j+d}[min(i+d,j), min(j+d,i)] − 1_{d=0} c_i c_j`
  is positive semidefinite (a Gram matrix of `a_{i+d} \bar a_i`, centred at
  `d = 0`).

The finite SDP keeps `n ≤ 2N` and `d ≤ 2N`; the infinite hierarchy is the
`N → ∞` limit.

The cap enters only at the last step, through the fourth moment.  By
Cauchy–Schwarz in `θ` and the pointwise bound `b ≤ r ≤ a`,

`E|f(0)|⁴ = (normalisation) ∑ r(m)² e^{−2tm} ≤ (a+b)μ − ab + o(1)`,

where `μ` is the Abel mean of `r`; subtracting `μ²` gives

`K ≤ (a−μ)(μ−b)`, hence `k = K/M² ≤ (a−μ)(μ−b)/μ ≤ (√a−√b)²`.

The barrier is the lower bound `k ≥ k_N` from the SDP; the cap gives the upper
bound `k ≤ (√a−√b)²`; contradiction iff `k_N > (√a−√b)²`.

---

## 2. Exact certificate

Script: `scratch/erdos28_cert.py` (parameter N).  It solves the SDP with
cvxpy 1.9.4 / Clarabel 0.11.1 / numpy 2.4.6, extracts the dual values, and
rebuilds the certificate in exact integer arithmetic:

* `P_n = round(10^13 · positive-eigenvalue square root of the dual of B_n ⪰ 0)`
  (an integer matrix, so `P_n P_n^T ⪰ 0` exactly);
* `w_n = round(10^26 · dual of v_n^T B_n v_n = k)`;
* `Q_d = round(10^13 · positive-eigenvalue square root of the dual of C_d ⪰ 0)`
  (an integer matrix, `Q_d Q_d^T ⪰ 0` exactly);
* `R_n = w_n v_n v_n^T − P_n P_n^T − ∑_d reshuffle(Q_d Q_d^T)` (exact integer
  matrix, with the same index convention as the SDP);
* `er = max_n max_i ∑_j |(R_n + R_n^T)_{ij}| / (2 s^n) / (1−s)`, `s = 24/25`.

Then, for every feasible true sequence,

`c^T Q_0 Q_0^T c ≤ (∑ w_n + er) k`,

so `k ≥ c^T Q_0 Q_0^T c / (∑ w_n + er)`.  The exact comparison is done with
`Fraction`; no floating point enters.

Results:

| N | SDP optimum | exact certified `k` | `k ≥ 1.07398` | `k > 8−4√3` |
|---|---|---|---|---|
| 24 | 1.0741083596309418 | **1.0740302532215458** | yes | yes |
| 40 | 1.0795449486450426 | **1.079388102847249** | yes | yes |

N = 24 details: `∑ w ≈ 9.9999999996e25`, `er ≈ 7.2726e21`,
`c^T Q_0 Q_0^T c ≈ 1.0741083632e26`, ratio `1.0740302532`.
The residual `er` is about `7.3e−5` relative, dominated by solver dual
accuracy and the `10^13` rounding.

Independent algebra check: `scratch/erdos28_cert_check.py` re-solves N=24 and
verifies, against the solver's primal `H_n`,

* `max |v_n^T H_n v_n − k| = 1.2e−10`;
* every PSD pairing `tr(P_nP_n^T H_n)` and `tr(Q_dQ_d^T C_d)` is positive;
* `∑_n tr(R_n H_n) = s1 − s2 − s3 − c^TQ_0Q_0^Tc ≈ −6.2e20`, i.e. zero to the
  rounding scale `er ≈ 7.3e21`.

This confirms the Lagrangian identity used in the certificate.

N-dependence (`scratch/erdos28_ksweep.py`):

```
N=  4  k=1.0231014258
N=  8  k=1.0496579198
N= 12  k=1.0612797587
N= 16  k=1.0676822892
N= 20  k=1.0715815860
N= 24  k=1.0741083596
N= 28  k=1.0759467595
N= 32  k=1.0774068683
N= 40  k=1.0795449486
```

The sequence is increasing (more constraints) and has not converged at N=40.
A crude `A − B N^{−3/2}` fit gives `k_∞ ≈ 1.084`, but see §4: the Gaussian
feasible point only gives `k_∞ ≤ 2`, so the limit could be anywhere in
`[1.08, 2]`.  The certified value at N=24 is already enough for cap 7; the
N=40 value only widens the margin.

**What the certificate does not check.**  The certificate is an exact proof of
the inequality `c^TQ_0Q_0^Tc ≤ (∑w+er)k` for any primal point satisfying the
listed SDP constraints and the radial trace bound.  It does not re-derive the
analytic transfer from `A` to those constraints.  That transfer is the subject
of COBOL0825's Lean interfaces (`abel_energy_le`, `tendsto_radial_energy`,
`fourth_parseval`, `radial_factor_bound`, `gram_nonneg_limit`,
`cayley_real_part`, the Taylor-indexing lemmas).  The two inputs that remain
paper-level are (i) the second/fourth moment profiles of the sampled `f` and
(ii) the identification `E|[z^n]f²|² = k` for all fixed n in the limit.
Nothing in the exact check depends on the numerical solver beyond producing
the integer matrices, and any integer matrices satisfying the identity would
do.

### 2.1 Correction: the normalization is consistent (superseded)

An earlier version of this log claimed the transcribed formula
`f(z) = (2t)^{1/4}(1−z)^{−1/2}F(e^{iθ}e^{−t(1+z)/(1−z)})` gives a divergent
`E|f(0)|²` and a non-radial profile.  **That was an arithmetic error**: the
correct second moment is

`E_θ|F(e^{iθ}e^{−tw})|² = Σ_{a∈A} e^{−2t a Re w} = F(e^{−2t Re w})`,

not `F(e^{−2tRe w})²` (the latter is `Σ r(n)e^{−2tRe w n}`, the second moment
of `F`, not of `|F|`).  My old `erdos28_profile_test.py` computed
`Σ r(n)|φ|^{2n} = E|F|⁴`, i.e. the fourth moment, so its non-radial
`|1−z|/(1−|z|²)` was the fourth-moment profile, not the second.

With the correct `E|F|² = F(e^{−2tRe w})`,

`E|f(z)|² = (2t)^{1/2}|1−z|^{−1}F(e^{−2tRe w}) → √μ/√(1−|z|²)`,

and `M²=μ`, finite.  The fourth moment is `ν/(1−|z|²)`; the deleted arc
carries exactly `μ²/(1−|z|²)` by the Poisson-kernel identity
`⟨V,H⟩=μ_t` with `‖H‖₂=1`; hence the deleted fourth moment is
`K=ν−μ²`, and `k=K/M²=(ν−μ²)/μ`.  The full derivation, with the exact
constant 1 in the arc bound, is in `scratch/erdos28_abel_transfer.md`.
`scratch/erdos28_transfer_check.py` confirms the second/fourth profile
ratios to 0.1–0.6% at `t=3·10⁻⁴` (see that file).  This closes the
normalization gap; the remaining paper-level work is the standard uniform
error bookkeeping, not a defect of the constants.


---

## 3. Exactly what the argument proves

Let `k_N` be the SDP optimum (or the exact certified lower bound).  The proven
statement is:

> If `A+A` is cofinite and `r(n) ≤ 7` for all sufficiently large n, then
> `k ≥ k_24 > 10739/10000`, while the cap gives
> `k ≤ (√6−√2)² = 8−4√3 < 10739/10000`.  Contradiction.

Equivalently, for every `N₀` there is `n ≥ N₀` with `r(n) ≥ 8`.  This is
`limsup r ≥ 8`.

The same computation with a missing-sum density `δ` gives the quantitative
version recorded by the lead: for cap `q+1`, `q` even,

`δ ≥ 1 − (q+2−k)²/(8q)`,

so for `q=6`, `k=1.07398`, `δ ≥ 0.00063014499`.  For `δ = 0` (asymptotic
basis) the cap-7 contradiction is unconditional.

Context.  For bases that are positive at *every* index (not just eventually),
`sup_n r(n) ≥ 8` is Borwein–Choi–Chu (Math. Comp. 75 (2006)), proved by the
finite computation `|E(7)| = 1,268,361,281,038` with maximal prefix length 41
and degree 328.  Their computation is for everywhere-positive squares and does
not give the eventual/asymptotic statement.  The lead's contribution, once the
analytic transfer is supplied, is the eventual version (`A+A` cofinite) and
the density threshold `δ < 0.00063`; the cap-7 arithmetic itself is the same
`8−4√3` boundary.

**Not proved:** `limsup r = ∞`.  The cap bound grows like `a` while the
barrier is a constant.  The threshold is

```
cap a excluded  ⇔  (√a − √2)² < k_certified
                ⇔  a < (√2 + √k_certified)².
```

With `k = 1.0793881` (N=40) the threshold is `6.018`; with `k = 1.0740303`
(N=24) it is `6.005`.  Both exclude only `a ≤ 6` (cap 7).  To exclude cap 9
(`a = 8`) one needs `k > 2`; to exclude cap 11 (`a = 10`) one needs
`k > (√10−√2)² = 3.372...`; and so on.  The barrier would have to grow with
`a`, which the holomorphic hierarchy cannot do (§4).

---

## 4. Saturation: the Gaussian feasible point (k ≤ 2)

Script: `scratch/erdos28_gaussian.py`.

Take `a_i` i.i.d. complex Gaussian with `E|a_i|² = c_i` and `E[a_i²] = 0`
(a standard Gaussian analytic function with the prescribed radial profile).
Then

`H_n[i,j] = E[a_i a_{n−i} \overline{a_j a_{n−j}}]`

is diagonal:

* `H_n[i,i] = c_i c_{n−i}` for `i ≠ n/2`;
* `H_n[n/2,n/2] = 2 c_{n/2}²`.

Consequences (checked for `N = 60`, i.e. `n,d ≤ 120`):

* `v_n^T H_n v_n = 2` for every n (the computation uses
  `∑_{i+j=n} c_i c_j = 1`, the coefficients of `(1−z)^{−1/2}`);
* for `d ≥ 1`, `C_d = diag(c_i c_{i+d}) ⪰ 0`; for `d = 0`,
  `C_0 = diag(c_i²) ⪰ 0`;
* the radial trace bound `∑_{n≤2N} s^n tr H_n ≤ 2/(1−s)` holds:
  the truncated sum is `14.98` against the bound `50`.

So the *infinite* fourth-order hierarchy is feasible with `k = 2`.  Therefore
`k_∞ ≤ 2`, and no amount of raising `N`, adding lags, or enlarging the
fourth-order matrices can certify `k > 2` — Gaussian moments satisfy the full
Lasserre hierarchy of the fourth-order problem.  The best possible conclusion
from this family of constraints is `limsup r ≥ ?`: the cap at `a=8` gives
`(√8−√2)² = 2`, which is not strictly below 2, so even the ideal `k_∞ = 2`
would not exclude cap 9.  Thus the fourth-order method is *provably* capped at
cap 7.

Clarification after the corrected transfer.  The SDP's `H_n` are the Gram
matrices of the coefficients of the **deleted** `f`; its raw anti-diagonal
fourth moment is already the centered `K=ν−μ²`, because the arc (which
carries `μ²`) has been removed.  The Gaussian point above has no deleted arc;
it is a feasible point of the *relaxation* defined by the PSD and lag
constraints alone.  Its role is only to show that the relaxation's optimum is
at most `2`; it does not represent a true basis and does not weaken the lower
bound `k ≥ 1.074` for the true class.  For cap 7 the true class has
`k ≤ 8−4√3 = 1.0718`, which is *below* the relaxation's lower bound — that is
the contradiction.

Higher-order (6th/8th moment) hierarchies are not covered by this particular
feasible point.  They add constraints on `r^{*p}` that the Gaussian profile
may or may not satisfy exactly; §5 A2 explains why the natural Gaussian
profile suggests the same finite ceiling, but that is not a verified
statement here.

A second, simpler obstruction: the cap inequality itself.  For any
`0 < b < a` and any `μ ∈ [b,a]`,

`(a−μ)(μ−b) = (√a−√b)² μ − (μ − √(ab))² ≤ (√a−√b)² μ`.

The two-point distribution `{b,a}` attains equality.  Hence the support of `r`
alone can never force a Fano factor larger than `(√a−√b)²`; a cap-dependent
improvement must use arithmetic information beyond the support.

---

## 5. Attacks

### A1. Cap-dependent SDP with support constraints

Idea: add `r ∈ {2,4,...,a}` (equivalently `(r−2)(a−r) ≥ 0`) to the moment
problem, and compute the optimal barrier `k(a)`.

Outcome: **obstructed by the moment problem.**  The SDP variables are
moments of the Taylor coefficients `a_i`, and `r` enters only through the
diagonal fourth moment.  The extremal distribution for fixed support is the
two-point law, which satisfies every polynomial moment inequality
`P(r) ≥ 0` implied by `2 ≤ r ≤ a` (by the spectral theorem for the
one-dimensional moment problem, or simply because it is supported in
`[2,a]`).  Since the two-point law attains the cap bound
`(a−μ)(μ−b)/μ`, no added support constraint can raise the bound.  The
numerical SDP at N=24 with the cap bound substituted reproduces
`k ≤ (√a−√2)²` exactly at the optimal `μ = √(2a)`.  A genuine cap-dependent
SDP would need variables for `r` itself and the convolution relation
`r = 1_A * 1_A`, which is not a moment constraint (see A2/A8).

Numerical confirmation (`scratch/erdos28_cap_sdp.py`): adding the single
constraint `k ≤ (√a−√2)²` to the N=24 SDP gives
`a=4,5` infeasible; `a=6` is at the exact boundary and SCS returns a
spurious "optimal" point at `k=1.0585` (below the exact certificate
`1.07403`, hence infeasible; SCS is unreliable within `2e−3` of the
boundary); `a=7,8,9,10` feasible (the unconstrained optimum `1.0741` is below
the bounds `1.5167, 2, 2.5147, 3.0557`).  The exact certificate, not the
solver status, is the authority at `a=6`.


### A2. Higher moments (6th/8th) and third-order additive energy

Idea: use `E|f(0)|^{2p}` and the `p`-fold convolution `r^{*p}`, or the
3-fold additive energy, to get a barrier that grows with the cap.

What is true: the `2p`-th moment of `F` is the squared `L²` norm of the
`p`-th power `F^p`, and `F^p = 1_A^{*(p−2)} * r` for `p ≥ 2` (with `F² = r`).
Under the θ-average,

`E|F(e^{iθ−t})|^{2p} = ∑_M |[z^M]F^p|² e^{−2tM}`,

so the hierarchy sees `1_A^{*(p−2)} * r`, not just `r`.  For `p=2` this is
`r`; for `p=3` it is `1_A * r = Σ_{a∈A} r(M−a)`, which can be as large as
`a·|A∩[0,M]| ~ a√M` and is **not controlled by the cap** on `r`.  The cap
`r ≤ a` therefore does not bound the 6th moment in any useful way; one would
need to model the set `A` itself (the 0/1 structure), which is the full
problem.  This is the precise reason the higher-moment hierarchy does not
yield a cap-dependent barrier from the support of `r` alone.

Outcome: **no cap-dependent improvement; the `k ≤ 2` Gaussian obstruction
survives.**  A third-order SDP with `r` variables and `r = 1_A*1_A` is
non-convex (bilinear in `1_A`); its Lasserre relaxation would need the 0/1
constraints, which is the full problem.

### A3. Generating function / Abel averaging

Setting `g(z) = F(z)`, `g² = ∑ r(n)z^n`.  Two exact identities:

* (parity/diagonal) `∑_{j odd} S_j(z) = g(z²) − P(z)`, where
  `S_j(z) = ∑_{r(n)=j} z^n`; hence odd levels have zero Abel density and
  `r(n) ≥ 2` off the diagonal.
* (even levels) `∑_{j even, j≥2} S_j(z) = 1/(1−z) − S_0(z) − g(z²) + P(z)`.
  Equivalently, for every n,
  `1_{r(n) even, r(n)≥2} = 1 − 1_{n∈E} − 1_{n even, n/2∈A}`.

The second identity is exact and uses only the 0/1 structure.  Linear
consequences are the level-density constraints `∑_{even} ℓ_j = 1−δ`,
`∑ j ℓ_j = μ`; the variance/disk argument adds the `L²` inequality.  What is
missing is a nonlinear use of the *indicator* identity.  Attempts:

* **Two-valued ansatz `r ∈ {2,a}` off the diagonal.**  Then
  `g² = 2/(1−z) + (a−2)G + H`, where `G` is the 0/1 series of the level
  `r=a` and `H` is supported on the diagonal `2A` (where `r` is odd).  The
  pole at `z=1` gives only `μ = 2+(a−2)ρ`, i.e. the two-point mean, no new
  constraint.  The mod-3 idea (evaluate at a primitive cube root `ζ`,
  multiply by `1−ζ`, reduce mod 3) *looks* like a contradiction (the left has
  zero constant term in `𝔽₃[ε]/(ε²)`, the right has 2), but it is invalid:
  `G(ζ)` and `H(ζ)` are Abel sums of divergent series, not convergent
  algebraic integers, and reduction mod 3 does not commute with Abel
  summation.  For a finite truncation the identity has boundary errors that
  do not vanish mod 3.  So the two-valued case reduces to the two-point
  extremal model already covered by the sharp support bound.
* **Eventually constant `r`.**  This is a theorem of Dirac (the
  representation function of an asymptotic basis of order 2 cannot be
  eventually constant); the Erdős–Fuchs/Dirac–Newman mean-square theorem is
  the L² ancestor of the lead's barrier (the average cannot approach a
  constant `c>0` in mean square).  Both give constant, not growing, lower
  bounds, so they do not help with larger caps.
* **Square the identity / multiply shifted copies.**  Gives the energy
  identity `∑ r(n)² = ∑ d(t)²` and the counting sandwich, already used; the
  `r(n)r(n+1)` correlation has only trivial bounds.


Outcome: **partial identities, no contradiction for bounded non-constant r.**

### A4. Finite/periodic analog (Ruzsa's number)

Facts (Ding–Li–Li–Niu–Zhao, arXiv:2606.11069; Li–Zhang, arXiv:2605.30922):
`R_m` is the least r such that some `A ⊆ ℤ/m` has `1 ≤ σ_A(n) ≤ r` for all n.
Ruzsa proved `R_m ≤ C`; Chen `R_m ≤ 288`; Ding–Zhao `R_m ≤ 192`;
numerically `R_m = 6` for `40 ≤ m ≤ 100` (conjecturally for all `m ≥ 40`).
So **cap-7 finite-group bases exist for every large m**.

Why this does not contradict the conjecture: a periodic set
`A = S + mℕ` with `S+S = ℤ/m` has `r_A(n) ~ n/m` in ℕ (the wraparound
solutions accumulate linearly), so `R_m` controls only the *compact* group,
not the archimedean growth.  More precisely, for `n < m` the integer
representations of `n` by `A` are exactly the pairs `(s,t) ∈ S²` with
`s+t = n`; the modular representations with `s+t = n+m` wrap around and do
**not** cover `n` as an integer.  A lift that avoids this would need periods
`k_s` with `k_s+k_t = (n−s−t)/m` for every covered `n`, a cocycle condition
that a single choice of representatives cannot satisfy for all `n`.  So the
Ruzsa sets give modular covers, not interval covers.  The finite analog is a
genuinely different problem.  It does show that no argument based only on
`A mod q` for a single `q` can exclude cap 7; the disk argument must use the
scale `t → 0`.

Outcome: **no contradiction; useful guard against mod-q-only arguments.**

### A5. Finite interval covers and compactness

Problem: for given g and L, find `S ⊆ [0,L]` with `[0,L] ⊆ S+S` and
`r_S(n) ≤ g` for all `n ≤ L`.  Complete backtracking
(`scratch/erdos28_finite.py`).

* g = 5: SAT for L ≤ 69, UNSAT at L = 70, matching the published cap-five
  endpoint 70.
* g = 7: SAT at L = 40, 60, 80, 100, 120, 150, 200, 300, 305, 310, 315, 320,
  325, 330, 331, 332, 333, 334, 335, 336, 337, 338 (found in 0.0s to 111s,
  with 20 to 1.22M search nodes).  The L=335–338 witnesses coincide (size 41,
  last 331).  Then SAT at 339–342 (one set, last 339; 3.28M nodes, 291s),
  at 343–346 (one set, last 337; 3.28M nodes, 293s), and at **347**
  (Cadical195 with proof, 552s; size 44, last 347).  The L=345 witness
  `{0,1,2,3,4,5,7,9,11,13,17,21,27,32,38,45,57,62,77,78,92,99,100,115,124,
  141,154,163,167,180,193,206,219,232,245,258,271,279,299,309,322,337}`
  covers [0,346] with first overflow at n=347, so 347 needed a different set;
  the L=347 witness is
  `{0,1,2,3,4,5,6,9,10,12,20,21,25,36,43,50,52,63,72,80,87,94,100,108,122,
  135,148,161,174,187,200,204,217,230,243,256,269,282,298,311,324,340,346,347}`,
  size 44.  Warm-starting Cadical from this witness then solved
  **every L = 348,...,364 in under one second each**, so the threshold is at
  least **365**.  L=365 is the first unresolved instance: the L=364 witness covers 365 but
  has `r(365)=12` (the step-13 block 122,135,...,282 plus small pairs), a
  much stronger overflow than the 347 transition (`r(347)=8`).  HiGHS MILP
  reached its 900 s limit with no primal solution; CP-SAT (16 workers)
  returned UNKNOWN at 1200 s; Cadical195 with proof ran for over 75 minutes
  without a verdict; a Cadical300/Glucose4/Maple portfolio, the warm-started
  climb, and a randomised DFS are still running.  No UNSAT is claimed.
  For reference, the L=120 witness is
  `S = {0,1,2,3,4,5,7,9,11,13,17,21,27,32,46,47,52,61,64,76,85,95,100,114,120}`,
  size 25, max ordered r = 7.  The deterministic search times out at
  `L = 350` (5·10^7 nodes, 4501 s) and `L = 500, 800, 1200` (2·10^7 nodes
  each, 1742–2659 s).  Inconclusive: timeout is not evidence of UNSAT.

A SAT encoding (`scratch/erdos28_sat.py`) replaces the DFS for the larger
cases.  Variables `x_a` and `y_{a,b}` (`a<b`), with `y ↔ x_a ∧ x_b`; the cap
7 on ordered representations is exactly "at most 3 off-diagonal unordered
pairs per sum" (4 off-diagonal pairs give 8 ordered, the diagonal adds 1 and
is free); coverage is one clause per n.  Validated at L=120 (SAT, size 24,
verified independently).  An independent MILP formulation
(`scratch/erdos28_milp.py`, HiGHS via `scipy.optimize.milp`) uses the same
variables with the three linear `y = x_a ∧ x_b` inequalities; validated at
L=120 (feasible, size 23, coverage and max 7 checked).  A CP-SAT formulation
(`scratch/erdos28_cpsat.py`, OR-Tools) uses `AddMultiplicationEquality` for
`y = x_a x_b` and native cardinality; it solves L=120 in 0.3 s.  L=365 is
running on the SAT, MILP and CP-SAT sides, together with complete and
randomised DFS; the HiGHS MILP reached its 900 s limit with no primal
solution, and the SAT proof solver exceeded one hour (see below).

Monotonicity (important).  If `S'` is a cap-g cover of `[0,L']`, then for any
`L ≤ L'` the set `S' ∩ [0,L]` is a cap-g cover of `[0,L]`: every
representation of `n ≤ L` uses elements `≤ n ≤ L`, and the cap is inherited.
Hence SAT(L') ⇒ SAT(L) for all `L ≤ L'`.  The feasible lengths form an
initial interval `{0,...,L*}` (or all of ℕ).  Therefore **UNSAT at a single L
proves the cap-g obstruction for every length ≥ L**, and the search is a
threshold search: test increasing L until UNSAT.  The lead's theorem (no
infinite cap-7 cover) is exactly `L* < ∞`; BCC's cap-7 theorem gives
finiteness non-effectively via compactness.  A computational UNSAT at, say,
L=350 would verify the cap-7 interval obstruction for all L ≥ 350 (modulo
trusting the SAT solver), a stronger finite statement than BCC's global
degree bound for this relaxed problem.

DRAT certificate pipeline (`scratch/erdos28_sat_proof.py`).  Cadical195 with
`with_proof=True` emits DRAT lines; the script writes the DIMACS CNF and the
proof, then runs `drat-trim.exe` (compiled from the upstream
`marijnheule/drat-trim` source, with `getc_unlocked` replaced by `getc` for
MinGW).  Validated on two known UNSAT cases:

* L=20, g=3: proof 203 lines / 1,866 bytes; drat-trim: VERIFIED, core 109 of
  602 clauses, 18 lemmas, 335 resolution steps, 0.055 s.
* L=70, g=5 (the published cap-five endpoint): proof 29,601 lines /
  949,728 bytes; drat-trim: VERIFIED, core 6,143 of 9,326 clauses, 7,915
  lemmas, 391,990 resolution steps, 0.178 s.

The proof files are checkable independently of the solver.  For the cap-7
threshold, L=331 is the current critical instance (SAT at 330); Cadical and a
portfolio (Cadical300/153, Glucose4, MapleChrono) are running.  If UNSAT, the
same pipeline emits the DRAT proof at L=331 and drat-trim verifies it; if the
proof is large, `drat-trim -l core.drat` / `-L core.lrat` extracts the core.


Compactness: if such `S_L` exist for arbitrarily large L, then a diagonal
subsequence converges on every finite prefix to `A ⊆ ℕ` with `A+A = ℕ` and
`r_A ≤ g` — a counterexample to Erdős 28.  Conversely, a counterexample gives
finite interval covers for all L (take prefixes; the sums up to L only use
elements up to L).  Hence **the finite interval-cover problem is equivalent
to the conjecture**, not a weakening.  The cap-7 search is therefore a direct
counterexample search; SAT through L=300 is evidence that the endpoint, if
finite, is not small, but proves nothing by itself.

Relation to Borwein–Choi–Chu.  Their `E(7)` computation uses the *global*
condition `max_i B_i ≤ 7` for all coefficients of `s_n²`, not only for
`i ≤ δ_n`; it is strictly stronger than the interval-cap condition above.
It proves `sup r ≥ 8` for everywhere-positive bases (max prefix length 41,
degree 328), but it does **not** directly bound the interval-cap endpoint.
The L=300 interval solution above has global maximum 14 at n=308, so it is
not globally capped; the relaxation is genuine.  The compactness equivalence
for the asymptotic conjecture uses the interval-cap version.

Logical note (important).  The interval-cap endpoint *is* finite, but only
non-effectively: if interval covers existed for all L, compactness would give
`A` with `A+A = ℕ` and `r_A ≤ 7` for **all** n, which is exactly an
everywhere-positive cap-7 basis, excluded by BCC Theorem 1.1.  So the SAT
results through L=330 cannot continue forever.  But this gives no explicit
bound (the endpoint may be enormous), and it does not give the asymptotic
statement: a finite edit of an asymptotic cap-7 basis raises the cap to
`7 + 2|F|`, which BCC's cap-7 theorem does not cover.  The lead's analytic
argument is the route to the asymptotic/density version; the finite search is
not a shortcut to the conjecture.

Precise scope of a finite UNSAT at L₀ (g=7).  It proves the cap-7 interval
obstruction at L₀ and, by monotonicity, at every L ≥ L₀.  Hence there is no
`A` with `A+A = ℕ` and `r_A ≤ 7` (an exact cap-7 basis): this is the
exact-basis cap-7 theorem of Borwein–Choi–Chu, re-proved without the
Abel/Taylor normalization.  For an *asymptotic* basis (`A+A` cofinite), the
finite edit `F ∪ A` has cap `7 + 2|F|`, so the `g=7` instance of
`R1.H1` does not by itself rule it out; the full `R1.H1` (all `g`) or the
lead's analytic transfer is still needed.  The Lean file
`research/Erdos28/FiniteMonotonicity.lean` formalizes the monotonicity step
(`restrict_cover`, `h1_of_no_cover`); it takes the absence of a cap-g cover at
`L₀` as a hypothesis, so the DRAT certificate is the external input.

Halving bound (BCC + truncation).  There is a second, self-contained route to
a finite cap-7 obstruction that avoids the SAT search.  Let `S` cover `[0,L]`
with `r_S(n) ≤ 7` for `n ≤ L`, put `M = ⌊L/2⌋` and `T = S ∩ [0,M]`.  Then
`T` covers `[0,M]` (a representation of `n ≤ M` uses only elements `≤ n ≤ M`),
and every sum of two elements of `T` is at most `2M ≤ L`, so `r_T(m) ≤ 7` for
**all** m.  Thus `T` is a globally capped cap-7 prefix.  If `δ = max T`, then
`M ≤ 2δ` (M itself is a sum of two elements of T, both ≤ δ).  BCC's E(7)
computation gives `δ ≤ 328` (largest degree 328).  Hence
`M ≤ 656`, so `L ≤ 2M+1 ≤ 1313`: the cap-7 interval threshold satisfies
`L* ≤ 1313` and **no cap-7 interval cover exists for L ≥ 1314**, using only
BCC's published computation.  This bounds the finite threshold and guarantees
the SAT search terminates at or before 1313.  It is a reduction of the
interval problem to the global (BCC) problem; for a fully self-contained
certificate one still wants the exact smaller threshold and its DRAT proof.





Outcome: **equivalence proved (informally); cap-7 SAT through 300; no
disproof (an infinite construction would be needed).**

### A6. Structural input linking r(n) and r(2n)

Identities:

* `r(2n) = ∑_a 1_A(a)1_A(2n−a)`; `r(2n)` is odd, and
  `(r(2n)−1)/2` counts off-diagonal 3-term APs centred at n∈A.
* `∑_n r(n)² = ∑_t d(t)²`, `d(t) = |A ∩ (A−t)|` (additive energy identity).
* `∑_n r(n)r(2n) = #{(a,b,c,d) ∈ A⁴ : 2(a+b) = c+d}`.
* `∑_n r(n)³ = ∑_{t,s} c(t,s)c(−t,−s)`, `c(t,s)=|A∩(A+t)∩(A+s)|`
  (corner counts).

Bounded `r` gives `∑ r² ≤ a∑r = a k²`, and Cauchy–Schwarz gives
`∑ r² ≥ k⁴/(2N)`; together these are exactly the counting sandwich, no new
constraint.  Third moments: `∑ r³ ≤ a∑r² ≤ a²k²` and
`∑r³ ≥ (∑r²)²/∑r ≥ k⁶/(4N²)`, again equivalent to `k² ≤ 2aN`.  The
`r(n)r(2n)` correlation has only the trivial bounds.  No inequality found
that separates bounded-`r` bases from the extremal two-point model.

Outcome: **all standard moment/energy identities reduce to the counting
sandwich; no new structural inequality.**

### A7. Tao's Cauchy–Schwarz asymmetry / lower-density toy

Tao's heuristic: a bounded-`r` basis would need `A` to behave like a random
set of size `~√(aN)` at every scale, with `r` Poisson of mean `~a`; covering
all n forces `a ≳ log N`, so the conjecture is plausible but the asymmetry
between `A+A` and `A−A` is not quantitative enough at the level of second
moments.  The `#749` lower-density toy (a basis with missing set of positive
lower density) is consistent with every second-moment bound; no implication
to the full problem was found in the time available.  The Li–Zhang
`δ < 7/32 ⇒ limsup > 5` and the lead's `δ < 0.00063 ⇒ limsup > 7` are the
quantitative versions; neither scales to `δ = 0` with a growing cap.

Outcome: **no new implication; the asymmetry is a heuristic, not an
inequality.**

### A8. 0/1 structure modulo p (Freshman's dream)

For every prime p, `g(z)^p ≡ g(z^p) (mod p)` in `𝔽_p[[z]]`.  Coefficientwise,

`r^{*p}(n) ≡ 1_{p | n, n/p ∈ A} (mod p)`.

For p=2 this is the parity/diagonal identity.  For p=3 it says
`(1_A * r)(n) ≡ 1_{3|n, n/3∈A} (mod 3)`.  Since `1_A * r` is a sum of
nonnegative terms, the congruence restricts its residue but not its size; no
contradiction was found.  Summing over n gives only `k^{2p} ≡ k (mod p)`,
which is Fermat-trivial.  Evaluating at roots of unity gives
`(∑_{a∈S} ζ^a)^p ≡ |S| (mod p)`, also weak.

Outcome: **no contradiction; the congruence is real but too weak.**

### A9. Level-density LP / variance LP

The Li–Zhang one-parameter LP uses `ℓ_j ≥ 0`, `∑ℓ_j = 1`, `ℓ_0 ≤ δ`,
`∑ jℓ_j = μ`, plus the `L¹/L²` inequality.  Its sharp constant for cap 5 is
`7/32`; the paper shows the one-parameter method cannot be improved beyond
that.  The disk/variance method is stronger (it uses the Taylor coefficients,
not just level densities) but its final cap step is the same two-point
optimisation.  A direct LP over the level densities with the cap `a` and the
variance constraint `Var ≤ (a−μ)(μ−b)` gives the same threshold
`(√a−√b)²`; no LP refinement changes it.

Outcome: **both known single-scale methods saturate at the same cap-7
boundary.**

### A10. Direct contradiction attempts

* Assume `r ≤ 7`, derive `k ≥ 1.074` and `k ≤ 1.0718`: this is the lead's
  proof (cap 7).
* Assume `r ≤ 9`: the cap bound is `2`; the Gaussian point shows the
  holomorphic hierarchy cannot exceed `2`; no contradiction.
* Assume `r ≤ a` with `a` growing: the only universal lower bound is
  constant; the cap bound grows; no contradiction.
* Try to force `r` to be nearly constant via the barrier at every scale:
  the barrier is a lower bound on the Fano factor, and the two-point model
  satisfies it at the optimal mean; no continuity argument closes.
* Try to rule out the two-point model by the singularity of
  `g² = 2/(1−z)+(a−2)G`: the equation is consistent with a 0/1 `g`; the
  Tauberian consequence is only the correct `√N` growth, not a contradiction.

Outcome: **no route past cap 7 found.**

---

## 5A. Full-target attacks F1–F8 (after the cap-7 theorem)

The detailed write-up with exact numbers is `scratch/erdos28_full_attacks.md`.
Summary of the eight materially different attacks on `limsup r = ∞`:

* **F1 (cap support in the SDP).** Support-only moment problem: the optimum
  is the two-point law, value `(√a−√b)²`; `1.074` beats it only for `a≤6`.
  The fourth-order relaxation is capped at `k≤2` by the Gaussian point.
* **F2 (sixth/eighth moments).** `E|f(0)|^6 ≍ t^{−1/2}` because
  `F³=1_A*r` has coefficients `≍|A|`; the ratio `E6/E4^{3/2} ≍ t^{−1/2}`
  diverges numerically (7.36, 12.16, 25.22 at `t=3e−3,1e−3,3e−4`).  No
  single normalization makes the fourth and sixth moments finite.
* **F3 (`r(n)` vs `r(2n)`).** The dilation correlation is
  `C/k²≈2.12–2.17` for the interval witnesses, near the coverage baseline,
  far below the cap; the trivial bounds give no growing inequality.
* **F4 (periodic/Ruzsa).** A periodic lift has positive density and
  `E|f(0)|²≍t^{−1/2}` (12.8→40.4); it is outside the zero-density profile
  class, so `R_m=6` cannot test the corrected profiles.
* **F5 (Erdős–Fuchs).** The cumulative average has residual `Θ(√N)`
  (numerically `1.42–1.49√N`), far above the `N^{1/4}log^{−1/2}` threshold;
  EF does not exclude a bounded-`r` basis.
* **F6 (cap-dependent centered fourth moment / 0/1 convolution).** The
  two-point law `r∈{2,g}` **is finitely realizable**: g=4 SAT at L=30,…,69
  and NONE at L=70 (exact threshold 69, matching the cap-five endpoint 70);
  g=6 SAT at L=30,35,40,45 (L=45 witness
  `{0,1,3,5,7,8,14,15,22,23,28,31,37,41}`, 26 twos and 11 sixes), timeout at
  50.  So the 0/1 convolution does not exclude the extremal law pointwise;
  the obstruction is global extension.  For g=6 the general cap-7 covers
  reach L≥365, far beyond the two-point L≥46, so the two-point law is not the
  extremal finite object for larger caps.
* **F7 (corrected: the cap-8 mean condition is interior).**  A counterexample
  needs `(8−μ)(μ−2)/μ ≥ 1.07403`, i.e. `μ ∈ (2.4835, 6.4425)`, not the
  extremes.  The earlier "outside" formulation was sign-reversed; the
  extreme-mean finite search is the wrong target (the general cap-8 covers
  have `μ≈5.1` in the interior and extend to L≥365).  Finite data:
  low-mean cap-8 covers exist at L=50–100 with `μ=2.35–2.48` (forbidden
  extremes); high branch `μ≥6.43` infeasible at L=20–40 (truncated mean).
  F7 does **not** yield `limsup r ≥ 9`.
* **F8 (precise obstruction).** Any proof of `limsup r=∞` must use a
  functional of the 0/1 convolution that is not a single-scale moment of `r`
  (nor a fixed-order Taylor moment of the deleted `f`).  The two candidates
  are a cross-scale inequality between Abel distributions at two scales, or a
  higher-order additive-energy/corner inequality seeing `1_A*r` without the
  divergent normalization.  Six F8 mechanisms were tried (two-point
  Abel-density path, third-order corner counts, centered sixth cumulant,
  root-of-unity level identity, difference positive-definiteness, two-point
  thresholds in `a`); none yields a growing barrier.

**No proof of `limsup r=∞` is claimed.**  The cap-7 theorem and the
paper-level transfer remain the verified partial result.

---

## 6. Recommendations

1. The cap-7 result should be stated and submitted as `limsup r ≥ 8` (or the
   density version), **not** as the full conjecture.  The exact target needs
   `limsup = ⊤`; the current argument gives only the lower bound 8.
2. The full target `limsup r = ∞` needs a genuinely new mechanism.  The
   eight attacks F1–F8 (`erdos28_full_attacks.md`) leave the following precise
   obstruction: the fourth-order hierarchy is capped at `k≤2` by the Gaussian
   relaxation; the support bound is maximized (and finitely realized) by the
   two-point law; the sixth/eighth moments see `1_A*r` and diverge like
   `t^{−1/2}`.  The next step is a cross-scale arithmetic inequality or a
   higher-order additive-energy/corner inequality that is not a single-scale
   moment.  The sharpest computational targets are the two-point thresholds
   (g=4: between 60 and 69; g=6: at least 46), not the general SDP.
3. The finite interval-cover problem is equivalent to the conjecture; a
   cap-7 endpoint computation would be a finite verification but is not
   currently feasible (SAT through L=300, search cost growing fast).
4. The exact certificate at N=24 is sufficient; N=40 gives a wider margin
   (`1.07939` vs `1.07180`) if a larger computation is acceptable.

---

## 7. Files

* `scratch/erdos28_cert.py` — SDP solve + exact rational certificate.
* `scratch/erdos28_cert_check.py` — primal-side check of the dual algebra.
* `scratch/erdos28_ksweep.py` — k_N sweep.
* `scratch/erdos28_gaussian.py` — Gaussian feasible point (k=2 obstruction).
* `scratch/erdos28_abel_transfer.md` — corrected paper-level Abel/Taylor
  transfer for asymptotic bases (profiles, arc/kernel constant 1, cap-7
  contradiction, scope).
* `scratch/erdos28_full_attacks.md` — eight full-target attacks F1–F8 and the
  precise surviving obstruction.
* `scratch/erdos28_twovalued.py` — two-valued 0/1 convolution search.
* `scratch/erdos28_cpsat_mean.py` — cap-8 covers with the truncated Abel-mean
  constraint (F7 correction).
* `scratch/erdos28_attacks.py`, `scratch/erdos28_attacks2.py` — higher-moment
  scaling, periodic lift, dilation correlation, EF error, support values.
* `scratch/erdos28_transfer_check.py` — numerical profile checks.
* `scratch/erdos28_finite.py` — finite interval-cover backtracking.
* `scratch/erdos28_profile_test.py` — second-moment profile computation.
* `scratch/erdos28_moment_test.py` — n-independence test of `v'Hv`.
* `research/Erdos28/Scope.lean` — checked Lean scope lemmas:
  `cap_six_sq : (√6−√2)² = 8−4√3`,
  `cap_six_lt_certified : 8−4√3 < 10739/10000`,
  `cap_seven_contradiction : k ≥ 10739/10000 → k ≤ (√6−√2)² → False`,
  `fano_support_le : (a−μ)(μ−b) ≤ (√a−√b)²μ`,
  `cap_exceeds_six : 2 ≤ a → 10739/10000 ≤ (√a−√2)² → 6 < a`,
  `even_cap_ge_eight : 6 < a → Even a → 8 ≤ a`.
  Compiles with only `propext, Classical.choice, Quot.sound`.
* `research/Erdos28/FiniteMonotonicity.lean` — checked Lean bridge:
  `restrict_cover` and `h1_of_no_cover` (no cap-g cover at `L₀` implies the
  `R1.H1` conclusion for this budget at every `L ≥ L₀`).
* `scratch/erdos28_sat.py` — SAT encoding of the cap-7 interval problem.
* `scratch/erdos28_milp.py` — MILP encoding (HiGHS) for cross-checking.
* `scratch/erdos28_sat_inc.py` — incremental threshold search.
* `scratch/erdos28_sat_proof.py` — DIMACS + DRAT proof emission and check.
* `scratch/drat-trim.c`, `scratch/drat-trim.exe` — upstream DRAT checker
  (source downloaded from `marijnheule/drat-trim`, `getc_unlocked` replaced
  by `getc` for MinGW).


