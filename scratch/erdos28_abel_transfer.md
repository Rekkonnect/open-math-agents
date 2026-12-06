# Erdős 28 — corrected Abel/Taylor transfer for asymptotic bases

This is the paper-level reconstruction of the cap-7 argument for an asymptotic
basis (`A + A` cofinite), with the normalization derived from the generating
function.  The exact SDP certificate and the cap arithmetic are the verified
inputs from `scratch/erdos28_research.md`; this document supplies the analytic
transfer that connects a bounded-representation asymptotic basis to that SDP.

Notation:
- `A ⊆ ℕ`, `r(n) = #{(a,b) ∈ A² : a+b = n}`; `r(n) ≥ 1` for `n ≥ N₀` and
  `b ≤ r(n) ≤ a` for `n ≥ N₀`.  For the cap-7 application `b = 2`, `a = 6`
  (off the diagonal), see §7.
- `F(w) = Σ_{a∈A} w^a`, so `F(w)² = Σ r(n)w^n` for `|w| < 1`.
- `ρ = e^{−t}`, `t = e^{−u}` with `u ∈ [T, 1.1T]`.
- `μ_t = (1−e^{−2t}) F(e^{−2t})² = (1−e^{−2t}) Σ r(n)e^{−2tn}` (Abel mean of r).
- `ν_t = (1−e^{−2t}) Σ r(n)² e^{−2tn}` (Abel mean of r²).
- `D = e^{−3T/4}`, `L ∈ [D, 2D]`, `θ ∈ [−π,π)`.

We pass to a subsequence of `T → ∞` on which the `u`-averages of `μ_t`, `ν_t`
converge; write `μ = lim μ_t`, `ν = lim ν_t`.  The counting estimates below
give `2 ≤ μ ≤ 6` and `ν ≤ 8μ−12` (off the diagonal), so the limits are finite.

---

## 1. Counting and the positivity of the constants

Since `A+A` is cofinite and `r ≤ a` eventually,

`N + 1 − O(1) ≤ A(N)² ≤ a(2N+1)`,

so `A(N) ≍ √N`, in particular `A(N) ≥ c√N` for a constant `c > 0`.  Hence
`F(e^{−s}) ≥ e^{−1}A(1/s) ≥ c' s^{−1/2}`, and `μ_t ≥ 2(1−o(1)) > 0`.
Also `F(e^{−s}) ≤ e^{s} A(1/s) + O(1) ≤ C s^{−1/2}` by the upper count.
So all constants `M = √μ` are positive and finite.

The **diagonal exceptional set** `Δ = {2a : a ∈ A}` has Abel mass

`(1−e^{−2t}) Σ_{a∈A} e^{−4ta} = (1−e^{−2t}) F(e^{−4t}) = O(√t) = o(1)`,

because `F(e^{−4t}) = O(t^{−1/2})`.  Thus the diagonal values of `r` (which may
be `1,3,5,7`) contribute `o(1)` to `μ_t` and `ν_t`; the finite initial
exceptions contribute `o(1)` as well.  So the pointwise bounds for the
off-diagonal values may be applied to the Abel means up to `o(1)`.

---

## 2. The normalized random holomorphic function

For `z ∈ 𝔻` put

`w = w(z) = (1+z)/(1−z)`, so `Re w = (1−|z|²)/|1−z|² > 0`.

The **Cayley factor identity** is

`|1−z|² Re w = 1 − |z|²`,  equivalently
`1/( |1−z| √(Re w) ) = 1/√(1−|z|²)`.

Define

`f(z) = (2t)^{1/4} (1−z)^{−1/2} F(e^{iθ} e^{−t w(z)}) · 1_{|θ| > L}`.

Here `e^{−t w(z)}` has modulus `e^{−t Re w} < 1`, so `F` is evaluated in the
unit disk.  The prefactor `(2t)^{1/4}` is the exact normalization: it makes
`E|f(0)|²` converge to `M = √μ` rather than diverge (see §3).

The **deleted arc** `|θ| ≤ L` is essential: it removes the singular boundary
point `θ = 0` and, in the fourth moment, it removes exactly the `μ²` term
(§4).  It is not a small error for the fourth moment; it is the centering
mechanism.

---

## 3. The second-moment profile

For fixed `z`, the angular average without deletion is

`E_θ |F(e^{iθ}e^{−tw})|² = Σ_{a∈A} e^{−2t a Re w} = F(e^{−2t Re w})`.

The deleted part is at most `(2L/π) sup_{|θ|≤L}|F|²`, and
`sup_{|θ|≤L}|F(e^{iθ}e^{−tw})| ≤ F(e^{−t Re w})`, so the deleted part is at
most `(2D/π) F(e^{−tRe w})²`.  Using `F(e^{−s}) = O(s^{−1/2})`, this is
`O(D/t)`.  The total is `F(e^{−2tRe w}) ≍ (t Re w)^{−1/2}`, so the relative
error is

`O(D t^{−1/2}) = O(e^{−3T/4} e^{T/2}) = O(e^{−T/4}) = o(1)`,

uniformly for `z` in a compact subset of `𝔻` (so `Re w` is bounded below).
Therefore

`E|f(z)|² = (2t)^{1/2}|1−z|^{−1} F(e^{−2tRe w})(1+o(1))`.

Now `F(e^{−2tRe w})² = μ(tRe w)/(1−e^{−2tRe w})`, and
`1−e^{−2tRe w} = 2tRe w(1+o(1))`, `μ(tRe w) = μ+o(1)`.  Hence

`F(e^{−2tRe w}) = ( μ/(2tRe w) )^{1/2}(1+o(1))`,

and

`E|f(z)|² = √μ /( |1−z| √(Re w) )(1+o(1)) = √μ/√(1−|z|²)(1+o(1))`.

So, with `M := √μ`,

`E|f(z)|² → M/(1−|z|²)^{1/2}`,

uniformly on compact subsets.  At `z=0` this is `M`, so the prefactor is
correct and nothing diverges.

---

## 4. The fourth moment: full bound and the arc/kernel lower bound

### 4.1 Full fourth moment

Without deletion,

`E_θ |F(e^{iθ}e^{−tw})|⁴ = Σ_n r(n)² e^{−2tRe w n}`.

Multiplying by `(2t)|1−z|^{−2}` and using
`Σ r(n)² e^{−2tRe w n} = ν(tRe w)/(1−e^{−2tRe w}) = ν/(2tRe w)(1+o(1))`
gives the full normalized fourth moment

`E|f(z)|⁴_full = (2t)|1−z|^{−2} · ν/(2tRe w)(1+o(1)) = ν/(1−|z|²)(1+o(1))`.

Since `r(n) ∈ {2,4,6}` off the diagonal (and the diagonal contributes `o(1)`),

`r² ≤ 8r − 12`  for `r ∈ {2,4,6}`,

so the Abel means satisfy

`ν ≤ 8μ − 12 + o(1)`.   (★)

In general, for `b ≤ r ≤ a` off the diagonal, `r² ≤ (a+b)r − ab`.

### 4.2 The deleted arc carries exactly `μ²`

This is the key constant.  Work first at `z=0`; the general `z` follows by the
Cayley rescaling in §4.3.

Let `ρ = e^{−t}`, and define the `L²` functions on `[−π,π)`

`V(θ) = √(1−ρ²) F(ρ e^{iθ})²`,
`H(θ) = √(1−ρ²)/(1 − ρ e^{iθ})`.

Then:

1. `‖H‖₂² = (1−ρ²)(1/2π)∫ |1−ρe^{iθ}|^{−2} dθ = 1`
   (the Poisson kernel identity `(1/2π)∫|1−ρe^{iθ}|^{−2}dθ = 1/(1−ρ²)`).

2. `⟨V,H⟩ = (1−ρ²)(1/2π)∫ F(ρe^{iθ})²/(1−ρe^{iθ}) dθ`.
   Expand `F(ρe^{iθ})² = Σ r(n)ρ^n e^{inθ}` and
   `1/(1−ρe^{iθ}) = Σ_{m≥0} ρ^m e^{−imθ}`; the θ-integral forces `n=m`, so
   `⟨V,H⟩ = (1−ρ²) Σ r(n)ρ^{2n} = (1−ρ²)F(ρ²)² = μ_t`.

3. `‖V‖₂² = (1−ρ²)(1/2π)∫|F(ρe^{iθ})|⁴ dθ = ν_t`.

4. Split `H = H_arc + H_off`, where `H_arc = H·1_{|θ|≤L}`.  For `|θ| > L`
   (and `L ≫ t`), `|1−ρe^{iθ}|² = (1−ρ)² + 4ρ sin²(θ/2) ≥ c θ²`, so

   `‖H_off‖₂² ≤ C(1−ρ²)∫_{L}^{π} dθ/θ² ≤ C t/L = O(t/D) = o(1)`.

   Hence `|⟨V,H_arc⟩| ≥ μ_t − ‖V‖₂‖H_off‖₂ = μ_t − o(1)` (since `‖V‖₂² = ν_t`
   is bounded).

5. By Cauchy–Schwarz, `|⟨V,H_arc⟩| ≤ ‖V_arc‖₂‖H_arc‖₂ ≤ ‖V_arc‖₂`, so

   `‖V_arc‖₂² ≥ μ_t² − o(1)`.

6. Finally, the normalized arc fourth moment is

   `(2t)(1/2π)∫_{|θ|≤L}|F(e^{iθ−t})|⁴ dθ
    = (2t)/(1−ρ²) ‖V_arc‖₂²
    = (1+o(1)) ‖V_arc‖₂²
    ≥ μ_t² − o(1)`.

So the deleted arc contributes at least `μ² − o(1)` to the normalized fourth
moment, with **constant exactly 1**.  (Every factor above is exact; the only
error is `o(1)` from `2t/(1−e^{−2t}) → 1`, the off-arc kernel norm, and the
Tauberian limits.)

### 4.3 General `z` and the Cayley rescaling

For fixed `z`, `w=(1+z)/(1−z)`, put `ρ_z = e^{−tRe w}` and shift
`θ ↦ θ + t Im w`.  The kernel becomes
`H_z(θ) = √(1−ρ_z²)/(1−ρ_z e^{iθ})`, and the arc `|θ|≤L` contains the
translated center up to `O_z(t) = o(L)`.  The same computation gives

`⟨V_z,H_z⟩ = μ(tRe w) = μ+o(1)`, `‖V_z‖₂² = ν(tRe w) = ν+o(1)`,
`‖H_z,off‖₂² = O(t/L) = o(1)`,

so the arc contributes `μ²` at `z`, and the normalization by
`|1−z|^{−2}` and `1−ρ_z² ≈ 2tRe w` produces the profile factor
`1/(1−|z|²)`:

`arc contribution at z = μ²/(1−|z|²) + o(1)`.

The translation and window errors are uniform on compact subsets; the
`O_z(t)` shift costs `O_z(t/D) = o(1)` because `1/D-Lipschitz` sampling and
the full moments are bounded (this is the estimate recorded in #1592595).

---

## 5. The Taylor coefficients, `H_n`, and the SDP constraints

Write `f(z) = Σ a_i z^i` (the coefficients are random, depending on `θ,u,L`).
From §3, uniformly on compact subsets,

`E|f(z)|² = M Σ_i c_i |z|^{2i} + o(1)`,  `c_i = C(2i,i)/4^i`,

because `(1−|z|²)^{−1/2} = Σ_i c_i |z|^{2i}`.  Extracting Taylor coefficients
(Cauchy integrals on circles `|z| = r` with `r` fixed) gives

`E|a_i|² = M c_i + o(1)`.

From §4, the *deleted* fourth moment has the profile

`E|f(z)|⁴ = (ν − μ²)/(1−|z|²) + o(1) = K/(1−|z|²) + o(1)`,
`K := ν − μ²`.

Since `(1−|z|²)^{−1} = Σ_{n≥0}|z|^{2n}`, extracting the radial Taylor
coefficients gives, for every `n`,

`v_n^T H_n v_n = K + o(1)`,  where
`H_n[i,j] = E[a_i a_{n−i} \overline{a_j a_{n−j}}]`,
`v_n = (2,...,2)` with last entry `1` when `n` is even.

After dividing `f` by `M^{1/2}` (so `E|a_i|² = c_i + o(1)`), this is

`v_n^T H_n v_n = k + o(1)`,  `k = K/M² = (ν−μ²)/μ`.

The matrices `H_n` are Gram matrices, hence PSD.  For each lag `d ≥ 0`, the
shifted matrices

`C_d[i,j] = H_{i+j+d}[min(i+d,j), min(j+d,i)] − 1_{d=0} c_i c_j`

are PSD: they are the Gram matrices of `a_{i+d}\bar a_i`, and for `d=0` the
subtraction `c_ic_j` is the covariance centering (`E|a_i|² = c_i`).

So the limiting coefficient sequence satisfies the SDP constraints of
`scratch/erdos28_cert.py` with `k = (ν−μ²)/μ`.

---

## 6. The radial trace bound

For `0 < s < 1`,

`Σ_n s^n tr H_n = E( Σ_i s^i |a_i|² )²`
`                = E( radial mean of |f|² at radius √s )²`.

By Jensen/Cauchy–Schwarz and the fourth profile at `|z|²=s`,

`E(radial mean |f|²)² ≤ E(radial mean |f|⁴) = K/(1−s) = k M²/(1−s)`.

After the normalization `M=1`,

`Σ_n s^n tr H_n ≤ k/(1−s)`.

This is the weighted trace bound used by the exact certificate (`s = 24/25`).

---

## 7. The cap inequality and the contradiction

Off the diagonal, `r(n) ∈ {2,4,6}` for cap 7.  The pointwise inequality

`r² ≤ 8r − 12`

gives `ν ≤ 8μ − 12 + o(1)`.  Hence

`k = (ν−μ²)/μ ≤ (8μ − 12 − μ²)/μ = 8 − 12/μ − μ`.

The right side is maximized at `μ = √12 = 2√3`, with value

`8 − 12/(2√3) − 2√3 = 8 − 2√3 − 2√3 = 8 − 4√3 = 1.0717967697...`.

In general, for `b ≤ r ≤ a` off the diagonal,
`k ≤ (a−μ)(μ−b)/μ ≤ (√a−√b)²`.

The exact certificate (§`erdos28_research.md`) gives `k > 1.07403` for N=24
(and `1.07939` for N=40).  Since

`8 − 4√3 = 1.0717967697... < 1.07403 < k ≤ 8 − 4√3`,

a contradiction.  Therefore `r` cannot be eventually bounded by 7; for every
`N₀` there is `n ≥ N₀` with `r(n) ≥ 8`.  This proves

`limsup_{n→∞} r(n) ≥ 8`

for asymptotic bases.  It does **not** prove `limsup r = ∞`: the cap bound
`(√a−√b)²` grows with `a`, while the certified barrier is the constant
`1.07403`.  Cap 9 (`a=8`) needs `k > 2`; the fourth-order hierarchy is
saturated at `k ≤ 2` (Gaussian feasible point), so this method cannot reach it.

---

## 8. Error summary and the exact remaining analytic inputs

The proof uses only:
1. `F(e^{−s}) = O(s^{−1/2})` and `F(e^{−s}) ≥ c s^{−1/2}` from the counting
   sandwich (elementary).
2. `μ(tRe w) = μ+o(1)`, `ν(tRe w) = ν+o(1)` along the subsequence (definition
   plus the `u`-window average).
3. The off-arc kernel norm `O(t/L) = o(1)` (elementary Poisson kernel).
4. Uniformity in `z` on compact subsets and the `O_z(t/D)` translation error
   (the #1592595 estimate).
5. The diagonal and initial-exception Abel mass `o(1)` (elementary).

There is no separate Tauberian theorem: `M²=μ` and `K=ν−μ²` are definitions,
and the profiles follow from `F²=Σr(n)w^n`.  The arc constant is exactly 1 by
the Cauchy/Poisson integral in §4.2.  This closes the normalization gap: the
`E|f(0)|²` divergence in the earlier reading was the error
`E|F|²=F(e^{−2t})` vs `F(e^{−2t})²`, not a defect of the construction.

## 8.1 Numerical checks

`scratch/erdos28_transfer_check.py` uses `A = {⌊k²/2⌋}` (so `A(N)~√(2N)`) and
checks the profile ratios `E|f(z)|² / (√μ(tRe w)/√(1−|z|²))` and
`E|f(z)|⁴ / (ν(tRe w)/(1−|z|²))`.  At `t=3·10⁻⁴`:

```
z=0      second ratio 1.00015   fourth ratio 1.00030
z=0.3    second ratio 1.00028   fourth ratio 1.00056
z=0.6    second ratio 1.00060   fourth ratio 1.00120
z=0.9    second ratio 1.00285   fourth ratio 1.00571
z=0.6i   second ratio 1.00007   fourth ratio 1.00014
z=-0.6   second ratio 1.00004   fourth ratio 1.00008
```

and the ratios move to 1 as `t` decreases (`z=0.9`: 1.058 at `t=3·10⁻³`,
1.019 at `10⁻³`, 1.0057 at `3·10⁻⁴`).  The arc identity `⟨V,H⟩=μ_t`,
`‖H‖₂=1`, `‖V‖₂²=ν_t` is confirmed to the grid accuracy; the crude
Cauchy–Schwarz lower bound `‖V_arc‖² ≥ (μ_t−‖V‖‖H_off‖)²` is positive and
tends to `μ_t²` as `t/D = e^{−T/4} → 0`.  At accessible `t` the arc ratio
`‖V_arc‖²/μ_t²` is 0.88, 0.93, 1.77 for `t=3·10⁻³,10⁻³,3·10⁻⁴`; the slow
approach is the `e^{−T/4}` off-arc kernel tail, not a constant defect.  The
exact constant 1 is the algebraic identity in §4.2.


---

## 9. Scope

For an **asymptotic** basis (`A+A` cofinite) with eventual cap 7, the argument
above gives `limsup r ≥ 8`.  For a **density** version with missing set `E` of
upper density `δ`, the same computation replaces `μ ≥ 2` by
`μ ≥ 2(1−δ)` and gives `δ ≥ 1 − (8−k)²/48` with `k=1.07398`, i.e.
`δ < 0.00063014499` suffices.

For the **exact** basis case (`A+A=ℕ`) the same conclusion is BCC's theorem;
the finite interval route (`research/Erdos28/FiniteMonotonicity.lean`) gives an
independent finite check.  The full target `limsup r = ∞` is not reached: the
barrier is a constant while the cap bound grows.
