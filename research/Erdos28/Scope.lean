/-
Erdős 28 — scope arithmetic for the Abel/Taylor cap-7 barrier.

These lemmas isolate the exact constants in the final step of the
Taylor-moment argument.  They are independent of the analytic transfer: given

  (barrier)  k ≥ 10739/10000          (SDP dual certificate, `k = K/M²`)
  (cap)      k ≤ (√a − √b)²           (b ≤ r ≤ a eventually, b = 2)

the lemmas show that only even caps `a ≤ 6` (i.e. eventual cap 7) are excluded.
The function `(√2 + √k)²` is the exact cap threshold; it grows without bound,
so no fixed `k` excludes every cap.  The companion script
`scratch/erdos28_gaussian.py` shows that the full holomorphic moment hierarchy
is feasible with `k = 2`, so the method cannot even reach the `a = 8` threshold
`(√8 − √2)² = 2`.

Credit: this file is a scope lemma, not a proof of Erdős 28.
-/
import Mathlib

open Real

namespace Erdos28Scope

/-- `(√6 − √2)² = 8 − 4√3`, the cap-7 threshold. -/
theorem cap_six_sq : (Real.sqrt 6 - Real.sqrt 2) ^ 2 = 8 - 4 * Real.sqrt 3 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h6]
  nlinarith

/-- The cap-7 threshold is strictly below the certified barrier constant. -/
theorem cap_six_lt_certified : 8 - 4 * Real.sqrt 3 < (10739 : ℝ) / 10000 := by
  have h3 : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hnum : 8 - 4 * ((1732 : ℝ) / 1000) < 10739 / 10000 := by norm_num
  nlinarith

/-- The final contradiction step: a barrier `k ≥ 10739/10000` together with the
cap-7 variance bound `k ≤ (√6 − √2)²` is impossible. -/
theorem cap_seven_contradiction (k : ℝ)
    (hcert : (10739 : ℝ) / 10000 ≤ k)
    (hcap : k ≤ (Real.sqrt 6 - Real.sqrt 2) ^ 2) : False := by
  have h1 := cap_six_lt_certified
  have h2 := cap_six_sq
  nlinarith

/-- For any support `0 ≤ b ≤ a`, the Fano factor bound is at most
`(√a − √b)²`; the difference is the perfect square `(μ − √(ab))²`. -/
theorem fano_support_le (a b mu : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    (a - mu) * (mu - b) ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * mu := by
  have ha : 0 ≤ a := le_trans hb hba
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 * mu - (a - mu) * (mu - b)
      = (mu - Real.sqrt (a * b)) ^ 2 := by
    have ha' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
    rw [hab]
    ring_nf
    rw [ha', hb']
    ring
  nlinarith [sq_nonneg (mu - Real.sqrt (a * b))]

/-- The centered fourth-moment cap step.  If `ν ≤ (a+b)μ − ab` (the pointwise
bound `r² ≤ (a+b)r − ab`), then the deleted/centered ratio
`(ν − μ²)/μ` is at most `(√a − √b)²`. -/
theorem centered_cap_bound (a b mu nu : ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (hmu : 0 < mu) (hnu : nu ≤ (a + b) * mu - a * b) :
    (nu - mu ^ 2) / mu ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := by
  rw [div_le_iff₀ hmu]
  have h1 : nu - mu ^ 2 ≤ (a + b) * mu - a * b - mu ^ 2 := by linarith
  have h2 : (a + b) * mu - a * b - mu ^ 2 = (a - mu) * (mu - b) := by ring
  have h3 := fano_support_le a b mu hb hba
  nlinarith

/-- The cap-7 contradiction from the corrected transfer's moment inputs:
`2 ≤ μ` (off-diagonal support), `ν ≤ 8μ−12` (the pointwise bound
`r² ≤ 8r−12`), and the exact certificate `(ν−μ²)/μ ≥ 10739/10000`.
This is the checked algebraic endpoint of `erdos28_abel_transfer.md`. -/
theorem cap_seven_from_moments (mu nu : ℝ) (hmu2 : 2 ≤ mu)
    (hnu : nu ≤ 8 * mu - 12)
    (hcert : (10739 : ℝ) / 10000 ≤ (nu - mu ^ 2) / mu) : False := by
  have hmu : 0 < mu := by linarith
  have hcap : (nu - mu ^ 2) / mu ≤ (Real.sqrt 6 - Real.sqrt 2) ^ 2 := by
    apply centered_cap_bound 6 2 mu nu (by norm_num) (by norm_num) hmu
    linarith
  exact cap_seven_contradiction ((nu - mu ^ 2) / mu) hcert hcap

/-- The cap threshold: if `2 ≤ a` and `(√a − √2)²` reaches the certified
barrier then `a > 6`.  Contrapositive: every even cap `a ≤ 6` is excluded. -/
theorem cap_exceeds_six (a : ℝ) (ha2 : 2 ≤ a)
    (h : (10739 : ℝ) / 10000 ≤ (Real.sqrt a - Real.sqrt 2) ^ 2) : 6 < a := by
  by_contra hgt
  have hle : a ≤ 6 := le_of_not_gt hgt
  have hmono : (Real.sqrt a - Real.sqrt 2) ^ 2 ≤ (Real.sqrt 6 - Real.sqrt 2) ^ 2 := by
    have h1 : Real.sqrt a ≤ Real.sqrt 6 := Real.sqrt_le_sqrt hle
    have h2 : Real.sqrt 2 ≤ Real.sqrt a := Real.sqrt_le_sqrt ha2
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg 2]
  have hlt := cap_six_lt_certified
  have hsq := cap_six_sq
  nlinarith

/-- Natural-number form of the scope statement: an even cap that can survive
the barrier is at least 8.  (In the argument `a` is the maximum of the even
values of `r`, so `a = 6` is cap 7.) -/
theorem even_cap_ge_eight (a : ℕ) (ha : 6 < a) (heven : Even a) : 8 ≤ a := by
  obtain ⟨m, rfl⟩ := heven
  omega

end Erdos28Scope
