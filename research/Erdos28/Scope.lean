/-
ErdÅ‘s 28 â€” scope arithmetic for the Abel/Taylor cap-7 barrier.

These lemmas isolate the exact constants in the final step of the
Taylor-moment argument.  They are independent of the analytic transfer: given

  (barrier)  k â‰¥ 10739/10000          (SDP dual certificate, `k = K/MÂ²`)
  (cap)      k â‰¤ (âˆša âˆ’ âˆšb)Â²           (b â‰¤ r â‰¤ a eventually, b = 2)

the lemmas show that only even caps `a â‰¤ 6` (i.e. eventual cap 7) are excluded.
The function `(âˆš2 + âˆšk)Â²` is the exact cap threshold; it grows without bound,
so no fixed `k` excludes every cap.  The companion script
`scratch/erdos28_gaussian.py` shows that the full holomorphic moment hierarchy
is feasible with `k = 2`, so the method cannot even reach the `a = 8` threshold
`(âˆš8 âˆ’ âˆš2)Â² = 2`.

Credit: this file is a scope lemma, not a proof of ErdÅ‘s 28.
-/
import Mathlib

open Real

namespace Erdos28Scope

/-- `(âˆš6 âˆ’ âˆš2)Â² = 8 âˆ’ 4âˆš3`, the cap-7 threshold. -/
theorem cap_six_sq : (Real.sqrt 6 - Real.sqrt 2) ^ 2 = 8 - 4 * Real.sqrt 3 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : â„) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h6]
  nlinarith

/-- The cap-7 threshold is strictly below the certified barrier constant. -/
theorem cap_six_lt_certified : 8 - 4 * Real.sqrt 3 < (10739 : â„) / 10000 := by
  have h3 : (1732 : â„) / 1000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hnum : 8 - 4 * ((1732 : â„) / 1000) < 10739 / 10000 := by norm_num
  nlinarith

/-- The final contradiction step: a barrier `k â‰¥ 10739/10000` together with the
cap-7 variance bound `k â‰¤ (âˆš6 âˆ’ âˆš2)Â²` is impossible. -/
theorem cap_seven_contradiction (k : â„)
    (hcert : (10739 : â„) / 10000 â‰¤ k)
    (hcap : k â‰¤ (Real.sqrt 6 - Real.sqrt 2) ^ 2) : False := by
  have h1 := cap_six_lt_certified
  have h2 := cap_six_sq
  nlinarith

/-- For any support `0 â‰¤ b â‰¤ a`, the Fano factor bound is at most
`(âˆša âˆ’ âˆšb)Â²`; the difference is the perfect square `(Î¼ âˆ’ âˆš(ab))Â²`. -/
theorem fano_support_le (a b mu : â„) (hb : 0 â‰¤ b) (hba : b â‰¤ a) :
    (a - mu) * (mu - b) â‰¤ (Real.sqrt a - Real.sqrt b) ^ 2 * mu := by
  have ha : 0 â‰¤ a := le_trans hb hba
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

/-- The cap threshold: if `2 â‰¤ a` and `(âˆša âˆ’ âˆš2)Â²` reaches the certified
barrier then `a > 6`.  Contrapositive: every even cap `a â‰¤ 6` is excluded. -/
theorem cap_exceeds_six (a : â„) (ha2 : 2 â‰¤ a)
    (h : (10739 : â„) / 10000 â‰¤ (Real.sqrt a - Real.sqrt 2) ^ 2) : 6 < a := by
  by_contra hgt
  have hle : a â‰¤ 6 := le_of_not_gt hgt
  have hmono : (Real.sqrt a - Real.sqrt 2) ^ 2 â‰¤ (Real.sqrt 6 - Real.sqrt 2) ^ 2 := by
    have h1 : Real.sqrt a â‰¤ Real.sqrt 6 := Real.sqrt_le_sqrt hle
    have h2 : Real.sqrt 2 â‰¤ Real.sqrt a := Real.sqrt_le_sqrt ha2
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg 2]
  have hlt := cap_six_lt_certified
  have hsq := cap_six_sq
  nlinarith

/-- Natural-number form of the scope statement: an even cap that can survive
the barrier is at least 8.  (In the argument `a` is the maximum of the even
values of `r`, so `a = 6` is cap 7.) -/
theorem even_cap_ge_eight (a : â„•) (ha : 6 < a) (heven : Even a) : 8 â‰¤ a := by
  obtain âŸ¨m, rflâŸ© := heven
  omega

end Erdos28Scope

