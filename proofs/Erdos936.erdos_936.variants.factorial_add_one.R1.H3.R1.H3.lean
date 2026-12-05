import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1
import Mathlib

/-!
# Erdos936 step: the radical of `n!` is at most the primorial of `n`

The prime factors of `n!` are exactly the primes at most `n`: a prime divides
`n!` iff it is at most `n`. That is `Nat.primesLE n`, whose product is the
primorial by `primorial_eq_prod_primesLE`.
-/

theorem OMA.solution :
    OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H3 := by
  intro n
  have hset : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      exact ⟨hp.dvd_factorial.mp hdvd, hp⟩
    · rintro ⟨hpn, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hpn, Nat.factorial_ne_zero n⟩
  rw [hset]
  exact (primorial_eq_prod_primesLE n).ge
