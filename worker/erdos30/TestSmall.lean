import FormalConjectures.ErdosProblems.«30»

example : IsSidon (({1} : Finset ℕ) : Set ℕ) := by
  decide

example : IsSidon (({1} : Finset ℕ) : Set ℕ) := by
  simp [IsSidon]

#check @Real.real_sqrt_lt_nat_sqrt_succ
#check @Real.nat_sqrt_le_real_sqrt
#check mul_div_cancel₀
