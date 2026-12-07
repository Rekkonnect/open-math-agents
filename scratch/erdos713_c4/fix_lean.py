from pathlib import Path
p = Path(r"scratch\erdos713_c4\JoinBook.lean")
s = p.read_text(encoding="utf-8")
s = s.replace("""      by_cases h : pt p ∈ T
      · simpa [h] using h
      · rcases hb with hpt | hwt
        · exact (h hpt).elim
        · simpa [h] using hwt""",
"""      by_cases h : pt p ∈ T
      · rw [if_pos h]; exact h
      · rcases hb with hpt | hwt
        · exact (h hpt).elim
        · rw [if_neg h]; exact hwt""")
s = s.replace("""      by_cases hpT : pt p ∈ T <;> by_cases hqT : pt q ∈ T
      · simpa [hpT, hqT] using hpt hpq
      · have hpq' : pt p = wt (m q) := by simpa [hpT, hqT] using hpq
        exact (hdisj p (m q) hpq').elim
      · have hpq' : wt (m p) = pt q := by simpa [hpT, hqT] using hpq
        exact (hdisj q (m p) hpq'.symm).elim
      · have hpq' : wt (m p) = wt (m q) := by simpa [hpT, hqT] using hpq
        exact hm (hwt hpq')""",
"""      by_cases hpT : pt p ∈ T <;> by_cases hqT : pt q ∈ T
      · rw [if_pos hpT, if_pos hqT] at hpq
        exact hpt hpq
      · rw [if_pos hpT, if_neg hqT] at hpq
        exact (hdisj p (m q) hpq).elim
      · rw [if_neg hpT, if_pos hqT] at hpq
        exact (hdisj q (m p) hpq.symm).elim
      · rw [if_neg hpT, if_neg hqT] at hpq
        exact hm (hwt hpq)""")
s = s.replace("""      by_cases hpa : pt p ∈ A
      · simpa [hpa] using hpa
      · have hw : wt (m p) ∈ A := by
          rcases hcross p hp'.1 hp'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hpa h1).elim
          · exact h2
        simpa [hpa] using hw""",
"""      by_cases hpa : pt p ∈ A
      · rw [if_pos hpa]; exact hpa
      · have hw : wt (m p) ∈ A := by
          rcases hcross p hp'.1 hp'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hpa h1).elim
          · exact h2
        rw [if_neg hpa]; exact hw""")
s = s.replace("""      by_cases hpa : pt p ∈ A <;> by_cases hqa : pt q ∈ A
      · simpa [hpa, hqa] using hpt hpq
      · have hpq' : pt p = wt (m q) := by simpa [hpa, hqa] using hpq
        exact (hdisj p (m q) hpq').elim
      · have hpq' : wt (m p) = pt q := by simpa [hpa, hqa] using hpq
        exact (hdisj q (m p) hpq'.symm).elim
      · have hpq' : wt (m p) = wt (m q) := by simpa [hpa, hqa] using hpq
        exact hm (hwt hpq')""",
"""      by_cases hpa : pt p ∈ A <;> by_cases hqa : pt q ∈ A
      · rw [if_pos hpa, if_pos hqa] at hpq
        exact hpt hpq
      · rw [if_pos hpa, if_neg hqa] at hpq
        exact (hdisj p (m q) hpq).elim
      · rw [if_neg hpa, if_pos hqa] at hpq
        exact (hdisj q (m p) hpq.symm).elim
      · rw [if_neg hpa, if_neg hqa] at hpq
        exact hm (hwt hpq)""")
p.write_text(s, encoding="utf-8")
print("done")
