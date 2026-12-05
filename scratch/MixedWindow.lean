import Mathlib
import FormalConjectures.ErdosProblems.«41»
import OMAReductions.R_Erdos41_erdos_41_R1

/-! Signed differences of marked triples in a B₃ set. -/

namespace Erdos241SignedTriples

open Finset

def UniqueTripleSums (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂

def signedTriple (t : ℕ × ℕ × ℕ) : ℤ := (t.1 : ℤ) + t.2.1 - t.2.2

/-- Mark the negative entry and order the two positive entries to remove their symmetry. -/
def markedTriples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter fun t => t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1

theorem signedTriple_injective (A : Finset ℕ) (hA : UniqueTripleSums A) :
    Set.InjOn signedTriple (markedTriples A : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨a, b, c⟩ hx ⟨a', b', c'⟩ hy heq
  have hxmem : (a, b, c) ∈ markedTriples A := hx
  have hymem : (a', b', c') ∈ markedTriples A := hy
  have hx' : a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a < b ∧ c ≠ a ∧ c ≠ b := by
    simpa [markedTriples, and_assoc] using hxmem
  have hy' : a' ∈ A ∧ b' ∈ A ∧ c' ∈ A ∧ a' < b' ∧ c' ≠ a' ∧ c' ≠ b' := by
    simpa [markedTriples, and_assoc] using hymem
  obtain ⟨ha, hb, hc, hab, hca, hcb⟩ := hx'
  obtain ⟨ha', hb', hc', hab', hca', hcb'⟩ := hy'
  change (a : ℤ) + b - c = (a' : ℤ) + b' - c' at heq
  have hadd : a + b + c' = a' + b' + c := by omega
  let m₁ : Multiset ℕ := {a, b} + {c'}
  let m₂ : Multiset ℕ := {a', b'} + {c}
  have hm₁ : ∀ x ∈ m₁, x ∈ A := by
    intro x hx
    rcases (show x = a ∨ x = b ∨ x = c' from by simpa [m₁, or_assoc] using hx) with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc'
  have hm₂ : ∀ x ∈ m₂, x ∈ A := by
    intro x hx
    rcases (show x = a' ∨ x = b' ∨ x = c from by simpa [m₂, or_assoc] using hx) with rfl | rfl | rfl
    · exact ha'
    · exact hb'
    · exact hc
  have hsum : m₁.sum = m₂.sum := by simpa [m₁, m₂, Nat.add_assoc] using hadd
  have hmul : m₁ = m₂ := hA m₁ m₂ (by simp [m₁]) (by simp [m₂]) hm₁ hm₂ hsum
  have hcm : c ∈ m₁ := by rw [hmul]; simp [m₂]
  have hcc : c = c' := by simpa [m₁, hca, hcb] using hcm
  subst c'
  have hpairs : ({a, b} : Multiset ℕ) = {a', b'} := add_right_cancel hmul
  have hmatch : a = a' ∨ a = b' := by
    have hh : a ∈ ({a', b'} : Multiset ℕ) := by rw [← hpairs]; simp
    simpa using hh
  have hmatch' : a' = a ∨ a' = b := by
    have hh : a' ∈ ({a, b} : Multiset ℕ) := by rw [hpairs]; simp
    simpa using hh
  have hfst : a = a' := by omega
  have hsnd : b = b' := by omega
  exact Prod.ext hfst (Prod.ext hsnd rfl)

theorem card_signed_image (A : Finset ℕ) (hA : UniqueTripleSums A) :
    ((markedTriples A).image signedTriple).card = (markedTriples A).card :=
  card_image_of_injOn (signedTriple_injective A hA)

/-- Each integer in a chosen interval accommodates at most one marked signed triple. -/
theorem interval_capacity (A : Finset ℕ) (hA : UniqueTripleSums A) (l u : ℤ) :
    ((markedTriples A).filter fun t => signedTriple t ∈ Icc l u).card ≤ (Icc l u).card := by
  let S := (markedTriples A).filter fun t => signedTriple t ∈ Icc l u
  have hsub : (S : Set (ℕ × ℕ × ℕ)) ⊆ (markedTriples A : Set (ℕ × ℕ × ℕ)) :=
    show S ⊆ markedTriples A from filter_subset _ _
  rw [show ((markedTriples A).filter fun t => signedTriple t ∈ Icc l u) = S from rfl,
    ← card_image_of_injOn ((signedTriple_injective A hA).mono hsub)]
  apply card_le_card
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp ht).2

end Erdos241SignedTriples

/-! A simultaneous capacity constraint for signed triple sums. -/

namespace Erdos41MixedWindows

open Finset Erdos241SignedTriples

/-- Signed translates from different windows share one budget even when the
prefix and width used for each window differ. -/
theorem mixed_window_budget {ι : Type*} (A : Finset ℕ)
    (hA : Erdos41.NtupleCondition (A : Set ℕ) 3) (I : Finset ι)
    (P B : ι → Finset ℕ) (inside : ∀ i ∈ I, P i ⊆ A ∧ B i ⊆ A)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (below : ∀ i ∈ I, ∀ p ∈ P i, ∀ a ∈ B i, p < a)
    (L W : ι → ℕ) (N : ℕ) (hN : ∀ i ∈ I, L i + W i ≤ N)
    (prefix_bound : ∀ i ∈ I, ∀ p ∈ P i, p ≤ L i)
    (width : ∀ i ∈ I, ∀ a ∈ B i, ∀ b ∈ B i, b - a ≤ W i) :
    ∑ i ∈ I, (P i).card * (B i).card.choose 2 ≤ N := by
  classical
  let Q (i : ι) := ((B i) ×ˢ (B i)).filter fun p => p.1 < p.2
  let S := I.sigma fun i => (P i) ×ˢ Q i
  let mark (x : Sigma fun _ : ι => ℕ × (ℕ × ℕ)) : ℕ × ℕ × ℕ :=
    (x.2.1, x.2.2.2, x.2.2.1)
  have hm (x) (hx : x ∈ S) : x.1 ∈ I ∧ x.2.1 ∈ P x.1 ∧
      x.2.2.1 ∈ B x.1 ∧ x.2.2.2 ∈ B x.1 ∧ x.2.2.1 < x.2.2.2 := by
    simpa [S, Q, and_assoc] using hx
  have hmark (x) (hx : x ∈ S) : mark x ∈ markedTriples A := by
    obtain ⟨hi, hp, ha, hb, hab⟩ := hm x hx
    have hpa := below _ hi _ hp _ ha
    exact by simpa [mark, markedTriples, and_assoc] using
      And.intro ((inside _ hi).1 hp) (And.intro ((inside _ hi).2 hb)
        ⟨(inside _ hi).2 ha, hpa.trans hab, hpa.ne', hab.ne⟩)
  have huniq : UniqueTripleSums A := fun a b ha hb pa pb hs => hA a b pa pb ha hb hs
  have hs : S.card ≤ (Icc (1 : ℤ) (N : ℤ)).card := by
    apply card_le_card_of_injOn (signedTriple ∘ mark)
    · intro x hx
      obtain ⟨hi, hp, ha, hb, hab⟩ := hm x hx
      have h1 := prefix_bound _ hi _ hp
      have h2 := width _ hi _ ha _ hb
      have h3 := hN _ hi
      apply mem_Icc.mpr
      change 1 ≤ (x.2.1 : ℤ) + x.2.2.2 - x.2.2.1 ∧
        (x.2.1 : ℤ) + x.2.2.2 - x.2.2.1 ≤ N
      omega
    · intro x hx y hy he
      have hmxy := signedTriple_injective A huniq (hmark x hx) (hmark y hy) he
      obtain ⟨hxi, _, hxa, _, _⟩ := hm x hx
      obtain ⟨hyi, _, hya, _, _⟩ := hm y hy
      have hca : x.2.2.1 = y.2.2.1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hmxy
      have hcb : x.2.2.2 = y.2.2.2 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) hmxy
      have hcp : x.2.1 = y.2.1 := by
        have h := congrArg (fun t : ℕ × ℕ × ℕ => t.1) hmxy
        exact h
      have hei : x.1 = y.1 := by
        by_contra hn
        exact disjoint_left.mp (disj _ hxi _ hyi hn) hxa (hca ▸ hya)
      exact Sigma.ext hei (heq_of_eq (Prod.ext hcp (Prod.ext hca hcb)))
  calc
    _ = S.card := by simp [S, Q, card_product_filter_lt]
    _ ≤ (Icc (1 : ℤ) (N : ℤ)).card := hs
    _ = N := by simp [Int.card_Icc]

#print axioms mixed_window_budget

/-- Two-point form: a prefix of height `L` and a tail block in `(L,N]` share the
integer budget `N`. -/
theorem two_point_capacity (S : Finset ℕ)
    (hS : Erdos41.NtupleCondition (S : Set ℕ) 3) (L N : ℕ) (hLN : L ≤ N) :
    (S.filter (fun x => x ≤ L)).card *
      ((S.filter (fun x => L < x ∧ x ≤ N)).card.choose 2) ≤ N := by
  classical
  let P : Finset ℕ := S.filter (fun x => x ≤ L)
  let B : Finset ℕ := S.filter (fun x => L < x ∧ x ≤ N)
  have hbudget := mixed_window_budget (A := S) hS (I := ({()} : Finset Unit))
    (fun _ => P) (fun _ => B)
    (by intro i hi; constructor <;> simp [P, B])
    (by intro i hi j hj hne; simp at hne)
    (by intro i hi p hp a ha; simp only [P, B, Finset.mem_filter] at hp ha; omega)
    (fun _ => L) (fun _ => N - L) N
    (by intro i hi; show L + (N - L) ≤ N; omega)
    (by intro i hi p hp; simp only [P, Finset.mem_filter] at hp; exact hp.2)
    (by intro i hi a ha b hb; simp only [B, Finset.mem_filter] at ha hb; omega)
  simpa [P, B] using hbudget

/-- For a finite set of positive integers, every prescribed prefix count is attained
by some cut. -/
lemma exists_prefix_card (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) (m : ℕ)
    (hm : m ≤ S.card) :
    ∃ L, (S.filter (fun x => x ≤ L)).card = m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · refine ⟨0, ?_⟩
    rw [Finset.card_eq_zero]
    exact Finset.filter_false_of_mem (fun x hx => by
      have := hpos x hx
      omega)
  · have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hmpos hm)
    let M := S.max' hne
    have hM : ∀ x ∈ S, x ≤ M := fun x hx => Finset.le_max' S x hx
    have hex : ∃ L, m ≤ (S.filter (fun x => x ≤ L)).card := by
      refine ⟨M, ?_⟩
      rw [Finset.filter_true_of_mem (fun x hx => hM x hx)]
      exact hm
    have hLspec : m ≤ (S.filter (fun x => x ≤ Nat.find hex)).card := Nat.find_spec hex
    have hLmin : ∀ k < Nat.find hex, ¬ m ≤ (S.filter (fun x => x ≤ k)).card :=
      fun k hk => Nat.find_min hex hk
    have hg0 : (S.filter (fun x => x ≤ 0)).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.filter_false_of_mem (fun x hx => by
        have := hpos x hx
        omega)
    have hfindpos : 0 < Nat.find hex := by
      rw [Nat.find_pos hex]
      intro h0
      omega
    have hprev : (S.filter (fun x => x ≤ Nat.find hex - 1)).card < m := by
      by_contra h
      exact hLmin (Nat.find hex - 1) (Nat.sub_one_lt (Nat.ne_of_gt hfindpos))
        (Nat.le_of_not_lt h)
    have hsub : S.filter (fun x => x ≤ Nat.find hex) ⊆
        insert (Nat.find hex) (S.filter (fun x => x ≤ Nat.find hex - 1)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      rw [Finset.mem_insert]
      by_cases hxL : x = Nat.find hex
      · exact Or.inl hxL
      · right
        simp only [Finset.mem_filter]
        exact ⟨hx.1, by omega⟩
    have hcard := Finset.card_le_card hsub
    have hins : (insert (Nat.find hex) (S.filter (fun x => x ≤ Nat.find hex - 1))).card ≤
        (S.filter (fun x => x ≤ Nat.find hex - 1)).card + 1 := Finset.card_insert_le ..
    have : (S.filter (fun x => x ≤ Nat.find hex)).card ≤ m := by omega
    exact ⟨Nat.find hex, le_antisymm this hLspec⟩

/-- The finite two-point capacity in counting form: for a finite B₃ set of positive
integers below `N`, every split `m + (|S|-m)` satisfies `m * C(|S|-m,2) ≤ N`. -/
theorem finite_capacity_bound (S : Finset ℕ)
    (hS : Erdos41.NtupleCondition (S : Set ℕ) 3)
    (hpos : ∀ x ∈ S, 0 < x) (N : ℕ) (hN : ∀ x ∈ S, x ≤ N) :
    ∀ m : ℕ, m ≤ S.card → m * ((S.card - m).choose 2) ≤ N := by
  classical
  intro m hm
  rcases eq_or_lt_of_le hm with hEq | hLt
  · rw [← hEq]
    simp
  · obtain ⟨L, hL⟩ := exists_prefix_card S hpos m hm
    have hLN : L ≤ N := by
      by_contra h
      have hfilter : S.filter (fun x => x ≤ L) = S :=
        Finset.filter_true_of_mem (fun x hx => by
          have := hN x hx
          omega)
      rw [hfilter] at hL
      omega
    have htail : (S.filter (fun x => L < x ∧ x ≤ N)).card = S.card - m := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ≤ L)
      have hnot : S.filter (fun x => ¬ x ≤ L) = S.filter (fun x => L < x ∧ x ≤ N) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hxnot⟩
          exact ⟨hxS, by omega, hN x hxS⟩
        · rintro ⟨hxS, hxlt, _⟩
          exact ⟨hxS, by omega⟩
      rw [hnot, hL] at hsplit
      omega
    have hcap := two_point_capacity S hS L N hLN
    rw [hL, htail] at hcap
    exact hcap

/-- Capacity form for the counting function of an arbitrary B₃ set. -/
theorem count_capacity (A : Set ℕ) (hA : Erdos41.NtupleCondition A 3) (N : ℕ) :
    ∀ m : ℕ, m ≤ (A ∩ Set.Icc 1 N).ncard →
      m * (((A ∩ Set.Icc 1 N).ncard - m).choose 2) ≤ N := by
  classical
  intro m hm
  let S := (Finset.Icc 1 N).filter (fun x => x ∈ A)
  have hScard : (A ∩ Set.Icc 1 N).ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [S]
    tauto
  have hSB : Erdos41.NtupleCondition (S : Set ℕ) 3 := by
    intro I J hI hJ hcardI hcardJ hsum
    apply hA I J
    · intro x hx
      exact (Finset.mem_filter.mp (hI x hx)).2
    · intro x hx
      exact (Finset.mem_filter.mp (hJ x hx)).2
    · exact hcardI
    · exact hcardJ
    · exact hsum
  have hpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have hle : ∀ x ∈ S, x ≤ N := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hcap := finite_capacity_bound S hSB hpos N hle m (by omega)
  rw [hScard]
  exact hcap

/-- Three-point specialization of the shared budget: two cuts add a second
prefix/block term. -/
theorem three_point_capacity (S : Finset ℕ)
    (hS : Erdos41.NtupleCondition (S : Set ℕ) 3)
    (L₁ L₂ N : ℕ) (h₁₂ : L₁ ≤ L₂) (h₂N : L₂ ≤ N) :
    (S.filter (fun x => x ≤ L₁)).card *
        ((S.filter (fun x => L₁ < x ∧ x ≤ L₂)).card.choose 2) +
      (S.filter (fun x => x ≤ L₂)).card *
        ((S.filter (fun x => L₂ < x ∧ x ≤ N)).card.choose 2) ≤ N := by
  classical
  let P : Fin 3 → Finset ℕ := fun i =>
    if i = 0 then ∅
    else if i = 1 then S.filter (fun x => x ≤ L₁)
    else S.filter (fun x => x ≤ L₂)
  let B : Fin 3 → Finset ℕ := fun i =>
    if i = 0 then S.filter (fun x => x ≤ L₁)
    else if i = 1 then S.filter (fun x => L₁ < x ∧ x ≤ L₂)
    else S.filter (fun x => L₂ < x ∧ x ≤ N)
  let Lh : Fin 3 → ℕ := fun i => if i = 0 then 0 else if i = 1 then L₁ else L₂
  let W : Fin 3 → ℕ := fun i => if i = 0 then L₁ else if i = 1 then L₂ - L₁ else N - L₂
  have hbudget := mixed_window_budget (A := S) hS (I := (Finset.univ : Finset (Fin 3)))
    P B
    (by
      intro i hi
      fin_cases i <;> simp [P, B])
    (by
      intro i hi j hj hne
      fin_cases i <;> fin_cases j <;> simp_all [B]
      all_goals
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_filter] at hx hy
        omega)
    (by
      intro i hi p hp a ha
      fin_cases i <;> simp [P, B] at hp ha ⊢ <;> omega)
    Lh W N
    (by
      intro i hi
      fin_cases i <;> simp [Lh, W] <;> omega)
    (by
      intro i hi p hp
      fin_cases i <;> simp [P, Lh] at hp ⊢ <;> omega)
    (by
      intro i hi a ha b hb
      fin_cases i <;> simp [B, W] at ha hb ⊢ <;> omega)
  rw [Fin.sum_univ_three] at hbudget
  simpa [P, B] using hbudget

/-- For any `c` with `c^3 > 27/2`, there are arbitrarily large `k` for which the
asymptotic two-point demand exceeds the budget `k^3`. -/
lemma exists_large_k (c : ℝ) (hc : 0 < c) (hc3 : (27/2 : ℝ) < c^3) (N₀ : ℕ) :
    ∃ k : ℕ, N₀ ≤ k ∧ 0 < k ∧ 100 < c * k ∧
      (c * k / 3 - 1) * (2 * c * k / 3 - 1)^2 > 2 * (k : ℝ)^3 := by
  have hd : 0 < c^3 - 27/2 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max (100 / c) (max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ))))
  have hkpos : 0 < k := by
    have : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  have hk1 : (100:ℝ) / c < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : (6 * c^2) / (c^3 - 27/2) < k :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk3 : (100:ℝ) < k := by
    have h1 : (100:ℝ) ≤ max 100 (N₀ : ℝ) := le_max_left _ _
    have h2 : max 100 (N₀ : ℝ) ≤ max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ)) :=
      le_max_right _ _
    have h3 : max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ)) ≤
        max (100 / c) (max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ))) :=
      le_max_right _ _
    exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hk
  have hk4 : (N₀ : ℝ) < k := by
    have h1 : (N₀ : ℝ) ≤ max 100 (N₀ : ℝ) := le_max_right _ _
    have h2 : max 100 (N₀ : ℝ) ≤ max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ)) :=
      le_max_right _ _
    have h3 : max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ)) ≤
        max (100 / c) (max ((6 * c^2) / (c^3 - 27/2)) (max 100 (N₀ : ℝ))) :=
      le_max_right _ _
    exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hk
  have hk4n : N₀ < k := by exact_mod_cast hk4
  have hck : (100:ℝ) < c * k := by
    rw [div_lt_iff₀ hc] at hk1
    nlinarith
  have hdk : 6 * c^2 < (c^3 - 27/2) * k := by
    rw [div_lt_iff₀ hd] at hk2
    nlinarith
  have hdu : 6 * c^3 < (c^3 - 27/2) * (c * k) := by
    have hmul := mul_lt_mul_of_pos_right hdk hc
    nlinarith
  have hpoly : (c * k / 3 - 1) * (2 * c * k / 3 - 1)^2 > 2 * (k : ℝ)^3 := by
    have hu : (100:ℝ) < c * k := hck
    have hmain : c^3 * (((c*k) - 3) * (2*(c*k) - 3)^2) > 2 * 27 * (c*k)^3 := by
      have hexp : ((c*k) - 3) * (2*(c*k) - 3)^2 =
          4*(c*k)^3 - (24*(c*k)^2 - 45*(c*k) + 27) := by ring
      rw [hexp]
      have h5 : c^3 * (4*(c*k)^3 - (24*(c*k)^2 - 45*(c*k) + 27)) =
          4*c^3*(c*k)^3 - c^3*(24*(c*k)^2 - 45*(c*k) + 27) := by ring
      rw [h5]
      have hlin : 24*(c*k)^2 - 45*(c*k) + 27 < 24*(c*k)^2 := by nlinarith
      have h2 : c^3 * (24*(c*k)^2 - 45*(c*k) + 27) < c^3 * (24*(c*k)^2) :=
        mul_lt_mul_of_pos_left hlin (pow_pos hc 3)
      have h3 : c^3 * (24*(c*k)^2) < 4*(c^3 - 27/2)*(c*k)^3 := by
        have hpos : (0:ℝ) < (c*k)^2 := by positivity
        have hmul := mul_lt_mul_of_pos_right hdu hpos
        nlinarith
      have h4 : c^3 * (24*(c*k)^2 - 45*(c*k) + 27) < 4*(c^3 - 27/2)*(c*k)^3 :=
        lt_trans h2 h3
      have h6 : 4*c^3*(c*k)^3 - c^3*(24*(c*k)^2 - 45*(c*k) + 27) >
          4*c^3*(c*k)^3 - 4*(c^3 - 27/2)*(c*k)^3 := by linarith
      have h7 : 4*c^3*(c*k)^3 - 4*(c^3 - 27/2)*(c*k)^3 = 54*(c*k)^3 := by ring
      linarith
    have hcub : (c*k)^3 = c^3 * (k:ℝ)^3 := by ring
    have hdiv : c^3 * (((c*k) - 3) * (2*(c*k) - 3)^2) =
        27 * c^3 * ((c*k/3 - 1) * (2*c*k/3 - 1)^2) := by ring
    rw [hdiv, hcub] at hmain
    nlinarith
  exact ⟨k, le_of_lt hk4n, hkpos, hck, hpoly⟩

/-- The two-point capacity forces the liminf of the cubic-root density to be at
most `(27/2)^(1/3)`. -/
theorem liminf_le_cube_root_const (A : Set ℕ)
    (hA : Erdos41.NtupleCondition A 3) (hinf : A.Infinite) :
    Filter.atTop.liminf (fun N : ℕ =>
      ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) ≤
      Real.rpow (27/2) (1/3) := by
  classical
  by_contra hnot
  push_neg at hnot
  obtain ⟨c, hc0, hclim⟩ := exists_between hnot
  have hc : 0 < c := lt_trans (Real.rpow_pos_of_pos (by norm_num) (1/3)) hc0
  have hc3 : (27/2 : ℝ) < c^3 := by
    let r : ℝ := Real.rpow (27/2) (1/3)
    have hroot : r^3 = 27/2 := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 27/2)]
      norm_num
    have hroot_nonneg : (0:ℝ) ≤ r := Real.rpow_nonneg (by norm_num) _
    have hlt : r < c := by
      dsimp [r]
      exact hc0
    have hpow : r^3 < c^3 :=
      pow_lt_pow_left₀ (a := r) (b := c) (n := 3) hlt hroot_nonneg (by norm_num)
    linarith
  let r : ℕ → ℝ := fun N =>
    ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)
  have hb : Filter.atTop.IsBoundedUnder (· ≥ ·) r := by
    apply Filter.isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards with N
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ)^(1/3 : ℝ) < (A ∩ Set.Icc 1 N).ncard := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hclim hb, Filter.eventually_gt_atTop 0]
      with N hN hNpos
    have hroot : (0:ℝ) < (N : ℝ)^(1/3 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hNpos) _
    exact (lt_div_iff₀ hroot).mp hN
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨k, hkge, hkpos, hck, hpoly⟩ := exists_large_k c hc hc3 N₀
  let N := k ^ 3
  have hNge : N₀ ≤ N := hkge.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  have hrootN : (N : ℝ)^(1/3 : ℝ) = (k : ℝ) := by
    dsimp [N]
    rw [Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0:ℝ) ≤ (k:ℝ))]
    norm_num
  have hlow := hN₀ N hNge
  rw [hrootN] at hlow
  let a := (A ∩ Set.Icc 1 N).ncard
  let m := ⌊c * k / 3⌋₊
  have hm_le : m ≤ a := by
    have hm_floor : (m:ℝ) ≤ c * k / 3 := Nat.floor_le (by positivity)
    have ha : (m:ℝ) < (a:ℝ) := by
      have : c * (k:ℝ) < (a:ℝ) := hlow
      nlinarith
    exact_mod_cast le_of_lt ha
  have hcap := count_capacity A hA N m (by simpa [a] using hm_le)
  have htail : (2 * c * k / 3 : ℝ) < ((a - m : ℕ) : ℝ) := by
    have hm_floor : (m:ℝ) ≤ c * k / 3 := Nat.floor_le (by positivity)
    have ha : c * (k:ℝ) < (a:ℝ) := hlow
    have hsub : ((a - m : ℕ) : ℝ) = (a:ℝ) - m := by
      rw [Nat.cast_sub hm_le]
    rw [hsub]
    linarith
  have hchoose : (((a - m).choose 2 : ℕ) : ℝ) ≥ (2 * c * k / 3 - 1)^2 / 2 := by
    have hcast : (((a - m).choose 2 : ℕ) : ℝ) =
        ((a - m : ℕ) : ℝ) * (((a - m : ℕ) : ℝ) - 1) / 2 :=
      Nat.cast_choose_two ℝ (a - m)
    rw [hcast]
    have ht : (1:ℝ) ≤ 2 * c * k / 3 := by linarith
    have hy : (2 * c * k / 3 : ℝ) < ((a - m : ℕ) : ℝ) := htail
    nlinarith [sq_nonneg (((a - m : ℕ) : ℝ) - (2 * c * k / 3))]
  have hm_gt : c * k / 3 - 1 < (m:ℝ) := by
    have := Nat.lt_floor_add_one (c * k / 3)
    linarith
  have hfirst_nonneg : (0:ℝ) ≤ c * k / 3 - 1 := by linarith
  have hprod : (k:ℝ)^3 < (m:ℝ) * (((a - m).choose 2 : ℕ) : ℝ) := by
    have hbase : (c * k / 3 - 1) * ((2 * c * k / 3 - 1)^2 / 2) ≤
        (m:ℝ) * (((a - m).choose 2 : ℕ) : ℝ) := by
      apply mul_le_mul
      · exact le_of_lt hm_gt
      · exact hchoose
      · positivity
      · exact Nat.cast_nonneg m
    have hpoly' : (k:ℝ)^3 < (c * k / 3 - 1) * ((2 * c * k / 3 - 1)^2 / 2) := by
      nlinarith [hpoly]
    linarith
  have hbudget : (m:ℝ) * (((a - m).choose 2 : ℕ) : ℝ) ≤ (k:ℝ)^3 := by
    have := hcap
    dsimp [N] at this
    norm_num at this ⊢
    exact_mod_cast this
  linarith

open Filter in
/-- The target is equivalent to excluding a positive liminf not exceeding the
capacity constant `(27/2)^(1/3)`.  This is a genuine reduction: the capacity
bound removes every larger positive liminf. -/
theorem erdos_41_iff_no_small_positive_liminf :
    (type_of% @Erdos41.erdos_41) ↔
      ∀ A : Set ℕ, Erdos41.NtupleCondition A 3 → A.Infinite →
        ¬ (0 < Filter.atTop.liminf (fun N : ℕ =>
              ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) ∧
           Filter.atTop.liminf (fun N : ℕ =>
              ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) ≤
             Real.rpow (27/2) (1/3)) := by
  constructor
  · intro h A hA hinf hpos
    have hzero := h A hA hinf
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos.1
  · intro h A hA hinf
    have hle := liminf_le_cube_root_const A hA hinf
    have hnn : 0 ≤ Filter.atTop.liminf (fun N : ℕ =>
        ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) := by
      apply Filter.le_liminf_of_le
        (OMA.R_Erdos41_erdos_41_R1.upper_ratio A hA)
      exact Eventually.of_forall fun N =>
        div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_contra hne
    exact h A hA hinf ⟨lt_of_le_of_ne hnn (Ne.symm hne), hle⟩

end Erdos41MixedWindows

#print axioms Erdos41MixedWindows.finite_capacity_bound
#print axioms Erdos41MixedWindows.count_capacity
#print axioms Erdos41MixedWindows.exists_large_k
#print axioms Erdos41MixedWindows.liminf_le_cube_root_const

#print axioms Erdos41MixedWindows.erdos_41_iff_no_small_positive_liminf

#print axioms Erdos41MixedWindows.three_point_capacity
