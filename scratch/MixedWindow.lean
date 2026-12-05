import Mathlib
import FormalConjectures.ErdosProblems.«41»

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

end Erdos41MixedWindows
