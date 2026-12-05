import FormalConjectures.ErdosProblems.«41»

/-!
# Signed sums and difference windows for infinite B₃ sets

Uncancelled signed triples are unique after ordering their positive entries. Counting their
images in translated intervals gives a uniform sparsity bound for positive differences.
-/

namespace Erdos41

/-- In an uncancelled signed sum the negative summand is uniquely determined.
Ordering the two positive summands gives uniqueness of the entire triple. -/
theorem uncancelled_signed_triple_injective {A : Set ℕ} (hA : NtupleCondition A 3)
    {x y z u v w : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hxy : x ≤ y) (huv : u ≤ v) (hzx : z ≠ x) (hzy : z ≠ y)
    (hs : (x : ℤ) + y - z = (u : ℤ) + v - w) : x = u ∧ y = v ∧ z = w := by
  let I : Multiset ℕ := x ::ₘ y ::ₘ w ::ₘ 0
  let J : Multiset ℕ := u ::ₘ v ::ₘ z ::ₘ 0
  have hIJ : I = J := by
    apply hA I J
    · simpa [I] using And.intro hx (And.intro hy hw)
    · simpa [J] using And.intro hu (And.intro hv hz)
    · simp [I]
    · simp [J]
    · simp [I, J]
      omega
  have hzI : z ∈ I := hIJ ▸ (by simp [J] : z ∈ J)
  have hzw : z = w := by simpa [I, hzx, hzy] using hzI
  subst w
  have hpairs : x ::ₘ y ::ₘ (0 : Multiset ℕ) = u ::ₘ v ::ₘ 0 := by
    apply (add_left_cancel (a := ({z} : Multiset ℕ)))
    simpa [I, J, ← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using hIJ
  have hmem : x ∈ u ::ₘ v ::ₘ (0 : Multiset ℕ) := hpairs ▸ (by simp : x ∈ x ::ₘ y ::ₘ (0 : Multiset ℕ))
  have hmem' : u ∈ x ::ₘ y ::ₘ (0 : Multiset ℕ) := hpairs ▸ (by simp : u ∈ u ::ₘ v ::ₘ (0 : Multiset ℕ))
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem hmem'
  omega

/-- A finite collection of short, increasing differences above a lower block fits,
after independent translation by every element of the lower block, in one interval. -/
theorem short_difference_packing {A : Set ℕ} (hA : NtupleCondition A 3)
    (low : Finset ℕ) (pairs : Finset (ℕ × ℕ)) (L H : ℕ)
    (hlow : ∀ x ∈ low, x ∈ A ∧ x ≤ L)
    (hpairs : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ A ∧ L < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + H) :
    low.card * pairs.card ≤ L + H := by
  let f (t : ℕ × (ℕ × ℕ)) := t.1 + t.2.2 - t.2.1
  rw [← Finset.card_product]
  calc
    (low ×ˢ pairs).card ≤ (Finset.Icc 1 (L + H)).card := by
      apply Finset.card_le_card_of_injOn f
      · rintro ⟨x, a, b⟩ ht
        obtain ⟨hxl, hp⟩ := Finset.mem_product.mp ht
        obtain ⟨_, hxL⟩ := hlow x hxl
        obtain ⟨_, _, _, hab, hbH⟩ := hpairs (a, b) hp
        simp only [Finset.mem_coe, Finset.mem_Icc, f]
        dsimp at hab hbH
        omega
      · rintro ⟨x, a, b⟩ ht ⟨u, c, d⟩ ht' he
        obtain ⟨hxl, hp⟩ := Finset.mem_product.mp ht
        obtain ⟨hul, hq⟩ := Finset.mem_product.mp ht'
        obtain ⟨hx, hxL⟩ := hlow x hxl
        obtain ⟨hu, huL⟩ := hlow u hul
        obtain ⟨ha, hb, hLa, hab, _⟩ := hpairs (a, b) hp
        obtain ⟨hc, hd, hLc, hcd, _⟩ := hpairs (c, d) hq
        dsimp [f] at *
        obtain ⟨rfl, rfl, rfl⟩ := uncancelled_signed_triple_injective hA hx hb ha hu hd hc
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rfl
    _ = L + H := by simp

/-- An uncancelled signed sum of three elements of `A` cannot lie in `A`. -/
theorem uncancelled_signed_value_notMem {A : Set ℕ} (hA : NtupleCondition A 3)
    {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≤ y) (hzx : z ≠ x) (hzy : z ≠ y) (hpos : z ≤ x + y) :
    x + y - z ∉ A := by
  intro ht
  by_cases hle : x + y - z ≤ y
  · obtain ⟨_, _, he⟩ := uncancelled_signed_triple_injective hA hx hy hz ht hy hy
      hxy hle hzx hzy (by omega)
    exact hzy he
  · obtain ⟨_, _, he⟩ := uncancelled_signed_triple_injective hA hx hy hz hy ht hy
      hxy (by omega) hzx hzy (by omega)
    exact hzy he

/-- Each ordered pair of distinct shifts `(a,b)` may use its own set of anchors.
The two orientations may both occur and draw on the same budget.
All resulting signed values share the same finite budget outside the original set. -/
theorem adaptive_signed_packing {A : Set ℕ} [DecidablePred (· ∈ A)] (hA : NtupleCondition A 3)
    (pairs : Finset (ℕ × ℕ)) (anchors : ℕ × ℕ → Finset ℕ) (B M : ℕ)
    (hpairs : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2)
    (hanchors : ∀ p ∈ pairs, ∀ x ∈ anchors p, x ∈ A ∧ x ≤ p.2 ∧ p.1 ≠ x ∧ B + p.1 < x + p.2 ∧ x + p.2 ≤ B + M + p.1) :
    (∑ p ∈ pairs, (anchors p).card) + ((Finset.Icc (B+1) (B+M)).filter (· ∈ A)).card ≤ M := by
  classical
  let f (t : Σ _ : ℕ × ℕ, ℕ) := t.2 + t.1.2 - t.1.1
  let occupied := (Finset.Icc (B+1) (B+M)).filter (· ∈ A)
  have hinc : occupied ⊆ Finset.Icc (B+1) (B+M) := Finset.filter_subset ..
  have hcard := Finset.card_le_card hinc
  have h : (pairs.sigma anchors).card ≤ (Finset.Icc (B+1) (B+M) \ occupied).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨⟨a,b⟩,x⟩ ht
      obtain ⟨hp, hxt⟩ := Finset.mem_sigma.mp ht
      obtain ⟨ha,hb,hab⟩ := hpairs (a,b) hp
      obtain ⟨hx,hxb,hax,habx,hbM⟩ := hanchors (a,b) hp x hxt
      dsimp at hab hxb hax habx hbM
      change x + b - a ∈ Finset.Icc (B+1) (B+M) \ occupied
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro hmem
      exact uncancelled_signed_value_notMem hA hx hb ha hxb hax hab (by omega) (Finset.mem_filter.mp hmem).2
    · rintro ⟨⟨a,b⟩,x⟩ ht ⟨⟨c,d⟩,u⟩ ht' he
      obtain ⟨hp, hxt⟩ := Finset.mem_sigma.mp ht
      obtain ⟨hq, hut⟩ := Finset.mem_sigma.mp ht'
      obtain ⟨ha, hb, hab⟩ := hpairs (a,b) hp
      obtain ⟨hc, hd, hcd⟩ := hpairs (c,d) hq
      obtain ⟨hx, hxb, hax, habx, _⟩ := hanchors (a,b) hp x hxt
      obtain ⟨hu, hud, hcu, hcdu, _⟩ := hanchors (c,d) hq u hut
      dsimp [f] at *
      obtain ⟨rfl,rfl,rfl⟩ := uncancelled_signed_triple_injective hA hx hb ha hu hd hc
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rfl
  rw [Finset.card_sigma, Finset.card_sdiff_of_subset hinc] at h
  have hM : (Finset.Icc (B+1) (B+M)).card = M := by
    rw [Nat.card_Icc]
    omega
  change (∑ p ∈ pairs, (anchors p).card) + occupied.card ≤ M
  omega

/-- In an arbitrarily translated difference window the upper endpoints alone need to
lie above the anchor set. At most one anchor is lost for each pair. -/
theorem translated_difference_window {A : Set ℕ} (hA : NtupleCondition A 3)
    (s : Finset ℕ) (pairs : Finset (ℕ × ℕ)) (L D H : ℕ)
    (hs : ∀ x ∈ s, x ∈ A ∧ x ≤ L)
    (hp : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ A ∧ L < p.2 ∧ p.1 + D < p.2 ∧ p.2 ≤ p.1 + D + H) :
    (s.card - 1) * pairs.card ≤ L + H := by
  classical
  let anchors := fun p : ℕ × ℕ => s.erase p.1
  have hpair : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 := by
    intro p h
    obtain ⟨ha, hb, _, hd, _⟩ := hp p h
    exact ⟨ha, hb, by omega⟩
  have hanchor : ∀ p ∈ pairs, ∀ x ∈ anchors p,
      x ∈ A ∧ x ≤ p.2 ∧ p.1 ≠ x ∧ D + p.1 < x + p.2 ∧ x + p.2 ≤ D + (L + H) + p.1 := by
    intro p h x hx
    obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxa, hxl⟩ := hs x hxs
    obtain ⟨_, _, hb, hd, hh⟩ := hp p h
    exact ⟨hxa, by omega, Ne.symm hne, by omega, by omega⟩
  have hsum := adaptive_signed_packing hA pairs anchors D (L+H) hpair hanchor
  have hle : ∑ _p ∈ pairs, (s.card-1) ≤ ∑ p ∈ pairs, (anchors p).card :=
    Finset.sum_le_sum (fun _p _ => Finset.pred_card_le_card_erase)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hle
  rw [Nat.mul_comm] at hle
  omega

/-- Positive differences of an infinite `B₃` set have upper Banach density zero.
A counting formulation makes the uniformity in the interval's left endpoint explicit.
Every finite family of represented positive differences in a sufficiently long window
occupies at most one `K`-th of that window, for arbitrary `K`. -/
theorem positive_differences_uniformly_sparse {A : Set ℕ} (hA : NtupleCondition A 3)
    (hinf : A.Infinite) (K : ℕ) : ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ D : ℕ, ∀ t : Finset ℕ,
      (∀ d ∈ t, D < d ∧ d ≤ D + H ∧ ∃ a ∈ A, a + d ∈ A) → K * t.card ≤ H := by
  classical
  obtain ⟨s, hs, hsk⟩ := hinf.exists_subset_card_eq (2 * K + 1)
  let L := s.sup id
  refine ⟨(2 * K + 1) * L, ?_⟩
  intro H hH D t ht
  let g := t \ Finset.Icc 1 L
  let a (d : ℕ) := if h : d ∈ t then Classical.choose (ht d h).2.2 else 0
  have aspec (d : ℕ) (h : d ∈ t) : a d ∈ A ∧ a d + d ∈ A := by
    simpa [a, h] using Classical.choose_spec (ht d h).2.2
  let f (d : ℕ) : ℕ × ℕ := (a d, a d + d)
  have hinj : Function.Injective f := by
    intro m n hmn
    have h₁ := congrArg Prod.fst hmn
    have h₂ := congrArg Prod.snd hmn
    dsimp [f] at h₁ h₂
    omega
  have hfin := translated_difference_window hA s (g.image f) L D H
    (fun x hx => ⟨hs hx, Finset.le_sup (f := id) hx⟩) (by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hdt, hout⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨hD, hDH, _⟩ := ht d hdt
      obtain ⟨ha, had⟩ := aspec d hdt
      rw [Finset.mem_Icc] at hout
      dsimp [f]
      exact ⟨ha, had, by omega, by omega, by omega⟩)
  rw [Finset.card_image_of_injective _ hinj, hsk] at hfin
  have hg : t.card ≤ g.card + L := by
    have h₁ := Finset.card_sdiff_add_card_inter t (Finset.Icc 1 L)
    have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁ := t) (s₂ := Finset.Icc 1 L))
    have hc : (Finset.Icc 1 L).card = L := by simp
    change g.card + _ = t.card at h₁
    omega
  have hK : (2 * K) * t.card ≤ (2 * K) * (g.card + L) := Nat.mul_le_mul_left _ hg
  simp only [Nat.mul_add] at hK
  simp only [Nat.add_mul, Nat.one_mul] at hH
  simp only [Nat.add_sub_cancel] at hfin
  rw [Nat.mul_assoc 2 K t.card] at hK
  omega

/-- A cubic enumeration would force a uniform `O(k²)` pair count in every
translated difference window of width `k³`. This finite bound keeps the actual
endpoint `f k` and allows the window width to be chosen independently. -/
theorem enumeration_window_pair_bound {f : ℕ → ℕ} (hf : StrictMono f)
    (hA : NtupleCondition (Set.range f) 3) (k D H : ℕ) (hk : 0 < k)
    (pairs : Finset (ℕ × ℕ))
    (hp : ∀ p ∈ pairs, p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f ∧
      p.1 + D < p.2 ∧ p.2 ≤ p.1 + D + H) :
    pairs.card ≤ (k + 1)^2 + (f k + H) / k := by
  classical
  let s := (Finset.range (k+1)).image f
  have hs : s.card = k+1 := by simp [s, Finset.card_image_of_injective _ hf.injective]
  have hmem {x : ℕ} (hx : x ∈ Set.range f) (hxl : x ≤ f k) : x ∈ s := by
    obtain ⟨i, rfl⟩ := hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := hf.le_iff_le.mp hxl; omega), rfl⟩
  let large := pairs.filter (fun p => f k < p.2)
  have hl := translated_difference_window hA s large (f k) D H (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨i,rfl⟩, hf.monotone (by have := Finset.mem_range.mp hi; omega)⟩) (by
    intro p hm
    obtain ⟨hmp, hkb⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha, hb, hd, hh⟩ := hp p hmp
    exact ⟨ha, hb, hkb, hd, hh⟩)
  rw [hs, Nat.add_sub_cancel, Nat.mul_comm] at hl
  have hlarge := (Nat.le_div_iff_mul_le hk).mpr hl
  have hsmall : pairs \ large ⊆ s ×ˢ s := by
    intro p hm
    obtain ⟨hmp, hnot⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨ha, hb, hd, _⟩ := hp p hmp
    have hbk : p.2 ≤ f k := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨hmp, h⟩)
    exact Finset.mem_product.mpr ⟨hmem ha (by omega), hmem hb hbk⟩
  have hsml := Finset.card_le_card hsmall
  rw [Finset.card_product, hs, ← Nat.pow_two] at hsml
  have hdecomp : (pairs \ large).card + large.card = pairs.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  omega

/-- At a cubic enumeration scale, every interval of length `k³` in the
positive differences carries at most `(8d³+5)k²` representing pairs. -/
theorem cubic_enumeration_translated_window {f : ℕ → ℕ} (hf : StrictMono f)
    (hA : NtupleCondition (Set.range f) 3) {d k : ℕ} (hk : 0 < k)
    (hcubic : f k ≤ (d * (k+1))^3) (D : ℕ) (pairs : Finset (ℕ × ℕ))
    (hp : ∀ p ∈ pairs, p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f ∧
      p.1 + D < p.2 ∧ p.2 ≤ p.1 + D + k^3) : pairs.card ≤ (8*d^3+5)*k^2 := by
  have hsucc : k+1 ≤ 2*k := by omega
  have hsq : (k+1)^2 ≤ 4*k^2 := calc
    _ ≤ (2*k)^2 := Nat.pow_le_pow_left hsucc _
    _ = _ := by ring
  have hcap : f k + k^3 ≤ k * ((8*d^3+1)*k^2) := calc
    _ ≤ (d*(2*k))^3 + k^3 := Nat.add_le_add_right
      (hcubic.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsucc) _)) _
    _ = _ := by ring
  calc
    _ ≤ (k+1)^2 + (f k + k^3) / k := enumeration_window_pair_bound hf hA k D (k^3) hk pairs hp
    _ ≤ 4*k^2 + (8*d^3+1)*k^2 := Nat.add_le_add hsq (Nat.div_le_of_le_mul hcap)
    _ = _ := by ring

end Erdos41

#print axioms Erdos41.short_difference_packing
#print axioms Erdos41.translated_difference_window
#print axioms Erdos41.positive_differences_uniformly_sparse
#print axioms Erdos41.cubic_enumeration_translated_window
