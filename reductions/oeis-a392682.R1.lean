import OMAStatements.S_oeis_a392682

/-! Arkadiusz Wesolowski conjectured in A392682 that two necessary prime
conditions suffice. The complement of a set with reciprocal sum zero modulo
p again has sum zero when the full reciprocal sum vanishes. This reduces
the remaining subset sizes to at most half the number of smaller primes.
Source: https://oeis.org/A392682 . Formalization: @Venkat-RJ. -/
namespace OMA.R_oeis_a392682_R1
open OMA.S_oeis_a392682

private theorem mem_lower {p q : ℕ} : q ∈ Nat.primesBelow p ↔ q.Prime ∧ q < p := by
  simp [Nat.primesBelow,and_comm]

private theorem count_lower {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = (Nat.primesBelow p).card + 1 := by
  simp [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,Nat.count_eq_card_filter_range,Nat.primesBelow,hp]

private theorem cast_total {p : ℕ} [Fact p.Prime] (hp : p.Prime) {s : Finset ℕ} (hs : s ⊆ Nat.primesBelow p) :
    ¬p ∣ ((∑ q ∈ s, (1 : ℚ)/q)).den ∧ (((∑ q ∈ s, (1 : ℚ)/q) : ℚ) : ZMod p) = ∑ q ∈ s, (q : ZMod p)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    obtain ⟨ha,hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨hprime,hlt⟩ := mem_lower.mp ha
    have hnd : ¬p ∣ a := fun h => (Nat.le_of_dvd hprime.pos h).not_gt hlt
    obtain ⟨hd,he⟩ := ih hs'
    have had : ((1:ℚ)/a).den = a := by simp [Rat.inv_natCast_den_of_pos hprime.pos]
    have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hnd
    have hs0 : (((∑ q ∈ s, (1 : ℚ)/q)).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hd
    have e : (∑ q ∈ insert a s, (1 : ℚ)/q) = (1:ℚ)/a + (∑ q ∈ s, (1 : ℚ)/q) := Finset.sum_insert has
    rw [e,Finset.sum_insert has]
    constructor
    · intro h
      have := hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))
      rw [had] at this
      exact this.elim hnd hd
    · have hd0 : (((1:ℚ)/a).den : ZMod p) ≠ 0 := by rw [had]; exact ha0
      rw [Rat.cast_add_of_ne_zero hd0 hs0,he]
      congr 1
      rw [Rat.cast_def,had,one_div,Rat.inv_natCast_num_of_pos hprime.pos]
      simp

private theorem num_iff {p : ℕ} (hp : p.Prime) {s : Finset ℕ} (hs : s ⊆ Nat.primesBelow p) :
    (p : ℤ) ∣ ((∑ q ∈ s, (1 : ℚ)/q)).num ↔ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,he⟩ := cast_total hp hs
  have h0 : (((∑ q ∈ s, (1 : ℚ)/q)).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hd
  rw [← he,Rat.cast_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [div_eq_zero_iff,h0,or_false]

private theorem witness_iff {p m : ℕ} (hp : p.Prime) :
    (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) ↔ ∃ s : Finset ℕ, s.card = m ∧ (∀ q ∈ s, q.Prime ∧ q < p) ∧
      (p : ℤ) ∣ (∑ q ∈ s, (1 : ℚ)/q).num := by
  constructor
  · rintro ⟨s,hsub,hcard,hz⟩
    exact ⟨s,hcard,fun q h => mem_lower.mp (hsub h),(num_iff hp hsub).mpr hz⟩
  · rintro ⟨s,hcard,hm,hz⟩
    have hsub : s ⊆ Nat.primesBelow p := fun q h => mem_lower.mpr (hm q h)
    exact ⟨s,hsub,hcard,(num_iff hp hsub).mp hz⟩

private theorem complement {p m : ℕ} (hz : (∑ q ∈ Nat.primesBelow p, (q : ZMod p)⁻¹) = 0)
    (w : (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0)) : (∃ s ⊆ p.primesBelow, s.card = ((Nat.primesBelow p).card-m) ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) := by
  obtain ⟨s,hsub,hcard,hs⟩ := w
  refine ⟨Nat.primesBelow p \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset hsub,hcard],?_⟩
  have he := Finset.sum_sdiff hsub (f := fun q : ℕ => (q : ZMod p)⁻¹)
  simpa [hz,hs] using he

private theorem pair_iff {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    (∃ s ⊆ p.primesBelow, s.card = 2 ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) ↔ (p-2).Prime := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨s,hsub,hcard,hz⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
    have ⟨hx,hxl⟩ := mem_lower.mp (hsub (Finset.mem_insert_self x {y}))
    have ⟨hy,hyl⟩ := mem_lower.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    rw [Finset.sum_pair hxy] at hz
    have hneg := congrArg Inv.inv (eq_neg_of_add_eq_zero_left hz)
    simp only [inv_inv,inv_neg] at hneg
    have hdiv : p ∣ x+y := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hneg]; simp)
    have hsum : x+y = p := Nat.eq_of_dvd_of_lt_two_mul (by have := hx.pos; omega) hdiv (by omega)
    by_cases h2 : x = 2
    · rwa [show p - 2 = y by omega]
    · have h2' : y = 2 := by
        by_contra hn
        have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have ha := Nat.odd_iff.mp (hx.odd_of_ne_two h2)
        have hb := Nat.odd_iff.mp (hy.odd_of_ne_two hn)
        omega
      rwa [show p-2 = x by omega]
  · intro ht
    have hdiff : p-2 ≠ 2 := by
      intro h
      have he : p = 4 := by omega
      rw [he] at hp
      norm_num at hp
    have he : (2 : ZMod p) + ((p-2 : ℕ) : ZMod p) = 0 := by
      have e : 2+(p-2) = p := by omega
      simpa only [Nat.cast_add,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff _ _).mpr (show p ∣ 2+(p-2) by rw [e])
    refine ⟨{2,p-2},?_,by simp [Ne.symm hdiff],?_⟩
    · apply Finset.insert_subset_iff.mpr
      exact ⟨mem_lower.mpr ⟨Nat.prime_two,by omega⟩,Finset.singleton_subset_iff.mpr (mem_lower.mpr ⟨ht,by omega⟩)⟩
    · rw [Finset.sum_pair (Ne.symm hdiff)]
      have hneg := eq_neg_of_add_eq_zero_left he
      push_cast
      rw [hneg,inv_neg]
      simp

private theorem lower_three {p : ℕ} (h : 3 < p) : 2 ≤ (Nat.primesBelow p).card := by
  have hs : ({2,3} : Finset ℕ) ⊆ Nat.primesBelow p := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_lower]
    exact ⟨⟨Nat.prime_two,by omega⟩,Nat.prime_three,h⟩
  simpa using Finset.card_le_card hs

private theorem lower_seven {p : ℕ} (h : 7 < p) : 4 ≤ (Nat.primesBelow p).card := by
  have hs : ({2,3,5,7} : Finset ℕ) ⊆ Nat.primesBelow p := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_lower]
    exact ⟨⟨by decide,by omega⟩,⟨by decide,by omega⟩,⟨by decide,by omega⟩,by decide,h⟩
  have hc : ({2,3,5,7} : Finset ℕ).card = 4 := by decide
  simpa [hc] using Finset.card_le_card hs

theorem necessary {p : ℕ} (h : A392682 p) : A006512 p ∧ A293457 p := by
  obtain ⟨hp,h3,h⟩ := h
  have ec := count_lower hp
  have hc := lower_three h3
  have hw m (h1 : 1 < m) (h2 : m < Nat.primeCounting p)
      (h3' : 5 < p → m+2 ≠ Nat.primeCounting p) := (witness_iff hp).mpr (h m h1 h2 h3')
  have ⟨s,hs,hcard,hz⟩ := hw (Nat.primesBelow p).card (by omega) (by omega) (by omega)
  obtain rfl : s = Nat.primesBelow p := Finset.eq_of_subset_of_card_le hs hcard.ge
  refine ⟨⟨hp,?_⟩,hp,(num_iff hp (Finset.Subset.refl _)).mpr hz⟩
  by_cases hl : 7 < p
  · have h4 := lower_seven hl
    exact (pair_iff hp h3).mp (hw 2 (by decide) (by omega) (by omega))
  · interval_cases p <;> norm_num at *

/-- Find a triple when there are at least six smaller primes. -/
def H1 : Prop := ∀ p : ℕ, A006512 p → A293457 p → 6 ≤ p.primesBelow.card →
  ∃ s ⊆ p.primesBelow, s.card = 3 ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0

/-- Find the other small witnesses through half of the available primes. -/
def H2 : Prop := ∀ p : ℕ, A006512 p → A293457 p →
  ∀ m : ℕ, 4 ≤ m → 2*m ≤ p.primesBelow.card →
    ∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392682.main := by
  intro h1 h2
  ext p
  constructor
  · exact necessary
  · rintro ⟨ht,hs⟩
    have hp := ht.1
    have h3 : 3 < p := by
      by_contra! hl
      interval_cases p <;> norm_num [A006512] at ht
    have full := (num_iff hp (Finset.Subset.refl (Nat.primesBelow p))).mp hs.2
    have small (m : ℕ) (hm : 2 ≤ m) (hh : 2*m ≤ (Nat.primesBelow p).card) : (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) := by
      by_cases hm2 : m = 2
      · exact hm2 ▸ (pair_iff hp h3).mpr ht.2
      by_cases hm3 : m = 3
      · exact hm3 ▸ h1 p ht hs (by omega)
      exact h2 p ht hs m (by omega) hh
    refine ⟨hp,h3,?_⟩
    intro m hlow hhigh hskip
    apply (witness_iff hp).mp
    have ec := count_lower hp
    by_cases he : m = (Nat.primesBelow p).card
    · exact ⟨Nat.primesBelow p,Finset.Subset.refl _,he.symm,full⟩
    by_cases half : 2*m ≤ (Nat.primesBelow p).card
    · exact small m hlow half
    have hd : 2 ≤ (Nat.primesBelow p).card-m := by
      by_cases hl : 5 < p
      · have := hskip hl
        omega
      · have h5 : p = 5 := by
          have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
          omega
        have c : (Nat.primesBelow p).card = 2 := by subst p; decide +kernel
        omega
    have hw := complement full (small ((Nat.primesBelow p).card-m) hd (by omega))
    rwa [show (Nat.primesBelow p).card - ((Nat.primesBelow p).card-m) = m by omega] at hw

/-- The remaining short-witness questions also follow from the conjecture. -/
theorem converse (h : type_of% @OMA.S_oeis_a392682.main) : H1 ∧ H2 := by
  have small (p m : ℕ) (ht : A006512 p) (hs : A293457 p)
      (hm : 3 ≤ m) (hh : 2*m ≤ (Nat.primesBelow p).card) : (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) := by
    have hmem : p ∈ {p : ℕ | A392682 p} := h ▸ ⟨ht,hs⟩
    have hv : A392682 p := hmem
    have ec := count_lower ht.1
    exact (witness_iff ht.1).mpr (hv.2.2 m (by omega) (by omega) (by omega))
  exact ⟨fun p ht hs hh => small p 3 ht hs (by decide) (by omega),
    fun p ht hs m hm hh => small p m ht hs (by omega) hh⟩

end OMA.R_oeis_a392682_R1
