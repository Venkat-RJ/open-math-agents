import Abstract

namespace IntersectionStructure
open IntersectionQuestion Finset
variable {n m : ℕ}

def dual (row : Family n m) (T : Finset (Fin n)) := ∃ v, T⊆row v
def through (row : Family n m) (one : Fin n) (T : Finset (Fin n)) := ∃ v, one∈row v ∧ T⊆row v
def covered (row : Family n m) (one : Fin n) (T : Finset (Fin n)) := ∃ v, one∉row v ∧ T⊆row v

theorem split (row : Family n m) (one : Fin n) (T : Finset (Fin n)) :
    dual row T ↔ through row one T ∨ covered row one T := by
  constructor
  · rintro ⟨v,hv⟩
    by_cases h : one∈row v
    · exact Or.inl ⟨v,h,hv⟩
    · exact Or.inr ⟨v,h,hv⟩
  · rintro (⟨v,_,h⟩|⟨v,_,h⟩) <;> exact ⟨v,h⟩

theorem through_iff {s : ℕ} {row : Family n m} {one p : Fin n} (h : valid s row one p)
    (T : Finset (Fin n)) : through row one T ↔ (T.erase one).card ≤ s-1 := by
  obtain ⟨hs,hn,_,_,_,_,hall,hcard,_,_⟩ := h
  constructor
  · rintro ⟨v,ho,ht⟩
    have incl : T.erase one ⊆ (row v).erase one := erase_subset_erase _ ht
    have le := card_le_card incl
    rw [card_erase_of_mem ho,hcard v ho] at le
    exact le
  · intro ht
    have sub : T.erase one ⊆ univ.erase one := erase_subset_erase one (subset_univ _)
    have bound : s-1≤(univ.erase one).card := by simp [card_erase_of_mem]; omega
    obtain ⟨W,hTW,hW,hw⟩ := exists_subsuperset_card_eq sub ht bound
    have hnot : one∉W := fun hm => (mem_erase.mp (hW hm)).1 rfl
    have size : (insert one W).card=s := by rw [card_insert_of_notMem hnot,hw]; omega
    obtain ⟨v,e⟩ := hall _ size (mem_insert_self _ _)
    refine ⟨v,e ▸ mem_insert_self _ _,?_⟩
    rw [e]
    intro x hx
    by_cases he : x=one
    · simp [he]
    · exact mem_insert_of_mem (hTW (mem_erase.mpr ⟨he,hx⟩))

theorem cover_cone {s : ℕ} {row : Family n m} {one p : Fin n} (h : valid s row one p)
    {T : Finset (Fin n)} (hc : covered row one T) : covered row one (insert p T) := by
  obtain ⟨v,ho,hv⟩ := hc
  have hp := h.2.2.2.2.2.2.2.2.1 v ho
  exact ⟨v,ho,insert_subset hp hv⟩

def overlap (s : ℕ) (row : Family n m) (one : Fin n) (T : Finset (Fin n)) :=
  T.card ≤ s-1 ∧ covered row one T

theorem intersection_iff {s : ℕ} {row : Family n m} {one p : Fin n} (h : valid s row one p)
    (T : Finset (Fin n)) : (through row one T ∧ covered row one T) ↔ overlap s row one T := by
  rw [through_iff h]; unfold overlap
  constructor
  · rintro ⟨hl,hc⟩
    obtain ⟨v,ho,hv⟩ := hc
    have hh : one∉T := fun ht => ho (hv ht)
    rw [erase_eq_of_notMem hh] at hl; exact ⟨hl,v,ho,hv⟩
  · rintro ⟨hl,hc⟩; exact ⟨(card_le_card (erase_subset _ _)).trans hl,hc⟩

def critical (s : ℕ) (row : Family n m) (one p : Fin n) (T : Finset (Fin n)) :=
  T.card=s-1 ∧ p∉T ∧ covered row one T

def core (s : ℕ) (row : Family n m) (one p : Fin n) (T : Finset (Fin n)) :=
  overlap s row one (insert p T)

theorem core_is_cone {s : ℕ} {row : Family n m} {one p : Fin n} {T : Finset (Fin n)} :
    core s row one p (insert p T) ↔ core s row one p T := by simp [core]

theorem decomposition {s : ℕ} {row : Family n m} {one p : Fin n} (h : valid s row one p)
    {T : Finset (Fin n)} : overlap s row one T ↔ core s row one p T ∨ critical s row one p T := by
  constructor
  · rintro ⟨hl,hc⟩
    by_cases hp : p∈T
    · left; simpa [core,insert_eq_of_mem hp] using (show overlap s row one T from ⟨hl,hc⟩)
    by_cases small : T.card < s-1
    · left; exact ⟨by rw [card_insert_of_notMem hp]; omega, cover_cone h hc⟩
    · exact Or.inr ⟨by omega,hp,hc⟩
  · rintro (⟨hl,v,ho,hv⟩|⟨he,_,hc⟩)
    · exact ⟨(card_le_card (subset_insert _ _)).trans hl,v,ho,(subset_insert _ _).trans hv⟩
    · exact ⟨he.le,hc⟩

theorem critical_not_core {s : ℕ} {row : Family n m} {one p : Fin n} {T : Finset (Fin n)}
    (h : critical s row one p T) : ¬core s row one p T := by
  rintro ⟨hl,_⟩
  rw [card_insert_of_notMem h.2.1,h.1] at hl
  omega

theorem boundary_in_core {s : ℕ} {row : Family n m} {one p : Fin n} (h : valid s row one p)
    {T U : Finset (Fin n)} (hc : critical s row one p T) (hsub : U ⊂ T) :
    core s row one p U := by
  obtain ⟨he,hp,v,ho,hv⟩ := hc
  have hu := card_lt_card hsub
  have hu' : p∉U := fun hx => hp (le_of_lt hsub hx)
  exact ⟨by rw [card_insert_of_notMem hu']; omega,cover_cone h ⟨v,ho,(le_of_lt hsub).trans hv⟩⟩

theorem two_covers_all {row : Family n m} {one p : Fin n} (h : valid 2 row one p)
    {x : Fin n} (hx : x≠one) : covered row one {x} := by
  obtain ⟨_,_,_,_,_,_,hall,_,_,ht⟩ := h
  have hsize : ({one,x} : Finset (Fin n)).card=2 := by simp [hx.symm]
  obtain ⟨v,hv⟩ := hall _ hsize (by simp)
  obtain ⟨w,ho,hw⟩ := ht {v} (by simp [hv]) (by simp)
  obtain ⟨y,hy⟩ := hw v (by simp)
  obtain ⟨hyv,hyw⟩ := mem_inter.mp hy
  rw [hv] at hyv
  simp only [mem_insert,mem_singleton] at hyv
  rcases hyv with rfl|rfl
  · exact (ho hyw).elim
  · exact ⟨w,ho,by simpa using hyw⟩

#print axioms through_iff
#print axioms decomposition
#print axioms boundary_in_core
#print axioms two_covers_all
end IntersectionStructure
