import Mathlib

namespace UniformObstruction
open Finset

variable {α : Type*} [DecidableEq α]

/-- U is the ground set with the distinguished point 1 removed. For each
element of the forbidden (s-1)-set T, take the row omitting that element. -/
def secondRows (U T : Finset α) : Finset (Finset α) := T.image (U.erase ·)

theorem uniform {U T : Finset α} {s : ℕ} (hu : U.card=s+1) (ht : T⊆U)
    {S : Finset α} (h : S∈secondRows U T) : S.card=s := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [card_erase_of_mem (ht hi),hu]; omega

theorem meets {U W : Finset α} (hw : W⊆U) (hl : 2 ≤ W.card) (i : α) :
    (W ∩ U.erase i).Nonempty := by
  by_contra h
  have sub : W⊆{i} := by
    intro x hx
    by_contra hn
    have ne : x≠i := by simpa using hn
    exact h ⟨x,mem_inter.mpr ⟨hx,mem_erase.mpr ⟨ne,hw hx⟩⟩⟩
  have e := card_le_card sub
  simp only [card_singleton] at e; omega

theorem common_row {U T : Finset α} (ht : T.Nonempty) (F : Finset (Finset α))
    (hF : ∀ W∈F, W⊆U ∧ 2≤W.card) : ∃ S∈secondRows U T, ∀ W∈F, (W ∩ S).Nonempty := by
  obtain ⟨i,hi⟩ := ht
  exact ⟨U.erase i,mem_image.mpr ⟨i,hi,rfl⟩,fun W hw => meets (hF W hw).1 (hF W hw).2 i⟩

theorem covered_iff {U T W : Finset α} (hw : W⊆U) :
    (∃ S∈secondRows U T, W⊆S) ↔ ¬T⊆W := by
  constructor
  · rintro ⟨S,hS,hW⟩ hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    exact (mem_erase.mp (hW (hn hi))).1 rfl
  · intro hn
    obtain ⟨i,hi,hwi⟩ := not_subset.mp hn
    exact ⟨U.erase i,mem_image.mpr ⟨i,hi,rfl⟩,fun x hx =>
      mem_erase.mpr ⟨fun h => hwi (h ▸ hx),hw hx⟩⟩

theorem missing_only {U T W : Finset α} (hw : W⊆U) (he : T.card=W.card) :
    (∃ S∈secondRows U T, W⊆S) ↔ W≠T := by
  rw [covered_iff hw]
  constructor
  · rintro hn rfl; exact hn le_rfl
  · intro hn hin; exact hn (eq_of_subset_of_card_le hin he.ge).symm

theorem almost_all {α : Type*} [DecidableEq α] (U T : Finset α) (p : α) {s : ℕ}
    (ht : T⊆U.erase p) (hc : T.card=s-1) :
    (((U.erase p).powersetCard (s-1)).filter (fun W => ∃ S∈secondRows U T, W⊆S)).card =
      ((U.erase p).card.choose (s-1))-1 := by
  have he : (((U.erase p).powersetCard (s-1)).filter (fun W => ∃ S∈secondRows U T, W⊆S)) =
      ((U.erase p).powersetCard (s-1)).erase T := by
    ext W
    simp only [mem_filter,mem_erase,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hcard⟩,hcov⟩
      exact ⟨(missing_only (hs.trans (erase_subset p U)) (hc.trans hcard.symm)).mp hcov,hs,hcard⟩
    · rintro ⟨hn,hs,hcard⟩
      exact ⟨⟨hs,hcard⟩,(missing_only (hs.trans (erase_subset p U)) (hc.trans hcard.symm)).mpr hn⟩
  rw [he,card_erase_of_mem (mem_powersetCard.mpr ⟨ht,hc⟩),card_powersetCard]

#print axioms uniform
#print axioms common_row
#print axioms almost_all
end UniformObstruction
