import Mathlib

namespace WangSplit

open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- No four corners of a nontrivial rectangle belong to the relation. -/
def NoSquare (E : Finset (α × β)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a.1 ≠ b.1 → a.2 ≠ b.2 →
    (a.1,b.2) ∈ E → (b.1,a.2) ∈ E → False

/-- Separate members use distinct row and column labels. -/
def Matching (M : Finset (α × β)) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2

omit [DecidableEq α] [DecidableEq β] in
private theorem small_side {E : Finset (α × β)} (noSquare : NoSquare E)
    (R : Finset α) (C : Finset β) (h : R ×ˢ C ⊆ E) : R.card ≤ 1 ∨ C.card ≤ 1 := by
  by_contra! failure
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp failure.1
  obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp failure.2
  exact noSquare (a,c) (h (mem_product.mpr ⟨ha,hc⟩)) (b,d)
    (h (mem_product.mpr ⟨hb,hd⟩)) hab hcd (h (mem_product.mpr ⟨ha,hd⟩))
    (h (mem_product.mpr ⟨hb,hc⟩))

private theorem local_bound {E M : Finset (α × β)} (noSquare : NoSquare E)
    (match' : Matching M) (R : Finset α) (C : Finset β) (h : R ×ˢ C ⊆ E) :
    (R ×ˢ C).card + ((R ×ˢ C) ∩ M).card ≤ R.card + C.card := by
  have side := small_side noSquare R C h
  have hj : ((R ×ˢ C) ∩ M).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hRa,hMa⟩ := mem_inter.mp ha
    obtain ⟨hRb,hMb⟩ := mem_inter.mp hb
    by_contra ne
    obtain ⟨left,right⟩ := match' a hMa b hMb ne
    rcases side with h1 | h1
    · exact left (card_le_one.mp h1 _ (mem_product.mp hRa).1 _ (mem_product.mp hRb).1)
    · exact right (card_le_one.mp h1 _ (mem_product.mp hRa).2 _ (mem_product.mp hRb).2)
  by_cases r0 : R = ∅
  · simp [r0]
  by_cases c0 : C = ∅
  · simp [c0]
  have hr := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr r0)
  have hc := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr c0)
  rw [card_product]
  rcases side with side | side
  · have hR : R.card = 1 := by omega
    simpa [hR] using (show C.card + ((R ×ˢ C) ∩ M).card ≤ 1 + C.card by omega)
  · have hC : C.card = 1 := by omega
    simpa [hC] using (show R.card + ((R ×ˢ C) ∩ M).card ≤ R.card + 1 by omega)

/-- The cost of an exact rectangle cover of a square-free relation is at least
the number of edges plus the size of any matching, even when rectangles overlap. -/
theorem cover_bound {ι : Type*} (E M : Finset (α × β)) (noSquare : NoSquare E)
    (match' : Matching M) (sub : M ⊆ E) (S : Finset ι) (R : ι → Finset α) (C : ι → Finset β)
    (covered : S.biUnion (fun i => R i ×ˢ C i) = E) :
    E.card + M.card ≤ ∑ i ∈ S, ((R i).card + (C i).card) := by
  have hE : E.card ≤ ∑ i ∈ S, (R i ×ˢ C i).card := covered ▸ card_biUnion_le
  have heq : S.biUnion (fun i => (R i ×ˢ C i) ∩ M) = M := by
    rw [← biUnion_inter, covered, inter_eq_right.mpr sub]
  have hM : M.card ≤ ∑ i ∈ S, ((R i ×ˢ C i) ∩ M).card := by
    calc
      M.card = (S.biUnion (fun i => (R i ×ˢ C i) ∩ M)).card := congrArg Finset.card heq.symm
      _ ≤ _ := card_biUnion_le
  calc
    _ ≤ _ := Nat.add_le_add hE hM
    _ = _ := (Finset.sum_add_distrib).symm
    _ ≤ _ := Finset.sum_le_sum fun i hi => local_bound noSquare match' _ _ (by
      intro p hp
      rw [← covered]
      exact mem_biUnion.mpr ⟨i,hi,hp⟩)

end WangSplit
