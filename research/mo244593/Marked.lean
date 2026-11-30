import Animals

namespace Blocks
open Finset

def Canonical (A : Shape) : Prop := 0 ∈ A ∧ ∀ p ∈ A, (0 : ℤ ×ₗ ℤ) ≤ toLex p
instance (A : Shape) : Decidable (Canonical A) := inferInstanceAs (Decidable (_ ∧ _))

/-- k+1 is the area. The first cell in lexicographic order lies at the origin. -/
def fixed (k : ℕ) := (rooted k).filter Canonical

theorem exists_root {A : Shape} (hne : A.Nonempty) : ∃ p ∈ A, Canonical (shift (-p) A) := by
  let L := A.image (fun p => (toLex p : ℤ ×ₗ ℤ))
  have hL : L.Nonempty := hne.image _
  obtain ⟨p,hp,he⟩ := mem_image.1 (L.min'_mem hL)
  refine ⟨p,hp,shift_spec.2 (by simpa using hp),?_⟩
  intro q hq
  have hq' : q+p ∈ A := by simpa using shift_spec.1 hq
  have hle := L.min'_le (toLex (q+p)) (mem_image.2 ⟨q+p,hq',rfl⟩)
  rw [←he] at hle
  change (toLex p : ℤ ×ₗ ℤ) ≤ toLex q + toLex p at hle
  simpa using hle

theorem canonical_unique {A B : Shape} {d : Cell} (ca : Canonical A) (cb : Canonical B)
    (he : shift d A = B) : d = 0 ∧ A = B := by
  have hd : d ∈ B := he ▸ shift_spec.2 (by simpa using ca.1)
  have hneg : -d ∈ A := by
    have hz : 0 ∈ shift d A := he.symm ▸ cb.1
    simpa using shift_spec.1 hz
  have h₁ := cb.2 d hd
  have h₂ := ca.2 (-d) hneg
  change 0 ≤ -(toLex d : ℤ ×ₗ ℤ) at h₂
  have hz : (toLex d : ℤ ×ₗ ℤ) = 0 := le_antisymm (neg_nonneg.mp h₂) h₁
  have hz' : d=0 := congrArg ofLex hz
  exact ⟨hz',by simpa [hz'] using he⟩

def anchors (P A : Shape) := A.filter (fun p => shift p P ⊆ A)

theorem anchor_shift {p d : Cell} {P A : Shape} :
    p ∈ anchors P (shift d A) ↔ p-d ∈ anchors P A := by
  simp only [anchors,mem_filter,shift_spec,and_congr_right_iff]
  intro _
  constructor
  · intro h q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hq
    have hv := shift_spec.1 (h (mem_image.2 ⟨u,hu,rfl⟩))
    convert hv using 1; abel
  · intro h q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hq
    apply shift_spec.2
    have hv := h (mem_image.2 ⟨u,hu,rfl⟩)
    convert hv using 1; abel

theorem anchors_translate (P A : Shape) (d : Cell) :
    anchors P (shift d A) = shift d (anchors P A) := by
  ext p
  rw [anchor_shift,shift_spec]

def copies (D : Finset Shape) (P : Shape) :=
  D.biUnion (fun A => (anchors P A).image (fun p => shift (-p) A))

theorem reroot_inj {A B : Shape} {p q : Cell} (ca : Canonical A) (cb : Canonical B)
    (he : shift (-p) A = shift (-q) B) : p=q ∧ A=B := by
  have hh := congrArg (shift q) he
  have he' : shift (-p+q) A = B := by simpa only [shift_add,neg_add_cancel,shift_zero] using hh
  obtain ⟨hz,ha⟩ := canonical_unique ca cb he'
  exact ⟨by simpa using (neg_add_eq_zero.mp hz),ha⟩

theorem copies_card {D : Finset Shape} {P : Shape} (hc : ∀ A∈D, Canonical A) :
    (copies D P).card = ∑ A ∈ D, (anchors P A).card := by
  unfold copies
  rw [card_biUnion]
  · apply sum_congr rfl
    intro A ha
    apply card_image_of_injective
    exact fun p q hh => (reroot_inj (hc A ha) (hc A ha) hh).1
  · intro A ha B hb hne
    apply disjoint_left.2
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_image.1 hx
    obtain ⟨q,_,eq⟩ := mem_image.1 hy
    exact hne (reroot_inj (hc A ha) (hc B hb) eq.symm).2

/-- H can prescribe a block count, exclude holes, or combine both restrictions. -/
theorem marked_seed {P : Shape} (hP : Connected P) (hz : (0:Cell) ∈ P)
    (k : ℕ) (H : Shape → Prop) [DecidablePred H]
    (stable : ∀ d A, H (shift d A) ↔ H A) :
    ((grow k P).filter H).card =
      ∑ A ∈ (fixed (P.card+k-1)).filter H, (anchors P A).card := by
  have hpos : 0 < P.card := card_pos.2 ⟨0,hz⟩
  have hn : P.card+k-1+1 = P.card+k := by omega
  suffices eq : (grow k P).filter H = copies ((fixed (P.card+k-1)).filter H) P by
    rw [eq]
    exact copies_card (fun A ha => (mem_filter.1 (mem_filter.1 ha).1).2)
  ext X
  simp only [mem_filter,grow_spec hP ⟨0,hz⟩,copies,mem_biUnion,fixed,rooted_spec,hn]
  constructor
  · rintro ⟨⟨hpx,hcx,hcard⟩,hh⟩
    obtain ⟨p,hp,ca⟩ := exists_root ⟨0,hpx hz⟩
    let A := shift (-p) X
    refine ⟨A,⟨⟨⟨ca.1,connected_shift _ hcx,by simpa [A] using hcard⟩,ca⟩,(stable _ _).2 hh⟩,?_⟩
    apply mem_image.2
    refine ⟨-p,?_,by simp [A]⟩
    apply anchor_shift.2
    simp only [sub_self,anchors,mem_filter,shift_zero]
    exact ⟨hpx hz,hpx⟩
  · rintro ⟨A,⟨⟨⟨_,hc,hcard⟩,_⟩,hh⟩,himg⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.1 himg
    obtain ⟨_,hpx⟩ := mem_filter.1 hp
    refine ⟨⟨?_,connected_shift _ hc,by simpa using hcard⟩,(stable _ _).2 hh⟩
    intro q hq
    apply shift_spec.2
    simpa using hpx (mem_image.2 ⟨q,hq,rfl⟩)

def square : Shape := {(1,1),(1,0),(0,1),(0,0)}

theorem square_connected : Connected square := by
  have hc := singleton_connected ((0,0):Cell)
  have h1 : Connected ({(0,1),(0,0)} : Shape) :=
    insert_connected hc (p:=(0,0)) (by decide) (by unfold near; decide)
  have h2 : Connected ({(1,0),(0,1),(0,0)} : Shape) :=
    insert_connected h1 (p:=(0,0)) (by decide) (by unfold near; decide)
  exact insert_connected h2 (p:=(1,0)) (by decide) (by unfold near; decide)

theorem square_marked (k : ℕ) (H : Shape → Prop) [DecidablePred H]
    (stable : ∀ d A, H (shift d A) ↔ H A) :
    ((grow k square).filter H).card =
      ∑ A ∈ (fixed (k+3)).filter H, (anchors square A).card := by
  have h := marked_seed square_connected (by decide : (0:Cell) ∈ square) k H stable
  have hs : square.card=4 := by decide
  simpa only [hs,show 4+k-1=k+3 by omega] using h

#print axioms canonical_unique
#print axioms marked_seed
#print axioms square_marked
end Blocks
