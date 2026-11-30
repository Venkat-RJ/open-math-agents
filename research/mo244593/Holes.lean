import Marked

namespace Blocks
open Finset

/-- No step from T reaches an empty site outside T. -/
def sealed (A T : Shape) : Prop := ∀ p∈T, neighbors p ⊆ T ∪ A

/-- A nonempty finite closed set of empty cells witnesses a bounded empty component. -/
def HasHole (A : Shape) : Prop :=
  ∃ T : Shape, T.Nonempty ∧ Disjoint T A ∧ sealed A T

theorem hole_shift_one {A : Shape} (d : Cell) (h : HasHole A) : HasHole (shift d A) := by
  obtain ⟨T,⟨p,hp⟩,hdis,hclosed⟩ := h
  refine ⟨shift d T,⟨p+d,mem_image.2 ⟨p,hp,rfl⟩⟩,?_,?_⟩
  · apply disjoint_left.2
    intro x hx hx'
    exact disjoint_left.1 hdis (shift_spec.1 hx) (shift_spec.1 hx')
  · intro x hx y hy
    have hnear := neighbors_spec x y |>.1 hy
    have hn : y-d ∈ neighbors (x-d) := (neighbors_spec _ _).2 (by simpa [near] using hnear)
    rcases mem_union.1 (hclosed _ (shift_spec.1 hx) hn) with ht | ha
    · exact mem_union_left _ (shift_spec.2 ht)
    · exact mem_union_right _ (shift_spec.2 ha)

theorem hole_shift (A : Shape) (d : Cell) : HasHole (shift d A) ↔ HasHole A :=
  ⟨fun h => by simpa using hole_shift_one (-d) h, hole_shift_one d⟩

def radius (A : Shape) := A.sup (fun p => p.1.natAbs+p.2.natAbs)

theorem abs_bound {A : Shape} {p : Cell} (hp : p ∈ A) :
    -(radius A : ℤ) ≤ p.1 ∧ p.1 ≤ radius A ∧ -(radius A : ℤ) ≤ p.2 ∧ p.2 ≤ radius A := by
  have h : p.1.natAbs+p.2.natAbs ≤ radius A := le_sup (f:=fun q : Cell => q.1.natAbs+q.2.natAbs) hp
  have h₁ := Int.natAbs_of_nonneg (a:=p.1)
  have h₂ := Int.natAbs_of_nonneg (a:=p.2)
  have h₃ := Int.natAbs_of_nonneg (a:= -p.1)
  have h₄ := Int.natAbs_of_nonneg (a:= -p.2)
  simp only [Int.natAbs_neg] at h₃ h₄
  omega

def axisRange (r : ℕ) : Finset ℤ := (range (2*r+1)).image (fun k : ℕ => (k:ℤ)-r)

theorem in_range {x : ℤ} {r : ℕ} : x ∈ axisRange r ↔ -(r:ℤ) ≤ x ∧ x ≤ r := by
  constructor
  · intro h; obtain ⟨k,hk,rfl⟩ := mem_image.1 h; simp [mem_range] at hk; omega
  · rintro ⟨hlo,hhi⟩
    apply mem_image.2
    exact ⟨(x+r).toNat,mem_range.2 (by omega),by omega⟩

theorem trap_extreme {T A : Shape} (h : sealed A T) {p : Cell} (hp : p∈T)
    (g : Cell → ℤ) (v : Cell) (step : v∈steps) (inc : ∀ t, g (t+v)=g t+1)
    (bound : ∀ a∈A, g a ≤ radius A) : g p < radius A := by
  obtain ⟨t,ht,high⟩ := T.exists_max_image g ⟨p,hp⟩
  have hv : t+v ∈ neighbors t := (neighbors_spec _ _).2 (by simpa [near] using step)
  rcases mem_union.1 (h _ ht hv) with hin|hin
  · have hx := high _ hin; rw [inc] at hx; omega
  · have hx := bound _ hin; rw [inc] at hx; have := high _ hp; omega

def box (A : Shape) := axisRange (radius A) ×ˢ axisRange (radius A)

theorem trap_inside {T A : Shape} (h : sealed A T) : T ⊆ box A := by
  intro p hp
  have east := trap_extreme h hp Prod.fst (1,0) (by decide) (by intro; rfl) (fun a ha => (abs_bound ha).2.1)
  have west := trap_extreme h hp (fun a => -a.1) (-1,0) (by decide)
    (by intro t; change -(t.1 + -1) = -t.1+1; omega) (fun a ha => by have := (abs_bound ha).1; omega)
  have north := trap_extreme h hp Prod.snd (0,1) (by decide) (by intro; rfl) (fun a ha => (abs_bound ha).2.2.2)
  have south := trap_extreme h hp (fun a => -a.2) (0,-1) (by decide)
    (by intro t; change -(t.2 + -1) = -t.2+1; omega) (fun a ha => by have := (abs_bound ha).2.2.1; omega)
  simp only [box,mem_product,in_range]
  change -p.1 < _ at west
  change -p.2 < _ at south
  omega

/-- Peel off empty sites that have a neighbor outside the current region and the animal. -/
def peel (A T : Shape) := T.filter (fun p => neighbors p ⊆ T∪A)

def interior (A T : Shape) : Shape :=
  if _h : peel A T = T then T else interior A (peel A T)
termination_by T.card
decreasing_by
  exact card_lt_card ((filter_subset _ _).ssubset_of_ne _h)

theorem interior_spec (A T : Shape) :
    interior A T ⊆ T ∧ sealed A (interior A T) ∧
    ∀ U ⊆ T, sealed A U → U ⊆ interior A T := by
  rw [interior]
  split
  next he =>
    refine ⟨Subset.rfl,?_,fun _ h _ => h⟩
    intro p hp
    exact (mem_filter.1 (he.symm ▸ hp : p ∈ peel A T)).2
  next h =>
    obtain ⟨hin,hseal,hmax⟩ := interior_spec A (peel A T)
    refine ⟨hin.trans (filter_subset _ _),hseal,?_⟩
    intro U hut hu
    apply hmax U _ hu
    intro p hp
    exact mem_filter.2 ⟨hut hp, (hu p hp).trans (Finset.union_subset_union hut Subset.rfl)⟩
termination_by T.card
decreasing_by
  apply card_lt_card ((filter_subset _ _).ssubset_of_ne _)
  assumption

def holeFree (A : Shape) : Bool := interior A (box A \ A) == ∅

theorem holeFree_iff (A : Shape) : holeFree A = true ↔ ¬HasHole A := by
  have ⟨hin,hseal,hmax⟩ := interior_spec A (box A \ A)
  simp only [holeFree,beq_iff_eq]
  constructor
  · rintro he ⟨T,⟨t,ht⟩,hd,hs⟩
    have hh := hmax T (fun p hp => mem_sdiff.2 ⟨trap_inside hs hp,disjoint_left.1 hd hp⟩) hs ht
    simp [he] at hh
  · intro nh
    by_contra he
    apply nh
    exact ⟨_,nonempty_iff_ne_empty.2 he,disjoint_left.2 (fun _ hx => (mem_sdiff.1 (hin hx)).2),hseal⟩

theorem holeFree_shift (d : Cell) (A : Shape) : holeFree (shift d A) = true ↔ holeFree A = true := by
  simp only [holeFree_iff,hole_shift]

#print axioms trap_inside
#print axioms holeFree_iff
#print axioms holeFree_shift
end Blocks
