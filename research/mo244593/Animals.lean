import Mathlib

namespace Blocks
open Finset

abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell

def steps : Shape := {(1,0),(-1,0),(0,1),(0,-1)}
def near (p q : Cell) : Prop := q-p ∈ steps
def neighbors (p : Cell) : Shape := steps.image (fun d => d+p)

theorem neighbors_spec (p q : Cell) : q ∈ neighbors p ↔ near p q := by
  constructor
  · rintro h
    obtain ⟨d,hd,rfl⟩ := mem_image.1 h
    simpa [near] using hd
  · intro h
    exact mem_image.2 ⟨q-p,h,sub_add_cancel _ _⟩

theorem near_symm {p q : Cell} (h : near p q) : near q p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [near,steps,Prod.mk_sub_mk,mem_insert,mem_singleton,Prod.mk.injEq] at *
  omega

/-- Every nonempty proper subset has an edge to the rest of the shape. -/
def Connected (A : Shape) : Prop :=
  ∀ T : Shape, T ⊂ A → T.Nonempty → ∃ p ∈ T, ∃ q ∈ A, q ∉ T ∧ near p q

theorem singleton_connected (p : Cell) : Connected {p} := by
  intro T hs ⟨q,hq⟩
  have he : q=p := mem_singleton.1 (hs.subset hq)
  subst q
  exact (hs.not_ge (singleton_subset_iff.2 hq)).elim

theorem insert_connected {A : Shape} (hA : Connected A) {p q : Cell}
    (hp : p ∈ A) (he : near p q) : Connected (insert q A) := by
  intro T hT hne
  by_cases ha : A ⊆ T
  · have hq : q ∉ T := fun h => hT.not_ge (insert_subset h ha)
    exact ⟨p,ha hp,q,mem_insert_self _ _,hq,he⟩
  · have ht : T ∩ A ⊂ A := by
      apply (inter_subset_right).ssubset_of_ne
      intro eq
      exact ha (by rw [←eq]; exact inter_subset_left)
    by_cases hi : (T ∩ A).Nonempty
    · obtain ⟨a,ha',b,hb,hn,hnear⟩ := hA _ ht hi
      exact ⟨a,(mem_inter.1 ha').1,b,mem_insert_of_mem hb,
        fun h => hn (mem_inter.2 ⟨h,hb⟩),hnear⟩
    · obtain ⟨x,hx⟩ := hne
      rcases mem_insert.1 (hT.subset hx) with rfl | hxa
      · exact ⟨x,hx,p,mem_insert_of_mem hp,fun h => hi ⟨p,mem_inter.2 ⟨h,hp⟩⟩,near_symm he⟩
      · exact (hi ⟨x,mem_inter.2 ⟨hx,hxa⟩⟩).elim

def frontier (A : Shape) : Shape := (A.biUnion neighbors) \ A

theorem frontier_spec {q : Cell} {A : Shape} :
    q ∈ frontier A ↔ q ∉ A ∧ ∃ p ∈ A, near p q := by
  simp [frontier,neighbors_spec,and_comm]

/-- Grow the connected seed S by exactly k cells. Equal sets are deduplicated. -/
def grow : ℕ → Shape → Finset Shape
  | 0, S => {S}
  | k+1, S => (frontier S).biUnion (fun q => grow k (insert q S))

theorem grow_spec {k : ℕ} {S A : Shape} (hS : Connected S) (hs : S.Nonempty) :
    A ∈ grow k S ↔ S ⊆ A ∧ Connected A ∧ A.card = S.card+k := by
  induction k generalizing S with
  | zero =>
    simp only [grow,mem_singleton,add_zero]
    constructor
    · rintro rfl; exact ⟨Subset.rfl,hS,rfl⟩
    · rintro ⟨h,_,hc⟩; exact (eq_of_subset_of_card_le h hc.le).symm
  | succ k ih =>
    simp only [grow,mem_biUnion]
    constructor
    · rintro ⟨q,hq,hgrow⟩
      obtain ⟨hout,p,hp,hedge⟩ := frontier_spec.1 hq
      obtain ⟨hin,hconn,hcard⟩ := (ih (insert_connected hS hp hedge) (insert_nonempty q S)).1 hgrow
      exact ⟨(subset_insert _ _).trans hin,hconn,by rw [card_insert_of_notMem hout] at hcard; omega⟩
    · rintro ⟨hin,hconn,hcard⟩
      have hproper : S ⊂ A := hin.ssubset_of_ne (by intro he; rw [he] at hcard; omega)
      obtain ⟨p,hp,q,hq,hout,hedge⟩ := hconn S hproper hs
      refine ⟨q,frontier_spec.2 ⟨hout,p,hp,hedge⟩,
        (ih (insert_connected hS hp hedge) (insert_nonempty q S)).2 ⟨insert_subset hq hin,hconn,?_⟩⟩
      rw [card_insert_of_notMem hout]; omega

def shift (d : Cell) (A : Shape) := A.image (fun p => p+d)

theorem shift_spec {d p : Cell} {A : Shape} : p ∈ shift d A ↔ p-d ∈ A := by
  constructor
  · intro h; obtain ⟨a,ha,rfl⟩ := mem_image.1 h; simpa using ha
  · intro h; exact mem_image.2 ⟨p-d,h,sub_add_cancel _ _⟩

@[simp] theorem shift_card (d : Cell) (A : Shape) : (shift d A).card = A.card :=
  card_image_of_injective _ (add_left_injective d)

@[simp] theorem shift_add (d e : Cell) (A : Shape) : shift d (shift e A) = shift (e+d) A := by
  ext p
  simp only [shift_spec]
  rw [show p-d-e = p-(e+d) by abel]

@[simp] theorem shift_zero (A : Shape) : shift 0 A = A := by simp [shift]

theorem connected_shift (d : Cell) {A : Shape} (hc : Connected A) : Connected (shift d A) := by
  intro T hT ht
  have hin : shift (-d) T ⊆ A := by
    intro p hp
    have hp' := hT.subset (shift_spec.1 hp)
    exact (by simpa using shift_spec.1 hp')
  have hprop : shift (-d) T ⊂ A := hin.ssubset_of_ne (by
    intro he
    have h := congrArg (shift d) he
    exact hT.ne (by simpa using h))
  obtain ⟨u,hu⟩ := ht
  have hne : (shift (-d) T).Nonempty := ⟨u+(-d),mem_image.2 ⟨u,hu,rfl⟩⟩
  obtain ⟨a,ha,b,hb,hout,he⟩ := hc _ hprop hne
  refine ⟨a+d,by simpa using shift_spec.1 ha,b+d,mem_image.2 ⟨b,hb,rfl⟩,?_,?_⟩
  · intro hh; exact hout (shift_spec.2 (by simpa using hh))
  · simpa [near] using he

def rooted (k : ℕ) : Finset Shape := grow k {0}

theorem rooted_spec {k : ℕ} {A : Shape} :
    A ∈ rooted k ↔ 0 ∈ A ∧ Connected A ∧ A.card = k+1 := by
  simpa [rooted,add_comm] using (grow_spec (A:=A) (k:=k) (singleton_connected 0) (singleton_nonempty 0))

#print axioms grow_spec
#print axioms rooted_spec
#print axioms connected_shift
end Blocks
