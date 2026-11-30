import Paths

namespace PartialActionExtension

variable {I G X : Type*} [Group G]

abbrev Word (I : Type*) := List (I × Bool)

def value (s : I → G) (l : I × Bool) : G := if l.2 then s l.1 else (s l.1)⁻¹

/-- Words are stored in order of traversal, so they multiply from the left. -/
def wordValue (s : I → G) : Word I → G
  | [] => 1
  | l :: w => wordValue s w * value s l

def signed (D : I → X → X → Prop) (l : I × Bool) (x z : X) : Prop :=
  if l.2 then D l.1 x z else D l.1 z x

def Travel (D : I → X → X → Prop) : Word I → X → X → Prop
  | [], x, y => x = y
  | l :: w, x, y => ∃ z, signed D l x z ∧ Travel D w z y

theorem travel_reach {s : I → G} {D : I → X → X → Prop} {w : Word I} {x y}
    (h : Travel D w x y) : Reach s D (wordValue s w) x y := by
  induction w generalizing x with
  | nil => obtain rfl := h; exact Reach.refl _
  | cons l w ih =>
    obtain ⟨z,hz,hw⟩ := h
    apply Reach.join _ (ih hw)
    rcases l with ⟨i,b⟩
    cases b
    · exact Reach.rev (Reach.edge i z x hz)
    · exact Reach.edge i x z hz

/-- Changing the names of vertices preserves the finite word paths. -/
theorem travel_map {Y : Type*} {D : I → X → X → Prop} {D' : I → Y → Y → Prop}
    {f : X → Y} (edges : ∀ i a b, D i a b → D' i (f a) (f b))
    {w x y} (h : Travel D w x y) : Travel D' w (f x) (f y) := by
  induction w generalizing x with
  | nil => obtain rfl := h; rfl
  | cons l w ih =>
    obtain ⟨z,hz,hw⟩ := h
    refine ⟨f z,?_,ih hw⟩
    rcases l with ⟨i,b⟩
    cases b
    · exact edges i z x hz
    · exact edges i x z hz

def stabilizerAt (A : Action G X) (o : X) : Subgroup G where
  carrier := {g | A.rel g o o}
  one_mem' := A.identity.mpr rfl
  mul_mem' := fun a b => A.compose b a
  inv_mem' := A.inverse.mp

/-- Existential test on at most B vertices. All the data besides the
extension predicate have finite ranges when the generator list is finite. -/
def SeparatingDiagram (s : I → G) (W : List (Word I)) (v : Word I) (B : ℕ) : Prop :=
  ∃ n ≤ B, ∃ D : I → Fin n → Fin n → Prop, ∃ o q,
    o ≠ q ∧ (∀ w ∈ W, Travel D w o o) ∧ Travel D v o q ∧
    ∃ A : Action G (Fin n), Extends A s D ∧ Generated A s D

def wordSubgroup (s : I → G) (W : List (Word I)) : Subgroup G :=
  Subgroup.closure {g | g ∈ W.map (wordValue s)}

theorem nonmember_of_diagram {s : I → G} {W : List (Word I)} {v B}
    (h : SeparatingDiagram s W v B) : wordValue s v ∉ wordSubgroup s W := by
  obtain ⟨n,_,D,o,q,diff,loops,walk,A,ext,_⟩ := h
  have inc : wordSubgroup s W ≤ stabilizerAt A o := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hg
    exact forced ext (travel_reach (loops w hw))
  intro mem
  exact diff (A.functional (inc mem) (forced ext (travel_reach walk)))

/-- Track every point visited after the starting point in an ordinary action. -/
def stops {Z : Type*} [MulAction G Z] (s : I → G) : Word I → Z → List Z
  | [], _ => []
  | l :: w, z => let z' := value s l • z; z' :: stops s w z'

@[simp] theorem stops_length {Z : Type*} [MulAction G Z] (s : I → G) (w : Word I) (z : Z) :
    (stops s w z).length = w.length := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => simp [stops,ih]

/-- Restrict a genuine group action to a subset. -/
def restrictAction {Z : Type*} [MulAction G Z] (S : Set Z) : Action G S where
  rel g x y := g • (x : Z) = y
  functional := fun h j => Subtype.ext (h.symm.trans j)
  identity := by simp
  inverse := by
    intro g x y
    exact ⟨fun h => by rw [←h, inv_smul_smul],fun h => by rw [←h,smul_inv_smul]⟩
  compose := by
    intro g h x y z a b
    simpa [mul_smul, a] using b

theorem travel_stops {Z : Type*} [MulAction G Z] {S : Set Z} (s : I → G) (w : Word I)
    (x : S) (closed : ∀ z ∈ stops s w (x : Z), z ∈ S) :
    ∃ y : S, (y : Z) = wordValue s w • (x : Z) ∧
      Travel (fun i (a b : S) => s i • (a : Z) = (b : Z)) w x y := by
  induction w generalizing x with
  | nil => exact ⟨x,by simp [wordValue],rfl⟩
  | cons l w ih =>
    let z : S := ⟨value s l • (x : Z), closed _ (List.mem_cons_self)⟩
    obtain ⟨y,hy,walk⟩ := ih z (fun _ h => closed _ (List.mem_cons_of_mem _ h))
    refine ⟨y,by simpa [wordValue,mul_smul,z] using hy, z,?_,walk⟩
    rcases l with ⟨i,b⟩
    cases b
    · simp [signed,value,z]
    · rfl

/-- Rename vertices in a partial action. -/
def rename {Y : Type*} (A : Action G X) (e : X ≃ Y) : Action G Y where
  rel g x y := A.rel g (e.symm x) (e.symm y)
  functional := fun h j => e.symm.injective (A.functional h j)
  identity := by simp [A.identity]
  inverse := A.inverse
  compose := A.compose

def diagramBound (W : List (Word I)) (v : Word I) : ℕ :=
  1 + v.length + (W.map List.length).sum

theorem coset_fixed (H : Subgroup G) (g : G) :
    g • (QuotientGroup.mk (s := H) (1 : G)) = QuotientGroup.mk (1 : G) ↔ g ∈ H := by
  rw [eq_comm]
  change QuotientGroup.mk (s := H) (1 : G) = QuotientGroup.mk (g * 1) ↔ _
  simpa using (QuotientGroup.eq (s := H) (a := (1:G)) (b := g))

theorem diagram_of_nonmember {s : I → G} {W : List (Word I)} {v : Word I}
    (notmem : wordValue s v ∉ wordSubgroup s W) :
    SeparatingDiagram s W v (diagramBound W v) := by
  classical
  let H := wordSubgroup s W
  let Z := G ⧸ H
  let o : Z := QuotientGroup.mk (1 : G)
  let vertices : List Z := o :: stops s v o ++ W.flatMap (fun w => stops s w o)
  let S := vertices.toFinset
  have base : o ∈ S := by simp [S,vertices]
  let u : S := ⟨o,base⟩
  let D : I → S → S → Prop := fun i a b => s i • (a : Z) = (b : Z)
  have paths (w) (hw : w ∈ v :: W) :
      ∃ y : S, (y : Z) = wordValue s w • o ∧ Travel D w u y := by
    apply travel_stops s w u
    intro z hz
    have : z ∈ vertices := by
      rcases List.mem_cons.mp hw with rfl|hw
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hw,hz⟩))
    simpa [S] using this
  have closed (w) (hw : w ∈ W) : Travel D w u u := by
    obtain ⟨y,hy,hwalk⟩ := paths w (List.mem_cons_of_mem _ hw)
    have inside : wordValue s w ∈ H := Subgroup.subset_closure (List.mem_map_of_mem hw)
    have eq : y = u := Subtype.ext (hy.trans ((coset_fixed H _).mpr inside))
    simpa [eq] using hwalk
  obtain ⟨q,hq,walk⟩ := paths v List.mem_cons_self
  have ne : u ≠ q := by
    intro eq
    apply notmem
    apply (coset_fixed H _).mp
    exact hq.symm.trans (congrArg Subtype.val eq.symm)
  let e := Fintype.equivFin S
  let D' : I → Fin (Fintype.card S) → Fin (Fintype.card S) → Prop :=
    fun i a b => D i (e.symm a) (e.symm b)
  have transfer : ∀ i a b, D i a b → D' i (e a) (e b) := by simp [D']
  refine ⟨Fintype.card S,?_,D',e u,e q,e.injective.ne ne,
    fun w hw => travel_map transfer (closed w hw),travel_map transfer walk,?_⟩
  · rw [Fintype.card_coe]
    apply (List.toFinset_card_le _).trans
    simp [vertices,diagramBound,List.length_flatMap]
  · apply extension_iff_generated.mp
    exact ⟨rename (restrictAction (S : Set Z)) e,fun _ _ _ => Iff.rfl⟩

theorem subgroup_nonmembership_iff_finite_diagram (s : I → G) (W : List (Word I)) (v : Word I) :
    wordValue s v ∉ wordSubgroup s W ↔ SeparatingDiagram s W v (diagramBound W v) :=
  ⟨diagram_of_nonmember,nonmember_of_diagram⟩

end PartialActionExtension
#print axioms PartialActionExtension.subgroup_nonmembership_iff_finite_diagram
