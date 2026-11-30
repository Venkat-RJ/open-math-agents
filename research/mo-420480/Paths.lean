import Mathlib

/-!
# Generator data for partial actions of groups

MO 420480 uses partial bijections and left composition. We use their graphs.
The product of a path of value g followed by a path of value h is h * g.
-/

namespace PartialActionExtension

variable {G I X : Type*} [Group G]

/-- A graph of a unital premorphism from a group to the partial bijections of X. -/
structure Action (G X : Type*) [Group G] where
  rel : G → X → X → Prop
  functional : ∀ {g x y z}, rel g x y → rel g x z → y = z
  identity : ∀ {x y}, rel 1 x y ↔ x = y
  inverse : ∀ {g x y}, rel g x y ↔ rel g⁻¹ y x
  compose : ∀ {g h x y z}, rel g x y → rel h y z → rel (h * g) x z

/-- A path uses prescribed generator arrows, reversed arrows and concatenation. -/
inductive Reach (s : I → G) (D : I → X → X → Prop) : G → X → X → Prop
  | refl (x) : Reach s D 1 x x
  | edge (i x y) : D i x y → Reach s D (s i) x y
  | rev {g x y} : Reach s D g x y → Reach s D g⁻¹ y x
  | join {g h x y z} : Reach s D g x y → Reach s D h y z → Reach s D (h * g) x z

variable {s : I → G} {D : I → X → X → Prop}

def Extends (A : Action G X) (s : I → G) (D : I → X → X → Prop) : Prop :=
  ∀ i x y, A.rel (s i) x y ↔ D i x y

def Generated (A : Action G X) (s : I → G) (D : I → X → X → Prop) : Prop :=
  ∀ g x y, A.rel g x y ↔ Reach s D g x y

theorem forced {A : Action G X} (ext : Extends A s D) {g x y}
    (walk : Reach s D g x y) : A.rel g x y := by
  induction walk with
  | refl x => exact A.identity.mpr rfl
  | edge i x y p => exact (ext i x y).mpr p
  | rev _ ih => exact A.inverse.mp ih
  | join _ _ ha hb => exact A.compose ha hb

/-- It suffices to check identity paths and paths carrying one generator label. -/
def Consistent (s : I → G) (D : I → X → X → Prop) : Prop :=
  (∀ {x y}, Reach s D 1 x y → x = y) ∧
  (∀ i x y, Reach s D (s i) x y → D i x y)

theorem consistent_of_extension {A : Action G X} (ext : Extends A s D) : Consistent s D :=
  ⟨fun h => A.identity.mp (forced ext h), fun i x y h => (ext i x y).mp (forced ext h)⟩

/-- Canonical generated extension. -/
def pathAction (h : Consistent s D) : Action G X where
  rel := Reach s D
  functional := by
    intro g x y z hy hz
    apply h.1
    simpa using (Reach.join (Reach.rev hy) hz)
  identity := by
    intro x y
    exact ⟨h.1,fun eq => eq ▸ Reach.refl x⟩
  inverse := by
    intro g x y
    exact ⟨Reach.rev,fun w => by simpa using Reach.rev w⟩
  compose := Reach.join

theorem generated_extension_iff :
    (∃ A : Action G X, Extends A s D ∧ Generated A s D) ↔ Consistent s D := by
  refine ⟨fun ⟨_,h,_⟩ => consistent_of_extension h,?_⟩
  intro h
  refine ⟨pathAction h,?_,fun _ _ _ => Iff.rfl⟩
  exact fun i x y => ⟨h.2 i x y, Reach.edge i x y⟩

theorem extension_iff_generated :
    (∃ A : Action G X, Extends A s D) ↔ ∃ A : Action G X, Extends A s D ∧ Generated A s D :=
  ⟨fun ⟨_,h⟩ => generated_extension_iff.mpr (consistent_of_extension h),
   fun ⟨A,h,_⟩ => ⟨A,h⟩⟩

/-- At a fixed vertex the labels of closed walks form a subgroup. -/
def loops (s : I → G) (D : I → X → X → Prop) (o : X) : Subgroup G where
  carrier := {g | Reach s D g o o}
  one_mem' := Reach.refl o
  mul_mem' := fun a b => Reach.join b a
  inv_mem' := Reach.rev

/-- One subgroup-membership test detects all paths of a specified label
between two vertices in the same connected component. -/
theorem reach_iff_membership {o x y : X} {a b g : G} (ax : Reach s D a o x)
    (byy : Reach s D b o y) :
    Reach s D g x y ↔ b⁻¹ * g * a ∈ loops s D o := by
  constructor
  · intro w
    simpa [mul_assoc,loops] using Reach.join (Reach.join ax w) (Reach.rev byy)
  · intro w
    change Reach s D (b⁻¹ * g * a) o o at w
    simpa [mul_assoc] using Reach.join (Reach.join (Reach.rev ax) w) byy

/-- Labels of edges transported to the base vertex along chosen paths. -/
def edgeLabels (s : I → G) (D : I → X → X → Prop) (pot : X → G) : Set G :=
  {k | ∃ i x y, D i x y ∧ (pot y)⁻¹ * s i * pot x = k}

theorem reach_in_closure (pot : X → G) {g x y} (w : Reach s D g x y) :
    (pot y)⁻¹ * g * pot x ∈ Subgroup.closure (edgeLabels s D pot) := by
  let H := Subgroup.closure (edgeLabels s D pot)
  change _ ∈ H
  induction w with
  | refl x => simp
  | edge i x y d => exact Subgroup.subset_closure ⟨i,x,y,d,rfl⟩
  | @rev g x y _ ih =>
    simpa [mul_assoc] using H.inv_mem ih
  | @join g h x y z _ _ ih jk =>
    simpa [mul_assoc] using H.mul_mem jk ih

/-- Finite input graphs give finitely many transported labels, one for each
edge. Their generated subgroup is precisely the group of loop labels. -/
theorem loops_eq_closure {o : X} (pot : X → G) (atRoot : pot o = 1)
    (paths : ∀ x, Reach s D (pot x) o x) :
    loops s D o = Subgroup.closure (edgeLabels s D pot) := by
  apply le_antisymm
  · intro g hg
    change Reach s D g o o at hg
    simpa [atRoot] using reach_in_closure pot hg
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨i,x,y,edge,rfl⟩
    exact (reach_iff_membership (paths x) (paths y)).mp (Reach.edge i x y edge)

end PartialActionExtension
#print axioms PartialActionExtension.generated_extension_iff
#print axioms PartialActionExtension.reach_iff_membership
#print axioms PartialActionExtension.loops_eq_closure
