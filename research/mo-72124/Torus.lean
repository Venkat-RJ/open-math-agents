import Mathlib

/-! # Two Hamiltonian cycles of different homotopy lengths

Source: https://mathoverflow.net/questions/72124
Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.

We realize the grid Cayley graph of (Z/4Z)² in the flat square torus. Its
cyclic order is east, north, west, south at each vertex. A cycle is described
by the successive vertices of its lift to the square lattice, starting at zero.
-/
namespace CayleyTorus

abbrev Lattice := ℤ × ℤ
abbrev Plane := ℝ × ℝ
abbrev Torus (n : ℕ) := AddCircle (n : ℝ) × AddCircle (n : ℝ)

def vertex (n : ℕ) (a : Lattice) : ZMod n × ZMod n := (a.1, a.2)

def neighboring (a b : Lattice) : Bool :=
  decide ((b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1)

def endpoint (a : Lattice) : List Lattice → Lattice
  | [] => a
  | b :: rest => endpoint b rest

def unitSteps (a : Lattice) : List Lattice → Bool
  | [] => true
  | b :: rest => neighboring a b && unitSteps b rest

/-- Exactly one visit to each vertex before returning to the origin. -/
def Hamiltonian (n : ℕ) (walk : List Lattice) : Prop :=
  unitSteps 0 walk = true ∧ vertex n (endpoint 0 walk) = 0 ∧
  ((0 :: walk).dropLast.map (vertex n)).Nodup ∧ walk.length = n*n

instance (n : ℕ) [NeZero n] (walk : List Lattice) : Decidable (Hamiltonian n walk) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def point (a : Lattice) : Plane := (a.1, a.2)

noncomputable def trace (a : Lattice) : (w : List Lattice) → Path (point a) (point (endpoint a w))
  | [] => Path.refl _
  | b :: rest => (Path.segment (point a) (point b)).trans (trace b rest)

noncomputable def project (n : ℕ) : C(Plane, Torus n) :=
  ⟨fun p => (p.1, p.2), (AddCircle.continuous_mk' _ |>.comp continuous_fst).prodMk
    (AddCircle.continuous_mk' _ |>.comp continuous_snd)⟩

noncomputable def realize (n : ℕ) (w : List Lattice) : C(unitInterval, Torus n) :=
  (project n).comp (trace 0 w).toContinuousMap

noncomputable def meridian (n : ℕ) : C(unitInterval, Torus n) :=
  (project n).comp (Path.segment (0 : Plane) (0,(n : ℝ))).toContinuousMap

/-- The first loop is trivial. The second represents a standard meridian,
which the final clause verifies is nontrivial in the actual topological torus. -/
def HasWitness : Prop := ∃ n : ℕ, 3 ≤ n ∧ ∃ a b : List Lattice,
  Hamiltonian n a ∧ Hamiltonian n b ∧
  (realize n a).HomotopicRel (ContinuousMap.const _ 0) {0,1} ∧
  (realize n b).HomotopicRel (meridian n) {0,1} ∧
  ¬(meridian n).HomotopicRel (ContinuousMap.const _ 0) {0,1}

def interior : List Lattice := [
  (1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(2,2),
  (3,2),(3,3),(2,3),(1,3),(0,3),(0,2),(0,1),(0,0)]

def wrapping : List Lattice := [
  (1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2),
  (1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(0,3),(0,4)]

theorem interior_hamiltonian : Hamiltonian 4 interior := by decide
theorem wrapping_hamiltonian : Hamiltonian 4 wrapping := by decide

theorem meridian_is_loop (n : ℕ) : meridian n 0 = 0 ∧ meridian n 1 = 0 := by
  constructor
  · change project n ((Path.segment (0 : Plane) (0, (n : ℝ))) 0) = 0
    rw [Path.source]
    rfl
  · change project n ((Path.segment (0 : Plane) (0, (n : ℝ))) 1) = 0
    rw [Path.target]
    exact Prod.ext rfl (AddCircle.coe_period (n : ℝ))

private theorem interior_null : (realize 4 interior).HomotopicRel (ContinuousMap.const _ 0) {0,1} := by
  have h := SimplyConnectedSpace.paths_homotopic (trace 0 interior) (Path.refl (point 0))
  have hc : (project 4).comp (Path.refl (point 0)).toContinuousMap = ContinuousMap.const _ 0 := by
    ext t <;> simp [project, point]
  rw [← hc]
  exact (show (trace 0 interior).toContinuousMap.HomotopicRel (Path.refl (point 0)).toContinuousMap {0,1} from h).comp_continuousMap (project 4)

private theorem wrapping_meridian : (realize 4 wrapping).HomotopicRel (meridian 4) {0,1} := by
  have h := SimplyConnectedSpace.paths_homotopic (trace 0 wrapping) (Path.segment (point 0) (point (0,4)))
  have ha : point 0 = (0 : Plane) := by ext <;> simp [point]
  have hb : point (0,4) = ((0, ((4 : ℕ):ℝ)) : Plane) := by ext <;> norm_num [point]
  unfold meridian
  rw [← ha, ← hb]
  exact (show (trace 0 wrapping).toContinuousMap.HomotopicRel (Path.segment (point 0) (point (0,4))).toContinuousMap {0,1} from h).comp_continuousMap (project 4)

private theorem meridian_nontrivial : ¬(meridian 4).HomotopicRel (ContinuousMap.const _ 0) {0,1} := by
  intro h
  let circ : C(ℝ, AddCircle (4 : ℝ)) := ⟨_, AddCircle.continuous_mk' _⟩
  let s : C(unitInterval, ℝ) := (ContinuousMap.snd : C(Plane,ℝ)).comp (Path.segment (0 : Plane) (0,(4 : ℝ))).toContinuousMap
  let z : C(unitInterval, ℝ) := ContinuousMap.const _ 0
  have h' : (circ.comp s).HomotopicRel (circ.comp z) {0,1} :=
    h.comp_continuousMap (ContinuousMap.snd : C(Torus 4,AddCircle (4 : ℝ)))
  have start : s 0 = 0 := by simp [s]
  let cov := AddCircle.isCoveringMap_coe (4 : ℝ)
  have a : (circ.comp s) 0 = (0 : AddCircle (4 : ℝ)) := by
    change circ (s 0) = 0
    rw [start]
    rfl
  have b : (circ.comp z) 0 = (0 : AddCircle (4 : ℝ)) := rfl
  have hs := (cov.eq_liftPath_iff' (γ := circ.comp s) (e := 0) a (Γ := s)).2 ⟨rfl,start⟩
  have hz := (cov.eq_liftPath_iff' (γ := circ.comp z) (e := 0) b (Γ := z)).2 ⟨rfl,rfl⟩
  have he := cov.liftPath_apply_one_eq_of_homotopicRel h' 0 a b
  rw [← hs, ← hz] at he
  norm_num [s,z] at he

theorem answer : HasWitness :=
  ⟨4, by decide, interior, wrapping, interior_hamiltonian, wrapping_hamiltonian,
    interior_null, wrapping_meridian, meridian_nontrivial⟩

end CayleyTorus
