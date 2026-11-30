import Mathlib

namespace CairoGrid
open Finset
abbrev Tile := ℤ × ℤ × Bool
abbrev Dot (K : Type*) := K × K
def rot (r : ℕ) (v : Dot ℤ) : Dot ℤ :=
  match r with
  | 0 => v
  | 1 => (-v.2,v.1)
  | 2 => (-v.1,-v.2)
  | _ => (v.2,-v.1)
def orient (t : Tile) := ((t.1+t.2.1)%2).toNat + if t.2.2 then 2 else 0
def normals (f : Fin 5) : Dot ℤ × ℤ := match f.val with
  | 0 => ((0,-1),0)
  | 1 => ((2,-1),2)
  | 2 => ((-2,-1),2)
  | 3 => ((1,2),6)
  | _ => ((-1,2),6)

def cut (t : Tile) (f : Fin 5) : Dot ℤ × ℤ :=
  let n := rot (orient t) (normals f).1
  (n,(normals f).2+4*t.1*n.1+4*t.2.1*n.2)

def dot {K : Type*} [Ring K] (n : Dot ℤ) (u : Dot K) : K := n.1*u.1+n.2*u.2

def inside {K : Type*} [Ring K] [LT K] (D : K) (t : Tile) (u : Dot K) : Prop :=
  ∀ f : Fin 5, dot (cut t f).1 u < D*(cut t f).2

instance (D : ℤ) (t : Tile) (u : Dot ℤ) : Decidable (inside D t u) :=
  inferInstanceAs (Decidable (∀ f : Fin 5, dot (cut t f).1 u < D*(cut t f).2))

def closed {K : Type*} [Ring K] [LE K] (D : K) (t : Tile) (u : Dot K) : Prop :=
  ∀ f : Fin 5, dot (cut t f).1 u ≤ D*(cut t f).2

def distSq {K : Type*} [Ring K] (u v : Dot K) := (u.1-v.1)^2+(u.2-v.2)^2
def realDot (u : Dot ℤ) : Dot ℝ := (u.1,u.2)
def mix (u v : Dot ℝ) (a : ℝ) : Dot ℝ := ((1-a)*u.1+a*v.1,(1-a)*u.2+a*v.2)

theorem inside_cast (D : ℤ) (t : Tile) (u : Dot ℤ) (h : inside D t u) :
    inside (D:ℝ) t (realDot u) := by
  intro f
  have hf := h f
  dsimp [dot,realDot] at *
  exact_mod_cast hf

theorem inside_mix {D : ℝ} {t : Tile} {u v : Dot ℝ} (hu : inside D t u) (hv : inside D t v)
    {a : ℝ} (ha : a∈Set.Icc 0 1) : inside D t (mix u v a) := by
  intro f
  have h := hu f
  have h' := hv f
  have hi : 0 ≤ 1-a := by linarith [ha.2]
  have eq : dot (cut t f).1 (mix u v a) =
      (1-a)*dot (cut t f).1 u+a*dot (cut t f).1 v := by simp [dot,mix]; ring
  rw [eq]
  by_cases pos : a=0
  · simpa [pos] using h
  · nlinarith [mul_le_mul_of_nonneg_left h.le hi,mul_lt_mul_of_pos_left h' (lt_of_le_of_ne ha.1 (Ne.symm pos))]

theorem distance_interval {D : ℝ} {i j : Tile} {u v w q : Dot ℝ}
    (hu : inside D i u) (hv : inside D j v) (hw : inside D i w) (hq : inside D j q)
    {r : ℝ} (lo : distSq u v ≤ r) (hi : r ≤ distSq w q) :
    ∃ x y : Dot ℝ, inside D i x ∧ inside D j y ∧ distSq x y=r := by
  let g (a : ℝ) := distSq (mix u w a) (mix v q a)
  have hg : Continuous g := by dsimp [g,mix,distSq]; fun_prop
  have hr : r∈Set.Icc (g 0) (g 1) := by simpa [g,mix,distSq] using And.intro lo hi
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hg.continuousOn hr
  exact ⟨_,_,inside_mix hu hw ha,inside_mix hv hq ha,he⟩

/-- The short side has length 2D. The horizontal chord at height 2D has length
4D, with only its endpoints on the boundary. -/
theorem internal_unit_pair {D : ℝ} (hd : 1/4 < D) :
    ∃ x y : Dot ℝ, inside D (0,0,false) x ∧ inside D (0,0,false) y ∧ distSq x y=1 := by
  refine ⟨(-(1/2),2*D),(1/2,2*D),?_,?_,?_⟩
  · intro f; fin_cases f <;> norm_num [cut,orient,rot,normals,dot] <;> linarith
  · intro f; fin_cases f <;> norm_num [cut,orient,rot,normals,dot] <;> linarith
  · norm_num [distSq]

def stretch (a : ℝ) (z : Dot ℝ) : Dot ℝ := (a*z.1,a*z.2)

theorem inside_stretch {a d : ℝ} (ha : 0 < a) {t : Tile} {z : Dot ℝ} (hz : inside d t z) :
    inside (a*d) t (stretch a z) := by
  intro f
  have h := mul_lt_mul_of_pos_left (hz f) ha
  dsimp [dot,stretch] at *; linarith

theorem dist_stretch (a : ℝ) (x y : Dot ℝ) :
    distSq (stretch a x) (stretch a y)=a^2*distSq x y := by simp [distSq,stretch]; ring

#print axioms distance_interval
#print axioms internal_unit_pair
end CairoGrid
