import Mathlib

namespace SteinerSum
open Finset

abbrev Pt := ℝ × ℝ

/-- Reflecting in the horizontal midline exchanges the two diagonals. -/
def height (d : Bool) (y : ℝ) := if d then y else 1-y
def place (i : ℕ) (d : Bool) (x y : ℝ) : Pt := ((i:ℝ)+x,height d y)
def vertices (i : ℕ) (d h : Bool) : Fin 3 → Pt :=
  ![place i d 0 0, if h then place i d 0 1 else place i d 1 0, place i d 1 1]

/-- Affine barycentric coordinates on each of the two actual triangles. -/
def bary (i : ℕ) (d h : Bool) (p : Pt) : Fin 3 → ℝ :=
  let u := p.1-i
  let v := height d p.2
  if h then ![1-v,v-u,u] else ![1-u,u-v,v]

def form (i : ℕ) (d h : Bool) (p : Pt) := (∑ a, (bary i d h p a)^2)-1
def cell (i : ℕ) (d : Bool) (p : Pt) := form i d false p + form i d true p

theorem barycentric (i : ℕ) (d h : Bool) (p : Pt) :
    (∑ a, bary i d h p a) = 1 ∧
    (∑ a, bary i d h p a * (vertices i d h a).1) = p.1 ∧
    (∑ a, bary i d h p a * (vertices i d h a).2) = p.2 := by
  cases d <;> cases h <;> simp [Fin.sum_univ_succ,bary,vertices,place,height] <;>
    ring

theorem through_vertices (i : ℕ) (d h : Bool) (a : Fin 3) :
    form i d h (vertices i d h a) = 0 := by
  cases d <;> cases h <;> fin_cases a <;> simp [form,Fin.sum_univ_succ,bary,vertices,place,height]

def triangle (i : ℕ) (d h : Bool) (p : Pt) := ∀ a, 0 ≤ bary i d h p a
def interior (i : ℕ) (d h : Bool) (p : Pt) := ∀ a, 0 < bary i d h p a

theorem tile_square (i : ℕ) (d : Bool) (p : Pt) :
    ((∃ h, triangle i d h p) ↔ (i:ℝ) ≤ p.1 ∧ p.1 ≤ i+1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
    ¬ (interior i d false p ∧ interior i d true p) := by
  cases d <;> simp [triangle,interior,bary,height,Fin.forall_fin_succ,Bool.exists_bool] <;> grind

theorem triangle_interior (i : ℕ) (d h : Bool) (p : Pt) (hp : interior i d h p) :
    (i:ℝ) < p.1 ∧ p.1 < i+1 := by
  cases d <;> cases h <;> simp [interior,bary,height,Fin.forall_fin_succ] at hp <;> constructor <;> linarith

theorem cover_strip (n : ℕ) (hn : 0<n) (d : Fin n → Bool) (p : Pt)
    (hl : 0≤p.1) (hr : p.1≤n) (hb : 0≤p.2) (ht : p.2≤1) :
    ∃ (i : Fin n) (h : Bool), triangle i.val (d i) h p := by
  have split (q : ℕ) : 0 < q → p.1 ≤ q → ∃ i < q, (i:ℝ) ≤ p.1 ∧ p.1 ≤ i+1 := by
    induction q with
    | zero => simp
    | succ q ih =>
      intro _ top
      by_cases h : (q:ℝ) ≤ p.1
      · exact ⟨q, by omega, h, by exact_mod_cast top⟩
      · have hq : 0 < q := by
          apply Nat.pos_of_ne_zero
          rintro rfl
          exact h (by simpa using hl)
        obtain ⟨i,hiq,hi,hi'⟩ := ih hq (le_of_not_ge h)
        exact ⟨i, by omega, hi,hi'⟩
  obtain ⟨i,hi,lo,up⟩ := split n hn hr
  exact ⟨⟨i,hi⟩,(tile_square i (d ⟨i,hi⟩) p).1.mpr ⟨lo,up,hb,ht⟩⟩

/-- Squared distance to the shared circumcenter of one square's two triangles. -/
noncomputable def circle (i : ℕ) (p : Pt) : ℝ := (p.1-i-1/2)^2 + (p.2-1/2)^2

theorem circumcircle (i : ℕ) (d h : Bool) (a : Fin 3) :
    circle i (vertices i d h a) = 1/2 := by
  cases d <;> cases h <;> fin_cases a <;> simp [vertices,circle,place,height] <;> ring

theorem empty_circle (i j : ℕ) (b : Bool) :
    (1:ℝ)/2 ≤ circle i ((j:ℝ),if b then 1 else 0) := by
  have hz : 0 ≤ ((j:ℝ)-i)*((j:ℝ)-i-1) := by
    by_cases e : j ≤ i
    · have h : (j:ℝ) ≤ i := by exact_mod_cast e
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1≤j by omega)
      exact mul_nonneg (by linarith) (by linarith)
  cases b <;> simp [circle] <;> nlinarith

/-- The full contribution of changing one diagonal. -/
theorem flip (i : ℕ) (p : Pt) : cell i true p - cell i false p =
    -8*(p.1-i-1/2)*(p.2-1/2) := by
  simp [cell,form,bary,height,Fin.sum_univ_succ]; ring

def stripSum {I : Type*} [Fintype I] (index : I → ℕ) (d : I → Bool) (p : Pt) :=
  ∑ a, cell (index a) (d a) p

def moment0 {I : Type*} [Fintype I] (d : I → Bool) : ℝ := ∑ a, if d a then 1 else 0
def moment1 {I : Type*} [Fintype I] (index : I → ℕ) (d : I → Bool) : ℝ :=
  ∑ a, if d a then (index a : ℝ) else 0

theorem correction {I : Type*} [Fintype I] (index : I → ℕ) (d : I → Bool) (p : Pt) :
    stripSum index d p - stripSum index (fun _ => false) p =
    -8*(p.2-1/2)*(moment0 d*(p.1-1/2)-moment1 index d) := by
  unfold stripSum moment0 moment1
  rw [← sum_sub_distrib, Finset.sum_mul, ← sum_sub_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  cases e : d a
  · simp
  · simp [flip]; ring

/-- On a row of unit squares the polynomial records exactly two orientation
statistics: the count of rising diagonals and the sum of their positions. -/
theorem classify {I : Type*} [Fintype I] (index : I → ℕ) (d e : I → Bool) :
    (∀ p, stripSum index d p = stripSum index e p) ↔
    moment0 d = moment0 e ∧ moment1 index d = moment1 index e := by
  constructor
  · intro eq
    have h0 := correction index d (0,1)
    have h1 := correction index d (1,1)
    rw [eq] at h0 h1
    have he0 := correction index e (0,1)
    have he1 := correction index e (1,1)
    dsimp only at h0 h1 he0 he1
    constructor <;> linarith only [h0,h1,he0,he1]
  · rintro ⟨h0,h1⟩ p
    have h := correction index d p
    rw [h0,h1,← correction index e p] at h
    linarith

/-- Four consecutive squares admit two distinct choices with the same moments. -/
def orientation {k : ℕ} (code : Fin k → Bool) (a : Fin k × Fin 4) :=
  if a.2 = 0 ∨ a.2 = 3 then code a.1 else !(code a.1)
def column {k : ℕ} (a : Fin k × Fin 4) := 4*a.1.val+a.2.val

theorem block_same {k : ℕ} (code other : Fin k → Bool) (p : Pt) :
    stripSum column (orientation code) p = stripSum column (orientation other) p := by
  apply (classify _ _ _).mpr
  constructor
  · unfold moment0
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    cases h : code j <;> cases v : other j <;> simp [orientation,h,v] <;> decide
  · unfold moment1
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    cases h : code j <;> cases v : other j <;> simp [Fin.sum_univ_succ,orientation,column,h,v] <;> ring

/-- The actual unoriented diagonal as a two-point set of lattice sites. -/
def diagonal (i : ℕ) (d : Bool) : Finset (ℕ × Bool) := {(i,!d),(i+1,d)}

theorem diagonal_unique {i j : ℕ} {a b : Bool} (he : diagonal i a = diagonal j b) : i=j ∧ a=b := by
  have hi : (i,!a) ∈ diagonal j b := he ▸ by simp [diagonal]
  have ht : (i+1,a) ∈ diagonal j b := he ▸ by simp [diagonal]
  simp [diagonal,Prod.ext_iff] at hi ht
  grind

def diagonals {k : ℕ} (code : Fin k → Bool) : Finset (Finset (ℕ × Bool)) :=
  univ.image (fun a : Fin k × Fin 4 => diagonal (column a) (orientation code a))

theorem code_injective (k : ℕ) : Function.Injective (@diagonals k) := by
  intro c e eq
  funext j
  have h : diagonal (column (j, (0 : Fin 4))) (orientation c (j,0)) ∈ diagonals e := by
    rw [← eq]
    exact mem_image.mpr ⟨(j,0),mem_univ _,rfl⟩
  obtain ⟨⟨t,q⟩, -, he⟩ := mem_image.mp h
  obtain ⟨hi,hb⟩ := diagonal_unique he
  change 4*t.val+q.val=4*j.val+0 at hi
  have qlt := q.isLt
  have hq : q=0 := Fin.ext (by change q.val=0; omega)
  have ht : t=j := Fin.ext (by omega)
  simpa [hq,ht,orientation] using hb.symm

end SteinerSum


namespace SteinerSum

open Finset

/-- Coefficients with the mixed and linear terms written with a factor of two. -/
structure Conic where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  lx : ℝ
  ly : ℝ
  c : ℝ

def Conic.eval (q : Conic) (p : Pt) :=
  q.xx*p.1^2 + 2*q.xy*p.1*p.2 + q.yy*p.2^2 + 2*q.lx*p.1 + 2*q.ly*p.2 + q.c

/-- One affine barycentric coordinate per row. The constant t is the number
of triangle equations being summed. -/
def packed {I : Type*} [Fintype I] (u v w : I → ℝ) (t : ℝ) : Conic :=
  ⟨∑ i, u i ^ 2, ∑ i, u i*v i, ∑ i, v i^2, ∑ i, u i*w i, ∑ i, v i*w i, (∑ i, w i^2)-t⟩

theorem packed_eval {I : Type*} [Fintype I] (u v w : I → ℝ) (t : ℝ) (p : Pt) :
    (packed u v w t).eval p = (∑ i, (u i*p.1 + v i*p.2 + w i)^2)-t := by
  have expand (i : I) : (u i*p.1 + v i*p.2 + w i)^2 =
      u i^2*p.1^2 + (u i*v i)*(2*p.1*p.2) + v i^2*p.2^2 +
      (u i*w i)*(2*p.1) + (v i*w i)*(2*p.2) + w i^2 := by ring
  simp_rw [expand, sum_add_distrib, ← sum_mul]
  unfold Conic.eval packed
  ring

theorem coefficient_unique {q r : Conic} (h : ∀ p, q.eval p = r.eval p) : q = r := by
  have h0 := h (0,0); have h1 := h (1,0); have h2 := h (-1,0)
  have h3 := h (0,1); have h4 := h (0,-1); have h5 := h (1,1)
  simp [Conic.eval] at h0 h1 h2 h3 h4 h5
  cases q; cases r
  congr 1 <;> dsimp only at * <;> linarith only [h0,h1,h2,h3,h4,h5]

def Conic.det (q : Conic) := q.xx*q.yy-q.xy^2
noncomputable def Conic.center (q : Conic) : Pt :=
  ((q.xy*q.ly-q.yy*q.lx)/q.det,(q.xy*q.lx-q.xx*q.ly)/q.det)

theorem centered (q : Conic) (hd : q.det ≠ 0) (p : Pt) :
    q.eval p - q.eval q.center =
      q.xx*(p.1-q.center.1)^2 + 2*q.xy*(p.1-q.center.1)*(p.2-q.center.2) +
      q.yy*(p.2-q.center.2)^2 := by
  simp only [Conic.eval, Conic.center]
  field_simp [hd]
  unfold Conic.det
  ring

theorem center_minimum (q : Conic) (hx : 0<q.xx) (hd : 0<q.det) (p : Pt) (ne : p ≠ q.center) :
    q.eval q.center < q.eval p := by
  let x := p.1-q.center.1
  let y := p.2-q.center.2
  have hform := centered q hd.ne' p
  have hsquare : q.xx * (q.eval p - q.eval q.center) = (q.xx*x + q.xy*y)^2 + q.det*y^2 := by
    rw [hform]; dsimp only [x,y,Conic.det]; ring
  have hpos : 0 < q.xx * (q.eval p-q.eval q.center) := by
    rw [hsquare]
    by_cases hy : y=0
    · have hxx : x ≠ 0 := by
        intro he
        exact ne (Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp hy))
      simp [hy, mul_ne_zero hx.ne' hxx, sq_pos_of_ne_zero]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  exact sub_pos.mp (pos_of_mul_pos_right hpos hx.le)

/-- For homothets with fixed center, the exact enclosing level is the maximum
of the quadratic over the input sites. -/
theorem enclosing (q : Conic) (s : Finset Pt) (hs : s.Nonempty) :
    IsLeast {r : ℝ | ∀ p ∈ s, q.eval p ≤ r} (s.sup' hs q.eval) := by
  exact ⟨fun p hp => le_sup' q.eval hp, fun r hr => sup'_le hs q.eval hr⟩

theorem interiors_disjoint (d : ℕ → Bool) (i j : ℕ) (a b : Bool)
    (hne : (i,a) ≠ (j,b)) (p : Pt) :
    ¬ (interior i (d i) a p ∧ interior j (d j) b p) := by
  rintro ⟨hi,hj⟩
  by_cases e : i=j
  · subst j
    have h : a ≠ b := fun hab => hne (by rw [hab])
    cases a <;> cases b
    · exact h rfl
    · exact (tile_square i (d i) p).2 ⟨hi,hj⟩
    · exact (tile_square i (d i) p).2 ⟨hj,hi⟩
    · exact h rfl
  · have x := triangle_interior _ _ _ _ hi
    have y := triangle_interior _ _ _ _ hj
    rcases Nat.lt_or_gt_of_ne e with h | h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith

/-- The consecutive four-square blocks use every column of the strip once. -/
def stripColumn (k : ℕ) : Fin k × Fin 4 ≃ Fin (k*4) := finProdFinEquiv

theorem column_index {k} (s : Fin k × Fin 4) : (stripColumn k s).val = column s := by
  simp [stripColumn,finProdFinEquiv,column,add_comm,mul_comm]

theorem family_card (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by simp

end SteinerSum


namespace SteinerSum
open Finset

noncomputable def triangleCenter (i : ℕ) (d h : Bool) : Pt :=
  ((∑ a, (vertices i d h a).1)/3, (∑ a, (vertices i d h a).2)/3)

theorem centroid_bary (i : ℕ) (d h : Bool) (a : Fin 3) :
    bary i d h (triangleCenter i d h) a = 1/3 := by
  cases d <;> cases h <;> fin_cases a <;>
    simp [triangleCenter,Fin.sum_univ_succ,bary,vertices,place,height] <;> ring

theorem normalized (i : ℕ) (d h : Bool) (p : Pt) :
    form i d h p = (∑ a, (bary i d h p a - 1/3)^2) - 2/3 := by
  have hsum := (barycentric i d h p).1
  simp [form,Fin.sum_univ_succ] at hsum ⊢
  nlinarith only [hsum]

noncomputable def blockValue (j : ℕ) (p : Pt) : ℝ :=
  16*((p.1-(4*j+2))^2+(p.2-1/2)^2+1)

/-- A choice and its complement produce the same circular quadratic. -/
theorem one_block {k : ℕ} (c : Fin k → Bool) (j : Fin k) (p : Pt) :
    (∑ t : Fin 4, cell (column (j,t)) (orientation c (j,t)) p) = blockValue j p := by
  cases h : c j <;>
    simp [Fin.sum_univ_succ,cell,form,bary,height,column,orientation,h,blockValue] <;> ring

theorem block_sum {k : ℕ} (c : Fin k → Bool) (p : Pt) :
    stripSum column (orientation c) p = ∑ j ∈ range k, blockValue j p := by
  unfold stripSum
  rw [Fintype.sum_prod_type]
  simp_rw [one_block]
  exact Fin.sum_univ_eq_sum_range (fun j => blockValue j p) k

theorem radial {k : ℕ} (c : Fin k → Bool) (p : Pt) :
    stripSum column (orientation c) p =
      16*k*((p.1-2*k)^2+(p.2-1/2)^2+1+(4/3)*((k:ℝ)^2-1)) := by
  rw [block_sum]
  suffices ∀ n : ℕ, ∑ j ∈ range n, blockValue j p =
    16*n*((p.1-2*n)^2+(p.2-1/2)^2+1+(4/3)*((n:ℝ)^2-1)) from this k
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; unfold blockValue; ring

theorem empty_zero_locus {k : ℕ} (hk : 0<k) (c : Fin k → Bool) (p : Pt) :
    0 < stripSum column (orientation c) p := by
  rw [block_sum]
  apply sum_pos
  · intro j _
    unfold blockValue
    positivity
  · exact ⟨0,mem_range.mpr hk⟩

def distanceSq (p q : Pt) := (p.1-q.1)^2+(p.2-q.2)^2

/-- The common minimum enclosing circle, allowing the center to vary freely. -/
theorem least_radius (k : ℕ) :
    IsLeast {r : ℝ | ∃ o : Pt, ∀ j : ℕ, j ≤ 4*k → ∀ b : Bool,
      distanceSq o ((j:ℝ),if b then 1 else 0) ≤ r} ((2*k:ℝ)^2+1/4) := by
  constructor
  · refine ⟨(2*k, 1/2),fun j hj b => ?_⟩
    have h : (j:ℝ) ≤ 4*k := by exact_mod_cast hj
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr h)
    cases b <;> simp [distanceSq] <;> nlinarith
  · rintro r ⟨o,ho⟩
    have h0 := ho 0 (Nat.zero_le _) false
    have h1 := ho (4*k) le_rfl true
    simp [distanceSq] at h0 h1
    nlinarith only [h0,h1,sq_nonneg (o.1-2*k),sq_nonneg (o.2-1/2)]

end SteinerSum

namespace SteinerSum
open Finset

theorem information :
    (∀ (I : Type) [Fintype I] (u v w : I → ℝ) (t : ℝ) (p : Pt),
      (packed u v w t).eval p = (∑ i, (u i*p.1+v i*p.2+w i)^2)-t) ∧
    (∀ q r : Conic, (∀ p, q.eval p = r.eval p) → q = r) ∧
    (∀ (n : ℕ) (d e : Fin n → Bool), (∀ p, stripSum Fin.val d p = stripSum Fin.val e p) ↔
      moment0 d = moment0 e ∧ moment1 Fin.val d = moment1 Fin.val e) ∧
    (∀ (i : ℕ) (d h : Bool) (a : Fin 3), form i d h (vertices i d h a) = 0 ∧
      bary i d h (triangleCenter i d h) a = 1/3 ∧ circle i (vertices i d h a) = 1/2) ∧
    (∀ (i j : ℕ) (b : Bool), (1:ℝ)/2 ≤ circle i ((j:ℝ),if b then 1 else 0)) ∧
    (∀ (n : ℕ), 0<n → ∀ (d : Fin n → Bool) (p : Pt), 0≤p.1 → p.1≤n → 0≤p.2 → p.2≤1 →
      ∃ (i : Fin n) (h : Bool), triangle i.val (d i) h p) ∧
    (∀ (d : ℕ → Bool) (i j : ℕ) (a b : Bool), (i,a) ≠ (j,b) → ∀ p : Pt,
      ¬ (interior i (d i) a p ∧ interior j (d j) b p)) ∧
    (∀ k : ℕ, Fintype.card (Fin k → Bool) = 2^k ∧ Function.Injective (@diagonals k) ∧
      (∀ s : Fin k × Fin 4, (stripColumn k s).val = column s) ∧
      (∀ (c : Fin k → Bool) (p : Pt), stripSum column (orientation c) p =
        16*k*((p.1-2*k)^2+(p.2-1/2)^2+1+(4/3)*((k:ℝ)^2-1))) ∧
      (0<k → ∀ (c : Fin k → Bool) (p : Pt), 0 < stripSum column (orientation c) p) ∧
      IsLeast {r : ℝ | ∃ o : Pt, ∀ j : ℕ, j ≤ 4*k → ∀ b : Bool,
        distanceSq o ((j:ℝ),if b then 1 else 0) ≤ r} ((2*k:ℝ)^2+1/4)) := by
  refine ⟨fun _ _ => packed_eval, fun _ _ => coefficient_unique, fun _ => classify _,
    fun i d h a => ⟨through_vertices i d h a, centroid_bary i d h a, circumcircle i d h a⟩,
    empty_circle, cover_strip, interiors_disjoint, ?_⟩
  intro k
  exact ⟨family_card k, code_injective k, column_index, radial, empty_zero_locus, least_radius k⟩

end SteinerSum
