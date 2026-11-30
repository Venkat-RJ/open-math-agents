import Mathlib

/-! # Information in sums of Steiner circumellipse equations

Manfred Weis asks what the sum of the implicit equations of the local
circumscribed Steiner ellipses reveals about a Delaunay triangulation and
the smallest enclosing similar ellipse. This formalizes one interpretation
under the affine barycentric normalization. A triangle with barycentric
coordinates λ₁, λ₂, λ₃ contributes ∑ λᵢ² - 1. Its zero conic is the Steiner
circumellipse. Rescaling the individual equations changes their sum.

The family uses all sites (j,0),(j,1) for 0 ≤ j ≤ 4k. A square may use either
diagonal because its four sites are cocircular. Delaunay means that no site
is strictly inside any triangle's circumcircle. The diagonal sets distinguish
the triangulations on those fixed sites. Their common quadratic is circular
and strictly positive for k>0. Its positive-radius level sets supply the
circle shape for the smallest enclosing homothet.

Source: https://mathoverflow.net/questions/514424
Formalization: Venkateshwar Reddy Jambula (@Venkat-RJ) with Codex assistance.
-/

namespace OMA.S_mo_514424
open Finset

abbrev Pt := ℝ × ℝ

def height (d : Bool) (y : ℝ) := if d then y else 1-y

def place (i : ℕ) (d : Bool) (x y : ℝ) : Pt := ((i:ℝ)+x,height d y)

def vertices (i : ℕ) (d h : Bool) : Fin 3 → Pt :=
  ![place i d 0 0, if h then place i d 0 1 else place i d 1 0, place i d 1 1]

def bary (i : ℕ) (d h : Bool) (p : Pt) : Fin 3 → ℝ :=
  let u := p.1-i
  let v := height d p.2
  if h then ![1-v,v-u,u] else ![1-u,u-v,v]

def form (i : ℕ) (d h : Bool) (p : Pt) := (∑ a, (bary i d h p a)^2)-1

def cell (i : ℕ) (d : Bool) (p : Pt) := form i d false p + form i d true p

def triangle (i : ℕ) (d h : Bool) (p : Pt) := ∀ a, 0 ≤ bary i d h p a

def interior (i : ℕ) (d h : Bool) (p : Pt) := ∀ a, 0 < bary i d h p a

noncomputable def circle (i : ℕ) (p : Pt) : ℝ := (p.1-i-1/2)^2 + (p.2-1/2)^2

def stripSum {I : Type*} [Fintype I] (index : I → ℕ) (d : I → Bool) (p : Pt) :=
  ∑ a, cell (index a) (d a) p

def moment0 {I : Type*} [Fintype I] (d : I → Bool) : ℝ := ∑ a, if d a then 1 else 0

def moment1 {I : Type*} [Fintype I] (index : I → ℕ) (d : I → Bool) : ℝ :=
  ∑ a, if d a then (index a : ℝ) else 0

def orientation {k : ℕ} (code : Fin k → Bool) (a : Fin k × Fin 4) :=
  if a.2 = 0 ∨ a.2 = 3 then code a.1 else !(code a.1)

def column {k : ℕ} (a : Fin k × Fin 4) := 4*a.1.val+a.2.val

def diagonal (i : ℕ) (d : Bool) : Finset (ℕ × Bool) := {(i,!d),(i+1,d)}

def diagonals {k : ℕ} (code : Fin k → Bool) : Finset (Finset (ℕ × Bool)) :=
  univ.image (fun a : Fin k × Fin 4 => diagonal (column a) (orientation code a))

structure Conic where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  lx : ℝ
  ly : ℝ
  c : ℝ

def Conic.eval (q : Conic) (p : Pt) :=
  q.xx*p.1^2 + 2*q.xy*p.1*p.2 + q.yy*p.2^2 + 2*q.lx*p.1 + 2*q.ly*p.2 + q.c

def packed {I : Type*} [Fintype I] (u v w : I → ℝ) (t : ℝ) : Conic :=
  ⟨∑ i, u i ^ 2, ∑ i, u i*v i, ∑ i, v i^2, ∑ i, u i*w i, ∑ i, v i*w i, (∑ i, w i^2)-t⟩

def Conic.det (q : Conic) := q.xx*q.yy-q.xy^2

noncomputable def Conic.center (q : Conic) : Pt :=
  ((q.xy*q.ly-q.yy*q.lx)/q.det,(q.xy*q.lx-q.xx*q.ly)/q.det)

def stripColumn (k : ℕ) : Fin k × Fin 4 ≃ Fin (k*4) := finProdFinEquiv

noncomputable def triangleCenter (i : ℕ) (d h : Bool) : Pt :=
  ((∑ a, (vertices i d h a).1)/3, (∑ a, (vertices i d h a).2)/3)

noncomputable def blockValue (j : ℕ) (p : Pt) : ℝ :=
  16*((p.1-(4*j+2))^2+(p.2-1/2)^2+1)

def distanceSq (p q : Pt) := (p.1-q.1)^2+(p.2-q.2)^2

theorem main :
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
  sorry

end OMA.S_mo_514424
