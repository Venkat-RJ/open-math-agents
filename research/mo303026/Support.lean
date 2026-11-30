import Cells

namespace CairoGrid
def corners (v : Fin 5) : Dot ℤ := match v.val with
  | 0 => (-1,0) | 1 => (1,0) | 2 => (2,2) | 3 => (0,3) | _ => (-2,2)
def corner (t : Tile) (v : Fin 5) : Dot ℤ :=
  let q := rot (orient t) (corners v)
  (4*t.1+q.1,4*t.2.1+q.2)

def Hull (v : Fin 5 → Dot ℝ) (p : Dot ℝ) : Prop :=
  ∀ a b m : ℝ, (∀ k, a*(v k).1+b*(v k).2 ≤ m) → a*p.1+b*p.2 ≤ m

def baseOK (x y : ℝ) : Prop := 0≤y ∧ 2*x-y≤2 ∧ -2*x-y≤2 ∧ x+2*y≤6 ∧ -x+2*y≤6

theorem base_hull {x y : ℝ} (h : baseOK x y) :
    Hull (fun k => realDot (corners k)) (x,y) := by
  obtain ⟨hy,h₁,h₂,h₃,h₄⟩ := h
  intro a b m H
  have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3; have h4 := H 4
  norm_num [realDot,corners] at h0 h1 h2 h3 h4
  dsimp only
  have ht : 0≤3-y := by linarith
  by_cases ha : 0≤a <;> by_cases hl : y≤2
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1),
      mul_nonneg hy (sub_nonneg.mpr h2),mul_nonneg ha (show 0≤2+y-2*x by linarith)]
  · nlinarith only [mul_nonneg ht (sub_nonneg.mpr h2),
      mul_nonneg (show 0≤y-2 by linarith) (sub_nonneg.mpr h3),
      mul_nonneg ha (show 0≤6-2*y-x by linarith)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h0),
      mul_nonneg hy (sub_nonneg.mpr h4),mul_nonneg (show 0≤-a by linarith) (show 0≤2+y+2*x by linarith)]
  · nlinarith only [mul_nonneg ht (sub_nonneg.mpr h4),
      mul_nonneg (show 0≤y-2 by linarith) (sub_nonneg.mpr h3),
      mul_nonneg (show 0≤-a by linarith) (show 0≤6-2*y+x by linarith)]

theorem hull_affine {v : Fin 5 → Dot ℝ} {p : Dot ℝ} (h : Hull v p)
    (a b c d e f : ℝ) :
    Hull (fun k => (a*(v k).1+b*(v k).2+c,d*(v k).1+e*(v k).2+f))
      (a*p.1+b*p.2+c,d*p.1+e*p.2+f) := by
  intro A B m H
  have bound := h (A*a+B*d) (A*b+B*e) (m-A*c-B*f) (by intro k; nlinarith only [H k])
  dsimp only at *; linarith

theorem orient_cases (t : Tile) : orient t=0 ∨ orient t=1 ∨ orient t=2 ∨ orient t=3 := by
  unfold orient; split <;> omega

theorem closed_hull (t : Tile) (p : Dot ℝ) (hp : closed 1 t p) :
    Hull (fun k => realDot (corner t k)) p := by
  let X : ℝ := 4*(t.1:ℝ); let Y : ℝ := 4*(t.2.1:ℝ)
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
  rcases orient_cases t with h|h|h|h
  all_goals norm_num [cut,h,normals,rot,dot] at h0 h1 h2 h3 h4
  · have hb : baseOK (p.1-X) (p.2-Y) := by dsimp [baseOK,X,Y]; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    have hh := hull_affine (base_hull hb) 1 0 X 0 1 Y
    simpa [X,Y,corner,realDot,h,rot,add_comm] using hh
  · have hb : baseOK (p.2-Y) (X-p.1) := by dsimp [baseOK,X,Y]; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    have hh := hull_affine (base_hull hb) 0 (-1) X 1 0 Y
    simpa [X,Y,corner,realDot,h,rot,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hb : baseOK (X-p.1) (Y-p.2) := by dsimp [baseOK,X,Y]; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    have hh := hull_affine (base_hull hb) (-1) 0 X 0 (-1) Y
    simpa [X,Y,corner,realDot,h,rot,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hb : baseOK (Y-p.2) (p.1-X) := by dsimp [baseOK,X,Y]; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    have hh := hull_affine (base_hull hb) 0 1 X (-1) 0 Y
    simpa [X,Y,corner,realDot,h,rot,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh

#print axioms base_hull
#print axioms closed_hull
end CairoGrid
