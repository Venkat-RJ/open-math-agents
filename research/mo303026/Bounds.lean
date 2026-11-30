import Support
import Fine
import Cover

namespace CairoGrid

theorem dist_comm {K : Type*} [CommRing K] (p q : Dot K) : distSq p q = distSq q p := by simp [distSq]; ring

theorem hull_ball {v : Fin 5 → Dot ℝ} {p : Dot ℝ} (hp : Hull v p) (o : Dot ℝ) (R : ℝ)
    (hv : ∀ k, distSq (v k) o ≤ R) : distSq p o ≤ R := by
  let a := p.1-o.1; let b := p.2-o.2
  have h := hp a b ((R+a^2+b^2)/2+a*o.1+b*o.2) (by
    intro k
    have hk := hv k
    dsimp [a,b,distSq] at *
    nlinarith only [hk,sq_nonneg ((v k).1-p.1),sq_nonneg ((v k).2-p.2)])
  dsimp [a,b,distSq] at *
  linarith

theorem rot_dist (r : ℕ) (v w : Dot ℤ) : distSq (rot r v) (rot r w)=distSq v w := by
  rcases r with _|(_|(_|r)) <;> simp [rot,distSq] <;> ring

def anchorZ (t : Tile) : Dot ℤ := (4*t.1,4*t.2.1)

theorem corner_pair (t : Tile) (i j : Fin 5) : distSq (corner t i) (corner t j) ≤ 16 := by
  have base : ∀ i j, distSq (corners i) (corners j) ≤ 16 := by decide
  simpa [corner,distSq] using (rot_dist (orient t) (corners i) (corners j)).le.trans (base i j)

theorem corner_anchor (t : Tile) (i : Fin 5) : distSq (corner t i) (anchorZ t) ≤ 9 := by
  have base : ∀ i, distSq (corners i) (0,0) ≤ 9 := by decide
  have zero : rot (orient t) (0,0)=(0,0) := by rcases orient_cases t with h|h|h|h <;> simp [h,rot]
  have w := (rot_dist (orient t) (corners i) (0,0)).le.trans (base i)
  rw [zero] at w
  simpa [corner,anchorZ,distSq] using w

theorem diameter (t : Tile) {p q : Dot ℝ} (hp : closed 1 t p) (hq : closed 1 t q) :
    distSq p q ≤ 16 := by
  apply hull_ball (closed_hull t p hp); intro i
  rw [dist_comm]; apply hull_ball (closed_hull t q hq); intro j
  dsimp [realDot,distSq]; exact_mod_cast corner_pair t j i

theorem radius (t : Tile) {p : Dot ℝ} (hp : closed 1 t p) : distSq p (realDot (anchorZ t)) ≤ 9 := by
  apply hull_ball (closed_hull t p hp); intro i
  dsimp [realDot,distSq]; exact_mod_cast corner_anchor t i

theorem normalize {D : ℝ} (hd : 0<D) {t : Tile} {p : Dot ℝ} (hp : closed D t p) :
    closed 1 t (p.1/D,p.2/D) := by
  intro f
  have h := hp f
  dsimp [dot] at *
  rw [mul_div_assoc',mul_div_assoc',←add_div,div_le_iff₀ hd]; linarith

def asComplex (p : Dot ℝ) : ℂ := ⟨p.1,p.2⟩
theorem sq_complex (p q : Dot ℝ) : ‖asComplex p-asComplex q‖^2=distSq p q := by
  rw [Complex.sq_norm]; simp [asComplex,Complex.normSq_apply,distSq,pow_two]

theorem fine_cairo {D : ℝ} (hd : 0<D) (hs : D≤1/144) :
    ∃ c : Tile → Fin 7, ∀ i j, c i=c j → ∀ x y : Dot ℝ, closed D i x → closed D j y → distSq x y≠1 := by
  let sets (i : Tile) : Set ℂ := {z | closed D i (z.re,z.im)}
  let anch (i : Tile) := asComplex (stretch D (realDot (anchorZ i)))
  have bound (i : Tile) (z : ℂ) (hz : z∈sets i) : ‖z-anch i‖ ≤ 1/48 := by
    have hh := radius i (normalize hd hz)
    have hscale := dist_stretch D (z.re/D,z.im/D) (realDot (anchorZ i))
    have he : stretch D (z.re/D,z.im/D)=(z.re,z.im) := by ext <;> simp [stretch,field,ne_of_gt hd]
    rw [he] at hscale
    have hn := sq_complex (z.re,z.im) (stretch D (realDot (anchorZ i)))
    change ‖z-anch i‖^2=_ at hn
    rw [hscale] at hn
    have bd := mul_le_mul_of_nonneg_left hh (sq_nonneg D)
    have hsq : D^2 ≤ (1/144:ℝ)^2 := (sq_le_sq₀ hd.le (by norm_num)).mpr hs
    nlinarith only [hn,bd,hsq,sq_nonneg (‖z-anch i‖-1/48),norm_nonneg (z-anch i)]
  obtain ⟨c,hc⟩ := CairoColour.fine_tiling sets anch bound
  refine ⟨c,?_⟩; intro i j eq x y hx hy h1
  have ne := hc i j eq (asComplex x) hx (asComplex y) hy
  have eq' := sq_complex x y; rw [h1] at eq'
  apply ne; nlinarith [norm_nonneg (asComplex x-asComplex y)]

#print axioms diameter
#print axioms radius
#print axioms fine_cairo
end CairoGrid
