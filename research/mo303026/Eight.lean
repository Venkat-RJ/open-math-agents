import Lines
import Bounds

namespace CairoEight
open CairoGrid

theorem line_distance {t s : Tile} {w : ℤ × ℤ × ℤ × ℤ} (h : separates t s w)
    {p q : Dot ℝ} (hp : closed 1 t p) (hq : closed 1 s q) : 25 ≤ distSq p q := by
  rcases w with ⟨a,b,c,g⟩
  obtain ⟨hpos,hn,hsize,hcuts⟩ := h
  dsimp only at hpos hn hsize hcuts
  have h1 := closed_hull t p hp (a:ℝ) (b:ℝ) (c:ℝ) (by
    intro k; dsimp [realDot]; exact_mod_cast (hcuts k).1)
  have h2 := closed_hull s q hq (-(a:ℝ)) (-(b:ℝ)) (-(c:ℝ)-g) (by
    intro k
    have bound : (c:ℝ)+g ≤ (a:ℝ)*((corner s k).1:ℝ)+(b:ℝ)*((corner s k).2:ℝ) := by exact_mod_cast (hcuts k).2
    dsimp [realDot]; linarith)
  have hpos' : 0 ≤ (g:ℝ) := by exact_mod_cast hpos.le
  have hnorm : 0 < (a:ℝ)^2+(b:ℝ)^2 := by exact_mod_cast hn
  have hbound : 25*((a:ℝ)^2+(b:ℝ)^2) ≤ (g:ℝ)^2 := by exact_mod_cast hsize
  have hlin : (g:ℝ) ≤ a*(q.1-p.1)+b*(q.2-p.2) := by linarith
  have hs := (sq_le_sq₀ hpos' (hpos'.trans hlin)).mpr hlin
  have hgap : 25*((a:ℝ)^2+(b:ℝ)^2) ≤ distSq p q*((a:ℝ)^2+(b:ℝ)^2) := by
    dsimp [distSq]; nlinarith only [hs,hbound,sq_nonneg ((a:ℝ)*(q.2-p.2)-(b:ℝ)*(q.1-p.1))]
  exact (mul_le_mul_iff_left₀ hnorm).mp hgap

theorem pigment_move (t : Tile) {a b : ℤ} (ha : a%4=0) (hb : b%4=0) :
    pigment (move t a b)=pigment t := by
  have e : (t.1+a)%4=t.1%4 := by omega
  have f : (t.2.1+b)%4=t.2.1%4 := by omega
  simp only [pigment,move,e,f]

theorem diff_bound {x y c d : ℝ} (h : x^2+y^2 < c^2) (hc : 0<c) (hd : d=x) :
    -c<d ∧ d<c := by
  subst d
  have u : x^2 < c^2 := by nlinarith [sq_nonneg y]
  simpa [abs_lt,abs_of_pos hc] using (sq_lt_sq.mp u)

theorem coord_bounds (t : Tile) {p : Dot ℝ} (hp : closed 1 t p) :
    |p.1-4*t.1| ≤ 3 ∧ |p.2-4*t.2.1| ≤ 3 := by
  have h := radius t hp
  norm_num [realDot,anchorZ,distSq] at h
  constructor
  · have hh : (p.1-4*t.1)^2 ≤ (3:ℝ)^2 := by nlinarith only [h,sq_nonneg (p.2-4*t.2.1)]
    simpa using sq_le_sq.mp hh
  · have hh : (p.2-4*t.2.1)^2 ≤ (3:ℝ)^2 := by nlinarith only [h,sq_nonneg (p.1-4*t.1)]
    simpa using sq_le_sq.mp hh

theorem grid_close {x y : ℝ} {i j : ℤ} (hx : |x-4*i|≤3) (hy : |y-4*j|≤3)
    (hxy : -5<x-y ∧ x-y<5) : -2 ≤ j-i ∧ j-i ≤ 2 := by
  rw [abs_le] at hx hy
  have h : (-11:ℤ)<4*(j-i) := by exact_mod_cast (show (-11:ℝ)<4*((j:ℝ)-i) by linarith)
  have h' : 4*(j-i)<(11:ℤ) := by exact_mod_cast (show 4*((j:ℝ)-i)<(11:ℝ) by linarith)
  omega

theorem periodic_separation {t s : Tile} (hc : pigment t=pigment s) (hne : t≠s)
    {p q : Dot ℝ} (hp : closed 1 t p) (hq : closed 1 s q) : 25 ≤ distSq p q := by
  by_contra! h
  have hh : (p.1-q.1)^2+(p.2-q.2)^2 < (5:ℝ)^2 := by dsimp [distSq] at h; linarith
  have dx := grid_close (coord_bounds t hp).1 (coord_bounds s hq).1 (diff_bound hh (by norm_num) rfl)
  rw [add_comm] at hh
  have dy := grid_close (coord_bounds t hp).2 (coord_bounds s hq).2 (diff_bound hh (by norm_num) rfl)
  let i : Fin 4 := ⟨(t.1%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(t.2.1%4).toNat,by omega⟩
  let u : Fin 5 := ⟨(s.1-t.1+2).toNat,by omega⟩
  let v : Fin 5 := ⟨(s.2.1-t.2.1+2).toNat,by omega⟩
  let a := t.1%4-t.1; let b := t.2.1%4-t.2.1
  have ha : a%4=0 := by dsimp [a]; omega
  have hb : b%4=0 := by dsimp [b]; omega
  have he : (a+b)%2=0 := by omega
  have X : move t a b=firstTile i j t.2.2 := by
    apply Prod.ext
    · dsimp [firstTile,move,i,a]; omega
    · apply Prod.ext
      · dsimp [firstTile,move,j,b]; omega
      · rfl
  have Y : move s a b=secondTile i j u v s.2.2 := by
    apply Prod.ext
    · dsimp [secondTile,move,i,u,a]; omega
    · apply Prod.ext
      · dsimp [secondTile,move,j,v,b]; omega
      · rfl
  have htc := (closed_shift t 1 p he).mpr hp
  have hsc := (closed_shift s 1 q he).mpr hq
  have eq := (pigment_move t ha hb).trans (hc.trans (pigment_move s ha hb).symm)
  have ne : move t a b≠move s a b := by
    intro eq'; apply hne
    obtain ⟨x,y,k⟩ := t; obtain ⟨x',y',k'⟩ := s
    simpa [move,Prod.mk.injEq] using eq'
  rw [X] at htc
  rw [Y] at hsc
  rw [X,Y] at eq ne
  have result := line_distance (certificates i j u v _ _ eq ne) htc hsc
  simp [shift,distSq] at result
  exact (not_le_of_gt h) (by dsimp [distSq]; linarith only [result])

theorem eight_colors {D : ℝ} (hl : 1/5<D) (hr : D<1/4) :
    ∀ i j, pigment i=pigment j → ∀ p q : Dot ℝ, closed D i p → closed D j q → distSq p q≠1 := by
  have hd : 0<D := by linarith
  intro i j eq p q hp hq same
  let pn := (p.1/D,p.2/D); let qn := (q.1/D,q.2/D)
  have hp' : closed 1 i pn := normalize hd hp
  have hq' : closed 1 j qn := normalize hd hq
  have hn (z : Dot ℝ) : stretch D (z.1/D,z.2/D)=z := by ext <;> simp [stretch,field]
  have hs := dist_stretch D pn qn; change distSq (stretch D (p.1/D,p.2/D)) (stretch D (q.1/D,q.2/D))=_ at hs
  rw [hn,hn,same] at hs
  by_cases h : i=j
  · subst j; have w := mul_le_mul_of_nonneg_left (diameter i hp' hq') (sq_nonneg D)
    have lt := (sq_lt_sq₀ hd.le (by norm_num : 0≤(1/4:ℝ))).mpr hr
    nlinarith only [hs,w,lt]
  · have w := mul_le_mul_of_nonneg_left (periodic_separation eq h hp' hq') (sq_nonneg D)
    have lt := (sq_lt_sq₀ (by norm_num : 0≤(1/5:ℝ)) hd.le).mpr hl
    nlinarith only [hs,w,lt]

#print axioms periodic_separation
#print axioms eight_colors
end CairoEight
