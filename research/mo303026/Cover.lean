import Cells

namespace CairoGrid
def move (t : Tile) (a b : ℤ) : Tile := (t.1+a,t.2.1+b,t.2.2)
def shift (D : ℝ) (z : Dot ℝ) (a b : ℤ) : Dot ℝ := (z.1+4*a*D,z.2+4*b*D)

theorem move_orient (t : Tile) {a b : ℤ} (h : (a+b)%2=0) : orient (move t a b)=orient t := by
  simp only [orient,move]
  have e : (t.1+a+(t.2.1+b))%2=(t.1+t.2.1)%2 := by omega
  exact congrArg (fun k : ℤ => k.toNat + if t.2.2 then 2 else 0) e

theorem closed_shift (t : Tile) (D : ℝ) (z : Dot ℝ) {a b : ℤ} (h : (a+b)%2=0) :
    closed D (move t a b) (shift D z a b) ↔ closed D t z := by
  have eq := move_orient t h
  apply forall_congr'
  intro f
  dsimp only [cut]
  rw [eq]
  dsimp [move,dot,shift]
  push_cast; constructor <;> intro h' <;> linarith

theorem square_even {D x y : ℝ} (hD : 0<D)
    (hx : 0≤x ∧ x≤4*D) (hy : 0≤y ∧ y≤4*D) :
    ∃ t, closed D t (x,y) := by
  by_cases s : 2*x-y≤2*D <;> by_cases u : x+2*y≤6*D
  · refine ⟨(0,0,false),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith
  · refine ⟨(0,1,true),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith
  · refine ⟨(1,0,false),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith
  · refine ⟨(1,1,true),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith

theorem square_odd {D x y : ℝ} (hD : 0<D)
    (hx : 0≤x ∧ x≤4*D) (hy : 0≤y ∧ y≤4*D) :
    ∃ t, closed D t (x+4*D,y) := by
  by_cases s : 2*y-x≤2*D <;> by_cases u : y+2*x≤6*D
  · refine ⟨(1,0,true),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith
  · refine ⟨(2,0,false),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith
  · refine ⟨(1,1,true),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith
  · refine ⟨(2,1,false),?_⟩
    intro f; fin_cases f <;> norm_num [dot,cut,rot,normals,orient] <;> linarith

theorem floor_cell (D v : ℝ) (hd : 0<D) :
    ∃ k : ℤ, 0≤v-4*k*D ∧ v-4*k*D≤4*D := by
  let t := v/(4*D)
  have h := Int.floor_le t; have h' := Int.lt_floor_add_one t
  dsimp [t] at *
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ (by positivity)] at h'
  exact ⟨_,by linarith,by linarith⟩

theorem covers_plane {D : ℝ} (hd : 0<D) (z : Dot ℝ) : ∃ t, closed D t z := by
  obtain ⟨i,hi⟩ := floor_cell D z.1 hd
  obtain ⟨j,hj⟩ := floor_cell D z.2 hd
  by_cases even : (i+j)%2=0
  · obtain ⟨t,ht⟩ := square_even hd hi hj
    refine ⟨move t i j,?_⟩
    have w := (closed_shift t D _ even).mpr ht
    convert w using 2 <;> simp [shift] <;> ring
  · obtain ⟨t,ht⟩ := square_odd hd hi hj
    have parity : (i-1+j)%2=0 := by omega
    refine ⟨move t (i-1) j,?_⟩
    have w := (closed_shift t D _ parity).mpr ht
    convert w using 2 <;> simp [shift] <;> push_cast <;> ring

#print axioms covers_plane
end CairoGrid
