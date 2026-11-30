import Obstruction
import Eight

namespace CairoAnswer
open CairoGrid

/-- A tile colouring must avoid unit distances between points in every pair
of equally coloured tiles. Closed polygons suffice for any boundary convention. -/
def avoids (cells : Tile → Dot ℝ → Prop) {n : ℕ} (c : Tile → Fin n) : Prop :=
  ∀ i j, c i=c j → ∀ x y, cells i x → cells j y → distSq x y≠1

theorem exactly_eight {D : ℝ} (hl : 1/5<D) (hr : D<1/4) :
    (∃ c : Tile → Fin 8, avoids (closed D) c) ∧
    ¬ ∃ c : Tile → Fin 7, avoids (inside D) c := by
  refine ⟨⟨_,CairoEight.eight_colors hl hr⟩,?_⟩
  rintro ⟨c,hc⟩
  have hd : 0<D := by linarith
  have upper := (sq_lt_sq₀ hd.le (by norm_num : 0≤(1/4:ℝ))).mpr hr
  have lower := (sq_lt_sq₀ (by norm_num : 0≤(1/5:ℝ)) hd.le).mpr hl
  obtain ⟨i,j,eq,x,y,hx,hy,one⟩ := CairoObstruction.no_seven c hd (by nlinarith only [upper]) (by nlinarith only [lower])
  exact hc i j eq x y hx hy one

/-- Select one containing tile at each point, including shared boundaries. -/
theorem plane_colouring {D : ℝ} (hd : 0<D) {n : ℕ} {c : Tile → Fin n}
    (hc : avoids (closed D) c) :
    ∃ select : Dot ℝ → Tile, (∀ p, closed D (select p) p) ∧
      ∀ p q, distSq p q=1 → c (select p)≠c (select q) := by
  choose tile ht using (covers_plane hd)
  exact ⟨tile,ht,fun p q one eq => hc _ _ eq p q (ht p) (ht q) one⟩

#print axioms exactly_eight
#print axioms plane_colouring
end CairoAnswer
