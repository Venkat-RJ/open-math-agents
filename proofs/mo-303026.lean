import OMAStatements.S_mo_303026
import Mathlib

/-!
# Unit distances within the pictured Cairo pentagonal tiling

Source: https://mathoverflow.net/questions/303026/chromatic-number-of-plane-using-cairo-pentagonal-tiling
Credit: @Venkat-RJ

Use the graph-paper tiling in Michael Ruxton's question. At scale D a base
pentagon has vertices (-D,0), (D,0), (2D,2D), (0,3D), (-2D,2D).
The short side is 2D. The source fixes this side to one. Any proper colouring
by monochromatic tiles must avoid unit distance even between interior points.
-/

namespace CairoAnswer
open OMA.S_mo_303026

theorem internal_unit_pair {D : ℝ} (hd : 1/4 < D) :
    ∃ x y : Dot ℝ, inside D (0,0,false) x ∧ inside D (0,0,false) y ∧ distSq x y=1 := by
  refine ⟨(-(1/2),2*D),(1/2,2*D),?_,?_,?_⟩
  · intro f; fin_cases f <;> norm_num [cut,orient,rot,normals,dot] <;> linarith
  · intro f; fin_cases f <;> norm_num [cut,orient,rot,normals,dot] <;> linarith
  · norm_num [distSq]


end CairoAnswer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303026.main) := by
  rintro ⟨colors,h⟩
  obtain ⟨x,y,hx,hy,eq⟩ := CairoAnswer.internal_unit_pair (D:=1/2) (by norm_num)
  exact h _ _ rfl x y hx hy eq
