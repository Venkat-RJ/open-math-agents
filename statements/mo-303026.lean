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

namespace OMA.S_mo_303026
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

def distSq {K : Type*} [Ring K] (u v : Dot K) := (u.1-v.1)^2+(u.2-v.2)^2

def sevenAtUnitSide : Prop :=
  ∃ c : Tile → Fin 7, ∀ i j : Tile, c i=c j → ∀ x y : Dot ℝ,
    inside (1/2:ℝ) i x → inside (1/2:ℝ) j y → distSq x y ≠ 1

theorem main : sevenAtUnitSide := by
  sorry
end OMA.S_mo_303026
