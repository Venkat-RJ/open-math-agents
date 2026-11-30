import OMAStatements.S_mo_512428
import Mathlib

/-!
# A twelve-triangle construction from the Walton–Whittaker hexagons

H1 and H2 are the two clauses of Theorem 1.1 of Walton and Whittaker,
https://doi.org/10.1017/S1474748021000517. The edge table comes from Figure 1.
Its three Booleans give the black-line offset along the clockwise boundary,
whether a clockwise charge is present, and whether the charge is positive.

H3 compares full tilings by twelve explicit signed triangles to these hexagons.
It lifts each valid hexagonal tiling to the triangular lattice and assigns to
each triangular tiling a valid hexagonal tiling which preserves all its periods.
The hexagonal centers are a residue class of y-x modulo three.

Original question: https://mathoverflow.net/questions/512428.
-/

namespace OMA.R_mo_512428_R1

open OMA.S_mo_512428

/-- Tileability of the two chiral Walton–Whittaker hexagons. -/
def H1 : Prop :=
  let edge (cell : Bool × Fin 6) (k : Fin 6) : Bool × Bool × Bool :=
    let j := if cell.1 then cell.2+k+3 else cell.2+k
    let e : Bool × Bool × Bool := ![(false,false,true),(false,true,true),(true,true,true),
      (false,false,false),(true,true,false),(true,true,false)] j
    (e.1,e.2.1,if cell.1 then !e.2.2 else e.2.2)
  let valid (c : ZMod 3) (B : Vertex → Bool × Fin 6) : Prop :=
    ∀ v : Vertex, ∀ k : Direction, ((v.2-v.1 : ℤ) : ZMod 3) = c →
      let a := edge (B v) k
      let b := edge (B (v + step k + step (k+1))) (k+3)
      a.1 ≠ b.1 ∧ (a.2.1 = true → b.2.1 = true → a.2.2 ≠ b.2.2)
  ∃ c B, valid c B

/-- Strong aperiodicity of every legal Walton–Whittaker hexagon tiling. -/
def H2 : Prop :=
  let edge (cell : Bool × Fin 6) (k : Fin 6) : Bool × Bool × Bool :=
    let j := if cell.1 then cell.2+k+3 else cell.2+k
    let e : Bool × Bool × Bool := ![(false,false,true),(false,true,true),(true,true,true),
      (false,false,false),(true,true,false),(true,true,false)] j
    (e.1,e.2.1,if cell.1 then !e.2.2 else e.2.2)
  let valid (c : ZMod 3) (B : Vertex → Bool × Fin 6) : Prop :=
    ∀ v : Vertex, ∀ k : Direction, ((v.2-v.1 : ℤ) : ZMod 3) = c →
      let a := edge (B v) k
      let b := edge (B (v + step k + step (k+1))) (k+3)
      a.1 ≠ b.1 ∧ (a.2.1 = true → b.2.1 = true → a.2.2 ≠ b.2.2)
  ∀ c B, valid c B → ∀ t : Vertex, ((t.2-t.1 : ℤ) : ZMod 3) = 0 →
    (∀ v : Vertex, ((v.2-v.1 : ℤ) : ZMod 3) = c → B (t+v) = B v) → t = 0

/-- Every valid hexagon tiling lifts, and every legal tiling by these twelve
triangles decodes to a hexagon tiling inheriting every translation period. -/
def H3 : Prop :=
  let edge (cell : Bool × Fin 6) (k : Fin 6) : Bool × Bool × Bool :=
    let j := if cell.1 then cell.2+k+3 else cell.2+k
    let e : Bool × Bool × Bool := ![(false,false,true),(false,true,true),(true,true,true),
      (false,false,false),(true,true,false),(true,true,false)] j
    (e.1,e.2.1,if cell.1 then !e.2.2 else e.2.2)
  let valid (c : ZMod 3) (B : Vertex → Bool × Fin 6) : Prop :=
    ∀ v : Vertex, ∀ k : Direction, ((v.2-v.1 : ℤ) : ZMod 3) = c →
      let a := edge (B v) k
      let b := edge (B (v + step k + step (k+1))) (k+3)
      a.1 ≠ b.1 ∧ (a.2.1 = true → b.2.1 = true → a.2.2 ≠ b.2.2)
  let S : Finset Triangle := {![3,-2,-4], ![3,-1,-4], ![4,-2,-5], ![4,-1,-7], ![5,1,-6], ![6,-2,-7], ![6,-1,-7], ![6,1,-3], ![7,2,-8], ![8,-2,-5], ![8,-1,-5], ![8,2,-3]}
  (∀ c B, valid c B → ∃ f, Valid S f) ∧
    ∀ f, Valid S f → ∃ c B, valid c B ∧ ∀ t, IsPeriod f t →
      ((t.2-t.1 : ℤ) : ZMod 3) = 0 ∧
        ∀ v : Vertex, ((v.2-v.1 : ℤ) : ZMod 3) = c → B (t+v) = B v

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_512428.main := by
  intro h1 h2 h3
  let S : Finset Triangle := {![3,-2,-4], ![3,-1,-4], ![4,-2,-5], ![4,-1,-7], ![5,1,-6], ![6,-2,-7], ![6,-1,-7], ![6,1,-3], ![7,2,-8], ![8,-2,-5], ![8,-1,-5], ![8,2,-3]}
  obtain ⟨c,B,valid⟩ := h1
  obtain ⟨liftTiles,decodeTiles⟩ := h3
  refine ⟨S,by decide,liftTiles c B valid,?_⟩
  intro f hf t ht
  obtain ⟨d,D,compat,transport⟩ := decodeTiles f hf
  obtain ⟨phase,per⟩ := transport t ht
  exact h2 d D compat t phase per

end OMA.R_mo_512428_R1
