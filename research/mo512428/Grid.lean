import Twelve

namespace TriGrid

open TwelveTriangles

abbrev V := ℤ × ℤ
abbrev Dir := Fin 6

/-- Axial coordinates; choose the second basis vector 60 degrees clockwise
from the first. The six entries are in physical clockwise order. -/
def δ : Dir → V := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

@[ext] structure Flag where
  v : V
  k : Dir
  deriving DecidableEq

/-- Go to the next directed side of the same triangle. -/
def turn (F : Flag) : Flag := ⟨F.v+δ F.k,F.k+2⟩
/-- Traverse the same edge in the other triangle. -/
def across (F : Flag) : Flag := ⟨F.v+δ F.k,F.k+3⟩
/-- The next triangular sector around the marked corner. -/
def next (F : Flag) : Flag := ⟨F.v,F.k+1⟩

/-- The sector across the side opposite F.v, with its corner at the other
tip of the rhombus. -/
def neighbor (F : Flag) : Flag := ⟨F.v+δ F.k+δ (F.k+1),F.k+3⟩

theorem delta_adjacent (k : Dir) : δ k + δ (k+2) = δ (k+1) := by
  fin_cases k <;> decide

theorem delta_opposite (k : Dir) : δ (k+3) = -δ k := by
  fin_cases k <;> decide

theorem turn_three (F : Flag) : turn (turn (turn F)) = F := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [turn,δ]

theorem across_final (F : Flag) : across (turn (turn F)) = next F := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [turn,across,next,δ]

theorem across_rim (F : Flag) : across (turn F) = turn (neighbor F) := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [turn,across,neighbor,δ]

/-- The clockwise triple read from this corner has the sector's three labels. -/
def Fits (label : Flag → ℤ) (F : Flag) (s : Sector) : Prop :=
  label F = s.source ∧ label (turn F) = s.outer ∧ label (turn (turn F)) = -(s.target : ℤ)

/-- A full signed edge-to-edge triangular lattice placement. Every face may
rotate freely through its three clockwise presentations. -/
structure Placement where
  label : Flag → ℤ
  match_edge : ∀ F, label (across F) = -label F
  legal : ∀ F, ∃ s ∈ tiles, Fits label F s ∨ Fits label (turn F) s ∨ Fits label (turn (turn F)) s

def Fan (P : Placement) (F : Flag) (s : Sector) : Prop := s ∈ tiles ∧ Fits P.label F s

def Center (P : Placement) (v : V) : Prop := ∃ k s, Fan P ⟨v,k⟩ s

private theorem bounds {s : Sector} (h : s ∈ tiles) :
    -2 ≤ s.outer ∧ s.outer ≤ 2 ∧ 3 ≤ s.source ∧ 3 ≤ s.target := by
  obtain ⟨ho,hs,ht⟩ := disjoint_marks s h
  omega

theorem sector_unique {P : Placement} {F : Flag} {s t : Sector} (hs : Fan P F s) (ht : Fan P F t) :
    s = t := by
  obtain ⟨_,a,b,c⟩ := hs
  obtain ⟨_,d,e,f⟩ := ht
  cases s
  cases t
  dsimp at a b c d e f
  congr <;> omega

private theorem at_source {P : Placement} {F : Flag} (h : 3 ≤ P.label F) : ∃ s, Fan P F s := by
  obtain ⟨s,hs,good | good | good⟩ := P.legal F
  · exact ⟨s,hs,good⟩
  · have x := good.2.2
    rw [turn_three] at x
    obtain ⟨_,_,_,_⟩ := bounds hs
    omega
  · have x := good.2.1
    rw [turn_three] at x
    obtain ⟨_,_,_,_⟩ := bounds hs
    omega

private theorem at_rim {P : Placement} {F : Flag} (lo : -2 ≤ P.label (turn F))
    (hi : P.label (turn F) ≤ 2) : ∃ s, Fan P F s := by
  obtain ⟨s,hs,good | good | good⟩ := P.legal F
  · exact ⟨s,hs,good⟩
  · have x := good.1
    obtain ⟨_,_,_,_⟩ := bounds hs
    omega
  · have x := good.2.2
    rw [turn_three] at x
    obtain ⟨_,_,_,_⟩ := bounds hs
    omega

/-- Opposite signs on a radial edge force the same center corner and the
successor radial state. This is the local propagation step. -/
theorem fan_successor {P : Placement} {F : Flag} {s : Sector} (hs : Fan P F s) :
    ∃ t, Fan P (next F) t ∧ t.source = s.target := by
  have h := P.match_edge (turn (turn F))
  rw [across_final,hs.2.2.2,neg_neg] at h
  have b := (bounds hs.1).2.2.2
  obtain ⟨t,ht⟩ := at_source (P:=P) (F:=next F) (by omega)
  exact ⟨t,ht,by have := ht.2.1; omega⟩

/-- The edge across the rim is again a rim. Its other tile belongs to the
opposite fan and the outer labels cancel. -/
theorem fan_across_rim {P : Placement} {F : Flag} {s : Sector} (hs : Fan P F s) :
    ∃ t, Fan P (neighbor F) t ∧ t.outer = -s.outer := by
  have h := P.match_edge (turn F)
  rw [across_rim,hs.2.2.1] at h
  obtain ⟨b,c,_,_⟩ := bounds hs.1
  obtain ⟨t,ht⟩ := at_rim (P:=P) (F:=neighbor F) (by omega) (by omega)
  exact ⟨t,ht,ht.2.2.1.symm.trans h⟩

private theorem dir_cases (k i : Dir) : k=i ∨ k=i+1 ∨ k=i+1+1 ∨ k=i+1+1+1 ∨
    k=i+1+1+1+1 ∨ k=i+1+1+1+1+1 := by decide +revert

theorem all_six {P : Placement} {v : V} (hv : Center P v) (k : Dir) :
    ∃ s, Fan P ⟨v,k⟩ s := by
  obtain ⟨i,s,hs⟩ := hv
  let existsAt (j : Dir) := ∃ s, Fan P ⟨v,j⟩ s
  have step (j : Dir) (h : existsAt j) : existsAt (j+1) := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu,_⟩ := fan_successor ht
    exact ⟨u,hu⟩
  have h0 : existsAt i := ⟨s,hs⟩
  have h1 := step _ h0
  have h2 := step _ h1
  have h3 := step _ h2
  have h4 := step _ h3
  have h5 := step _ h4
  have exhaust : k=i ∨ k=i+1 ∨ k=i+1+1 ∨ k=i+1+1+1 ∨
      k=i+1+1+1+1 ∨ k=i+1+1+1+1+1 := dir_cases k i
  rcases exhaust with h|h|h|h|h|h <;> rw [h] <;> assumption

/-- Exactly one of the three geometric corners of any triangle is occupied by
a fan. Every sector therefore has one well-defined parent hexagon. -/
theorem unique_corner (P : Placement) (F : Flag) :
    ∃! v : V, (v=F.v ∨ v=(turn F).v ∨ v=(turn (turn F)).v) ∧ Center P v := by
  have fromSector {G : Flag} {s : Sector} (hs : Fan P G s) :
      Center P G.v ∧ ¬ Center P (turn G).v ∧ ¬ Center P (turn (turn G)).v := by
    obtain ⟨b,c,_,_⟩ := bounds hs.1
    refine ⟨⟨G.k,s,hs⟩,?_,?_⟩
    · intro h
      obtain ⟨t,ht⟩ := all_six h (turn G).k
      have h₁ := ht.2.1
      change P.label (turn G) = _ at h₁
      have h₂ := hs.2.2.1
      obtain ⟨_,_,_,_⟩ := bounds ht.1
      omega
    · intro h
      obtain ⟨t,ht⟩ := all_six h (turn (turn G)).k
      have h₁ := ht.2.1
      change P.label (turn (turn G)) = _ at h₁
      have h₂ := hs.2.2.2
      omega
  obtain ⟨s,hs,h|h|h⟩ := P.legal F
  · obtain ⟨a,b,c⟩ := fromSector (G:=F) ⟨hs,h⟩
    exact ⟨F.v,by aesop,by aesop⟩
  · obtain ⟨a,b,c⟩ := fromSector (G:=turn F) ⟨hs,h⟩
    rw [turn_three] at c
    exact ⟨(turn F).v,by aesop,by aesop⟩
  · obtain ⟨a,b,c⟩ := fromSector (G:=turn (turn F)) ⟨hs,h⟩
    rw [turn_three] at b c
    exact ⟨(turn (turn F)).v,by aesop,by aesop⟩

noncomputable def decoded (P : Placement) (v : V) (hv : Center P v) (k : Dir) : Sector :=
  Classical.choose (all_six hv k)

theorem decoded_fan (P : Placement) (v : V) (hv : Center P v) (k : Dir) :
    Fan P ⟨v,k⟩ (decoded P v hv k) := Classical.choose_spec (all_six hv k)

theorem radial_state (P : Placement) (v : V) (hv : Center P v) (k : Dir) :
    (decoded P v hv (k+1)).source = (decoded P v hv k).target := by
  obtain ⟨s,hs,h⟩ := fan_successor (decoded_fan P v hv k)
  rw [sector_unique hs (decoded_fan P v hv (k+1))] at h
  exact h

def sixList (f : Dir → Sector) := [f 0,f 1,f 2,f 3,f 4,f 5]

theorem decoded_ring (P : Placement) (v : V) (hv : Center P v) :
    ∃ m : Bool, ∃ k : Fin 6, isRing (sixList (decoded P v hv)) m k = true := by
  let s := decoded P v hv
  have legal (k : Dir) : s k ∈ tiles := (decoded_fan P v hv k).1
  have s1 : (s 1).source = (s 0).target := radial_state P v hv 0
  have s2 : (s 2).source = (s 1).target := radial_state P v hv 1
  have s3 : (s 3).source = (s 2).target := radial_state P v hv 2
  have s4 : (s 4).source = (s 3).target := radial_state P v hv 3
  have s5 : (s 5).source = (s 4).target := radial_state P v hv 4
  have s0 : (s 0).source = (s 5).target := radial_state P v hv 5
  apply six_steps (j:=(s 0).source) (by rfl)
  · change Follows (s 0).source (sixList s)
    simp [sixList,Follows,legal,s1,s2,s3,s4,s5]
  · change some ((s 5).target) = some ((s 0).source)
    rw [s0]

def displace (a : V) (F : Flag) : Flag := ⟨a+F.v,F.k⟩

def Period (P : Placement) (a : V) : Prop := ∀ F, P.label (displace a F) = P.label F

private theorem turn_displace (a : V) (F : Flag) : turn (displace a F) = displace a (turn F) := by
  cases F
  simp [turn,displace,add_assoc]

theorem fan_period {P : Placement} {a : V} (period : Period P a) (F : Flag) (s : Sector) :
    Fan P (displace a F) s ↔ Fan P F s := by
  have h : ∀ G, P.label (displace a G) = P.label G := period
  simp only [Fan,Fits,turn_displace,h]

theorem center_period {P : Placement} {a : V} (period : Period P a) (v : V) :
    Center P (a+v) ↔ Center P v := by
  constructor
  · rintro ⟨k,s,hs⟩
    exact ⟨k,s,(fan_period period ⟨v,k⟩ s).mp hs⟩
  · rintro ⟨k,s,hs⟩
    exact ⟨k,s,(fan_period period ⟨v,k⟩ s).mpr hs⟩

theorem decoded_period {P : Placement} {a : V} (per : Period P a) (v : V) (hv : Center P v) (k : Dir) :
    decoded P (a+v) ((center_period per v).mpr hv) k = decoded P v hv k := by
  apply sector_unique (F:=⟨v,k⟩)
  · exact (fan_period per ⟨v,k⟩ _).mp (decoded_fan P _ _ k)
  · exact decoded_fan P v hv k

/-- Across every outer edge there is another center exactly one hexagon away. -/
theorem adjacent_center {P : Placement} {v : V} (hv : Center P v) (k : Dir) :
    Center P (v + δ k + δ (k+1)) := by
  obtain ⟨s,hs,_⟩ := fan_across_rim (decoded_fan P v hv k)
  exact ⟨k+3,s,hs⟩

theorem opposite_rim {P : Placement} {v : V} (hv : Center P v) (k : Dir) :
    (decoded P (v + δ k + δ (k+1)) (adjacent_center hv k) (k+3)).outer =
      -(decoded P v hv k).outer := by
  obtain ⟨s,hs,h⟩ := fan_across_rim (decoded_fan P v hv k)
  rw [sector_unique hs (decoded_fan P _ _ _)] at h
  exact h

/-- Residue classes are the three translates of the hexagonal center grid. -/
def color (v : V) : ZMod 3 := ((v.2-v.1 : ℤ) : ZMod 3)

theorem color_add (u v : V) : color (u+v) = color u + color v := by
  simp [color]
  ring

theorem turn_twice_vertex (F : Flag) : (turn (turn F)).v = F.v + δ (F.k+1) := by
  change F.v + δ F.k + δ (F.k+2) = _
  rw [add_assoc,delta_adjacent]

private theorem residue_triple (z c : ZMod 3) (k : Dir) :
    (z=c ∧ z+color (δ k)≠c ∧ z+color (δ (k+1))≠c) ∨
    (z≠c ∧ z+color (δ k)=c ∧ z+color (δ (k+1))≠c) ∨
    (z≠c ∧ z+color (δ k)≠c ∧ z+color (δ (k+1))=c) := by
  decide +revert

theorem color_unique_corner (c : ZMod 3) (F : Flag) :
    ∃! v : V, (v=F.v ∨ v=(turn F).v ∨ v=(turn (turn F)).v) ∧ color v=c := by
  have h := residue_triple (color F.v) c F.k
  have t : color (turn F).v = color F.v + color (δ F.k) := color_add _ _
  have tt : color (turn (turn F)).v = color F.v + color (δ (F.k+1)) := by
    rw [turn_twice_vertex,color_add]
  rw [←t,←tt] at h
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨F.v,by aesop,by aesop⟩
  · exact ⟨(turn F).v,by aesop,by aesop⟩
  · exact ⟨(turn (turn F)).v,by aesop,by aesop⟩

/-- Embed the axial coordinates of a hexagonal lattice in the triangular grid. -/
def hexShift (a b : ℤ) : V := (a-b,a+2*b)

theorem hexShift_add (a b c d : ℤ) : hexShift (a+c) (b+d) = hexShift a b + hexShift c d := by
  ext <;> simp [hexShift] <;> ring

private theorem center_add_vector {P : Placement} {v : V} {w : V} (hv : Center P v) (k : Dir)
    (hk : δ k + δ (k+1) = w) : Center P (v+w) := by
  simpa only [add_assoc,hk] using adjacent_center hv k

theorem center_shift {P : Placement} {v : V} (hv : Center P v) (a b : ℤ) :
    Center P (v + hexShift a b) := by
  have z : hexShift 0 0 = 0 := by decide
  have along {x : V} (hx : Center P x) (i : ℤ) : Center P (x + hexShift i 0) := by
    induction i using Int.induction_on with
    | zero => simpa only [z,add_zero] using hx
    | succ i hi =>
      rw [show hexShift ((i:ℤ)+1) 0 = hexShift i 0 + hexShift 1 0 from hexShift_add i 0 1 0,←add_assoc]
      exact center_add_vector hi 0 (by decide)
    | pred i hi =>
      rw [show hexShift (-(i:ℤ)-1) 0 = hexShift (-(i:ℤ)) 0 + hexShift (-1) 0 from hexShift_add (-(i:ℤ)) 0 (-1) 0,←add_assoc]
      exact center_add_vector hi 3 (by decide)
  have hb : Center P ((v+hexShift a 0)+hexShift 0 b) := by
    induction b using Int.induction_on with
    | zero => simpa only [z,add_zero] using along hv a
    | succ i hi =>
      rw [show hexShift 0 ((i:ℤ)+1) = hexShift 0 i + hexShift 0 1 from hexShift_add 0 i 0 1,←add_assoc]
      exact center_add_vector hi 1 (by decide)
    | pred i hi =>
      rw [show hexShift 0 (-(i:ℤ)-1) = hexShift 0 (-(i:ℤ)) + hexShift 0 (-1) from hexShift_add 0 (-(i:ℤ)) 0 (-1),←add_assoc]
      exact center_add_vector hi 4 (by decide)
  simpa only [add_assoc,←hexShift_add,add_zero,zero_add] using hb

theorem color_eq_iff_hexShift (o v : V) :
    color v = color o ↔ ∃ a b : ℤ, v = o + hexShift a b := by
  rcases o with ⟨ox,oy⟩
  rcases v with ⟨vx,vy⟩
  change ((vy-vx : ℤ) : ZMod 3) = ((oy-ox : ℤ) : ZMod 3) ↔ _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  norm_num
  constructor
  · rintro ⟨k,hk⟩
    use vx-ox-k,-k
    ext <;> simp [hexShift] <;> omega
  · rintro ⟨a,b,h⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp [hexShift] at hx hy
    exact ⟨-b,by omega⟩

/-- The centers of any full triangular placement are precisely a single
translate of the hexagonal center lattice. -/
theorem center_coset {P : Placement} {o : V} (ho : Center P o) (v : V) :
    Center P v ↔ color v = color o := by
  have fromColor {w : V} (h : color w = color o) : Center P w := by
    obtain ⟨a,b,rfl⟩ := (color_eq_iff_hexShift o w).mp h
    exact center_shift ho a b
  refine ⟨?_,fromColor⟩
  intro hv
  let F : Flag := ⟨v,0⟩
  obtain ⟨w,hw,_⟩ := color_unique_corner (color o) F
  obtain ⟨u,_,hu⟩ := unique_corner P F
  have wu := hu w ⟨hw.1,fromColor hw.2⟩
  have vu := hu v ⟨Or.inl rfl,hv⟩
  rw [vu,←wu]
  exact hw.2

theorem exists_center (P : Placement) : ∃ o : V, Center P o := by
  obtain ⟨o,ho,_⟩ := unique_corner P ⟨(0,0),0⟩
  exact ⟨o,ho.2⟩

theorem period_is_hexShift {P : Placement} {t : V} (per : Period P t) :
    ∃ a b : ℤ, t = hexShift a b := by
  obtain ⟨o,ho⟩ := exists_center P
  have h := (center_coset ho (t+o)).mp ((center_period per o).mpr ho)
  obtain ⟨a,b,hab⟩ := (color_eq_iff_hexShift o (t+o)).mp h
  exact ⟨a,b,add_right_cancel (hab.trans (add_comm _ _))⟩

end TriGrid

#print axioms TriGrid.unique_corner
#print axioms TriGrid.decoded_ring
#print axioms TriGrid.opposite_rim
#print axioms TriGrid.decoded_period
#print axioms TriGrid.color_unique_corner
#print axioms TriGrid.center_coset
#print axioms TriGrid.period_is_hexShift
