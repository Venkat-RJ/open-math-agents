import Grid

namespace HexLift

open TriGrid TwelveTriangles

/-- The chirality and the starting radial index of a physical hexagon. -/
abbrev Hex := Bool × Fin 6

def index (B : V → Hex) (F : Flag) : Fin 6 := (B F.v).2 + F.k

def side (B : V → Hex) (F : Flag) : Edge := template (B F.v).1 (index B F)

/-- The three unit-grid vertices of each face have distinct residues, and hence
there is one hexagon center of each chosen phase in every little triangle. -/
def Level (C : ZMod 3) (F : Flag) : Prop := color F.v = C

instance (C : ZMod 3) (F : Flag) : Decidable (Level C F) := inferInstanceAs (Decidable (color F.v = C))

def Compatible (B : V → Hex) (C : ZMod 3) : Prop := ∀ F : Flag, Level C F →
  (side B F).offset ≠ (side B (neighbor F)).offset ∧
  ((side B F).active = true → (side B (neighbor F)).active = true →
    (side B F).positive ≠ (side B (neighbor F)).positive)

def selected (B : V → Hex) (F : Flag) : Sector :=
  let e := side B F
  let q := choice e (side B (neighbor F))
  ⟨states (B F.v).1 (index B F), mark e.offset q, states (B F.v).1 (index B F+1)⟩

def labels (B : V → Hex) (C : ZMod 3) (F : Flag) : ℤ :=
  if Level C F then (selected B F).source
  else if Level C (turn F) then -((selected B (turn F)).target : ℤ)
  else (selected B (turn (turn F))).outer

private theorem turn3 (F : Flag) : turn (turn (turn F)) = F := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [turn,δ]

private theorem across2 (F : Flag) : across (across F) = F := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [across,δ]

private theorem neighbor2 (F : Flag) : neighbor (neighbor F) = F := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [neighbor,δ]

private theorem across_end (F : Flag) :
    turn (across F) = ⟨F.v,F.k+5⟩ := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [turn,across,δ]

private theorem neighbor_end (F : Flag) :
    turn (turn (across F)) = neighbor (turn (turn F)) := by
  obtain ⟨⟨x,y⟩,k⟩ := F
  fin_cases k <;> ext <;> simp [turn,across,neighbor,δ]

private theorem adjacent_colors (F : Flag) : color (turn F).v ≠ color F.v := by
  change color (F.v + δ F.k) ≠ color F.v
  rw [color_add]
  have hn : color (δ F.k) ≠ 0 := by
    have all : ∀ k : Dir, color (δ k) ≠ 0 := by decide
    exact all F.k
  exact fun eq => hn (add_eq_left.mp eq)

private theorem other_levels {C : ZMod 3} (F : Flag) (hc : Level C F) :
    ¬Level C (turn F) ∧ ¬Level C (turn (turn F)) := by
  constructor
  · exact fun hh => adjacent_colors F (hh.trans hc.symm)
  · intro hh
    apply adjacent_colors (turn (turn F))
    simpa only [turn3] using hc.trans hh.symm

private theorem some_level (C : ZMod 3) (F : Flag) :
    Level C F ∨ Level C (turn F) ∨ Level C (turn (turn F)) := by
  obtain ⟨v,⟨hv,col⟩,_⟩ := color_unique_corner C F
  rcases hv with rfl | rfl | rfl
  · exact Or.inl col
  · exact Or.inr (Or.inl col)
  · exact Or.inr (Or.inr col)

private theorem selected_mem {C : ZMod 3} {B : V → Hex} (valid : Compatible B C)
    (F : Flag) (hc : Level C F) : selected B F ∈ tiles := by
  obtain ⟨h1,h2⟩ := valid F hc
  exact sector_lift _ _ (choose_marks _ _ h1 h2).1

private theorem fits_labels {C : ZMod 3} {B : V → Hex} (F : Flag) (hc : Level C F) :
    Fits (labels B C) F (selected B F) := by
  obtain ⟨hn,hl⟩ := other_levels F hc
  simp [Fits,labels,hc,hn,hl,turn3]

private theorem selected_rim {C : ZMod 3} {B : V → Hex} (valid : Compatible B C)
    (F : Flag) (hc : Level C F) : (selected B (neighbor F)).outer = -(selected B F).outer := by
  obtain ⟨h1,h2⟩ := valid F hc
  have hh := (choose_marks _ _ h1 h2).2
  simp only [selected,neighbor2]
  omega

private theorem across_source {C : ZMod 3} {B : V → Hex} (F : Flag) (hc : Level C F) :
    labels B C (across F) = -(labels B C F) := by
  have hne : ¬Level C (across F) := (other_levels F hc).1
  rw [labels,if_neg hne,across_end,if_pos (show Level C ⟨F.v,F.k+5⟩ from hc)]
  rw [labels,if_pos hc]
  have ki : index B ⟨F.v,F.k+5⟩ + 1 = index B F := by
    change (B F.v).2 + (F.k + 5) + 1 = (B F.v).2 + F.k
    simp only [add_assoc, show (5 : Fin 6)+1=0 by decide, add_zero]
  simp only [selected,ki]

def placement (B : V → Hex) (C : ZMod 3) (valid : Compatible B C) : Placement where
  label := labels B C
  legal F := by
    rcases some_level C F with h | h | h
    · exact ⟨_,selected_mem valid F h,Or.inl (fits_labels F h)⟩
    · exact ⟨_,selected_mem valid _ h,Or.inr (Or.inl (fits_labels _ h))⟩
    · exact ⟨_,selected_mem valid _ h,Or.inr (Or.inr (fits_labels _ h))⟩
  match_edge F := by
    by_cases h : Level C F
    · exact across_source F h
    by_cases u : Level C (across F)
    · have t := across_source (B := B) (across F) u
      rw [across2] at t
      omega
    have uturn : ¬Level C (turn F) := u
    have z : Level C (turn (turn F)) := (some_level C F).resolve_left h |>.resolve_left u
    have hu : ¬Level C (turn (across F)) := by simpa [across_end,Level] using h
    have rim := selected_rim valid (turn (turn F)) z
    simpa only [labels,if_neg h,if_neg u,if_neg hu,if_neg uturn,neighbor_end] using rim

end HexLift
