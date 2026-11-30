import Mathlib

namespace WangForced

open Finset

structure Tile where
  east : ℕ
  north : ℕ
  west : ℕ
  south : ℕ
  deriving DecidableEq, Repr

abbrev Corner := ℕ × ℕ

def left (turn : Bool) (t : Tile) : Corner :=
  if turn then (t.north,t.west) else (t.east,t.north)

def right (turn : Bool) (t : Tile) : Corner :=
  if turn then (t.south,t.east) else (t.west,t.south)

/-- A permitted pair of triangular halves has the same internal connector. -/
def Admits {ι : Type*} (L R : Finset (Corner × ι)) (turn : Bool) (t : Tile) : Prop :=
  ∃ j, (left turn t,j) ∈ L ∧ (right turn t,j) ∈ R

/-- Opposite boundaries are identified, so any such pattern extends periodically. -/
def Periodic (P : Tile → Prop) (w h : ℕ) : Prop :=
  ∃ f : Fin (w+1) → Fin (h+1) → Tile, ∀ x y, P (f x y) ∧
    (f x y).east = (f (x+1) y).west ∧ (f x y).north = (f x (y+1)).south

/-- Repeating the finite rectangle gives a valid plane tiling with independent periods. -/
theorem repeat_torus {P : Tile → Prop} {w h : ℕ} (p : Periodic P w h) :
    ∃ g : ℤ → ℤ → Tile, ∀ x y, P (g x y) ∧
      (g x y).east = (g (x+1) y).west ∧ (g x y).north = (g x (y+1)).south ∧
      g (x + (w+1 : ℕ)) y = g x y ∧ g x (y + (h+1 : ℕ)) = g x y := by
  obtain ⟨f,hf⟩ := p
  refine ⟨fun x y => f (x : ZMod (w+1)) (y : ZMod (h+1)), fun x y => ?_⟩
  have orig := hf (x : ZMod (w+1)) (y : ZMod (h+1))
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
  refine ⟨orig.1,orig.2.1,orig.2.2,?_,?_⟩ <;> simp

def defect : Tile := ⟨3,0,0,3⟩

private theorem images_le {ι : Type*} (E : Finset Tile) (L R : Finset (Corner × ι))
    (turn : Bool) (h : ∀ t ∈ E, Admits L R turn t) :
    (E.image (left turn)).card ≤ (L.image Prod.fst).card ∧
    (E.image (right turn)).card ≤ (R.image Prod.fst).card := by
  constructor <;> apply Finset.card_le_card <;> intro p hp
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,-⟩ := h t ht
    exact mem_image.mpr ⟨(_,j),hj,rfl⟩
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨j,-,hj⟩ := h t ht
    exact mem_image.mpr ⟨(_,j),hj,rfl⟩

private theorem forced {ι : Type*} (E : Finset Tile) (L R : Finset (Corner × ι))
    (turn : Bool) (h : ∀ t ∈ E, Admits L R turn t)
    (small : L.card + R.card ≤ 17)
    (base : 18 ≤ (E.image (left false)).card + (E.image (right false)).card)
    (tight : 17 ≤ (E.image (left true)).card + (E.image (right true)).card)
    (path : (⟨0,0,0,1⟩ : Tile) ∈ E ∧ (⟨0,1,3,1⟩ : Tile) ∈ E ∧ (⟨3,1,3,3⟩ : Tile) ∈ E) :
    Admits L R turn defect := by
  obtain ⟨hL,hR⟩ := images_le E L R turn h
  have l : (L.image Prod.fst).card ≤ L.card := card_image_le
  have r : (R.image Prod.fst).card ≤ R.card := card_image_le
  cases turn with
  | false => omega
  | true =>
    have injL := Finset.injOn_of_card_image_eq (f := Prod.fst) (s := L) (by omega)
    have injR := Finset.injOn_of_card_image_eq (f := Prod.fst) (s := R) (by omega)
    obtain ⟨j0,h0L,h0R⟩ := h _ path.1
    obtain ⟨j1,h1L,h1R⟩ := h _ path.2.1
    obtain ⟨j2,h2L,h2R⟩ := h _ path.2.2
    have q01 : j0 = j1 := congrArg Prod.snd (injR h0R h1R rfl)
    have q12 : j1 = j2 := congrArg Prod.snd (injL h1L h2L rfl)
    subst j1
    subst j2
    exact ⟨j0,h0L,h2R⟩

-- Concrete Wang tiles and fundamental domains.

def T : Finset Tile := {⟨2,4,2,1⟩, ⟨2,2,2,0⟩, ⟨1,1,3,1⟩, ⟨1,2,3,2⟩, ⟨3,1,3,3⟩, ⟨0,1,3,1⟩, ⟨0,0,0,1⟩, ⟨3,1,0,2⟩, ⟨0,2,1,2⟩, ⟨1,2,1,4⟩, ⟨3,3,1,2⟩}

private def patternT : Fin 5 → Fin 3 → Tile :=
  ![
    ![defect,⟨0,1,3,1⟩,⟨0,0,0,1⟩],
    ![⟨2,2,2,0⟩,⟨2,4,2,1⟩,⟨2,2,2,0⟩],
    ![⟨1,2,3,2⟩,⟨1,2,1,4⟩,⟨3,3,1,2⟩],
    ![⟨1,2,3,2⟩,⟨3,3,1,2⟩,⟨3,1,3,3⟩],
    ![⟨3,3,1,2⟩,⟨3,1,3,3⟩,⟨1,1,3,1⟩]]

/-- At most seventeen half types permitting every original tile force a periodic rectangle. -/
theorem periodic_T {ι : Type*} (L R : Finset (Corner × ι)) (turn : Bool)
    (cover : ∀ t ∈ T, Admits L R turn t) (budget : L.card + R.card ≤ 17) :
    Periodic (Admits L R turn) 2 4 := by
  have hd := forced T L R turn cover budget (by decide) (by decide) (by decide)
  have verified : ∀ x : Fin 3, ∀ y : Fin 5,
      (patternT y x ∈ T ∨ patternT y x = defect) ∧
      (patternT y x).east = (patternT y (x+1)).west ∧
      (patternT y x).north = (patternT (y+1) x).south := by decide
  refine ⟨fun x y => patternT y x, fun x y => ⟨?_, (verified x y).2⟩⟩
  rcases (verified x y).1 with h | h
  · apply cover _ h
  · change Admits L R turn (patternT y x)
    rw [h]
    exact hd

def Tp : Finset Tile := {⟨2,0,2,1⟩, ⟨2,2,2,0⟩, ⟨1,1,3,1⟩, ⟨1,2,3,2⟩, ⟨3,1,3,3⟩, ⟨0,1,3,1⟩, ⟨0,0,0,1⟩, ⟨3,1,0,2⟩, ⟨0,2,1,2⟩, ⟨1,2,1,0⟩, ⟨3,3,1,2⟩}

private def patternTp : Fin 5 → Fin 3 → Tile :=
  ![
    ![⟨2,0,2,1⟩,⟨2,2,2,0⟩,⟨2,2,2,0⟩],
    ![⟨1,2,1,0⟩,⟨3,3,1,2⟩,⟨1,2,3,2⟩],
    ![⟨3,3,1,2⟩,⟨3,1,3,3⟩,⟨1,2,3,2⟩],
    ![⟨3,1,3,3⟩,⟨1,1,3,1⟩,⟨3,3,1,2⟩],
    ![⟨0,1,3,1⟩,⟨0,0,0,1⟩,defect]]

/-- At most seventeen half types permitting every original tile force a periodic rectangle. -/
theorem periodic_Tp {ι : Type*} (L R : Finset (Corner × ι)) (turn : Bool)
    (cover : ∀ t ∈ Tp, Admits L R turn t) (budget : L.card + R.card ≤ 17) :
    Periodic (Admits L R turn) 2 4 := by
  have hd := forced Tp L R turn cover budget (by decide) (by decide) (by decide)
  have verified : ∀ x : Fin 3, ∀ y : Fin 5,
      (patternTp y x ∈ Tp ∨ patternTp y x = defect) ∧
      (patternTp y x).east = (patternTp y (x+1)).west ∧
      (patternTp y x).north = (patternTp (y+1) x).south := by decide
  refine ⟨fun x y => patternTp y x, fun x y => ⟨?_, (verified x y).2⟩⟩
  rcases (verified x y).1 with h | h
  · apply cover _ h
  · change Admits L R turn (patternTp y x)
    rw [h]
    exact hd

def Tpp : Finset Tile := {⟨1,2,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,3,4⟩, ⟨2,4,2,1⟩, ⟨2,2,2,0⟩, ⟨0,0,0,1⟩, ⟨3,1,0,2⟩, ⟨0,2,1,2⟩, ⟨3,3,1,2⟩, ⟨0,1,3,1⟩, ⟨1,1,3,1⟩}

private def patternTpp : Fin 15 → Fin 3 → Tile :=
  ![
    ![defect,⟨0,1,3,1⟩,⟨0,0,0,1⟩],
    ![⟨2,2,2,0⟩,⟨2,4,2,1⟩,⟨2,2,2,0⟩],
    ![⟨3,3,1,2⟩,⟨3,2,3,4⟩,⟨1,2,3,2⟩],
    ![⟨3,1,3,3⟩,⟨1,2,3,2⟩,⟨3,3,1,2⟩],
    ![⟨1,1,3,1⟩,⟨3,3,1,2⟩,⟨3,1,3,3⟩],
    ![⟨0,0,0,1⟩,defect,⟨0,1,3,1⟩],
    ![⟨2,2,2,0⟩,⟨2,2,2,0⟩,⟨2,4,2,1⟩],
    ![⟨1,2,3,2⟩,⟨3,3,1,2⟩,⟨3,2,3,4⟩],
    ![⟨3,3,1,2⟩,⟨3,1,3,3⟩,⟨1,2,3,2⟩],
    ![⟨3,1,3,3⟩,⟨1,1,3,1⟩,⟨3,3,1,2⟩],
    ![⟨0,1,3,1⟩,⟨0,0,0,1⟩,defect],
    ![⟨2,4,2,1⟩,⟨2,2,2,0⟩,⟨2,2,2,0⟩],
    ![⟨3,2,3,4⟩,⟨1,2,3,2⟩,⟨3,3,1,2⟩],
    ![⟨1,2,3,2⟩,⟨3,3,1,2⟩,⟨3,1,3,3⟩],
    ![⟨3,3,1,2⟩,⟨3,1,3,3⟩,⟨1,1,3,1⟩]]

/-- At most seventeen half types permitting every original tile force a periodic rectangle. -/
theorem periodic_Tpp {ι : Type*} (L R : Finset (Corner × ι)) (turn : Bool)
    (cover : ∀ t ∈ Tpp, Admits L R turn t) (budget : L.card + R.card ≤ 17) :
    Periodic (Admits L R turn) 2 14 := by
  have hd := forced Tpp L R turn cover budget (by decide) (by decide) (by decide)
  have verified : ∀ x : Fin 3, ∀ y : Fin 15,
      (patternTpp y x ∈ Tpp ∨ patternTpp y x = defect) ∧
      (patternTpp y x).east = (patternTpp y (x+1)).west ∧
      (patternTpp y x).north = (patternTpp (y+1) x).south := by decide
  refine ⟨fun x y => patternTpp y x, fun x y => ⟨?_, (verified x y).2⟩⟩
  rcases (verified x y).1 with h | h
  · apply cover _ h
  · change Admits L R turn (patternTpp y x)
    rw [h]
    exact hd

end WangForced

#print axioms WangForced.repeat_torus
#print axioms WangForced.periodic_T
#print axioms WangForced.periodic_Tp
#print axioms WangForced.periodic_Tpp
