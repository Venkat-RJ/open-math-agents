import Position

namespace PegCross

open Finset

def key (p : Site) : ℕ := Encodable.encode p
def bit (p : Site) := 2 ^ key p
def emptyAt (m : ℕ) (p : Site) := m.testBit (key p)
noncomputable def occupied (n m : ℕ) := (board n).filter (fun p => emptyAt m p = false)

def inside (n : ℕ) (p : Site) : Prop :=
  strip (2*(n:ℤ)+1) p.1 ∧ strip (2*(n:ℤ)+1) p.2 ∧ (strip n p.1 ∨ strip n p.2)
instance (n : ℕ) (p : Site) : Decidable (inside n p) := inferInstanceAs (Decidable (_ ∧ _))

theorem inside_iff (n : ℕ) (p : Site) : inside n p ↔ p ∈ board n :=
  (on_board n p.1 p.2).symm

@[simp] theorem empty_bit (p q : Site) : emptyAt (bit p) q = decide (p=q) := by
  simp [emptyAt,bit,key,Nat.testBit_two_pow,Encodable.encode_injective.eq_iff]

theorem initial (n : ℕ) : occupied n (bit (0,0)) = start n := by
  ext p
  simp [occupied,start,eq_comm,and_comm]

structure Move where
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ
  deriving Repr

def Move.a (u : Move) : Site := (u.x,u.y)
def Move.b (u : Move) : Site := (u.x+u.dx,u.y+u.dy)
def Move.c (u : Move) : Site := (u.x+2*u.dx,u.y+2*u.dy)
def Move.axis (u : Move) : Prop :=
  (u.dx=1 ∧ u.dy=0) ∨ (u.dx= -1 ∧ u.dy=0) ∨
  (u.dx=0 ∧ u.dy=1) ∨ (u.dx=0 ∧ u.dy= -1)
instance (u : Move) : Decidable u.axis := inferInstanceAs (Decidable (_ ∨ _))

def valid (n m : ℕ) (u : Move) : Prop :=
  u.axis ∧ inside n u.a ∧ inside n u.b ∧ inside n u.c ∧
  emptyAt m u.a = false ∧ emptyAt m u.b = false ∧ emptyAt m u.c = true
instance (n m : ℕ) (u : Move) : Decidable (valid n m u) := inferInstanceAs (Decidable (_ ∧ _))

def toggle (m : ℕ) (u : Move) := m ^^^ bit u.a ^^^ bit u.b ^^^ bit u.c
def rest (s : Position) (u : Move) := (s.erase u.a).erase u.b

theorem valid_step {n m u} (h : valid n m u) : Jump (occupied n m) (occupied n (toggle m u)) := by
  obtain ⟨hd,ha,hb,hc,ea,eb,ec⟩ := h
  rw [inside_iff] at ha hb hc
  have hab : u.a ≠ u.b := by simp only [ne_eq, Move.a,Move.b,Prod.mk.injEq]; unfold Move.axis at hd; omega
  have hac : u.a ≠ u.c := by simp only [ne_eq, Move.a,Move.c,Prod.mk.injEq]; unfold Move.axis at hd; omega
  have hbc : u.b ≠ u.c := by simp only [ne_eq, Move.b,Move.c,Prod.mk.injEq]; unfold Move.axis at hd; omega
  let r := rest (occupied n m) u
  have hra : u.a ∉ r := by simp [r,rest]
  have hrb : u.b ∉ r := by simp [r,rest]
  have hrc : u.c ∉ r := by simp [r,rest,occupied,ec]
  have h1 : occupied n m = insert u.a (insert u.b r) := by
    ext p
    simp only [r, rest,mem_insert,mem_erase,occupied,mem_filter]
    grind
  have h2 : occupied n (toggle m u) = insert u.c r := by
    ext p
    simp only [r,rest,mem_insert,mem_erase,occupied,mem_filter,toggle,emptyAt,Nat.testBit_xor,
      bit, Nat.testBit_two_pow, key, Encodable.encode_injective.eq_iff]
    change m.testBit (key u.a) = false at ea
    change m.testBit (key u.b) = false at eb
    change m.testBit (key u.c) = true at ec
    by_cases pa : p=u.a
    · subst p; simp_all [key,Ne.symm]
    by_cases pb : p=u.b
    · subst p; simp_all [key,Ne.symm]
    by_cases pc : p=u.c
    · subst p; simp_all [key,Ne.symm]
    simp_all [key,Ne.symm]
    exact (Finset.mem_filter (s := board n) (a := p) (p := fun q : Site => m.testBit (Encodable.encode q) = false)).symm
  rw [h1,h2]
  exact Jump.step r u.x u.y u.dx u.dy hd hra hrb hrc

theorem jump_count {s t : Position} (h : Jump s t) : t.card + 1 = s.card := by
  obtain ⟨r,x,y,dx,dy,hd,ha,hb,hc⟩ := h
  have h' : (x,y) ∉ insert (x+dx,y+dy) r := by simp only [mem_insert,Prod.mk.injEq,ha,or_false]; omega
  simp [card_insert_of_notMem,h',hb,hc]

def replay (n : ℕ) : ℕ → List Move → Option ℕ
  | m, [] => some m
  | m, u::us => if valid n m u then replay n (toggle m u) us else none

def BoardJump (n : ℕ) (s t : Position) : Prop :=
  s ⊆ board n ∧ t ⊆ board n ∧ Jump s t

theorem valid_board_step {n m u} (h : valid n m u) :
    BoardJump n (occupied n m) (occupied n (toggle m u)) :=
  ⟨filter_subset _ _,filter_subset _ _,valid_step h⟩

theorem replay_sound {n m f : ℕ} {moves : List Move} (h : replay n m moves = some f) :
    Relation.ReflTransGen (BoardJump n) (occupied n m) (occupied n f) ∧
    (occupied n f).card + moves.length = (occupied n m).card := by
  induction moves generalizing m with
  | nil => simp [replay] at h; subst f; exact ⟨.refl,by simp⟩
  | cons u us ih =>
    simp only [replay] at h
    split at h
    next hv =>
      obtain ⟨hr,hlen⟩ := ih h
      have hstep := valid_board_step hv
      exact ⟨(Relation.ReflTransGen.single hstep).trans hr,by have := jump_count hstep.2.2; simp only [List.length_cons]; omega⟩
    next => contradiction

def checkWin (n : ℕ) (moves : List Move) : Bool :=
  moves.length == 12*n^2+16*n+3 &&
    match replay n (bit (0,0)) moves with
    | none => false
    | some m => !(emptyAt m (0,0))

theorem central_win {n : ℕ} {moves : List Move} (h : checkWin n moves = true) :
    Relation.ReflTransGen (BoardJump n) (start n) {(0,0)} := by
  unfold checkWin at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hl,hh⟩ := h
  split at hh
  next => contradiction
  next m hm =>
    obtain ⟨hr,hn⟩ := replay_sound hm
    rw [initial] at hr hn
    have hc : ((0,0):Site) ∈ board n := by simp [on_board,strip]; omega
    have he : (occupied n m).card = 1 := by
      simp only [start,card_erase_of_mem hc,board_card] at hn
      omega
    have hf : ((0,0):Site) ∈ occupied n m := by simpa [occupied,hc] using hh
    obtain ⟨q,hq⟩ := card_eq_one.1 he
    rw [hq,mem_singleton] at hf
    simpa [hq,←hf] using hr

/-- Read the linear location on the bounding square and an orthogonal direction. -/
def unpack (n k : ℕ) : Move :=
  let r := 2*n+1
  let w := 2*r+1
  let col : ℤ := ((k/4/w : ℕ) : ℤ) - r
  let row : ℤ := ((k/4%w : ℕ) : ℤ) - r
  let d := k%4
  ⟨col,row,if d=0 then 1 else if d=1 then -1 else 0,
    if d=2 then 1 else if d=3 then -1 else 0⟩

#print axioms central_win
end PegCross
