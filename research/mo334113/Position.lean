import Mathlib

namespace PegCross
noncomputable section
open Finset
abbrev Site := ℤ × ℤ
abbrev Position := Finset Site
abbrev Value := ZMod 2 × ZMod 2

def weight (x : ℤ) : Value :=
  if x % 3 = 0 then (1,0) else if x % 3 = 1 then (0,1) else (1,1)

theorem weight_ne (x : ℤ) : weight x ≠ 0 := by
  unfold weight
  split_ifs <;> decide

theorem cancel (v : Value) : v + v = 0 := by
  have h : ∀ x : ZMod 2, x+x=0 := by decide
  exact Prod.ext (h v.1) (h v.2)

theorem triple (x : ℤ) : weight x + weight (x+1) = weight (x+2) := by
  unfold weight
  split_ifs <;> first | omega | decide

theorem triple_rev (x : ℤ) : weight x + weight (x-1) = weight (x-2) := by
  unfold weight
  split_ifs <;> first | omega | decide

def strip (r x : ℤ) : Prop := -r ≤ x ∧ x ≤ r
instance (r x : ℤ) : Decidable (strip r x) := inferInstanceAs (Decidable (_ ∧ _))

def board (n : ℕ) : Position :=
  let r : ℤ := 2*(n:ℤ)+1
  ((Icc (-r) r) ×ˢ (Icc (-r) r)).filter (fun p => strip n p.1 ∨ strip n p.2)

def start (n : ℕ) : Position := (board n).erase (0,0)

theorem on_board (n : ℕ) (x y : ℤ) : (x,y) ∈ board n ↔
    strip (2*(n:ℤ)+1) x ∧ strip (2*(n:ℤ)+1) y ∧ (strip n x ∨ strip n y) := by
  simp [board, strip, and_assoc]

def diagonal : ℕ → Position
  | 0 => ∅
  | n+1 => let t : ℤ := n+1; insert (t,t) (insert (-t,-t) (diagonal n))

theorem on_diagonal (n : ℕ) (x y : ℤ) :
    (x,y) ∈ diagonal n ↔ x = y ∧ x ≠ 0 ∧ strip n x := by
  induction n with
  | zero => simp [diagonal,strip]; omega
  | succ n ih =>
    simp only [diagonal, mem_insert, Prod.mk.injEq, ih, strip, Nat.cast_succ]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,h,H⟩) <;> omega
    · rintro ⟨rfl,h,H⟩
      by_cases h1 : x = n+1
      · simp [h1]
      by_cases h2 : x = -(n+1:ℤ)
      · simp [h2]
      omega

def score (p : Site) := weight (p.1+p.2)
def total (s : Position) := ∑ p ∈ s, score p

theorem diagonal_value (n : ℕ) :
    total (diagonal n) = if n % 3 = 1 then weight 0 else 0 := by
  induction n with
  | zero => simp [diagonal,total]
  | succ n ih =>
    let t : ℤ := n+1
    have hn : (-t,-t) ∉ diagonal n := by rw [on_diagonal]; dsimp [strip,t]; omega
    have hp : (t,t) ∉ insert (-t,-t) (diagonal n) := by
      simp only [mem_insert, Prod.mk.injEq, on_diagonal,strip]; dsimp [t]; omega
    change (∑ p ∈ insert (t,t) (insert (-t,-t) (diagonal n)), score p) = _
    rw [sum_insert hp, sum_insert hn]
    change score (t,t) + (score (-t,-t) + total (diagonal n)) = _
    rw [ih]
    dsimp [score,weight,t]
    split_ifs <;> first | omega | decide

theorem start_value (n : ℕ) : total (start n) = if n % 3 = 1 then weight 0 else 0 := by
  have hs : diagonal n ⊆ start n := by
    rintro ⟨x,y⟩ h
    obtain ⟨rfl,h,hb⟩ := (on_diagonal _ _ _).1 h
    simp only [start, mem_erase, ne_eq, Prod.mk.injEq, on_board,strip] at *
    omega
  have hc : (∑ p ∈ start n \ diagonal n, score p) = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨x,y⟩ _; simpa [score,add_comm x y] using cancel (weight (y+x))
    · rintro ⟨x,y⟩ h _ eq
      have he : y=x := congrArg Prod.fst eq
      subst y
      have hh := (mem_sdiff.1 h).1
      have ha := (mem_erase.1 hh)
      have hb := (on_board n x x).1 ha.2
      apply (mem_sdiff.1 h).2
      rw [on_diagonal]
      exact ⟨rfl, fun hx => ha.1 (by simp [hx]), hb.2.2.elim id id⟩
    · rintro ⟨x,y⟩ _; rfl
    · rintro ⟨x,y⟩ h
      change (y,x) ∈ start n \ diagonal n
      simp only [start,mem_sdiff,mem_erase,on_board,on_diagonal,ne_eq,Prod.mk.injEq,strip] at *
      grind
  have h := sum_sdiff hs (f:=score)
  rw [hc,zero_add] at h
  exact h.symm.trans (diagonal_value n)

inductive Jump : Position → Position → Prop
  | step (rest : Position) (x y dx dy : ℤ)
      (axis : (dx=1 ∧ dy=0) ∨ (dx= -1 ∧ dy=0) ∨ (dx=0 ∧ dy=1) ∨ (dx=0 ∧ dy= -1))
      (ha : (x,y) ∉ rest) (hb : (x+dx,y+dy) ∉ rest) (hc : (x+2*dx,y+2*dy) ∉ rest) :
      Jump (insert (x,y) (insert (x+dx,y+dy) rest)) (insert (x+2*dx,y+2*dy) rest)

theorem jump_invariant {s t : Position} (h : Jump s t) : total s = total t := by
  obtain ⟨rest,x,y,dx,dy,hdir,ha,hb,hc⟩ := h
  have hab : (x,y) ∉ insert (x+dx,y+dy) rest := by
    simp only [mem_insert, Prod.mk.injEq,ha,or_false]; omega
  simp only [total, sum_insert hab,sum_insert hb,sum_insert hc,← add_assoc]
  apply congrArg (· + _)
  rcases hdir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · unfold score; have eq := triple (x+y); ring_nf at eq ⊢; exact eq
  · unfold score; have eq := triple_rev (x+y); ring_nf at eq ⊢; exact eq
  · unfold score; have eq := triple (x+y); ring_nf at eq ⊢; exact eq
  · unfold score; have eq := triple_rev (x+y); ring_nf at eq ⊢; exact eq

theorem reachable_invariant {s t : Position} (h : Relation.ReflTransGen Jump s t) : total s = total t := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (jump_invariant step)

theorem necessary {n : ℕ} {p : Site} (h : Relation.ReflTransGen Jump (start n) {p}) :
    n % 3 = 1 ∧ (p.1+p.2)%3 = 0 := by
  have e := reachable_invariant h
  rw [start_value] at e
  simp only [total, sum_singleton, score] at e
  split_ifs at e with hn
  · refine ⟨hn,?_⟩
    unfold weight at e
    split_ifs at e <;> first | omega | norm_num at e
  · exact (weight_ne _ e.symm).elim

def reflect (p : Site) : Site := (p.1,-p.2)
def mirror (s : Position) := s.image reflect

theorem mem_mirror (p : Site) (s : Position) : p ∈ mirror s ↔ reflect p ∈ s := by
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩, hx, rfl⟩ := mem_image.1 h
    simpa [reflect] using hx
  · intro h
    exact mem_image.2 ⟨reflect p,h,by simp [reflect]⟩

theorem mirror_start (n : ℕ) : mirror (start n) = start n := by
  ext ⟨x,y⟩
  rw [mem_mirror]
  simp only [reflect,start,mem_erase,ne_eq,Prod.mk.injEq,on_board,strip]
  omega

theorem mirror_jump {s t : Position} (h : Jump s t) : Jump (mirror s) (mirror t) := by
  obtain ⟨rest,x,y,dx,dy,axis,ha,hb,hc⟩ := h
  have hdir : (dx=1 ∧ -dy=0) ∨ (dx= -1 ∧ -dy=0) ∨
      (dx=0 ∧ -dy=1) ∨ (dx=0 ∧ -dy= -1) := by omega
  have h1 : (x,-y) ∉ mirror rest := by simpa [mem_mirror,reflect,add_comm] using ha
  have h2 : (x+dx, -y+ -dy) ∉ mirror rest := by simpa [mem_mirror,reflect,add_comm] using hb
  have h3 : (x+2*dx, -y+2*(-dy)) ∉ mirror rest := by simpa [mem_mirror,reflect,add_comm] using hc
  simpa [mirror,reflect,add_comm] using Jump.step (mirror rest) x (-y) dx (-dy) hdir h1 h2 h3

theorem survivor_class {n : ℕ} {x y : ℤ}
    (h : Relation.ReflTransGen Jump (start n) {(x,y)}) :
    n % 3 = 1 ∧ x%3=0 ∧ y%3=0 := by
  have hm : Relation.ReflTransGen Jump (mirror (start n)) (mirror {(x,y)}) :=
    h.lift mirror (fun _ _ => mirror_jump)
  rw [mirror_start] at hm
  have h' : Relation.ReflTransGen Jump (start n) {(x,-y)} := by simpa [mirror,reflect] using hm
  obtain ⟨hn,hp⟩ := necessary h
  have hq := (necessary h').2
  change (x+y)%3=0 at hp
  change (x+ -y)%3=0 at hq
  exact ⟨hn,by omega, by omega⟩

theorem board_card (n : ℕ) : (board n).card = 12*n^2+16*n+5 := by
  let r : ℤ := 2*(n:ℤ)+1
  let sm := Icc (-(n:ℤ)) (n:ℤ)
  let lg := Icc (-r) r
  have hsub : sm ⊆ lg := by intro x h; simp [sm,lg,r] at *; omega
  have hu : board n = (sm ×ˢ lg) ∪ (lg ×ˢ sm) := by
    ext ⟨x,y⟩
    simp only [on_board,mem_union,mem_product,sm,lg,r,mem_Icc,strip]
    omega
  have hi : (sm ×ˢ lg) ∩ (lg ×ˢ sm) = sm ×ˢ sm := by
    ext ⟨x,y⟩
    simp only [mem_inter,mem_product]
    exact ⟨fun ⟨h1,h2⟩ => ⟨h1.1,h2.2⟩, fun ⟨hx,hy⟩ => ⟨⟨hx,hsub hy⟩,hsub hx,hy⟩⟩
  have hs : sm.card = 2*n+1 := by simp [sm, Int.card_Icc]; omega
  have hl : lg.card = 4*n+3 := by simp [lg,r,Int.card_Icc]; omega
  have e := card_union_add_card_inter (sm ×ˢ lg) (lg ×ˢ sm)
  rw [← hu,hi] at e
  simp only [card_product,hs,hl] at e
  nlinarith

#print axioms board_card
#print axioms survivor_class

end
end PegCross
