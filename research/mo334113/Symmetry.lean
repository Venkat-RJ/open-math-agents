import Replay

namespace PegCross

inductive Sym
  | identity | quarter | half | threeQuarter | horizontal | vertical | diagonal | antiDiagonal
  deriving DecidableEq

instance : Fintype Sym where
  elems := {.identity,.quarter,.half,.threeQuarter,.horizontal,.vertical,.diagonal,.antiDiagonal}
  complete g := by cases g <;> decide

def Sym.act (g : Sym) (p : Site) : Site :=
  let (x,y) := p
  match g with
  | .identity => (x,y)
  | .quarter => (-y,x)
  | .half => (-x,-y)
  | .threeQuarter => (y,-x)
  | .horizontal => (x,-y)
  | .vertical => (-x,y)
  | .diagonal => (y,x)
  | .antiDiagonal => (-y,-x)

def trace (moves : List Move) : List Site :=
  moves.flatMap (fun u => [u.a,u.b,u.c])

theorem untouched {n m f : ℕ} {moves : List Move} (h : replay n m moves = some f)
    {p : Site} (hp : p ∉ trace moves) : emptyAt m p = emptyAt f p := by
  induction moves generalizing m with
  | nil => simp [replay] at h; subst f; rfl
  | cons u us ih =>
    simp only [trace,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      not_or] at hp
    simp only [replay] at h
    split at h
    next =>
      rw [← ih h hp.2]
      obtain ⟨⟨ha,hb,hc⟩,_⟩ := hp
      simp [toggle,emptyAt,bit,key,Nat.testBit_xor,
        Encodable.encode_injective.eq_iff,Ne.symm ha,Ne.symm hb,Ne.symm hc]
    next => contradiction

theorem covered {n m : ℕ} {moves : List Move} {p q : Site}
    (h : replay n (bit (0,0)) moves = some m) (finish : occupied n m = {q})
    (hp : p ∈ start n) (hpq : p ≠ q) : p ∈ trace moves := by
  by_contra ht
  have hi := untouched h ht
  obtain ⟨hne,hboard⟩ := Finset.mem_erase.1 hp
  have hav : p ∈ occupied n m := by simp [occupied,hboard,←hi,Ne.symm hne]
  rw [finish,Finset.mem_singleton] at hav
  exact hpq hav

theorem agree_on_trace {α β : Type} {f g : α → β} {l : List α}
    (h : l.map f = l.map g) {x : α} (hx : x ∈ l) : f x = g x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | ht
    · exact h.1
    · exact ih h.2 ht

theorem distinct_plays {n m : ℕ} {moves : List Move} {q : Site}
    (h : replay n (bit (0,0)) moves = some m) (finish : occupied n m = {q}) :
    Function.Injective (fun g : Sym => (trace moves).map g.act) := by
  intro f g he
  have agree (p : Site) (hp : p ∈ start n) : p=q ∨ f.act p = g.act p := by
    by_cases hq : p=q
    · exact Or.inl hq
    · exact Or.inr (agree_on_trace he (covered h finish hp hq))
  have h1 := agree (1,0) (by simp [start,on_board,strip]; omega)
  have h2 := agree (-1,0) (by simp [start,on_board,strip]; omega)
  have h3 := agree (0,1) (by simp [start,on_board,strip]; omega)
  have h4 := agree (0,-1) (by simp [start,on_board,strip]; omega)
  obtain ⟨x,y⟩ := q
  cases f <;> cases g <;> norm_num [Sym.act,Prod.mk.injEq] at * <;> omega

theorem eight_images {n m : ℕ} {moves : List Move} {q : Site}
    (h : replay n (bit (0,0)) moves = some m) (finish : occupied n m = {q}) :
    (Finset.univ.image (fun g : Sym => (trace moves).map g.act)).card = 8 := by
  rw [Finset.card_image_of_injective _ (distinct_plays h finish)]
  decide

#print axioms covered
#print axioms eight_images
end PegCross
