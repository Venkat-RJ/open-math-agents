import Coarse

namespace DifferenceGaps

def plus (A B : Set ℤ) : Set ℤ := {x | ∃ a∈A, ∃ b∈B, x=a+b}
def choices (w : ℤ) : Set ℤ := {z | z= -w ∨ z=0 ∨ z=w}
def signed : List ℤ → Set ℤ
  | [] => {0}
  | w::ws => plus (choices w) (signed ws)

def padded (S : Set ℤ) (L : ℤ) : Set ℤ := {x | ∃ s∈S, s ≤ x ∧ x ≤ s+L}

/-- We process the list from right to left, starting with the smallest scale. -/
def regular (L : ℤ) : List ℤ → Prop
  | [] => True
  | w::ws => regular L ws ∧ 0 ≤ w ∧ w ≤ 2*ws.sum+L+1

theorem padded_plus (C S : Set ℤ) (L : ℤ) : padded (plus C S) L = plus C (padded S L) := by
  ext x
  constructor
  · rintro ⟨_,⟨c,hc,s,hs,rfl⟩,hlo,hhi⟩
    exact ⟨c,hc,x-c,⟨s,hs,by omega,by omega⟩,by omega⟩
  · rintro ⟨c,hc,_,⟨s,hs,hlo,hhi⟩,rfl⟩
    exact ⟨c+s,⟨c,hc,s,hs,rfl⟩,by omega,by omega⟩

theorem plus_assoc (A B C : Set ℤ) : plus A (plus B C) = plus (plus A B) C := by
  ext x
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,c,hc,by omega⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,b+c,⟨b,hb,c,hc,rfl⟩,by omega⟩

theorem signed_append (H U : List ℤ) : signed (H++U) = plus (signed H) (signed U) := by
  induction H with
  | nil =>
    ext x
    constructor
    · intro h; exact ⟨0,rfl,x,h,by omega⟩
    · rintro ⟨a,ha,b,hb,rfl⟩; have h : a=0 := ha; simpa [h] using hb
  | cons w H ih =>
    simp only [List.cons_append,signed,ih,plus_assoc]

theorem span_padded {L : ℤ} (_hL : 0 ≤ L) {U : List ℤ} (hr : regular L U) :
    padded (signed U) L = Set.Icc (-U.sum) (U.sum+L) := by
  induction U with
  | nil => ext x; simp [signed,padded]
  | cons w ws ih =>
    obtain ⟨hprev,hw,hover⟩ := hr
    simp only [signed,padded_plus,ih hprev,List.sum_cons]
    ext x
    constructor
    · rintro ⟨a,h,a',ha,rfl⟩
      obtain ⟨lo,hi⟩ := ha
      rcases h with rfl|rfl|rfl <;> exact ⟨by omega,by omega⟩
    · rintro ⟨hl,hh⟩
      by_cases hleft : x ≤ -w+ws.sum+L
      · exact ⟨-w,Or.inl rfl,x+w,⟨by omega,by omega⟩,by omega⟩
      by_cases hmiddle : x ≤ ws.sum+L
      · exact ⟨0,Or.inr (Or.inl rfl),x,⟨by omega,by omega⟩,by omega⟩
      exact ⟨w,Or.inr (Or.inr rfl),x-w,⟨by omega,by omega⟩,by omega⟩

theorem padding_test {S : Set ℤ} {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b) :
    avoids S a b ↔ avoids (padded S L) (a+L) b := by
  constructor
  · intro h x hx
    obtain ⟨s,hs,lo,hi⟩ := hx
    rcases h s hs with hh|hh <;> omega
  · intro h s hs
    by_contra hn
    have hx : max s (a+L)∈padded S L := ⟨s,hs,by omega,by omega⟩
    rcases h _ hx with hh|hh <;> omega

/-- At resolution L any dense part can be replaced by its entire interval, even
when only a clipped window is observed. The centers C can be arbitrary. -/
theorem interval_criterion {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b)
    (C : Set ℤ) {U : List ℤ} (hr : regular L U) :
    avoids (plus C (signed U)) a b ↔ ∀ c∈C, c+U.sum < a ∨ b < c-U.sum := by
  rw [padding_test hL hw,padded_plus,span_padded hL hr]
  constructor
  · intro h c hc
    by_contra hn
    have ht : (-U.sum) ≤ U.sum+L := by
      have hz (W : List ℤ) (hreg : regular L W) : 0 ≤ W.sum := by
        induction W with
        | nil => simp
        | cons w ws ih =>
          obtain ⟨hl,hw,_⟩ := hreg
          simp only [List.sum_cons]; have := ih hl; omega
      have := hz U hr; omega
    let x := max (a+L) (c-U.sum)
    have hx : x∈ plus C (Set.Icc (-U.sum) (U.sum+L)) := by
      refine ⟨c,hc,x-c,⟨?_,?_⟩,by omega⟩ <;> dsimp [x] <;> omega
    rcases h _ hx with hh|hh <;> dsimp [x] at hh <;> omega
  · intro h x hx
    obtain ⟨c,hc,t,⟨lo,hi⟩,rfl⟩ := hx
    rcases h c hc with hh|hh <;> omega

theorem signed_gap {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b)
    (H U : List ℤ) (hr : regular L U) :
    avoids (signed (H++U)) a b ↔ ∀ c∈signed H, c+U.sum < a ∨ b < c-U.sum := by
  rw [signed_append]
  exact interval_criterion hL hw _ hr

#print axioms span_padded
#print axioms interval_criterion
#print axioms signed_gap
end DifferenceGaps
