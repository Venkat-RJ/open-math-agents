import Mathlib

namespace DifferenceGaps

def tripleDiff (S : Set ℤ) : Set ℤ := {z | ∃ a∈S, ∃ b∈S, ∃ c∈S,
  ∃ d∈S, ∃ e∈S, ∃ f∈S, z=a+b+c-d-e-f}

def bins (m : ℤ) (S : Set ℤ) : Set ℤ := (fun x => x/m) '' S
def paved (m : ℤ) (S : Set ℤ) : Set ℤ := {x | x/m ∈ bins m S}
def avoids (S : Set ℤ) (a b : ℤ) : Prop := ∀ x∈S, x < a ∨ b < x

theorem decompose (m x : ℤ) (hm : m > 0) :
    0 ≤ x-m*(x/m) ∧ x-m*(x/m) ≤ m-1 := by
  have he := Int.emod_add_mul_ediv x m
  have hn := Int.emod_nonneg x (by omega : m ≠ 0)
  have ht := Int.emod_lt_of_pos x hm
  omega

theorem quotient_close {m : ℤ} (hm : m > 0) (S : Set ℤ) (x : ℤ) (hx : x∈tripleDiff S) :
    ∃ q∈tripleDiff (bins m S), -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩ := hx
  refine ⟨a/m+b/m+c/m-d/m-e/m-f/m,
    ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,_,⟨e,he,rfl⟩,_,⟨f,hf,rfl⟩,rfl⟩,?_⟩
  have eqa := decompose m a hm; have eqb := decompose m b hm; have eqc := decompose m c hm
  have eqd := decompose m d hm; have eqe := decompose m e hm; have eqf := decompose m f hm
  constructor <;> linarith

theorem lift_close {m : ℤ} (hm : m > 0) (S : Set ℤ) (q : ℤ) (hq : q∈tripleDiff (bins m S)) :
    ∃ x∈tripleDiff S, -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1) := by
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,_,⟨e,he,rfl⟩,_,⟨f,hf,rfl⟩,rfl⟩ := hq
  refine ⟨a+b+c-d-e-f,⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩,?_⟩
  have eqa := decompose m a hm; have eqb := decompose m b hm; have eqc := decompose m c hm
  have eqd := decompose m d hm; have eqe := decompose m e hm; have eqf := decompose m f hm
  constructor <;> linarith

theorem bins_paved (m : ℤ) (S : Set ℤ) : bins m (paved m S) = bins m S := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩; exact hx
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,⟨x,hx,rfl⟩,rfl⟩

theorem cover_preserves_gap {m a b : ℤ} (hm : m > 0) (S : Set ℤ) (hgap : avoids (tripleDiff S) a b) :
    S ⊆ paved m S ∧ avoids (tripleDiff (paved m S)) (a+6*(m-1)) (b-6*(m-1)) := by
  refine ⟨fun x hx => ⟨x,hx,rfl⟩,?_⟩
  intro x hx
  obtain ⟨q,hq,hlo,hhi⟩ := quotient_close hm (paved m S) x hx
  rw [bins_paved] at hq
  obtain ⟨z,hz,hl,hh⟩ := lift_close hm S q hq
  rcases hgap z hz with h|h <;> omega

theorem missing_coarse {m a b : ℤ} (hm : m > 0) {S : Set ℤ} (hgap : avoids (tripleDiff S) a b)
    (q : ℤ) (low : a+3*(m-1) ≤ m*q) (high : m*q ≤ b-3*(m-1)) : q∉tripleDiff (bins m S) := by
  intro hq
  obtain ⟨z,hz,hlo,hhi⟩ := lift_close hm S q hq
  rcases hgap z hz with h|h <;> omega

theorem split_three {w z : ℤ} (hw : 0 ≤ w) (hz : 0 ≤ z ∧ z ≤ 3*w) :
    ∃ a b c : ℤ, (0 ≤ a ∧ a ≤ w) ∧ (0 ≤ b ∧ b ≤ w) ∧ (0 ≤ c ∧ c ≤ w) ∧ z=a+b+c := by
  refine ⟨min z w,min (z-min z w) w,z-min z w-min (z-min z w) w,?_⟩
  omega

theorem block_mem {S : Set ℤ} {m q r : ℤ} (hm : m > 0) (hq : q∈bins m S)
    (hr : 0 ≤ r ∧ r < m) : m*q+r ∈ paved m S := by
  change (m*q+r)/m ∈ bins m S
  rw [Int.mul_add_ediv_left _ _ (by omega : m≠0),Int.ediv_eq_zero_of_lt hr.1 hr.2,add_zero]
  exact hq

theorem paved_exact {m : ℤ} (hm : m > 0) (S : Set ℤ) (x : ℤ) :
    x∈tripleDiff (paved m S) ↔ ∃ q∈tripleDiff (bins m S), -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1) := by
  constructor
  · intro h; simpa only [bins_paved] using quotient_close hm (paved m S) x h
  · rintro ⟨q,⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩,hl,hh⟩
    let z := x-m*(a+b+c-d-e-f)
    have hp : 0 ≤ max z 0 ∧ max z 0 ≤ 3*(m-1) := by dsimp [z]; omega
    have hn : 0 ≤ max (-z) 0 ∧ max (-z) 0 ≤ 3*(m-1) := by dsimp [z]; omega
    obtain ⟨i,j,k,hi,hj,hk,hs⟩ := split_three (by omega) hp
    obtain ⟨u,v,w,hu,hv,hw,ht⟩ := split_three (by omega) hn
    have hz : z=i+j+k-u-v-w := by omega
    refine ⟨_,block_mem hm ha (r:=i) (by omega),_,block_mem hm hb (r:=j) (by omega),
      _,block_mem hm hc (r:=k) (by omega),_,block_mem hm hd (r:=u) (by omega),
      _,block_mem hm he (r:=v) (by omega),_,block_mem hm hf (r:=w) (by omega),?_⟩
    dsimp [z] at hz
    linarith

#print axioms cover_preserves_gap
#print axioms missing_coarse
#print axioms paved_exact
end DifferenceGaps
