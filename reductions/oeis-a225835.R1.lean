import OMAStatements.S_oeis_a225835
import Mathlib

/-!
OEIS A225835, Irina Gerasimova's sequence. Michael B. Porter's comment of
May 19, 2013 records the two conjectured zero terms.
All positive solutions of either quadratic equation lie on one explicit orbit.
A congruence filter below excludes every third index.
Credit: @Venkat-RJ
-/

namespace OMA.R_oeis_a225835_R1

section Recurrence

variable (orbit : ℕ → ℕ → ℕ × ℕ)
variable (initial : ∀ s, orbit s 0 = (1,1))
variable (step : ∀ s k, orbit s (k+1) =
  (s*(orbit s k).1 + (s-1)*(orbit s k).2, (s+1)*(orbit s k).1 + s*(orbit s k).2))

include initial step in
private theorem reaches (s : ℕ) (hs : s = 12 ∨ s = 14) :
    ∀ x y : ℕ, 0 < x → 0 < y → (s+1)*x^2 = (s-1)*y^2 + 2 →
      ∃ k, orbit s k = (x,y) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx hy he
    by_cases hxsmall : x < 6
    · have hybound : y ≤ 6 := by
        by_contra! hbig
        have h1 := Nat.pow_le_pow_left (show 7 ≤ y by omega) 2
        have h2 := Nat.pow_le_pow_left (show x ≤ 5 by omega) 2
        rcases hs with rfl | rfl <;> norm_num at he <;> omega
      interval_cases x <;> interval_cases y <;> rcases hs with rfl | rfl <;>
        first | exact ⟨0, initial _⟩ | contradiction
    have hxy : x < y := by
      by_contra! hle
      have hpp := Nat.pow_le_pow_left hle 2
      have hx2 := Nat.pow_le_pow_left (show 6 ≤ x by omega) 2
      rcases hs with rfl | rfl <;> norm_num at he <;> omega
    have hxsub : (s-1)*y < s*x := by
      by_contra! hb
      have hsq := Nat.pow_le_pow_left hb 2
      rcases hs with rfl | rfl <;> norm_num at he hsq <;> nlinarith
    have hysub : (s+1)*x < s*y := by
      by_contra! hb
      have hsq := Nat.pow_le_pow_left hb 2
      have hx2 := Nat.pow_le_pow_left (show 6 ≤ x by omega) 2
      rcases hs with rfl | rfl <;> norm_num at he hsq <;> nlinarith
    let u := s*x - (s-1)*y
    let v := s*y - (s+1)*x
    have hu : u+(s-1)*y = s*x := Nat.sub_add_cancel hxsub.le
    have hv : v+(s+1)*x = s*y := Nat.sub_add_cancel hysub.le
    have smaller : u < x := by
      rcases hs with rfl | rfl <;> norm_num at hu <;> omega
    have invariance : (s+1)*u^2 = (s-1)*v^2 + 2 := by
      rcases hs with rfl | rfl
      · norm_num at hu hv he ⊢
        zify at hu hv he ⊢
        linear_combination he + 13 * ((u : ℤ) + 12*x - 11*y) * hu -
          11 * ((v : ℤ) + 12*y - 13*x) * hv
      · norm_num at hu hv he ⊢
        zify at hu hv he ⊢
        linear_combination he + 15 * ((u : ℤ) + 14*x - 13*y) * hu -
          13 * ((v : ℤ) + 14*y - 15*x) * hv
    obtain ⟨k, hk⟩ := ih u smaller v (Nat.sub_pos_of_lt hxsub)
      (Nat.sub_pos_of_lt hysub) invariance
    refine ⟨k+1, ?_⟩
    rw [step, hk]
    apply Prod.ext <;> dsimp
    all_goals rcases hs with rfl | rfl <;> norm_num at hu hv ⊢ <;> omega


include step in
private theorem twelve_step (k : ℕ) :
    (orbit 12 (k+3)).2 = 7475*(orbit 12 k).1 + 6876*(orbit 12 k).2 := by
  simp only [step]
  generalize orbit 12 k = pair
  obtain ⟨u,v⟩ := pair
  dsimp
  ring

include step in
private theorem fourteen_step (k : ℕ) :
    (orbit 14 (k+3)).1 = 10934*(orbit 14 k).1 + 10179*(orbit 14 k).2 := by
  simp only [step]
  generalize orbit 14 k = pair
  obtain ⟨u,v⟩ := pair
  dsimp
  ring

include initial step in
private theorem factor25 (j : ℕ) : 25 ∣ (orbit 12 (3*j+1)).2 := by
  induction j with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, step, initial]; decide
  | succ j ih =>
    rw [show 3*(j+1)+1 = (3*j+1)+3 by omega, twelve_step orbit step]
    obtain ⟨c,hc⟩ := ih
    rw [hc]
    exact ⟨299*(orbit 12 (3*j+1)).1 + 6876*c, by ring⟩

include initial step in
private theorem factor27 (j : ℕ) : 27 ∣ (orbit 14 (3*j+1)).1 := by
  induction j with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, step, initial]; decide
  | succ j ih =>
    rw [show 3*(j+1)+1 = (3*j+1)+3 by omega, fourteen_step orbit step]
    obtain ⟨c,hc⟩ := ih
    rw [hc]
    exact ⟨10934*c + 377*(orbit 14 (3*j+1)).2, by ring⟩

end Recurrence

def H1 : Prop := ∀ k : ℕ, k % 3 ≠ 1 →
  let pair := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ a => (12*a.1+11*a.2,13*a.1+12*a.2)) k
  ¬ (pair.1.Prime ∧ pair.2.Prime)

def H2 : Prop := ∀ k : ℕ, k % 3 ≠ 1 →
  let pair := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ a => (14*a.1+13*a.2,15*a.1+14*a.2)) k
  ¬ (pair.1.Prime ∧ pair.2.Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225835.main := by
  intro h1 h2
  let orbit (s k : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ a => (s*a.1+(s-1)*a.2,(s+1)*a.1+s*a.2)) k
  have initial : ∀ s, orbit s 0 = (1,1) := fun _ => rfl
  have step : ∀ s k, orbit s (k+1) =
      (s*(orbit s k).1 + (s-1)*(orbit s k).2, (s+1)*(orbit s k).1 + s*(orbit s k).2) :=
    fun _ _ => rfl
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    obtain ⟨k,hk⟩ := reaches orbit initial step 12 (Or.inl rfl) p q hp.pos hq.pos he
    by_cases hr : k % 3 = 1
    · have hd := factor25 orbit initial step (k/3)
      rw [show 3*(k/3)+1=k by omega,hk] at hd
      rcases (Nat.dvd_prime hq).1 hd with h | h
      · omega
      · subst q
        norm_num at hq
    · apply h1 k hr
      change (orbit 12 k).1.Prime ∧ (orbit 12 k).2.Prime
      simpa [hk] using And.intro hp hq
  · rintro ⟨p,q,hp,hq,he⟩
    obtain ⟨k,hk⟩ := reaches orbit initial step 14 (Or.inr rfl) p q hp.pos hq.pos he
    by_cases hr : k % 3 = 1
    · have hd := factor27 orbit initial step (k/3)
      rw [show 3*(k/3)+1=k by omega,hk] at hd
      rcases (Nat.dvd_prime hp).1 hd with h | h
      · omega
      · subst p
        norm_num at hp
    · apply h2 k hr
      change (orbit 14 k).1.Prime ∧ (orbit 14 k).2.Prime
      simpa [hk] using And.intro hp hq

end OMA.R_oeis_a225835_R1
