import OMAStatements.S_oeis_a225835
import Mathlib

/-!
OEIS A225835, Irina Gerasimova's sequence. Michael B. Porter's comment of
May 19, 2013 records the two conjectured zero terms.
All positive solutions of either quadratic equation lie on one explicit orbit.
A congruence filter excludes every third index. When 2j+1 divides 2k+1,
each coordinate at index j divides its counterpart at index k. Strict growth
leaves only indices k for which 2k+1 is prime.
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

private theorem primeIndex (s u v : ℕ) (hs : 2 ≤ s) (h : u+v=2*s) (k : ℕ) :
    let pair := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
      (fun _ a => (s*a.1+u*a.2,v*a.1+s*a.2)) k
    pair.1.Prime → (2*k+1).Prime := by
  -- The two coefficients of (s + √(uv))^i in the basis 1, √(uv).
  let coeff (i : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
    (fun _ z => (s*z.1+u*v*z.2, z.1+s*z.2)) i
  let point (i : ℕ) := ((coeff i).1+u*(coeff i).2, (coeff i).1+v*(coeff i).2)
  have ch (i : ℕ) : coeff (i+1) = (s*(coeff i).1+u*v*(coeff i).2,
      (coeff i).1+s*(coeff i).2) := rfl
  have c0 : coeff 0 = (1,0) := rfl
  have coeff_add (i j : ℕ) :
      coeff (i+j) =
        let a := coeff i
        let b := coeff j
        (a.1*b.1 + u*v*a.2*b.2, a.1*b.2+a.2*b.1) := by
    induction j with
    | zero => simp [c0]
    | succ j ih =>
      rw [Nat.add_succ, ch, ih, ch]
      generalize coeff i = p
      generalize coeff j = q
      obtain ⟨a,b⟩ := p
      obtain ⟨c,d⟩ := q
      apply Prod.ext <;> dsimp <;> ring
  have coeff_double (j : ℕ) :
      (coeff (2*j+1)).2 = (point j).1 * (point j).2 := by
    rw [two_mul, ch, coeff_add]
    simp only [point]
    generalize coeff j = p
    obtain ⟨a,b⟩ := p
    dsimp
    nlinarith [congrArg (fun n : ℕ => n*a*b) h]
  have point_add (i j : ℕ) :
      point (i+j) =
        let p := point i
        let z := coeff j
        (z.1*p.1 + u*z.2*p.2, z.1*p.2 + v*z.2*p.1) := by
    simp only [point, coeff_add]
    generalize coeff i = p
    generalize coeff j = q
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    apply Prod.ext <;> dsimp <;> ring
  -- Indices sharing the odd factor 2j+1 are separated by steps of length 2j+1.
  have factor_coordinates (j t : ℕ) :
      (point j).1 ∣ (point (j+(2*j+1)*t)).1 ∧
      (point j).2 ∣ (point (j+(2*j+1)*t)).2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, point_add]
      dsimp only
      rw [coeff_double j]
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
      rw [ha,hb]
      constructor
      · exact ⟨(coeff (2*j+1)).1*a +
          u*(point j).2*(point j).2*b, by ring⟩
      · exact ⟨(coeff (2*j+1)).1*b +
          v*(point j).1*(point j).1*a, by ring⟩
  have point_succ (k : ℕ) : point (k+1) =
      let p := point k
      (s*p.1+u*p.2, v*p.1+s*p.2) := by
    rw [point_add k 1]
    simp [ch, c0, add_comm]
  have increasing :
      StrictMono (fun k => (point k).1) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have positive (n : ℕ) : 0 < (point n).1 := by
      induction n with
      | zero => simp [point, coeff]
      | succ n ih => rw [point_succ]; dsimp; positivity
    rw [point_succ]
    dsimp only
    nlinarith [positive k, Nat.mul_le_mul_right (point k).1 hs]
  have prime_index (k : ℕ)
      (hp : (point k).1.Prime) : (2*k+1).Prime := by
    have hk : 0 < k := by
      by_contra! e
      have : k = 0 := by omega
      subst k
      norm_num [point, coeff] at hp
    by_contra hc
    -- A proper prime divisor of 2k+1 forces a proper divisor of the first coordinate.
    let m := 2*k+1
    have hm : 1 < m := by dsimp [m]; omega
    have hd := Nat.minFac_prime hm.ne'
    have hdvd := Nat.minFac_dvd m
    obtain ⟨q,hq⟩ := hdvd
    have hsmall : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm).1 hc
    have qodd : Odd q := by
      have : Odd (m.minFac*q) := by rw [← hq]; exact ⟨k,rfl⟩
      exact (Nat.odd_mul.mp this).2
    have dodd : Odd m.minFac := by
      have : Odd (m.minFac*q) := by rw [← hq]; exact ⟨k,rfl⟩
      exact (Nat.odd_mul.mp this).1
    obtain ⟨j,hj⟩ := dodd
    obtain ⟨t,ht⟩ := qodd
    have jpos : 0 < j := by have := hd.two_le; omega
    have ij : k = j+(2*j+1)*t := by
      change 2*k+1 = m.minFac*q at hq
      rw [hj,ht] at hq
      nlinarith
    have jlt : j < k := by change m.minFac < 2*k+1 at hsmall; omega
    have div := (factor_coordinates j t).1
    rw [← ij] at div
    have mono := increasing
    rcases (Nat.dvd_prime hp).1 div with he | he
    · have := mono jpos
      change 1 < (point j).1 at this
      omega
    · exact (mono jlt).ne he
  have point_eq_orbit (k : ℕ) : point k =
      Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
        (fun _ a => (s*a.1+u*a.2,v*a.1+s*a.2)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [point_succ, ih]
  simpa only [point_eq_orbit] using prime_index k

def H1 : Prop := ∀ k : ℕ, 1 < k → (2*k+1).Prime →
  let pair := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ a => (12*a.1+11*a.2,13*a.1+12*a.2)) k
  ¬ (pair.1.Prime ∧ pair.2.Prime)

def H2 : Prop := ∀ k : ℕ, 1 < k → (2*k+1).Prime →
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
    · have hpk : (2*k+1).Prime := by
        apply primeIndex 12 11 13 (by decide) (by decide) k
        change (orbit 12 k).1.Prime
        simpa [hk] using hp
      have hklarge : 1 < k := by
        by_contra! hkshort
        interval_cases k
        · exact (by decide : ¬ Nat.Prime (2*0+1)) hpk
        · exact hr rfl
      apply h1 k hklarge hpk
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
    · have hpk : (2*k+1).Prime := by
        apply primeIndex 14 13 15 (by decide) (by decide) k
        change (orbit 14 k).1.Prime
        simpa [hk] using hp
      have hklarge : 1 < k := by
        by_contra! hkshort
        interval_cases k
        · exact (by decide : ¬ Nat.Prime (2*0+1)) hpk
        · exact hr rfl
      apply h2 k hklarge hpk
      change (orbit 14 k).1.Prime ∧ (orbit 14 k).2.Prime
      simpa [hk] using And.intro hp hq

end OMA.R_oeis_a225835_R1
