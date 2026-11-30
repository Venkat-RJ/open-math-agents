import OMAStatements.S_oeis_a235146

namespace A235146Bridge
open OMA.S_oeis_a235146

def Base (p : ℕ) : Prop :=
  p = 2 ∨ (revbits p).Prime ∧ revbits p ≠ 2 ∧ revbits (revbits p) = p

def Good : ℕ → ℕ → Prop
  | 0, p => Base p
  | h+1, p => Base p ∨ ∀ q ∈ (revbits p).primeFactors, Good h q

instance (p : ℕ) : Decidable (Base p) := by unfold Base; infer_instance

instance goodDecidable : (h p : ℕ) → Decidable (Good h p)
  | 0, p => inferInstanceAs (Decidable (Base p))
  | h+1, p => by
    letI (q : ℕ) : Decidable (Good h q) := goodDecidable h q
    change Decidable (Base p ∨ ∀ q ∈ (revbits p).primeFactors, Good h q)
    infer_instance

theorem reversal_involutive {n : ℕ} (hn : Odd n) : revbits (revbits n) = n := by
  have hn' := Nat.odd_iff.mp hn
  have he : Nat.digits 2 n = 1 :: Nat.digits 2 (n/2) := by
    rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n), hn']
  have rebuild : Nat.digits 2 (revbits n) = (Nat.digits 2 n).reverse := by
    unfold revbits
    apply Nat.digits_ofDigits 2 (by decide)
    · intro a ha
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
    · rw [he]
      simp
  unfold revbits
  change Nat.ofDigits 2 (Nat.digits 2 (revbits n)).reverse = n
  rw [rebuild, List.reverse_reverse, Nat.ofDigits_digits]

theorem base_of_rev_prime {p : ℕ} (hp : p.Prime) (hr : (revbits p).Prime) : Base p := by
  by_cases he : p = 2
  · exact Or.inl he
  have hrev := reversal_involutive (hp.odd_of_ne_two he)
  refine Or.inr ⟨hr, ?_, hrev⟩
  intro h
  rw [h] at hrev
  have h2 : revbits 2 = 1 := by decide +kernel
  rw [h2] at hrev
  exact hp.one_lt.ne hrev

theorem map_prime {p : ℕ} (hp : p.Prime) :
    A235027 p = if p = 2 then 2 else revbits p := by
  simp [A235027, hp.ne_zero, hp.primeFactors, hp.factorization_self]

theorem map_mul (a b : ℕ) : A235027 (a*b) = A235027 a * A235027 b := by
  by_cases ha : a = 0
  · simp [ha, A235027]
  by_cases hb : b = 0
  · simp [hb, A235027]
  simp only [A235027, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  rw [← Nat.prod_factorization_eq_prod_primeFactors, ← Nat.prod_factorization_eq_prod_primeFactors,
    ← Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)

def hom : ℕ →* ℕ where
  toFun := A235027
  map_one' := by simp [A235027]
  map_mul' := map_mul

def iterHom : ℕ → (ℕ →* ℕ)
  | 0 => MonoidHom.id ℕ
  | h+1 => hom.comp (iterHom h)

theorem iterHom_apply (h k : ℕ) : iterHom h k = A235027^[h] k := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change A235027 (iterHom h k) = _
    rw [ih, Function.iterate_succ_apply']

/-- A common period of two for all prime factors gives the same period
for their product, including arbitrary prime powers. -/
theorem combine (h k : ℕ)
    (hk : ∀ p ∈ k.primeFactors, A235027^[h+2] p = A235027^[h] p) :
    A235027^[h+2] k = A235027^[h] k := by
  by_cases h0 : k = 0
  · subst k
    have hz (j : ℕ) : A235027^[j] 0 = 0 :=
      Function.IsFixedPt.iterate (f := A235027) (x := 0) (by rfl) j
    simp only [hz]
  rw [← iterHom_apply, ← iterHom_apply]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [map_pow, map_pow, iterHom_apply, iterHom_apply, hk p hp]

theorem base_period {p : ℕ} (hp : p.Prime) (hb : Base p) : A235027^[2] p = p := by
  change A235027 (A235027 p) = p
  rcases hb with rfl | ⟨hr, hn, hi⟩
  · rw [map_prime Nat.prime_two]
    simp [map_prime Nat.prime_two]
  · by_cases h : p = 2
    · subst p
      simp [map_prime Nat.prime_two]
    · rw [map_prime hp, if_neg h, map_prime hr, if_neg hn, hi]

theorem period_of_good (h : ℕ) : ∀ k : ℕ, (∀ p ∈ k.primeFactors, Good h p) →
    A235027^[h+2] k = A235027^[h] k := by
  induction h with
  | zero =>
    intro k hk
    apply combine
    intro p hp
    exact base_period (Nat.prime_of_mem_primeFactors hp) (hk p hp)
  | succ h ih =>
    intro k hk
    apply combine
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    rcases hk p hp with hb | hg
    · rw [Function.iterate_add_apply]
      rw [base_period hprime hb]
    · by_cases he : p = 2
      · rw [Function.iterate_add_apply, base_period hprime (Or.inl he)]
      · have hh := ih (revbits p) hg
        rw [show h+1+2 = (h+2)+1 by omega, Function.iterate_succ_apply A235027 (h+2),
          Function.iterate_succ_apply A235027 h, map_prime hprime, if_neg he]
        exact hh

theorem preperiod_le (h k : ℕ) (hk : ∀ p ∈ k.primeFactors, Good h p) :
    A235145 k ≤ h := by
  apply Nat.sInf_le
  exact ⟨2, by decide, period_of_good h k hk⟩

theorem revbits_odd {n : ℕ} (hn : n ≠ 0) : Odd (revbits n) := by
  let L := Nat.digits 2 n
  have hL : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : L.getLast hL = 1 := by
    have hnz := Nat.getLast_digit_ne_zero 2 hn
    have hlt := Nat.digits_lt_base (by decide : 1 < 2) (L.getLast_mem (h := hL))
    change L.getLast hL ≠ 0 at hnz
    omega
  have he : L.reverse = 1 :: L.dropLast.reverse := by
    calc
      L.reverse = (L.dropLast ++ [L.getLast hL]).reverse :=
        congrArg List.reverse (List.dropLast_append_getLast hL).symm
      _ = 1 :: L.dropLast.reverse := by simp [hlast]
  change Odd (Nat.ofDigits 2 L.reverse)
  rw [he, Nat.ofDigits_cons]
  exact ⟨Nat.ofDigits 2 L.dropLast.reverse, by omega⟩

theorem revbits_lt_twice {n : ℕ} (hn : n ≠ 0) : revbits n < 2 * n := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 n).reverse)
      (by decide) (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at h
  exact h.trans_le (Nat.base_pow_length_digits_le' 0 n hn)

theorem bad_child {h p : ℕ} (hp : p.Prime) (hb : ¬ Good (h+1) p) :
    ∃ q ∈ (revbits p).primeFactors, q.Prime ∧ Odd q ∧ q < p ∧ ¬ Good h q := by
  have hnbase : ¬ Base p := fun h => hb (Or.inl h)
  have hnprime : ¬ (revbits p).Prime := hnbase ∘ base_of_rev_prime hp
  have trouble : ¬ ∀ q ∈ (revbits p).primeFactors, Good h q := fun h => hb (Or.inr h)
  push Not at trouble
  obtain ⟨q, hq, hbad⟩ := trouble
  have hprim := Nat.prime_of_mem_primeFactors hq
  obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hq
  have hod := revbits_odd hp.ne_zero
  have ht2 : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hlt : q < p := by
    have hle := Nat.mul_le_mul_left q ht2
    have hrev := revbits_lt_twice hp.ne_zero
    omega
  refine ⟨q, hq, hprim, hprim.odd_of_ne_two ?_, hlt, hbad⟩
  rintro rfl
  obtain ⟨j,hj⟩ := hod
  omega

theorem bad_factor {h k : ℕ} (hk : h < A235145 k) :
    ∃ p ∈ k.primeFactors, p.Prime ∧ p ≤ k ∧ ¬ Good h p := by
  by_contra! hn
  apply (not_le_of_gt hk)
  apply preperiod_le
  intro p hp
  exact hn p hp (Nat.prime_of_mem_primeFactors hp)
    (Nat.le_of_mem_primeFactors hp)

theorem revbits_bound {n k : ℕ} (h : n < 2^k) : revbits n < 2^k := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 2) n).2 h
  have hlt := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 n).reverse)
    (by decide) (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at hlt
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hl)

end A235146Bridge

/-!
# First occurrences in A235145

Antti Karttunen's OEIS entries A235145 and A235146 (January 2014) describe
the prime-factor count criterion for a cycle and the maximum rule for products.
These lemmas derive those properties for the project's orbit definition.
Consequently the least integer of any positive preperiod, whenever it exists,
is prime and its binary reversal is composite.

https://oeis.org/A235145
https://oeis.org/A235146
-/

namespace A235146Structure
open OMA.S_oeis_a235146 A235146Bridge ArithmeticFunction Function
open scoped ArithmeticFunction.Omega

private theorem map_one : A235027 1 = 1 := hom.map_one
private theorem map_zero : A235027 0 = 0 := rfl

private theorem large_prime_image {p : ℕ} (hp : p.Prime) : 1 < A235027 p := by
  rw [map_prime hp]
  split_ifs with h
  · decide
  · have hi := reversal_involutive (hp.odd_of_ne_two h)
    have ho := revbits_odd hp.ne_zero
    by_contra! low
    have h1 : revbits p = 1 := by rcases ho with ⟨a,ha⟩; omega
    rw [h1, show revbits 1 = 1 by decide] at hi
    exact hp.one_lt.ne hi

private theorem iter_mul (j a b : ℕ) :
    A235027^[j] (a*b) = A235027^[j] a * A235027^[j] b := by
  simp only [← iterHom_apply]
  exact (iterHom j).map_mul a b

/-- Replacing the prime factors can only increase their total number. Equality
means that every factor is already on a cycle of length one or two. -/
theorem factor_count (n : ℕ) : (n ≠ 0 → A235027 n ≠ 0) ∧ Ω n ≤ Ω (A235027 n) ∧
    (Ω n = Ω (A235027 n) → A235027^[2] n = n) := by
  induction n using Nat.recOnMul with
  | zero => simp [map_zero, iterate_succ_apply]
  | one => simp [map_one, iterate_succ_apply]
  | prime p hp =>
    have large := large_prime_image hp
    have pos := cardFactors_pos_iff_one_lt.mpr large
    refine ⟨fun _ => by omega, by rw [cardFactors_apply_prime hp]; omega, ?_⟩
    intro he
    have hm : (A235027 p).Prime :=
      cardFactors_eq_one_iff_prime.mp (he.symm.trans (cardFactors_apply_prime hp))
    apply base_period hp
    by_cases h : p = 2
    · exact Or.inl h
    · exact base_of_rev_prime hp (by simpa [map_prime hp,h] using hm)
  | mul a b ha hb =>
    by_cases haz : a = 0
    · subst a; simpa using ha
    by_cases hbz : b = 0
    · subst b; simpa using hb
    obtain ⟨han,hal,has⟩ := ha
    obtain ⟨hbn,hbl,hbs⟩ := hb
    rw [A235146Bridge.map_mul, cardFactors_mul haz hbz, cardFactors_mul (han haz) (hbn hbz)]
    refine ⟨fun _ => mul_ne_zero (han haz) (hbn hbz), by omega, ?_⟩
    intro he
    rw [iter_mul, has (by omega), hbs (by omega)]

private theorem iter_nonzero (h k : ℕ) (hk : k ≠ 0) : A235027^[h] k ≠ 0 := by
  induction h with
  | zero => exact hk
  | succ h ih => rw [iterate_succ_apply']; exact (factor_count _).1 ih

private theorem count_mono (k : ℕ) : Monotone (fun j : ℕ => Ω (A235027^[j] k)) :=
  monotone_nat_of_le_succ fun j => by
    rw [iterate_succ_apply']
    exact (factor_count _).2.1

private theorem all_good (h : ℕ) : ∀ p ≤ h, Nat.Prime p → Good h p := by
  induction h with
  | zero => intro p h hp; have := hp.two_le; omega
  | succ h ih =>
    intro p hbound hp
    by_contra bad
    obtain ⟨q, _, hq, _, hlt, hbad⟩ := bad_child hp bad
    exact hbad (ih q (by omega) hq)

/-- Every orbit reaches a cycle of length one or two. -/
theorem eventual (k : ℕ) : A235027^[k+2] k = A235027^[k] k :=
  period_of_good k k fun p hp => all_good k p (Nat.le_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hp)

private def hits (k : ℕ) : Set ℕ := {j | ∃ m : ℕ, 1 ≤ m ∧ A235027^[j+m] k = A235027^[j] k}

private theorem at_preperiod (k : ℕ) : A235145 k ∈ hits k :=
  Nat.sInf_mem (s := hits k) ⟨k, 2, by decide, eventual k⟩

/-- At time h the first repetition has already occurred in the sense of
preperiod precisely when the prime-factor count no longer increases. -/
theorem preperiod_le_iff (h k : ℕ) : A235145 k ≤ h ↔
    Ω (A235027^[h] k) = Ω (A235027 (A235027^[h] k)) := by
  constructor
  · intro bound
    obtain ⟨m,hm,hr⟩ := at_preperiod k
    let j := A235145 k
    have hj : Ω (A235027^[j] k) = Ω (A235027 (A235027^[j] k)) := by
      have h1 := count_mono k (show j+1 ≤ j+m by omega)
      change Ω (A235027^[j+1] k) ≤ Ω (A235027^[j+m] k) at h1
      rw [hr, iterate_succ_apply'] at h1
      exact ((factor_count _).2.1).antisymm h1
    have hc := (factor_count _).2.2 hj
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le bound
    have hrep : A235027^[h+2] k = A235027^[h] k := by
      have hh : A235027^[j+2] k = A235027^[j] k := by
        rw [Nat.add_comm j 2,iterate_add_apply]; exact hc
      change h = j + d at hd
      rw [show h+2 = d+(j+2) by omega, show h = d+j by omega,
          iterate_add_apply A235027 d (j+2), iterate_add_apply A235027 d j, hh]
    have h1 := count_mono k (show h+1 ≤ h+2 by omega)
    change Ω (A235027^[h+1] k) ≤ Ω (A235027^[h+2] k) at h1
    rw [hrep, iterate_succ_apply'] at h1
    exact ((factor_count _).2.1).antisymm h1
  · intro stable
    apply Nat.sInf_le (s := hits k)
    refine ⟨2, by decide, ?_⟩
    rw [Nat.add_comm h 2, iterate_add_apply]
    exact (factor_count _).2.2 stable

/-- The preperiod of a positive product is the larger of the two preperiods. -/
theorem preperiod_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    A235145 (a*b) = max (A235145 a) (A235145 b) := by
  have iff_le (h : ℕ) : A235145 (a*b) ≤ h ↔ max (A235145 a) (A235145 b) ≤ h := by
    rw [max_le_iff, preperiod_le_iff, preperiod_le_iff, preperiod_le_iff,
      iter_mul, A235146Bridge.map_mul, cardFactors_mul (iter_nonzero h a ha.ne') (iter_nonzero h b hb.ne'),
      cardFactors_mul ((factor_count _).1 (iter_nonzero h a ha.ne'))
        ((factor_count _).1 (iter_nonzero h b hb.ne'))]
    have h1 := (factor_count (A235027^[h] a)).2.1
    have h2 := (factor_count (A235027^[h] b)).2.1
    omega
  exact le_antisymm ((iff_le _).mpr le_rfl) ((iff_le _).mp le_rfl)

theorem positive_minimum {n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {x : ℕ | A235145 x = n} k) : k.Prime ∧ ¬ (revbits k).Prime := by
  have he : A235145 k = n := hk.1
  have hz : A235145 0 ≤ 0 := (preperiod_le_iff 0 0).mpr rfl
  have ho : A235145 1 ≤ 0 := (preperiod_le_iff 0 1).mpr (by simp [map_one])
  have large : 2 ≤ k := by by_contra! low; interval_cases k <;> omega
  have hp : k.Prime := by
    by_contra hnprime
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq large).mp hnprime
    have hprod : a*b ≠ 0 := by rw [hab]; omega
    have hpos1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
    have hpos2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod)
    have hh := preperiod_mul hpos1 hpos2
    rw [hab, he] at hh
    rcases le_total (A235145 a) (A235145 b) with h | h
    · rw [max_eq_right h] at hh
      have hbmin := hk.2 (show b ∈ {x : ℕ | A235145 x = n} from hh.symm)
      exact (Nat.not_le_of_lt hb) hbmin
    · rw [max_eq_left h] at hh
      have hamin := hk.2 (show a ∈ {x : ℕ | A235145 x = n} from hh.symm)
      exact (Nat.not_le_of_lt ha) hamin
  refine ⟨hp, ?_⟩
  intro hr
  have zero := preperiod_le 0 k (by
    intro q hq
    have eq : q = k := by simpa [hp.primeFactors] using hq
    exact eq ▸ base_of_rev_prime hp hr)
  omega

/-- The reversal has an actual proper prime factor; a first occurrence at
positive depth cannot be the exceptional stable prime 2. -/
theorem proper_factor_of_reversal {n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {x : ℕ | A235145 x = n} k) :
    ∃ q, q.Prime ∧ q ∣ revbits k ∧ q < revbits k := by
  obtain ⟨hp, hc⟩ := positive_minimum hn hk
  have hk2 : k ≠ 2 := by
    rintro rfl
    have he : A235145 2 = n := hk.1
    have hz : A235145 2 ≤ 0 := (preperiod_le_iff 0 2).mpr (by simp [map_prime Nat.prime_two])
    omega
  have hl : 1 < revbits k := by simpa only [map_prime hp, if_neg hk2] using large_prime_image hp
  exact ⟨_, Nat.minFac_prime (by omega), Nat.minFac_dvd _,
    (Nat.not_prime_iff_minFac_lt hl).mp hc⟩

end A235146Structure

/-! The recursive prime test used in the inverse search characterizes the
actual preperiod. Previously verified thresholds can therefore rule out
intermediate prime factors in a later search. -/
namespace A235146GoodCriterion
open OMA.S_oeis_a235146 A235146Bridge A235146Structure ArithmeticFunction Function
open scoped ArithmeticFunction.Omega

theorem shift_bound (h k : ℕ) :
    A235145 k ≤ h+1 ↔ A235145 (A235027 k) ≤ h := by
  simp only [preperiod_le_iff,iterate_succ_apply]

theorem good_iff {p : ℕ} (hp : p.Prime) (h : ℕ) :
    Good h p ↔ A235145 p ≤ h := by
  constructor
  · intro hg
    apply preperiod_le
    simpa [hp.primeFactors] using hg
  · induction h generalizing p with
    | zero =>
      intro hz
      have he := (preperiod_le_iff 0 p).mp hz
      change Ω p = Ω (A235027 p) at he
      have hprime := cardFactors_eq_one_iff_prime.mp (he.symm.trans (cardFactors_apply_prime hp))
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact base_of_rev_prime hp (by simpa [map_prime hp,h2] using hprime)
    | succ h ih =>
      intro hb
      by_cases h2 : p = 2
      · exact Or.inl (Or.inl h2)
      have hnext := (shift_bound h p).mp hb
      rw [map_prime hp,if_neg h2] at hnext
      right
      intro q hq
      have hprime := Nat.prime_of_mem_primeFactors hq
      obtain ⟨t,ht⟩ := Nat.dvd_of_mem_primeFactors hq
      have hnonzero : revbits p ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
      have htpos : 0 < t := by
        apply Nat.pos_of_ne_zero
        rintro rfl
        exact hnonzero (ht.trans (Nat.mul_zero q))
      rw [ht,preperiod_mul hprime.pos htpos] at hnext
      exact ih hprime ((le_max_left _ _).trans hnext)

/-- For a transient prime, one application of the map uses exactly one
unit of preperiod. -/
theorem first_step {p : ℕ} (hp : p.Prime) (hb : ¬ Base p) :
    A235145 p = A235145 (A235027 p) + 1 := by
  have hpos : 0 < A235145 p := by
    by_contra! h
    exact hb ((good_iff hp 0).mpr h)
  have hupper := (shift_bound (A235145 (A235027 p)) p).mpr le_rfl
  have hlower := (shift_bound (A235145 p-1) p).mp (by omega)
  omega

end A235146GoodCriterion

namespace A235146ReverseThree
open OMA.S_oeis_a235146

private theorem reversed_binary_mod_three (l : List ℕ) :
    ((Nat.ofDigits 2 l.reverse : ℕ) : ZMod 3) * 2 =
      2^l.length * ((Nat.ofDigits 2 l : ℕ) : ZMod 3) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    simp only [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_nil, mul_zero, add_zero,
      List.length_reverse, Nat.ofDigits_cons, List.length_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hfour : (4 : ZMod 3) = 1 := by decide
    calc
      _ = ((Nat.ofDigits 2 l.reverse : ℕ) : ZMod 3) * 2 + 2^l.length*2*(a : ZMod 3) := by ring
      _ = 2^l.length*((Nat.ofDigits 2 l : ℕ) : ZMod 3) * 1 + 2^l.length*2*(a : ZMod 3) := by rw [ih, mul_one]
      _ = 2^l.length*((Nat.ofDigits 2 l : ℕ) : ZMod 3) * 4 + 2^l.length*2*(a : ZMod 3) := by rw [hfour]
      _ = _ := by ring

/-- Reversal preserves binary alternation up to sign modulo three. -/
theorem three_dvd_revbits_iff (n : ℕ) : 3 ∣ revbits n ↔ 3 ∣ n := by
  have he := reversed_binary_mod_three (Nat.digits 2 n)
  simp only [Nat.ofDigits_digits] at he
  change (revbits n : ZMod 3) * 2 = 2^(Nat.digits 2 n).length * (n : ZMod 3) at he
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have h₂ : (2 : ZMod 3) ≠ 0 := by decide
  constructor
  · intro h
    rw [h, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ h₂)
  · intro h
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right h₂

theorem cofactor_ge_five {p q c : ℕ} (hp : p.Prime) (he : revbits p = q*c)
    (hc : 3 ≤ c) (ho : c % 2 = 1) (hq : q.Prime) : 5 ≤ c := by
  by_contra! h
  have hc3 : c = 3 := by omega
  have hd : 3 ∣ revbits p := by rw [he, hc3]; exact dvd_mul_left 3 q
  have hdp := (three_dvd_revbits_iff p).1 hd
  have hp3 : p = 3 := by rcases (Nat.dvd_prime hp).1 hdp with h | h <;> omega
  have hr3 : revbits 3 = 3 := by decide
  have hq2 := hq.two_le
  rw [hp3, hr3, hc3] at he
  omega

end A235146ReverseThree

/-! Positive preperiods first occur at primes, as noted in OEIS A235146.
Reversal modulo three gives a quantitative separation between successive
record inputs. The statements apply to any attained preperiods. -/
namespace A235146RecordGrowth
open OMA.S_oeis_a235146 A235146Bridge A235146GoodCriterion

private theorem prime_child {p d : ℕ} (hp : p.Prime) (h : d + 1 < A235145 p) :
    ∃ q : ℕ, q.Prime ∧ d + 1 ≤ A235145 q ∧ 5*q ≤ revbits p := by
  have bad : ¬ Good (d+1) p := fun hg => (not_le_of_gt h) ((good_iff hp _).mp hg)
  obtain ⟨q,hq,hprime,_,_,hbad⟩ := bad_child hp bad
  obtain ⟨c,hc⟩ := Nat.dvd_of_mem_primeFactors hq
  have odd_c := (Nat.odd_mul.mp (hc ▸ revbits_odd hp.ne_zero)).2
  have ne_one : c ≠ 1 := by
    rintro rfl
    exact bad (Or.inl (base_of_rev_prime hp (by simpa [hc] using hprime)))
  have c5 := A235146ReverseThree.cofactor_ge_five hp hc
    (by have := Nat.odd_iff.mp odd_c; omega) (Nat.odd_iff.mp odd_c) hprime
  have hqtime : ¬ A235145 q ≤ d := fun hqle => hbad ((good_iff hprime d).mpr hqle)
  exact ⟨q,hprime,by omega,by rw [hc, Nat.mul_comm 5]; exact Nat.mul_le_mul_left q c5⟩

private theorem exact_prime_below_prime (d p : ℕ) (hp : p.Prime) (h : d+1 ≤ A235145 p) :
    ∃ q ≤ p, q.Prime ∧ A235145 q = d+1 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases he : A235145 p = d+1
    · exact ⟨p,le_rfl,hp,he⟩
    obtain ⟨q,hq,hdepth,hbound⟩ := prime_child hp (by omega : d+1 < A235145 p)
    have hrev := revbits_lt_twice hp.ne_zero
    have hlt : q < p := by omega
    obtain ⟨r,hr,hrprime,hrtime⟩ := ih q hlt hq hdepth
    exact ⟨r,hr.trans hlt.le,hrprime,hrtime⟩

theorem exact_prime_below {k d : ℕ} (h : d+1 ≤ A235145 k) :
    ∃ q ≤ k, q.Prime ∧ A235145 q = d+1 := by
  obtain ⟨p,_,hp,hpk,hbad⟩ := bad_factor (by omega : d < A235145 k)
  have hh : ¬ A235145 p ≤ d := fun hle => hbad ((good_iff hp _).mpr hle)
  obtain ⟨q,hq,hprime,hdepth⟩ := exact_prime_below_prime d p hp (by omega)
  exact ⟨q,hq.trans hpk,hprime,hdepth⟩

private theorem witness {a b d : ℕ} (ha : IsLeast {k : ℕ | A235145 k = d+1} a)
    (hb : d+1 < A235145 b) : ∃ p ≤ b, p.Prime ∧ 5*a ≤ revbits p := by
  obtain ⟨p,_,hp,hpb,hbad⟩ := bad_factor hb
  have hh : ¬ A235145 p ≤ d+1 := fun hle => hbad ((good_iff hp _).mpr hle)
  obtain ⟨q,_,ht,h5⟩ := prime_child hp (by omega : d+1 < A235145 p)
  obtain ⟨r,hr,_,hrt⟩ := exact_prime_below ht
  have har : a ≤ r := ha.2 hrt
  exact ⟨p,hpb,hp,by omega⟩

/-- If a is the first input of positive preperiod d+1, every input b taking
longer satisfies b > 5a/2. In particular this applies to the next record. -/
theorem record_growth {a b d : ℕ} (ha : IsLeast {k : ℕ | A235145 k = d+1} a)
    (hb : d+1 < A235145 b) : 5*a < 2*b := by
  obtain ⟨p,hpb,hp,h5⟩ := witness ha hb
  have hrev := revbits_lt_twice hp.ne_zero
  omega

/-- The next record's bit width can also be bounded directly from five times
the preceding record. This is sharper when the earlier record lies near the
upper end of its bit width. -/
theorem record_binary_threshold {a b d : ℕ} (ha : IsLeast {k : ℕ | A235145 k = d+1} a)
    (hb : d+1 < A235145 b) : 5*a < 2^(b.log2+1) := by
  obtain ⟨p,hpb,hp,h5⟩ := witness ha hb
  have hpos : b ≠ 0 := by have := hp.pos; omega
  have small : b < 2^(b.log2+1) := (Nat.log2_lt hpos).mp (by omega)
  exact h5.trans_lt (revbits_bound (hpb.trans_lt small))

theorem record_bit_gap {a b d : ℕ} (ha : IsLeast {k : ℕ | A235145 k = d+1} a)
    (hb : d+1 < A235145 b) : a.log2+2 ≤ b.log2 := by
  have hpow : 2^a.log2 ≤ a := (Nat.le_log2 (A235146Structure.positive_minimum (by omega) ha).1.ne_zero).mp le_rfl
  have hupper := record_binary_threshold ha hb
  by_contra! h
  have hle : 2^(b.log2+1) ≤ 2^(a.log2+2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hex : 2^(a.log2+2) = 2^a.log2*4 := by rw [pow_add]; rfl
  rw [hex] at hle
  omega

end A235146RecordGrowth
