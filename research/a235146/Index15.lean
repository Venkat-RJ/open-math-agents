import OMAStatements.S_oeis_a235146

/-! The least input of preperiod fifteen in A235145 is 56805452899997. Its binary reversal is smaller.
Sources: https://oeis.org/A235145 and https://oeis.org/A235146
Credit: @Venkat-RJ
-/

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
Every prime failing the sufficient preperiod bound generates an inverse
chain. Filtering these chains gives a finite criterion for the disproof.
-/

namespace A235146StableSeed

open OMA.S_oeis_a235146 A235146Bridge

inductive UnstableChain : ℕ → ℕ → Prop
  | base {p : ℕ} (hp : p.Prime) (hlo : 19 ≤ p) (unstable : ¬ (revbits p).Prime) : UnstableChain 0 p
  | step {d p q c : ℕ} (hp : p.Prime)
      (hrev : revbits (q*c) = p) (heq : revbits p = q*c)
      (hc : 3 ≤ c) (hod : c % 2 = 1) (prev : UnstableChain d q) :
      UnstableChain (d+1) p

theorem of_bad {h p : ℕ} (hp : p.Prime) (hn : ¬ Good h p) : UnstableChain h p := by
  induction h generalizing p with
  | zero =>
    apply UnstableChain.base hp ?_ (fun h => hn (base_of_rev_prime hp h))
    by_contra! low
    have small : ∀ i : Fin 19, i.val.Prime → Base i.val := by decide
    exact hn (small ⟨p,low⟩ hp)
  | succ h ih =>
    obtain ⟨q,hq,hprime,_,_,hbad⟩ := bad_child hp hn
    obtain ⟨c,hc⟩ := Nat.dvd_of_mem_primeFactors hq
    have hbase : ¬ Base p := fun h => hn (Or.inl h)
    have hpodd : Odd p := hp.odd_of_ne_two (fun e => hbase (Or.inl e))
    have hcodd : Odd c := by
      have hodd := revbits_odd hp.ne_zero
      rw [hc] at hodd
      exact (Nat.odd_mul.mp hodd).2
    have hc1 : c ≠ 1 := by
      intro e
      rw [e,mul_one] at hc
      exact hbase (base_of_rev_prime hp (by simpa only [hc] using hprime))
    refine UnstableChain.step hp ?_ hc (by have := Nat.odd_iff.mp hcodd; omega)
      (Nat.odd_iff.mp hcodd) (ih hprime hbad)
    rw [← hc]
    exact reversal_involutive hpodd

end A235146StableSeed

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

/-!
# Forty-bit binary reversal

Reverse five bytes using the table from the 27-bit A235146 certificate, then
drop the trailing padding. The final theorem connects that computation directly
to the project's binary-digit definition, including at zero.
-/

namespace A235146WideReverse
open OMA.S_oeis_a235146

/-- Low w bits in reverse order, including any leading zero padding. -/
def fixed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => n % 2 * 2^w + fixed w (n/2)

-- Entry i is the eight-bit reversal of i, stored in bits 8i through 8i+7.
def byteTable : ℕ := 0xff7fbf3fdf5f9f1fef6faf2fcf4f8f0ff777b737d7579717e767a727c7478707fb7bbb3bdb5b9b1beb6bab2bcb4b8b0bf373b333d3539313e363a323c3438303fd7dbd3ddd5d9d1ded6dad2dcd4d8d0df575b535d5559515e565a525c5458505f979b939d9599919e969a929c9498909f171b131d1519111e161a121c1418101fe7ebe3ede5e9e1eee6eae2ece4e8e0ef676b636d6569616e666a626c6468606fa7aba3ada5a9a1aea6aaa2aca4a8a0af272b232d2529212e262a222c2428202fc7cbc3cdc5c9c1cec6cac2ccc4c8c0cf474b434d4549414e464a424c4448404f878b838d8589818e868a828c8488808f070b030d0509010e060a020c0408000

def byte (n : ℕ) : ℕ := (byteTable >>> (8 * (n % 256))) % 256

def word (n : ℕ) : ℕ :=
  byte n * 4294967296 + byte (n / 256) * 16777216 +
    byte (n / 65536) * 65536 + byte (n / 16777216) * 256 +
    byte (n / 4294967296)

def reverse (n : ℕ) : ℕ := word n >>> (39 - n.log2)

private theorem fixed_mod (w n : ℕ) : fixed w (n % 2^w) = fixed w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [fixed, pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ih]

private theorem byte_eq (n : ℕ) : byte n = fixed 8 n := by
  have table_ok : ∀ i : Fin 256, byte i.val = fixed 8 i.val := by decide +kernel
  have he := table_ok ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  simpa only [byte, Nat.mod_mod, show (256 : ℕ) = 2^8 by decide, fixed_mod] using he

private theorem fixed_add (a b n : ℕ) :
    fixed (a+b) n = fixed a n * 2^b + fixed b (n / 2^a) := by
  induction a generalizing n with
  | zero => simp [fixed]
  | succ a ih =>
    rw [Nat.succ_add, fixed, ih, fixed, Nat.div_div_eq_div_mul, pow_add]
    rw [pow_succ' 2 a]
    ring

private theorem word_eq (n : ℕ) : word n = fixed 40 n := by
  unfold word
  simp only [byte_eq]
  rw [show 40 = 8 + 32 by decide, fixed_add 8 32,
      show 32 = 8 + 24 by decide, fixed_add 8 24,
      show 24 = 8 + 16 by decide, fixed_add 8 16,
      show 16 = 8 + 8 by decide, fixed_add 8 8]
  norm_num [Nat.div_div_eq_div_mul]
  omega

private theorem fixed_digits (l : List ℕ) (hl : ∀ a ∈ l, a < 2) :
    fixed l.length (Nat.ofDigits 2 l) = Nat.ofDigits 2 l.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    have htail : ∀ b ∈ l, b < 2 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, fixed, Nat.ofDigits_cons, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
    rw [show (a + 2 * Nat.ofDigits 2 l) % 2 = a by omega,
        show (a + 2 * Nat.ofDigits 2 l) / 2 = Nat.ofDigits 2 l by omega, ih htail]
    ring

private theorem fixed_zero (w : ℕ) : fixed w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [fixed, ih]

theorem reverse_eq {n : ℕ} (h : n < 2^40) : reverse n = revbits n := by
  by_cases h0 : n = 0
  · subst n; decide +kernel
  let L := (Nat.digits 2 n).length
  have hL : L ≤ 40 := (Nat.digits_length_le_iff (by decide : 1 < 2) n).2 h
  have he : fixed L n = revbits n := by
    have t := fixed_digits (Nat.digits 2 n) (fun _ ha => Nat.digits_lt_base (by decide) ha)
    simpa only [L, revbits, Nat.ofDigits_digits] using t
  have hp : n / 2^L = 0 := Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b := 2) (m := n) (by decide))
  have hshift : 40 - L = 39 - n.log2 := by
    dsimp [L]
    rw [Nat.length_digits 2 n (by decide) h0, Nat.log2_eq_log_two]
    omega
  unfold reverse
  rw [word_eq, show 40 = L + (40-L) by omega, fixed_add, hp, fixed_zero, add_zero,
      hshift, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity), he]

/-- Reverse a six-byte word, including leading zero padding. -/
def word48 (n : ℕ) : ℕ := byte n * 1099511627776 + word (n / 256)

def reverse48 (n : ℕ) : ℕ := word48 n >>> (47 - n.log2)

private theorem word48_eq (n : ℕ) : word48 n = fixed 48 n := by
  rw [word48, byte_eq, word_eq, show 48 = 8 + 40 by decide, fixed_add 8 40]
  rfl

theorem reverse48_eq {n : ℕ} (h : n < 2^48) : reverse48 n = revbits n := by
  by_cases h0 : n = 0
  · subst n; decide +kernel
  let L := (Nat.digits 2 n).length
  have hL : L ≤ 48 := (Nat.digits_length_le_iff (by decide : 1 < 2) n).2 h
  have he : fixed L n = revbits n := by
    have t := fixed_digits (Nat.digits 2 n) (fun _ ha => Nat.digits_lt_base (by decide) ha)
    simpa only [L, revbits, Nat.ofDigits_digits] using t
  have hp : n / 2^L = 0 := Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b := 2) (m := n) (by decide))
  have hshift : 48 - L = 47 - n.log2 := by
    dsimp [L]
    rw [Nat.length_digits 2 n (by decide) h0, Nat.log2_eq_log_two]
    omega
  unfold reverse48
  rw [word48_eq, show 48 = L + (48-L) by omega, fixed_add, hp, fixed_zero, add_zero,
      hshift, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity), he]

end A235146WideReverse

namespace A235146Enumeration

def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def wheel : ℕ := 2305567963945518424753102147331756070

def possible (p : ℕ) : Bool :=
  if p ≤ 97 then smallPrimes.contains p else p.gcd wheel == 1

theorem possible_of_prime {p : ℕ} (hp : p.Prime) : possible p = true := by
  unfold possible
  split_ifs with h
  · have small : ∀ i : Fin 98, i.val.Prime → smallPrimes.contains i.val = true := by decide +kernel
    exact small ⟨p, by omega⟩ hp
  · apply beq_iff_eq.mpr
    change p.Coprime wheel
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hfact : wheel ∣ (97 : ℕ).factorial := by decide +kernel
    have := hp.dvd_factorial.mp (hd.trans hfact)
    omega

/-- A bounded universal test. Its two halves have logarithmic stack depth. -/
def allBlock (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => test start
  | h+1, start => allBlock test h start && allBlock test h (start+2^h)

theorem of_allBlock {test : ℕ → Bool} {h start : ℕ}
    (hall : allBlock test h start = true) {i : ℕ} (lo : start ≤ i) (hi : i < start+2^h) :
    test i = true := by
  induction h generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    have : start = i := by omega
    simpa only [allBlock, this] using hall
  | succ h ih =>
    simp only [allBlock, Bool.and_eq_true] at hall
    obtain ⟨l,r⟩ := hall
    rw [pow_succ] at hi
    by_cases hleft : i < start + 2^h
    · exact ih l lo hleft
    · exact ih r (by omega) (by omega)

/-- Test precisely the initial segment of length n using binary blocks. -/
def allBefore (test : ℕ → Bool) (n : ℕ) : Bool :=
  allBlock (fun i => i ≥ n || test i) n.log2.succ 0

theorem of_allBefore {test : ℕ → Bool} {n i : ℕ}
    (h : allBefore test n = true) (hi : i < n) : test i = true := by
  have b := of_allBlock (h := n.log2.succ) (start := 0) h (i := i) (by omega)
    (by have x : n < 2^(n.log2.succ) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega); omega)
  simpa [show ¬ i ≥ n by omega] using b

/-- After removing r nonlinear prime-factor steps from a 27-bit input,
the next composite reversal has at most 27-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 133819378 else (2^(29-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(27-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Enumeration

/-! A bounded primality test for the reversed prime seeds. For large candidates
the GCD with 997! checks all possible small prime divisors at once. -/
namespace A235146SeedPrime

def product : ℕ := 0xb5a549a6a57b292aeb01c3f8e80c3042a152bc39b798f644f4b02e6cd69d46c28cb7f101bbb5c222196939aa540890a7a4fb76667ef6ba95c7c7626e728717de3398aef12b289c1c683fe1df011c277e55395b43508ffdaf99dbbbe5906f3f47baa48e77eb3314828ea649c6816e39dbc2023da1117a766aa5f4b25fa68fe97ca6a133e921ee08778cb0c29f7a699cd16fb36e31680756bc7c1a829affae91c69929e778b0ecaa4be1e3a6ea9472baf87b02304c5a64107708c02df13af397fad5e78ea48cf00576f1dbb4fd6ae62907388b4eb5ac90ae3050517bbd1cd377b73edc9a2269e4b52890aec15c4a6da186c88c8e7c50460323947f7d13a98bbbc1d835f3367cc7ad4e3ee25792e55e4151fad7d426a7332a98579615762c8f61282fa6d87ab06aec30c4bc7e9f24505377df967bcc201c1a64900b8bd543ea3028696ec8e5911c22a2a16bcc12c7c393d47f31ef5f8d0e4b299ae1c865be12a27a58d5a5e2bf1312066f02ce64770ff1cce4c21e292eca5fc29b0c084e86c3564ef054119d123a390d4179613abe59198de781685f16eb241b0237536b76358374d3dc34b745aeeb71ae0f65cddc6fafc5320b863c3d3d68d0563b760dfc4df81b6396f2d6c280374ef7fc2a4b25e97c051260b86cfb6e5586cf904b5064101801a1f843d7c46f68e75cda339602ce17d069592deae1b6e6e83d9f17085c8aaa60b630f6a8e1e21248a30e12d0a7dfadb22348c35105023636429e2fb1abc12b30b9d2f48f404de52acc0f4926a61d93d4ea2bbc39348129439e26cdb72fcbb04f28d23987e17357a34b7f2f238e281093e8de1e80369c2065edfbe018201992c35ddd5f5b953809006129bf263e9e6b94871c34c58168e9a892a69084c8593a2f1f8863f5e07d9d54c64bf3af3a95a47e652fa3feaa9cd833369041109e74304b0fa57f36af4c1e8e2ee43b1aaffe1bb797bf6e45f62f05c40fe5d22c9fe5d02774a52e01e95bb9edc3f63443deb562421a2064e7652e8fad51cfb92c2b507b5e114ad0ab59b41291307d5f6bbad651c7b85c5625aae1adc3429fb71e400e49e49bb3fadddc2b80d734d1822d08b8c9813c68459f509f0b5b3a03e42b7093f63f9f61a29b91fbcbf9f532b01176ffa177f58bc9f365009bf795a8e0ef95de2d54da5332773fe27a33d2b09f1efd6d7e81d450bcc5e8c6a1eeef3d812115113688620d4ce2aa804753e91b241b5ecb971e0c22a6f11740a32450e4df3df88ab9e5afada0d09001fb857088f0af8f6b364f0e319d9739b136d8d70bc5e9c3995821c7694673576ee6930caae40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem product_eq : product = (997:ℕ).factorial := by decide +kernel

def passes (p : ℕ) : Bool :=
  if p ≤ 997 then decide p.Prime else p.gcd product == 1

theorem prime_of_passes {p : ℕ} (hi : p ≤ 997^2) (ok : passes p = true) : p.Prime := by
  by_cases small : p ≤ 997
  · simpa [passes,small] using ok
  · have hg : p.gcd product = 1 := by simpa [passes,small] using ok
    by_contra hn
    have sq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have bound : p.minFac ≤ 997 := by
      by_contra! high
      have lower := Nat.pow_le_pow_left (show 998 ≤ p.minFac by omega) 2
      omega
    have hprime := Nat.minFac_prime (by omega : p ≠ 1)
    have hd : p.minFac ∣ product := product_eq ▸ hprime.dvd_factorial.mpr bound
    exact hprime.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) hd)

end A235146SeedPrime

namespace A235146Orbit
open Function OMA.S_oeis_a235146

private theorem shift_two {α : Type*} {f : α → α} {x : α} {j t : ℕ}
    (eq : f^[j+2] x = f^[j] x) (le : j ≤ t) : f^[t+2] x = f^[t] x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
  rw [show t+2 = k+(j+2) by omega, show t = k+j by omega,
    iterate_add_apply, eq, iterate_add_apply]

/-- Once an orbit repeats at distance two, the first such index is its
preperiod, even when arbitrary positive periods are allowed in the definition. -/
theorem exact_preperiod {x d : ℕ}
    (stable : A235027^[d+1+2] x = A235027^[d+1] x)
    (previous : A235027^[d+2] x ≠ A235027^[d] x) : A235145 x = d+1 := by
  let S := {i : ℕ | ∃ m : ℕ, 1 ≤ m ∧ A235027^[i+m] x = A235027^[i] x}
  change sInf S = d+1
  have mem : d+1 ∈ S := ⟨2, by decide, stable⟩
  apply le_antisymm (Nat.sInf_le mem)
  let j := sInf S
  obtain ⟨m, hm, he⟩ := Nat.sInf_mem (s := S) ⟨d+1, mem⟩
  change A235027^[j+m] x = A235027^[j] x at he
  change d+1 ≤ j
  by_contra! hj
  have fixed : A235027^[m] (A235027^[j] x) = A235027^[j] x := by
    rw [← iterate_add_apply, Nat.add_comm]
    exact he
  have again : A235027^[j+m*(d+1)] x = A235027^[j] x := by
    rw [Nat.add_comm, iterate_add_apply, iterate_mul, iterate_fixed fixed]
  have late : d+1 ≤ j+m*(d+1) := by nlinarith
  have atJ := shift_two stable late
  rw [Nat.add_comm (j+m*(d+1)) 2, iterate_add_apply, again] at atJ
  have two : A235027^[j+2] x = A235027^[j] x := by
    rw [Nat.add_comm j 2, iterate_add_apply]
    exact atJ
  exact previous (shift_two two (by omega))

end A235146Orbit

/-! Exact preperiods of input integers under the OEIS A235027 map.
The separate inverse search computes candidate record minima. -/

namespace A235146RecordOrbits
open OMA.S_oeis_a235146 Function

namespace N56805452899997

private theorem primeCons {p : ℕ} {fs : List ℕ} (hp : p.Prime)
    (hfs : ∀ q ∈ fs, Nat.Prime q) : ∀ q ∈ p :: fs, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hfs q h

private theorem primeNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem binary_pow (n : ℕ) {M : Type*} [Monoid M] (a : M) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec, npowBinRec.go]
  | succ n ih => rw [npowBinRec_succ, pow_succ, ih]

private theorem lucas (n a : ℕ) (fs : List ℕ) (hv : fs.prod = n-1)
    (full : npowBinRec (n-1) (a : ZMod n) = 1)
    (tests : fs.all (fun q => decide (npowBinRec ((n-1)/q) (a : ZMod n) ≠ 1)) = true)
    (primes : ∀ q ∈ fs, Nat.Prime q) : n.Prime := by
  apply lucas_primality n a ((binary_pow _ _).symm.trans full)
  intro q hq hd
  rw [← hv] at hd
  obtain ⟨f, hf, hdiv⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f hf)).mp hdiv
  rw [← binary_pow]
  exact of_decide_eq_true (List.all_eq_true.mp tests q hf)


private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p4231 : Nat.Prime 4231 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p25253 : Nat.Prime 25253 :=
  lucas 25253 2 [2, 2, 59, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p59 (primeCons p107 primeNil))))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p311 : Nat.Prime 311 := by norm_num

private theorem p80239 : Nat.Prime 80239 :=
  lucas 80239 3 [2, 3, 43, 311] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p43 (primeCons p311 primeNil))))

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p671467 : Nat.Prime 671467 :=
  lucas 671467 2 [2, 3, 17, 29, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p29 (primeCons p227 primeNil)))))

private theorem p1931 : Nat.Prime 1931 := by norm_num

private theorem p127447 : Nat.Prime 127447 :=
  lucas 127447 3 [2, 3, 11, 1931] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p1931 primeNil))))

private theorem p3823411 : Nat.Prime 3823411 :=
  lucas 3823411 2 [2, 3, 5, 127447] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p127447 primeNil))))

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p643 : Nat.Prime 643 := by norm_num

private theorem p21793843 : Nat.Prime 21793843 :=
  lucas 21793843 2 [2, 3, 3, 7, 269, 643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p269 (primeCons p643 primeNil))))))

private theorem p868957 : Nat.Prime 868957 :=
  lucas 868957 2 [2, 2, 3, 11, 29, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p29 (primeCons p227 primeNil))))))

private theorem p133819379 : Nat.Prime 133819379 :=
  lucas 133819379 2 [2, 7, 11, 868957] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p11 (primeCons p868957 primeNil))))

private theorem p2003 : Nat.Prime 2003 := by norm_num

private theorem p1811 : Nat.Prime 1811 := by norm_num

private theorem p10867 : Nat.Prime 10867 :=
  lucas 10867 2 [2, 3, 1811] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p1811 primeNil)))

private theorem p5789915867 : Nat.Prime 5789915867 :=
  lucas 5789915867 2 [2, 7, 19, 2003, 10867] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p19 (primeCons p2003 (primeCons p10867 primeNil)))))

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p108961 : Nat.Prime 108961 :=
  lucas 108961 7 [2, 2, 2, 2, 2, 3, 5, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p227 primeNil))))))))

private theorem p51503685481 : Nat.Prime 51503685481 :=
  lucas 51503685481 7 [2, 2, 2, 3, 3, 5, 13, 101, 108961] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p13 (primeCons p101 (primeCons p108961 primeNil)))))))))

private theorem p2081 : Nat.Prime 2081 := by norm_num

private theorem p6701 : Nat.Prime 6701 := by norm_num

private theorem p120619 : Nat.Prime 120619 :=
  lucas 120619 10 [2, 3, 3, 6701] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p6701 primeNil))))

private theorem p502016279 : Nat.Prime 502016279 :=
  lucas 502016279 7 [2, 2081, 120619] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2081 (primeCons p120619 primeNil)))

private theorem p189762153463 : Nat.Prime 189762153463 :=
  lucas 189762153463 3 [2, 3, 3, 3, 7, 502016279] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p502016279 primeNil))))))

private theorem p5167 : Nat.Prime 5167 := by norm_num

private theorem p1601 : Nat.Prime 1601 := by norm_num

private theorem p268969 : Nat.Prime 268969 :=
  lucas 268969 33 [2, 2, 2, 3, 7, 1601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p1601 primeNil))))))

private theorem p875550578491 : Nat.Prime 875550578491 :=
  lucas 875550578491 2 [2, 3, 3, 5, 7, 5167, 268969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p5167 (primeCons p268969 primeNil)))))))

private theorem p3491 : Nat.Prime 3491 := by norm_num

private theorem p14419 : Nat.Prime 14419 :=
  lucas 14419 2 [2, 3, 3, 3, 3, 89] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p89 primeNil))))))

private theorem p17014421 : Nat.Prime 17014421 :=
  lucas 17014421 3 [2, 2, 5, 59, 14419] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p59 (primeCons p14419 primeNil)))))

private theorem p3920224684927 : Nat.Prime 3920224684927 :=
  lucas 3920224684927 10 [2, 3, 11, 3491, 17014421] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p3491 (primeCons p17014421 primeNil)))))

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p4621 : Nat.Prime 4621 := by norm_num

private theorem p19087853797 : Nat.Prime 19087853797 :=
  lucas 19087853797 2 [2, 2, 3, 3, 3, 3, 11, 19, 61, 4621] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p19 (primeCons p61 (primeCons p4621 primeNil))))))))))

private theorem p458108491129 : Nat.Prime 458108491129 :=
  lucas 458108491129 37 [2, 2, 2, 3, 19087853797] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p19087853797 primeNil)))))

private theorem p56805452899997 : Nat.Prime 56805452899997 :=
  lucas 56805452899997 2 [2, 2, 31, 458108491129] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p458108491129 primeNil))))

private theorem mapped5 : A235027 5 = 5 := by
  rw [A235146Bridge.map_prime p5, if_neg (by decide)]
  decide

private theorem mapped7 : A235027 7 = 7 := by
  rw [A235146Bridge.map_prime p7, if_neg (by decide)]
  decide

private theorem mapped11 : A235027 11 = 13 := by
  rw [A235146Bridge.map_prime p11, if_neg (by decide)]
  decide

private theorem mapped13 : A235027 13 = 11 := by
  rw [A235146Bridge.map_prime p13, if_neg (by decide)]
  decide

private theorem mapped19 : A235027 19 = 25 := by
  rw [A235146Bridge.map_prime p19, if_neg (by decide)]
  decide

private theorem mapped89 : A235027 89 = 77 := by
  rw [A235146Bridge.map_prime p89, if_neg (by decide)]
  decide

private theorem mapped379 : A235027 379 = 445 := by
  rw [A235146Bridge.map_prime p379, if_neg (by decide)]
  decide

private theorem mapped4231 : A235027 4231 = 7201 := by
  rw [A235146Bridge.map_prime p4231, if_neg (by decide)]
  decide

private theorem mapped25253 : A235027 25253 = 21155 := by
  rw [A235146Bridge.map_prime p25253, if_neg (by decide)]
  decide

private theorem mapped80239 : A235027 80239 = 126265 := by
  rw [A235146Bridge.map_prime p80239, if_neg (by decide)]
  decide

private theorem mapped671467 : A235027 671467 = 882629 := by
  rw [A235146Bridge.map_prime p671467, if_neg (by decide)]
  decide

private theorem mapped3823411 : A235027 3823411 = 3357335 := by
  rw [A235146Bridge.map_prime p3823411, if_neg (by decide)]
  decide

private theorem mapped21793843 : A235027 21793843 = 26763877 := by
  rw [A235146Bridge.map_prime p21793843, if_neg (by decide)]
  decide

private theorem mapped133819379 : A235027 133819379 = 108969215 := by
  rw [A235146Bridge.map_prime p133819379, if_neg (by decide)]
  decide

private theorem mapped5789915867 : A235027 5789915867 = 7360065845 := by
  rw [A235146Bridge.map_prime p5789915867, if_neg (by decide)]
  decide

private theorem mapped51503685481 : A235027 51503685481 = 40529411069 := by
  rw [A235146Bridge.map_prime p51503685481, if_neg (by decide)]
  decide

private theorem mapped189762153463 : A235027 189762153463 = 257518427405 := by
  rw [A235146Bridge.map_prime p189762153463, if_neg (by decide)]
  decide

private theorem mapped875550578491 : A235027 875550578491 = 948810767315 := by
  rw [A235146Bridge.map_prime p875550578491, if_neg (by decide)]
  decide

private theorem mapped3920224684927 : A235027 3920224684927 = 4377752892455 := by
  rw [A235146Bridge.map_prime p3920224684927, if_neg (by decide)]
  decide

private theorem mapped56805452899997 : A235027 56805452899997 = 50962920904051 := by
  rw [A235146Bridge.map_prime p56805452899997, if_neg (by decide)]
  decide

private theorem step0 : A235027 56805452899997 = 50962920904051 := by
  exact mapped56805452899997

private theorem step1 : A235027 50962920904051 = 48155281817005 := by
  change A235027 (13*3920224684927) = _
  simp only [A235146Bridge.map_mul, mapped13, mapped3920224684927]

private theorem step2 : A235027 48155281817005 = 61672699875475 := by
  change A235027 (5*11*875550578491) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped11, mapped875550578491]

private theorem step3 : A235027 61672699875475 = 70817567536375 := by
  change A235027 (5*5*13*189762153463) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped13, mapped189762153463]

private theorem step4 : A235027 70817567536375 = 65860292987125 := by
  change A235027 (5*5*5*11*51503685481) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped11, mapped51503685481]

private theorem step5 : A235027 65860292987125 = 70840633758125 := by
  change A235027 (5*5*5*7*13*5789915867) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped5789915867]

private theorem step6 : A235027 70840633758125 = 80569113340625 := by
  change A235027 (5*5*5*5*7*11*11*133819379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped133819379]

private theorem step7 : A235027 80569113340625 = 70840636934375 := by
  change A235027 (5*5*5*5*5*7*13*13*21793843) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped21793843]

private theorem step8 : A235027 70840636934375 = 86881534796875 := by
  change A235027 (5*5*5*5*5*7*7*11*11*3823411) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped3823411]

private theorem step9 : A235027 86881534796875 = 81767302203125 := by
  change A235027 (5*5*5*5*5*5*7*7*13*13*671467) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped671467]

private theorem step10 : A235027 81767302203125 = 212387594453125 := by
  change A235027 (5*5*5*5*5*5*7*7*11*11*11*80239) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped80239]

private theorem step11 : A235027 212387594453125 = 107789683203125 := by
  change A235027 (5*5*5*5*5*5*5*7*7*13*13*13*25253) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped25253]

private theorem step12 : A235027 107789683203125 = 302816114453125 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*11*11*4231) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped4231]

private theorem step13 : A235027 302816114453125 = 283422412109375 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*13*13*13*19*379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped19, mapped379]

private theorem step14 : A235027 283422412109375 = 404750048828125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*7*7*11*11*11*89) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped89]

private theorem step15 : A235027 404750048828125 = 289791455078125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*7*7*7*11*13*13*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

private theorem step16 : A235027 289791455078125 = 404750048828125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*7*7*7*11*11*11*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

theorem preperiod : A235145 56805452899997 = 15 := by
  have h0 : A235027^[0] 56805452899997 = 56805452899997 := rfl
  have h1 : A235027^[1] 56805452899997 = 50962920904051 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 56805452899997 = 48155281817005 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 56805452899997 = 61672699875475 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 56805452899997 = 70817567536375 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 56805452899997 = 65860292987125 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 56805452899997 = 70840633758125 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 56805452899997 = 80569113340625 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 56805452899997 = 70840636934375 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 56805452899997 = 86881534796875 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 56805452899997 = 81767302203125 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 56805452899997 = 212387594453125 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 56805452899997 = 107789683203125 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  have h13 : A235027^[13] 56805452899997 = 302816114453125 := by
    rw [show 13 = 12+1 by rfl, iterate_succ_apply', h12, step12]
  have h14 : A235027^[14] 56805452899997 = 283422412109375 := by
    rw [show 14 = 13+1 by rfl, iterate_succ_apply', h13, step13]
  have h15 : A235027^[15] 56805452899997 = 404750048828125 := by
    rw [show 15 = 14+1 by rfl, iterate_succ_apply', h14, step14]
  have h16 : A235027^[16] 56805452899997 = 289791455078125 := by
    rw [show 16 = 15+1 by rfl, iterate_succ_apply', h15, step15]
  have h17 : A235027^[17] 56805452899997 = 404750048828125 := by
    rw [show 17 = 16+1 by rfl, iterate_succ_apply', h16, step16]
  apply A235146Orbit.exact_preperiod (d := 14)
  · exact h17.trans h15.symm
  · change A235027^[16] 56805452899997 ≠ A235027^[14] 56805452899997
    rw [h16, h14]
    decide

theorem transformed : A056539 56805452899997 = 50962920904051 := by decide

end N56805452899997

end A235146RecordOrbits

namespace A235146Index15
open A235146Enumeration (allBefore of_allBefore allBlock of_allBlock)

/-- The product of all primes at most 997. -/
def wheel : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
def possible (p : ℕ) : Bool :=
  if p ≤ 997 then A235146Enumeration.possible p else p.gcd wheel == 1

theorem possible_of_prime {p : ℕ} (hp : p.Prime) : possible p = true := by
  unfold possible
  split_ifs with h
  · exact A235146Enumeration.possible_of_prime hp
  · apply beq_iff_eq.mpr
    change p.Coprime wheel
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hfact : wheel ∣ (997 : ℕ).factorial := by decide +kernel
    have := hp.dvd_factorial.mp (hd.trans hfact)
    omega

/-- After removing r nonlinear prime-factor steps from a 46-bit input,
the next composite reversal has at most 46-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 56805452899996 else (2^(48-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(46-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index15

namespace A235146Index15
open A235146WideReverse

def candidates : List ℕ := [
  20151368660911, 21721421157859, 21889017612437, 22421914687429, 22847145880477,
  23497448704973, 25159577229271, 27281858660449, 27401170973437, 27484730682319,
  28365788535569, 29001280477867, 29869548935299, 31061551849127, 32803678913503,
  33573725926171, 35972756493979, 36110947470743, 36143909276311, 36688647435199,
  36851423430851, 37791803392657, 39110476879777, 39359091995989, 39386784146179,
  40812971582909, 40851563503343, 41374652783329, 41376941503181, 44274799955207,
  44783458666823, 45103158529367, 46448295640751, 46633481696587, 47167549493551,
  47178884340499, 47587147858199, 48870129655813, 49510334005757, 49518937278827,
  51430296857519, 51682564728911, 52187890714447, 52659864466511, 52896928056487,
  53058293101813, 54564153385271, 54709702439971, 55552935782363]

def leaf (p : ℕ) : Bool := candidates.contains p

def stable (p : ℕ) : Bool :=
  let x := reverse48 p
  decide (x ≤ 997^2) && A235146SeedPrime.passes x

theorem stable_false {p : ℕ} (bound : p < 2^48) (bad : ¬ (OMA.S_oeis_a235146.revbits p).Prime) :
    stable p = false := by
  cases ok : stable p with
  | false => rfl
  | true =>
    change (decide (reverse48 p ≤ 997^2) && A235146SeedPrime.passes (reverse48 p)) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨small, accepted⟩ := ok
    apply False.elim <| bad ?_
    rw [← reverse48_eq bound]
    exact A235146SeedPrime.prime_of_passes (of_decide_eq_true small) accepted

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 14 || !possible p || stable p || scan reverse48 leaf 14 p

end A235146Index15

namespace A235146Index15
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(46-2*r)-1)/q - 3)/2
  i ≥ count || (let p := reverse48 (q*(2*i+5))
                p > cap r || !possible p || scan reverse48 leaf r p)

abbrev seedBlock (h a : ℕ) := allBlock seed h a = true
abbrev edgeBlock (r q h a : ℕ) := allBlock (edge r q) h a = true
abbrev passed (r q : ℕ) := scan reverse48 leaf r q = true

theorem joinBlocks {f : ℕ → Bool} {h a : ℕ}
    (left : allBlock f h a = true) (right : allBlock f h (a+2^h) = true) :
    allBlock f (h+1) a = true := by
  simp only [allBlock, left, right, Bool.and_self]

theorem fromChild {r q i p : ℕ} (eq : reverse48 (q*(2*i+5)) = p)
    (child : passed r p) : edgeBlock r q 0 i := by
  change scan reverse48 leaf r p = true at child
  simp [edgeBlock, allBlock, edge, eq, child]

theorem seedFromChild {i : ℕ} (child : passed 14 (2*i+19)) : seedBlock 0 i := by
  change scan reverse48 leaf 14 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(46-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 17 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 14) (bad : ¬ (OMA.S_oeis_a235146.revbits q).Prime) : passed 14 q := by
  have small : q ≤ 209715 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 17) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  have stableTest := stable_false (by omega : q < 2^48) bad
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp, stableTest] using result

end A235146Index15

namespace A235146Index15
open A235146Enumeration (of_allBefore)

open A235146StableSeed A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 14) :
    cap r < 2^(46-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 14) :
    cap (r+1) = (2^(46-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^46, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 14 → ¬ (revbits q).Prime →
      scan rev leaf 14 q = true)
    {p : ℕ} (chain : UnstableChain 14 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UnstableChain d p) (hd : d ≤ 14) (hpbound : p ≤ cap (14-d)) :
      scan rev leaf (14-d) p = true := by
    induction ch with
    | @base p hp hlo bad =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound bad
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 14-(d+1)
      have hrlt : r < 14 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(46-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(46-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 14-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(46-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(46-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index15

/-!
The terminal reverse-search frontier contains 49 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 14`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index15Leaves

private theorem primeCons {p : ℕ} {fs : List ℕ} (hp : p.Prime)
    (hfs : ∀ q ∈ fs, Nat.Prime q) : ∀ q ∈ p :: fs, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hfs q h

private theorem primeNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem binary_pow (n : ℕ) {M : Type*} [Monoid M] (a : M) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec, npowBinRec.go]
  | succ n ih => rw [npowBinRec_succ, pow_succ, ih]

private theorem lucas (n a : ℕ) (fs : List ℕ) (hv : fs.prod = n-1)
    (full : npowBinRec (n-1) (a : ZMod n) = 1)
    (tests : fs.all (fun q => decide (npowBinRec ((n-1)/q) (a : ZMod n) ≠ 1)) = true)
    (primes : ∀ q ∈ fs, Nat.Prime q) : n.Prime := by
  apply lucas_primality n a ((binary_pow _ _).symm.trans full)
  intro q hq hd
  rw [← hv] at hd
  obtain ⟨f, hf, hdiv⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f hf)).mp hdiv
  rw [← binary_pow]
  exact of_decide_eq_true (List.all_eq_true.mp tests q hf)

private theorem goodBase {p : ℕ} (hb : Base p) : (h : ℕ) → Good h p
  | 0 => hb
  | _+1 => Or.inl hb

private theorem goodCons {p h : ℕ} {fs : List ℕ} (hp : p.Prime) (hg : Good h p)
    (hfs : ∀ q ∈ fs, Nat.Prime q ∧ Good h q) :
    ∀ q ∈ p :: fs, Nat.Prime q ∧ Good h q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hmem
  · exact ⟨hp, hg⟩
  · exact hfs q hmem

private theorem goodNil (h : ℕ) : ∀ q ∈ ([] : List ℕ), Nat.Prime q ∧ Good h q := by simp

private theorem goodFactors {p h : ℕ} (fs : List ℕ) (product : revbits p = fs.prod)
    (allGood : ∀ q ∈ fs, Nat.Prime q ∧ Good h q) : Good (h+1) p := by
  right
  intro q hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [product] at hd
  obtain ⟨f, hf, hdiv⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (allGood f hf).1).mp hdiv
  exact (allGood q hf).2

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p643 : Nat.Prime 643 := by norm_num

private theorem p691 : Nat.Prime 691 := by norm_num

private theorem p751 : Nat.Prime 751 := by norm_num

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p773 : Nat.Prime 773 := by norm_num

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p839 : Nat.Prime 839 := by norm_num

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p919 : Nat.Prime 919 := by norm_num

private theorem p991 : Nat.Prime 991 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1103 : Nat.Prime 1103 := by norm_num

private theorem p1217 : Nat.Prime 1217 := by norm_num

private theorem p1223 : Nat.Prime 1223 := by norm_num

private theorem p1607 : Nat.Prime 1607 := by norm_num

private theorem p1621 : Nat.Prime 1621 := by norm_num

private theorem p1811 : Nat.Prime 1811 := by norm_num

private theorem p2161 : Nat.Prime 2161 := by norm_num

private theorem p2273 : Nat.Prime 2273 := by norm_num

private theorem p2477 : Nat.Prime 2477 := by norm_num

private theorem p2657 : Nat.Prime 2657 := by norm_num

private theorem p2663 : Nat.Prime 2663 := by norm_num

private theorem p2803 : Nat.Prime 2803 := by norm_num

private theorem p2837 : Nat.Prime 2837 := by norm_num

private theorem p3677 : Nat.Prime 3677 := by norm_num

private theorem p4493 : Nat.Prime 4493 := by norm_num

private theorem p4751 : Nat.Prime 4751 := by norm_num

private theorem p4799 : Nat.Prime 4799 := by norm_num

private theorem p5443 : Nat.Prime 5443 := by norm_num

private theorem p6229 : Nat.Prime 6229 := by norm_num

private theorem p6337 : Nat.Prime 6337 := by norm_num

private theorem p8969 : Nat.Prime 8969 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p10739 : Nat.Prime 10739 :=
  lucas 10739 6 [2, 7, 13, 59] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p13 (primeCons p59 primeNil))))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p11059 : Nat.Prime 11059 :=
  lucas 11059 10 [2, 3, 19, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p19 (primeCons p97 primeNil))))

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p13109 : Nat.Prime 13109 :=
  lucas 13109 2 [2, 2, 29, 113] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p29 (primeCons p113 primeNil))))

private theorem p14657 : Nat.Prime 14657 :=
  lucas 14657 3 [2, 2, 2, 2, 2, 2, 229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p229 primeNil)))))))

private theorem p17431 : Nat.Prime 17431 :=
  lucas 17431 3 [2, 3, 5, 7, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p83 primeNil)))))

private theorem p18911 : Nat.Prime 18911 :=
  lucas 18911 14 [2, 5, 31, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p61 primeNil))))

private theorem p22111 : Nat.Prime 22111 :=
  lucas 22111 6 [2, 3, 5, 11, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p67 primeNil)))))

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p23873 : Nat.Prime 23873 :=
  lucas 23873 3 [2, 2, 2, 2, 2, 2, 373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p373 primeNil)))))))

private theorem p29303 : Nat.Prime 29303 :=
  lucas 29303 7 [2, 7, 7, 13, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p13 (primeCons p23 primeNil)))))

private theorem p439 : Nat.Prime 439 := by norm_num

private theorem p35999 : Nat.Prime 35999 :=
  lucas 35999 13 [2, 41, 439] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p41 (primeCons p439 primeNil)))

private theorem p42019 : Nat.Prime 42019 :=
  lucas 42019 2 [2, 3, 47, 149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p47 (primeCons p149 primeNil))))

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p63793 : Nat.Prime 63793 :=
  lucas 63793 5 [2, 2, 2, 2, 3, 3, 443] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p443 primeNil)))))))

private theorem p73063 : Nat.Prime 73063 :=
  lucas 73063 3 [2, 3, 3, 3, 3, 11, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p41 primeNil)))))))

private theorem p107971 : Nat.Prime 107971 :=
  lucas 107971 3 [2, 3, 5, 59, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p59 (primeCons p61 primeNil)))))

private theorem p109891 : Nat.Prime 109891 :=
  lucas 109891 2 [2, 3, 3, 3, 5, 11, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p37 primeNil)))))))

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p134591 : Nat.Prime 134591 :=
  lucas 134591 13 [2, 5, 43, 313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p43 (primeCons p313 primeNil))))

private theorem p3847 : Nat.Prime 3847 := by norm_num

private theorem p138493 : Nat.Prime 138493 :=
  lucas 138493 2 [2, 2, 3, 3, 3847] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3847 primeNil)))))

private theorem p9419 : Nat.Prime 9419 := by norm_num

private theorem p75353 : Nat.Prime 75353 :=
  lucas 75353 3 [2, 2, 2, 9419] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p9419 primeNil))))

private theorem p150707 : Nat.Prime 150707 :=
  lucas 150707 2 [2, 75353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p75353 primeNil))

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p154877 : Nat.Prime 154877 :=
  lucas 154877 2 [2, 2, 31, 1249] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p1249 primeNil))))

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p195809 : Nat.Prime 195809 :=
  lucas 195809 3 [2, 2, 2, 2, 2, 29, 211] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p29 (primeCons p211 primeNil)))))))

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p195817 : Nat.Prime 195817 :=
  lucas 195817 5 [2, 2, 2, 3, 41, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p199 primeNil))))))

private theorem p503 : Nat.Prime 503 := by norm_num

private theorem p209249 : Nat.Prime 209249 :=
  lucas 209249 6 [2, 2, 2, 2, 2, 13, 503] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p503 primeNil)))))))

private theorem p12073 : Nat.Prime 12073 :=
  lucas 12073 7 [2, 2, 2, 3, 503] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p503 primeNil)))))

private theorem p265607 : Nat.Prime 265607 :=
  lucas 265607 5 [2, 11, 12073] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p12073 primeNil)))

private theorem p2269 : Nat.Prime 2269 := by norm_num

private theorem p326737 : Nat.Prime 326737 :=
  lucas 326737 5 [2, 2, 2, 2, 3, 3, 2269] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p2269 primeNil)))))))

private theorem p531173 : Nat.Prime 531173 :=
  lucas 531173 2 [2, 2, 37, 37, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p37 (primeCons p37 (primeCons p97 primeNil)))))

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p48823 : Nat.Prime 48823 :=
  lucas 48823 5 [2, 3, 79, 103] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p103 primeNil))))

private theorem p585877 : Nat.Prime 585877 :=
  lucas 585877 2 [2, 2, 3, 48823] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p48823 primeNil))))

private theorem p4993 : Nat.Prime 4993 := by norm_num

private theorem p659077 : Nat.Prime 659077 :=
  lucas 659077 6 [2, 2, 3, 11, 4993] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p4993 primeNil)))))

private theorem p165313 : Nat.Prime 165313 :=
  lucas 165313 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p41 primeNil))))))))))

private theorem p661253 : Nat.Prime 661253 :=
  lucas 661253 2 [2, 2, 165313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p165313 primeNil)))

private theorem p1733 : Nat.Prime 1733 := by norm_num

private theorem p686269 : Nat.Prime 686269 :=
  lucas 686269 6 [2, 2, 3, 3, 11, 1733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p1733 primeNil))))))

private theorem p6247 : Nat.Prime 6247 := by norm_num

private theorem p774629 : Nat.Prime 774629 :=
  lucas 774629 2 [2, 2, 31, 6247] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p6247 primeNil))))

private theorem p859051 : Nat.Prime 859051 :=
  lucas 859051 2 [2, 3, 3, 5, 5, 23, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p23 (primeCons p83 primeNil)))))))

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p877 : Nat.Prime 877 := by norm_num

private theorem p857707 : Nat.Prime 857707 :=
  lucas 857707 3 [2, 3, 163, 877] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p163 (primeCons p877 primeNil))))

private theorem p3430829 : Nat.Prime 3430829 :=
  lucas 3430829 2 [2, 2, 857707] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p857707 primeNil)))

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p5752489 : Nat.Prime 5752489 :=
  lucas 5752489 11 [2, 2, 2, 3, 7, 97, 353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p97 (primeCons p353 primeNil)))))))

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p4129 : Nat.Prime 4129 := by norm_num

private theorem p16771999 : Nat.Prime 16771999 :=
  lucas 16771999 3 [2, 3, 677, 4129] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p677 (primeCons p4129 primeNil))))

private theorem p3583 : Nat.Prime 3583 := by norm_num

private theorem p57329 : Nat.Prime 57329 :=
  lucas 57329 3 [2, 2, 2, 2, 3583] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3583 primeNil)))))

private theorem p54347893 : Nat.Prime 54347893 :=
  lucas 54347893 2 [2, 2, 3, 79, 57329] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p57329 primeNil)))))

private theorem p2801 : Nat.Prime 2801 := by norm_num

private theorem p58238393 : Nat.Prime 58238393 :=
  lucas 58238393 3 [2, 2, 2, 23, 113, 2801] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p113 (primeCons p2801 primeNil))))))

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p64483061 : Nat.Prime 64483061 :=
  lucas 64483061 3 [2, 2, 5, 47, 181, 379] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p47 (primeCons p181 (primeCons p379 primeNil))))))

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p17351 : Nat.Prime 17351 :=
  lucas 17351 11 [2, 5, 5, 347] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p347 primeNil))))

private theorem p189507623 : Nat.Prime 189507623 :=
  lucas 189507623 5 [2, 43, 127, 17351] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p43 (primeCons p127 (primeCons p17351 primeNil))))

private theorem p129281 : Nat.Prime 129281 :=
  lucas 129281 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p101 primeNil))))))))))

private theorem p277954151 : Nat.Prime 277954151 :=
  lucas 277954151 13 [2, 5, 5, 43, 129281] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p43 (primeCons p129281 primeNil)))))

private theorem p2731 : Nat.Prime 2731 := by norm_num

private theorem p5531 : Nat.Prime 5531 := by norm_num

private theorem p483365153 : Nat.Prime 483365153 :=
  lucas 483365153 3 [2, 2, 2, 2, 2, 2731, 5531] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2731 (primeCons p5531 primeNil)))))))

private theorem p5953 : Nat.Prime 5953 := by norm_num

private theorem p23813 : Nat.Prime 23813 :=
  lucas 23813 2 [2, 2, 5953] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5953 primeNil)))

private theorem p10715851 : Nat.Prime 10715851 :=
  lucas 10715851 2 [2, 3, 3, 5, 5, 23813] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p23813 primeNil))))))

private theorem p1200175313 : Nat.Prime 1200175313 :=
  lucas 1200175313 3 [2, 2, 2, 2, 7, 10715851] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p10715851 primeNil))))))

private theorem p2400350627 : Nat.Prime 2400350627 :=
  lucas 2400350627 2 [2, 1200175313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p1200175313 primeNil))

private theorem p3623 : Nat.Prime 3623 := by norm_num

private theorem p6353 : Nat.Prime 6353 := by norm_num

private theorem p3314436337 : Nat.Prime 3314436337 :=
  lucas 3314436337 5 [2, 2, 2, 2, 3, 3, 3623, 6353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3623 (primeCons p6353 primeNil))))))))

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p1201 : Nat.Prime 1201 := by norm_num

private theorem p4390543741 : Nat.Prime 4390543741 :=
  lucas 4390543741 18 [2, 2, 3, 5, 11, 29, 191, 1201] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p29 (primeCons p191 (primeCons p1201 primeNil))))))))

private theorem p4133 : Nat.Prime 4133 := by norm_num

private theorem p6076799497 : Nat.Prime 6076799497 :=
  lucas 6076799497 5 [2, 2, 2, 3, 3, 3, 3, 2269, 4133] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p2269 (primeCons p4133 primeNil)))))))))

private theorem p1433 : Nat.Prime 1433 := by norm_num

private theorem p6983 : Nat.Prime 6983 := by norm_num

private theorem p4683107053 : Nat.Prime 4683107053 :=
  lucas 4683107053 2 [2, 2, 3, 3, 13, 1433, 6983] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p1433 (primeCons p6983 primeNil)))))))

private theorem p74929712849 : Nat.Prime 74929712849 :=
  lucas 74929712849 3 [2, 2, 2, 2, 4683107053] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p4683107053 primeNil)))))

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p563 : Nat.Prime 563 := by norm_num

private theorem p11261 : Nat.Prime 11261 :=
  lucas 11261 2 [2, 2, 5, 563] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p563 primeNil))))

private theorem p67567 : Nat.Prime 67567 :=
  lucas 67567 3 [2, 3, 11261] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11261 primeNil)))

private theorem p24385200569 : Nat.Prime 24385200569 :=
  lucas 24385200569 3 [2, 2, 2, 197, 229, 67567] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p197 (primeCons p229 (primeCons p67567 primeNil))))))

private theorem p292622406829 : Nat.Prime 292622406829 :=
  lucas 292622406829 2 [2, 2, 3, 24385200569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p24385200569 primeNil))))

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p51419 : Nat.Prime 51419 :=
  lucas 51419 2 [2, 47, 547] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p47 (primeCons p547 primeNil)))

private theorem p912892927 : Nat.Prime 912892927 :=
  lucas 912892927 5 [2, 3, 11, 269, 51419] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p269 (primeCons p51419 primeNil)))))

private theorem p361505599093 : Nat.Prime 361505599093 :=
  lucas 361505599093 5 [2, 2, 3, 3, 11, 912892927] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p912892927 primeNil))))))

private theorem p8069 : Nat.Prime 8069 := by norm_num

private theorem p387313 : Nat.Prime 387313 :=
  lucas 387313 5 [2, 2, 2, 2, 3, 8069] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p8069 primeNil))))))

private theorem p142618716739 : Nat.Prime 142618716739 :=
  lucas 142618716739 2 [2, 3, 3, 3, 3, 2273, 387313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p2273 (primeCons p387313 primeNil)))))))

private theorem p570474866957 : Nat.Prime 570474866957 :=
  lucas 570474866957 2 [2, 2, 142618716739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p142618716739 primeNil)))

private theorem p4441 : Nat.Prime 4441 := by norm_num

private theorem p359 : Nat.Prime 359 := by norm_num

private theorem p937 : Nat.Prime 937 := by norm_num

private theorem p2018299 : Nat.Prime 2018299 :=
  lucas 2018299 3 [2, 3, 359, 937] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p359 (primeCons p937 primeNil))))

private theorem p627428610131 : Nat.Prime 627428610131 :=
  lucas 627428610131 2 [2, 5, 7, 4441, 2018299] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p4441 (primeCons p2018299 primeNil)))))

private theorem p12721 : Nat.Prime 12721 :=
  lucas 12721 13 [2, 2, 2, 2, 3, 5, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p53 primeNil)))))))

private theorem p534283 : Nat.Prime 534283 :=
  lucas 534283 3 [2, 3, 7, 12721] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p12721 primeNil))))

private theorem p364381007 : Nat.Prime 364381007 :=
  lucas 364381007 5 [2, 11, 31, 534283] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p31 (primeCons p534283 primeNil))))

private theorem p905122421389 : Nat.Prime 905122421389 :=
  lucas 905122421389 2 [2, 2, 3, 3, 3, 23, 364381007] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p364381007 primeNil)))))))

private theorem p6551 : Nat.Prime 6551 := by norm_num

private theorem p3407 : Nat.Prime 3407 := by norm_num

private theorem p149909 : Nat.Prime 149909 :=
  lucas 149909 2 [2, 2, 11, 3407] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p3407 primeNil))))

private theorem p1158823553621 : Nat.Prime 1158823553621 :=
  lucas 1158823553621 7 [2, 2, 5, 59, 6551, 149909] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p59 (primeCons p6551 (primeCons p149909 primeNil))))))

private theorem p1471 : Nat.Prime 1471 := by norm_num

private theorem p159319 : Nat.Prime 159319 :=
  lucas 159319 6 [2, 3, 3, 53, 167] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p53 (primeCons p167 primeNil)))))

private theorem p637277 : Nat.Prime 637277 :=
  lucas 637277 2 [2, 2, 159319] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p159319 primeNil)))

private theorem p49707607 : Nat.Prime 49707607 :=
  lucas 49707607 3 [2, 3, 13, 637277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p637277 primeNil))))

private theorem p2632316036293 : Nat.Prime 2632316036293 :=
  lucas 2632316036293 22 [2, 2, 3, 3, 1471, 49707607] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1471 (primeCons p49707607 primeNil))))))

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p1373 : Nat.Prime 1373 := by norm_num

private theorem p27665951 : Nat.Prime 27665951 :=
  lucas 27665951 11 [2, 5, 5, 13, 31, 1373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p13 (primeCons p31 (primeCons p1373 primeNil))))))

private theorem p3761960685079 : Nat.Prime 3761960685079 :=
  lucas 3761960685079 11 [2, 3, 131, 173, 27665951] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p131 (primeCons p173 (primeCons p27665951 primeNil)))))

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p5150177 : Nat.Prime 5150177 :=
  lucas 5150177 3 [2, 2, 2, 2, 2, 227, 709] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p227 (primeCons p709 primeNil)))))))

private theorem p4942933877521 : Nat.Prime 4942933877521 :=
  lucas 4942933877521 7 [2, 2, 2, 2, 3, 3, 5, 31, 43, 5150177] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p31 (primeCons p43 (primeCons p5150177 primeNil))))))))))

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p4813 : Nat.Prime 4813 := by norm_num

private theorem p7545855649309 : Nat.Prime 7545855649309 :=
  lucas 7545855649309 6 [2, 2, 3, 17, 19, 19, 61, 349, 4813] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p19 (primeCons p19 (primeCons p61 (primeCons p349 (primeCons p4813 primeNil)))))))))

private theorem p8971 : Nat.Prime 8971 := by norm_num

private theorem p3041 : Nat.Prime 3041 := by norm_num

private theorem p60821 : Nat.Prime 60821 :=
  lucas 60821 2 [2, 2, 5, 3041] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p3041 primeNil))))

private theorem p9510247079131 : Nat.Prime 9510247079131 :=
  lucas 9510247079131 7 [2, 3, 5, 7, 83, 8971, 60821] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p83 (primeCons p8971 (primeCons p60821 primeNil)))))))

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p9078851 : Nat.Prime 9078851 :=
  lucas 9078851 2 [2, 5, 5, 11, 17, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p17 (primeCons p971 primeNil))))))

private theorem p13308941888729 : Nat.Prime 13308941888729 :=
  lucas 13308941888729 3 [2, 2, 2, 23, 31, 257, 9078851] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p31 (primeCons p257 (primeCons p9078851 primeNil)))))))

private theorem g6_13 : Good 6 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 6

private theorem g7_13 : Good 7 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 7

private theorem g7_149 : Good 7 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g6_13 (goodCons p13 g6_13 (goodNil 6)))

private theorem g8_5 : Good 8 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 8

private theorem g8_7 : Good 8 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 8

private theorem g8_11 : Good 8 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 8

private theorem g8_13 : Good 8 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 8

private theorem g8_37 : Good 8 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 8

private theorem g8_83 : Good 8 83 :=
  goodBase (base_of_rev_prime p83 ((show revbits 83 = 101 from by decide +kernel).symm ▸ p101)) 8

private theorem g8_149 : Good 8 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g7_13 (goodCons p13 g7_13 (goodNil 7)))

private theorem g8_337 : Good 8 337 :=
  goodBase (base_of_rev_prime p337 ((show revbits 337 = 277 from by decide +kernel).symm ▸ p277)) 8

private theorem g8_1103 : Good 8 1103 :=
  goodFactors [13, 149] (by decide +kernel) (goodCons p13 g7_13 (goodCons p149 g7_149 (goodNil 7)))

private theorem g9_5 : Good 9 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 9

private theorem g9_7 : Good 9 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 9

private theorem g9_11 : Good 9 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 9

private theorem g9_13 : Good 9 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 9

private theorem g9_19 : Good 9 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g8_5 (goodCons p5 g8_5 (goodNil 8)))

private theorem g9_29 : Good 9 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 9

private theorem g9_43 : Good 9 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 9

private theorem g9_157 : Good 9 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g8_5 (goodCons p37 g8_37 (goodNil 8)))

private theorem g9_167 : Good 9 167 :=
  goodBase (base_of_rev_prime p167 ((show revbits 167 = 229 from by decide +kernel).symm ▸ p229)) 9

private theorem g9_241 : Good 9 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g8_11 (goodCons p13 g8_13 (goodNil 8)))

private theorem g9_307 : Good 9 307 :=
  goodBase (base_of_rev_prime p307 ((show revbits 307 = 409 from by decide +kernel).symm ▸ p409)) 9

private theorem g9_691 : Good 9 691 :=
  goodBase (base_of_rev_prime p691 ((show revbits 691 = 821 from by decide +kernel).symm ▸ p821)) 9

private theorem g9_1049 : Good 9 1049 :=
  goodBase (base_of_rev_prime p1049 ((show revbits 1049 = 1217 from by decide +kernel).symm ▸ p1217)) 9

private theorem g9_2477 : Good 9 2477 :=
  goodFactors [5, 7, 83] (by decide +kernel) (goodCons p5 g8_5 (goodCons p7 g8_7 (goodCons p83 g8_83 (goodNil 8))))

private theorem g9_4751 : Good 9 4751 :=
  goodFactors [7, 1103] (by decide +kernel) (goodCons p7 g8_7 (goodCons p1103 g8_1103 (goodNil 8)))

private theorem g9_42019 : Good 9 42019 :=
  goodFactors [149, 337] (by decide +kernel) (goodCons p149 g8_149 (goodCons p337 g8_337 (goodNil 8)))

private theorem g10_5 : Good 10 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 10

private theorem g10_7 : Good 10 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 10

private theorem g10_11 : Good 10 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 10

private theorem g10_13 : Good 10 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 10

private theorem g10_19 : Good 10 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodNil 9)))

private theorem g10_31 : Good 10 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 10

private theorem g10_107 : Good 10 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 10

private theorem g10_127 : Good 10 127 :=
  goodBase (base_of_rev_prime p127 ((show revbits 127 = 127 from by decide +kernel).symm ▸ p127)) 10

private theorem g10_131 : Good 10 131 :=
  goodBase (base_of_rev_prime p131 ((show revbits 131 = 193 from by decide +kernel).symm ▸ p193)) 10

private theorem g10_761 : Good 10 761 :=
  goodFactors [7, 7, 13] (by decide +kernel) (goodCons p7 g9_7 (goodCons p7 g9_7 (goodCons p13 g9_13 (goodNil 9))))

private theorem g10_2657 : Good 10 2657 :=
  goodFactors [7, 307] (by decide +kernel) (goodCons p7 g9_7 (goodCons p307 g9_307 (goodNil 9)))

private theorem g10_3677 : Good 10 3677 :=
  goodFactors [19, 157] (by decide +kernel) (goodCons p19 g9_19 (goodCons p157 g9_157 (goodNil 9)))

private theorem g10_17431 : Good 10 17431 :=
  goodFactors [43, 691] (by decide +kernel) (goodCons p43 g9_43 (goodCons p691 g9_691 (goodNil 9)))

private theorem g10_18911 : Good 10 18911 :=
  goodFactors [13, 2477] (by decide +kernel) (goodCons p13 g9_13 (goodCons p2477 g9_2477 (goodNil 9)))

private theorem g10_22111 : Good 10 22111 :=
  goodFactors [7, 19, 241] (by decide +kernel) (goodCons p7 g9_7 (goodCons p19 g9_19 (goodCons p241 g9_241 (goodNil 9))))

private theorem g10_209249 : Good 10 209249 :=
  goodFactors [29, 4751] (by decide +kernel) (goodCons p29 g9_29 (goodCons p4751 g9_4751 (goodNil 9)))

private theorem g10_265607 : Good 10 265607 :=
  goodFactors [11, 42019] (by decide +kernel) (goodCons p11 g9_11 (goodCons p42019 g9_42019 (goodNil 9)))

private theorem g10_859051 : Good 10 859051 :=
  goodFactors [5, 167, 1049] (by decide +kernel) (goodCons p5 g9_5 (goodCons p167 g9_167 (goodCons p1049 g9_1049 (goodNil 9))))

private theorem g11_5 : Good 11 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 11

private theorem g11_7 : Good 11 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 11

private theorem g11_11 : Good 11 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 11

private theorem g11_13 : Good 11 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 11

private theorem g11_17 : Good 11 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 11

private theorem g11_19 : Good 11 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5 g10_5 (goodNil 10)))

private theorem g11_23 : Good 11 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 11

private theorem g11_29 : Good 11 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 11

private theorem g11_37 : Good 11 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 11

private theorem g11_43 : Good 11 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 11

private theorem g11_47 : Good 11 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 11

private theorem g11_53 : Good 11 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 11

private theorem g11_59 : Good 11 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g10_5 (goodCons p11 g10_11 (goodNil 10)))

private theorem g11_67 : Good 11 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 11

private theorem g11_149 : Good 11 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g10_13 (goodCons p13 g10_13 (goodNil 10)))

private theorem g11_577 : Good 11 577 :=
  goodBase (base_of_rev_prime p577 ((show revbits 577 = 521 from by decide +kernel).symm ▸ p521)) 11

private theorem g11_643 : Good 11 643 :=
  goodBase (base_of_rev_prime p643 ((show revbits 643 = 773 from by decide +kernel).symm ▸ p773)) 11

private theorem g11_839 : Good 11 839 :=
  goodBase (base_of_rev_prime p839 ((show revbits 839 = 907 from by decide +kernel).symm ▸ p907)) 11

private theorem g11_2803 : Good 11 2803 :=
  goodFactors [31, 107] (by decide +kernel) (goodCons p31 g10_31 (goodCons p107 g10_107 (goodNil 10)))

private theorem g11_10739 : Good 11 10739 :=
  goodFactors [5, 2657] (by decide +kernel) (goodCons p5 g10_5 (goodCons p2657 g10_2657 (goodNil 10)))

private theorem g11_109891 : Good 11 109891 :=
  goodFactors [131, 761] (by decide +kernel) (goodCons p131 g10_131 (goodCons p761 g10_761 (goodNil 10)))

private theorem g11_195817 : Good 11 195817 :=
  goodBase (base_of_rev_prime p195817 ((show revbits 195817 = 154877 from by decide +kernel).symm ▸ p154877)) 11

private theorem g11_326737 : Good 11 326737 :=
  goodFactors [7, 11, 3677] (by decide +kernel) (goodCons p7 g10_7 (goodCons p11 g10_11 (goodCons p3677 g10_3677 (goodNil 10))))

private theorem g11_531173 : Good 11 531173 :=
  goodFactors [31, 22111] (by decide +kernel) (goodCons p31 g10_31 (goodCons p22111 g10_22111 (goodNil 10)))

private theorem g11_774629 : Good 11 774629 :=
  goodBase (base_of_rev_prime p774629 ((show revbits 774629 = 686269 from by decide +kernel).symm ▸ p686269)) 11

private theorem g11_54347893 : Good 11 54347893 :=
  goodFactors [19, 127, 18911] (by decide +kernel) (goodCons p19 g10_19 (goodCons p127 g10_127 (goodCons p18911 g10_18911 (goodNil 10))))

private theorem g11_74929712849 : Good 11 74929712849 :=
  goodFactors [5, 17431, 859051] (by decide +kernel) (goodCons p5 g10_5 (goodCons p17431 g10_17431 (goodCons p859051 g10_859051 (goodNil 10))))

private theorem g11_292622406829 : Good 11 292622406829 :=
  goodFactors [7, 209249, 265607] (by decide +kernel) (goodCons p7 g10_7 (goodCons p209249 g10_209249 (goodCons p265607 g10_265607 (goodNil 10))))

private theorem g12_5 : Good 12 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 12

private theorem g12_7 : Good 12 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 12

private theorem g12_11 : Good 12 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 12

private theorem g12_13 : Good 12 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 12

private theorem g12_17 : Good 12 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 12

private theorem g12_19 : Good 12 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g11_5 (goodCons p5 g11_5 (goodNil 11)))

private theorem g12_23 : Good 12 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 12

private theorem g12_29 : Good 12 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 12

private theorem g12_37 : Good 12 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 12

private theorem g12_47 : Good 12 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 12

private theorem g12_53 : Good 12 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 12

private theorem g12_59 : Good 12 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g11_5 (goodCons p11 g11_11 (goodNil 11)))

private theorem g12_67 : Good 12 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 12

private theorem g12_73 : Good 12 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 12

private theorem g12_79 : Good 12 79 :=
  goodFactors [11, 11] (by decide +kernel) (goodCons p11 g11_11 (goodCons p11 g11_11 (goodNil 11)))

private theorem g12_97 : Good 12 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 12

private theorem g12_109 : Good 12 109 :=
  goodFactors [7, 13] (by decide +kernel) (goodCons p7 g11_7 (goodCons p13 g11_13 (goodNil 11)))

private theorem g12_149 : Good 12 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g11_13 (goodCons p13 g11_13 (goodNil 11)))

private theorem g12_223 : Good 12 223 :=
  goodBase (base_of_rev_prime p223 ((show revbits 223 = 251 from by decide +kernel).symm ▸ p251)) 12

private theorem g12_751 : Good 12 751 :=
  goodFactors [23, 43] (by decide +kernel) (goodCons p23 g11_23 (goodCons p43 g11_43 (goodNil 11)))

private theorem g12_919 : Good 12 919 :=
  goodFactors [5, 11, 17] (by decide +kernel) (goodCons p5 g11_5 (goodCons p11 g11_11 (goodCons p17 g11_17 (goodNil 11))))

private theorem g12_991 : Good 12 991 :=
  goodFactors [19, 53] (by decide +kernel) (goodCons p19 g11_19 (goodCons p53 g11_53 (goodNil 11)))

private theorem g12_1621 : Good 12 1621 :=
  goodFactors [29, 47] (by decide +kernel) (goodCons p29 g11_29 (goodCons p47 g11_47 (goodNil 11)))

private theorem g12_2663 : Good 12 2663 :=
  goodFactors [5, 11, 67] (by decide +kernel) (goodCons p5 g11_5 (goodCons p11 g11_11 (goodCons p67 g11_67 (goodNil 11))))

private theorem g12_6337 : Good 12 6337 :=
  goodFactors [5, 839] (by decide +kernel) (goodCons p5 g11_5 (goodCons p839 g11_839 (goodNil 11)))

private theorem g12_11059 : Good 12 11059 :=
  goodBase (base_of_rev_prime p11059 ((show revbits 11059 = 13109 from by decide +kernel).symm ▸ p13109)) 12

private theorem g12_14657 : Good 12 14657 :=
  goodFactors [13, 643] (by decide +kernel) (goodCons p13 g11_13 (goodCons p643 g11_643 (goodNil 11)))

private theorem g12_23873 : Good 12 23873 :=
  goodFactors [29, 577] (by decide +kernel) (goodCons p29 g11_29 (goodCons p577 g11_577 (goodNil 11)))

private theorem g12_73063 : Good 12 73063 :=
  goodFactors [11, 10739] (by decide +kernel) (goodCons p11 g11_11 (goodCons p10739 g11_10739 (goodNil 11)))

private theorem g12_134591 : Good 12 134591 :=
  goodFactors [7, 17, 37, 59] (by decide +kernel) (goodCons p7 g11_7 (goodCons p17 g11_17 (goodCons p37 g11_37 (goodCons p59 g11_59 (goodNil 11)))))

private theorem g12_138493 : Good 12 138493 :=
  goodBase (base_of_rev_prime p138493 ((show revbits 138493 = 195809 from by decide +kernel).symm ▸ p195809)) 12

private theorem g12_16771999 : Good 12 16771999 :=
  goodFactors [149, 109891] (by decide +kernel) (goodCons p149 g11_149 (goodCons p109891 g11_109891 (goodNil 11)))

private theorem g12_277954151 : Good 12 277954151 :=
  goodBase (base_of_rev_prime p277954151 ((show revbits 277954151 = 483365153 from by decide +kernel).symm ▸ p483365153)) 12

private theorem g12_361505599093 : Good 12 361505599093 :=
  goodFactors [5, 74929712849] (by decide +kernel) (goodCons p5 g11_5 (goodCons p74929712849 g11_74929712849 (goodNil 11)))

private theorem g12_570474866957 : Good 12 570474866957 :=
  goodFactors [5, 195817, 774629] (by decide +kernel) (goodCons p5 g11_5 (goodCons p195817 g11_195817 (goodCons p774629 g11_774629 (goodNil 11))))

private theorem g12_627428610131 : Good 12 627428610131 :=
  goodFactors [5, 326737, 531173] (by decide +kernel) (goodCons p5 g11_5 (goodCons p326737 g11_326737 (goodCons p531173 g11_531173 (goodNil 11))))

private theorem g12_905122421389 : Good 12 905122421389 :=
  goodFactors [5, 2803, 54347893] (by decide +kernel) (goodCons p5 g11_5 (goodCons p2803 g11_2803 (goodCons p54347893 g11_54347893 (goodNil 11))))

private theorem g12_1158823553621 : Good 12 1158823553621 :=
  goodFactors [5, 292622406829] (by decide +kernel) (goodCons p5 g11_5 (goodCons p292622406829 g11_292622406829 (goodNil 11)))

private theorem g13_5 : Good 13 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 13

private theorem g13_7 : Good 13 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 13

private theorem g13_11 : Good 13 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 13

private theorem g13_13 : Good 13 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 13

private theorem g13_19 : Good 13 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g12_5 (goodCons p5 g12_5 (goodNil 12)))

private theorem g13_1103 : Good 13 1103 :=
  goodFactors [13, 149] (by decide +kernel) (goodCons p13 g12_13 (goodCons p149 g12_149 (goodNil 12)))

private theorem g13_1223 : Good 13 1223 :=
  goodFactors [23, 79] (by decide +kernel) (goodCons p23 g12_23 (goodCons p79 g12_79 (goodNil 12)))

private theorem g13_1607 : Good 13 1607 :=
  goodBase (base_of_rev_prime p1607 ((show revbits 1607 = 1811 from by decide +kernel).symm ▸ p1811)) 13

private theorem g13_2273 : Good 13 2273 :=
  goodBase (base_of_rev_prime p2273 ((show revbits 2273 = 2161 from by decide +kernel).symm ▸ p2161)) 13

private theorem g13_2837 : Good 13 2837 :=
  goodFactors [37, 73] (by decide +kernel) (goodCons p37 g12_37 (goodCons p73 g12_73 (goodNil 12)))

private theorem g13_4493 : Good 13 4493 :=
  goodFactors [13, 19, 23] (by decide +kernel) (goodCons p13 g12_13 (goodCons p19 g12_19 (goodCons p23 g12_23 (goodNil 12))))

private theorem g13_4799 : Good 13 4799 :=
  goodFactors [5, 1621] (by decide +kernel) (goodCons p5 g12_5 (goodCons p1621 g12_1621 (goodNil 12)))

private theorem g13_6229 : Good 13 6229 :=
  goodBase (base_of_rev_prime p6229 ((show revbits 6229 = 5443 from by decide +kernel).symm ▸ p5443)) 13

private theorem g13_8969 : Good 13 8969 :=
  goodFactors [5, 17, 109] (by decide +kernel) (goodCons p5 g12_5 (goodCons p17 g12_17 (goodCons p109 g12_109 (goodNil 12))))

private theorem g13_29303 : Good 13 29303 :=
  goodFactors [11, 47, 59] (by decide +kernel) (goodCons p11 g12_11 (goodCons p47 g12_47 (goodCons p59 g12_59 (goodNil 12))))

private theorem g13_63793 : Good 13 63793 :=
  goodBase (base_of_rev_prime p63793 ((show revbits 63793 = 35999 from by decide +kernel).symm ▸ p35999)) 13

private theorem g13_107971 : Good 13 107971 :=
  goodFactors [109, 919] (by decide +kernel) (goodCons p109 g12_109 (goodCons p919 g12_919 (goodNil 12)))

private theorem g13_150707 : Good 13 150707 :=
  goodFactors [19, 11059] (by decide +kernel) (goodCons p19 g12_19 (goodCons p11059 g12_11059 (goodNil 12)))

private theorem g13_585877 : Good 13 585877 :=
  goodFactors [5, 138493] (by decide +kernel) (goodCons p5 g12_5 (goodCons p138493 g12_138493 (goodNil 12)))

private theorem g13_659077 : Good 13 659077 :=
  goodBase (base_of_rev_prime p659077 ((show revbits 659077 = 661253 from by decide +kernel).symm ▸ p661253)) 13

private theorem g13_3430829 : Good 13 3430829 :=
  goodFactors [7, 29, 14657] (by decide +kernel) (goodCons p7 g12_7 (goodCons p29 g12_29 (goodCons p14657 g12_14657 (goodNil 12))))

private theorem g13_5752489 : Good 13 5752489 :=
  goodFactors [67, 73063] (by decide +kernel) (goodCons p67 g12_67 (goodCons p73063 g12_73063 (goodNil 12)))

private theorem g13_58238393 : Good 13 58238393 :=
  goodFactors [11, 17, 223, 991] (by decide +kernel) (goodCons p11 g12_11 (goodCons p17 g12_17 (goodCons p223 g12_223 (goodCons p991 g12_991 (goodNil 12)))))

private theorem g13_64483061 : Good 13 64483061 :=
  goodFactors [23, 751, 2663] (by decide +kernel) (goodCons p23 g12_23 (goodCons p751 g12_751 (goodCons p2663 g12_2663 (goodNil 12))))

private theorem g13_189507623 : Good 13 189507623 :=
  goodFactors [11, 47, 73, 6337] (by decide +kernel) (goodCons p11 g12_11 (goodCons p47 g12_47 (goodCons p73 g12_73 (goodCons p6337 g12_6337 (goodNil 12)))))

private theorem g13_2400350627 : Good 13 2400350627 :=
  goodBase (base_of_rev_prime p2400350627 ((show revbits 2400350627 = 3314436337 from by decide +kernel).symm ▸ p3314436337)) 13

private theorem g13_4390543741 : Good 13 4390543741 :=
  goodFactors [23, 277954151] (by decide +kernel) (goodCons p23 g12_23 (goodCons p277954151 g12_277954151 (goodNil 12)))

private theorem g13_6076799497 : Good 13 6076799497 :=
  goodFactors [7, 53, 97, 134591] (by decide +kernel) (goodCons p7 g12_7 (goodCons p53 g12_53 (goodCons p97 g12_97 (goodCons p134591 g12_134591 (goodNil 12)))))

private theorem g13_2632316036293 : Good 13 2632316036293 :=
  goodFactors [7, 23873, 16771999] (by decide +kernel) (goodCons p7 g12_7 (goodCons p23873 g12_23873 (goodCons p16771999 g12_16771999 (goodNil 12))))

private theorem g13_3761960685079 : Good 13 3761960685079 :=
  goodFactors [7, 570474866957] (by decide +kernel) (goodCons p7 g12_7 (goodCons p570474866957 g12_570474866957 (goodNil 12)))

private theorem g13_4942933877521 : Good 13 4942933877521 :=
  goodFactors [13, 361505599093] (by decide +kernel) (goodCons p13 g12_13 (goodCons p361505599093 g12_361505599093 (goodNil 12)))

private theorem g13_7545855649309 : Good 13 7545855649309 :=
  goodFactors [7, 905122421389] (by decide +kernel) (goodCons p7 g12_7 (goodCons p905122421389 g12_905122421389 (goodNil 12)))

private theorem g13_9510247079131 : Good 13 9510247079131 :=
  goodFactors [13, 1158823553621] (by decide +kernel) (goodCons p13 g12_13 (goodCons p1158823553621 g12_1158823553621 (goodNil 12)))

private theorem g13_13308941888729 : Good 13 13308941888729 :=
  goodFactors [17, 627428610131] (by decide +kernel) (goodCons p17 g12_17 (goodCons p627428610131 g12_627428610131 (goodNil 12)))

private theorem g14_21889017612437 : Good 14 21889017612437 :=
  goodFactors [5, 4799, 8969, 107971] (by decide +kernel) (goodCons p5 g13_5 (goodCons p4799 g13_4799 (goodCons p8969 g13_8969 (goodCons p107971 g13_107971 (goodNil 13)))))

private theorem g14_23497448704973 : Good 14 23497448704973 :=
  goodFactors [5, 4942933877521] (by decide +kernel) (goodCons p5 g13_5 (goodCons p4942933877521 g13_4942933877521 (goodNil 13)))

private theorem g14_25159577229271 : Good 14 25159577229271 :=
  goodFactors [19, 29303, 58238393] (by decide +kernel) (goodCons p19 g13_19 (goodCons p29303 g13_29303 (goodCons p58238393 g13_58238393 (goodNil 13))))

private theorem g14_27281858660449 : Good 14 27281858660449 :=
  goodFactors [7, 2632316036293] (by decide +kernel) (goodCons p7 g13_7 (goodCons p2632316036293 g13_2632316036293 (goodNil 13)))

private theorem g14_27484730682319 : Good 14 27484730682319 :=
  goodFactors [5, 1103, 6076799497] (by decide +kernel) (goodCons p5 g13_5 (goodCons p1103 g13_1103 (goodCons p6076799497 g13_6076799497 (goodNil 13))))

private theorem g14_28365788535569 : Good 14 28365788535569 :=
  goodFactors [5, 3761960685079] (by decide +kernel) (goodCons p5 g13_5 (goodCons p3761960685079 g13_3761960685079 (goodNil 13)))

private theorem g14_29869548935299 : Good 14 29869548935299 :=
  goodFactors [7, 659077, 5752489] (by decide +kernel) (goodCons p7 g13_7 (goodCons p659077 g13_659077 (goodCons p5752489 g13_5752489 (goodNil 13))))

private theorem g14_32803678913503 : Good 14 32803678913503 :=
  goodFactors [7, 4942933877521] (by decide +kernel) (goodCons p7 g13_7 (goodCons p4942933877521 g13_4942933877521 (goodNil 13)))

private theorem g14_37791803392657 : Good 14 37791803392657 :=
  goodFactors [5, 7545855649309] (by decide +kernel) (goodCons p5 g13_5 (goodCons p7545855649309 g13_7545855649309 (goodNil 13)))

private theorem g14_40851563503343 : Good 14 40851563503343 :=
  goodFactors [7, 150707, 64483061] (by decide +kernel) (goodCons p7 g13_7 (goodCons p150707 g13_150707 (goodCons p64483061 g13_64483061 (goodNil 13))))

private theorem g14_41376941503181 : Good 14 41376941503181 :=
  goodFactors [13, 659077, 5752489] (by decide +kernel) (goodCons p13 g13_13 (goodCons p659077 g13_659077 (goodCons p5752489 g13_5752489 (goodNil 13))))

private theorem g14_44783458666823 : Good 14 44783458666823 :=
  goodFactors [5, 2837, 4390543741] (by decide +kernel) (goodCons p5 g13_5 (goodCons p2837 g13_2837 (goodCons p4390543741 g13_4390543741 (goodNil 13))))

private theorem g14_45103158529367 : Good 14 45103158529367 :=
  goodFactors [11, 1607, 6229, 585877] (by decide +kernel) (goodCons p11 g13_11 (goodCons p1607 g13_1607 (goodCons p6229 g13_6229 (goodCons p585877 g13_585877 (goodNil 13)))))

private theorem g14_51682564728911 : Good 14 51682564728911 :=
  goodFactors [5, 13308941888729] (by decide +kernel) (goodCons p5 g13_5 (goodCons p13308941888729 g13_13308941888729 (goodNil 13)))

private theorem g14_52187890714447 : Good 14 52187890714447 :=
  goodFactors [7, 1223, 2273, 3430829] (by decide +kernel) (goodCons p7 g13_7 (goodCons p1223 g13_1223 (goodCons p2273 g13_2273 (goodCons p3430829 g13_3430829 (goodNil 13)))))

private theorem g14_52659864466511 : Good 14 52659864466511 :=
  goodFactors [7, 9510247079131] (by decide +kernel) (goodCons p7 g13_7 (goodCons p9510247079131 g13_9510247079131 (goodNil 13)))

private theorem g14_54709702439971 : Good 14 54709702439971 :=
  goodFactors [5, 4493, 2400350627] (by decide +kernel) (goodCons p5 g13_5 (goodCons p4493 g13_4493 (goodCons p2400350627 g13_2400350627 (goodNil 13))))

private theorem g14_55552935782363 : Good 14 55552935782363 :=
  goodFactors [5, 63793, 189507623] (by decide +kernel) (goodCons p5 g13_5 (goodCons p63793 g13_63793 (goodCons p189507623 g13_189507623 (goodNil 13))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index15.leaf p = true) : Good 14 p := by
  have hmem : p ∈ A235146Index15.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index15.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (Nat.dvd_prime hp).mp (show 10181 ∣ 20151368660911 from ⟨1979311331, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3238171 ∣ 21721421157859 from ⟨6707929, rfl⟩)
    omega
  · exact g14_21889017612437
  · have h := (Nat.dvd_prime hp).mp (show 1061 ∣ 22421914687429 from ⟨21132813089, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 39373 ∣ 22847145880477 from ⟨580274449, rfl⟩)
    omega
  · exact g14_23497448704973
  · exact g14_25159577229271
  · exact g14_27281858660449
  · have h := (Nat.dvd_prime hp).mp (show 3833 ∣ 27401170973437 from ⟨7148753189, rfl⟩)
    omega
  · exact g14_27484730682319
  · exact g14_28365788535569
  · have h := (Nat.dvd_prime hp).mp (show 4788937 ∣ 29001280477867 from ⟨6055891, rfl⟩)
    omega
  · exact g14_29869548935299
  · have h := (Nat.dvd_prime hp).mp (show 1826291 ∣ 31061551849127 from ⟨17007997, rfl⟩)
    omega
  · exact g14_32803678913503
  · have h := (Nat.dvd_prime hp).mp (show 3958523 ∣ 33573725926171 from ⟨8481377, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 34171 ∣ 35972756493979 from ⟨1052727649, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 17401 ∣ 36110947470743 from ⟨2075222543, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 964507 ∣ 36143909276311 from ⟨37473973, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 111593 ∣ 36688647435199 from ⟨328771943, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2707 ∣ 36851423430851 from ⟨13613381393, rfl⟩)
    omega
  · exact g14_37791803392657
  · have h := (Nat.dvd_prime hp).mp (show 3331943 ∣ 39110476879777 from ⟨11738039, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 7963 ∣ 39359091995989 from ⟨4942746703, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4092383 ∣ 39386784146179 from ⟨9624413, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1129 ∣ 40812971582909 from ⟨36149664821, rfl⟩)
    omega
  · exact g14_40851563503343
  · have h := (Nat.dvd_prime hp).mp (show 1607477 ∣ 41374652783329 from ⟨25738877, rfl⟩)
    omega
  · exact g14_41376941503181
  · have h := (Nat.dvd_prime hp).mp (show 3853 ∣ 44274799955207 from ⟨11490994019, rfl⟩)
    omega
  · exact g14_44783458666823
  · exact g14_45103158529367
  · have h := (Nat.dvd_prime hp).mp (show 1063 ∣ 46448295640751 from ⟨43695480377, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 32237 ∣ 46633481696587 from ⟨1446582551, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6397 ∣ 47167549493551 from ⟨7373385883, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 16127 ∣ 47178884340499 from ⟨2925459437, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2538091 ∣ 47587147858199 from ⟨18749189, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1579 ∣ 48870129655813 from ⟨30950050447, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2040559 ∣ 49510334005757 from ⟨24263123, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4557677 ∣ 49518937278827 from ⟨10864951, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 109379 ∣ 51430296857519 from ⟨470202661, rfl⟩)
    omega
  · exact g14_51682564728911
  · exact g14_52187890714447
  · exact g14_52659864466511
  · have h := (Nat.dvd_prime hp).mp (show 18593 ∣ 52896928056487 from ⟨2844991559, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1697 ∣ 53058293101813 from ⟨31265935829, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1230263 ∣ 54564153385271 from ⟨44351617, rfl⟩)
    omega
  · exact g14_54709702439971
  · exact g14_55552935782363

end A235146Index15Leaves

namespace A235146Index15

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 13 19 1 0 ∧ edgeBlock 13 19 0 2 ∧ edgeBlock 12 139 0 0 ∧ edgeBlock 11 719 0 0 ∧ edgeBlock 9 23773 1 0 ∧ edgeBlock 9 23773 0 2 ∧ edgeBlock 8 260863 11 0 ∧ edgeBlock 8 260863 11 2048 := by
  have b0 : edgeBlock 13 19 1 0 := by decide +kernel
  have b1 : edgeBlock 13 19 0 2 := by decide +kernel
  have b2 : edgeBlock 12 139 0 0 := by decide +kernel
  have b3 : edgeBlock 11 719 0 0 := by decide +kernel
  have b4 : edgeBlock 9 23773 1 0 := by decide +kernel
  have b5 : edgeBlock 9 23773 0 2 := by decide +kernel
  have b6 : edgeBlock 8 260863 7 0 := by decide +kernel
  have b7 : edgeBlock 8 260863 7 128 := by decide +kernel
  have b8 : edgeBlock 8 260863 8 0 := joinBlocks b6 b7
  have b9 : edgeBlock 8 260863 8 256 := by decide +kernel
  have b10 : edgeBlock 8 260863 9 0 := joinBlocks b8 b9
  have b11 : edgeBlock 8 260863 9 512 := by decide +kernel
  have b12 : edgeBlock 8 260863 10 0 := joinBlocks b10 b11
  have b13 : edgeBlock 8 260863 10 1024 := by decide +kernel
  have b14 : edgeBlock 8 260863 11 0 := joinBlocks b12 b13
  have b15 : edgeBlock 8 260863 11 2048 := by decide +kernel
  exact ⟨b0, b1, b2, b3, b4, b5, b14, b15⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 9 23773 7 0 ∧ edgeBlock 9 23773 7 128 := by
  have b16 : edgeBlock 8 260863 12 0 := joinBlocks grp0.2.2.2.2.2.2.1 grp0.2.2.2.2.2.2.2
  have b17 : passed 9 260863 := fromEdges (by decide +kernel) b16
  have b18 : edgeBlock 9 23773 0 3 := fromChild (p := 260863) (by decide +kernel) b17
  have b19 : edgeBlock 9 23773 1 2 := joinBlocks grp0.2.2.2.2.2.1 b18
  have b20 : edgeBlock 9 23773 2 0 := joinBlocks grp0.2.2.2.2.1 b19
  have b21 : edgeBlock 9 23773 2 4 := by decide +kernel
  have b22 : edgeBlock 9 23773 3 0 := joinBlocks b20 b21
  have b23 : edgeBlock 9 23773 3 8 := by decide +kernel
  have b24 : edgeBlock 9 23773 4 0 := joinBlocks b22 b23
  have b25 : edgeBlock 9 23773 4 16 := by decide +kernel
  have b26 : edgeBlock 9 23773 5 0 := joinBlocks b24 b25
  have b27 : edgeBlock 9 23773 5 32 := by decide +kernel
  have b28 : edgeBlock 9 23773 6 0 := joinBlocks b26 b27
  have b29 : edgeBlock 9 23773 6 64 := by decide +kernel
  have b30 : edgeBlock 9 23773 7 0 := joinBlocks b28 b29
  have b31 : edgeBlock 9 23773 7 128 := by decide +kernel
  exact ⟨b30, b31⟩

set_option maxHeartbeats 0 in
private theorem grp2 : edgeBlock 10 4793 1 0 ∧ edgeBlock 10 4793 0 2 := by
  have b32 : edgeBlock 9 23773 8 0 := joinBlocks grp1.1 grp1.2
  have b33 : edgeBlock 9 23773 8 256 := by decide +kernel
  have b34 : edgeBlock 9 23773 9 0 := joinBlocks b32 b33
  have b35 : edgeBlock 9 23773 9 512 := by decide +kernel
  have b36 : edgeBlock 9 23773 10 0 := joinBlocks b34 b35
  have b37 : edgeBlock 9 23773 10 1024 := by decide +kernel
  have b38 : edgeBlock 9 23773 11 0 := joinBlocks b36 b37
  have b39 : edgeBlock 9 23773 11 2048 := by decide +kernel
  have b40 : edgeBlock 9 23773 12 0 := joinBlocks b38 b39
  have b41 : edgeBlock 9 23773 12 4096 := by decide +kernel
  have b42 : edgeBlock 9 23773 13 0 := joinBlocks b40 b41
  have b43 : passed 10 23773 := fromEdges (by decide +kernel) b42
  have b44 : edgeBlock 10 4793 0 0 := fromChild (p := 23773) (by decide +kernel) b43
  have b45 : edgeBlock 10 4793 0 1 := by decide +kernel
  have b46 : edgeBlock 10 4793 1 0 := joinBlocks b44 b45
  have b47 : edgeBlock 10 4793 0 2 := by decide +kernel
  exact ⟨b46, b47⟩

set_option maxHeartbeats 0 in
private theorem grp3 : edgeBlock 9 53171 7 0 ∧ edgeBlock 9 53171 7 128 := by
  have b48 : edgeBlock 9 53171 2 0 := by decide +kernel
  have b49 : edgeBlock 9 53171 1 4 := by decide +kernel
  have b50 : edgeBlock 9 53171 0 6 := by decide +kernel
  have b51 : edgeBlock 9 53171 0 7 := by decide +kernel
  have b52 : edgeBlock 9 53171 1 6 := joinBlocks b50 b51
  have b53 : edgeBlock 9 53171 2 4 := joinBlocks b49 b52
  have b54 : edgeBlock 9 53171 3 0 := joinBlocks b48 b53
  have b55 : edgeBlock 9 53171 3 8 := by decide +kernel
  have b56 : edgeBlock 9 53171 4 0 := joinBlocks b54 b55
  have b57 : edgeBlock 9 53171 4 16 := by decide +kernel
  have b58 : edgeBlock 9 53171 5 0 := joinBlocks b56 b57
  have b59 : edgeBlock 9 53171 5 32 := by decide +kernel
  have b60 : edgeBlock 9 53171 6 0 := joinBlocks b58 b59
  have b61 : edgeBlock 9 53171 6 64 := by decide +kernel
  have b62 : edgeBlock 9 53171 7 0 := joinBlocks b60 b61
  have b63 : edgeBlock 9 53171 7 128 := by decide +kernel
  exact ⟨b62, b63⟩

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 10 4793 2 0 ∧ edgeBlock 9 42703 6 0 := by
  have b64 : edgeBlock 9 53171 8 0 := joinBlocks grp3.1 grp3.2
  have b65 : edgeBlock 9 53171 8 256 := by decide +kernel
  have b66 : edgeBlock 9 53171 9 0 := joinBlocks b64 b65
  have b67 : edgeBlock 9 53171 9 512 := by decide +kernel
  have b68 : edgeBlock 9 53171 10 0 := joinBlocks b66 b67
  have b69 : edgeBlock 9 53171 10 1024 := by decide +kernel
  have b70 : edgeBlock 9 53171 11 0 := joinBlocks b68 b69
  have b71 : edgeBlock 9 53171 11 2048 := by decide +kernel
  have b72 : edgeBlock 9 53171 12 0 := joinBlocks b70 b71
  have b73 : passed 10 53171 := fromEdges (by decide +kernel) b72
  have b74 : edgeBlock 10 4793 0 3 := fromChild (p := 53171) (by decide +kernel) b73
  have b75 : edgeBlock 10 4793 1 2 := joinBlocks grp2.2 b74
  have b76 : edgeBlock 10 4793 2 0 := joinBlocks grp2.1 b75
  have b77 : edgeBlock 9 42703 5 0 := by decide +kernel
  have b78 : edgeBlock 9 42703 5 32 := by decide +kernel
  have b79 : edgeBlock 9 42703 6 0 := joinBlocks b77 b78
  exact ⟨b76, b79⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 10 4793 1 4 := by
  have b80 : edgeBlock 9 42703 6 64 := by decide +kernel
  have b81 : edgeBlock 9 42703 7 0 := joinBlocks grp4.2 b80
  have b82 : edgeBlock 9 42703 7 128 := by decide +kernel
  have b83 : edgeBlock 9 42703 8 0 := joinBlocks b81 b82
  have b84 : edgeBlock 9 42703 8 256 := by decide +kernel
  have b85 : edgeBlock 9 42703 9 0 := joinBlocks b83 b84
  have b86 : edgeBlock 9 42703 9 512 := by decide +kernel
  have b87 : edgeBlock 9 42703 10 0 := joinBlocks b85 b86
  have b88 : edgeBlock 9 42703 10 1024 := by decide +kernel
  have b89 : edgeBlock 9 42703 11 0 := joinBlocks b87 b88
  have b90 : edgeBlock 9 42703 11 2048 := by decide +kernel
  have b91 : edgeBlock 9 42703 12 0 := joinBlocks b89 b90
  have b92 : passed 10 42703 := fromEdges (by decide +kernel) b91
  have b93 : edgeBlock 10 4793 0 4 := fromChild (p := 42703) (by decide +kernel) b92
  have b94 : edgeBlock 10 4793 0 5 := by decide +kernel
  have b95 : edgeBlock 10 4793 1 4 := joinBlocks b93 b94
  exact b95

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 10 4793 9 0 ∧ edgeBlock 10 4793 9 512 := by
  have b96 : edgeBlock 10 4793 1 6 := by decide +kernel
  have b97 : edgeBlock 10 4793 2 4 := joinBlocks grp5 b96
  have b98 : edgeBlock 10 4793 3 0 := joinBlocks grp4.1 b97
  have b99 : edgeBlock 10 4793 3 8 := by decide +kernel
  have b100 : edgeBlock 10 4793 4 0 := joinBlocks b98 b99
  have b101 : edgeBlock 10 4793 4 16 := by decide +kernel
  have b102 : edgeBlock 10 4793 5 0 := joinBlocks b100 b101
  have b103 : edgeBlock 10 4793 5 32 := by decide +kernel
  have b104 : edgeBlock 10 4793 6 0 := joinBlocks b102 b103
  have b105 : edgeBlock 10 4793 6 64 := by decide +kernel
  have b106 : edgeBlock 10 4793 7 0 := joinBlocks b104 b105
  have b107 : edgeBlock 10 4793 7 128 := by decide +kernel
  have b108 : edgeBlock 10 4793 8 0 := joinBlocks b106 b107
  have b109 : edgeBlock 10 4793 8 256 := by decide +kernel
  have b110 : edgeBlock 10 4793 9 0 := joinBlocks b108 b109
  have b111 : edgeBlock 10 4793 9 512 := by decide +kernel
  exact ⟨b110, b111⟩

set_option maxHeartbeats 0 in
private theorem grp7 : edgeBlock 11 719 2 0 ∧ edgeBlock 11 719 1 4 ∧ edgeBlock 10 16253 8 0 := by
  have b112 : edgeBlock 10 4793 10 0 := joinBlocks grp6.1 grp6.2
  have b113 : edgeBlock 10 4793 10 1024 := by decide +kernel
  have b114 : edgeBlock 10 4793 11 0 := joinBlocks b112 b113
  have b115 : edgeBlock 10 4793 11 2048 := by decide +kernel
  have b116 : edgeBlock 10 4793 12 0 := joinBlocks b114 b115
  have b117 : edgeBlock 10 4793 12 4096 := by decide +kernel
  have b118 : edgeBlock 10 4793 13 0 := joinBlocks b116 b117
  have b119 : passed 11 4793 := fromEdges (by decide +kernel) b118
  have b120 : edgeBlock 11 719 0 1 := fromChild (p := 4793) (by decide +kernel) b119
  have b121 : edgeBlock 11 719 1 0 := joinBlocks grp0.2.2.2.1 b120
  have b122 : edgeBlock 11 719 1 2 := by decide +kernel
  have b123 : edgeBlock 11 719 2 0 := joinBlocks b121 b122
  have b124 : edgeBlock 11 719 1 4 := by decide +kernel
  have b125 : edgeBlock 10 16253 7 0 := by decide +kernel
  have b126 : edgeBlock 10 16253 7 128 := by decide +kernel
  have b127 : edgeBlock 10 16253 8 0 := joinBlocks b125 b126
  exact ⟨b123, b124, b127⟩

set_option maxHeartbeats 0 in
private theorem grp8 : edgeBlock 11 719 4 0 := by
  have b128 : edgeBlock 10 16253 8 256 := by decide +kernel
  have b129 : edgeBlock 10 16253 9 0 := joinBlocks grp7.2.2 b128
  have b130 : edgeBlock 10 16253 9 512 := by decide +kernel
  have b131 : edgeBlock 10 16253 10 0 := joinBlocks b129 b130
  have b132 : edgeBlock 10 16253 10 1024 := by decide +kernel
  have b133 : edgeBlock 10 16253 11 0 := joinBlocks b131 b132
  have b134 : edgeBlock 10 16253 11 2048 := by decide +kernel
  have b135 : edgeBlock 10 16253 12 0 := joinBlocks b133 b134
  have b136 : passed 11 16253 := fromEdges (by decide +kernel) b135
  have b137 : edgeBlock 11 719 0 6 := fromChild (p := 16253) (by decide +kernel) b136
  have b138 : edgeBlock 11 719 0 7 := by decide +kernel
  have b139 : edgeBlock 11 719 1 6 := joinBlocks b137 b138
  have b140 : edgeBlock 11 719 2 4 := joinBlocks grp7.2.1 b139
  have b141 : edgeBlock 11 719 3 0 := joinBlocks grp7.1 b140
  have b142 : edgeBlock 11 719 3 8 := by decide +kernel
  have b143 : edgeBlock 11 719 4 0 := joinBlocks b141 b142
  exact b143

set_option maxHeartbeats 0 in
private theorem grp9 : edgeBlock 11 719 1 16 ∧ edgeBlock 11 719 1 18 := by
  have b144 : edgeBlock 11 719 1 16 := by decide +kernel
  have b145 : edgeBlock 11 719 0 18 := by decide +kernel
  have b146 : edgeBlock 10 20879 6 0 := by decide +kernel
  have b147 : edgeBlock 10 20879 6 64 := by decide +kernel
  have b148 : edgeBlock 10 20879 7 0 := joinBlocks b146 b147
  have b149 : edgeBlock 10 20879 7 128 := by decide +kernel
  have b150 : edgeBlock 10 20879 8 0 := joinBlocks b148 b149
  have b151 : edgeBlock 10 20879 8 256 := by decide +kernel
  have b152 : edgeBlock 10 20879 9 0 := joinBlocks b150 b151
  have b153 : edgeBlock 10 20879 9 512 := by decide +kernel
  have b154 : edgeBlock 10 20879 10 0 := joinBlocks b152 b153
  have b155 : edgeBlock 10 20879 10 1024 := by decide +kernel
  have b156 : edgeBlock 10 20879 11 0 := joinBlocks b154 b155
  have b157 : passed 11 20879 := fromEdges (by decide +kernel) b156
  have b158 : edgeBlock 11 719 0 19 := fromChild (p := 20879) (by decide +kernel) b157
  have b159 : edgeBlock 11 719 1 18 := joinBlocks b145 b158
  exact ⟨b144, b159⟩

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 11 719 3 16 ∧ edgeBlock 11 719 1 24 ∧ edgeBlock 11 719 0 26 ∧ edgeBlock 10 44453 10 0 := by
  have b160 : edgeBlock 11 719 2 16 := joinBlocks grp9.1 grp9.2
  have b161 : edgeBlock 11 719 2 20 := by decide +kernel
  have b162 : edgeBlock 11 719 3 16 := joinBlocks b160 b161
  have b163 : edgeBlock 11 719 1 24 := by decide +kernel
  have b164 : edgeBlock 11 719 0 26 := by decide +kernel
  have b165 : edgeBlock 10 44453 5 0 := by decide +kernel
  have b166 : edgeBlock 10 44453 5 32 := by decide +kernel
  have b167 : edgeBlock 10 44453 6 0 := joinBlocks b165 b166
  have b168 : edgeBlock 10 44453 6 64 := by decide +kernel
  have b169 : edgeBlock 10 44453 7 0 := joinBlocks b167 b168
  have b170 : edgeBlock 10 44453 7 128 := by decide +kernel
  have b171 : edgeBlock 10 44453 8 0 := joinBlocks b169 b170
  have b172 : edgeBlock 10 44453 8 256 := by decide +kernel
  have b173 : edgeBlock 10 44453 9 0 := joinBlocks b171 b172
  have b174 : edgeBlock 10 44453 9 512 := by decide +kernel
  have b175 : edgeBlock 10 44453 10 0 := joinBlocks b173 b174
  exact ⟨b162, b163, b164, b175⟩

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 11 719 6 0 ∧ edgeBlock 11 719 4 64 ∧ edgeBlock 11 719 4 80 := by
  have b176 : passed 11 44453 := fromEdges (by decide +kernel) grp10.2.2.2
  have b177 : edgeBlock 11 719 0 27 := fromChild (p := 44453) (by decide +kernel) b176
  have b178 : edgeBlock 11 719 1 26 := joinBlocks grp10.2.2.1 b177
  have b179 : edgeBlock 11 719 2 24 := joinBlocks grp10.2.1 b178
  have b180 : edgeBlock 11 719 2 28 := by decide +kernel
  have b181 : edgeBlock 11 719 3 24 := joinBlocks b179 b180
  have b182 : edgeBlock 11 719 4 16 := joinBlocks grp10.1 b181
  have b183 : edgeBlock 11 719 5 0 := joinBlocks grp8 b182
  have b184 : edgeBlock 11 719 4 32 := by decide +kernel
  have b185 : edgeBlock 11 719 4 48 := by decide +kernel
  have b186 : edgeBlock 11 719 5 32 := joinBlocks b184 b185
  have b187 : edgeBlock 11 719 6 0 := joinBlocks b183 b186
  have b188 : edgeBlock 11 719 3 64 := by decide +kernel
  have b189 : edgeBlock 11 719 3 72 := by decide +kernel
  have b190 : edgeBlock 11 719 4 64 := joinBlocks b188 b189
  have b191 : edgeBlock 11 719 4 80 := by decide +kernel
  exact ⟨b187, b190, b191⟩

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 11 719 12 0 := by
  have b192 : edgeBlock 11 719 5 64 := joinBlocks grp11.2.1 grp11.2.2
  have b193 : edgeBlock 11 719 5 96 := by decide +kernel
  have b194 : edgeBlock 11 719 6 64 := joinBlocks b192 b193
  have b195 : edgeBlock 11 719 7 0 := joinBlocks grp11.1 b194
  have b196 : edgeBlock 11 719 6 128 := by decide +kernel
  have b197 : edgeBlock 11 719 6 192 := by decide +kernel
  have b198 : edgeBlock 11 719 7 128 := joinBlocks b196 b197
  have b199 : edgeBlock 11 719 8 0 := joinBlocks b195 b198
  have b200 : edgeBlock 11 719 8 256 := by decide +kernel
  have b201 : edgeBlock 11 719 9 0 := joinBlocks b199 b200
  have b202 : edgeBlock 11 719 9 512 := by decide +kernel
  have b203 : edgeBlock 11 719 10 0 := joinBlocks b201 b202
  have b204 : edgeBlock 11 719 10 1024 := by decide +kernel
  have b205 : edgeBlock 11 719 11 0 := joinBlocks b203 b204
  have b206 : edgeBlock 11 719 11 2048 := by decide +kernel
  have b207 : edgeBlock 11 719 12 0 := joinBlocks b205 b206
  exact b207

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 12 139 1 0 ∧ edgeBlock 12 139 0 2 ∧ edgeBlock 11 1277 1 0 ∧ edgeBlock 11 1277 0 2 ∧ edgeBlock 10 16091 10 0 ∧ edgeBlock 10 16091 10 1024 := by
  have b208 : edgeBlock 11 719 12 4096 := by decide +kernel
  have b209 : edgeBlock 11 719 13 0 := joinBlocks grp12 b208
  have b210 : edgeBlock 11 719 13 8192 := by decide +kernel
  have b211 : edgeBlock 11 719 14 0 := joinBlocks b209 b210
  have b212 : passed 12 719 := fromEdges (by decide +kernel) b211
  have b213 : edgeBlock 12 139 0 1 := fromChild (p := 719) (by decide +kernel) b212
  have b214 : edgeBlock 12 139 1 0 := joinBlocks grp0.2.2.1 b213
  have b215 : edgeBlock 12 139 0 2 := by decide +kernel
  have b216 : edgeBlock 11 1277 1 0 := by decide +kernel
  have b217 : edgeBlock 11 1277 0 2 := by decide +kernel
  have b218 : edgeBlock 10 16091 8 0 := by decide +kernel
  have b219 : edgeBlock 10 16091 8 256 := by decide +kernel
  have b220 : edgeBlock 10 16091 9 0 := joinBlocks b218 b219
  have b221 : edgeBlock 10 16091 9 512 := by decide +kernel
  have b222 : edgeBlock 10 16091 10 0 := joinBlocks b220 b221
  have b223 : edgeBlock 10 16091 10 1024 := by decide +kernel
  exact ⟨b214, b215, b216, b217, b222, b223⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 11 1277 2 0 ∧ edgeBlock 10 19841 5 0 := by
  have b224 : edgeBlock 10 16091 11 0 := joinBlocks grp13.2.2.2.2.1 grp13.2.2.2.2.2
  have b225 : edgeBlock 10 16091 11 2048 := by decide +kernel
  have b226 : edgeBlock 10 16091 12 0 := joinBlocks b224 b225
  have b227 : passed 11 16091 := fromEdges (by decide +kernel) b226
  have b228 : edgeBlock 11 1277 0 3 := fromChild (p := 16091) (by decide +kernel) b227
  have b229 : edgeBlock 11 1277 1 2 := joinBlocks grp13.2.2.2.1 b228
  have b230 : edgeBlock 11 1277 2 0 := joinBlocks grp13.2.2.1 b229
  have b231 : edgeBlock 10 19841 2 0 := by decide +kernel
  have b232 : edgeBlock 10 19841 1 4 := by decide +kernel
  have b233 : edgeBlock 10 19841 1 6 := by decide +kernel
  have b234 : edgeBlock 10 19841 2 4 := joinBlocks b232 b233
  have b235 : edgeBlock 10 19841 3 0 := joinBlocks b231 b234
  have b236 : edgeBlock 10 19841 3 8 := by decide +kernel
  have b237 : edgeBlock 10 19841 4 0 := joinBlocks b235 b236
  have b238 : edgeBlock 10 19841 4 16 := by decide +kernel
  have b239 : edgeBlock 10 19841 5 0 := joinBlocks b237 b238
  exact ⟨b230, b239⟩

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 11 1277 1 4 := by
  have b240 : edgeBlock 10 19841 5 32 := by decide +kernel
  have b241 : edgeBlock 10 19841 6 0 := joinBlocks grp14.2 b240
  have b242 : edgeBlock 10 19841 6 64 := by decide +kernel
  have b243 : edgeBlock 10 19841 7 0 := joinBlocks b241 b242
  have b244 : edgeBlock 10 19841 7 128 := by decide +kernel
  have b245 : edgeBlock 10 19841 8 0 := joinBlocks b243 b244
  have b246 : edgeBlock 10 19841 8 256 := by decide +kernel
  have b247 : edgeBlock 10 19841 9 0 := joinBlocks b245 b246
  have b248 : edgeBlock 10 19841 9 512 := by decide +kernel
  have b249 : edgeBlock 10 19841 10 0 := joinBlocks b247 b248
  have b250 : edgeBlock 10 19841 10 1024 := by decide +kernel
  have b251 : edgeBlock 10 19841 11 0 := joinBlocks b249 b250
  have b252 : passed 11 19841 := fromEdges (by decide +kernel) b251
  have b253 : edgeBlock 11 1277 0 4 := fromChild (p := 19841) (by decide +kernel) b252
  have b254 : edgeBlock 11 1277 0 5 := by decide +kernel
  have b255 : edgeBlock 11 1277 1 4 := joinBlocks b253 b254
  exact b255

set_option maxHeartbeats 0 in
private theorem grp16 : edgeBlock 11 1277 9 0 ∧ edgeBlock 11 1277 9 512 := by
  have b256 : edgeBlock 11 1277 1 6 := by decide +kernel
  have b257 : edgeBlock 11 1277 2 4 := joinBlocks grp15 b256
  have b258 : edgeBlock 11 1277 3 0 := joinBlocks grp14.1 b257
  have b259 : edgeBlock 11 1277 3 8 := by decide +kernel
  have b260 : edgeBlock 11 1277 4 0 := joinBlocks b258 b259
  have b261 : edgeBlock 11 1277 4 16 := by decide +kernel
  have b262 : edgeBlock 11 1277 5 0 := joinBlocks b260 b261
  have b263 : edgeBlock 11 1277 5 32 := by decide +kernel
  have b264 : edgeBlock 11 1277 6 0 := joinBlocks b262 b263
  have b265 : edgeBlock 11 1277 6 64 := by decide +kernel
  have b266 : edgeBlock 11 1277 7 0 := joinBlocks b264 b265
  have b267 : edgeBlock 11 1277 7 128 := by decide +kernel
  have b268 : edgeBlock 11 1277 8 0 := joinBlocks b266 b267
  have b269 : edgeBlock 11 1277 8 256 := by decide +kernel
  have b270 : edgeBlock 11 1277 9 0 := joinBlocks b268 b269
  have b271 : edgeBlock 11 1277 9 512 := by decide +kernel
  exact ⟨b270, b271⟩

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 12 139 2 0 ∧ edgeBlock 12 139 1 4 ∧ edgeBlock 11 3529 9 0 ∧ edgeBlock 11 3529 9 512 := by
  have b272 : edgeBlock 11 1277 10 0 := joinBlocks grp16.1 grp16.2
  have b273 : edgeBlock 11 1277 10 1024 := by decide +kernel
  have b274 : edgeBlock 11 1277 11 0 := joinBlocks b272 b273
  have b275 : edgeBlock 11 1277 11 2048 := by decide +kernel
  have b276 : edgeBlock 11 1277 12 0 := joinBlocks b274 b275
  have b277 : edgeBlock 11 1277 12 4096 := by decide +kernel
  have b278 : edgeBlock 11 1277 13 0 := joinBlocks b276 b277
  have b279 : passed 12 1277 := fromEdges (by decide +kernel) b278
  have b280 : edgeBlock 12 139 0 3 := fromChild (p := 1277) (by decide +kernel) b279
  have b281 : edgeBlock 12 139 1 2 := joinBlocks grp13.2.1 b280
  have b282 : edgeBlock 12 139 2 0 := joinBlocks grp13.1 b281
  have b283 : edgeBlock 12 139 1 4 := by decide +kernel
  have b284 : edgeBlock 11 3529 8 0 := by decide +kernel
  have b285 : edgeBlock 11 3529 8 256 := by decide +kernel
  have b286 : edgeBlock 11 3529 9 0 := joinBlocks b284 b285
  have b287 : edgeBlock 11 3529 9 512 := by decide +kernel
  exact ⟨b282, b283, b286, b287⟩

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 12 139 0 6 ∧ edgeBlock 9 36899 10 0 := by
  have b288 : edgeBlock 11 3529 10 0 := joinBlocks grp17.2.2.1 grp17.2.2.2
  have b289 : edgeBlock 11 3529 10 1024 := by decide +kernel
  have b290 : edgeBlock 11 3529 11 0 := joinBlocks b288 b289
  have b291 : edgeBlock 11 3529 11 2048 := by decide +kernel
  have b292 : edgeBlock 11 3529 12 0 := joinBlocks b290 b291
  have b293 : passed 12 3529 := fromEdges (by decide +kernel) b292
  have b294 : edgeBlock 12 139 0 6 := fromChild (p := 3529) (by decide +kernel) b293
  have b295 : edgeBlock 9 36899 6 0 := by decide +kernel
  have b296 : edgeBlock 9 36899 6 64 := by decide +kernel
  have b297 : edgeBlock 9 36899 7 0 := joinBlocks b295 b296
  have b298 : edgeBlock 9 36899 7 128 := by decide +kernel
  have b299 : edgeBlock 9 36899 8 0 := joinBlocks b297 b298
  have b300 : edgeBlock 9 36899 8 256 := by decide +kernel
  have b301 : edgeBlock 9 36899 9 0 := joinBlocks b299 b300
  have b302 : edgeBlock 9 36899 9 512 := by decide +kernel
  have b303 : edgeBlock 9 36899 10 0 := joinBlocks b301 b302
  exact ⟨b294, b303⟩

set_option maxHeartbeats 0 in
private theorem grp19 : edgeBlock 10 10037 5 0 := by
  have b304 : edgeBlock 9 36899 10 1024 := by decide +kernel
  have b305 : edgeBlock 9 36899 11 0 := joinBlocks grp18.2 b304
  have b306 : edgeBlock 9 36899 11 2048 := by decide +kernel
  have b307 : edgeBlock 9 36899 12 0 := joinBlocks b305 b306
  have b308 : passed 10 36899 := fromEdges (by decide +kernel) b307
  have b309 : edgeBlock 10 10037 0 0 := fromChild (p := 36899) (by decide +kernel) b308
  have b310 : edgeBlock 10 10037 0 1 := by decide +kernel
  have b311 : edgeBlock 10 10037 1 0 := joinBlocks b309 b310
  have b312 : edgeBlock 10 10037 1 2 := by decide +kernel
  have b313 : edgeBlock 10 10037 2 0 := joinBlocks b311 b312
  have b314 : edgeBlock 10 10037 2 4 := by decide +kernel
  have b315 : edgeBlock 10 10037 3 0 := joinBlocks b313 b314
  have b316 : edgeBlock 10 10037 3 8 := by decide +kernel
  have b317 : edgeBlock 10 10037 4 0 := joinBlocks b315 b316
  have b318 : edgeBlock 10 10037 4 16 := by decide +kernel
  have b319 : edgeBlock 10 10037 5 0 := joinBlocks b317 b318
  exact b319

set_option maxHeartbeats 0 in
private theorem grp20 : edgeBlock 11 2213 0 0 := by
  have b320 : edgeBlock 10 10037 5 32 := by decide +kernel
  have b321 : edgeBlock 10 10037 6 0 := joinBlocks grp19 b320
  have b322 : edgeBlock 10 10037 6 64 := by decide +kernel
  have b323 : edgeBlock 10 10037 7 0 := joinBlocks b321 b322
  have b324 : edgeBlock 10 10037 7 128 := by decide +kernel
  have b325 : edgeBlock 10 10037 8 0 := joinBlocks b323 b324
  have b326 : edgeBlock 10 10037 8 256 := by decide +kernel
  have b327 : edgeBlock 10 10037 9 0 := joinBlocks b325 b326
  have b328 : edgeBlock 10 10037 9 512 := by decide +kernel
  have b329 : edgeBlock 10 10037 10 0 := joinBlocks b327 b328
  have b330 : edgeBlock 10 10037 10 1024 := by decide +kernel
  have b331 : edgeBlock 10 10037 11 0 := joinBlocks b329 b330
  have b332 : edgeBlock 10 10037 11 2048 := by decide +kernel
  have b333 : edgeBlock 10 10037 12 0 := joinBlocks b331 b332
  have b334 : passed 11 10037 := fromEdges (by decide +kernel) b333
  have b335 : edgeBlock 11 2213 0 0 := fromChild (p := 10037) (by decide +kernel) b334
  exact b335

set_option maxHeartbeats 0 in
private theorem grp21 : edgeBlock 11 2213 2 0 ∧ edgeBlock 10 17159 1 0 ∧ edgeBlock 10 17159 0 2 ∧ edgeBlock 8 562427 9 0 ∧ edgeBlock 8 562427 9 512 := by
  have b336 : edgeBlock 11 2213 0 1 := by decide +kernel
  have b337 : edgeBlock 11 2213 1 0 := joinBlocks grp20 b336
  have b338 : edgeBlock 11 2213 1 2 := by decide +kernel
  have b339 : edgeBlock 11 2213 2 0 := joinBlocks b337 b338
  have b340 : edgeBlock 10 17159 1 0 := by decide +kernel
  have b341 : edgeBlock 10 17159 0 2 := by decide +kernel
  have b342 : edgeBlock 8 562427 5 0 := by decide +kernel
  have b343 : edgeBlock 8 562427 5 32 := by decide +kernel
  have b344 : edgeBlock 8 562427 6 0 := joinBlocks b342 b343
  have b345 : edgeBlock 8 562427 6 64 := by decide +kernel
  have b346 : edgeBlock 8 562427 7 0 := joinBlocks b344 b345
  have b347 : edgeBlock 8 562427 7 128 := by decide +kernel
  have b348 : edgeBlock 8 562427 8 0 := joinBlocks b346 b347
  have b349 : edgeBlock 8 562427 8 256 := by decide +kernel
  have b350 : edgeBlock 8 562427 9 0 := joinBlocks b348 b349
  have b351 : edgeBlock 8 562427 9 512 := by decide +kernel
  exact ⟨b339, b340, b341, b350, b351⟩

set_option maxHeartbeats 0 in
private theorem grp22 : edgeBlock 9 182813 6 0 ∧ edgeBlock 9 182813 6 64 := by
  have b352 : edgeBlock 8 562427 10 0 := joinBlocks grp21.2.2.2.1 grp21.2.2.2.2
  have b353 : passed 9 562427 := fromEdges (by decide +kernel) b352
  have b354 : edgeBlock 9 182813 0 0 := fromChild (p := 562427) (by decide +kernel) b353
  have b355 : edgeBlock 9 182813 0 1 := by decide +kernel
  have b356 : edgeBlock 9 182813 1 0 := joinBlocks b354 b355
  have b357 : edgeBlock 9 182813 1 2 := by decide +kernel
  have b358 : edgeBlock 9 182813 2 0 := joinBlocks b356 b357
  have b359 : edgeBlock 9 182813 2 4 := by decide +kernel
  have b360 : edgeBlock 9 182813 3 0 := joinBlocks b358 b359
  have b361 : edgeBlock 9 182813 3 8 := by decide +kernel
  have b362 : edgeBlock 9 182813 4 0 := joinBlocks b360 b361
  have b363 : edgeBlock 9 182813 4 16 := by decide +kernel
  have b364 : edgeBlock 9 182813 5 0 := joinBlocks b362 b363
  have b365 : edgeBlock 9 182813 5 32 := by decide +kernel
  have b366 : edgeBlock 9 182813 6 0 := joinBlocks b364 b365
  have b367 : edgeBlock 9 182813 6 64 := by decide +kernel
  exact ⟨b366, b367⟩

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 10 17159 4 0 ∧ edgeBlock 10 17159 4 16 := by
  have b368 : edgeBlock 9 182813 7 0 := joinBlocks grp22.1 grp22.2
  have b369 : edgeBlock 9 182813 7 128 := by decide +kernel
  have b370 : edgeBlock 9 182813 8 0 := joinBlocks b368 b369
  have b371 : edgeBlock 9 182813 8 256 := by decide +kernel
  have b372 : edgeBlock 9 182813 9 0 := joinBlocks b370 b371
  have b373 : edgeBlock 9 182813 9 512 := by decide +kernel
  have b374 : edgeBlock 9 182813 10 0 := joinBlocks b372 b373
  have b375 : passed 10 182813 := fromEdges (by decide +kernel) b374
  have b376 : edgeBlock 10 17159 0 3 := fromChild (p := 182813) (by decide +kernel) b375
  have b377 : edgeBlock 10 17159 1 2 := joinBlocks grp21.2.2.1 b376
  have b378 : edgeBlock 10 17159 2 0 := joinBlocks grp21.2.1 b377
  have b379 : edgeBlock 10 17159 2 4 := by decide +kernel
  have b380 : edgeBlock 10 17159 3 0 := joinBlocks b378 b379
  have b381 : edgeBlock 10 17159 3 8 := by decide +kernel
  have b382 : edgeBlock 10 17159 4 0 := joinBlocks b380 b381
  have b383 : edgeBlock 10 17159 4 16 := by decide +kernel
  exact ⟨b382, b383⟩

set_option maxHeartbeats 0 in
private theorem grp24 : edgeBlock 11 2213 0 4 ∧ edgeBlock 11 2213 0 5 := by
  have b384 : edgeBlock 10 17159 5 0 := joinBlocks grp23.1 grp23.2
  have b385 : edgeBlock 10 17159 5 32 := by decide +kernel
  have b386 : edgeBlock 10 17159 6 0 := joinBlocks b384 b385
  have b387 : edgeBlock 10 17159 6 64 := by decide +kernel
  have b388 : edgeBlock 10 17159 7 0 := joinBlocks b386 b387
  have b389 : edgeBlock 10 17159 7 128 := by decide +kernel
  have b390 : edgeBlock 10 17159 8 0 := joinBlocks b388 b389
  have b391 : edgeBlock 10 17159 8 256 := by decide +kernel
  have b392 : edgeBlock 10 17159 9 0 := joinBlocks b390 b391
  have b393 : edgeBlock 10 17159 9 512 := by decide +kernel
  have b394 : edgeBlock 10 17159 10 0 := joinBlocks b392 b393
  have b395 : edgeBlock 10 17159 10 1024 := by decide +kernel
  have b396 : edgeBlock 10 17159 11 0 := joinBlocks b394 b395
  have b397 : passed 11 17159 := fromEdges (by decide +kernel) b396
  have b398 : edgeBlock 11 2213 0 4 := fromChild (p := 17159) (by decide +kernel) b397
  have b399 : edgeBlock 11 2213 0 5 := by decide +kernel
  exact ⟨b398, b399⟩

set_option maxHeartbeats 0 in
private theorem grp25 : edgeBlock 11 2213 9 0 := by
  have b400 : edgeBlock 11 2213 1 4 := joinBlocks grp24.1 grp24.2
  have b401 : edgeBlock 11 2213 1 6 := by decide +kernel
  have b402 : edgeBlock 11 2213 2 4 := joinBlocks b400 b401
  have b403 : edgeBlock 11 2213 3 0 := joinBlocks grp21.1 b402
  have b404 : edgeBlock 11 2213 3 8 := by decide +kernel
  have b405 : edgeBlock 11 2213 4 0 := joinBlocks b403 b404
  have b406 : edgeBlock 11 2213 4 16 := by decide +kernel
  have b407 : edgeBlock 11 2213 5 0 := joinBlocks b405 b406
  have b408 : edgeBlock 11 2213 5 32 := by decide +kernel
  have b409 : edgeBlock 11 2213 6 0 := joinBlocks b407 b408
  have b410 : edgeBlock 11 2213 6 64 := by decide +kernel
  have b411 : edgeBlock 11 2213 7 0 := joinBlocks b409 b410
  have b412 : edgeBlock 11 2213 7 128 := by decide +kernel
  have b413 : edgeBlock 11 2213 8 0 := joinBlocks b411 b412
  have b414 : edgeBlock 11 2213 8 256 := by decide +kernel
  have b415 : edgeBlock 11 2213 9 0 := joinBlocks b413 b414
  exact b415

set_option maxHeartbeats 0 in
private theorem grp26 : edgeBlock 12 139 4 0 ∧ edgeBlock 12 139 1 16 ∧ edgeBlock 11 6221 9 0 ∧ edgeBlock 11 6221 9 512 := by
  have b416 : edgeBlock 11 2213 9 512 := by decide +kernel
  have b417 : edgeBlock 11 2213 10 0 := joinBlocks grp25 b416
  have b418 : edgeBlock 11 2213 10 1024 := by decide +kernel
  have b419 : edgeBlock 11 2213 11 0 := joinBlocks b417 b418
  have b420 : edgeBlock 11 2213 11 2048 := by decide +kernel
  have b421 : edgeBlock 11 2213 12 0 := joinBlocks b419 b420
  have b422 : passed 12 2213 := fromEdges (by decide +kernel) b421
  have b423 : edgeBlock 12 139 0 7 := fromChild (p := 2213) (by decide +kernel) b422
  have b424 : edgeBlock 12 139 1 6 := joinBlocks grp18.1 b423
  have b425 : edgeBlock 12 139 2 4 := joinBlocks grp17.2.1 b424
  have b426 : edgeBlock 12 139 3 0 := joinBlocks grp17.1 b425
  have b427 : edgeBlock 12 139 3 8 := by decide +kernel
  have b428 : edgeBlock 12 139 4 0 := joinBlocks b426 b427
  have b429 : edgeBlock 12 139 1 16 := by decide +kernel
  have b430 : edgeBlock 11 6221 9 0 := by decide +kernel
  have b431 : edgeBlock 11 6221 9 512 := by decide +kernel
  exact ⟨b428, b429, b430, b431⟩

set_option maxHeartbeats 0 in
private theorem grp27 : edgeBlock 12 139 2 16 ∧ edgeBlock 12 139 0 20 ∧ edgeBlock 11 5171 1 0 ∧ edgeBlock 11 5171 0 2 ∧ edgeBlock 10 35963 3 0 := by
  have b432 : edgeBlock 11 6221 10 0 := joinBlocks grp26.2.2.1 grp26.2.2.2
  have b433 : edgeBlock 11 6221 10 1024 := by decide +kernel
  have b434 : edgeBlock 11 6221 11 0 := joinBlocks b432 b433
  have b435 : passed 12 6221 := fromEdges (by decide +kernel) b434
  have b436 : edgeBlock 12 139 0 18 := fromChild (p := 6221) (by decide +kernel) b435
  have b437 : edgeBlock 12 139 0 19 := by decide +kernel
  have b438 : edgeBlock 12 139 1 18 := joinBlocks b436 b437
  have b439 : edgeBlock 12 139 2 16 := joinBlocks grp26.2.1 b438
  have b440 : edgeBlock 12 139 0 20 := by decide +kernel
  have b441 : edgeBlock 11 5171 1 0 := by decide +kernel
  have b442 : edgeBlock 11 5171 0 2 := by decide +kernel
  have b443 : edgeBlock 10 35963 1 0 := by decide +kernel
  have b444 : edgeBlock 10 35963 1 2 := by decide +kernel
  have b445 : edgeBlock 10 35963 2 0 := joinBlocks b443 b444
  have b446 : edgeBlock 10 35963 2 4 := by decide +kernel
  have b447 : edgeBlock 10 35963 3 0 := joinBlocks b445 b446
  exact ⟨b439, b440, b441, b442, b447⟩

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 11 5171 0 3 := by
  have b448 : edgeBlock 10 35963 3 8 := by decide +kernel
  have b449 : edgeBlock 10 35963 4 0 := joinBlocks grp27.2.2.2.2 b448
  have b450 : edgeBlock 10 35963 4 16 := by decide +kernel
  have b451 : edgeBlock 10 35963 5 0 := joinBlocks b449 b450
  have b452 : edgeBlock 10 35963 5 32 := by decide +kernel
  have b453 : edgeBlock 10 35963 6 0 := joinBlocks b451 b452
  have b454 : edgeBlock 10 35963 6 64 := by decide +kernel
  have b455 : edgeBlock 10 35963 7 0 := joinBlocks b453 b454
  have b456 : edgeBlock 10 35963 7 128 := by decide +kernel
  have b457 : edgeBlock 10 35963 8 0 := joinBlocks b455 b456
  have b458 : edgeBlock 10 35963 8 256 := by decide +kernel
  have b459 : edgeBlock 10 35963 9 0 := joinBlocks b457 b458
  have b460 : edgeBlock 10 35963 9 512 := by decide +kernel
  have b461 : edgeBlock 10 35963 10 0 := joinBlocks b459 b460
  have b462 : passed 11 35963 := fromEdges (by decide +kernel) b461
  have b463 : edgeBlock 11 5171 0 3 := fromChild (p := 35963) (by decide +kernel) b462
  exact b463

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 11 5171 9 0 := by
  have b464 : edgeBlock 11 5171 1 2 := joinBlocks grp27.2.2.2.1 grp28
  have b465 : edgeBlock 11 5171 2 0 := joinBlocks grp27.2.2.1 b464
  have b466 : edgeBlock 11 5171 2 4 := by decide +kernel
  have b467 : edgeBlock 11 5171 3 0 := joinBlocks b465 b466
  have b468 : edgeBlock 11 5171 3 8 := by decide +kernel
  have b469 : edgeBlock 11 5171 4 0 := joinBlocks b467 b468
  have b470 : edgeBlock 11 5171 4 16 := by decide +kernel
  have b471 : edgeBlock 11 5171 5 0 := joinBlocks b469 b470
  have b472 : edgeBlock 11 5171 5 32 := by decide +kernel
  have b473 : edgeBlock 11 5171 6 0 := joinBlocks b471 b472
  have b474 : edgeBlock 11 5171 6 64 := by decide +kernel
  have b475 : edgeBlock 11 5171 7 0 := joinBlocks b473 b474
  have b476 : edgeBlock 11 5171 7 128 := by decide +kernel
  have b477 : edgeBlock 11 5171 8 0 := joinBlocks b475 b476
  have b478 : edgeBlock 11 5171 8 256 := by decide +kernel
  have b479 : edgeBlock 11 5171 9 0 := joinBlocks b477 b478
  exact b479

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 12 139 3 16 ∧ edgeBlock 12 139 0 24 ∧ edgeBlock 10 25943 11 0 := by
  have b480 : edgeBlock 11 5171 9 512 := by decide +kernel
  have b481 : edgeBlock 11 5171 10 0 := joinBlocks grp29 b480
  have b482 : edgeBlock 11 5171 10 1024 := by decide +kernel
  have b483 : edgeBlock 11 5171 11 0 := joinBlocks b481 b482
  have b484 : passed 12 5171 := fromEdges (by decide +kernel) b483
  have b485 : edgeBlock 12 139 0 21 := fromChild (p := 5171) (by decide +kernel) b484
  have b486 : edgeBlock 12 139 1 20 := joinBlocks grp27.2.1 b485
  have b487 : edgeBlock 12 139 1 22 := by decide +kernel
  have b488 : edgeBlock 12 139 2 20 := joinBlocks b486 b487
  have b489 : edgeBlock 12 139 3 16 := joinBlocks grp27.1 b488
  have b490 : edgeBlock 12 139 0 24 := by decide +kernel
  have b491 : edgeBlock 10 25943 9 0 := by decide +kernel
  have b492 : edgeBlock 10 25943 9 512 := by decide +kernel
  have b493 : edgeBlock 10 25943 10 0 := joinBlocks b491 b492
  have b494 : edgeBlock 10 25943 10 1024 := by decide +kernel
  have b495 : edgeBlock 10 25943 11 0 := joinBlocks b493 b494
  exact ⟨b489, b490, b495⟩

set_option maxHeartbeats 0 in
private theorem grp31 : edgeBlock 11 6007 0 0 ∧ passed 10 161093 := by
  have b496 : passed 11 25943 := fromEdges (by decide +kernel) grp30.2.2
  have b497 : edgeBlock 11 6007 0 0 := fromChild (p := 25943) (by decide +kernel) b496
  have b498 : edgeBlock 9 161093 4 0 := by decide +kernel
  have b499 : edgeBlock 9 161093 4 16 := by decide +kernel
  have b500 : edgeBlock 9 161093 5 0 := joinBlocks b498 b499
  have b501 : edgeBlock 9 161093 5 32 := by decide +kernel
  have b502 : edgeBlock 9 161093 6 0 := joinBlocks b500 b501
  have b503 : edgeBlock 9 161093 6 64 := by decide +kernel
  have b504 : edgeBlock 9 161093 7 0 := joinBlocks b502 b503
  have b505 : edgeBlock 9 161093 7 128 := by decide +kernel
  have b506 : edgeBlock 9 161093 8 0 := joinBlocks b504 b505
  have b507 : edgeBlock 9 161093 8 256 := by decide +kernel
  have b508 : edgeBlock 9 161093 9 0 := joinBlocks b506 b507
  have b509 : edgeBlock 9 161093 9 512 := by decide +kernel
  have b510 : edgeBlock 9 161093 10 0 := joinBlocks b508 b509
  have b511 : passed 10 161093 := fromEdges (by decide +kernel) b510
  exact ⟨b497, b511⟩

set_option maxHeartbeats 0 in
private theorem grp32 : edgeBlock 10 33317 7 0 ∧ edgeBlock 10 33317 7 128 := by
  have b512 : edgeBlock 10 33317 0 0 := fromChild (p := 161093) (by decide +kernel) grp31.2
  have b513 : edgeBlock 10 33317 0 1 := by decide +kernel
  have b514 : edgeBlock 10 33317 1 0 := joinBlocks b512 b513
  have b515 : edgeBlock 10 33317 1 2 := by decide +kernel
  have b516 : edgeBlock 10 33317 2 0 := joinBlocks b514 b515
  have b517 : edgeBlock 10 33317 2 4 := by decide +kernel
  have b518 : edgeBlock 10 33317 3 0 := joinBlocks b516 b517
  have b519 : edgeBlock 10 33317 3 8 := by decide +kernel
  have b520 : edgeBlock 10 33317 4 0 := joinBlocks b518 b519
  have b521 : edgeBlock 10 33317 4 16 := by decide +kernel
  have b522 : edgeBlock 10 33317 5 0 := joinBlocks b520 b521
  have b523 : edgeBlock 10 33317 5 32 := by decide +kernel
  have b524 : edgeBlock 10 33317 6 0 := joinBlocks b522 b523
  have b525 : edgeBlock 10 33317 6 64 := by decide +kernel
  have b526 : edgeBlock 10 33317 7 0 := joinBlocks b524 b525
  have b527 : edgeBlock 10 33317 7 128 := by decide +kernel
  exact ⟨b526, b527⟩

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 11 6007 5 0 := by
  have b528 : edgeBlock 10 33317 8 0 := joinBlocks grp32.1 grp32.2
  have b529 : edgeBlock 10 33317 8 256 := by decide +kernel
  have b530 : edgeBlock 10 33317 9 0 := joinBlocks b528 b529
  have b531 : edgeBlock 10 33317 9 512 := by decide +kernel
  have b532 : edgeBlock 10 33317 10 0 := joinBlocks b530 b531
  have b533 : passed 11 33317 := fromEdges (by decide +kernel) b532
  have b534 : edgeBlock 11 6007 0 1 := fromChild (p := 33317) (by decide +kernel) b533
  have b535 : edgeBlock 11 6007 1 0 := joinBlocks grp31.1 b534
  have b536 : edgeBlock 11 6007 1 2 := by decide +kernel
  have b537 : edgeBlock 11 6007 2 0 := joinBlocks b535 b536
  have b538 : edgeBlock 11 6007 2 4 := by decide +kernel
  have b539 : edgeBlock 11 6007 3 0 := joinBlocks b537 b538
  have b540 : edgeBlock 11 6007 3 8 := by decide +kernel
  have b541 : edgeBlock 11 6007 4 0 := joinBlocks b539 b540
  have b542 : edgeBlock 11 6007 4 16 := by decide +kernel
  have b543 : edgeBlock 11 6007 5 0 := joinBlocks b541 b542
  exact b543

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 12 139 1 24 ∧ edgeBlock 12 139 1 26 := by
  have b544 : edgeBlock 11 6007 5 32 := by decide +kernel
  have b545 : edgeBlock 11 6007 6 0 := joinBlocks grp33 b544
  have b546 : edgeBlock 11 6007 6 64 := by decide +kernel
  have b547 : edgeBlock 11 6007 7 0 := joinBlocks b545 b546
  have b548 : edgeBlock 11 6007 7 128 := by decide +kernel
  have b549 : edgeBlock 11 6007 8 0 := joinBlocks b547 b548
  have b550 : edgeBlock 11 6007 8 256 := by decide +kernel
  have b551 : edgeBlock 11 6007 9 0 := joinBlocks b549 b550
  have b552 : edgeBlock 11 6007 9 512 := by decide +kernel
  have b553 : edgeBlock 11 6007 10 0 := joinBlocks b551 b552
  have b554 : edgeBlock 11 6007 10 1024 := by decide +kernel
  have b555 : edgeBlock 11 6007 11 0 := joinBlocks b553 b554
  have b556 : passed 12 6007 := fromEdges (by decide +kernel) b555
  have b557 : edgeBlock 12 139 0 25 := fromChild (p := 6007) (by decide +kernel) b556
  have b558 : edgeBlock 12 139 1 24 := joinBlocks grp30.2.1 b557
  have b559 : edgeBlock 12 139 1 26 := by decide +kernel
  exact ⟨b558, b559⟩

set_option maxHeartbeats 0 in
private theorem grp35 : edgeBlock 12 139 5 0 ∧ edgeBlock 12 139 3 32 := by
  have b560 : edgeBlock 12 139 2 24 := joinBlocks grp34.1 grp34.2
  have b561 : edgeBlock 12 139 2 28 := by decide +kernel
  have b562 : edgeBlock 12 139 3 24 := joinBlocks b560 b561
  have b563 : edgeBlock 12 139 4 16 := joinBlocks grp30.1 b562
  have b564 : edgeBlock 12 139 5 0 := joinBlocks grp26.1 b563
  have b565 : edgeBlock 12 139 0 32 := by decide +kernel
  have b566 : edgeBlock 11 11353 9 0 := by decide +kernel
  have b567 : edgeBlock 11 11353 9 512 := by decide +kernel
  have b568 : edgeBlock 11 11353 10 0 := joinBlocks b566 b567
  have b569 : passed 12 11353 := fromEdges (by decide +kernel) b568
  have b570 : edgeBlock 12 139 0 33 := fromChild (p := 11353) (by decide +kernel) b569
  have b571 : edgeBlock 12 139 1 32 := joinBlocks b565 b570
  have b572 : edgeBlock 12 139 1 34 := by decide +kernel
  have b573 : edgeBlock 12 139 2 32 := joinBlocks b571 b572
  have b574 : edgeBlock 12 139 2 36 := by decide +kernel
  have b575 : edgeBlock 12 139 3 32 := joinBlocks b573 b574
  exact ⟨b564, b575⟩

set_option maxHeartbeats 0 in
private theorem grp36 : edgeBlock 12 139 8 0 ∧ edgeBlock 12 139 8 256 := by
  have b576 : edgeBlock 12 139 3 40 := by decide +kernel
  have b577 : edgeBlock 12 139 4 32 := joinBlocks grp35.2 b576
  have b578 : edgeBlock 12 139 4 48 := by decide +kernel
  have b579 : edgeBlock 12 139 5 32 := joinBlocks b577 b578
  have b580 : edgeBlock 12 139 6 0 := joinBlocks grp35.1 b579
  have b581 : edgeBlock 12 139 4 64 := by decide +kernel
  have b582 : edgeBlock 12 139 4 80 := by decide +kernel
  have b583 : edgeBlock 12 139 5 64 := joinBlocks b581 b582
  have b584 : edgeBlock 12 139 5 96 := by decide +kernel
  have b585 : edgeBlock 12 139 6 64 := joinBlocks b583 b584
  have b586 : edgeBlock 12 139 7 0 := joinBlocks b580 b585
  have b587 : edgeBlock 12 139 6 128 := by decide +kernel
  have b588 : edgeBlock 12 139 6 192 := by decide +kernel
  have b589 : edgeBlock 12 139 7 128 := joinBlocks b587 b588
  have b590 : edgeBlock 12 139 8 0 := joinBlocks b586 b589
  have b591 : edgeBlock 12 139 8 256 := by decide +kernel
  exact ⟨b590, b591⟩

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 13 19 2 0 ∧ edgeBlock 12 239 0 0 := by
  have b592 : edgeBlock 12 139 9 0 := joinBlocks grp36.1 grp36.2
  have b593 : edgeBlock 12 139 9 512 := by decide +kernel
  have b594 : edgeBlock 12 139 10 0 := joinBlocks b592 b593
  have b595 : edgeBlock 12 139 10 1024 := by decide +kernel
  have b596 : edgeBlock 12 139 11 0 := joinBlocks b594 b595
  have b597 : edgeBlock 12 139 11 2048 := by decide +kernel
  have b598 : edgeBlock 12 139 12 0 := joinBlocks b596 b597
  have b599 : edgeBlock 12 139 12 4096 := by decide +kernel
  have b600 : edgeBlock 12 139 13 0 := joinBlocks b598 b599
  have b601 : edgeBlock 12 139 13 8192 := by decide +kernel
  have b602 : edgeBlock 12 139 14 0 := joinBlocks b600 b601
  have b603 : passed 13 139 := fromEdges (by decide +kernel) b602
  have b604 : edgeBlock 13 19 0 3 := fromChild (p := 139) (by decide +kernel) b603
  have b605 : edgeBlock 13 19 1 2 := joinBlocks grp0.2.1 b604
  have b606 : edgeBlock 13 19 2 0 := joinBlocks grp0.1 b605
  have b607 : edgeBlock 12 239 0 0 := by decide +kernel
  exact ⟨b606, b607⟩

set_option maxHeartbeats 0 in
private theorem grp38 : edgeBlock 11 1163 1 0 ∧ edgeBlock 11 1163 0 2 ∧ edgeBlock 10 10211 10 0 ∧ edgeBlock 10 10211 10 1024 := by
  have b608 : edgeBlock 11 1163 1 0 := by decide +kernel
  have b609 : edgeBlock 11 1163 0 2 := by decide +kernel
  have b610 : edgeBlock 10 10211 4 0 := by decide +kernel
  have b611 : edgeBlock 10 10211 4 16 := by decide +kernel
  have b612 : edgeBlock 10 10211 5 0 := joinBlocks b610 b611
  have b613 : edgeBlock 10 10211 5 32 := by decide +kernel
  have b614 : edgeBlock 10 10211 6 0 := joinBlocks b612 b613
  have b615 : edgeBlock 10 10211 6 64 := by decide +kernel
  have b616 : edgeBlock 10 10211 7 0 := joinBlocks b614 b615
  have b617 : edgeBlock 10 10211 7 128 := by decide +kernel
  have b618 : edgeBlock 10 10211 8 0 := joinBlocks b616 b617
  have b619 : edgeBlock 10 10211 8 256 := by decide +kernel
  have b620 : edgeBlock 10 10211 9 0 := joinBlocks b618 b619
  have b621 : edgeBlock 10 10211 9 512 := by decide +kernel
  have b622 : edgeBlock 10 10211 10 0 := joinBlocks b620 b621
  have b623 : edgeBlock 10 10211 10 1024 := by decide +kernel
  exact ⟨b608, b609, b622, b623⟩

set_option maxHeartbeats 0 in
private theorem grp39 : edgeBlock 11 1163 3 0 ∧ edgeBlock 11 1163 1 8 ∧ edgeBlock 10 25799 0 0 ∧ edgeBlock 9 145933 8 0 := by
  have b624 : edgeBlock 10 10211 11 0 := joinBlocks grp38.2.2.1 grp38.2.2.2
  have b625 : edgeBlock 10 10211 11 2048 := by decide +kernel
  have b626 : edgeBlock 10 10211 12 0 := joinBlocks b624 b625
  have b627 : passed 11 10211 := fromEdges (by decide +kernel) b626
  have b628 : edgeBlock 11 1163 0 3 := fromChild (p := 10211) (by decide +kernel) b627
  have b629 : edgeBlock 11 1163 1 2 := joinBlocks grp38.2.1 b628
  have b630 : edgeBlock 11 1163 2 0 := joinBlocks grp38.1 b629
  have b631 : edgeBlock 11 1163 2 4 := by decide +kernel
  have b632 : edgeBlock 11 1163 3 0 := joinBlocks b630 b631
  have b633 : edgeBlock 11 1163 1 8 := by decide +kernel
  have b634 : edgeBlock 10 25799 0 0 := by decide +kernel
  have b635 : edgeBlock 9 145933 6 0 := by decide +kernel
  have b636 : edgeBlock 9 145933 6 64 := by decide +kernel
  have b637 : edgeBlock 9 145933 7 0 := joinBlocks b635 b636
  have b638 : edgeBlock 9 145933 7 128 := by decide +kernel
  have b639 : edgeBlock 9 145933 8 0 := joinBlocks b637 b638
  exact ⟨b632, b633, b634, b639⟩

set_option maxHeartbeats 0 in
private theorem grp40 : edgeBlock 10 25799 5 0 ∧ edgeBlock 10 25799 5 32 := by
  have b640 : edgeBlock 9 145933 8 256 := by decide +kernel
  have b641 : edgeBlock 9 145933 9 0 := joinBlocks grp39.2.2.2 b640
  have b642 : edgeBlock 9 145933 9 512 := by decide +kernel
  have b643 : edgeBlock 9 145933 10 0 := joinBlocks b641 b642
  have b644 : passed 10 145933 := fromEdges (by decide +kernel) b643
  have b645 : edgeBlock 10 25799 0 1 := fromChild (p := 145933) (by decide +kernel) b644
  have b646 : edgeBlock 10 25799 1 0 := joinBlocks grp39.2.2.1 b645
  have b647 : edgeBlock 10 25799 1 2 := by decide +kernel
  have b648 : edgeBlock 10 25799 2 0 := joinBlocks b646 b647
  have b649 : edgeBlock 10 25799 2 4 := by decide +kernel
  have b650 : edgeBlock 10 25799 3 0 := joinBlocks b648 b649
  have b651 : edgeBlock 10 25799 3 8 := by decide +kernel
  have b652 : edgeBlock 10 25799 4 0 := joinBlocks b650 b651
  have b653 : edgeBlock 10 25799 4 16 := by decide +kernel
  have b654 : edgeBlock 10 25799 5 0 := joinBlocks b652 b653
  have b655 : edgeBlock 10 25799 5 32 := by decide +kernel
  exact ⟨b654, b655⟩

set_option maxHeartbeats 0 in
private theorem grp41 : edgeBlock 11 1163 2 8 := by
  have b656 : edgeBlock 10 25799 6 0 := joinBlocks grp40.1 grp40.2
  have b657 : edgeBlock 10 25799 6 64 := by decide +kernel
  have b658 : edgeBlock 10 25799 7 0 := joinBlocks b656 b657
  have b659 : edgeBlock 10 25799 7 128 := by decide +kernel
  have b660 : edgeBlock 10 25799 8 0 := joinBlocks b658 b659
  have b661 : edgeBlock 10 25799 8 256 := by decide +kernel
  have b662 : edgeBlock 10 25799 9 0 := joinBlocks b660 b661
  have b663 : edgeBlock 10 25799 9 512 := by decide +kernel
  have b664 : edgeBlock 10 25799 10 0 := joinBlocks b662 b663
  have b665 : edgeBlock 10 25799 10 1024 := by decide +kernel
  have b666 : edgeBlock 10 25799 11 0 := joinBlocks b664 b665
  have b667 : passed 11 25799 := fromEdges (by decide +kernel) b666
  have b668 : edgeBlock 11 1163 0 10 := fromChild (p := 25799) (by decide +kernel) b667
  have b669 : edgeBlock 11 1163 0 11 := by decide +kernel
  have b670 : edgeBlock 11 1163 1 10 := joinBlocks b668 b669
  have b671 : edgeBlock 11 1163 2 8 := joinBlocks grp39.2.1 b670
  exact b671

set_option maxHeartbeats 0 in
private theorem grp42 : edgeBlock 11 1163 4 0 ∧ edgeBlock 11 1163 2 16 ∧ edgeBlock 11 1163 1 20 ∧ edgeBlock 11 1163 1 22 := by
  have b672 : edgeBlock 11 1163 2 12 := by decide +kernel
  have b673 : edgeBlock 11 1163 3 8 := joinBlocks grp41 b672
  have b674 : edgeBlock 11 1163 4 0 := joinBlocks grp39.1 b673
  have b675 : edgeBlock 11 1163 2 16 := by decide +kernel
  have b676 : edgeBlock 11 1163 0 20 := by decide +kernel
  have b677 : edgeBlock 10 41387 7 0 := by decide +kernel
  have b678 : edgeBlock 10 41387 7 128 := by decide +kernel
  have b679 : edgeBlock 10 41387 8 0 := joinBlocks b677 b678
  have b680 : edgeBlock 10 41387 8 256 := by decide +kernel
  have b681 : edgeBlock 10 41387 9 0 := joinBlocks b679 b680
  have b682 : edgeBlock 10 41387 9 512 := by decide +kernel
  have b683 : edgeBlock 10 41387 10 0 := joinBlocks b681 b682
  have b684 : passed 11 41387 := fromEdges (by decide +kernel) b683
  have b685 : edgeBlock 11 1163 0 21 := fromChild (p := 41387) (by decide +kernel) b684
  have b686 : edgeBlock 11 1163 1 20 := joinBlocks b676 b685
  have b687 : edgeBlock 11 1163 1 22 := by decide +kernel
  exact ⟨b674, b675, b686, b687⟩

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 11 1163 10 0 ∧ edgeBlock 11 1163 10 1024 := by
  have b688 : edgeBlock 11 1163 2 20 := joinBlocks grp42.2.2.1 grp42.2.2.2
  have b689 : edgeBlock 11 1163 3 16 := joinBlocks grp42.2.1 b688
  have b690 : edgeBlock 11 1163 3 24 := by decide +kernel
  have b691 : edgeBlock 11 1163 4 16 := joinBlocks b689 b690
  have b692 : edgeBlock 11 1163 5 0 := joinBlocks grp42.1 b691
  have b693 : edgeBlock 11 1163 5 32 := by decide +kernel
  have b694 : edgeBlock 11 1163 6 0 := joinBlocks b692 b693
  have b695 : edgeBlock 11 1163 6 64 := by decide +kernel
  have b696 : edgeBlock 11 1163 7 0 := joinBlocks b694 b695
  have b697 : edgeBlock 11 1163 7 128 := by decide +kernel
  have b698 : edgeBlock 11 1163 8 0 := joinBlocks b696 b697
  have b699 : edgeBlock 11 1163 8 256 := by decide +kernel
  have b700 : edgeBlock 11 1163 9 0 := joinBlocks b698 b699
  have b701 : edgeBlock 11 1163 9 512 := by decide +kernel
  have b702 : edgeBlock 11 1163 10 0 := joinBlocks b700 b701
  have b703 : edgeBlock 11 1163 10 1024 := by decide +kernel
  exact ⟨b702, b703⟩

set_option maxHeartbeats 0 in
private theorem grp44 : edgeBlock 12 239 3 0 ∧ edgeBlock 12 239 0 8 ∧ edgeBlock 11 5077 6 0 := by
  have b704 : edgeBlock 11 1163 11 0 := joinBlocks grp43.1 grp43.2
  have b705 : edgeBlock 11 1163 11 2048 := by decide +kernel
  have b706 : edgeBlock 11 1163 12 0 := joinBlocks b704 b705
  have b707 : edgeBlock 11 1163 12 4096 := by decide +kernel
  have b708 : edgeBlock 11 1163 13 0 := joinBlocks b706 b707
  have b709 : passed 12 1163 := fromEdges (by decide +kernel) b708
  have b710 : edgeBlock 12 239 0 1 := fromChild (p := 1163) (by decide +kernel) b709
  have b711 : edgeBlock 12 239 1 0 := joinBlocks grp37.2 b710
  have b712 : edgeBlock 12 239 1 2 := by decide +kernel
  have b713 : edgeBlock 12 239 2 0 := joinBlocks b711 b712
  have b714 : edgeBlock 12 239 2 4 := by decide +kernel
  have b715 : edgeBlock 12 239 3 0 := joinBlocks b713 b714
  have b716 : edgeBlock 12 239 0 8 := by decide +kernel
  have b717 : edgeBlock 11 5077 5 0 := by decide +kernel
  have b718 : edgeBlock 11 5077 5 32 := by decide +kernel
  have b719 : edgeBlock 11 5077 6 0 := joinBlocks b717 b718
  exact ⟨b715, b716, b719⟩

set_option maxHeartbeats 0 in
private theorem grp45 : edgeBlock 12 239 2 8 ∧ edgeBlock 12 239 0 12 := by
  have b720 : edgeBlock 11 5077 6 64 := by decide +kernel
  have b721 : edgeBlock 11 5077 7 0 := joinBlocks grp44.2.2 b720
  have b722 : edgeBlock 11 5077 7 128 := by decide +kernel
  have b723 : edgeBlock 11 5077 8 0 := joinBlocks b721 b722
  have b724 : edgeBlock 11 5077 8 256 := by decide +kernel
  have b725 : edgeBlock 11 5077 9 0 := joinBlocks b723 b724
  have b726 : edgeBlock 11 5077 9 512 := by decide +kernel
  have b727 : edgeBlock 11 5077 10 0 := joinBlocks b725 b726
  have b728 : edgeBlock 11 5077 10 1024 := by decide +kernel
  have b729 : edgeBlock 11 5077 11 0 := joinBlocks b727 b728
  have b730 : passed 12 5077 := fromEdges (by decide +kernel) b729
  have b731 : edgeBlock 12 239 0 9 := fromChild (p := 5077) (by decide +kernel) b730
  have b732 : edgeBlock 12 239 1 8 := joinBlocks grp44.2.1 b731
  have b733 : edgeBlock 12 239 1 10 := by decide +kernel
  have b734 : edgeBlock 12 239 2 8 := joinBlocks b732 b733
  have b735 : edgeBlock 12 239 0 12 := by decide +kernel
  exact ⟨b734, b735⟩

set_option maxHeartbeats 0 in
private theorem grp46 : passed 12 4583 := by
  have b736 : edgeBlock 11 4583 4 0 := by decide +kernel
  have b737 : edgeBlock 11 4583 4 16 := by decide +kernel
  have b738 : edgeBlock 11 4583 5 0 := joinBlocks b736 b737
  have b739 : edgeBlock 11 4583 5 32 := by decide +kernel
  have b740 : edgeBlock 11 4583 6 0 := joinBlocks b738 b739
  have b741 : edgeBlock 11 4583 6 64 := by decide +kernel
  have b742 : edgeBlock 11 4583 7 0 := joinBlocks b740 b741
  have b743 : edgeBlock 11 4583 7 128 := by decide +kernel
  have b744 : edgeBlock 11 4583 8 0 := joinBlocks b742 b743
  have b745 : edgeBlock 11 4583 8 256 := by decide +kernel
  have b746 : edgeBlock 11 4583 9 0 := joinBlocks b744 b745
  have b747 : edgeBlock 11 4583 9 512 := by decide +kernel
  have b748 : edgeBlock 11 4583 10 0 := joinBlocks b746 b747
  have b749 : edgeBlock 11 4583 10 1024 := by decide +kernel
  have b750 : edgeBlock 11 4583 11 0 := joinBlocks b748 b749
  have b751 : passed 12 4583 := fromEdges (by decide +kernel) b750
  exact b751

set_option maxHeartbeats 0 in
private theorem grp47 : edgeBlock 12 239 7 0 := by
  have b752 : edgeBlock 12 239 0 13 := fromChild (p := 4583) (by decide +kernel) grp46
  have b753 : edgeBlock 12 239 1 12 := joinBlocks grp45.2 b752
  have b754 : edgeBlock 12 239 1 14 := by decide +kernel
  have b755 : edgeBlock 12 239 2 12 := joinBlocks b753 b754
  have b756 : edgeBlock 12 239 3 8 := joinBlocks grp45.1 b755
  have b757 : edgeBlock 12 239 4 0 := joinBlocks grp44.1 b756
  have b758 : edgeBlock 12 239 2 16 := by decide +kernel
  have b759 : edgeBlock 12 239 2 20 := by decide +kernel
  have b760 : edgeBlock 12 239 3 16 := joinBlocks b758 b759
  have b761 : edgeBlock 12 239 3 24 := by decide +kernel
  have b762 : edgeBlock 12 239 4 16 := joinBlocks b760 b761
  have b763 : edgeBlock 12 239 5 0 := joinBlocks b757 b762
  have b764 : edgeBlock 12 239 5 32 := by decide +kernel
  have b765 : edgeBlock 12 239 6 0 := joinBlocks b763 b764
  have b766 : edgeBlock 12 239 6 64 := by decide +kernel
  have b767 : edgeBlock 12 239 7 0 := joinBlocks b765 b766
  exact b767

set_option maxHeartbeats 0 in
private theorem grp48 : edgeBlock 12 239 14 0 := by
  have b768 : edgeBlock 12 239 6 128 := by decide +kernel
  have b769 : edgeBlock 12 239 6 192 := by decide +kernel
  have b770 : edgeBlock 12 239 7 128 := joinBlocks b768 b769
  have b771 : edgeBlock 12 239 8 0 := joinBlocks grp47 b770
  have b772 : edgeBlock 12 239 8 256 := by decide +kernel
  have b773 : edgeBlock 12 239 9 0 := joinBlocks b771 b772
  have b774 : edgeBlock 12 239 9 512 := by decide +kernel
  have b775 : edgeBlock 12 239 10 0 := joinBlocks b773 b774
  have b776 : edgeBlock 12 239 10 1024 := by decide +kernel
  have b777 : edgeBlock 12 239 11 0 := joinBlocks b775 b776
  have b778 : edgeBlock 12 239 11 2048 := by decide +kernel
  have b779 : edgeBlock 12 239 12 0 := joinBlocks b777 b778
  have b780 : edgeBlock 12 239 12 4096 := by decide +kernel
  have b781 : edgeBlock 12 239 13 0 := joinBlocks b779 b780
  have b782 : edgeBlock 12 239 13 8192 := by decide +kernel
  have b783 : edgeBlock 12 239 14 0 := joinBlocks b781 b782
  exact b783

set_option maxHeartbeats 0 in
private theorem grp49 : edgeBlock 13 19 1 4 ∧ edgeBlock 10 6659 0 0 ∧ edgeBlock 9 43117 1 0 ∧ edgeBlock 9 43117 0 2 ∧ edgeBlock 9 43117 0 3 := by
  have b784 : passed 13 239 := fromEdges (by decide +kernel) grp48
  have b785 : edgeBlock 13 19 0 4 := fromChild (p := 239) (by decide +kernel) b784
  have b786 : edgeBlock 13 19 0 5 := by decide +kernel
  have b787 : edgeBlock 13 19 1 4 := joinBlocks b785 b786
  have b788 : edgeBlock 10 6659 0 0 := by decide +kernel
  have b789 : edgeBlock 9 43117 1 0 := by decide +kernel
  have b790 : edgeBlock 9 43117 0 2 := by decide +kernel
  have b791 : edgeBlock 8 502247 8 0 := by decide +kernel
  have b792 : edgeBlock 8 502247 8 256 := by decide +kernel
  have b793 : edgeBlock 8 502247 9 0 := joinBlocks b791 b792
  have b794 : edgeBlock 8 502247 9 512 := by decide +kernel
  have b795 : edgeBlock 8 502247 10 0 := joinBlocks b793 b794
  have b796 : edgeBlock 8 502247 10 1024 := by decide +kernel
  have b797 : edgeBlock 8 502247 11 0 := joinBlocks b795 b796
  have b798 : passed 9 502247 := fromEdges (by decide +kernel) b797
  have b799 : edgeBlock 9 43117 0 3 := fromChild (p := 502247) (by decide +kernel) b798
  exact ⟨b787, b788, b789, b790, b799⟩

set_option maxHeartbeats 0 in
private theorem grp50 : edgeBlock 9 43117 9 0 := by
  have b800 : edgeBlock 9 43117 1 2 := joinBlocks grp49.2.2.2.1 grp49.2.2.2.2
  have b801 : edgeBlock 9 43117 2 0 := joinBlocks grp49.2.2.1 b800
  have b802 : edgeBlock 9 43117 2 4 := by decide +kernel
  have b803 : edgeBlock 9 43117 3 0 := joinBlocks b801 b802
  have b804 : edgeBlock 9 43117 3 8 := by decide +kernel
  have b805 : edgeBlock 9 43117 4 0 := joinBlocks b803 b804
  have b806 : edgeBlock 9 43117 4 16 := by decide +kernel
  have b807 : edgeBlock 9 43117 5 0 := joinBlocks b805 b806
  have b808 : edgeBlock 9 43117 5 32 := by decide +kernel
  have b809 : edgeBlock 9 43117 6 0 := joinBlocks b807 b808
  have b810 : edgeBlock 9 43117 6 64 := by decide +kernel
  have b811 : edgeBlock 9 43117 7 0 := joinBlocks b809 b810
  have b812 : edgeBlock 9 43117 7 128 := by decide +kernel
  have b813 : edgeBlock 9 43117 8 0 := joinBlocks b811 b812
  have b814 : edgeBlock 9 43117 8 256 := by decide +kernel
  have b815 : edgeBlock 9 43117 9 0 := joinBlocks b813 b814
  exact b815

set_option maxHeartbeats 0 in
private theorem grp51 : edgeBlock 10 6659 4 0 ∧ edgeBlock 10 6659 4 16 := by
  have b816 : edgeBlock 9 43117 9 512 := by decide +kernel
  have b817 : edgeBlock 9 43117 10 0 := joinBlocks grp50 b816
  have b818 : edgeBlock 9 43117 10 1024 := by decide +kernel
  have b819 : edgeBlock 9 43117 11 0 := joinBlocks b817 b818
  have b820 : edgeBlock 9 43117 11 2048 := by decide +kernel
  have b821 : edgeBlock 9 43117 12 0 := joinBlocks b819 b820
  have b822 : passed 10 43117 := fromEdges (by decide +kernel) b821
  have b823 : edgeBlock 10 6659 0 1 := fromChild (p := 43117) (by decide +kernel) b822
  have b824 : edgeBlock 10 6659 1 0 := joinBlocks grp49.2.1 b823
  have b825 : edgeBlock 10 6659 1 2 := by decide +kernel
  have b826 : edgeBlock 10 6659 2 0 := joinBlocks b824 b825
  have b827 : edgeBlock 10 6659 2 4 := by decide +kernel
  have b828 : edgeBlock 10 6659 3 0 := joinBlocks b826 b827
  have b829 : edgeBlock 10 6659 3 8 := by decide +kernel
  have b830 : edgeBlock 10 6659 4 0 := joinBlocks b828 b829
  have b831 : edgeBlock 10 6659 4 16 := by decide +kernel
  exact ⟨b830, b831⟩

set_option maxHeartbeats 0 in
private theorem grp52 : edgeBlock 10 6659 12 0 ∧ edgeBlock 10 6659 12 4096 := by
  have b832 : edgeBlock 10 6659 5 0 := joinBlocks grp51.1 grp51.2
  have b833 : edgeBlock 10 6659 5 32 := by decide +kernel
  have b834 : edgeBlock 10 6659 6 0 := joinBlocks b832 b833
  have b835 : edgeBlock 10 6659 6 64 := by decide +kernel
  have b836 : edgeBlock 10 6659 7 0 := joinBlocks b834 b835
  have b837 : edgeBlock 10 6659 7 128 := by decide +kernel
  have b838 : edgeBlock 10 6659 8 0 := joinBlocks b836 b837
  have b839 : edgeBlock 10 6659 8 256 := by decide +kernel
  have b840 : edgeBlock 10 6659 9 0 := joinBlocks b838 b839
  have b841 : edgeBlock 10 6659 9 512 := by decide +kernel
  have b842 : edgeBlock 10 6659 10 0 := joinBlocks b840 b841
  have b843 : edgeBlock 10 6659 10 1024 := by decide +kernel
  have b844 : edgeBlock 10 6659 11 0 := joinBlocks b842 b843
  have b845 : edgeBlock 10 6659 11 2048 := by decide +kernel
  have b846 : edgeBlock 10 6659 12 0 := joinBlocks b844 b845
  have b847 : edgeBlock 10 6659 12 4096 := by decide +kernel
  exact ⟨b846, b847⟩

set_option maxHeartbeats 0 in
private theorem grp53 : edgeBlock 11 1231 3 0 ∧ edgeBlock 11 1231 1 8 ∧ edgeBlock 10 30223 5 0 ∧ edgeBlock 10 30223 5 32 := by
  have b848 : edgeBlock 10 6659 13 0 := joinBlocks grp52.1 grp52.2
  have b849 : passed 11 6659 := fromEdges (by decide +kernel) b848
  have b850 : edgeBlock 11 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b849
  have b851 : edgeBlock 11 1231 0 1 := by decide +kernel
  have b852 : edgeBlock 11 1231 1 0 := joinBlocks b850 b851
  have b853 : edgeBlock 11 1231 1 2 := by decide +kernel
  have b854 : edgeBlock 11 1231 2 0 := joinBlocks b852 b853
  have b855 : edgeBlock 11 1231 2 4 := by decide +kernel
  have b856 : edgeBlock 11 1231 3 0 := joinBlocks b854 b855
  have b857 : edgeBlock 11 1231 1 8 := by decide +kernel
  have b858 : edgeBlock 10 30223 3 0 := by decide +kernel
  have b859 : edgeBlock 10 30223 3 8 := by decide +kernel
  have b860 : edgeBlock 10 30223 4 0 := joinBlocks b858 b859
  have b861 : edgeBlock 10 30223 4 16 := by decide +kernel
  have b862 : edgeBlock 10 30223 5 0 := joinBlocks b860 b861
  have b863 : edgeBlock 10 30223 5 32 := by decide +kernel
  exact ⟨b856, b857, b862, b863⟩

set_option maxHeartbeats 0 in
private theorem grp54 : edgeBlock 11 1231 2 8 := by
  have b864 : edgeBlock 10 30223 6 0 := joinBlocks grp53.2.2.1 grp53.2.2.2
  have b865 : edgeBlock 10 30223 6 64 := by decide +kernel
  have b866 : edgeBlock 10 30223 7 0 := joinBlocks b864 b865
  have b867 : edgeBlock 10 30223 7 128 := by decide +kernel
  have b868 : edgeBlock 10 30223 8 0 := joinBlocks b866 b867
  have b869 : edgeBlock 10 30223 8 256 := by decide +kernel
  have b870 : edgeBlock 10 30223 9 0 := joinBlocks b868 b869
  have b871 : edgeBlock 10 30223 9 512 := by decide +kernel
  have b872 : edgeBlock 10 30223 10 0 := joinBlocks b870 b871
  have b873 : edgeBlock 10 30223 10 1024 := by decide +kernel
  have b874 : edgeBlock 10 30223 11 0 := joinBlocks b872 b873
  have b875 : passed 11 30223 := fromEdges (by decide +kernel) b874
  have b876 : edgeBlock 11 1231 0 10 := fromChild (p := 30223) (by decide +kernel) b875
  have b877 : edgeBlock 11 1231 0 11 := by decide +kernel
  have b878 : edgeBlock 11 1231 1 10 := joinBlocks b876 b877
  have b879 : edgeBlock 11 1231 2 8 := joinBlocks grp53.2.1 b878
  exact b879

set_option maxHeartbeats 0 in
private theorem grp55 : edgeBlock 11 1231 9 0 ∧ edgeBlock 11 1231 9 512 := by
  have b880 : edgeBlock 11 1231 2 12 := by decide +kernel
  have b881 : edgeBlock 11 1231 3 8 := joinBlocks grp54 b880
  have b882 : edgeBlock 11 1231 4 0 := joinBlocks grp53.1 b881
  have b883 : edgeBlock 11 1231 3 16 := by decide +kernel
  have b884 : edgeBlock 11 1231 3 24 := by decide +kernel
  have b885 : edgeBlock 11 1231 4 16 := joinBlocks b883 b884
  have b886 : edgeBlock 11 1231 5 0 := joinBlocks b882 b885
  have b887 : edgeBlock 11 1231 5 32 := by decide +kernel
  have b888 : edgeBlock 11 1231 6 0 := joinBlocks b886 b887
  have b889 : edgeBlock 11 1231 6 64 := by decide +kernel
  have b890 : edgeBlock 11 1231 7 0 := joinBlocks b888 b889
  have b891 : edgeBlock 11 1231 7 128 := by decide +kernel
  have b892 : edgeBlock 11 1231 8 0 := joinBlocks b890 b891
  have b893 : edgeBlock 11 1231 8 256 := by decide +kernel
  have b894 : edgeBlock 11 1231 9 0 := joinBlocks b892 b893
  have b895 : edgeBlock 11 1231 9 512 := by decide +kernel
  exact ⟨b894, b895⟩

set_option maxHeartbeats 0 in
private theorem grp56 : edgeBlock 12 389 2 0 ∧ edgeBlock 11 4217 0 0 ∧ edgeBlock 10 31079 4 0 ∧ edgeBlock 10 31079 4 16 := by
  have b896 : edgeBlock 11 1231 10 0 := joinBlocks grp55.1 grp55.2
  have b897 : edgeBlock 11 1231 10 1024 := by decide +kernel
  have b898 : edgeBlock 11 1231 11 0 := joinBlocks b896 b897
  have b899 : edgeBlock 11 1231 11 2048 := by decide +kernel
  have b900 : edgeBlock 11 1231 12 0 := joinBlocks b898 b899
  have b901 : edgeBlock 11 1231 12 4096 := by decide +kernel
  have b902 : edgeBlock 11 1231 13 0 := joinBlocks b900 b901
  have b903 : passed 12 1231 := fromEdges (by decide +kernel) b902
  have b904 : edgeBlock 12 389 0 0 := fromChild (p := 1231) (by decide +kernel) b903
  have b905 : edgeBlock 12 389 0 1 := by decide +kernel
  have b906 : edgeBlock 12 389 1 0 := joinBlocks b904 b905
  have b907 : edgeBlock 12 389 1 2 := by decide +kernel
  have b908 : edgeBlock 12 389 2 0 := joinBlocks b906 b907
  have b909 : edgeBlock 11 4217 0 0 := by decide +kernel
  have b910 : edgeBlock 10 31079 4 0 := by decide +kernel
  have b911 : edgeBlock 10 31079 4 16 := by decide +kernel
  exact ⟨b908, b909, b910, b911⟩

set_option maxHeartbeats 0 in
private theorem grp57 : edgeBlock 11 4217 1 0 := by
  have b912 : edgeBlock 10 31079 5 0 := joinBlocks grp56.2.2.1 grp56.2.2.2
  have b913 : edgeBlock 10 31079 5 32 := by decide +kernel
  have b914 : edgeBlock 10 31079 6 0 := joinBlocks b912 b913
  have b915 : edgeBlock 10 31079 6 64 := by decide +kernel
  have b916 : edgeBlock 10 31079 7 0 := joinBlocks b914 b915
  have b917 : edgeBlock 10 31079 7 128 := by decide +kernel
  have b918 : edgeBlock 10 31079 8 0 := joinBlocks b916 b917
  have b919 : edgeBlock 10 31079 8 256 := by decide +kernel
  have b920 : edgeBlock 10 31079 9 0 := joinBlocks b918 b919
  have b921 : edgeBlock 10 31079 9 512 := by decide +kernel
  have b922 : edgeBlock 10 31079 10 0 := joinBlocks b920 b921
  have b923 : edgeBlock 10 31079 10 1024 := by decide +kernel
  have b924 : edgeBlock 10 31079 11 0 := joinBlocks b922 b923
  have b925 : passed 11 31079 := fromEdges (by decide +kernel) b924
  have b926 : edgeBlock 11 4217 0 1 := fromChild (p := 31079) (by decide +kernel) b925
  have b927 : edgeBlock 11 4217 1 0 := joinBlocks grp56.2.1 b926
  exact b927

set_option maxHeartbeats 0 in
private theorem grp58 : edgeBlock 11 4217 9 0 := by
  have b928 : edgeBlock 11 4217 1 2 := by decide +kernel
  have b929 : edgeBlock 11 4217 2 0 := joinBlocks grp57 b928
  have b930 : edgeBlock 11 4217 2 4 := by decide +kernel
  have b931 : edgeBlock 11 4217 3 0 := joinBlocks b929 b930
  have b932 : edgeBlock 11 4217 3 8 := by decide +kernel
  have b933 : edgeBlock 11 4217 4 0 := joinBlocks b931 b932
  have b934 : edgeBlock 11 4217 4 16 := by decide +kernel
  have b935 : edgeBlock 11 4217 5 0 := joinBlocks b933 b934
  have b936 : edgeBlock 11 4217 5 32 := by decide +kernel
  have b937 : edgeBlock 11 4217 6 0 := joinBlocks b935 b936
  have b938 : edgeBlock 11 4217 6 64 := by decide +kernel
  have b939 : edgeBlock 11 4217 7 0 := joinBlocks b937 b938
  have b940 : edgeBlock 11 4217 7 128 := by decide +kernel
  have b941 : edgeBlock 11 4217 8 0 := joinBlocks b939 b940
  have b942 : edgeBlock 11 4217 8 256 := by decide +kernel
  have b943 : edgeBlock 11 4217 9 0 := joinBlocks b941 b942
  exact b943

set_option maxHeartbeats 0 in
private theorem grp59 : edgeBlock 12 389 1 4 ∧ edgeBlock 12 389 0 6 ∧ edgeBlock 11 8039 0 0 ∧ passed 11 35803 := by
  have b944 : edgeBlock 11 4217 9 512 := by decide +kernel
  have b945 : edgeBlock 11 4217 10 0 := joinBlocks grp58 b944
  have b946 : edgeBlock 11 4217 10 1024 := by decide +kernel
  have b947 : edgeBlock 11 4217 11 0 := joinBlocks b945 b946
  have b948 : passed 12 4217 := fromEdges (by decide +kernel) b947
  have b949 : edgeBlock 12 389 0 4 := fromChild (p := 4217) (by decide +kernel) b948
  have b950 : edgeBlock 12 389 0 5 := by decide +kernel
  have b951 : edgeBlock 12 389 1 4 := joinBlocks b949 b950
  have b952 : edgeBlock 12 389 0 6 := by decide +kernel
  have b953 : edgeBlock 11 8039 0 0 := by decide +kernel
  have b954 : edgeBlock 10 35803 8 0 := by decide +kernel
  have b955 : edgeBlock 10 35803 8 256 := by decide +kernel
  have b956 : edgeBlock 10 35803 9 0 := joinBlocks b954 b955
  have b957 : edgeBlock 10 35803 9 512 := by decide +kernel
  have b958 : edgeBlock 10 35803 10 0 := joinBlocks b956 b957
  have b959 : passed 11 35803 := fromEdges (by decide +kernel) b958
  exact ⟨b951, b952, b953, b959⟩

set_option maxHeartbeats 0 in
private theorem grp60 : edgeBlock 11 8039 8 0 := by
  have b960 : edgeBlock 11 8039 0 1 := fromChild (p := 35803) (by decide +kernel) grp59.2.2.2
  have b961 : edgeBlock 11 8039 1 0 := joinBlocks grp59.2.2.1 b960
  have b962 : edgeBlock 11 8039 1 2 := by decide +kernel
  have b963 : edgeBlock 11 8039 2 0 := joinBlocks b961 b962
  have b964 : edgeBlock 11 8039 2 4 := by decide +kernel
  have b965 : edgeBlock 11 8039 3 0 := joinBlocks b963 b964
  have b966 : edgeBlock 11 8039 3 8 := by decide +kernel
  have b967 : edgeBlock 11 8039 4 0 := joinBlocks b965 b966
  have b968 : edgeBlock 11 8039 4 16 := by decide +kernel
  have b969 : edgeBlock 11 8039 5 0 := joinBlocks b967 b968
  have b970 : edgeBlock 11 8039 5 32 := by decide +kernel
  have b971 : edgeBlock 11 8039 6 0 := joinBlocks b969 b970
  have b972 : edgeBlock 11 8039 6 64 := by decide +kernel
  have b973 : edgeBlock 11 8039 7 0 := joinBlocks b971 b972
  have b974 : edgeBlock 11 8039 7 128 := by decide +kernel
  have b975 : edgeBlock 11 8039 8 0 := joinBlocks b973 b974
  exact b975

set_option maxHeartbeats 0 in
private theorem grp61 : edgeBlock 12 389 4 0 ∧ edgeBlock 12 389 4 16 := by
  have b976 : edgeBlock 11 8039 8 256 := by decide +kernel
  have b977 : edgeBlock 11 8039 9 0 := joinBlocks grp60 b976
  have b978 : edgeBlock 11 8039 9 512 := by decide +kernel
  have b979 : edgeBlock 11 8039 10 0 := joinBlocks b977 b978
  have b980 : edgeBlock 11 8039 10 1024 := by decide +kernel
  have b981 : edgeBlock 11 8039 11 0 := joinBlocks b979 b980
  have b982 : passed 12 8039 := fromEdges (by decide +kernel) b981
  have b983 : edgeBlock 12 389 0 7 := fromChild (p := 8039) (by decide +kernel) b982
  have b984 : edgeBlock 12 389 1 6 := joinBlocks grp59.2.1 b983
  have b985 : edgeBlock 12 389 2 4 := joinBlocks grp59.1 b984
  have b986 : edgeBlock 12 389 3 0 := joinBlocks grp56.1 b985
  have b987 : edgeBlock 12 389 3 8 := by decide +kernel
  have b988 : edgeBlock 12 389 4 0 := joinBlocks b986 b987
  have b989 : edgeBlock 12 389 3 16 := by decide +kernel
  have b990 : edgeBlock 12 389 3 24 := by decide +kernel
  have b991 : edgeBlock 12 389 4 16 := joinBlocks b989 b990
  exact ⟨b988, b991⟩

set_option maxHeartbeats 0 in
private theorem grp62 : edgeBlock 12 389 12 0 ∧ edgeBlock 12 389 12 4096 := by
  have b992 : edgeBlock 12 389 5 0 := joinBlocks grp61.1 grp61.2
  have b993 : edgeBlock 12 389 5 32 := by decide +kernel
  have b994 : edgeBlock 12 389 6 0 := joinBlocks b992 b993
  have b995 : edgeBlock 12 389 6 64 := by decide +kernel
  have b996 : edgeBlock 12 389 7 0 := joinBlocks b994 b995
  have b997 : edgeBlock 12 389 7 128 := by decide +kernel
  have b998 : edgeBlock 12 389 8 0 := joinBlocks b996 b997
  have b999 : edgeBlock 12 389 8 256 := by decide +kernel
  have b1000 : edgeBlock 12 389 9 0 := joinBlocks b998 b999
  have b1001 : edgeBlock 12 389 9 512 := by decide +kernel
  have b1002 : edgeBlock 12 389 10 0 := joinBlocks b1000 b1001
  have b1003 : edgeBlock 12 389 10 1024 := by decide +kernel
  have b1004 : edgeBlock 12 389 11 0 := joinBlocks b1002 b1003
  have b1005 : edgeBlock 12 389 11 2048 := by decide +kernel
  have b1006 : edgeBlock 12 389 12 0 := joinBlocks b1004 b1005
  have b1007 : edgeBlock 12 389 12 4096 := by decide +kernel
  exact ⟨b1006, b1007⟩

set_option maxHeartbeats 0 in
private theorem grp63 : edgeBlock 13 19 3 0 ∧ edgeBlock 13 19 0 8 ∧ edgeBlock 12 347 0 0 ∧ edgeBlock 10 11383 0 0 ∧ edgeBlock 9 67033 4 0 ∧ edgeBlock 9 67033 4 16 := by
  have b1008 : edgeBlock 12 389 13 0 := joinBlocks grp62.1 grp62.2
  have b1009 : passed 13 389 := fromEdges (by decide +kernel) b1008
  have b1010 : edgeBlock 13 19 0 6 := fromChild (p := 389) (by decide +kernel) b1009
  have b1011 : edgeBlock 13 19 0 7 := by decide +kernel
  have b1012 : edgeBlock 13 19 1 6 := joinBlocks b1010 b1011
  have b1013 : edgeBlock 13 19 2 4 := joinBlocks grp49.1 b1012
  have b1014 : edgeBlock 13 19 3 0 := joinBlocks grp37.1 b1013
  have b1015 : edgeBlock 13 19 0 8 := by decide +kernel
  have b1016 : edgeBlock 12 347 0 0 := by decide +kernel
  have b1017 : edgeBlock 10 11383 0 0 := by decide +kernel
  have b1018 : edgeBlock 9 67033 2 0 := by decide +kernel
  have b1019 : edgeBlock 9 67033 2 4 := by decide +kernel
  have b1020 : edgeBlock 9 67033 3 0 := joinBlocks b1018 b1019
  have b1021 : edgeBlock 9 67033 3 8 := by decide +kernel
  have b1022 : edgeBlock 9 67033 4 0 := joinBlocks b1020 b1021
  have b1023 : edgeBlock 9 67033 4 16 := by decide +kernel
  exact ⟨b1014, b1015, b1016, b1017, b1022, b1023⟩

set_option maxHeartbeats 0 in
private theorem grp64 : edgeBlock 10 11383 1 0 := by
  have b1024 : edgeBlock 9 67033 5 0 := joinBlocks grp63.2.2.2.2.1 grp63.2.2.2.2.2
  have b1025 : edgeBlock 9 67033 5 32 := by decide +kernel
  have b1026 : edgeBlock 9 67033 6 0 := joinBlocks b1024 b1025
  have b1027 : edgeBlock 9 67033 6 64 := by decide +kernel
  have b1028 : edgeBlock 9 67033 7 0 := joinBlocks b1026 b1027
  have b1029 : edgeBlock 9 67033 7 128 := by decide +kernel
  have b1030 : edgeBlock 9 67033 8 0 := joinBlocks b1028 b1029
  have b1031 : edgeBlock 9 67033 8 256 := by decide +kernel
  have b1032 : edgeBlock 9 67033 9 0 := joinBlocks b1030 b1031
  have b1033 : edgeBlock 9 67033 9 512 := by decide +kernel
  have b1034 : edgeBlock 9 67033 10 0 := joinBlocks b1032 b1033
  have b1035 : edgeBlock 9 67033 10 1024 := by decide +kernel
  have b1036 : edgeBlock 9 67033 11 0 := joinBlocks b1034 b1035
  have b1037 : passed 10 67033 := fromEdges (by decide +kernel) b1036
  have b1038 : edgeBlock 10 11383 0 1 := fromChild (p := 67033) (by decide +kernel) b1037
  have b1039 : edgeBlock 10 11383 1 0 := joinBlocks grp63.2.2.2.1 b1038
  exact b1039

set_option maxHeartbeats 0 in
private theorem grp65 : edgeBlock 10 11383 9 0 := by
  have b1040 : edgeBlock 10 11383 1 2 := by decide +kernel
  have b1041 : edgeBlock 10 11383 2 0 := joinBlocks grp64 b1040
  have b1042 : edgeBlock 10 11383 2 4 := by decide +kernel
  have b1043 : edgeBlock 10 11383 3 0 := joinBlocks b1041 b1042
  have b1044 : edgeBlock 10 11383 3 8 := by decide +kernel
  have b1045 : edgeBlock 10 11383 4 0 := joinBlocks b1043 b1044
  have b1046 : edgeBlock 10 11383 4 16 := by decide +kernel
  have b1047 : edgeBlock 10 11383 5 0 := joinBlocks b1045 b1046
  have b1048 : edgeBlock 10 11383 5 32 := by decide +kernel
  have b1049 : edgeBlock 10 11383 6 0 := joinBlocks b1047 b1048
  have b1050 : edgeBlock 10 11383 6 64 := by decide +kernel
  have b1051 : edgeBlock 10 11383 7 0 := joinBlocks b1049 b1050
  have b1052 : edgeBlock 10 11383 7 128 := by decide +kernel
  have b1053 : edgeBlock 10 11383 8 0 := joinBlocks b1051 b1052
  have b1054 : edgeBlock 10 11383 8 256 := by decide +kernel
  have b1055 : edgeBlock 10 11383 9 0 := joinBlocks b1053 b1054
  exact b1055

set_option maxHeartbeats 0 in
private theorem grp66 : edgeBlock 11 3049 2 0 ∧ edgeBlock 11 3049 1 4 ∧ edgeBlock 10 40531 2 0 := by
  have b1056 : edgeBlock 10 11383 9 512 := by decide +kernel
  have b1057 : edgeBlock 10 11383 10 0 := joinBlocks grp65 b1056
  have b1058 : edgeBlock 10 11383 10 1024 := by decide +kernel
  have b1059 : edgeBlock 10 11383 11 0 := joinBlocks b1057 b1058
  have b1060 : edgeBlock 10 11383 11 2048 := by decide +kernel
  have b1061 : edgeBlock 10 11383 12 0 := joinBlocks b1059 b1060
  have b1062 : passed 11 11383 := fromEdges (by decide +kernel) b1061
  have b1063 : edgeBlock 11 3049 0 0 := fromChild (p := 11383) (by decide +kernel) b1062
  have b1064 : edgeBlock 11 3049 0 1 := by decide +kernel
  have b1065 : edgeBlock 11 3049 1 0 := joinBlocks b1063 b1064
  have b1066 : edgeBlock 11 3049 1 2 := by decide +kernel
  have b1067 : edgeBlock 11 3049 2 0 := joinBlocks b1065 b1066
  have b1068 : edgeBlock 11 3049 1 4 := by decide +kernel
  have b1069 : edgeBlock 10 40531 1 0 := by decide +kernel
  have b1070 : edgeBlock 10 40531 1 2 := by decide +kernel
  have b1071 : edgeBlock 10 40531 2 0 := joinBlocks b1069 b1070
  exact ⟨b1067, b1068, b1071⟩

set_option maxHeartbeats 0 in
private theorem grp67 : edgeBlock 10 40531 10 0 := by
  have b1072 : edgeBlock 10 40531 2 4 := by decide +kernel
  have b1073 : edgeBlock 10 40531 3 0 := joinBlocks grp66.2.2 b1072
  have b1074 : edgeBlock 10 40531 3 8 := by decide +kernel
  have b1075 : edgeBlock 10 40531 4 0 := joinBlocks b1073 b1074
  have b1076 : edgeBlock 10 40531 4 16 := by decide +kernel
  have b1077 : edgeBlock 10 40531 5 0 := joinBlocks b1075 b1076
  have b1078 : edgeBlock 10 40531 5 32 := by decide +kernel
  have b1079 : edgeBlock 10 40531 6 0 := joinBlocks b1077 b1078
  have b1080 : edgeBlock 10 40531 6 64 := by decide +kernel
  have b1081 : edgeBlock 10 40531 7 0 := joinBlocks b1079 b1080
  have b1082 : edgeBlock 10 40531 7 128 := by decide +kernel
  have b1083 : edgeBlock 10 40531 8 0 := joinBlocks b1081 b1082
  have b1084 : edgeBlock 10 40531 8 256 := by decide +kernel
  have b1085 : edgeBlock 10 40531 9 0 := joinBlocks b1083 b1084
  have b1086 : edgeBlock 10 40531 9 512 := by decide +kernel
  have b1087 : edgeBlock 10 40531 10 0 := joinBlocks b1085 b1086
  exact b1087

set_option maxHeartbeats 0 in
private theorem grp68 : edgeBlock 11 3049 8 0 := by
  have b1088 : passed 11 40531 := fromEdges (by decide +kernel) grp67
  have b1089 : edgeBlock 11 3049 0 6 := fromChild (p := 40531) (by decide +kernel) b1088
  have b1090 : edgeBlock 11 3049 0 7 := by decide +kernel
  have b1091 : edgeBlock 11 3049 1 6 := joinBlocks b1089 b1090
  have b1092 : edgeBlock 11 3049 2 4 := joinBlocks grp66.2.1 b1091
  have b1093 : edgeBlock 11 3049 3 0 := joinBlocks grp66.1 b1092
  have b1094 : edgeBlock 11 3049 3 8 := by decide +kernel
  have b1095 : edgeBlock 11 3049 4 0 := joinBlocks b1093 b1094
  have b1096 : edgeBlock 11 3049 4 16 := by decide +kernel
  have b1097 : edgeBlock 11 3049 5 0 := joinBlocks b1095 b1096
  have b1098 : edgeBlock 11 3049 5 32 := by decide +kernel
  have b1099 : edgeBlock 11 3049 6 0 := joinBlocks b1097 b1098
  have b1100 : edgeBlock 11 3049 6 64 := by decide +kernel
  have b1101 : edgeBlock 11 3049 7 0 := joinBlocks b1099 b1100
  have b1102 : edgeBlock 11 3049 7 128 := by decide +kernel
  have b1103 : edgeBlock 11 3049 8 0 := joinBlocks b1101 b1102
  exact b1103

set_option maxHeartbeats 0 in
private theorem grp69 : edgeBlock 12 347 1 0 ∧ edgeBlock 12 347 0 2 ∧ edgeBlock 11 2423 0 0 ∧ edgeBlock 10 16673 10 0 := by
  have b1104 : edgeBlock 11 3049 8 256 := by decide +kernel
  have b1105 : edgeBlock 11 3049 9 0 := joinBlocks grp68 b1104
  have b1106 : edgeBlock 11 3049 9 512 := by decide +kernel
  have b1107 : edgeBlock 11 3049 10 0 := joinBlocks b1105 b1106
  have b1108 : edgeBlock 11 3049 10 1024 := by decide +kernel
  have b1109 : edgeBlock 11 3049 11 0 := joinBlocks b1107 b1108
  have b1110 : edgeBlock 11 3049 11 2048 := by decide +kernel
  have b1111 : edgeBlock 11 3049 12 0 := joinBlocks b1109 b1110
  have b1112 : passed 12 3049 := fromEdges (by decide +kernel) b1111
  have b1113 : edgeBlock 12 347 0 1 := fromChild (p := 3049) (by decide +kernel) b1112
  have b1114 : edgeBlock 12 347 1 0 := joinBlocks grp63.2.2.1 b1113
  have b1115 : edgeBlock 12 347 0 2 := by decide +kernel
  have b1116 : edgeBlock 11 2423 0 0 := by decide +kernel
  have b1117 : edgeBlock 10 16673 9 0 := by decide +kernel
  have b1118 : edgeBlock 10 16673 9 512 := by decide +kernel
  have b1119 : edgeBlock 10 16673 10 0 := joinBlocks b1117 b1118
  exact ⟨b1114, b1115, b1116, b1119⟩

set_option maxHeartbeats 0 in
private theorem grp70 : edgeBlock 11 2423 4 0 ∧ edgeBlock 11 2423 4 16 := by
  have b1120 : edgeBlock 10 16673 10 1024 := by decide +kernel
  have b1121 : edgeBlock 10 16673 11 0 := joinBlocks grp69.2.2.2 b1120
  have b1122 : passed 11 16673 := fromEdges (by decide +kernel) b1121
  have b1123 : edgeBlock 11 2423 0 1 := fromChild (p := 16673) (by decide +kernel) b1122
  have b1124 : edgeBlock 11 2423 1 0 := joinBlocks grp69.2.2.1 b1123
  have b1125 : edgeBlock 11 2423 1 2 := by decide +kernel
  have b1126 : edgeBlock 11 2423 2 0 := joinBlocks b1124 b1125
  have b1127 : edgeBlock 11 2423 2 4 := by decide +kernel
  have b1128 : edgeBlock 11 2423 3 0 := joinBlocks b1126 b1127
  have b1129 : edgeBlock 11 2423 1 8 := by decide +kernel
  have b1130 : edgeBlock 11 2423 1 10 := by decide +kernel
  have b1131 : edgeBlock 11 2423 2 8 := joinBlocks b1129 b1130
  have b1132 : edgeBlock 11 2423 2 12 := by decide +kernel
  have b1133 : edgeBlock 11 2423 3 8 := joinBlocks b1131 b1132
  have b1134 : edgeBlock 11 2423 4 0 := joinBlocks b1128 b1133
  have b1135 : edgeBlock 11 2423 4 16 := by decide +kernel
  exact ⟨b1134, b1135⟩

set_option maxHeartbeats 0 in
private theorem grp71 : passed 12 2423 := by
  have b1136 : edgeBlock 11 2423 5 0 := joinBlocks grp70.1 grp70.2
  have b1137 : edgeBlock 11 2423 5 32 := by decide +kernel
  have b1138 : edgeBlock 11 2423 6 0 := joinBlocks b1136 b1137
  have b1139 : edgeBlock 11 2423 6 64 := by decide +kernel
  have b1140 : edgeBlock 11 2423 7 0 := joinBlocks b1138 b1139
  have b1141 : edgeBlock 11 2423 7 128 := by decide +kernel
  have b1142 : edgeBlock 11 2423 8 0 := joinBlocks b1140 b1141
  have b1143 : edgeBlock 11 2423 8 256 := by decide +kernel
  have b1144 : edgeBlock 11 2423 9 0 := joinBlocks b1142 b1143
  have b1145 : edgeBlock 11 2423 9 512 := by decide +kernel
  have b1146 : edgeBlock 11 2423 10 0 := joinBlocks b1144 b1145
  have b1147 : edgeBlock 11 2423 10 1024 := by decide +kernel
  have b1148 : edgeBlock 11 2423 11 0 := joinBlocks b1146 b1147
  have b1149 : edgeBlock 11 2423 11 2048 := by decide +kernel
  have b1150 : edgeBlock 11 2423 12 0 := joinBlocks b1148 b1149
  have b1151 : passed 12 2423 := fromEdges (by decide +kernel) b1150
  exact b1151

set_option maxHeartbeats 0 in
private theorem grp72 : edgeBlock 12 347 2 0 ∧ edgeBlock 12 347 1 4 ∧ edgeBlock 12 347 0 6 ∧ edgeBlock 11 4211 8 0 := by
  have b1152 : edgeBlock 12 347 0 3 := fromChild (p := 2423) (by decide +kernel) grp71
  have b1153 : edgeBlock 12 347 1 2 := joinBlocks grp69.2.1 b1152
  have b1154 : edgeBlock 12 347 2 0 := joinBlocks grp69.1 b1153
  have b1155 : edgeBlock 12 347 1 4 := by decide +kernel
  have b1156 : edgeBlock 12 347 0 6 := by decide +kernel
  have b1157 : edgeBlock 11 4211 3 0 := by decide +kernel
  have b1158 : edgeBlock 11 4211 3 8 := by decide +kernel
  have b1159 : edgeBlock 11 4211 4 0 := joinBlocks b1157 b1158
  have b1160 : edgeBlock 11 4211 4 16 := by decide +kernel
  have b1161 : edgeBlock 11 4211 5 0 := joinBlocks b1159 b1160
  have b1162 : edgeBlock 11 4211 5 32 := by decide +kernel
  have b1163 : edgeBlock 11 4211 6 0 := joinBlocks b1161 b1162
  have b1164 : edgeBlock 11 4211 6 64 := by decide +kernel
  have b1165 : edgeBlock 11 4211 7 0 := joinBlocks b1163 b1164
  have b1166 : edgeBlock 11 4211 7 128 := by decide +kernel
  have b1167 : edgeBlock 11 4211 8 0 := joinBlocks b1165 b1166
  exact ⟨b1154, b1155, b1156, b1167⟩

set_option maxHeartbeats 0 in
private theorem grp73 : edgeBlock 12 347 5 0 ∧ edgeBlock 12 347 5 32 := by
  have b1168 : edgeBlock 11 4211 8 256 := by decide +kernel
  have b1169 : edgeBlock 11 4211 9 0 := joinBlocks grp72.2.2.2 b1168
  have b1170 : edgeBlock 11 4211 9 512 := by decide +kernel
  have b1171 : edgeBlock 11 4211 10 0 := joinBlocks b1169 b1170
  have b1172 : edgeBlock 11 4211 10 1024 := by decide +kernel
  have b1173 : edgeBlock 11 4211 11 0 := joinBlocks b1171 b1172
  have b1174 : passed 12 4211 := fromEdges (by decide +kernel) b1173
  have b1175 : edgeBlock 12 347 0 7 := fromChild (p := 4211) (by decide +kernel) b1174
  have b1176 : edgeBlock 12 347 1 6 := joinBlocks grp72.2.2.1 b1175
  have b1177 : edgeBlock 12 347 2 4 := joinBlocks grp72.2.1 b1176
  have b1178 : edgeBlock 12 347 3 0 := joinBlocks grp72.1 b1177
  have b1179 : edgeBlock 12 347 3 8 := by decide +kernel
  have b1180 : edgeBlock 12 347 4 0 := joinBlocks b1178 b1179
  have b1181 : edgeBlock 12 347 4 16 := by decide +kernel
  have b1182 : edgeBlock 12 347 5 0 := joinBlocks b1180 b1181
  have b1183 : edgeBlock 12 347 5 32 := by decide +kernel
  exact ⟨b1182, b1183⟩

set_option maxHeartbeats 0 in
private theorem grp74 : passed 13 347 := by
  have b1184 : edgeBlock 12 347 6 0 := joinBlocks grp73.1 grp73.2
  have b1185 : edgeBlock 12 347 6 64 := by decide +kernel
  have b1186 : edgeBlock 12 347 7 0 := joinBlocks b1184 b1185
  have b1187 : edgeBlock 12 347 7 128 := by decide +kernel
  have b1188 : edgeBlock 12 347 8 0 := joinBlocks b1186 b1187
  have b1189 : edgeBlock 12 347 8 256 := by decide +kernel
  have b1190 : edgeBlock 12 347 9 0 := joinBlocks b1188 b1189
  have b1191 : edgeBlock 12 347 9 512 := by decide +kernel
  have b1192 : edgeBlock 12 347 10 0 := joinBlocks b1190 b1191
  have b1193 : edgeBlock 12 347 10 1024 := by decide +kernel
  have b1194 : edgeBlock 12 347 11 0 := joinBlocks b1192 b1193
  have b1195 : edgeBlock 12 347 11 2048 := by decide +kernel
  have b1196 : edgeBlock 12 347 12 0 := joinBlocks b1194 b1195
  have b1197 : edgeBlock 12 347 12 4096 := by decide +kernel
  have b1198 : edgeBlock 12 347 13 0 := joinBlocks b1196 b1197
  have b1199 : passed 13 347 := fromEdges (by decide +kernel) b1198
  exact b1199

set_option maxHeartbeats 0 in
private theorem grp75 : edgeBlock 13 19 1 8 ∧ edgeBlock 12 439 1 0 ∧ edgeBlock 12 439 1 2 := by
  have b1200 : edgeBlock 13 19 0 9 := fromChild (p := 347) (by decide +kernel) grp74
  have b1201 : edgeBlock 13 19 1 8 := joinBlocks grp63.2.1 b1200
  have b1202 : edgeBlock 11 3217 8 0 := by decide +kernel
  have b1203 : edgeBlock 11 3217 8 256 := by decide +kernel
  have b1204 : edgeBlock 11 3217 9 0 := joinBlocks b1202 b1203
  have b1205 : edgeBlock 11 3217 9 512 := by decide +kernel
  have b1206 : edgeBlock 11 3217 10 0 := joinBlocks b1204 b1205
  have b1207 : edgeBlock 11 3217 10 1024 := by decide +kernel
  have b1208 : edgeBlock 11 3217 11 0 := joinBlocks b1206 b1207
  have b1209 : edgeBlock 11 3217 11 2048 := by decide +kernel
  have b1210 : edgeBlock 11 3217 12 0 := joinBlocks b1208 b1209
  have b1211 : passed 12 3217 := fromEdges (by decide +kernel) b1210
  have b1212 : edgeBlock 12 439 0 0 := fromChild (p := 3217) (by decide +kernel) b1211
  have b1213 : edgeBlock 12 439 0 1 := by decide +kernel
  have b1214 : edgeBlock 12 439 1 0 := joinBlocks b1212 b1213
  have b1215 : edgeBlock 12 439 1 2 := by decide +kernel
  exact ⟨b1201, b1214, b1215⟩

set_option maxHeartbeats 0 in
private theorem grp76 : edgeBlock 12 439 9 0 ∧ edgeBlock 12 439 9 512 := by
  have b1216 : edgeBlock 12 439 2 0 := joinBlocks grp75.2.1 grp75.2.2
  have b1217 : edgeBlock 12 439 2 4 := by decide +kernel
  have b1218 : edgeBlock 12 439 3 0 := joinBlocks b1216 b1217
  have b1219 : edgeBlock 12 439 3 8 := by decide +kernel
  have b1220 : edgeBlock 12 439 4 0 := joinBlocks b1218 b1219
  have b1221 : edgeBlock 12 439 4 16 := by decide +kernel
  have b1222 : edgeBlock 12 439 5 0 := joinBlocks b1220 b1221
  have b1223 : edgeBlock 12 439 5 32 := by decide +kernel
  have b1224 : edgeBlock 12 439 6 0 := joinBlocks b1222 b1223
  have b1225 : edgeBlock 12 439 6 64 := by decide +kernel
  have b1226 : edgeBlock 12 439 7 0 := joinBlocks b1224 b1225
  have b1227 : edgeBlock 12 439 7 128 := by decide +kernel
  have b1228 : edgeBlock 12 439 8 0 := joinBlocks b1226 b1227
  have b1229 : edgeBlock 12 439 8 256 := by decide +kernel
  have b1230 : edgeBlock 12 439 9 0 := joinBlocks b1228 b1229
  have b1231 : edgeBlock 12 439 9 512 := by decide +kernel
  exact ⟨b1230, b1231⟩

set_option maxHeartbeats 0 in
private theorem grp77 : edgeBlock 13 19 2 8 ∧ edgeBlock 13 19 1 12 ∧ edgeBlock 13 19 0 14 ∧ edgeBlock 10 9187 6 0 ∧ edgeBlock 10 9187 6 64 := by
  have b1232 : edgeBlock 12 439 10 0 := joinBlocks grp76.1 grp76.2
  have b1233 : edgeBlock 12 439 10 1024 := by decide +kernel
  have b1234 : edgeBlock 12 439 11 0 := joinBlocks b1232 b1233
  have b1235 : edgeBlock 12 439 11 2048 := by decide +kernel
  have b1236 : edgeBlock 12 439 12 0 := joinBlocks b1234 b1235
  have b1237 : edgeBlock 12 439 12 4096 := by decide +kernel
  have b1238 : edgeBlock 12 439 13 0 := joinBlocks b1236 b1237
  have b1239 : passed 13 439 := fromEdges (by decide +kernel) b1238
  have b1240 : edgeBlock 13 19 0 10 := fromChild (p := 439) (by decide +kernel) b1239
  have b1241 : edgeBlock 13 19 0 11 := by decide +kernel
  have b1242 : edgeBlock 13 19 1 10 := joinBlocks b1240 b1241
  have b1243 : edgeBlock 13 19 2 8 := joinBlocks grp75.1 b1242
  have b1244 : edgeBlock 13 19 1 12 := by decide +kernel
  have b1245 : edgeBlock 13 19 0 14 := by decide +kernel
  have b1246 : edgeBlock 10 9187 6 0 := by decide +kernel
  have b1247 : edgeBlock 10 9187 6 64 := by decide +kernel
  exact ⟨b1243, b1244, b1245, b1246, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp78 : edgeBlock 11 2557 1 0 ∧ edgeBlock 11 2557 1 2 := by
  have b1248 : edgeBlock 10 9187 7 0 := joinBlocks grp77.2.2.2.1 grp77.2.2.2.2
  have b1249 : edgeBlock 10 9187 7 128 := by decide +kernel
  have b1250 : edgeBlock 10 9187 8 0 := joinBlocks b1248 b1249
  have b1251 : edgeBlock 10 9187 8 256 := by decide +kernel
  have b1252 : edgeBlock 10 9187 9 0 := joinBlocks b1250 b1251
  have b1253 : edgeBlock 10 9187 9 512 := by decide +kernel
  have b1254 : edgeBlock 10 9187 10 0 := joinBlocks b1252 b1253
  have b1255 : edgeBlock 10 9187 10 1024 := by decide +kernel
  have b1256 : edgeBlock 10 9187 11 0 := joinBlocks b1254 b1255
  have b1257 : edgeBlock 10 9187 11 2048 := by decide +kernel
  have b1258 : edgeBlock 10 9187 12 0 := joinBlocks b1256 b1257
  have b1259 : passed 11 9187 := fromEdges (by decide +kernel) b1258
  have b1260 : edgeBlock 11 2557 0 0 := fromChild (p := 9187) (by decide +kernel) b1259
  have b1261 : edgeBlock 11 2557 0 1 := by decide +kernel
  have b1262 : edgeBlock 11 2557 1 0 := joinBlocks b1260 b1261
  have b1263 : edgeBlock 11 2557 1 2 := by decide +kernel
  exact ⟨b1262, b1263⟩

set_option maxHeartbeats 0 in
private theorem grp79 : edgeBlock 11 2557 9 0 ∧ edgeBlock 11 2557 9 512 := by
  have b1264 : edgeBlock 11 2557 2 0 := joinBlocks grp78.1 grp78.2
  have b1265 : edgeBlock 11 2557 2 4 := by decide +kernel
  have b1266 : edgeBlock 11 2557 3 0 := joinBlocks b1264 b1265
  have b1267 : edgeBlock 11 2557 3 8 := by decide +kernel
  have b1268 : edgeBlock 11 2557 4 0 := joinBlocks b1266 b1267
  have b1269 : edgeBlock 11 2557 4 16 := by decide +kernel
  have b1270 : edgeBlock 11 2557 5 0 := joinBlocks b1268 b1269
  have b1271 : edgeBlock 11 2557 5 32 := by decide +kernel
  have b1272 : edgeBlock 11 2557 6 0 := joinBlocks b1270 b1271
  have b1273 : edgeBlock 11 2557 6 64 := by decide +kernel
  have b1274 : edgeBlock 11 2557 7 0 := joinBlocks b1272 b1273
  have b1275 : edgeBlock 11 2557 7 128 := by decide +kernel
  have b1276 : edgeBlock 11 2557 8 0 := joinBlocks b1274 b1275
  have b1277 : edgeBlock 11 2557 8 256 := by decide +kernel
  have b1278 : edgeBlock 11 2557 9 0 := joinBlocks b1276 b1277
  have b1279 : edgeBlock 11 2557 9 512 := by decide +kernel
  exact ⟨b1278, b1279⟩

set_option maxHeartbeats 0 in
private theorem grp80 : edgeBlock 12 613 4 0 ∧ edgeBlock 12 613 4 16 := by
  have b1280 : edgeBlock 11 2557 10 0 := joinBlocks grp79.1 grp79.2
  have b1281 : edgeBlock 11 2557 10 1024 := by decide +kernel
  have b1282 : edgeBlock 11 2557 11 0 := joinBlocks b1280 b1281
  have b1283 : edgeBlock 11 2557 11 2048 := by decide +kernel
  have b1284 : edgeBlock 11 2557 12 0 := joinBlocks b1282 b1283
  have b1285 : passed 12 2557 := fromEdges (by decide +kernel) b1284
  have b1286 : edgeBlock 12 613 0 0 := fromChild (p := 2557) (by decide +kernel) b1285
  have b1287 : edgeBlock 12 613 0 1 := by decide +kernel
  have b1288 : edgeBlock 12 613 1 0 := joinBlocks b1286 b1287
  have b1289 : edgeBlock 12 613 1 2 := by decide +kernel
  have b1290 : edgeBlock 12 613 2 0 := joinBlocks b1288 b1289
  have b1291 : edgeBlock 12 613 2 4 := by decide +kernel
  have b1292 : edgeBlock 12 613 3 0 := joinBlocks b1290 b1291
  have b1293 : edgeBlock 12 613 3 8 := by decide +kernel
  have b1294 : edgeBlock 12 613 4 0 := joinBlocks b1292 b1293
  have b1295 : edgeBlock 12 613 4 16 := by decide +kernel
  exact ⟨b1294, b1295⟩

set_option maxHeartbeats 0 in
private theorem grp81 : passed 13 613 := by
  have b1296 : edgeBlock 12 613 5 0 := joinBlocks grp80.1 grp80.2
  have b1297 : edgeBlock 12 613 5 32 := by decide +kernel
  have b1298 : edgeBlock 12 613 6 0 := joinBlocks b1296 b1297
  have b1299 : edgeBlock 12 613 6 64 := by decide +kernel
  have b1300 : edgeBlock 12 613 7 0 := joinBlocks b1298 b1299
  have b1301 : edgeBlock 12 613 7 128 := by decide +kernel
  have b1302 : edgeBlock 12 613 8 0 := joinBlocks b1300 b1301
  have b1303 : edgeBlock 12 613 8 256 := by decide +kernel
  have b1304 : edgeBlock 12 613 9 0 := joinBlocks b1302 b1303
  have b1305 : edgeBlock 12 613 9 512 := by decide +kernel
  have b1306 : edgeBlock 12 613 10 0 := joinBlocks b1304 b1305
  have b1307 : edgeBlock 12 613 10 1024 := by decide +kernel
  have b1308 : edgeBlock 12 613 11 0 := joinBlocks b1306 b1307
  have b1309 : edgeBlock 12 613 11 2048 := by decide +kernel
  have b1310 : edgeBlock 12 613 12 0 := joinBlocks b1308 b1309
  have b1311 : passed 13 613 := fromEdges (by decide +kernel) b1310
  exact b1311

set_option maxHeartbeats 0 in
private theorem grp82 : edgeBlock 13 19 4 0 ∧ edgeBlock 11 4729 9 0 := by
  have b1312 : edgeBlock 13 19 0 15 := fromChild (p := 613) (by decide +kernel) grp81
  have b1313 : edgeBlock 13 19 1 14 := joinBlocks grp77.2.2.1 b1312
  have b1314 : edgeBlock 13 19 2 12 := joinBlocks grp77.2.1 b1313
  have b1315 : edgeBlock 13 19 3 8 := joinBlocks grp77.1 b1314
  have b1316 : edgeBlock 13 19 4 0 := joinBlocks grp63.1 b1315
  have b1317 : edgeBlock 11 4729 4 0 := by decide +kernel
  have b1318 : edgeBlock 11 4729 4 16 := by decide +kernel
  have b1319 : edgeBlock 11 4729 5 0 := joinBlocks b1317 b1318
  have b1320 : edgeBlock 11 4729 5 32 := by decide +kernel
  have b1321 : edgeBlock 11 4729 6 0 := joinBlocks b1319 b1320
  have b1322 : edgeBlock 11 4729 6 64 := by decide +kernel
  have b1323 : edgeBlock 11 4729 7 0 := joinBlocks b1321 b1322
  have b1324 : edgeBlock 11 4729 7 128 := by decide +kernel
  have b1325 : edgeBlock 11 4729 8 0 := joinBlocks b1323 b1324
  have b1326 : edgeBlock 11 4729 8 256 := by decide +kernel
  have b1327 : edgeBlock 11 4729 9 0 := joinBlocks b1325 b1326
  exact ⟨b1316, b1327⟩

set_option maxHeartbeats 0 in
private theorem grp83 : edgeBlock 12 1013 5 0 := by
  have b1328 : edgeBlock 11 4729 9 512 := by decide +kernel
  have b1329 : edgeBlock 11 4729 10 0 := joinBlocks grp82.2 b1328
  have b1330 : edgeBlock 11 4729 10 1024 := by decide +kernel
  have b1331 : edgeBlock 11 4729 11 0 := joinBlocks b1329 b1330
  have b1332 : passed 12 4729 := fromEdges (by decide +kernel) b1331
  have b1333 : edgeBlock 12 1013 0 0 := fromChild (p := 4729) (by decide +kernel) b1332
  have b1334 : edgeBlock 12 1013 0 1 := by decide +kernel
  have b1335 : edgeBlock 12 1013 1 0 := joinBlocks b1333 b1334
  have b1336 : edgeBlock 12 1013 1 2 := by decide +kernel
  have b1337 : edgeBlock 12 1013 2 0 := joinBlocks b1335 b1336
  have b1338 : edgeBlock 12 1013 2 4 := by decide +kernel
  have b1339 : edgeBlock 12 1013 3 0 := joinBlocks b1337 b1338
  have b1340 : edgeBlock 12 1013 3 8 := by decide +kernel
  have b1341 : edgeBlock 12 1013 4 0 := joinBlocks b1339 b1340
  have b1342 : edgeBlock 12 1013 4 16 := by decide +kernel
  have b1343 : edgeBlock 12 1013 5 0 := joinBlocks b1341 b1342
  exact b1343

set_option maxHeartbeats 0 in
private theorem grp84 : edgeBlock 13 19 0 16 := by
  have b1344 : edgeBlock 12 1013 5 32 := by decide +kernel
  have b1345 : edgeBlock 12 1013 6 0 := joinBlocks grp83 b1344
  have b1346 : edgeBlock 12 1013 6 64 := by decide +kernel
  have b1347 : edgeBlock 12 1013 7 0 := joinBlocks b1345 b1346
  have b1348 : edgeBlock 12 1013 7 128 := by decide +kernel
  have b1349 : edgeBlock 12 1013 8 0 := joinBlocks b1347 b1348
  have b1350 : edgeBlock 12 1013 8 256 := by decide +kernel
  have b1351 : edgeBlock 12 1013 9 0 := joinBlocks b1349 b1350
  have b1352 : edgeBlock 12 1013 9 512 := by decide +kernel
  have b1353 : edgeBlock 12 1013 10 0 := joinBlocks b1351 b1352
  have b1354 : edgeBlock 12 1013 10 1024 := by decide +kernel
  have b1355 : edgeBlock 12 1013 11 0 := joinBlocks b1353 b1354
  have b1356 : edgeBlock 12 1013 11 2048 := by decide +kernel
  have b1357 : edgeBlock 12 1013 12 0 := joinBlocks b1355 b1356
  have b1358 : passed 13 1013 := fromEdges (by decide +kernel) b1357
  have b1359 : edgeBlock 13 19 0 16 := fromChild (p := 1013) (by decide +kernel) b1358
  exact b1359

set_option maxHeartbeats 0 in
private theorem grp85 : edgeBlock 13 19 1 16 ∧ edgeBlock 13 19 0 18 ∧ edgeBlock 12 563 0 0 ∧ edgeBlock 11 2671 9 0 ∧ edgeBlock 11 2671 9 512 := by
  have b1360 : edgeBlock 13 19 0 17 := by decide +kernel
  have b1361 : edgeBlock 13 19 1 16 := joinBlocks grp84 b1360
  have b1362 : edgeBlock 13 19 0 18 := by decide +kernel
  have b1363 : edgeBlock 12 563 0 0 := by decide +kernel
  have b1364 : edgeBlock 11 2671 4 0 := by decide +kernel
  have b1365 : edgeBlock 11 2671 4 16 := by decide +kernel
  have b1366 : edgeBlock 11 2671 5 0 := joinBlocks b1364 b1365
  have b1367 : edgeBlock 11 2671 5 32 := by decide +kernel
  have b1368 : edgeBlock 11 2671 6 0 := joinBlocks b1366 b1367
  have b1369 : edgeBlock 11 2671 6 64 := by decide +kernel
  have b1370 : edgeBlock 11 2671 7 0 := joinBlocks b1368 b1369
  have b1371 : edgeBlock 11 2671 7 128 := by decide +kernel
  have b1372 : edgeBlock 11 2671 8 0 := joinBlocks b1370 b1371
  have b1373 : edgeBlock 11 2671 8 256 := by decide +kernel
  have b1374 : edgeBlock 11 2671 9 0 := joinBlocks b1372 b1373
  have b1375 : edgeBlock 11 2671 9 512 := by decide +kernel
  exact ⟨b1361, b1362, b1363, b1374, b1375⟩

set_option maxHeartbeats 0 in
private theorem grp86 : edgeBlock 12 563 2 0 := by
  have b1376 : edgeBlock 11 2671 10 0 := joinBlocks grp85.2.2.2.1 grp85.2.2.2.2
  have b1377 : edgeBlock 11 2671 10 1024 := by decide +kernel
  have b1378 : edgeBlock 11 2671 11 0 := joinBlocks b1376 b1377
  have b1379 : edgeBlock 11 2671 11 2048 := by decide +kernel
  have b1380 : edgeBlock 11 2671 12 0 := joinBlocks b1378 b1379
  have b1381 : passed 12 2671 := fromEdges (by decide +kernel) b1380
  have b1382 : edgeBlock 12 563 0 1 := fromChild (p := 2671) (by decide +kernel) b1381
  have b1383 : edgeBlock 12 563 1 0 := joinBlocks grp85.2.2.1 b1382
  have b1384 : edgeBlock 12 563 0 2 := by decide +kernel
  have b1385 : edgeBlock 11 4483 10 0 := by decide +kernel
  have b1386 : edgeBlock 11 4483 10 1024 := by decide +kernel
  have b1387 : edgeBlock 11 4483 11 0 := joinBlocks b1385 b1386
  have b1388 : passed 12 4483 := fromEdges (by decide +kernel) b1387
  have b1389 : edgeBlock 12 563 0 3 := fromChild (p := 4483) (by decide +kernel) b1388
  have b1390 : edgeBlock 12 563 1 2 := joinBlocks b1384 b1389
  have b1391 : edgeBlock 12 563 2 0 := joinBlocks b1383 b1390
  exact b1391

set_option maxHeartbeats 0 in
private theorem grp87 : edgeBlock 12 563 3 0 := by
  have b1392 : edgeBlock 12 563 1 4 := by decide +kernel
  have b1393 : edgeBlock 11 12713 6 0 := by decide +kernel
  have b1394 : edgeBlock 11 12713 6 64 := by decide +kernel
  have b1395 : edgeBlock 11 12713 7 0 := joinBlocks b1393 b1394
  have b1396 : edgeBlock 11 12713 7 128 := by decide +kernel
  have b1397 : edgeBlock 11 12713 8 0 := joinBlocks b1395 b1396
  have b1398 : edgeBlock 11 12713 8 256 := by decide +kernel
  have b1399 : edgeBlock 11 12713 9 0 := joinBlocks b1397 b1398
  have b1400 : edgeBlock 11 12713 9 512 := by decide +kernel
  have b1401 : edgeBlock 11 12713 10 0 := joinBlocks b1399 b1400
  have b1402 : passed 12 12713 := fromEdges (by decide +kernel) b1401
  have b1403 : edgeBlock 12 563 0 6 := fromChild (p := 12713) (by decide +kernel) b1402
  have b1404 : edgeBlock 12 563 0 7 := by decide +kernel
  have b1405 : edgeBlock 12 563 1 6 := joinBlocks b1403 b1404
  have b1406 : edgeBlock 12 563 2 4 := joinBlocks b1392 b1405
  have b1407 : edgeBlock 12 563 3 0 := joinBlocks grp86 b1406
  exact b1407

set_option maxHeartbeats 0 in
private theorem grp88 : edgeBlock 12 563 10 0 := by
  have b1408 : edgeBlock 12 563 3 8 := by decide +kernel
  have b1409 : edgeBlock 12 563 4 0 := joinBlocks grp87 b1408
  have b1410 : edgeBlock 12 563 3 16 := by decide +kernel
  have b1411 : edgeBlock 12 563 3 24 := by decide +kernel
  have b1412 : edgeBlock 12 563 4 16 := joinBlocks b1410 b1411
  have b1413 : edgeBlock 12 563 5 0 := joinBlocks b1409 b1412
  have b1414 : edgeBlock 12 563 5 32 := by decide +kernel
  have b1415 : edgeBlock 12 563 6 0 := joinBlocks b1413 b1414
  have b1416 : edgeBlock 12 563 6 64 := by decide +kernel
  have b1417 : edgeBlock 12 563 7 0 := joinBlocks b1415 b1416
  have b1418 : edgeBlock 12 563 7 128 := by decide +kernel
  have b1419 : edgeBlock 12 563 8 0 := joinBlocks b1417 b1418
  have b1420 : edgeBlock 12 563 8 256 := by decide +kernel
  have b1421 : edgeBlock 12 563 9 0 := joinBlocks b1419 b1420
  have b1422 : edgeBlock 12 563 9 512 := by decide +kernel
  have b1423 : edgeBlock 12 563 10 0 := joinBlocks b1421 b1422
  exact b1423

set_option maxHeartbeats 0 in
private theorem grp89 : edgeBlock 13 19 3 16 ∧ edgeBlock 12 991 6 0 ∧ edgeBlock 12 991 6 64 := by
  have b1424 : edgeBlock 12 563 10 1024 := by decide +kernel
  have b1425 : edgeBlock 12 563 11 0 := joinBlocks grp88 b1424
  have b1426 : edgeBlock 12 563 11 2048 := by decide +kernel
  have b1427 : edgeBlock 12 563 12 0 := joinBlocks b1425 b1426
  have b1428 : passed 13 563 := fromEdges (by decide +kernel) b1427
  have b1429 : edgeBlock 13 19 0 19 := fromChild (p := 563) (by decide +kernel) b1428
  have b1430 : edgeBlock 13 19 1 18 := joinBlocks grp85.2.1 b1429
  have b1431 : edgeBlock 13 19 2 16 := joinBlocks grp85.1 b1430
  have b1432 : edgeBlock 13 19 2 20 := by decide +kernel
  have b1433 : edgeBlock 13 19 3 16 := joinBlocks b1431 b1432
  have b1434 : edgeBlock 12 991 4 0 := by decide +kernel
  have b1435 : edgeBlock 12 991 4 16 := by decide +kernel
  have b1436 : edgeBlock 12 991 5 0 := joinBlocks b1434 b1435
  have b1437 : edgeBlock 12 991 5 32 := by decide +kernel
  have b1438 : edgeBlock 12 991 6 0 := joinBlocks b1436 b1437
  have b1439 : edgeBlock 12 991 6 64 := by decide +kernel
  exact ⟨b1433, b1438, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp90 : edgeBlock 13 19 1 24 ∧ edgeBlock 13 19 1 26 := by
  have b1440 : edgeBlock 12 991 7 0 := joinBlocks grp89.2.1 grp89.2.2
  have b1441 : edgeBlock 12 991 7 128 := by decide +kernel
  have b1442 : edgeBlock 12 991 8 0 := joinBlocks b1440 b1441
  have b1443 : edgeBlock 12 991 8 256 := by decide +kernel
  have b1444 : edgeBlock 12 991 9 0 := joinBlocks b1442 b1443
  have b1445 : edgeBlock 12 991 9 512 := by decide +kernel
  have b1446 : edgeBlock 12 991 10 0 := joinBlocks b1444 b1445
  have b1447 : edgeBlock 12 991 10 1024 := by decide +kernel
  have b1448 : edgeBlock 12 991 11 0 := joinBlocks b1446 b1447
  have b1449 : edgeBlock 12 991 11 2048 := by decide +kernel
  have b1450 : edgeBlock 12 991 12 0 := joinBlocks b1448 b1449
  have b1451 : passed 13 991 := fromEdges (by decide +kernel) b1450
  have b1452 : edgeBlock 13 19 0 24 := fromChild (p := 991) (by decide +kernel) b1451
  have b1453 : edgeBlock 13 19 0 25 := by decide +kernel
  have b1454 : edgeBlock 13 19 1 24 := joinBlocks b1452 b1453
  have b1455 : edgeBlock 13 19 1 26 := by decide +kernel
  exact ⟨b1454, b1455⟩

set_option maxHeartbeats 0 in
private theorem grp91 : edgeBlock 13 19 5 0 ∧ edgeBlock 13 19 2 32 ∧ edgeBlock 13 19 1 36 ∧ edgeBlock 13 19 0 38 ∧ edgeBlock 12 1187 5 0 ∧ edgeBlock 12 1187 5 32 := by
  have b1456 : edgeBlock 13 19 2 24 := joinBlocks grp90.1 grp90.2
  have b1457 : edgeBlock 13 19 2 28 := by decide +kernel
  have b1458 : edgeBlock 13 19 3 24 := joinBlocks b1456 b1457
  have b1459 : edgeBlock 13 19 4 16 := joinBlocks grp89.1 b1458
  have b1460 : edgeBlock 13 19 5 0 := joinBlocks grp82.1 b1459
  have b1461 : edgeBlock 13 19 2 32 := by decide +kernel
  have b1462 : edgeBlock 13 19 1 36 := by decide +kernel
  have b1463 : edgeBlock 13 19 0 38 := by decide +kernel
  have b1464 : edgeBlock 12 1187 2 0 := by decide +kernel
  have b1465 : edgeBlock 12 1187 2 4 := by decide +kernel
  have b1466 : edgeBlock 12 1187 3 0 := joinBlocks b1464 b1465
  have b1467 : edgeBlock 12 1187 3 8 := by decide +kernel
  have b1468 : edgeBlock 12 1187 4 0 := joinBlocks b1466 b1467
  have b1469 : edgeBlock 12 1187 4 16 := by decide +kernel
  have b1470 : edgeBlock 12 1187 5 0 := joinBlocks b1468 b1469
  have b1471 : edgeBlock 12 1187 5 32 := by decide +kernel
  exact ⟨b1460, b1461, b1462, b1463, b1470, b1471⟩

set_option maxHeartbeats 0 in
private theorem grp92 : edgeBlock 13 19 3 32 := by
  have b1472 : edgeBlock 12 1187 6 0 := joinBlocks grp91.2.2.2.2.1 grp91.2.2.2.2.2
  have b1473 : edgeBlock 12 1187 6 64 := by decide +kernel
  have b1474 : edgeBlock 12 1187 7 0 := joinBlocks b1472 b1473
  have b1475 : edgeBlock 12 1187 7 128 := by decide +kernel
  have b1476 : edgeBlock 12 1187 8 0 := joinBlocks b1474 b1475
  have b1477 : edgeBlock 12 1187 8 256 := by decide +kernel
  have b1478 : edgeBlock 12 1187 9 0 := joinBlocks b1476 b1477
  have b1479 : edgeBlock 12 1187 9 512 := by decide +kernel
  have b1480 : edgeBlock 12 1187 10 0 := joinBlocks b1478 b1479
  have b1481 : edgeBlock 12 1187 10 1024 := by decide +kernel
  have b1482 : edgeBlock 12 1187 11 0 := joinBlocks b1480 b1481
  have b1483 : passed 13 1187 := fromEdges (by decide +kernel) b1482
  have b1484 : edgeBlock 13 19 0 39 := fromChild (p := 1187) (by decide +kernel) b1483
  have b1485 : edgeBlock 13 19 1 38 := joinBlocks grp91.2.2.2.1 b1484
  have b1486 : edgeBlock 13 19 2 36 := joinBlocks grp91.2.2.1 b1485
  have b1487 : edgeBlock 13 19 3 32 := joinBlocks grp91.2.1 b1486
  exact b1487

set_option maxHeartbeats 0 in
private theorem grp93 : edgeBlock 13 19 1 40 ∧ edgeBlock 13 19 1 42 := by
  have b1488 : edgeBlock 13 19 1 40 := by decide +kernel
  have b1489 : edgeBlock 13 19 0 42 := by decide +kernel
  have b1490 : edgeBlock 12 1051 6 0 := by decide +kernel
  have b1491 : edgeBlock 12 1051 6 64 := by decide +kernel
  have b1492 : edgeBlock 12 1051 7 0 := joinBlocks b1490 b1491
  have b1493 : edgeBlock 12 1051 7 128 := by decide +kernel
  have b1494 : edgeBlock 12 1051 8 0 := joinBlocks b1492 b1493
  have b1495 : edgeBlock 12 1051 8 256 := by decide +kernel
  have b1496 : edgeBlock 12 1051 9 0 := joinBlocks b1494 b1495
  have b1497 : edgeBlock 12 1051 9 512 := by decide +kernel
  have b1498 : edgeBlock 12 1051 10 0 := joinBlocks b1496 b1497
  have b1499 : edgeBlock 12 1051 10 1024 := by decide +kernel
  have b1500 : edgeBlock 12 1051 11 0 := joinBlocks b1498 b1499
  have b1501 : passed 13 1051 := fromEdges (by decide +kernel) b1500
  have b1502 : edgeBlock 13 19 0 43 := fromChild (p := 1051) (by decide +kernel) b1501
  have b1503 : edgeBlock 13 19 1 42 := joinBlocks b1489 b1502
  exact ⟨b1488, b1503⟩

set_option maxHeartbeats 0 in
private theorem grp94 : edgeBlock 13 19 4 32 ∧ edgeBlock 12 2039 5 0 ∧ edgeBlock 12 2039 5 32 := by
  have b1504 : edgeBlock 13 19 2 40 := joinBlocks grp93.1 grp93.2
  have b1505 : edgeBlock 13 19 2 44 := by decide +kernel
  have b1506 : edgeBlock 13 19 3 40 := joinBlocks b1504 b1505
  have b1507 : edgeBlock 13 19 4 32 := joinBlocks grp92 b1506
  have b1508 : edgeBlock 12 2039 0 0 := by decide +kernel
  have b1509 : edgeBlock 12 2039 0 1 := by decide +kernel
  have b1510 : edgeBlock 12 2039 1 0 := joinBlocks b1508 b1509
  have b1511 : edgeBlock 12 2039 1 2 := by decide +kernel
  have b1512 : edgeBlock 12 2039 2 0 := joinBlocks b1510 b1511
  have b1513 : edgeBlock 12 2039 2 4 := by decide +kernel
  have b1514 : edgeBlock 12 2039 3 0 := joinBlocks b1512 b1513
  have b1515 : edgeBlock 12 2039 3 8 := by decide +kernel
  have b1516 : edgeBlock 12 2039 4 0 := joinBlocks b1514 b1515
  have b1517 : edgeBlock 12 2039 4 16 := by decide +kernel
  have b1518 : edgeBlock 12 2039 5 0 := joinBlocks b1516 b1517
  have b1519 : edgeBlock 12 2039 5 32 := by decide +kernel
  exact ⟨b1507, b1518, b1519⟩

set_option maxHeartbeats 0 in
private theorem grp95 : edgeBlock 13 19 0 48 ∧ edgeBlock 12 1327 5 0 := by
  have b1520 : edgeBlock 12 2039 6 0 := joinBlocks grp94.2.1 grp94.2.2
  have b1521 : edgeBlock 12 2039 6 64 := by decide +kernel
  have b1522 : edgeBlock 12 2039 7 0 := joinBlocks b1520 b1521
  have b1523 : edgeBlock 12 2039 7 128 := by decide +kernel
  have b1524 : edgeBlock 12 2039 8 0 := joinBlocks b1522 b1523
  have b1525 : edgeBlock 12 2039 8 256 := by decide +kernel
  have b1526 : edgeBlock 12 2039 9 0 := joinBlocks b1524 b1525
  have b1527 : edgeBlock 12 2039 9 512 := by decide +kernel
  have b1528 : edgeBlock 12 2039 10 0 := joinBlocks b1526 b1527
  have b1529 : edgeBlock 12 2039 10 1024 := by decide +kernel
  have b1530 : edgeBlock 12 2039 11 0 := joinBlocks b1528 b1529
  have b1531 : passed 13 2039 := fromEdges (by decide +kernel) b1530
  have b1532 : edgeBlock 13 19 0 48 := fromChild (p := 2039) (by decide +kernel) b1531
  have b1533 : edgeBlock 12 1327 4 0 := by decide +kernel
  have b1534 : edgeBlock 12 1327 4 16 := by decide +kernel
  have b1535 : edgeBlock 12 1327 5 0 := joinBlocks b1533 b1534
  exact ⟨b1532, b1535⟩

set_option maxHeartbeats 0 in
private theorem grp96 : passed 13 1327 ∧ edgeBlock 13 19 1 48 ∧ edgeBlock 13 19 0 50 := by
  have b1536 : edgeBlock 12 1327 5 32 := by decide +kernel
  have b1537 : edgeBlock 12 1327 6 0 := joinBlocks grp95.2 b1536
  have b1538 : edgeBlock 12 1327 6 64 := by decide +kernel
  have b1539 : edgeBlock 12 1327 7 0 := joinBlocks b1537 b1538
  have b1540 : edgeBlock 12 1327 7 128 := by decide +kernel
  have b1541 : edgeBlock 12 1327 8 0 := joinBlocks b1539 b1540
  have b1542 : edgeBlock 12 1327 8 256 := by decide +kernel
  have b1543 : edgeBlock 12 1327 9 0 := joinBlocks b1541 b1542
  have b1544 : edgeBlock 12 1327 9 512 := by decide +kernel
  have b1545 : edgeBlock 12 1327 10 0 := joinBlocks b1543 b1544
  have b1546 : edgeBlock 12 1327 10 1024 := by decide +kernel
  have b1547 : edgeBlock 12 1327 11 0 := joinBlocks b1545 b1546
  have b1548 : passed 13 1327 := fromEdges (by decide +kernel) b1547
  have b1549 : edgeBlock 13 19 0 49 := fromChild (p := 1327) (by decide +kernel) b1548
  have b1550 : edgeBlock 13 19 1 48 := joinBlocks grp95.1 b1549
  have b1551 : edgeBlock 13 19 0 50 := by decide +kernel
  exact ⟨b1548, b1550, b1551⟩

set_option maxHeartbeats 0 in
private theorem grp97 : edgeBlock 12 1151 5 0 ∧ edgeBlock 12 1151 5 32 := by
  have b1552 : edgeBlock 12 1151 0 0 := by decide +kernel
  have b1553 : edgeBlock 11 5087 10 0 := by decide +kernel
  have b1554 : edgeBlock 11 5087 10 1024 := by decide +kernel
  have b1555 : edgeBlock 11 5087 11 0 := joinBlocks b1553 b1554
  have b1556 : passed 12 5087 := fromEdges (by decide +kernel) b1555
  have b1557 : edgeBlock 12 1151 0 1 := fromChild (p := 5087) (by decide +kernel) b1556
  have b1558 : edgeBlock 12 1151 1 0 := joinBlocks b1552 b1557
  have b1559 : edgeBlock 12 1151 1 2 := by decide +kernel
  have b1560 : edgeBlock 12 1151 2 0 := joinBlocks b1558 b1559
  have b1561 : edgeBlock 12 1151 2 4 := by decide +kernel
  have b1562 : edgeBlock 12 1151 3 0 := joinBlocks b1560 b1561
  have b1563 : edgeBlock 12 1151 3 8 := by decide +kernel
  have b1564 : edgeBlock 12 1151 4 0 := joinBlocks b1562 b1563
  have b1565 : edgeBlock 12 1151 4 16 := by decide +kernel
  have b1566 : edgeBlock 12 1151 5 0 := joinBlocks b1564 b1565
  have b1567 : edgeBlock 12 1151 5 32 := by decide +kernel
  exact ⟨b1566, b1567⟩

set_option maxHeartbeats 0 in
private theorem grp98 : edgeBlock 13 19 2 48 ∧ edgeBlock 13 19 2 52 := by
  have b1568 : edgeBlock 12 1151 6 0 := joinBlocks grp97.1 grp97.2
  have b1569 : edgeBlock 12 1151 6 64 := by decide +kernel
  have b1570 : edgeBlock 12 1151 7 0 := joinBlocks b1568 b1569
  have b1571 : edgeBlock 12 1151 7 128 := by decide +kernel
  have b1572 : edgeBlock 12 1151 8 0 := joinBlocks b1570 b1571
  have b1573 : edgeBlock 12 1151 8 256 := by decide +kernel
  have b1574 : edgeBlock 12 1151 9 0 := joinBlocks b1572 b1573
  have b1575 : edgeBlock 12 1151 9 512 := by decide +kernel
  have b1576 : edgeBlock 12 1151 10 0 := joinBlocks b1574 b1575
  have b1577 : edgeBlock 12 1151 10 1024 := by decide +kernel
  have b1578 : edgeBlock 12 1151 11 0 := joinBlocks b1576 b1577
  have b1579 : passed 13 1151 := fromEdges (by decide +kernel) b1578
  have b1580 : edgeBlock 13 19 0 51 := fromChild (p := 1151) (by decide +kernel) b1579
  have b1581 : edgeBlock 13 19 1 50 := joinBlocks grp96.2.2 b1580
  have b1582 : edgeBlock 13 19 2 48 := joinBlocks grp96.2.1 b1581
  have b1583 : edgeBlock 13 19 2 52 := by decide +kernel
  exact ⟨b1582, b1583⟩

set_option maxHeartbeats 0 in
private theorem grp99 : edgeBlock 13 19 6 0 ∧ edgeBlock 13 19 1 64 ∧ edgeBlock 13 19 0 66 ∧ edgeBlock 12 2213 6 0 := by
  have b1584 : edgeBlock 13 19 3 48 := joinBlocks grp98.1 grp98.2
  have b1585 : edgeBlock 13 19 3 56 := by decide +kernel
  have b1586 : edgeBlock 13 19 4 48 := joinBlocks b1584 b1585
  have b1587 : edgeBlock 13 19 5 32 := joinBlocks grp94.1 b1586
  have b1588 : edgeBlock 13 19 6 0 := joinBlocks grp91.1 b1587
  have b1589 : edgeBlock 13 19 1 64 := by decide +kernel
  have b1590 : edgeBlock 13 19 0 66 := by decide +kernel
  have b1591 : edgeBlock 12 2213 2 0 := by decide +kernel
  have b1592 : edgeBlock 12 2213 2 4 := by decide +kernel
  have b1593 : edgeBlock 12 2213 3 0 := joinBlocks b1591 b1592
  have b1594 : edgeBlock 12 2213 3 8 := by decide +kernel
  have b1595 : edgeBlock 12 2213 4 0 := joinBlocks b1593 b1594
  have b1596 : edgeBlock 12 2213 4 16 := by decide +kernel
  have b1597 : edgeBlock 12 2213 5 0 := joinBlocks b1595 b1596
  have b1598 : edgeBlock 12 2213 5 32 := by decide +kernel
  have b1599 : edgeBlock 12 2213 6 0 := joinBlocks b1597 b1598
  exact ⟨b1588, b1589, b1590, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp100 : passed 13 2213 ∧ edgeBlock 13 19 4 64 := by
  have b1600 : edgeBlock 12 2213 6 64 := by decide +kernel
  have b1601 : edgeBlock 12 2213 7 0 := joinBlocks grp99.2.2.2 b1600
  have b1602 : edgeBlock 12 2213 7 128 := by decide +kernel
  have b1603 : edgeBlock 12 2213 8 0 := joinBlocks b1601 b1602
  have b1604 : edgeBlock 12 2213 8 256 := by decide +kernel
  have b1605 : edgeBlock 12 2213 9 0 := joinBlocks b1603 b1604
  have b1606 : edgeBlock 12 2213 9 512 := by decide +kernel
  have b1607 : edgeBlock 12 2213 10 0 := joinBlocks b1605 b1606
  have b1608 : passed 13 2213 := fromEdges (by decide +kernel) b1607
  have b1609 : edgeBlock 13 19 0 67 := fromChild (p := 2213) (by decide +kernel) b1608
  have b1610 : edgeBlock 13 19 1 66 := joinBlocks grp99.2.2.1 b1609
  have b1611 : edgeBlock 13 19 2 64 := joinBlocks grp99.2.1 b1610
  have b1612 : edgeBlock 13 19 2 68 := by decide +kernel
  have b1613 : edgeBlock 13 19 3 64 := joinBlocks b1611 b1612
  have b1614 : edgeBlock 13 19 3 72 := by decide +kernel
  have b1615 : edgeBlock 13 19 4 64 := joinBlocks b1613 b1614
  exact ⟨b1608, b1615⟩

set_option maxHeartbeats 0 in
private theorem grp101 : edgeBlock 13 19 7 0 ∧ edgeBlock 13 19 4 128 := by
  have b1616 : edgeBlock 13 19 1 80 := by decide +kernel
  have b1617 : edgeBlock 13 19 1 82 := by decide +kernel
  have b1618 : edgeBlock 13 19 2 80 := joinBlocks b1616 b1617
  have b1619 : edgeBlock 13 19 2 84 := by decide +kernel
  have b1620 : edgeBlock 13 19 3 80 := joinBlocks b1618 b1619
  have b1621 : edgeBlock 13 19 2 88 := by decide +kernel
  have b1622 : edgeBlock 13 19 2 92 := by decide +kernel
  have b1623 : edgeBlock 13 19 3 88 := joinBlocks b1621 b1622
  have b1624 : edgeBlock 13 19 4 80 := joinBlocks b1620 b1623
  have b1625 : edgeBlock 13 19 5 64 := joinBlocks grp100.2 b1624
  have b1626 : edgeBlock 13 19 4 96 := by decide +kernel
  have b1627 : edgeBlock 13 19 4 112 := by decide +kernel
  have b1628 : edgeBlock 13 19 5 96 := joinBlocks b1626 b1627
  have b1629 : edgeBlock 13 19 6 64 := joinBlocks b1625 b1628
  have b1630 : edgeBlock 13 19 7 0 := joinBlocks grp99.1 b1629
  have b1631 : edgeBlock 13 19 4 128 := by decide +kernel
  exact ⟨b1630, b1631⟩

set_option maxHeartbeats 0 in
private theorem grp102 : edgeBlock 13 19 6 128 ∧ edgeBlock 13 19 5 192 ∧ edgeBlock 13 19 5 224 := by
  have b1632 : edgeBlock 13 19 3 144 := by decide +kernel
  have b1633 : edgeBlock 13 19 3 152 := by decide +kernel
  have b1634 : edgeBlock 13 19 4 144 := joinBlocks b1632 b1633
  have b1635 : edgeBlock 13 19 5 128 := joinBlocks grp101.2 b1634
  have b1636 : edgeBlock 13 19 4 160 := by decide +kernel
  have b1637 : edgeBlock 13 19 3 176 := by decide +kernel
  have b1638 : edgeBlock 13 19 3 184 := by decide +kernel
  have b1639 : edgeBlock 13 19 4 176 := joinBlocks b1637 b1638
  have b1640 : edgeBlock 13 19 5 160 := joinBlocks b1636 b1639
  have b1641 : edgeBlock 13 19 6 128 := joinBlocks b1635 b1640
  have b1642 : edgeBlock 13 19 3 192 := by decide +kernel
  have b1643 : edgeBlock 13 19 3 200 := by decide +kernel
  have b1644 : edgeBlock 13 19 4 192 := joinBlocks b1642 b1643
  have b1645 : edgeBlock 13 19 4 208 := by decide +kernel
  have b1646 : edgeBlock 13 19 5 192 := joinBlocks b1644 b1645
  have b1647 : edgeBlock 13 19 5 224 := by decide +kernel
  exact ⟨b1641, b1646, b1647⟩

set_option maxHeartbeats 0 in
private theorem grp103 : edgeBlock 13 19 9 0 ∧ edgeBlock 13 19 8 512 := by
  have b1648 : edgeBlock 13 19 6 192 := joinBlocks grp102.2.1 grp102.2.2
  have b1649 : edgeBlock 13 19 7 128 := joinBlocks grp102.1 b1648
  have b1650 : edgeBlock 13 19 8 0 := joinBlocks grp101.1 b1649
  have b1651 : edgeBlock 13 19 6 256 := by decide +kernel
  have b1652 : edgeBlock 13 19 6 320 := by decide +kernel
  have b1653 : edgeBlock 13 19 7 256 := joinBlocks b1651 b1652
  have b1654 : edgeBlock 13 19 5 384 := by decide +kernel
  have b1655 : edgeBlock 13 19 5 416 := by decide +kernel
  have b1656 : edgeBlock 13 19 6 384 := joinBlocks b1654 b1655
  have b1657 : edgeBlock 13 19 6 448 := by decide +kernel
  have b1658 : edgeBlock 13 19 7 384 := joinBlocks b1656 b1657
  have b1659 : edgeBlock 13 19 8 256 := joinBlocks b1653 b1658
  have b1660 : edgeBlock 13 19 9 0 := joinBlocks b1650 b1659
  have b1661 : edgeBlock 13 19 7 512 := by decide +kernel
  have b1662 : edgeBlock 13 19 7 640 := by decide +kernel
  have b1663 : edgeBlock 13 19 8 512 := joinBlocks b1661 b1662
  exact ⟨b1660, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp104 : edgeBlock 13 19 12 0 ∧ edgeBlock 13 19 12 4096 := by
  have b1664 : edgeBlock 13 19 8 768 := by decide +kernel
  have b1665 : edgeBlock 13 19 9 512 := joinBlocks grp103.2 b1664
  have b1666 : edgeBlock 13 19 10 0 := joinBlocks grp103.1 b1665
  have b1667 : edgeBlock 13 19 8 1024 := by decide +kernel
  have b1668 : edgeBlock 13 19 8 1280 := by decide +kernel
  have b1669 : edgeBlock 13 19 9 1024 := joinBlocks b1667 b1668
  have b1670 : edgeBlock 13 19 9 1536 := by decide +kernel
  have b1671 : edgeBlock 13 19 10 1024 := joinBlocks b1669 b1670
  have b1672 : edgeBlock 13 19 11 0 := joinBlocks b1666 b1671
  have b1673 : edgeBlock 13 19 10 2048 := by decide +kernel
  have b1674 : edgeBlock 13 19 10 3072 := by decide +kernel
  have b1675 : edgeBlock 13 19 11 2048 := joinBlocks b1673 b1674
  have b1676 : edgeBlock 13 19 12 0 := joinBlocks b1672 b1675
  have b1677 : edgeBlock 13 19 11 4096 := by decide +kernel
  have b1678 : edgeBlock 13 19 11 6144 := by decide +kernel
  have b1679 : edgeBlock 13 19 12 4096 := joinBlocks b1677 b1678
  exact ⟨b1676, b1679⟩

set_option maxHeartbeats 0 in
private theorem grp105 : seedBlock 1 0 ∧ seedBlock 1 2 := by
  have b1680 : edgeBlock 13 19 13 0 := joinBlocks grp104.1 grp104.2
  have b1681 : edgeBlock 13 19 12 8192 := by decide +kernel
  have b1682 : edgeBlock 13 19 12 12288 := by decide +kernel
  have b1683 : edgeBlock 13 19 13 8192 := joinBlocks b1681 b1682
  have b1684 : edgeBlock 13 19 14 0 := joinBlocks b1680 b1683
  have b1685 : edgeBlock 13 19 12 16384 := by decide +kernel
  have b1686 : edgeBlock 13 19 12 20480 := by decide +kernel
  have b1687 : edgeBlock 13 19 13 16384 := joinBlocks b1685 b1686
  have b1688 : edgeBlock 13 19 13 24576 := by decide +kernel
  have b1689 : edgeBlock 13 19 14 16384 := joinBlocks b1687 b1688
  have b1690 : edgeBlock 13 19 15 0 := joinBlocks b1684 b1689
  have b1691 : passed 14 19 := fromEdges (by decide +kernel) b1690
  have b1692 : seedBlock 0 0 := seedFromChild b1691
  have b1693 : seedBlock 0 1 := by decide +kernel
  have b1694 : seedBlock 1 0 := joinBlocks b1692 b1693
  have b1695 : seedBlock 1 2 := by decide +kernel
  exact ⟨b1694, b1695⟩

set_option maxHeartbeats 0 in
private theorem grp106 : seedBlock 4 0 ∧ seedBlock 2 16 ∧ edgeBlock 12 457 2 0 ∧ edgeBlock 12 457 1 4 ∧ edgeBlock 12 457 0 6 ∧ edgeBlock 12 457 0 7 := by
  have b1696 : seedBlock 2 0 := joinBlocks grp105.1 grp105.2
  have b1697 : seedBlock 2 4 := by decide +kernel
  have b1698 : seedBlock 3 0 := joinBlocks b1696 b1697
  have b1699 : seedBlock 3 8 := by decide +kernel
  have b1700 : seedBlock 4 0 := joinBlocks b1698 b1699
  have b1701 : seedBlock 2 16 := by decide +kernel
  have b1702 : edgeBlock 12 457 2 0 := by decide +kernel
  have b1703 : edgeBlock 12 457 1 4 := by decide +kernel
  have b1704 : edgeBlock 11 4943 9 0 := by decide +kernel
  have b1705 : edgeBlock 11 4943 9 512 := by decide +kernel
  have b1706 : edgeBlock 11 4943 10 0 := joinBlocks b1704 b1705
  have b1707 : edgeBlock 11 4943 10 1024 := by decide +kernel
  have b1708 : edgeBlock 11 4943 11 0 := joinBlocks b1706 b1707
  have b1709 : passed 12 4943 := fromEdges (by decide +kernel) b1708
  have b1710 : edgeBlock 12 457 0 6 := fromChild (p := 4943) (by decide +kernel) b1709
  have b1711 : edgeBlock 12 457 0 7 := by decide +kernel
  exact ⟨b1700, b1701, b1702, b1703, b1710, b1711⟩

set_option maxHeartbeats 0 in
private theorem grp107 : edgeBlock 12 457 9 0 ∧ edgeBlock 12 457 9 512 := by
  have b1712 : edgeBlock 12 457 1 6 := joinBlocks grp106.2.2.2.2.1 grp106.2.2.2.2.2
  have b1713 : edgeBlock 12 457 2 4 := joinBlocks grp106.2.2.2.1 b1712
  have b1714 : edgeBlock 12 457 3 0 := joinBlocks grp106.2.2.1 b1713
  have b1715 : edgeBlock 12 457 3 8 := by decide +kernel
  have b1716 : edgeBlock 12 457 4 0 := joinBlocks b1714 b1715
  have b1717 : edgeBlock 12 457 4 16 := by decide +kernel
  have b1718 : edgeBlock 12 457 5 0 := joinBlocks b1716 b1717
  have b1719 : edgeBlock 12 457 5 32 := by decide +kernel
  have b1720 : edgeBlock 12 457 6 0 := joinBlocks b1718 b1719
  have b1721 : edgeBlock 12 457 6 64 := by decide +kernel
  have b1722 : edgeBlock 12 457 7 0 := joinBlocks b1720 b1721
  have b1723 : edgeBlock 12 457 7 128 := by decide +kernel
  have b1724 : edgeBlock 12 457 8 0 := joinBlocks b1722 b1723
  have b1725 : edgeBlock 12 457 8 256 := by decide +kernel
  have b1726 : edgeBlock 12 457 9 0 := joinBlocks b1724 b1725
  have b1727 : edgeBlock 12 457 9 512 := by decide +kernel
  exact ⟨b1726, b1727⟩

set_option maxHeartbeats 0 in
private theorem grp108 : edgeBlock 13 59 2 0 ∧ edgeBlock 12 1021 0 0 ∧ edgeBlock 11 6907 3 0 ∧ edgeBlock 11 6907 3 8 := by
  have b1728 : edgeBlock 12 457 10 0 := joinBlocks grp107.1 grp107.2
  have b1729 : edgeBlock 12 457 10 1024 := by decide +kernel
  have b1730 : edgeBlock 12 457 11 0 := joinBlocks b1728 b1729
  have b1731 : edgeBlock 12 457 11 2048 := by decide +kernel
  have b1732 : edgeBlock 12 457 12 0 := joinBlocks b1730 b1731
  have b1733 : edgeBlock 12 457 12 4096 := by decide +kernel
  have b1734 : edgeBlock 12 457 13 0 := joinBlocks b1732 b1733
  have b1735 : passed 13 457 := fromEdges (by decide +kernel) b1734
  have b1736 : edgeBlock 13 59 0 0 := fromChild (p := 457) (by decide +kernel) b1735
  have b1737 : edgeBlock 13 59 0 1 := by decide +kernel
  have b1738 : edgeBlock 13 59 1 0 := joinBlocks b1736 b1737
  have b1739 : edgeBlock 13 59 1 2 := by decide +kernel
  have b1740 : edgeBlock 13 59 2 0 := joinBlocks b1738 b1739
  have b1741 : edgeBlock 12 1021 0 0 := by decide +kernel
  have b1742 : edgeBlock 11 6907 3 0 := by decide +kernel
  have b1743 : edgeBlock 11 6907 3 8 := by decide +kernel
  exact ⟨b1740, b1741, b1742, b1743⟩

set_option maxHeartbeats 0 in
private theorem grp109 : passed 12 6907 := by
  have b1744 : edgeBlock 11 6907 4 0 := joinBlocks grp108.2.2.1 grp108.2.2.2
  have b1745 : edgeBlock 11 6907 4 16 := by decide +kernel
  have b1746 : edgeBlock 11 6907 5 0 := joinBlocks b1744 b1745
  have b1747 : edgeBlock 11 6907 5 32 := by decide +kernel
  have b1748 : edgeBlock 11 6907 6 0 := joinBlocks b1746 b1747
  have b1749 : edgeBlock 11 6907 6 64 := by decide +kernel
  have b1750 : edgeBlock 11 6907 7 0 := joinBlocks b1748 b1749
  have b1751 : edgeBlock 11 6907 7 128 := by decide +kernel
  have b1752 : edgeBlock 11 6907 8 0 := joinBlocks b1750 b1751
  have b1753 : edgeBlock 11 6907 8 256 := by decide +kernel
  have b1754 : edgeBlock 11 6907 9 0 := joinBlocks b1752 b1753
  have b1755 : edgeBlock 11 6907 9 512 := by decide +kernel
  have b1756 : edgeBlock 11 6907 10 0 := joinBlocks b1754 b1755
  have b1757 : edgeBlock 11 6907 10 1024 := by decide +kernel
  have b1758 : edgeBlock 11 6907 11 0 := joinBlocks b1756 b1757
  have b1759 : passed 12 6907 := fromEdges (by decide +kernel) b1758
  exact b1759

set_option maxHeartbeats 0 in
private theorem grp110 : edgeBlock 12 1021 8 0 := by
  have b1760 : edgeBlock 12 1021 0 1 := fromChild (p := 6907) (by decide +kernel) grp109
  have b1761 : edgeBlock 12 1021 1 0 := joinBlocks grp108.2.1 b1760
  have b1762 : edgeBlock 12 1021 1 2 := by decide +kernel
  have b1763 : edgeBlock 12 1021 2 0 := joinBlocks b1761 b1762
  have b1764 : edgeBlock 12 1021 2 4 := by decide +kernel
  have b1765 : edgeBlock 12 1021 3 0 := joinBlocks b1763 b1764
  have b1766 : edgeBlock 12 1021 3 8 := by decide +kernel
  have b1767 : edgeBlock 12 1021 4 0 := joinBlocks b1765 b1766
  have b1768 : edgeBlock 12 1021 4 16 := by decide +kernel
  have b1769 : edgeBlock 12 1021 5 0 := joinBlocks b1767 b1768
  have b1770 : edgeBlock 12 1021 5 32 := by decide +kernel
  have b1771 : edgeBlock 12 1021 6 0 := joinBlocks b1769 b1770
  have b1772 : edgeBlock 12 1021 6 64 := by decide +kernel
  have b1773 : edgeBlock 12 1021 7 0 := joinBlocks b1771 b1772
  have b1774 : edgeBlock 12 1021 7 128 := by decide +kernel
  have b1775 : edgeBlock 12 1021 8 0 := joinBlocks b1773 b1774
  exact b1775

set_option maxHeartbeats 0 in
private theorem grp111 : edgeBlock 13 59 1 4 ∧ edgeBlock 12 863 6 0 ∧ edgeBlock 12 863 6 64 := by
  have b1776 : edgeBlock 12 1021 8 256 := by decide +kernel
  have b1777 : edgeBlock 12 1021 9 0 := joinBlocks grp110 b1776
  have b1778 : edgeBlock 12 1021 9 512 := by decide +kernel
  have b1779 : edgeBlock 12 1021 10 0 := joinBlocks b1777 b1778
  have b1780 : edgeBlock 12 1021 10 1024 := by decide +kernel
  have b1781 : edgeBlock 12 1021 11 0 := joinBlocks b1779 b1780
  have b1782 : edgeBlock 12 1021 11 2048 := by decide +kernel
  have b1783 : edgeBlock 12 1021 12 0 := joinBlocks b1781 b1782
  have b1784 : passed 13 1021 := fromEdges (by decide +kernel) b1783
  have b1785 : edgeBlock 13 59 0 4 := fromChild (p := 1021) (by decide +kernel) b1784
  have b1786 : edgeBlock 13 59 0 5 := by decide +kernel
  have b1787 : edgeBlock 13 59 1 4 := joinBlocks b1785 b1786
  have b1788 : edgeBlock 12 863 5 0 := by decide +kernel
  have b1789 : edgeBlock 12 863 5 32 := by decide +kernel
  have b1790 : edgeBlock 12 863 6 0 := joinBlocks b1788 b1789
  have b1791 : edgeBlock 12 863 6 64 := by decide +kernel
  exact ⟨b1787, b1790, b1791⟩

set_option maxHeartbeats 0 in
private theorem grp112 : edgeBlock 13 59 2 4 := by
  have b1792 : edgeBlock 12 863 7 0 := joinBlocks grp111.2.1 grp111.2.2
  have b1793 : edgeBlock 12 863 7 128 := by decide +kernel
  have b1794 : edgeBlock 12 863 8 0 := joinBlocks b1792 b1793
  have b1795 : edgeBlock 12 863 8 256 := by decide +kernel
  have b1796 : edgeBlock 12 863 9 0 := joinBlocks b1794 b1795
  have b1797 : edgeBlock 12 863 9 512 := by decide +kernel
  have b1798 : edgeBlock 12 863 10 0 := joinBlocks b1796 b1797
  have b1799 : edgeBlock 12 863 10 1024 := by decide +kernel
  have b1800 : edgeBlock 12 863 11 0 := joinBlocks b1798 b1799
  have b1801 : edgeBlock 12 863 11 2048 := by decide +kernel
  have b1802 : edgeBlock 12 863 12 0 := joinBlocks b1800 b1801
  have b1803 : passed 13 863 := fromEdges (by decide +kernel) b1802
  have b1804 : edgeBlock 13 59 0 6 := fromChild (p := 863) (by decide +kernel) b1803
  have b1805 : edgeBlock 13 59 0 7 := by decide +kernel
  have b1806 : edgeBlock 13 59 1 6 := joinBlocks b1804 b1805
  have b1807 : edgeBlock 13 59 2 4 := joinBlocks grp111.1 b1806
  exact b1807

set_option maxHeartbeats 0 in
private theorem grp113 : edgeBlock 13 59 3 0 ∧ edgeBlock 13 59 2 8 ∧ edgeBlock 13 59 0 12 ∧ edgeBlock 12 1319 11 0 := by
  have b1808 : edgeBlock 13 59 3 0 := joinBlocks grp108.1 grp112
  have b1809 : edgeBlock 13 59 0 8 := by decide +kernel
  have b1810 : edgeBlock 12 1429 10 0 := by decide +kernel
  have b1811 : edgeBlock 12 1429 10 1024 := by decide +kernel
  have b1812 : edgeBlock 12 1429 11 0 := joinBlocks b1810 b1811
  have b1813 : passed 13 1429 := fromEdges (by decide +kernel) b1812
  have b1814 : edgeBlock 13 59 0 9 := fromChild (p := 1429) (by decide +kernel) b1813
  have b1815 : edgeBlock 13 59 1 8 := joinBlocks b1809 b1814
  have b1816 : edgeBlock 13 59 1 10 := by decide +kernel
  have b1817 : edgeBlock 13 59 2 8 := joinBlocks b1815 b1816
  have b1818 : edgeBlock 13 59 0 12 := by decide +kernel
  have b1819 : edgeBlock 12 1319 9 0 := by decide +kernel
  have b1820 : edgeBlock 12 1319 9 512 := by decide +kernel
  have b1821 : edgeBlock 12 1319 10 0 := joinBlocks b1819 b1820
  have b1822 : edgeBlock 12 1319 10 1024 := by decide +kernel
  have b1823 : edgeBlock 12 1319 11 0 := joinBlocks b1821 b1822
  exact ⟨b1808, b1817, b1818, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp114 : edgeBlock 13 59 4 0 ∧ edgeBlock 13 59 3 16 ∧ edgeBlock 13 59 2 24 ∧ edgeBlock 13 59 1 28 ∧ edgeBlock 13 59 0 30 ∧ edgeBlock 12 2287 1 0 := by
  have b1824 : passed 13 1319 := fromEdges (by decide +kernel) grp113.2.2.2
  have b1825 : edgeBlock 13 59 0 13 := fromChild (p := 1319) (by decide +kernel) b1824
  have b1826 : edgeBlock 13 59 1 12 := joinBlocks grp113.2.2.1 b1825
  have b1827 : edgeBlock 13 59 1 14 := by decide +kernel
  have b1828 : edgeBlock 13 59 2 12 := joinBlocks b1826 b1827
  have b1829 : edgeBlock 13 59 3 8 := joinBlocks grp113.2.1 b1828
  have b1830 : edgeBlock 13 59 4 0 := joinBlocks grp113.1 b1829
  have b1831 : edgeBlock 13 59 2 16 := by decide +kernel
  have b1832 : edgeBlock 13 59 1 20 := by decide +kernel
  have b1833 : edgeBlock 13 59 1 22 := by decide +kernel
  have b1834 : edgeBlock 13 59 2 20 := joinBlocks b1832 b1833
  have b1835 : edgeBlock 13 59 3 16 := joinBlocks b1831 b1834
  have b1836 : edgeBlock 13 59 2 24 := by decide +kernel
  have b1837 : edgeBlock 13 59 1 28 := by decide +kernel
  have b1838 : edgeBlock 13 59 0 30 := by decide +kernel
  have b1839 : edgeBlock 12 2287 1 0 := by decide +kernel
  exact ⟨b1830, b1835, b1836, b1837, b1838, b1839⟩

set_option maxHeartbeats 0 in
private theorem grp115 : edgeBlock 12 2287 9 0 := by
  have b1840 : edgeBlock 12 2287 1 2 := by decide +kernel
  have b1841 : edgeBlock 12 2287 2 0 := joinBlocks grp114.2.2.2.2.2 b1840
  have b1842 : edgeBlock 12 2287 2 4 := by decide +kernel
  have b1843 : edgeBlock 12 2287 3 0 := joinBlocks b1841 b1842
  have b1844 : edgeBlock 12 2287 3 8 := by decide +kernel
  have b1845 : edgeBlock 12 2287 4 0 := joinBlocks b1843 b1844
  have b1846 : edgeBlock 12 2287 4 16 := by decide +kernel
  have b1847 : edgeBlock 12 2287 5 0 := joinBlocks b1845 b1846
  have b1848 : edgeBlock 12 2287 5 32 := by decide +kernel
  have b1849 : edgeBlock 12 2287 6 0 := joinBlocks b1847 b1848
  have b1850 : edgeBlock 12 2287 6 64 := by decide +kernel
  have b1851 : edgeBlock 12 2287 7 0 := joinBlocks b1849 b1850
  have b1852 : edgeBlock 12 2287 7 128 := by decide +kernel
  have b1853 : edgeBlock 12 2287 8 0 := joinBlocks b1851 b1852
  have b1854 : edgeBlock 12 2287 8 256 := by decide +kernel
  have b1855 : edgeBlock 12 2287 9 0 := joinBlocks b1853 b1854
  exact b1855

set_option maxHeartbeats 0 in
private theorem grp116 : edgeBlock 13 59 8 0 ∧ edgeBlock 13 59 8 256 := by
  have b1856 : edgeBlock 12 2287 9 512 := by decide +kernel
  have b1857 : edgeBlock 12 2287 10 0 := joinBlocks grp115 b1856
  have b1858 : passed 13 2287 := fromEdges (by decide +kernel) b1857
  have b1859 : edgeBlock 13 59 0 31 := fromChild (p := 2287) (by decide +kernel) b1858
  have b1860 : edgeBlock 13 59 1 30 := joinBlocks grp114.2.2.2.2.1 b1859
  have b1861 : edgeBlock 13 59 2 28 := joinBlocks grp114.2.2.2.1 b1860
  have b1862 : edgeBlock 13 59 3 24 := joinBlocks grp114.2.2.1 b1861
  have b1863 : edgeBlock 13 59 4 16 := joinBlocks grp114.2.1 b1862
  have b1864 : edgeBlock 13 59 5 0 := joinBlocks grp114.1 b1863
  have b1865 : edgeBlock 13 59 5 32 := by decide +kernel
  have b1866 : edgeBlock 13 59 6 0 := joinBlocks b1864 b1865
  have b1867 : edgeBlock 13 59 6 64 := by decide +kernel
  have b1868 : edgeBlock 13 59 7 0 := joinBlocks b1866 b1867
  have b1869 : edgeBlock 13 59 7 128 := by decide +kernel
  have b1870 : edgeBlock 13 59 8 0 := joinBlocks b1868 b1869
  have b1871 : edgeBlock 13 59 8 256 := by decide +kernel
  exact ⟨b1870, b1871⟩

set_option maxHeartbeats 0 in
private theorem grp117 : seedBlock 1 20 ∧ seedBlock 1 22 := by
  have b1872 : edgeBlock 13 59 9 0 := joinBlocks grp116.1 grp116.2
  have b1873 : edgeBlock 13 59 9 512 := by decide +kernel
  have b1874 : edgeBlock 13 59 10 0 := joinBlocks b1872 b1873
  have b1875 : edgeBlock 13 59 10 1024 := by decide +kernel
  have b1876 : edgeBlock 13 59 11 0 := joinBlocks b1874 b1875
  have b1877 : edgeBlock 13 59 11 2048 := by decide +kernel
  have b1878 : edgeBlock 13 59 12 0 := joinBlocks b1876 b1877
  have b1879 : edgeBlock 13 59 12 4096 := by decide +kernel
  have b1880 : edgeBlock 13 59 13 0 := joinBlocks b1878 b1879
  have b1881 : edgeBlock 13 59 13 8192 := by decide +kernel
  have b1882 : edgeBlock 13 59 14 0 := joinBlocks b1880 b1881
  have b1883 : passed 14 59 := fromEdges (by decide +kernel) b1882
  have b1884 : seedBlock 0 20 := seedFromChild b1883
  have b1885 : seedBlock 0 21 := by decide +kernel
  have b1886 : seedBlock 1 20 := joinBlocks b1884 b1885
  have b1887 : seedBlock 1 22 := by decide +kernel
  exact ⟨b1886, b1887⟩

set_option maxHeartbeats 0 in
private theorem grp118 : seedBlock 3 16 ∧ seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 12 419 0 0 ∧ edgeBlock 10 8539 1 0 ∧ edgeBlock 10 8539 0 2 ∧ edgeBlock 9 77549 2 0 ∧ edgeBlock 9 77549 1 4 ∧ edgeBlock 9 77549 1 6 := by
  have b1888 : seedBlock 2 20 := joinBlocks grp117.1 grp117.2
  have b1889 : seedBlock 3 16 := joinBlocks grp106.2.1 b1888
  have b1890 : seedBlock 2 24 := by decide +kernel
  have b1891 : seedBlock 1 28 := by decide +kernel
  have b1892 : edgeBlock 12 419 0 0 := by decide +kernel
  have b1893 : edgeBlock 10 8539 1 0 := by decide +kernel
  have b1894 : edgeBlock 10 8539 0 2 := by decide +kernel
  have b1895 : edgeBlock 9 77549 2 0 := by decide +kernel
  have b1896 : edgeBlock 8 590959 9 0 := by decide +kernel
  have b1897 : edgeBlock 8 590959 9 512 := by decide +kernel
  have b1898 : edgeBlock 8 590959 10 0 := joinBlocks b1896 b1897
  have b1899 : passed 9 590959 := fromEdges (by decide +kernel) b1898
  have b1900 : edgeBlock 9 77549 0 4 := fromChild (p := 590959) (by decide +kernel) b1899
  have b1901 : edgeBlock 9 77549 0 5 := by decide +kernel
  have b1902 : edgeBlock 9 77549 1 4 := joinBlocks b1900 b1901
  have b1903 : edgeBlock 9 77549 1 6 := by decide +kernel
  exact ⟨b1889, b1890, b1891, b1892, b1893, b1894, b1895, b1902, b1903⟩

set_option maxHeartbeats 0 in
private theorem grp119 : edgeBlock 9 77549 10 0 := by
  have b1904 : edgeBlock 9 77549 2 4 := joinBlocks grp118.2.2.2.2.2.2.2.1 grp118.2.2.2.2.2.2.2.2
  have b1905 : edgeBlock 9 77549 3 0 := joinBlocks grp118.2.2.2.2.2.2.1 b1904
  have b1906 : edgeBlock 9 77549 3 8 := by decide +kernel
  have b1907 : edgeBlock 9 77549 4 0 := joinBlocks b1905 b1906
  have b1908 : edgeBlock 9 77549 4 16 := by decide +kernel
  have b1909 : edgeBlock 9 77549 5 0 := joinBlocks b1907 b1908
  have b1910 : edgeBlock 9 77549 5 32 := by decide +kernel
  have b1911 : edgeBlock 9 77549 6 0 := joinBlocks b1909 b1910
  have b1912 : edgeBlock 9 77549 6 64 := by decide +kernel
  have b1913 : edgeBlock 9 77549 7 0 := joinBlocks b1911 b1912
  have b1914 : edgeBlock 9 77549 7 128 := by decide +kernel
  have b1915 : edgeBlock 9 77549 8 0 := joinBlocks b1913 b1914
  have b1916 : edgeBlock 9 77549 8 256 := by decide +kernel
  have b1917 : edgeBlock 9 77549 9 0 := joinBlocks b1915 b1916
  have b1918 : edgeBlock 9 77549 9 512 := by decide +kernel
  have b1919 : edgeBlock 9 77549 10 0 := joinBlocks b1917 b1918
  exact b1919

set_option maxHeartbeats 0 in
private theorem grp120 : edgeBlock 10 8539 7 0 := by
  have b1920 : edgeBlock 9 77549 10 1024 := by decide +kernel
  have b1921 : edgeBlock 9 77549 11 0 := joinBlocks grp119 b1920
  have b1922 : passed 10 77549 := fromEdges (by decide +kernel) b1921
  have b1923 : edgeBlock 10 8539 0 3 := fromChild (p := 77549) (by decide +kernel) b1922
  have b1924 : edgeBlock 10 8539 1 2 := joinBlocks grp118.2.2.2.2.2.1 b1923
  have b1925 : edgeBlock 10 8539 2 0 := joinBlocks grp118.2.2.2.2.1 b1924
  have b1926 : edgeBlock 10 8539 2 4 := by decide +kernel
  have b1927 : edgeBlock 10 8539 3 0 := joinBlocks b1925 b1926
  have b1928 : edgeBlock 10 8539 3 8 := by decide +kernel
  have b1929 : edgeBlock 10 8539 4 0 := joinBlocks b1927 b1928
  have b1930 : edgeBlock 10 8539 4 16 := by decide +kernel
  have b1931 : edgeBlock 10 8539 5 0 := joinBlocks b1929 b1930
  have b1932 : edgeBlock 10 8539 5 32 := by decide +kernel
  have b1933 : edgeBlock 10 8539 6 0 := joinBlocks b1931 b1932
  have b1934 : edgeBlock 10 8539 6 64 := by decide +kernel
  have b1935 : edgeBlock 10 8539 7 0 := joinBlocks b1933 b1934
  exact b1935

set_option maxHeartbeats 0 in
private theorem grp121 : edgeBlock 11 2797 1 0 ∧ edgeBlock 11 2797 0 2 ∧ edgeBlock 10 31247 7 0 := by
  have b1936 : edgeBlock 10 8539 7 128 := by decide +kernel
  have b1937 : edgeBlock 10 8539 8 0 := joinBlocks grp120 b1936
  have b1938 : edgeBlock 10 8539 8 256 := by decide +kernel
  have b1939 : edgeBlock 10 8539 9 0 := joinBlocks b1937 b1938
  have b1940 : edgeBlock 10 8539 9 512 := by decide +kernel
  have b1941 : edgeBlock 10 8539 10 0 := joinBlocks b1939 b1940
  have b1942 : edgeBlock 10 8539 10 1024 := by decide +kernel
  have b1943 : edgeBlock 10 8539 11 0 := joinBlocks b1941 b1942
  have b1944 : edgeBlock 10 8539 11 2048 := by decide +kernel
  have b1945 : edgeBlock 10 8539 12 0 := joinBlocks b1943 b1944
  have b1946 : passed 11 8539 := fromEdges (by decide +kernel) b1945
  have b1947 : edgeBlock 11 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b1946
  have b1948 : edgeBlock 11 2797 0 1 := by decide +kernel
  have b1949 : edgeBlock 11 2797 1 0 := joinBlocks b1947 b1948
  have b1950 : edgeBlock 11 2797 0 2 := by decide +kernel
  have b1951 : edgeBlock 10 31247 7 0 := by decide +kernel
  exact ⟨b1949, b1950, b1951⟩

set_option maxHeartbeats 0 in
private theorem grp122 : edgeBlock 11 2797 4 0 := by
  have b1952 : edgeBlock 10 31247 7 128 := by decide +kernel
  have b1953 : edgeBlock 10 31247 8 0 := joinBlocks grp121.2.2 b1952
  have b1954 : edgeBlock 10 31247 8 256 := by decide +kernel
  have b1955 : edgeBlock 10 31247 9 0 := joinBlocks b1953 b1954
  have b1956 : edgeBlock 10 31247 9 512 := by decide +kernel
  have b1957 : edgeBlock 10 31247 10 0 := joinBlocks b1955 b1956
  have b1958 : edgeBlock 10 31247 10 1024 := by decide +kernel
  have b1959 : edgeBlock 10 31247 11 0 := joinBlocks b1957 b1958
  have b1960 : passed 11 31247 := fromEdges (by decide +kernel) b1959
  have b1961 : edgeBlock 11 2797 0 3 := fromChild (p := 31247) (by decide +kernel) b1960
  have b1962 : edgeBlock 11 2797 1 2 := joinBlocks grp121.2.1 b1961
  have b1963 : edgeBlock 11 2797 2 0 := joinBlocks grp121.1 b1962
  have b1964 : edgeBlock 11 2797 2 4 := by decide +kernel
  have b1965 : edgeBlock 11 2797 3 0 := joinBlocks b1963 b1964
  have b1966 : edgeBlock 11 2797 3 8 := by decide +kernel
  have b1967 : edgeBlock 11 2797 4 0 := joinBlocks b1965 b1966
  exact b1967

set_option maxHeartbeats 0 in
private theorem grp123 : edgeBlock 11 2797 12 0 := by
  have b1968 : edgeBlock 11 2797 4 16 := by decide +kernel
  have b1969 : edgeBlock 11 2797 5 0 := joinBlocks grp122 b1968
  have b1970 : edgeBlock 11 2797 5 32 := by decide +kernel
  have b1971 : edgeBlock 11 2797 6 0 := joinBlocks b1969 b1970
  have b1972 : edgeBlock 11 2797 6 64 := by decide +kernel
  have b1973 : edgeBlock 11 2797 7 0 := joinBlocks b1971 b1972
  have b1974 : edgeBlock 11 2797 7 128 := by decide +kernel
  have b1975 : edgeBlock 11 2797 8 0 := joinBlocks b1973 b1974
  have b1976 : edgeBlock 11 2797 8 256 := by decide +kernel
  have b1977 : edgeBlock 11 2797 9 0 := joinBlocks b1975 b1976
  have b1978 : edgeBlock 11 2797 9 512 := by decide +kernel
  have b1979 : edgeBlock 11 2797 10 0 := joinBlocks b1977 b1978
  have b1980 : edgeBlock 11 2797 10 1024 := by decide +kernel
  have b1981 : edgeBlock 11 2797 11 0 := joinBlocks b1979 b1980
  have b1982 : edgeBlock 11 2797 11 2048 := by decide +kernel
  have b1983 : edgeBlock 11 2797 12 0 := joinBlocks b1981 b1982
  exact b1983

set_option maxHeartbeats 0 in
private theorem grp124 : edgeBlock 12 419 2 0 ∧ edgeBlock 11 7253 6 0 := by
  have b1984 : passed 12 2797 := fromEdges (by decide +kernel) grp123
  have b1985 : edgeBlock 12 419 0 1 := fromChild (p := 2797) (by decide +kernel) b1984
  have b1986 : edgeBlock 12 419 1 0 := joinBlocks grp118.2.2.2.1 b1985
  have b1987 : edgeBlock 12 419 1 2 := by decide +kernel
  have b1988 : edgeBlock 12 419 2 0 := joinBlocks b1986 b1987
  have b1989 : edgeBlock 11 7253 1 0 := by decide +kernel
  have b1990 : edgeBlock 11 7253 1 2 := by decide +kernel
  have b1991 : edgeBlock 11 7253 2 0 := joinBlocks b1989 b1990
  have b1992 : edgeBlock 11 7253 2 4 := by decide +kernel
  have b1993 : edgeBlock 11 7253 3 0 := joinBlocks b1991 b1992
  have b1994 : edgeBlock 11 7253 3 8 := by decide +kernel
  have b1995 : edgeBlock 11 7253 4 0 := joinBlocks b1993 b1994
  have b1996 : edgeBlock 11 7253 4 16 := by decide +kernel
  have b1997 : edgeBlock 11 7253 5 0 := joinBlocks b1995 b1996
  have b1998 : edgeBlock 11 7253 5 32 := by decide +kernel
  have b1999 : edgeBlock 11 7253 6 0 := joinBlocks b1997 b1998
  exact ⟨b1988, b1999⟩

set_option maxHeartbeats 0 in
private theorem grp125 : edgeBlock 12 419 2 4 := by
  have b2000 : edgeBlock 11 7253 6 64 := by decide +kernel
  have b2001 : edgeBlock 11 7253 7 0 := joinBlocks grp124.2 b2000
  have b2002 : edgeBlock 11 7253 7 128 := by decide +kernel
  have b2003 : edgeBlock 11 7253 8 0 := joinBlocks b2001 b2002
  have b2004 : edgeBlock 11 7253 8 256 := by decide +kernel
  have b2005 : edgeBlock 11 7253 9 0 := joinBlocks b2003 b2004
  have b2006 : edgeBlock 11 7253 9 512 := by decide +kernel
  have b2007 : edgeBlock 11 7253 10 0 := joinBlocks b2005 b2006
  have b2008 : edgeBlock 11 7253 10 1024 := by decide +kernel
  have b2009 : edgeBlock 11 7253 11 0 := joinBlocks b2007 b2008
  have b2010 : passed 12 7253 := fromEdges (by decide +kernel) b2009
  have b2011 : edgeBlock 12 419 0 4 := fromChild (p := 7253) (by decide +kernel) b2010
  have b2012 : edgeBlock 12 419 0 5 := by decide +kernel
  have b2013 : edgeBlock 12 419 1 4 := joinBlocks b2011 b2012
  have b2014 : edgeBlock 12 419 1 6 := by decide +kernel
  have b2015 : edgeBlock 12 419 2 4 := joinBlocks b2013 b2014
  exact b2015

set_option maxHeartbeats 0 in
private theorem grp126 : edgeBlock 12 419 10 0 ∧ edgeBlock 12 419 10 1024 := by
  have b2016 : edgeBlock 12 419 3 0 := joinBlocks grp124.1 grp125
  have b2017 : edgeBlock 12 419 3 8 := by decide +kernel
  have b2018 : edgeBlock 12 419 4 0 := joinBlocks b2016 b2017
  have b2019 : edgeBlock 12 419 4 16 := by decide +kernel
  have b2020 : edgeBlock 12 419 5 0 := joinBlocks b2018 b2019
  have b2021 : edgeBlock 12 419 5 32 := by decide +kernel
  have b2022 : edgeBlock 12 419 6 0 := joinBlocks b2020 b2021
  have b2023 : edgeBlock 12 419 6 64 := by decide +kernel
  have b2024 : edgeBlock 12 419 7 0 := joinBlocks b2022 b2023
  have b2025 : edgeBlock 12 419 7 128 := by decide +kernel
  have b2026 : edgeBlock 12 419 8 0 := joinBlocks b2024 b2025
  have b2027 : edgeBlock 12 419 8 256 := by decide +kernel
  have b2028 : edgeBlock 12 419 9 0 := joinBlocks b2026 b2027
  have b2029 : edgeBlock 12 419 9 512 := by decide +kernel
  have b2030 : edgeBlock 12 419 10 0 := joinBlocks b2028 b2029
  have b2031 : edgeBlock 12 419 10 1024 := by decide +kernel
  exact ⟨b2030, b2031⟩

set_option maxHeartbeats 0 in
private theorem grp127 : edgeBlock 13 79 0 0 ∧ edgeBlock 12 593 2 0 ∧ edgeBlock 12 593 1 4 ∧ edgeBlock 12 593 1 6 := by
  have b2032 : edgeBlock 12 419 11 0 := joinBlocks grp126.1 grp126.2
  have b2033 : edgeBlock 12 419 11 2048 := by decide +kernel
  have b2034 : edgeBlock 12 419 12 0 := joinBlocks b2032 b2033
  have b2035 : edgeBlock 12 419 12 4096 := by decide +kernel
  have b2036 : edgeBlock 12 419 13 0 := joinBlocks b2034 b2035
  have b2037 : passed 13 419 := fromEdges (by decide +kernel) b2036
  have b2038 : edgeBlock 13 79 0 0 := fromChild (p := 419) (by decide +kernel) b2037
  have b2039 : edgeBlock 12 593 2 0 := by decide +kernel
  have b2040 : edgeBlock 11 5903 10 0 := by decide +kernel
  have b2041 : edgeBlock 11 5903 10 1024 := by decide +kernel
  have b2042 : edgeBlock 11 5903 11 0 := joinBlocks b2040 b2041
  have b2043 : passed 12 5903 := fromEdges (by decide +kernel) b2042
  have b2044 : edgeBlock 12 593 0 4 := fromChild (p := 5903) (by decide +kernel) b2043
  have b2045 : edgeBlock 12 593 0 5 := by decide +kernel
  have b2046 : edgeBlock 12 593 1 4 := joinBlocks b2044 b2045
  have b2047 : edgeBlock 12 593 1 6 := by decide +kernel
  exact ⟨b2038, b2039, b2046, b2047⟩

set_option maxHeartbeats 0 in
private theorem grp128 : edgeBlock 12 593 10 0 := by
  have b2048 : edgeBlock 12 593 2 4 := joinBlocks grp127.2.2.1 grp127.2.2.2
  have b2049 : edgeBlock 12 593 3 0 := joinBlocks grp127.2.1 b2048
  have b2050 : edgeBlock 12 593 3 8 := by decide +kernel
  have b2051 : edgeBlock 12 593 4 0 := joinBlocks b2049 b2050
  have b2052 : edgeBlock 12 593 4 16 := by decide +kernel
  have b2053 : edgeBlock 12 593 5 0 := joinBlocks b2051 b2052
  have b2054 : edgeBlock 12 593 5 32 := by decide +kernel
  have b2055 : edgeBlock 12 593 6 0 := joinBlocks b2053 b2054
  have b2056 : edgeBlock 12 593 6 64 := by decide +kernel
  have b2057 : edgeBlock 12 593 7 0 := joinBlocks b2055 b2056
  have b2058 : edgeBlock 12 593 7 128 := by decide +kernel
  have b2059 : edgeBlock 12 593 8 0 := joinBlocks b2057 b2058
  have b2060 : edgeBlock 12 593 8 256 := by decide +kernel
  have b2061 : edgeBlock 12 593 9 0 := joinBlocks b2059 b2060
  have b2062 : edgeBlock 12 593 9 512 := by decide +kernel
  have b2063 : edgeBlock 12 593 10 0 := joinBlocks b2061 b2062
  exact b2063

set_option maxHeartbeats 0 in
private theorem grp129 : edgeBlock 13 79 3 0 ∧ edgeBlock 13 79 0 8 ∧ edgeBlock 12 1223 4 0 ∧ edgeBlock 12 1223 4 16 := by
  have b2064 : edgeBlock 12 593 10 1024 := by decide +kernel
  have b2065 : edgeBlock 12 593 11 0 := joinBlocks grp128 b2064
  have b2066 : edgeBlock 12 593 11 2048 := by decide +kernel
  have b2067 : edgeBlock 12 593 12 0 := joinBlocks b2065 b2066
  have b2068 : passed 13 593 := fromEdges (by decide +kernel) b2067
  have b2069 : edgeBlock 13 79 0 1 := fromChild (p := 593) (by decide +kernel) b2068
  have b2070 : edgeBlock 13 79 1 0 := joinBlocks grp127.1 b2069
  have b2071 : edgeBlock 13 79 1 2 := by decide +kernel
  have b2072 : edgeBlock 13 79 2 0 := joinBlocks b2070 b2071
  have b2073 : edgeBlock 13 79 2 4 := by decide +kernel
  have b2074 : edgeBlock 13 79 3 0 := joinBlocks b2072 b2073
  have b2075 : edgeBlock 13 79 0 8 := by decide +kernel
  have b2076 : edgeBlock 12 1223 3 0 := by decide +kernel
  have b2077 : edgeBlock 12 1223 3 8 := by decide +kernel
  have b2078 : edgeBlock 12 1223 4 0 := joinBlocks b2076 b2077
  have b2079 : edgeBlock 12 1223 4 16 := by decide +kernel
  exact ⟨b2074, b2075, b2078, b2079⟩

set_option maxHeartbeats 0 in
private theorem grp130 : edgeBlock 13 79 1 8 := by
  have b2080 : edgeBlock 12 1223 5 0 := joinBlocks grp129.2.2.1 grp129.2.2.2
  have b2081 : edgeBlock 12 1223 5 32 := by decide +kernel
  have b2082 : edgeBlock 12 1223 6 0 := joinBlocks b2080 b2081
  have b2083 : edgeBlock 12 1223 6 64 := by decide +kernel
  have b2084 : edgeBlock 12 1223 7 0 := joinBlocks b2082 b2083
  have b2085 : edgeBlock 12 1223 7 128 := by decide +kernel
  have b2086 : edgeBlock 12 1223 8 0 := joinBlocks b2084 b2085
  have b2087 : edgeBlock 12 1223 8 256 := by decide +kernel
  have b2088 : edgeBlock 12 1223 9 0 := joinBlocks b2086 b2087
  have b2089 : edgeBlock 12 1223 9 512 := by decide +kernel
  have b2090 : edgeBlock 12 1223 10 0 := joinBlocks b2088 b2089
  have b2091 : edgeBlock 12 1223 10 1024 := by decide +kernel
  have b2092 : edgeBlock 12 1223 11 0 := joinBlocks b2090 b2091
  have b2093 : passed 13 1223 := fromEdges (by decide +kernel) b2092
  have b2094 : edgeBlock 13 79 0 9 := fromChild (p := 1223) (by decide +kernel) b2093
  have b2095 : edgeBlock 13 79 1 8 := joinBlocks grp129.2.1 b2094
  exact b2095

set_option maxHeartbeats 0 in
private theorem grp131 : edgeBlock 13 79 7 0 ∧ edgeBlock 13 79 7 128 := by
  have b2096 : edgeBlock 13 79 1 10 := by decide +kernel
  have b2097 : edgeBlock 13 79 2 8 := joinBlocks grp130 b2096
  have b2098 : edgeBlock 13 79 2 12 := by decide +kernel
  have b2099 : edgeBlock 13 79 3 8 := joinBlocks b2097 b2098
  have b2100 : edgeBlock 13 79 4 0 := joinBlocks grp129.1 b2099
  have b2101 : edgeBlock 13 79 4 16 := by decide +kernel
  have b2102 : edgeBlock 13 79 5 0 := joinBlocks b2100 b2101
  have b2103 : edgeBlock 13 79 3 32 := by decide +kernel
  have b2104 : edgeBlock 13 79 3 40 := by decide +kernel
  have b2105 : edgeBlock 13 79 4 32 := joinBlocks b2103 b2104
  have b2106 : edgeBlock 13 79 4 48 := by decide +kernel
  have b2107 : edgeBlock 13 79 5 32 := joinBlocks b2105 b2106
  have b2108 : edgeBlock 13 79 6 0 := joinBlocks b2102 b2107
  have b2109 : edgeBlock 13 79 6 64 := by decide +kernel
  have b2110 : edgeBlock 13 79 7 0 := joinBlocks b2108 b2109
  have b2111 : edgeBlock 13 79 7 128 := by decide +kernel
  exact ⟨b2110, b2111⟩

set_option maxHeartbeats 0 in
private theorem grp132 : seedBlock 2 28 := by
  have b2112 : edgeBlock 13 79 8 0 := joinBlocks grp131.1 grp131.2
  have b2113 : edgeBlock 13 79 8 256 := by decide +kernel
  have b2114 : edgeBlock 13 79 9 0 := joinBlocks b2112 b2113
  have b2115 : edgeBlock 13 79 9 512 := by decide +kernel
  have b2116 : edgeBlock 13 79 10 0 := joinBlocks b2114 b2115
  have b2117 : edgeBlock 13 79 10 1024 := by decide +kernel
  have b2118 : edgeBlock 13 79 11 0 := joinBlocks b2116 b2117
  have b2119 : edgeBlock 13 79 11 2048 := by decide +kernel
  have b2120 : edgeBlock 13 79 12 0 := joinBlocks b2118 b2119
  have b2121 : edgeBlock 13 79 12 4096 := by decide +kernel
  have b2122 : edgeBlock 13 79 13 0 := joinBlocks b2120 b2121
  have b2123 : passed 14 79 := fromEdges (by decide +kernel) b2122
  have b2124 : seedBlock 0 30 := seedFromChild b2123
  have b2125 : seedBlock 0 31 := by decide +kernel
  have b2126 : seedBlock 1 30 := joinBlocks b2124 b2125
  have b2127 : seedBlock 2 28 := joinBlocks grp118.2.2.1 b2126
  exact b2127

set_option maxHeartbeats 0 in
private theorem grp133 : seedBlock 5 0 ∧ seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 10 12809 3 0 := by
  have b2128 : seedBlock 3 24 := joinBlocks grp118.2.1 grp132
  have b2129 : seedBlock 4 16 := joinBlocks grp118.1 b2128
  have b2130 : seedBlock 5 0 := joinBlocks grp106.1 b2129
  have b2131 : seedBlock 1 32 := by decide +kernel
  have b2132 : seedBlock 0 34 := by decide +kernel
  have b2133 : edgeBlock 10 12809 2 0 := by decide +kernel
  have b2134 : edgeBlock 10 12809 1 4 := by decide +kernel
  have b2135 : edgeBlock 9 156971 9 0 := by decide +kernel
  have b2136 : edgeBlock 9 156971 9 512 := by decide +kernel
  have b2137 : edgeBlock 9 156971 10 0 := joinBlocks b2135 b2136
  have b2138 : passed 10 156971 := fromEdges (by decide +kernel) b2137
  have b2139 : edgeBlock 10 12809 0 6 := fromChild (p := 156971) (by decide +kernel) b2138
  have b2140 : edgeBlock 10 12809 0 7 := by decide +kernel
  have b2141 : edgeBlock 10 12809 1 6 := joinBlocks b2139 b2140
  have b2142 : edgeBlock 10 12809 2 4 := joinBlocks b2134 b2141
  have b2143 : edgeBlock 10 12809 3 0 := joinBlocks b2133 b2142
  exact ⟨b2130, b2131, b2132, b2143⟩

set_option maxHeartbeats 0 in
private theorem grp134 : edgeBlock 10 12809 11 0 := by
  have b2144 : edgeBlock 10 12809 3 8 := by decide +kernel
  have b2145 : edgeBlock 10 12809 4 0 := joinBlocks grp133.2.2.2 b2144
  have b2146 : edgeBlock 10 12809 4 16 := by decide +kernel
  have b2147 : edgeBlock 10 12809 5 0 := joinBlocks b2145 b2146
  have b2148 : edgeBlock 10 12809 5 32 := by decide +kernel
  have b2149 : edgeBlock 10 12809 6 0 := joinBlocks b2147 b2148
  have b2150 : edgeBlock 10 12809 6 64 := by decide +kernel
  have b2151 : edgeBlock 10 12809 7 0 := joinBlocks b2149 b2150
  have b2152 : edgeBlock 10 12809 7 128 := by decide +kernel
  have b2153 : edgeBlock 10 12809 8 0 := joinBlocks b2151 b2152
  have b2154 : edgeBlock 10 12809 8 256 := by decide +kernel
  have b2155 : edgeBlock 10 12809 9 0 := joinBlocks b2153 b2154
  have b2156 : edgeBlock 10 12809 9 512 := by decide +kernel
  have b2157 : edgeBlock 10 12809 10 0 := joinBlocks b2155 b2156
  have b2158 : edgeBlock 10 12809 10 1024 := by decide +kernel
  have b2159 : edgeBlock 10 12809 11 0 := joinBlocks b2157 b2158
  exact b2159

set_option maxHeartbeats 0 in
private theorem grp135 : edgeBlock 11 1847 6 0 := by
  have b2160 : edgeBlock 10 12809 11 2048 := by decide +kernel
  have b2161 : edgeBlock 10 12809 12 0 := joinBlocks grp134 b2160
  have b2162 : passed 11 12809 := fromEdges (by decide +kernel) b2161
  have b2163 : edgeBlock 11 1847 0 0 := fromChild (p := 12809) (by decide +kernel) b2162
  have b2164 : edgeBlock 11 1847 0 1 := by decide +kernel
  have b2165 : edgeBlock 11 1847 1 0 := joinBlocks b2163 b2164
  have b2166 : edgeBlock 11 1847 1 2 := by decide +kernel
  have b2167 : edgeBlock 11 1847 2 0 := joinBlocks b2165 b2166
  have b2168 : edgeBlock 11 1847 2 4 := by decide +kernel
  have b2169 : edgeBlock 11 1847 3 0 := joinBlocks b2167 b2168
  have b2170 : edgeBlock 11 1847 3 8 := by decide +kernel
  have b2171 : edgeBlock 11 1847 4 0 := joinBlocks b2169 b2170
  have b2172 : edgeBlock 11 1847 4 16 := by decide +kernel
  have b2173 : edgeBlock 11 1847 5 0 := joinBlocks b2171 b2172
  have b2174 : edgeBlock 11 1847 5 32 := by decide +kernel
  have b2175 : edgeBlock 11 1847 6 0 := joinBlocks b2173 b2174
  exact b2175

set_option maxHeartbeats 0 in
private theorem grp136 : edgeBlock 12 379 0 0 := by
  have b2176 : edgeBlock 11 1847 6 64 := by decide +kernel
  have b2177 : edgeBlock 11 1847 7 0 := joinBlocks grp135 b2176
  have b2178 : edgeBlock 11 1847 7 128 := by decide +kernel
  have b2179 : edgeBlock 11 1847 8 0 := joinBlocks b2177 b2178
  have b2180 : edgeBlock 11 1847 8 256 := by decide +kernel
  have b2181 : edgeBlock 11 1847 9 0 := joinBlocks b2179 b2180
  have b2182 : edgeBlock 11 1847 9 512 := by decide +kernel
  have b2183 : edgeBlock 11 1847 10 0 := joinBlocks b2181 b2182
  have b2184 : edgeBlock 11 1847 10 1024 := by decide +kernel
  have b2185 : edgeBlock 11 1847 11 0 := joinBlocks b2183 b2184
  have b2186 : edgeBlock 11 1847 11 2048 := by decide +kernel
  have b2187 : edgeBlock 11 1847 12 0 := joinBlocks b2185 b2186
  have b2188 : edgeBlock 11 1847 12 4096 := by decide +kernel
  have b2189 : edgeBlock 11 1847 13 0 := joinBlocks b2187 b2188
  have b2190 : passed 12 1847 := fromEdges (by decide +kernel) b2189
  have b2191 : edgeBlock 12 379 0 0 := fromChild (p := 1847) (by decide +kernel) b2190
  exact b2191

set_option maxHeartbeats 0 in
private theorem grp137 : edgeBlock 12 379 2 0 := by
  have b2192 : edgeBlock 12 379 0 1 := by decide +kernel
  have b2193 : edgeBlock 12 379 1 0 := joinBlocks grp136 b2192
  have b2194 : edgeBlock 12 379 0 2 := by decide +kernel
  have b2195 : edgeBlock 11 4673 7 0 := by decide +kernel
  have b2196 : edgeBlock 11 4673 7 128 := by decide +kernel
  have b2197 : edgeBlock 11 4673 8 0 := joinBlocks b2195 b2196
  have b2198 : edgeBlock 11 4673 8 256 := by decide +kernel
  have b2199 : edgeBlock 11 4673 9 0 := joinBlocks b2197 b2198
  have b2200 : edgeBlock 11 4673 9 512 := by decide +kernel
  have b2201 : edgeBlock 11 4673 10 0 := joinBlocks b2199 b2200
  have b2202 : edgeBlock 11 4673 10 1024 := by decide +kernel
  have b2203 : edgeBlock 11 4673 11 0 := joinBlocks b2201 b2202
  have b2204 : passed 12 4673 := fromEdges (by decide +kernel) b2203
  have b2205 : edgeBlock 12 379 0 3 := fromChild (p := 4673) (by decide +kernel) b2204
  have b2206 : edgeBlock 12 379 1 2 := joinBlocks b2194 b2205
  have b2207 : edgeBlock 12 379 2 0 := joinBlocks b2193 b2206
  exact b2207

set_option maxHeartbeats 0 in
private theorem grp138 : edgeBlock 12 379 1 4 ∧ edgeBlock 12 379 0 6 ∧ edgeBlock 9 80239 1 0 ∧ edgeBlock 9 80239 0 2 ∧ edgeBlock 8 671467 4 0 ∧ edgeBlock 8 671467 4 16 := by
  have b2208 : edgeBlock 11 8089 8 0 := by decide +kernel
  have b2209 : edgeBlock 11 8089 8 256 := by decide +kernel
  have b2210 : edgeBlock 11 8089 9 0 := joinBlocks b2208 b2209
  have b2211 : edgeBlock 11 8089 9 512 := by decide +kernel
  have b2212 : edgeBlock 11 8089 10 0 := joinBlocks b2210 b2211
  have b2213 : edgeBlock 11 8089 10 1024 := by decide +kernel
  have b2214 : edgeBlock 11 8089 11 0 := joinBlocks b2212 b2213
  have b2215 : passed 12 8089 := fromEdges (by decide +kernel) b2214
  have b2216 : edgeBlock 12 379 0 4 := fromChild (p := 8089) (by decide +kernel) b2215
  have b2217 : edgeBlock 12 379 0 5 := by decide +kernel
  have b2218 : edgeBlock 12 379 1 4 := joinBlocks b2216 b2217
  have b2219 : edgeBlock 12 379 0 6 := by decide +kernel
  have b2220 : edgeBlock 9 80239 1 0 := by decide +kernel
  have b2221 : edgeBlock 9 80239 0 2 := by decide +kernel
  have b2222 : edgeBlock 8 671467 4 0 := by decide +kernel
  have b2223 : edgeBlock 8 671467 4 16 := by decide +kernel
  exact ⟨b2218, b2219, b2220, b2221, b2222, b2223⟩

set_option maxHeartbeats 0 in
private theorem grp139 : edgeBlock 9 80239 2 0 ∧ edgeBlock 9 80239 2 4 := by
  have b2224 : edgeBlock 8 671467 5 0 := joinBlocks grp138.2.2.2.2.1 grp138.2.2.2.2.2
  have b2225 : edgeBlock 8 671467 5 32 := by decide +kernel
  have b2226 : edgeBlock 8 671467 6 0 := joinBlocks b2224 b2225
  have b2227 : edgeBlock 8 671467 6 64 := by decide +kernel
  have b2228 : edgeBlock 8 671467 7 0 := joinBlocks b2226 b2227
  have b2229 : edgeBlock 8 671467 7 128 := by decide +kernel
  have b2230 : edgeBlock 8 671467 8 0 := joinBlocks b2228 b2229
  have b2231 : edgeBlock 8 671467 8 256 := by decide +kernel
  have b2232 : edgeBlock 8 671467 9 0 := joinBlocks b2230 b2231
  have b2233 : edgeBlock 8 671467 9 512 := by decide +kernel
  have b2234 : edgeBlock 8 671467 10 0 := joinBlocks b2232 b2233
  have b2235 : passed 9 671467 := fromEdges (by decide +kernel) b2234
  have b2236 : edgeBlock 9 80239 0 3 := fromChild (p := 671467) (by decide +kernel) b2235
  have b2237 : edgeBlock 9 80239 1 2 := joinBlocks grp138.2.2.2.1 b2236
  have b2238 : edgeBlock 9 80239 2 0 := joinBlocks grp138.2.2.1 b2237
  have b2239 : edgeBlock 9 80239 2 4 := by decide +kernel
  exact ⟨b2238, b2239⟩

set_option maxHeartbeats 0 in
private theorem grp140 : edgeBlock 9 80239 10 0 ∧ edgeBlock 9 80239 10 1024 := by
  have b2240 : edgeBlock 9 80239 3 0 := joinBlocks grp139.1 grp139.2
  have b2241 : edgeBlock 9 80239 3 8 := by decide +kernel
  have b2242 : edgeBlock 9 80239 4 0 := joinBlocks b2240 b2241
  have b2243 : edgeBlock 9 80239 4 16 := by decide +kernel
  have b2244 : edgeBlock 9 80239 5 0 := joinBlocks b2242 b2243
  have b2245 : edgeBlock 9 80239 5 32 := by decide +kernel
  have b2246 : edgeBlock 9 80239 6 0 := joinBlocks b2244 b2245
  have b2247 : edgeBlock 9 80239 6 64 := by decide +kernel
  have b2248 : edgeBlock 9 80239 7 0 := joinBlocks b2246 b2247
  have b2249 : edgeBlock 9 80239 7 128 := by decide +kernel
  have b2250 : edgeBlock 9 80239 8 0 := joinBlocks b2248 b2249
  have b2251 : edgeBlock 9 80239 8 256 := by decide +kernel
  have b2252 : edgeBlock 9 80239 9 0 := joinBlocks b2250 b2251
  have b2253 : edgeBlock 9 80239 9 512 := by decide +kernel
  have b2254 : edgeBlock 9 80239 10 0 := joinBlocks b2252 b2253
  have b2255 : edgeBlock 9 80239 10 1024 := by decide +kernel
  exact ⟨b2254, b2255⟩

set_option maxHeartbeats 0 in
private theorem grp141 : edgeBlock 10 25253 6 0 ∧ edgeBlock 10 25253 6 64 := by
  have b2256 : edgeBlock 9 80239 11 0 := joinBlocks grp140.1 grp140.2
  have b2257 : passed 10 80239 := fromEdges (by decide +kernel) b2256
  have b2258 : edgeBlock 10 25253 0 0 := fromChild (p := 80239) (by decide +kernel) b2257
  have b2259 : edgeBlock 10 25253 0 1 := by decide +kernel
  have b2260 : edgeBlock 10 25253 1 0 := joinBlocks b2258 b2259
  have b2261 : edgeBlock 10 25253 1 2 := by decide +kernel
  have b2262 : edgeBlock 10 25253 2 0 := joinBlocks b2260 b2261
  have b2263 : edgeBlock 10 25253 2 4 := by decide +kernel
  have b2264 : edgeBlock 10 25253 3 0 := joinBlocks b2262 b2263
  have b2265 : edgeBlock 10 25253 3 8 := by decide +kernel
  have b2266 : edgeBlock 10 25253 4 0 := joinBlocks b2264 b2265
  have b2267 : edgeBlock 10 25253 4 16 := by decide +kernel
  have b2268 : edgeBlock 10 25253 5 0 := joinBlocks b2266 b2267
  have b2269 : edgeBlock 10 25253 5 32 := by decide +kernel
  have b2270 : edgeBlock 10 25253 6 0 := joinBlocks b2268 b2269
  have b2271 : edgeBlock 10 25253 6 64 := by decide +kernel
  exact ⟨b2270, b2271⟩

set_option maxHeartbeats 0 in
private theorem grp142 : edgeBlock 11 4231 2 0 ∧ edgeBlock 11 4231 2 4 := by
  have b2272 : edgeBlock 10 25253 7 0 := joinBlocks grp141.1 grp141.2
  have b2273 : edgeBlock 10 25253 7 128 := by decide +kernel
  have b2274 : edgeBlock 10 25253 8 0 := joinBlocks b2272 b2273
  have b2275 : edgeBlock 10 25253 8 256 := by decide +kernel
  have b2276 : edgeBlock 10 25253 9 0 := joinBlocks b2274 b2275
  have b2277 : edgeBlock 10 25253 9 512 := by decide +kernel
  have b2278 : edgeBlock 10 25253 10 0 := joinBlocks b2276 b2277
  have b2279 : edgeBlock 10 25253 10 1024 := by decide +kernel
  have b2280 : edgeBlock 10 25253 11 0 := joinBlocks b2278 b2279
  have b2281 : passed 11 25253 := fromEdges (by decide +kernel) b2280
  have b2282 : edgeBlock 11 4231 0 0 := fromChild (p := 25253) (by decide +kernel) b2281
  have b2283 : edgeBlock 11 4231 0 1 := by decide +kernel
  have b2284 : edgeBlock 11 4231 1 0 := joinBlocks b2282 b2283
  have b2285 : edgeBlock 11 4231 1 2 := by decide +kernel
  have b2286 : edgeBlock 11 4231 2 0 := joinBlocks b2284 b2285
  have b2287 : edgeBlock 11 4231 2 4 := by decide +kernel
  exact ⟨b2286, b2287⟩

set_option maxHeartbeats 0 in
private theorem grp143 : edgeBlock 11 4231 10 0 ∧ edgeBlock 11 4231 10 1024 := by
  have b2288 : edgeBlock 11 4231 3 0 := joinBlocks grp142.1 grp142.2
  have b2289 : edgeBlock 11 4231 3 8 := by decide +kernel
  have b2290 : edgeBlock 11 4231 4 0 := joinBlocks b2288 b2289
  have b2291 : edgeBlock 11 4231 4 16 := by decide +kernel
  have b2292 : edgeBlock 11 4231 5 0 := joinBlocks b2290 b2291
  have b2293 : edgeBlock 11 4231 5 32 := by decide +kernel
  have b2294 : edgeBlock 11 4231 6 0 := joinBlocks b2292 b2293
  have b2295 : edgeBlock 11 4231 6 64 := by decide +kernel
  have b2296 : edgeBlock 11 4231 7 0 := joinBlocks b2294 b2295
  have b2297 : edgeBlock 11 4231 7 128 := by decide +kernel
  have b2298 : edgeBlock 11 4231 8 0 := joinBlocks b2296 b2297
  have b2299 : edgeBlock 11 4231 8 256 := by decide +kernel
  have b2300 : edgeBlock 11 4231 9 0 := joinBlocks b2298 b2299
  have b2301 : edgeBlock 11 4231 9 512 := by decide +kernel
  have b2302 : edgeBlock 11 4231 10 0 := joinBlocks b2300 b2301
  have b2303 : edgeBlock 11 4231 10 1024 := by decide +kernel
  exact ⟨b2302, b2303⟩

set_option maxHeartbeats 0 in
private theorem grp144 : edgeBlock 12 379 8 0 := by
  have b2304 : edgeBlock 11 4231 11 0 := joinBlocks grp143.1 grp143.2
  have b2305 : passed 12 4231 := fromEdges (by decide +kernel) b2304
  have b2306 : edgeBlock 12 379 0 7 := fromChild (p := 4231) (by decide +kernel) b2305
  have b2307 : edgeBlock 12 379 1 6 := joinBlocks grp138.2.1 b2306
  have b2308 : edgeBlock 12 379 2 4 := joinBlocks grp138.1 b2307
  have b2309 : edgeBlock 12 379 3 0 := joinBlocks grp137 b2308
  have b2310 : edgeBlock 12 379 3 8 := by decide +kernel
  have b2311 : edgeBlock 12 379 4 0 := joinBlocks b2309 b2310
  have b2312 : edgeBlock 12 379 4 16 := by decide +kernel
  have b2313 : edgeBlock 12 379 5 0 := joinBlocks b2311 b2312
  have b2314 : edgeBlock 12 379 5 32 := by decide +kernel
  have b2315 : edgeBlock 12 379 6 0 := joinBlocks b2313 b2314
  have b2316 : edgeBlock 12 379 6 64 := by decide +kernel
  have b2317 : edgeBlock 12 379 7 0 := joinBlocks b2315 b2316
  have b2318 : edgeBlock 12 379 7 128 := by decide +kernel
  have b2319 : edgeBlock 12 379 8 0 := joinBlocks b2317 b2318
  exact b2319

set_option maxHeartbeats 0 in
private theorem grp145 : edgeBlock 13 89 2 0 := by
  have b2320 : edgeBlock 12 379 8 256 := by decide +kernel
  have b2321 : edgeBlock 12 379 9 0 := joinBlocks grp144 b2320
  have b2322 : edgeBlock 12 379 9 512 := by decide +kernel
  have b2323 : edgeBlock 12 379 10 0 := joinBlocks b2321 b2322
  have b2324 : edgeBlock 12 379 10 1024 := by decide +kernel
  have b2325 : edgeBlock 12 379 11 0 := joinBlocks b2323 b2324
  have b2326 : edgeBlock 12 379 11 2048 := by decide +kernel
  have b2327 : edgeBlock 12 379 12 0 := joinBlocks b2325 b2326
  have b2328 : edgeBlock 12 379 12 4096 := by decide +kernel
  have b2329 : edgeBlock 12 379 13 0 := joinBlocks b2327 b2328
  have b2330 : passed 13 379 := fromEdges (by decide +kernel) b2329
  have b2331 : edgeBlock 13 89 0 0 := fromChild (p := 379) (by decide +kernel) b2330
  have b2332 : edgeBlock 13 89 0 1 := by decide +kernel
  have b2333 : edgeBlock 13 89 1 0 := joinBlocks b2331 b2332
  have b2334 : edgeBlock 13 89 1 2 := by decide +kernel
  have b2335 : edgeBlock 13 89 2 0 := joinBlocks b2333 b2334
  exact b2335

set_option maxHeartbeats 0 in
private theorem grp146 : edgeBlock 12 1289 0 0 ∧ edgeBlock 12 1289 0 1 := by
  have b2336 : edgeBlock 11 5779 5 0 := by decide +kernel
  have b2337 : edgeBlock 11 5779 5 32 := by decide +kernel
  have b2338 : edgeBlock 11 5779 6 0 := joinBlocks b2336 b2337
  have b2339 : edgeBlock 11 5779 6 64 := by decide +kernel
  have b2340 : edgeBlock 11 5779 7 0 := joinBlocks b2338 b2339
  have b2341 : edgeBlock 11 5779 7 128 := by decide +kernel
  have b2342 : edgeBlock 11 5779 8 0 := joinBlocks b2340 b2341
  have b2343 : edgeBlock 11 5779 8 256 := by decide +kernel
  have b2344 : edgeBlock 11 5779 9 0 := joinBlocks b2342 b2343
  have b2345 : edgeBlock 11 5779 9 512 := by decide +kernel
  have b2346 : edgeBlock 11 5779 10 0 := joinBlocks b2344 b2345
  have b2347 : edgeBlock 11 5779 10 1024 := by decide +kernel
  have b2348 : edgeBlock 11 5779 11 0 := joinBlocks b2346 b2347
  have b2349 : passed 12 5779 := fromEdges (by decide +kernel) b2348
  have b2350 : edgeBlock 12 1289 0 0 := fromChild (p := 5779) (by decide +kernel) b2349
  have b2351 : edgeBlock 12 1289 0 1 := by decide +kernel
  exact ⟨b2350, b2351⟩

set_option maxHeartbeats 0 in
private theorem grp147 : edgeBlock 12 1289 8 0 ∧ edgeBlock 12 1289 8 256 := by
  have b2352 : edgeBlock 12 1289 1 0 := joinBlocks grp146.1 grp146.2
  have b2353 : edgeBlock 12 1289 1 2 := by decide +kernel
  have b2354 : edgeBlock 12 1289 2 0 := joinBlocks b2352 b2353
  have b2355 : edgeBlock 12 1289 2 4 := by decide +kernel
  have b2356 : edgeBlock 12 1289 3 0 := joinBlocks b2354 b2355
  have b2357 : edgeBlock 12 1289 3 8 := by decide +kernel
  have b2358 : edgeBlock 12 1289 4 0 := joinBlocks b2356 b2357
  have b2359 : edgeBlock 12 1289 4 16 := by decide +kernel
  have b2360 : edgeBlock 12 1289 5 0 := joinBlocks b2358 b2359
  have b2361 : edgeBlock 12 1289 5 32 := by decide +kernel
  have b2362 : edgeBlock 12 1289 6 0 := joinBlocks b2360 b2361
  have b2363 : edgeBlock 12 1289 6 64 := by decide +kernel
  have b2364 : edgeBlock 12 1289 7 0 := joinBlocks b2362 b2363
  have b2365 : edgeBlock 12 1289 7 128 := by decide +kernel
  have b2366 : edgeBlock 12 1289 8 0 := joinBlocks b2364 b2365
  have b2367 : edgeBlock 12 1289 8 256 := by decide +kernel
  exact ⟨b2366, b2367⟩

set_option maxHeartbeats 0 in
private theorem grp148 : edgeBlock 13 89 1 4 ∧ edgeBlock 12 1213 6 0 := by
  have b2368 : edgeBlock 12 1289 9 0 := joinBlocks grp147.1 grp147.2
  have b2369 : edgeBlock 12 1289 9 512 := by decide +kernel
  have b2370 : edgeBlock 12 1289 10 0 := joinBlocks b2368 b2369
  have b2371 : edgeBlock 12 1289 10 1024 := by decide +kernel
  have b2372 : edgeBlock 12 1289 11 0 := joinBlocks b2370 b2371
  have b2373 : passed 13 1289 := fromEdges (by decide +kernel) b2372
  have b2374 : edgeBlock 13 89 0 4 := fromChild (p := 1289) (by decide +kernel) b2373
  have b2375 : edgeBlock 13 89 0 5 := by decide +kernel
  have b2376 : edgeBlock 13 89 1 4 := joinBlocks b2374 b2375
  have b2377 : edgeBlock 12 1213 3 0 := by decide +kernel
  have b2378 : edgeBlock 12 1213 3 8 := by decide +kernel
  have b2379 : edgeBlock 12 1213 4 0 := joinBlocks b2377 b2378
  have b2380 : edgeBlock 12 1213 4 16 := by decide +kernel
  have b2381 : edgeBlock 12 1213 5 0 := joinBlocks b2379 b2380
  have b2382 : edgeBlock 12 1213 5 32 := by decide +kernel
  have b2383 : edgeBlock 12 1213 6 0 := joinBlocks b2381 b2382
  exact ⟨b2376, b2383⟩

set_option maxHeartbeats 0 in
private theorem grp149 : edgeBlock 13 89 3 0 := by
  have b2384 : edgeBlock 12 1213 6 64 := by decide +kernel
  have b2385 : edgeBlock 12 1213 7 0 := joinBlocks grp148.2 b2384
  have b2386 : edgeBlock 12 1213 7 128 := by decide +kernel
  have b2387 : edgeBlock 12 1213 8 0 := joinBlocks b2385 b2386
  have b2388 : edgeBlock 12 1213 8 256 := by decide +kernel
  have b2389 : edgeBlock 12 1213 9 0 := joinBlocks b2387 b2388
  have b2390 : edgeBlock 12 1213 9 512 := by decide +kernel
  have b2391 : edgeBlock 12 1213 10 0 := joinBlocks b2389 b2390
  have b2392 : edgeBlock 12 1213 10 1024 := by decide +kernel
  have b2393 : edgeBlock 12 1213 11 0 := joinBlocks b2391 b2392
  have b2394 : passed 13 1213 := fromEdges (by decide +kernel) b2393
  have b2395 : edgeBlock 13 89 0 6 := fromChild (p := 1213) (by decide +kernel) b2394
  have b2396 : edgeBlock 13 89 0 7 := by decide +kernel
  have b2397 : edgeBlock 13 89 1 6 := joinBlocks b2395 b2396
  have b2398 : edgeBlock 13 89 2 4 := joinBlocks grp148.1 b2397
  have b2399 : edgeBlock 13 89 3 0 := joinBlocks grp145 b2398
  exact b2399

set_option maxHeartbeats 0 in
private theorem grp150 : edgeBlock 13 89 7 0 := by
  have b2400 : edgeBlock 13 89 2 8 := by decide +kernel
  have b2401 : edgeBlock 13 89 0 12 := by decide +kernel
  have b2402 : edgeBlock 13 89 0 13 := by decide +kernel
  have b2403 : edgeBlock 13 89 1 12 := joinBlocks b2401 b2402
  have b2404 : edgeBlock 13 89 1 14 := by decide +kernel
  have b2405 : edgeBlock 13 89 2 12 := joinBlocks b2403 b2404
  have b2406 : edgeBlock 13 89 3 8 := joinBlocks b2400 b2405
  have b2407 : edgeBlock 13 89 4 0 := joinBlocks grp149 b2406
  have b2408 : edgeBlock 13 89 3 16 := by decide +kernel
  have b2409 : edgeBlock 13 89 3 24 := by decide +kernel
  have b2410 : edgeBlock 13 89 4 16 := joinBlocks b2408 b2409
  have b2411 : edgeBlock 13 89 5 0 := joinBlocks b2407 b2410
  have b2412 : edgeBlock 13 89 5 32 := by decide +kernel
  have b2413 : edgeBlock 13 89 6 0 := joinBlocks b2411 b2412
  have b2414 : edgeBlock 13 89 6 64 := by decide +kernel
  have b2415 : edgeBlock 13 89 7 0 := joinBlocks b2413 b2414
  exact b2415

set_option maxHeartbeats 0 in
private theorem grp151 : seedBlock 2 32 := by
  have b2416 : edgeBlock 13 89 7 128 := by decide +kernel
  have b2417 : edgeBlock 13 89 8 0 := joinBlocks grp150 b2416
  have b2418 : edgeBlock 13 89 8 256 := by decide +kernel
  have b2419 : edgeBlock 13 89 9 0 := joinBlocks b2417 b2418
  have b2420 : edgeBlock 13 89 9 512 := by decide +kernel
  have b2421 : edgeBlock 13 89 10 0 := joinBlocks b2419 b2420
  have b2422 : edgeBlock 13 89 10 1024 := by decide +kernel
  have b2423 : edgeBlock 13 89 11 0 := joinBlocks b2421 b2422
  have b2424 : edgeBlock 13 89 11 2048 := by decide +kernel
  have b2425 : edgeBlock 13 89 12 0 := joinBlocks b2423 b2424
  have b2426 : edgeBlock 13 89 12 4096 := by decide +kernel
  have b2427 : edgeBlock 13 89 13 0 := joinBlocks b2425 b2426
  have b2428 : passed 14 89 := fromEdges (by decide +kernel) b2427
  have b2429 : seedBlock 0 35 := seedFromChild b2428
  have b2430 : seedBlock 1 34 := joinBlocks grp133.2.2.1 b2429
  have b2431 : seedBlock 2 32 := joinBlocks grp133.2.1 b2430
  exact b2431

set_option maxHeartbeats 0 in
private theorem grp152 : seedBlock 3 32 ∧ seedBlock 1 40 ∧ edgeBlock 12 769 9 0 := by
  have b2432 : seedBlock 2 36 := by decide +kernel
  have b2433 : seedBlock 3 32 := joinBlocks grp151 b2432
  have b2434 : seedBlock 1 40 := by decide +kernel
  have b2435 : edgeBlock 12 769 3 0 := by decide +kernel
  have b2436 : edgeBlock 12 769 3 8 := by decide +kernel
  have b2437 : edgeBlock 12 769 4 0 := joinBlocks b2435 b2436
  have b2438 : edgeBlock 12 769 4 16 := by decide +kernel
  have b2439 : edgeBlock 12 769 5 0 := joinBlocks b2437 b2438
  have b2440 : edgeBlock 12 769 5 32 := by decide +kernel
  have b2441 : edgeBlock 12 769 6 0 := joinBlocks b2439 b2440
  have b2442 : edgeBlock 12 769 6 64 := by decide +kernel
  have b2443 : edgeBlock 12 769 7 0 := joinBlocks b2441 b2442
  have b2444 : edgeBlock 12 769 7 128 := by decide +kernel
  have b2445 : edgeBlock 12 769 8 0 := joinBlocks b2443 b2444
  have b2446 : edgeBlock 12 769 8 256 := by decide +kernel
  have b2447 : edgeBlock 12 769 9 0 := joinBlocks b2445 b2446
  exact ⟨b2433, b2434, b2447⟩

set_option maxHeartbeats 0 in
private theorem grp153 : edgeBlock 13 103 0 0 ∧ edgeBlock 12 557 1 0 ∧ edgeBlock 12 557 0 2 ∧ edgeBlock 9 193741 9 0 ∧ edgeBlock 9 193741 9 512 := by
  have b2448 : edgeBlock 12 769 9 512 := by decide +kernel
  have b2449 : edgeBlock 12 769 10 0 := joinBlocks grp152.2.2 b2448
  have b2450 : edgeBlock 12 769 10 1024 := by decide +kernel
  have b2451 : edgeBlock 12 769 11 0 := joinBlocks b2449 b2450
  have b2452 : edgeBlock 12 769 11 2048 := by decide +kernel
  have b2453 : edgeBlock 12 769 12 0 := joinBlocks b2451 b2452
  have b2454 : passed 13 769 := fromEdges (by decide +kernel) b2453
  have b2455 : edgeBlock 13 103 0 0 := fromChild (p := 769) (by decide +kernel) b2454
  have b2456 : edgeBlock 12 557 1 0 := by decide +kernel
  have b2457 : edgeBlock 12 557 0 2 := by decide +kernel
  have b2458 : edgeBlock 9 193741 7 0 := by decide +kernel
  have b2459 : edgeBlock 9 193741 7 128 := by decide +kernel
  have b2460 : edgeBlock 9 193741 8 0 := joinBlocks b2458 b2459
  have b2461 : edgeBlock 9 193741 8 256 := by decide +kernel
  have b2462 : edgeBlock 9 193741 9 0 := joinBlocks b2460 b2461
  have b2463 : edgeBlock 9 193741 9 512 := by decide +kernel
  exact ⟨b2455, b2456, b2457, b2462, b2463⟩

set_option maxHeartbeats 0 in
private theorem grp154 : edgeBlock 10 36697 6 0 ∧ edgeBlock 10 36697 6 64 := by
  have b2464 : edgeBlock 9 193741 10 0 := joinBlocks grp153.2.2.2.1 grp153.2.2.2.2
  have b2465 : passed 10 193741 := fromEdges (by decide +kernel) b2464
  have b2466 : edgeBlock 10 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b2465
  have b2467 : edgeBlock 10 36697 0 1 := by decide +kernel
  have b2468 : edgeBlock 10 36697 1 0 := joinBlocks b2466 b2467
  have b2469 : edgeBlock 10 36697 1 2 := by decide +kernel
  have b2470 : edgeBlock 10 36697 2 0 := joinBlocks b2468 b2469
  have b2471 : edgeBlock 10 36697 2 4 := by decide +kernel
  have b2472 : edgeBlock 10 36697 3 0 := joinBlocks b2470 b2471
  have b2473 : edgeBlock 10 36697 3 8 := by decide +kernel
  have b2474 : edgeBlock 10 36697 4 0 := joinBlocks b2472 b2473
  have b2475 : edgeBlock 10 36697 4 16 := by decide +kernel
  have b2476 : edgeBlock 10 36697 5 0 := joinBlocks b2474 b2475
  have b2477 : edgeBlock 10 36697 5 32 := by decide +kernel
  have b2478 : edgeBlock 10 36697 6 0 := joinBlocks b2476 b2477
  have b2479 : edgeBlock 10 36697 6 64 := by decide +kernel
  exact ⟨b2478, b2479⟩

set_option maxHeartbeats 0 in
private theorem grp155 : edgeBlock 11 7933 3 0 ∧ edgeBlock 11 7933 3 8 := by
  have b2480 : edgeBlock 10 36697 7 0 := joinBlocks grp154.1 grp154.2
  have b2481 : edgeBlock 10 36697 7 128 := by decide +kernel
  have b2482 : edgeBlock 10 36697 8 0 := joinBlocks b2480 b2481
  have b2483 : edgeBlock 10 36697 8 256 := by decide +kernel
  have b2484 : edgeBlock 10 36697 9 0 := joinBlocks b2482 b2483
  have b2485 : edgeBlock 10 36697 9 512 := by decide +kernel
  have b2486 : edgeBlock 10 36697 10 0 := joinBlocks b2484 b2485
  have b2487 : passed 11 36697 := fromEdges (by decide +kernel) b2486
  have b2488 : edgeBlock 11 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b2487
  have b2489 : edgeBlock 11 7933 0 1 := by decide +kernel
  have b2490 : edgeBlock 11 7933 1 0 := joinBlocks b2488 b2489
  have b2491 : edgeBlock 11 7933 1 2 := by decide +kernel
  have b2492 : edgeBlock 11 7933 2 0 := joinBlocks b2490 b2491
  have b2493 : edgeBlock 11 7933 2 4 := by decide +kernel
  have b2494 : edgeBlock 11 7933 3 0 := joinBlocks b2492 b2493
  have b2495 : edgeBlock 11 7933 3 8 := by decide +kernel
  exact ⟨b2494, b2495⟩

set_option maxHeartbeats 0 in
private theorem grp156 : passed 12 7933 := by
  have b2496 : edgeBlock 11 7933 4 0 := joinBlocks grp155.1 grp155.2
  have b2497 : edgeBlock 11 7933 4 16 := by decide +kernel
  have b2498 : edgeBlock 11 7933 5 0 := joinBlocks b2496 b2497
  have b2499 : edgeBlock 11 7933 5 32 := by decide +kernel
  have b2500 : edgeBlock 11 7933 6 0 := joinBlocks b2498 b2499
  have b2501 : edgeBlock 11 7933 6 64 := by decide +kernel
  have b2502 : edgeBlock 11 7933 7 0 := joinBlocks b2500 b2501
  have b2503 : edgeBlock 11 7933 7 128 := by decide +kernel
  have b2504 : edgeBlock 11 7933 8 0 := joinBlocks b2502 b2503
  have b2505 : edgeBlock 11 7933 8 256 := by decide +kernel
  have b2506 : edgeBlock 11 7933 9 0 := joinBlocks b2504 b2505
  have b2507 : edgeBlock 11 7933 9 512 := by decide +kernel
  have b2508 : edgeBlock 11 7933 10 0 := joinBlocks b2506 b2507
  have b2509 : edgeBlock 11 7933 10 1024 := by decide +kernel
  have b2510 : edgeBlock 11 7933 11 0 := joinBlocks b2508 b2509
  have b2511 : passed 12 7933 := fromEdges (by decide +kernel) b2510
  exact b2511

set_option maxHeartbeats 0 in
private theorem grp157 : edgeBlock 12 557 2 0 ∧ edgeBlock 11 4679 10 0 := by
  have b2512 : edgeBlock 12 557 0 3 := fromChild (p := 7933) (by decide +kernel) grp156
  have b2513 : edgeBlock 12 557 1 2 := joinBlocks grp153.2.2.1 b2512
  have b2514 : edgeBlock 12 557 2 0 := joinBlocks grp153.2.1 b2513
  have b2515 : edgeBlock 11 4679 4 0 := by decide +kernel
  have b2516 : edgeBlock 11 4679 4 16 := by decide +kernel
  have b2517 : edgeBlock 11 4679 5 0 := joinBlocks b2515 b2516
  have b2518 : edgeBlock 11 4679 5 32 := by decide +kernel
  have b2519 : edgeBlock 11 4679 6 0 := joinBlocks b2517 b2518
  have b2520 : edgeBlock 11 4679 6 64 := by decide +kernel
  have b2521 : edgeBlock 11 4679 7 0 := joinBlocks b2519 b2520
  have b2522 : edgeBlock 11 4679 7 128 := by decide +kernel
  have b2523 : edgeBlock 11 4679 8 0 := joinBlocks b2521 b2522
  have b2524 : edgeBlock 11 4679 8 256 := by decide +kernel
  have b2525 : edgeBlock 11 4679 9 0 := joinBlocks b2523 b2524
  have b2526 : edgeBlock 11 4679 9 512 := by decide +kernel
  have b2527 : edgeBlock 11 4679 10 0 := joinBlocks b2525 b2526
  exact ⟨b2514, b2527⟩

set_option maxHeartbeats 0 in
private theorem grp158 : edgeBlock 12 557 5 0 ∧ edgeBlock 12 557 5 32 := by
  have b2528 : edgeBlock 11 4679 10 1024 := by decide +kernel
  have b2529 : edgeBlock 11 4679 11 0 := joinBlocks grp157.2 b2528
  have b2530 : passed 12 4679 := fromEdges (by decide +kernel) b2529
  have b2531 : edgeBlock 12 557 0 4 := fromChild (p := 4679) (by decide +kernel) b2530
  have b2532 : edgeBlock 12 557 0 5 := by decide +kernel
  have b2533 : edgeBlock 12 557 1 4 := joinBlocks b2531 b2532
  have b2534 : edgeBlock 12 557 1 6 := by decide +kernel
  have b2535 : edgeBlock 12 557 2 4 := joinBlocks b2533 b2534
  have b2536 : edgeBlock 12 557 3 0 := joinBlocks grp157.1 b2535
  have b2537 : edgeBlock 12 557 2 8 := by decide +kernel
  have b2538 : edgeBlock 12 557 2 12 := by decide +kernel
  have b2539 : edgeBlock 12 557 3 8 := joinBlocks b2537 b2538
  have b2540 : edgeBlock 12 557 4 0 := joinBlocks b2536 b2539
  have b2541 : edgeBlock 12 557 4 16 := by decide +kernel
  have b2542 : edgeBlock 12 557 5 0 := joinBlocks b2540 b2541
  have b2543 : edgeBlock 12 557 5 32 := by decide +kernel
  exact ⟨b2542, b2543⟩

set_option maxHeartbeats 0 in
private theorem grp159 : edgeBlock 13 103 1 0 := by
  have b2544 : edgeBlock 12 557 6 0 := joinBlocks grp158.1 grp158.2
  have b2545 : edgeBlock 12 557 6 64 := by decide +kernel
  have b2546 : edgeBlock 12 557 7 0 := joinBlocks b2544 b2545
  have b2547 : edgeBlock 12 557 7 128 := by decide +kernel
  have b2548 : edgeBlock 12 557 8 0 := joinBlocks b2546 b2547
  have b2549 : edgeBlock 12 557 8 256 := by decide +kernel
  have b2550 : edgeBlock 12 557 9 0 := joinBlocks b2548 b2549
  have b2551 : edgeBlock 12 557 9 512 := by decide +kernel
  have b2552 : edgeBlock 12 557 10 0 := joinBlocks b2550 b2551
  have b2553 : edgeBlock 12 557 10 1024 := by decide +kernel
  have b2554 : edgeBlock 12 557 11 0 := joinBlocks b2552 b2553
  have b2555 : edgeBlock 12 557 11 2048 := by decide +kernel
  have b2556 : edgeBlock 12 557 12 0 := joinBlocks b2554 b2555
  have b2557 : passed 13 557 := fromEdges (by decide +kernel) b2556
  have b2558 : edgeBlock 13 103 0 1 := fromChild (p := 557) (by decide +kernel) b2557
  have b2559 : edgeBlock 13 103 1 0 := joinBlocks grp153.1 b2558
  exact b2559

set_option maxHeartbeats 0 in
private theorem grp160 : edgeBlock 13 103 4 0 ∧ edgeBlock 12 3191 6 0 ∧ edgeBlock 12 3191 6 64 := by
  have b2560 : edgeBlock 13 103 1 2 := by decide +kernel
  have b2561 : edgeBlock 13 103 2 0 := joinBlocks grp159 b2560
  have b2562 : edgeBlock 13 103 1 4 := by decide +kernel
  have b2563 : edgeBlock 13 103 0 6 := by decide +kernel
  have b2564 : edgeBlock 13 103 0 7 := fromChild (p := 1327) (by decide +kernel) grp96.1
  have b2565 : edgeBlock 13 103 1 6 := joinBlocks b2563 b2564
  have b2566 : edgeBlock 13 103 2 4 := joinBlocks b2562 b2565
  have b2567 : edgeBlock 13 103 3 0 := joinBlocks b2561 b2566
  have b2568 : edgeBlock 13 103 2 8 := by decide +kernel
  have b2569 : edgeBlock 13 103 2 12 := by decide +kernel
  have b2570 : edgeBlock 13 103 3 8 := joinBlocks b2568 b2569
  have b2571 : edgeBlock 13 103 4 0 := joinBlocks b2567 b2570
  have b2572 : edgeBlock 12 3191 5 0 := by decide +kernel
  have b2573 : edgeBlock 12 3191 5 32 := by decide +kernel
  have b2574 : edgeBlock 12 3191 6 0 := joinBlocks b2572 b2573
  have b2575 : edgeBlock 12 3191 6 64 := by decide +kernel
  exact ⟨b2571, b2574, b2575⟩

set_option maxHeartbeats 0 in
private theorem grp161 : edgeBlock 13 103 3 16 ∧ edgeBlock 13 103 3 24 := by
  have b2576 : edgeBlock 12 3191 7 0 := joinBlocks grp160.2.1 grp160.2.2
  have b2577 : edgeBlock 12 3191 7 128 := by decide +kernel
  have b2578 : edgeBlock 12 3191 8 0 := joinBlocks b2576 b2577
  have b2579 : edgeBlock 12 3191 8 256 := by decide +kernel
  have b2580 : edgeBlock 12 3191 9 0 := joinBlocks b2578 b2579
  have b2581 : edgeBlock 12 3191 9 512 := by decide +kernel
  have b2582 : edgeBlock 12 3191 10 0 := joinBlocks b2580 b2581
  have b2583 : passed 13 3191 := fromEdges (by decide +kernel) b2582
  have b2584 : edgeBlock 13 103 0 16 := fromChild (p := 3191) (by decide +kernel) b2583
  have b2585 : edgeBlock 13 103 0 17 := by decide +kernel
  have b2586 : edgeBlock 13 103 1 16 := joinBlocks b2584 b2585
  have b2587 : edgeBlock 13 103 1 18 := by decide +kernel
  have b2588 : edgeBlock 13 103 2 16 := joinBlocks b2586 b2587
  have b2589 : edgeBlock 13 103 2 20 := by decide +kernel
  have b2590 : edgeBlock 13 103 3 16 := joinBlocks b2588 b2589
  have b2591 : edgeBlock 13 103 3 24 := by decide +kernel
  exact ⟨b2590, b2591⟩

set_option maxHeartbeats 0 in
private theorem grp162 : edgeBlock 13 103 12 0 := by
  have b2592 : edgeBlock 13 103 4 16 := joinBlocks grp161.1 grp161.2
  have b2593 : edgeBlock 13 103 5 0 := joinBlocks grp160.1 b2592
  have b2594 : edgeBlock 13 103 5 32 := by decide +kernel
  have b2595 : edgeBlock 13 103 6 0 := joinBlocks b2593 b2594
  have b2596 : edgeBlock 13 103 6 64 := by decide +kernel
  have b2597 : edgeBlock 13 103 7 0 := joinBlocks b2595 b2596
  have b2598 : edgeBlock 13 103 7 128 := by decide +kernel
  have b2599 : edgeBlock 13 103 8 0 := joinBlocks b2597 b2598
  have b2600 : edgeBlock 13 103 8 256 := by decide +kernel
  have b2601 : edgeBlock 13 103 9 0 := joinBlocks b2599 b2600
  have b2602 : edgeBlock 13 103 9 512 := by decide +kernel
  have b2603 : edgeBlock 13 103 10 0 := joinBlocks b2601 b2602
  have b2604 : edgeBlock 13 103 10 1024 := by decide +kernel
  have b2605 : edgeBlock 13 103 11 0 := joinBlocks b2603 b2604
  have b2606 : edgeBlock 13 103 11 2048 := by decide +kernel
  have b2607 : edgeBlock 13 103 12 0 := joinBlocks b2605 b2606
  exact b2607

set_option maxHeartbeats 0 in
private theorem grp163 : seedBlock 2 40 ∧ seedBlock 0 44 ∧ edgeBlock 13 109 2 0 ∧ edgeBlock 13 109 1 4 ∧ edgeBlock 11 6199 5 0 ∧ edgeBlock 11 6199 5 32 := by
  have b2608 : edgeBlock 13 103 12 4096 := by decide +kernel
  have b2609 : edgeBlock 13 103 13 0 := joinBlocks grp162 b2608
  have b2610 : passed 14 103 := fromEdges (by decide +kernel) b2609
  have b2611 : seedBlock 0 42 := seedFromChild b2610
  have b2612 : seedBlock 0 43 := by decide +kernel
  have b2613 : seedBlock 1 42 := joinBlocks b2611 b2612
  have b2614 : seedBlock 2 40 := joinBlocks grp152.2.1 b2613
  have b2615 : seedBlock 0 44 := by decide +kernel
  have b2616 : edgeBlock 13 109 2 0 := by decide +kernel
  have b2617 : edgeBlock 13 109 1 4 := by decide +kernel
  have b2618 : edgeBlock 11 6199 3 0 := by decide +kernel
  have b2619 : edgeBlock 11 6199 3 8 := by decide +kernel
  have b2620 : edgeBlock 11 6199 4 0 := joinBlocks b2618 b2619
  have b2621 : edgeBlock 11 6199 4 16 := by decide +kernel
  have b2622 : edgeBlock 11 6199 5 0 := joinBlocks b2620 b2621
  have b2623 : edgeBlock 11 6199 5 32 := by decide +kernel
  exact ⟨b2614, b2615, b2616, b2617, b2622, b2623⟩

set_option maxHeartbeats 0 in
private theorem grp164 : edgeBlock 12 1511 1 0 ∧ edgeBlock 12 1511 1 2 := by
  have b2624 : edgeBlock 11 6199 6 0 := joinBlocks grp163.2.2.2.2.1 grp163.2.2.2.2.2
  have b2625 : edgeBlock 11 6199 6 64 := by decide +kernel
  have b2626 : edgeBlock 11 6199 7 0 := joinBlocks b2624 b2625
  have b2627 : edgeBlock 11 6199 7 128 := by decide +kernel
  have b2628 : edgeBlock 11 6199 8 0 := joinBlocks b2626 b2627
  have b2629 : edgeBlock 11 6199 8 256 := by decide +kernel
  have b2630 : edgeBlock 11 6199 9 0 := joinBlocks b2628 b2629
  have b2631 : edgeBlock 11 6199 9 512 := by decide +kernel
  have b2632 : edgeBlock 11 6199 10 0 := joinBlocks b2630 b2631
  have b2633 : edgeBlock 11 6199 10 1024 := by decide +kernel
  have b2634 : edgeBlock 11 6199 11 0 := joinBlocks b2632 b2633
  have b2635 : passed 12 6199 := fromEdges (by decide +kernel) b2634
  have b2636 : edgeBlock 12 1511 0 0 := fromChild (p := 6199) (by decide +kernel) b2635
  have b2637 : edgeBlock 12 1511 0 1 := by decide +kernel
  have b2638 : edgeBlock 12 1511 1 0 := joinBlocks b2636 b2637
  have b2639 : edgeBlock 12 1511 1 2 := by decide +kernel
  exact ⟨b2638, b2639⟩

set_option maxHeartbeats 0 in
private theorem grp165 : edgeBlock 12 1511 9 0 ∧ edgeBlock 12 1511 9 512 := by
  have b2640 : edgeBlock 12 1511 2 0 := joinBlocks grp164.1 grp164.2
  have b2641 : edgeBlock 12 1511 2 4 := by decide +kernel
  have b2642 : edgeBlock 12 1511 3 0 := joinBlocks b2640 b2641
  have b2643 : edgeBlock 12 1511 3 8 := by decide +kernel
  have b2644 : edgeBlock 12 1511 4 0 := joinBlocks b2642 b2643
  have b2645 : edgeBlock 12 1511 4 16 := by decide +kernel
  have b2646 : edgeBlock 12 1511 5 0 := joinBlocks b2644 b2645
  have b2647 : edgeBlock 12 1511 5 32 := by decide +kernel
  have b2648 : edgeBlock 12 1511 6 0 := joinBlocks b2646 b2647
  have b2649 : edgeBlock 12 1511 6 64 := by decide +kernel
  have b2650 : edgeBlock 12 1511 7 0 := joinBlocks b2648 b2649
  have b2651 : edgeBlock 12 1511 7 128 := by decide +kernel
  have b2652 : edgeBlock 12 1511 8 0 := joinBlocks b2650 b2651
  have b2653 : edgeBlock 12 1511 8 256 := by decide +kernel
  have b2654 : edgeBlock 12 1511 9 0 := joinBlocks b2652 b2653
  have b2655 : edgeBlock 12 1511 9 512 := by decide +kernel
  exact ⟨b2654, b2655⟩

set_option maxHeartbeats 0 in
private theorem grp166 : edgeBlock 13 109 3 0 ∧ edgeBlock 13 109 2 8 ∧ edgeBlock 12 2467 8 0 ∧ edgeBlock 12 2467 8 256 := by
  have b2656 : edgeBlock 12 1511 10 0 := joinBlocks grp165.1 grp165.2
  have b2657 : edgeBlock 12 1511 10 1024 := by decide +kernel
  have b2658 : edgeBlock 12 1511 11 0 := joinBlocks b2656 b2657
  have b2659 : passed 13 1511 := fromEdges (by decide +kernel) b2658
  have b2660 : edgeBlock 13 109 0 6 := fromChild (p := 1511) (by decide +kernel) b2659
  have b2661 : edgeBlock 13 109 0 7 := by decide +kernel
  have b2662 : edgeBlock 13 109 1 6 := joinBlocks b2660 b2661
  have b2663 : edgeBlock 13 109 2 4 := joinBlocks grp163.2.2.2.1 b2662
  have b2664 : edgeBlock 13 109 3 0 := joinBlocks grp163.2.2.1 b2663
  have b2665 : edgeBlock 13 109 2 8 := by decide +kernel
  have b2666 : edgeBlock 12 2467 6 0 := by decide +kernel
  have b2667 : edgeBlock 12 2467 6 64 := by decide +kernel
  have b2668 : edgeBlock 12 2467 7 0 := joinBlocks b2666 b2667
  have b2669 : edgeBlock 12 2467 7 128 := by decide +kernel
  have b2670 : edgeBlock 12 2467 8 0 := joinBlocks b2668 b2669
  have b2671 : edgeBlock 12 2467 8 256 := by decide +kernel
  exact ⟨b2664, b2665, b2670, b2671⟩

set_option maxHeartbeats 0 in
private theorem grp167 : edgeBlock 13 109 4 0 ∧ edgeBlock 13 109 0 16 := by
  have b2672 : edgeBlock 12 2467 9 0 := joinBlocks grp166.2.2.1 grp166.2.2.2
  have b2673 : edgeBlock 12 2467 9 512 := by decide +kernel
  have b2674 : edgeBlock 12 2467 10 0 := joinBlocks b2672 b2673
  have b2675 : passed 13 2467 := fromEdges (by decide +kernel) b2674
  have b2676 : edgeBlock 13 109 0 12 := fromChild (p := 2467) (by decide +kernel) b2675
  have b2677 : edgeBlock 13 109 0 13 := by decide +kernel
  have b2678 : edgeBlock 13 109 1 12 := joinBlocks b2676 b2677
  have b2679 : edgeBlock 13 109 1 14 := by decide +kernel
  have b2680 : edgeBlock 13 109 2 12 := joinBlocks b2678 b2679
  have b2681 : edgeBlock 13 109 3 8 := joinBlocks grp166.2.1 b2680
  have b2682 : edgeBlock 13 109 4 0 := joinBlocks grp166.1 b2681
  have b2683 : edgeBlock 12 2111 9 0 := by decide +kernel
  have b2684 : edgeBlock 12 2111 9 512 := by decide +kernel
  have b2685 : edgeBlock 12 2111 10 0 := joinBlocks b2683 b2684
  have b2686 : passed 13 2111 := fromEdges (by decide +kernel) b2685
  have b2687 : edgeBlock 13 109 0 16 := fromChild (p := 2111) (by decide +kernel) b2686
  exact ⟨b2682, b2687⟩

set_option maxHeartbeats 0 in
private theorem grp168 : edgeBlock 13 109 8 0 ∧ edgeBlock 13 109 8 256 := by
  have b2688 : edgeBlock 13 109 0 17 := by decide +kernel
  have b2689 : edgeBlock 13 109 1 16 := joinBlocks grp167.2 b2688
  have b2690 : edgeBlock 13 109 1 18 := by decide +kernel
  have b2691 : edgeBlock 13 109 2 16 := joinBlocks b2689 b2690
  have b2692 : edgeBlock 13 109 2 20 := by decide +kernel
  have b2693 : edgeBlock 13 109 3 16 := joinBlocks b2691 b2692
  have b2694 : edgeBlock 13 109 3 24 := by decide +kernel
  have b2695 : edgeBlock 13 109 4 16 := joinBlocks b2693 b2694
  have b2696 : edgeBlock 13 109 5 0 := joinBlocks grp167.1 b2695
  have b2697 : edgeBlock 13 109 5 32 := by decide +kernel
  have b2698 : edgeBlock 13 109 6 0 := joinBlocks b2696 b2697
  have b2699 : edgeBlock 13 109 6 64 := by decide +kernel
  have b2700 : edgeBlock 13 109 7 0 := joinBlocks b2698 b2699
  have b2701 : edgeBlock 13 109 7 128 := by decide +kernel
  have b2702 : edgeBlock 13 109 8 0 := joinBlocks b2700 b2701
  have b2703 : edgeBlock 13 109 8 256 := by decide +kernel
  exact ⟨b2702, b2703⟩

set_option maxHeartbeats 0 in
private theorem grp169 : seedBlock 4 32 := by
  have b2704 : edgeBlock 13 109 9 0 := joinBlocks grp168.1 grp168.2
  have b2705 : edgeBlock 13 109 9 512 := by decide +kernel
  have b2706 : edgeBlock 13 109 10 0 := joinBlocks b2704 b2705
  have b2707 : edgeBlock 13 109 10 1024 := by decide +kernel
  have b2708 : edgeBlock 13 109 11 0 := joinBlocks b2706 b2707
  have b2709 : edgeBlock 13 109 11 2048 := by decide +kernel
  have b2710 : edgeBlock 13 109 12 0 := joinBlocks b2708 b2709
  have b2711 : edgeBlock 13 109 12 4096 := by decide +kernel
  have b2712 : edgeBlock 13 109 13 0 := joinBlocks b2710 b2711
  have b2713 : passed 14 109 := fromEdges (by decide +kernel) b2712
  have b2714 : seedBlock 0 45 := seedFromChild b2713
  have b2715 : seedBlock 1 44 := joinBlocks grp163.2.1 b2714
  have b2716 : seedBlock 1 46 := by decide +kernel
  have b2717 : seedBlock 2 44 := joinBlocks b2715 b2716
  have b2718 : seedBlock 3 40 := joinBlocks grp163.1 b2717
  have b2719 : seedBlock 4 32 := joinBlocks grp152.1 b2718
  exact b2719

set_option maxHeartbeats 0 in
private theorem grp170 : seedBlock 3 48 ∧ seedBlock 1 56 ∧ seedBlock 0 58 ∧ edgeBlock 13 137 8 0 := by
  have b2720 : seedBlock 3 48 := by decide +kernel
  have b2721 : seedBlock 1 56 := by decide +kernel
  have b2722 : seedBlock 0 58 := by decide +kernel
  have b2723 : edgeBlock 13 137 2 0 := by decide +kernel
  have b2724 : edgeBlock 13 137 2 4 := by decide +kernel
  have b2725 : edgeBlock 13 137 3 0 := joinBlocks b2723 b2724
  have b2726 : edgeBlock 13 137 3 8 := by decide +kernel
  have b2727 : edgeBlock 13 137 4 0 := joinBlocks b2725 b2726
  have b2728 : edgeBlock 13 137 4 16 := by decide +kernel
  have b2729 : edgeBlock 13 137 5 0 := joinBlocks b2727 b2728
  have b2730 : edgeBlock 13 137 5 32 := by decide +kernel
  have b2731 : edgeBlock 13 137 6 0 := joinBlocks b2729 b2730
  have b2732 : edgeBlock 13 137 6 64 := by decide +kernel
  have b2733 : edgeBlock 13 137 7 0 := joinBlocks b2731 b2732
  have b2734 : edgeBlock 13 137 7 128 := by decide +kernel
  have b2735 : edgeBlock 13 137 8 0 := joinBlocks b2733 b2734
  exact ⟨b2720, b2721, b2722, b2735⟩

set_option maxHeartbeats 0 in
private theorem grp171 : seedBlock 2 56 ∧ edgeBlock 13 139 0 0 ∧ edgeBlock 12 719 0 0 ∧ edgeBlock 11 4793 1 0 ∧ edgeBlock 11 4793 1 2 := by
  have b2736 : edgeBlock 13 137 8 256 := by decide +kernel
  have b2737 : edgeBlock 13 137 9 0 := joinBlocks grp170.2.2.2 b2736
  have b2738 : edgeBlock 13 137 9 512 := by decide +kernel
  have b2739 : edgeBlock 13 137 10 0 := joinBlocks b2737 b2738
  have b2740 : edgeBlock 13 137 10 1024 := by decide +kernel
  have b2741 : edgeBlock 13 137 11 0 := joinBlocks b2739 b2740
  have b2742 : edgeBlock 13 137 11 2048 := by decide +kernel
  have b2743 : edgeBlock 13 137 12 0 := joinBlocks b2741 b2742
  have b2744 : passed 14 137 := fromEdges (by decide +kernel) b2743
  have b2745 : seedBlock 0 59 := seedFromChild b2744
  have b2746 : seedBlock 1 58 := joinBlocks grp170.2.2.1 b2745
  have b2747 : seedBlock 2 56 := joinBlocks grp170.2.1 b2746
  have b2748 : edgeBlock 13 139 0 0 := by decide +kernel
  have b2749 : edgeBlock 12 719 0 0 := by decide +kernel
  have b2750 : edgeBlock 11 4793 1 0 := by decide +kernel
  have b2751 : edgeBlock 11 4793 1 2 := by decide +kernel
  exact ⟨b2747, b2748, b2749, b2750, b2751⟩

set_option maxHeartbeats 0 in
private theorem grp172 : edgeBlock 11 4793 9 0 ∧ edgeBlock 11 4793 9 512 := by
  have b2752 : edgeBlock 11 4793 2 0 := joinBlocks grp171.2.2.2.1 grp171.2.2.2.2
  have b2753 : edgeBlock 11 4793 2 4 := by decide +kernel
  have b2754 : edgeBlock 11 4793 3 0 := joinBlocks b2752 b2753
  have b2755 : edgeBlock 11 4793 3 8 := by decide +kernel
  have b2756 : edgeBlock 11 4793 4 0 := joinBlocks b2754 b2755
  have b2757 : edgeBlock 11 4793 4 16 := by decide +kernel
  have b2758 : edgeBlock 11 4793 5 0 := joinBlocks b2756 b2757
  have b2759 : edgeBlock 11 4793 5 32 := by decide +kernel
  have b2760 : edgeBlock 11 4793 6 0 := joinBlocks b2758 b2759
  have b2761 : edgeBlock 11 4793 6 64 := by decide +kernel
  have b2762 : edgeBlock 11 4793 7 0 := joinBlocks b2760 b2761
  have b2763 : edgeBlock 11 4793 7 128 := by decide +kernel
  have b2764 : edgeBlock 11 4793 8 0 := joinBlocks b2762 b2763
  have b2765 : edgeBlock 11 4793 8 256 := by decide +kernel
  have b2766 : edgeBlock 11 4793 9 0 := joinBlocks b2764 b2765
  have b2767 : edgeBlock 11 4793 9 512 := by decide +kernel
  exact ⟨b2766, b2767⟩

set_option maxHeartbeats 0 in
private theorem grp173 : edgeBlock 12 719 6 0 := by
  have b2768 : edgeBlock 11 4793 10 0 := joinBlocks grp172.1 grp172.2
  have b2769 : edgeBlock 11 4793 10 1024 := by decide +kernel
  have b2770 : edgeBlock 11 4793 11 0 := joinBlocks b2768 b2769
  have b2771 : passed 12 4793 := fromEdges (by decide +kernel) b2770
  have b2772 : edgeBlock 12 719 0 1 := fromChild (p := 4793) (by decide +kernel) b2771
  have b2773 : edgeBlock 12 719 1 0 := joinBlocks grp171.2.2.1 b2772
  have b2774 : edgeBlock 12 719 1 2 := by decide +kernel
  have b2775 : edgeBlock 12 719 2 0 := joinBlocks b2773 b2774
  have b2776 : edgeBlock 12 719 2 4 := by decide +kernel
  have b2777 : edgeBlock 12 719 3 0 := joinBlocks b2775 b2776
  have b2778 : edgeBlock 12 719 3 8 := by decide +kernel
  have b2779 : edgeBlock 12 719 4 0 := joinBlocks b2777 b2778
  have b2780 : edgeBlock 12 719 4 16 := by decide +kernel
  have b2781 : edgeBlock 12 719 5 0 := joinBlocks b2779 b2780
  have b2782 : edgeBlock 12 719 5 32 := by decide +kernel
  have b2783 : edgeBlock 12 719 6 0 := joinBlocks b2781 b2782
  exact b2783

set_option maxHeartbeats 0 in
private theorem grp174 : edgeBlock 13 139 1 0 ∧ edgeBlock 13 139 0 2 := by
  have b2784 : edgeBlock 12 719 6 64 := by decide +kernel
  have b2785 : edgeBlock 12 719 7 0 := joinBlocks grp173 b2784
  have b2786 : edgeBlock 12 719 7 128 := by decide +kernel
  have b2787 : edgeBlock 12 719 8 0 := joinBlocks b2785 b2786
  have b2788 : edgeBlock 12 719 8 256 := by decide +kernel
  have b2789 : edgeBlock 12 719 9 0 := joinBlocks b2787 b2788
  have b2790 : edgeBlock 12 719 9 512 := by decide +kernel
  have b2791 : edgeBlock 12 719 10 0 := joinBlocks b2789 b2790
  have b2792 : edgeBlock 12 719 10 1024 := by decide +kernel
  have b2793 : edgeBlock 12 719 11 0 := joinBlocks b2791 b2792
  have b2794 : edgeBlock 12 719 11 2048 := by decide +kernel
  have b2795 : edgeBlock 12 719 12 0 := joinBlocks b2793 b2794
  have b2796 : passed 13 719 := fromEdges (by decide +kernel) b2795
  have b2797 : edgeBlock 13 139 0 1 := fromChild (p := 719) (by decide +kernel) b2796
  have b2798 : edgeBlock 13 139 1 0 := joinBlocks grp171.2.1 b2797
  have b2799 : edgeBlock 13 139 0 2 := by decide +kernel
  exact ⟨b2798, b2799⟩

set_option maxHeartbeats 0 in
private theorem grp175 : edgeBlock 13 139 3 0 ∧ edgeBlock 13 139 3 8 := by
  have b2800 : edgeBlock 12 1277 9 0 := by decide +kernel
  have b2801 : edgeBlock 12 1277 9 512 := by decide +kernel
  have b2802 : edgeBlock 12 1277 10 0 := joinBlocks b2800 b2801
  have b2803 : edgeBlock 12 1277 10 1024 := by decide +kernel
  have b2804 : edgeBlock 12 1277 11 0 := joinBlocks b2802 b2803
  have b2805 : passed 13 1277 := fromEdges (by decide +kernel) b2804
  have b2806 : edgeBlock 13 139 0 3 := fromChild (p := 1277) (by decide +kernel) b2805
  have b2807 : edgeBlock 13 139 1 2 := joinBlocks grp174.2 b2806
  have b2808 : edgeBlock 13 139 2 0 := joinBlocks grp174.1 b2807
  have b2809 : edgeBlock 13 139 1 4 := by decide +kernel
  have b2810 : edgeBlock 13 139 0 6 := by decide +kernel
  have b2811 : edgeBlock 13 139 0 7 := fromChild (p := 2213) (by decide +kernel) grp100.1
  have b2812 : edgeBlock 13 139 1 6 := joinBlocks b2810 b2811
  have b2813 : edgeBlock 13 139 2 4 := joinBlocks b2809 b2812
  have b2814 : edgeBlock 13 139 3 0 := joinBlocks b2808 b2813
  have b2815 : edgeBlock 13 139 3 8 := by decide +kernel
  exact ⟨b2814, b2815⟩

set_option maxHeartbeats 0 in
private theorem grp176 : edgeBlock 13 139 10 0 ∧ edgeBlock 13 139 10 1024 := by
  have b2816 : edgeBlock 13 139 4 0 := joinBlocks grp175.1 grp175.2
  have b2817 : edgeBlock 13 139 3 16 := by decide +kernel
  have b2818 : edgeBlock 13 139 3 24 := by decide +kernel
  have b2819 : edgeBlock 13 139 4 16 := joinBlocks b2817 b2818
  have b2820 : edgeBlock 13 139 5 0 := joinBlocks b2816 b2819
  have b2821 : edgeBlock 13 139 5 32 := by decide +kernel
  have b2822 : edgeBlock 13 139 6 0 := joinBlocks b2820 b2821
  have b2823 : edgeBlock 13 139 6 64 := by decide +kernel
  have b2824 : edgeBlock 13 139 7 0 := joinBlocks b2822 b2823
  have b2825 : edgeBlock 13 139 7 128 := by decide +kernel
  have b2826 : edgeBlock 13 139 8 0 := joinBlocks b2824 b2825
  have b2827 : edgeBlock 13 139 8 256 := by decide +kernel
  have b2828 : edgeBlock 13 139 9 0 := joinBlocks b2826 b2827
  have b2829 : edgeBlock 13 139 9 512 := by decide +kernel
  have b2830 : edgeBlock 13 139 10 0 := joinBlocks b2828 b2829
  have b2831 : edgeBlock 13 139 10 1024 := by decide +kernel
  exact ⟨b2830, b2831⟩

set_option maxHeartbeats 0 in
private theorem grp177 : seedBlock 6 0 ∧ seedBlock 0 64 ∧ edgeBlock 13 149 2 0 ∧ edgeBlock 11 6709 2 0 := by
  have b2832 : edgeBlock 13 139 11 0 := joinBlocks grp176.1 grp176.2
  have b2833 : edgeBlock 13 139 11 2048 := by decide +kernel
  have b2834 : edgeBlock 13 139 12 0 := joinBlocks b2832 b2833
  have b2835 : passed 14 139 := fromEdges (by decide +kernel) b2834
  have b2836 : seedBlock 0 60 := seedFromChild b2835
  have b2837 : seedBlock 0 61 := by decide +kernel
  have b2838 : seedBlock 1 60 := joinBlocks b2836 b2837
  have b2839 : seedBlock 1 62 := by decide +kernel
  have b2840 : seedBlock 2 60 := joinBlocks b2838 b2839
  have b2841 : seedBlock 3 56 := joinBlocks grp171.1 b2840
  have b2842 : seedBlock 4 48 := joinBlocks grp170.1 b2841
  have b2843 : seedBlock 5 32 := joinBlocks grp169 b2842
  have b2844 : seedBlock 6 0 := joinBlocks grp133.1 b2843
  have b2845 : seedBlock 0 64 := by decide +kernel
  have b2846 : edgeBlock 13 149 2 0 := by decide +kernel
  have b2847 : edgeBlock 11 6709 2 0 := by decide +kernel
  exact ⟨b2844, b2845, b2846, b2847⟩

set_option maxHeartbeats 0 in
private theorem grp178 : edgeBlock 11 6709 10 0 := by
  have b2848 : edgeBlock 11 6709 2 4 := by decide +kernel
  have b2849 : edgeBlock 11 6709 3 0 := joinBlocks grp177.2.2.2 b2848
  have b2850 : edgeBlock 11 6709 3 8 := by decide +kernel
  have b2851 : edgeBlock 11 6709 4 0 := joinBlocks b2849 b2850
  have b2852 : edgeBlock 11 6709 4 16 := by decide +kernel
  have b2853 : edgeBlock 11 6709 5 0 := joinBlocks b2851 b2852
  have b2854 : edgeBlock 11 6709 5 32 := by decide +kernel
  have b2855 : edgeBlock 11 6709 6 0 := joinBlocks b2853 b2854
  have b2856 : edgeBlock 11 6709 6 64 := by decide +kernel
  have b2857 : edgeBlock 11 6709 7 0 := joinBlocks b2855 b2856
  have b2858 : edgeBlock 11 6709 7 128 := by decide +kernel
  have b2859 : edgeBlock 11 6709 8 0 := joinBlocks b2857 b2858
  have b2860 : edgeBlock 11 6709 8 256 := by decide +kernel
  have b2861 : edgeBlock 11 6709 9 0 := joinBlocks b2859 b2860
  have b2862 : edgeBlock 11 6709 9 512 := by decide +kernel
  have b2863 : edgeBlock 11 6709 10 0 := joinBlocks b2861 b2862
  exact b2863

set_option maxHeartbeats 0 in
private theorem grp179 : edgeBlock 12 1103 0 0 ∧ passed 12 4751 := by
  have b2864 : edgeBlock 11 6709 10 1024 := by decide +kernel
  have b2865 : edgeBlock 11 6709 11 0 := joinBlocks grp178 b2864
  have b2866 : passed 12 6709 := fromEdges (by decide +kernel) b2865
  have b2867 : edgeBlock 12 1103 0 0 := fromChild (p := 6709) (by decide +kernel) b2866
  have b2868 : edgeBlock 11 4751 6 0 := by decide +kernel
  have b2869 : edgeBlock 11 4751 6 64 := by decide +kernel
  have b2870 : edgeBlock 11 4751 7 0 := joinBlocks b2868 b2869
  have b2871 : edgeBlock 11 4751 7 128 := by decide +kernel
  have b2872 : edgeBlock 11 4751 8 0 := joinBlocks b2870 b2871
  have b2873 : edgeBlock 11 4751 8 256 := by decide +kernel
  have b2874 : edgeBlock 11 4751 9 0 := joinBlocks b2872 b2873
  have b2875 : edgeBlock 11 4751 9 512 := by decide +kernel
  have b2876 : edgeBlock 11 4751 10 0 := joinBlocks b2874 b2875
  have b2877 : edgeBlock 11 4751 10 1024 := by decide +kernel
  have b2878 : edgeBlock 11 4751 11 0 := joinBlocks b2876 b2877
  have b2879 : passed 12 4751 := fromEdges (by decide +kernel) b2878
  exact ⟨b2867, b2879⟩

set_option maxHeartbeats 0 in
private theorem grp180 : edgeBlock 12 1103 8 0 := by
  have b2880 : edgeBlock 12 1103 0 1 := fromChild (p := 4751) (by decide +kernel) grp179.2
  have b2881 : edgeBlock 12 1103 1 0 := joinBlocks grp179.1 b2880
  have b2882 : edgeBlock 12 1103 1 2 := by decide +kernel
  have b2883 : edgeBlock 12 1103 2 0 := joinBlocks b2881 b2882
  have b2884 : edgeBlock 12 1103 2 4 := by decide +kernel
  have b2885 : edgeBlock 12 1103 3 0 := joinBlocks b2883 b2884
  have b2886 : edgeBlock 12 1103 3 8 := by decide +kernel
  have b2887 : edgeBlock 12 1103 4 0 := joinBlocks b2885 b2886
  have b2888 : edgeBlock 12 1103 4 16 := by decide +kernel
  have b2889 : edgeBlock 12 1103 5 0 := joinBlocks b2887 b2888
  have b2890 : edgeBlock 12 1103 5 32 := by decide +kernel
  have b2891 : edgeBlock 12 1103 6 0 := joinBlocks b2889 b2890
  have b2892 : edgeBlock 12 1103 6 64 := by decide +kernel
  have b2893 : edgeBlock 12 1103 7 0 := joinBlocks b2891 b2892
  have b2894 : edgeBlock 12 1103 7 128 := by decide +kernel
  have b2895 : edgeBlock 12 1103 8 0 := joinBlocks b2893 b2894
  exact b2895

set_option maxHeartbeats 0 in
private theorem grp181 : edgeBlock 13 149 4 0 ∧ edgeBlock 13 149 4 16 := by
  have b2896 : edgeBlock 12 1103 8 256 := by decide +kernel
  have b2897 : edgeBlock 12 1103 9 0 := joinBlocks grp180 b2896
  have b2898 : edgeBlock 12 1103 9 512 := by decide +kernel
  have b2899 : edgeBlock 12 1103 10 0 := joinBlocks b2897 b2898
  have b2900 : edgeBlock 12 1103 10 1024 := by decide +kernel
  have b2901 : edgeBlock 12 1103 11 0 := joinBlocks b2899 b2900
  have b2902 : passed 13 1103 := fromEdges (by decide +kernel) b2901
  have b2903 : edgeBlock 13 149 0 4 := fromChild (p := 1103) (by decide +kernel) b2902
  have b2904 : edgeBlock 13 149 0 5 := by decide +kernel
  have b2905 : edgeBlock 13 149 1 4 := joinBlocks b2903 b2904
  have b2906 : edgeBlock 13 149 1 6 := by decide +kernel
  have b2907 : edgeBlock 13 149 2 4 := joinBlocks b2905 b2906
  have b2908 : edgeBlock 13 149 3 0 := joinBlocks grp177.2.2.1 b2907
  have b2909 : edgeBlock 13 149 3 8 := by decide +kernel
  have b2910 : edgeBlock 13 149 4 0 := joinBlocks b2908 b2909
  have b2911 : edgeBlock 13 149 4 16 := by decide +kernel
  exact ⟨b2910, b2911⟩

set_option maxHeartbeats 0 in
private theorem grp182 : passed 14 149 := by
  have b2912 : edgeBlock 13 149 5 0 := joinBlocks grp181.1 grp181.2
  have b2913 : edgeBlock 13 149 5 32 := by decide +kernel
  have b2914 : edgeBlock 13 149 6 0 := joinBlocks b2912 b2913
  have b2915 : edgeBlock 13 149 6 64 := by decide +kernel
  have b2916 : edgeBlock 13 149 7 0 := joinBlocks b2914 b2915
  have b2917 : edgeBlock 13 149 7 128 := by decide +kernel
  have b2918 : edgeBlock 13 149 8 0 := joinBlocks b2916 b2917
  have b2919 : edgeBlock 13 149 8 256 := by decide +kernel
  have b2920 : edgeBlock 13 149 9 0 := joinBlocks b2918 b2919
  have b2921 : edgeBlock 13 149 9 512 := by decide +kernel
  have b2922 : edgeBlock 13 149 10 0 := joinBlocks b2920 b2921
  have b2923 : edgeBlock 13 149 10 1024 := by decide +kernel
  have b2924 : edgeBlock 13 149 11 0 := joinBlocks b2922 b2923
  have b2925 : edgeBlock 13 149 11 2048 := by decide +kernel
  have b2926 : edgeBlock 13 149 12 0 := joinBlocks b2924 b2925
  have b2927 : passed 14 149 := fromEdges (by decide +kernel) b2926
  exact b2927

set_option maxHeartbeats 0 in
private theorem grp183 : seedBlock 2 64 ∧ seedBlock 0 68 ∧ edgeBlock 12 547 1 0 ∧ edgeBlock 12 547 0 2 ∧ edgeBlock 9 79349 9 0 := by
  have b2928 : seedBlock 0 65 := seedFromChild grp182
  have b2929 : seedBlock 1 64 := joinBlocks grp177.2.1 b2928
  have b2930 : seedBlock 1 66 := by decide +kernel
  have b2931 : seedBlock 2 64 := joinBlocks b2929 b2930
  have b2932 : seedBlock 0 68 := by decide +kernel
  have b2933 : edgeBlock 12 547 1 0 := by decide +kernel
  have b2934 : edgeBlock 12 547 0 2 := by decide +kernel
  have b2935 : edgeBlock 9 79349 5 0 := by decide +kernel
  have b2936 : edgeBlock 9 79349 5 32 := by decide +kernel
  have b2937 : edgeBlock 9 79349 6 0 := joinBlocks b2935 b2936
  have b2938 : edgeBlock 9 79349 6 64 := by decide +kernel
  have b2939 : edgeBlock 9 79349 7 0 := joinBlocks b2937 b2938
  have b2940 : edgeBlock 9 79349 7 128 := by decide +kernel
  have b2941 : edgeBlock 9 79349 8 0 := joinBlocks b2939 b2940
  have b2942 : edgeBlock 9 79349 8 256 := by decide +kernel
  have b2943 : edgeBlock 9 79349 9 0 := joinBlocks b2941 b2942
  exact ⟨b2931, b2932, b2933, b2934, b2943⟩

set_option maxHeartbeats 0 in
private theorem grp184 : edgeBlock 10 17989 5 0 := by
  have b2944 : edgeBlock 9 79349 9 512 := by decide +kernel
  have b2945 : edgeBlock 9 79349 10 0 := joinBlocks grp183.2.2.2.2 b2944
  have b2946 : edgeBlock 9 79349 10 1024 := by decide +kernel
  have b2947 : edgeBlock 9 79349 11 0 := joinBlocks b2945 b2946
  have b2948 : passed 10 79349 := fromEdges (by decide +kernel) b2947
  have b2949 : edgeBlock 10 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b2948
  have b2950 : edgeBlock 10 17989 0 1 := by decide +kernel
  have b2951 : edgeBlock 10 17989 1 0 := joinBlocks b2949 b2950
  have b2952 : edgeBlock 10 17989 1 2 := by decide +kernel
  have b2953 : edgeBlock 10 17989 2 0 := joinBlocks b2951 b2952
  have b2954 : edgeBlock 10 17989 2 4 := by decide +kernel
  have b2955 : edgeBlock 10 17989 3 0 := joinBlocks b2953 b2954
  have b2956 : edgeBlock 10 17989 3 8 := by decide +kernel
  have b2957 : edgeBlock 10 17989 4 0 := joinBlocks b2955 b2956
  have b2958 : edgeBlock 10 17989 4 16 := by decide +kernel
  have b2959 : edgeBlock 10 17989 5 0 := joinBlocks b2957 b2958
  exact b2959

set_option maxHeartbeats 0 in
private theorem grp185 : edgeBlock 11 4157 1 0 := by
  have b2960 : edgeBlock 10 17989 5 32 := by decide +kernel
  have b2961 : edgeBlock 10 17989 6 0 := joinBlocks grp184 b2960
  have b2962 : edgeBlock 10 17989 6 64 := by decide +kernel
  have b2963 : edgeBlock 10 17989 7 0 := joinBlocks b2961 b2962
  have b2964 : edgeBlock 10 17989 7 128 := by decide +kernel
  have b2965 : edgeBlock 10 17989 8 0 := joinBlocks b2963 b2964
  have b2966 : edgeBlock 10 17989 8 256 := by decide +kernel
  have b2967 : edgeBlock 10 17989 9 0 := joinBlocks b2965 b2966
  have b2968 : edgeBlock 10 17989 9 512 := by decide +kernel
  have b2969 : edgeBlock 10 17989 10 0 := joinBlocks b2967 b2968
  have b2970 : edgeBlock 10 17989 10 1024 := by decide +kernel
  have b2971 : edgeBlock 10 17989 11 0 := joinBlocks b2969 b2970
  have b2972 : passed 11 17989 := fromEdges (by decide +kernel) b2971
  have b2973 : edgeBlock 11 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b2972
  have b2974 : edgeBlock 11 4157 0 1 := by decide +kernel
  have b2975 : edgeBlock 11 4157 1 0 := joinBlocks b2973 b2974
  exact b2975

set_option maxHeartbeats 0 in
private theorem grp186 : edgeBlock 11 4157 9 0 := by
  have b2976 : edgeBlock 11 4157 1 2 := by decide +kernel
  have b2977 : edgeBlock 11 4157 2 0 := joinBlocks grp185 b2976
  have b2978 : edgeBlock 11 4157 2 4 := by decide +kernel
  have b2979 : edgeBlock 11 4157 3 0 := joinBlocks b2977 b2978
  have b2980 : edgeBlock 11 4157 3 8 := by decide +kernel
  have b2981 : edgeBlock 11 4157 4 0 := joinBlocks b2979 b2980
  have b2982 : edgeBlock 11 4157 4 16 := by decide +kernel
  have b2983 : edgeBlock 11 4157 5 0 := joinBlocks b2981 b2982
  have b2984 : edgeBlock 11 4157 5 32 := by decide +kernel
  have b2985 : edgeBlock 11 4157 6 0 := joinBlocks b2983 b2984
  have b2986 : edgeBlock 11 4157 6 64 := by decide +kernel
  have b2987 : edgeBlock 11 4157 7 0 := joinBlocks b2985 b2986
  have b2988 : edgeBlock 11 4157 7 128 := by decide +kernel
  have b2989 : edgeBlock 11 4157 8 0 := joinBlocks b2987 b2988
  have b2990 : edgeBlock 11 4157 8 256 := by decide +kernel
  have b2991 : edgeBlock 11 4157 9 0 := joinBlocks b2989 b2990
  exact b2991

set_option maxHeartbeats 0 in
private theorem grp187 : edgeBlock 12 547 5 0 := by
  have b2992 : edgeBlock 11 4157 9 512 := by decide +kernel
  have b2993 : edgeBlock 11 4157 10 0 := joinBlocks grp186 b2992
  have b2994 : edgeBlock 11 4157 10 1024 := by decide +kernel
  have b2995 : edgeBlock 11 4157 11 0 := joinBlocks b2993 b2994
  have b2996 : passed 12 4157 := fromEdges (by decide +kernel) b2995
  have b2997 : edgeBlock 12 547 0 3 := fromChild (p := 4157) (by decide +kernel) b2996
  have b2998 : edgeBlock 12 547 1 2 := joinBlocks grp183.2.2.2.1 b2997
  have b2999 : edgeBlock 12 547 2 0 := joinBlocks grp183.2.2.1 b2998
  have b3000 : edgeBlock 12 547 2 4 := by decide +kernel
  have b3001 : edgeBlock 12 547 3 0 := joinBlocks b2999 b3000
  have b3002 : edgeBlock 12 547 3 8 := by decide +kernel
  have b3003 : edgeBlock 12 547 4 0 := joinBlocks b3001 b3002
  have b3004 : edgeBlock 12 547 3 16 := by decide +kernel
  have b3005 : edgeBlock 12 547 3 24 := by decide +kernel
  have b3006 : edgeBlock 12 547 4 16 := joinBlocks b3004 b3005
  have b3007 : edgeBlock 12 547 5 0 := joinBlocks b3003 b3006
  exact b3007

set_option maxHeartbeats 0 in
private theorem grp188 : edgeBlock 13 157 0 0 := by
  have b3008 : edgeBlock 12 547 5 32 := by decide +kernel
  have b3009 : edgeBlock 12 547 6 0 := joinBlocks grp187 b3008
  have b3010 : edgeBlock 12 547 6 64 := by decide +kernel
  have b3011 : edgeBlock 12 547 7 0 := joinBlocks b3009 b3010
  have b3012 : edgeBlock 12 547 7 128 := by decide +kernel
  have b3013 : edgeBlock 12 547 8 0 := joinBlocks b3011 b3012
  have b3014 : edgeBlock 12 547 8 256 := by decide +kernel
  have b3015 : edgeBlock 12 547 9 0 := joinBlocks b3013 b3014
  have b3016 : edgeBlock 12 547 9 512 := by decide +kernel
  have b3017 : edgeBlock 12 547 10 0 := joinBlocks b3015 b3016
  have b3018 : edgeBlock 12 547 10 1024 := by decide +kernel
  have b3019 : edgeBlock 12 547 11 0 := joinBlocks b3017 b3018
  have b3020 : edgeBlock 12 547 11 2048 := by decide +kernel
  have b3021 : edgeBlock 12 547 12 0 := joinBlocks b3019 b3020
  have b3022 : passed 13 547 := fromEdges (by decide +kernel) b3021
  have b3023 : edgeBlock 13 157 0 0 := fromChild (p := 547) (by decide +kernel) b3022
  exact b3023

set_option maxHeartbeats 0 in
private theorem grp189 : edgeBlock 13 157 1 0 ∧ edgeBlock 13 157 0 2 ∧ edgeBlock 12 2027 10 0 := by
  have b3024 : edgeBlock 13 157 0 1 := by decide +kernel
  have b3025 : edgeBlock 13 157 1 0 := joinBlocks grp188 b3024
  have b3026 : edgeBlock 13 157 0 2 := by decide +kernel
  have b3027 : edgeBlock 12 2027 4 0 := by decide +kernel
  have b3028 : edgeBlock 12 2027 4 16 := by decide +kernel
  have b3029 : edgeBlock 12 2027 5 0 := joinBlocks b3027 b3028
  have b3030 : edgeBlock 12 2027 5 32 := by decide +kernel
  have b3031 : edgeBlock 12 2027 6 0 := joinBlocks b3029 b3030
  have b3032 : edgeBlock 12 2027 6 64 := by decide +kernel
  have b3033 : edgeBlock 12 2027 7 0 := joinBlocks b3031 b3032
  have b3034 : edgeBlock 12 2027 7 128 := by decide +kernel
  have b3035 : edgeBlock 12 2027 8 0 := joinBlocks b3033 b3034
  have b3036 : edgeBlock 12 2027 8 256 := by decide +kernel
  have b3037 : edgeBlock 12 2027 9 0 := joinBlocks b3035 b3036
  have b3038 : edgeBlock 12 2027 9 512 := by decide +kernel
  have b3039 : edgeBlock 12 2027 10 0 := joinBlocks b3037 b3038
  exact ⟨b3025, b3026, b3039⟩

set_option maxHeartbeats 0 in
private theorem grp190 : edgeBlock 13 157 2 0 ∧ edgeBlock 12 1279 8 0 ∧ edgeBlock 12 1279 8 256 := by
  have b3040 : edgeBlock 12 2027 10 1024 := by decide +kernel
  have b3041 : edgeBlock 12 2027 11 0 := joinBlocks grp189.2.2 b3040
  have b3042 : passed 13 2027 := fromEdges (by decide +kernel) b3041
  have b3043 : edgeBlock 13 157 0 3 := fromChild (p := 2027) (by decide +kernel) b3042
  have b3044 : edgeBlock 13 157 1 2 := joinBlocks grp189.2.1 b3043
  have b3045 : edgeBlock 13 157 2 0 := joinBlocks grp189.1 b3044
  have b3046 : edgeBlock 12 1279 4 0 := by decide +kernel
  have b3047 : edgeBlock 12 1279 4 16 := by decide +kernel
  have b3048 : edgeBlock 12 1279 5 0 := joinBlocks b3046 b3047
  have b3049 : edgeBlock 12 1279 5 32 := by decide +kernel
  have b3050 : edgeBlock 12 1279 6 0 := joinBlocks b3048 b3049
  have b3051 : edgeBlock 12 1279 6 64 := by decide +kernel
  have b3052 : edgeBlock 12 1279 7 0 := joinBlocks b3050 b3051
  have b3053 : edgeBlock 12 1279 7 128 := by decide +kernel
  have b3054 : edgeBlock 12 1279 8 0 := joinBlocks b3052 b3053
  have b3055 : edgeBlock 12 1279 8 256 := by decide +kernel
  exact ⟨b3045, b3054, b3055⟩

set_option maxHeartbeats 0 in
private theorem grp191 : edgeBlock 13 157 5 0 := by
  have b3056 : edgeBlock 12 1279 9 0 := joinBlocks grp190.2.1 grp190.2.2
  have b3057 : edgeBlock 12 1279 9 512 := by decide +kernel
  have b3058 : edgeBlock 12 1279 10 0 := joinBlocks b3056 b3057
  have b3059 : edgeBlock 12 1279 10 1024 := by decide +kernel
  have b3060 : edgeBlock 12 1279 11 0 := joinBlocks b3058 b3059
  have b3061 : passed 13 1279 := fromEdges (by decide +kernel) b3060
  have b3062 : edgeBlock 13 157 0 4 := fromChild (p := 1279) (by decide +kernel) b3061
  have b3063 : edgeBlock 13 157 0 5 := by decide +kernel
  have b3064 : edgeBlock 13 157 1 4 := joinBlocks b3062 b3063
  have b3065 : edgeBlock 13 157 1 6 := by decide +kernel
  have b3066 : edgeBlock 13 157 2 4 := joinBlocks b3064 b3065
  have b3067 : edgeBlock 13 157 3 0 := joinBlocks grp190.1 b3066
  have b3068 : edgeBlock 13 157 3 8 := by decide +kernel
  have b3069 : edgeBlock 13 157 4 0 := joinBlocks b3067 b3068
  have b3070 : edgeBlock 13 157 4 16 := by decide +kernel
  have b3071 : edgeBlock 13 157 5 0 := joinBlocks b3069 b3070
  exact b3071

set_option maxHeartbeats 0 in
private theorem grp192 : seedBlock 0 69 := by
  have b3072 : edgeBlock 13 157 5 32 := by decide +kernel
  have b3073 : edgeBlock 13 157 6 0 := joinBlocks grp191 b3072
  have b3074 : edgeBlock 13 157 6 64 := by decide +kernel
  have b3075 : edgeBlock 13 157 7 0 := joinBlocks b3073 b3074
  have b3076 : edgeBlock 13 157 7 128 := by decide +kernel
  have b3077 : edgeBlock 13 157 8 0 := joinBlocks b3075 b3076
  have b3078 : edgeBlock 13 157 8 256 := by decide +kernel
  have b3079 : edgeBlock 13 157 9 0 := joinBlocks b3077 b3078
  have b3080 : edgeBlock 13 157 9 512 := by decide +kernel
  have b3081 : edgeBlock 13 157 10 0 := joinBlocks b3079 b3080
  have b3082 : edgeBlock 13 157 10 1024 := by decide +kernel
  have b3083 : edgeBlock 13 157 11 0 := joinBlocks b3081 b3082
  have b3084 : edgeBlock 13 157 11 2048 := by decide +kernel
  have b3085 : edgeBlock 13 157 12 0 := joinBlocks b3083 b3084
  have b3086 : passed 14 157 := fromEdges (by decide +kernel) b3085
  have b3087 : seedBlock 0 69 := seedFromChild b3086
  exact b3087

set_option maxHeartbeats 0 in
private theorem grp193 : seedBlock 4 64 ∧ edgeBlock 12 1019 0 0 ∧ edgeBlock 11 6011 0 0 ∧ edgeBlock 10 47653 8 0 ∧ edgeBlock 10 47653 8 256 := by
  have b3088 : seedBlock 1 68 := joinBlocks grp183.2.1 grp192
  have b3089 : seedBlock 1 70 := by decide +kernel
  have b3090 : seedBlock 2 68 := joinBlocks b3088 b3089
  have b3091 : seedBlock 3 64 := joinBlocks grp183.1 b3090
  have b3092 : seedBlock 3 72 := by decide +kernel
  have b3093 : seedBlock 4 64 := joinBlocks b3091 b3092
  have b3094 : edgeBlock 12 1019 0 0 := by decide +kernel
  have b3095 : edgeBlock 10 29527 9 0 := by decide +kernel
  have b3096 : edgeBlock 10 29527 9 512 := by decide +kernel
  have b3097 : edgeBlock 10 29527 10 0 := joinBlocks b3095 b3096
  have b3098 : edgeBlock 10 29527 10 1024 := by decide +kernel
  have b3099 : edgeBlock 10 29527 11 0 := joinBlocks b3097 b3098
  have b3100 : passed 11 29527 := fromEdges (by decide +kernel) b3099
  have b3101 : edgeBlock 11 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b3100
  have b3102 : edgeBlock 10 47653 8 0 := by decide +kernel
  have b3103 : edgeBlock 10 47653 8 256 := by decide +kernel
  exact ⟨b3093, b3094, b3101, b3102, b3103⟩

set_option maxHeartbeats 0 in
private theorem grp194 : edgeBlock 11 6011 6 0 := by
  have b3104 : edgeBlock 10 47653 9 0 := joinBlocks grp193.2.2.2.1 grp193.2.2.2.2
  have b3105 : edgeBlock 10 47653 9 512 := by decide +kernel
  have b3106 : edgeBlock 10 47653 10 0 := joinBlocks b3104 b3105
  have b3107 : passed 11 47653 := fromEdges (by decide +kernel) b3106
  have b3108 : edgeBlock 11 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b3107
  have b3109 : edgeBlock 11 6011 1 0 := joinBlocks grp193.2.2.1 b3108
  have b3110 : edgeBlock 11 6011 1 2 := by decide +kernel
  have b3111 : edgeBlock 11 6011 2 0 := joinBlocks b3109 b3110
  have b3112 : edgeBlock 11 6011 2 4 := by decide +kernel
  have b3113 : edgeBlock 11 6011 3 0 := joinBlocks b3111 b3112
  have b3114 : edgeBlock 11 6011 3 8 := by decide +kernel
  have b3115 : edgeBlock 11 6011 4 0 := joinBlocks b3113 b3114
  have b3116 : edgeBlock 11 6011 4 16 := by decide +kernel
  have b3117 : edgeBlock 11 6011 5 0 := joinBlocks b3115 b3116
  have b3118 : edgeBlock 11 6011 5 32 := by decide +kernel
  have b3119 : edgeBlock 11 6011 6 0 := joinBlocks b3117 b3118
  exact b3119

set_option maxHeartbeats 0 in
private theorem grp195 : edgeBlock 12 1019 2 0 ∧ edgeBlock 12 1019 2 4 := by
  have b3120 : edgeBlock 11 6011 6 64 := by decide +kernel
  have b3121 : edgeBlock 11 6011 7 0 := joinBlocks grp194 b3120
  have b3122 : edgeBlock 11 6011 7 128 := by decide +kernel
  have b3123 : edgeBlock 11 6011 8 0 := joinBlocks b3121 b3122
  have b3124 : edgeBlock 11 6011 8 256 := by decide +kernel
  have b3125 : edgeBlock 11 6011 9 0 := joinBlocks b3123 b3124
  have b3126 : edgeBlock 11 6011 9 512 := by decide +kernel
  have b3127 : edgeBlock 11 6011 10 0 := joinBlocks b3125 b3126
  have b3128 : edgeBlock 11 6011 10 1024 := by decide +kernel
  have b3129 : edgeBlock 11 6011 11 0 := joinBlocks b3127 b3128
  have b3130 : passed 12 6011 := fromEdges (by decide +kernel) b3129
  have b3131 : edgeBlock 12 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b3130
  have b3132 : edgeBlock 12 1019 1 0 := joinBlocks grp193.2.1 b3131
  have b3133 : edgeBlock 12 1019 1 2 := by decide +kernel
  have b3134 : edgeBlock 12 1019 2 0 := joinBlocks b3132 b3133
  have b3135 : edgeBlock 12 1019 2 4 := by decide +kernel
  exact ⟨b3134, b3135⟩

set_option maxHeartbeats 0 in
private theorem grp196 : edgeBlock 12 1019 10 0 ∧ edgeBlock 12 1019 10 1024 := by
  have b3136 : edgeBlock 12 1019 3 0 := joinBlocks grp195.1 grp195.2
  have b3137 : edgeBlock 12 1019 3 8 := by decide +kernel
  have b3138 : edgeBlock 12 1019 4 0 := joinBlocks b3136 b3137
  have b3139 : edgeBlock 12 1019 4 16 := by decide +kernel
  have b3140 : edgeBlock 12 1019 5 0 := joinBlocks b3138 b3139
  have b3141 : edgeBlock 12 1019 5 32 := by decide +kernel
  have b3142 : edgeBlock 12 1019 6 0 := joinBlocks b3140 b3141
  have b3143 : edgeBlock 12 1019 6 64 := by decide +kernel
  have b3144 : edgeBlock 12 1019 7 0 := joinBlocks b3142 b3143
  have b3145 : edgeBlock 12 1019 7 128 := by decide +kernel
  have b3146 : edgeBlock 12 1019 8 0 := joinBlocks b3144 b3145
  have b3147 : edgeBlock 12 1019 8 256 := by decide +kernel
  have b3148 : edgeBlock 12 1019 9 0 := joinBlocks b3146 b3147
  have b3149 : edgeBlock 12 1019 9 512 := by decide +kernel
  have b3150 : edgeBlock 12 1019 10 0 := joinBlocks b3148 b3149
  have b3151 : edgeBlock 12 1019 10 1024 := by decide +kernel
  exact ⟨b3150, b3151⟩

set_option maxHeartbeats 0 in
private theorem grp197 : edgeBlock 13 179 5 0 ∧ edgeBlock 13 179 5 32 := by
  have b3152 : edgeBlock 12 1019 11 0 := joinBlocks grp196.1 grp196.2
  have b3153 : edgeBlock 12 1019 11 2048 := by decide +kernel
  have b3154 : edgeBlock 12 1019 12 0 := joinBlocks b3152 b3153
  have b3155 : passed 13 1019 := fromEdges (by decide +kernel) b3154
  have b3156 : edgeBlock 13 179 0 0 := fromChild (p := 1019) (by decide +kernel) b3155
  have b3157 : edgeBlock 13 179 0 1 := by decide +kernel
  have b3158 : edgeBlock 13 179 1 0 := joinBlocks b3156 b3157
  have b3159 : edgeBlock 13 179 1 2 := by decide +kernel
  have b3160 : edgeBlock 13 179 2 0 := joinBlocks b3158 b3159
  have b3161 : edgeBlock 13 179 2 4 := by decide +kernel
  have b3162 : edgeBlock 13 179 3 0 := joinBlocks b3160 b3161
  have b3163 : edgeBlock 13 179 3 8 := by decide +kernel
  have b3164 : edgeBlock 13 179 4 0 := joinBlocks b3162 b3163
  have b3165 : edgeBlock 13 179 4 16 := by decide +kernel
  have b3166 : edgeBlock 13 179 5 0 := joinBlocks b3164 b3165
  have b3167 : edgeBlock 13 179 5 32 := by decide +kernel
  exact ⟨b3166, b3167⟩

set_option maxHeartbeats 0 in
private theorem grp198 : seedBlock 0 80 ∧ seedBlock 0 81 := by
  have b3168 : edgeBlock 13 179 6 0 := joinBlocks grp197.1 grp197.2
  have b3169 : edgeBlock 13 179 6 64 := by decide +kernel
  have b3170 : edgeBlock 13 179 7 0 := joinBlocks b3168 b3169
  have b3171 : edgeBlock 13 179 7 128 := by decide +kernel
  have b3172 : edgeBlock 13 179 8 0 := joinBlocks b3170 b3171
  have b3173 : edgeBlock 13 179 8 256 := by decide +kernel
  have b3174 : edgeBlock 13 179 9 0 := joinBlocks b3172 b3173
  have b3175 : edgeBlock 13 179 9 512 := by decide +kernel
  have b3176 : edgeBlock 13 179 10 0 := joinBlocks b3174 b3175
  have b3177 : edgeBlock 13 179 10 1024 := by decide +kernel
  have b3178 : edgeBlock 13 179 11 0 := joinBlocks b3176 b3177
  have b3179 : edgeBlock 13 179 11 2048 := by decide +kernel
  have b3180 : edgeBlock 13 179 12 0 := joinBlocks b3178 b3179
  have b3181 : passed 14 179 := fromEdges (by decide +kernel) b3180
  have b3182 : seedBlock 0 80 := seedFromChild b3181
  have b3183 : seedBlock 0 81 := by decide +kernel
  exact ⟨b3182, b3183⟩

set_option maxHeartbeats 0 in
private theorem grp199 : seedBlock 2 80 ∧ seedBlock 1 84 ∧ edgeBlock 12 887 8 0 ∧ edgeBlock 12 887 8 256 := by
  have b3184 : seedBlock 1 80 := joinBlocks grp198.1 grp198.2
  have b3185 : seedBlock 1 82 := by decide +kernel
  have b3186 : seedBlock 2 80 := joinBlocks b3184 b3185
  have b3187 : seedBlock 1 84 := by decide +kernel
  have b3188 : edgeBlock 12 887 3 0 := by decide +kernel
  have b3189 : edgeBlock 12 887 3 8 := by decide +kernel
  have b3190 : edgeBlock 12 887 4 0 := joinBlocks b3188 b3189
  have b3191 : edgeBlock 12 887 4 16 := by decide +kernel
  have b3192 : edgeBlock 12 887 5 0 := joinBlocks b3190 b3191
  have b3193 : edgeBlock 12 887 5 32 := by decide +kernel
  have b3194 : edgeBlock 12 887 6 0 := joinBlocks b3192 b3193
  have b3195 : edgeBlock 12 887 6 64 := by decide +kernel
  have b3196 : edgeBlock 12 887 7 0 := joinBlocks b3194 b3195
  have b3197 : edgeBlock 12 887 7 128 := by decide +kernel
  have b3198 : edgeBlock 12 887 8 0 := joinBlocks b3196 b3197
  have b3199 : edgeBlock 12 887 8 256 := by decide +kernel
  exact ⟨b3186, b3187, b3198, b3199⟩

set_option maxHeartbeats 0 in
private theorem grp200 : edgeBlock 13 191 3 0 ∧ edgeBlock 13 191 3 8 := by
  have b3200 : edgeBlock 12 887 9 0 := joinBlocks grp199.2.2.1 grp199.2.2.2
  have b3201 : edgeBlock 12 887 9 512 := by decide +kernel
  have b3202 : edgeBlock 12 887 10 0 := joinBlocks b3200 b3201
  have b3203 : edgeBlock 12 887 10 1024 := by decide +kernel
  have b3204 : edgeBlock 12 887 11 0 := joinBlocks b3202 b3203
  have b3205 : edgeBlock 12 887 11 2048 := by decide +kernel
  have b3206 : edgeBlock 12 887 12 0 := joinBlocks b3204 b3205
  have b3207 : passed 13 887 := fromEdges (by decide +kernel) b3206
  have b3208 : edgeBlock 13 191 0 0 := fromChild (p := 887) (by decide +kernel) b3207
  have b3209 : edgeBlock 13 191 0 1 := by decide +kernel
  have b3210 : edgeBlock 13 191 1 0 := joinBlocks b3208 b3209
  have b3211 : edgeBlock 13 191 1 2 := by decide +kernel
  have b3212 : edgeBlock 13 191 2 0 := joinBlocks b3210 b3211
  have b3213 : edgeBlock 13 191 2 4 := by decide +kernel
  have b3214 : edgeBlock 13 191 3 0 := joinBlocks b3212 b3213
  have b3215 : edgeBlock 13 191 3 8 := by decide +kernel
  exact ⟨b3214, b3215⟩

set_option maxHeartbeats 0 in
private theorem grp201 : edgeBlock 13 191 11 0 ∧ edgeBlock 13 191 11 2048 := by
  have b3216 : edgeBlock 13 191 4 0 := joinBlocks grp200.1 grp200.2
  have b3217 : edgeBlock 13 191 4 16 := by decide +kernel
  have b3218 : edgeBlock 13 191 5 0 := joinBlocks b3216 b3217
  have b3219 : edgeBlock 13 191 5 32 := by decide +kernel
  have b3220 : edgeBlock 13 191 6 0 := joinBlocks b3218 b3219
  have b3221 : edgeBlock 13 191 6 64 := by decide +kernel
  have b3222 : edgeBlock 13 191 7 0 := joinBlocks b3220 b3221
  have b3223 : edgeBlock 13 191 7 128 := by decide +kernel
  have b3224 : edgeBlock 13 191 8 0 := joinBlocks b3222 b3223
  have b3225 : edgeBlock 13 191 8 256 := by decide +kernel
  have b3226 : edgeBlock 13 191 9 0 := joinBlocks b3224 b3225
  have b3227 : edgeBlock 13 191 9 512 := by decide +kernel
  have b3228 : edgeBlock 13 191 10 0 := joinBlocks b3226 b3227
  have b3229 : edgeBlock 13 191 10 1024 := by decide +kernel
  have b3230 : edgeBlock 13 191 11 0 := joinBlocks b3228 b3229
  have b3231 : edgeBlock 13 191 11 2048 := by decide +kernel
  exact ⟨b3230, b3231⟩

set_option maxHeartbeats 0 in
private theorem grp202 : seedBlock 5 64 ∧ edgeBlock 13 211 5 0 ∧ edgeBlock 13 211 5 32 := by
  have b3232 : edgeBlock 13 191 12 0 := joinBlocks grp201.1 grp201.2
  have b3233 : passed 14 191 := fromEdges (by decide +kernel) b3232
  have b3234 : seedBlock 0 86 := seedFromChild b3233
  have b3235 : seedBlock 0 87 := by decide +kernel
  have b3236 : seedBlock 1 86 := joinBlocks b3234 b3235
  have b3237 : seedBlock 2 84 := joinBlocks grp199.2.1 b3236
  have b3238 : seedBlock 3 80 := joinBlocks grp199.1 b3237
  have b3239 : seedBlock 3 88 := by decide +kernel
  have b3240 : seedBlock 4 80 := joinBlocks b3238 b3239
  have b3241 : seedBlock 5 64 := joinBlocks grp193.1 b3240
  have b3242 : edgeBlock 13 211 3 0 := by decide +kernel
  have b3243 : edgeBlock 13 211 3 8 := by decide +kernel
  have b3244 : edgeBlock 13 211 4 0 := joinBlocks b3242 b3243
  have b3245 : edgeBlock 13 211 4 16 := by decide +kernel
  have b3246 : edgeBlock 13 211 5 0 := joinBlocks b3244 b3245
  have b3247 : edgeBlock 13 211 5 32 := by decide +kernel
  exact ⟨b3241, b3246, b3247⟩

set_option maxHeartbeats 0 in
private theorem grp203 : seedBlock 0 96 ∧ seedBlock 0 97 := by
  have b3248 : edgeBlock 13 211 6 0 := joinBlocks grp202.2.1 grp202.2.2
  have b3249 : edgeBlock 13 211 6 64 := by decide +kernel
  have b3250 : edgeBlock 13 211 7 0 := joinBlocks b3248 b3249
  have b3251 : edgeBlock 13 211 7 128 := by decide +kernel
  have b3252 : edgeBlock 13 211 8 0 := joinBlocks b3250 b3251
  have b3253 : edgeBlock 13 211 8 256 := by decide +kernel
  have b3254 : edgeBlock 13 211 9 0 := joinBlocks b3252 b3253
  have b3255 : edgeBlock 13 211 9 512 := by decide +kernel
  have b3256 : edgeBlock 13 211 10 0 := joinBlocks b3254 b3255
  have b3257 : edgeBlock 13 211 10 1024 := by decide +kernel
  have b3258 : edgeBlock 13 211 11 0 := joinBlocks b3256 b3257
  have b3259 : edgeBlock 13 211 11 2048 := by decide +kernel
  have b3260 : edgeBlock 13 211 12 0 := joinBlocks b3258 b3259
  have b3261 : passed 14 211 := fromEdges (by decide +kernel) b3260
  have b3262 : seedBlock 0 96 := seedFromChild b3261
  have b3263 : seedBlock 0 97 := by decide +kernel
  exact ⟨b3262, b3263⟩

set_option maxHeartbeats 0 in
private theorem grp204 : seedBlock 3 96 ∧ seedBlock 2 104 ∧ seedBlock 1 108 ∧ edgeBlock 13 239 0 0 ∧ edgeBlock 12 1163 7 0 ∧ edgeBlock 12 1163 7 128 := by
  have b3264 : seedBlock 1 96 := joinBlocks grp203.1 grp203.2
  have b3265 : seedBlock 1 98 := by decide +kernel
  have b3266 : seedBlock 2 96 := joinBlocks b3264 b3265
  have b3267 : seedBlock 2 100 := by decide +kernel
  have b3268 : seedBlock 3 96 := joinBlocks b3266 b3267
  have b3269 : seedBlock 2 104 := by decide +kernel
  have b3270 : seedBlock 1 108 := by decide +kernel
  have b3271 : edgeBlock 13 239 0 0 := by decide +kernel
  have b3272 : edgeBlock 12 1163 4 0 := by decide +kernel
  have b3273 : edgeBlock 12 1163 4 16 := by decide +kernel
  have b3274 : edgeBlock 12 1163 5 0 := joinBlocks b3272 b3273
  have b3275 : edgeBlock 12 1163 5 32 := by decide +kernel
  have b3276 : edgeBlock 12 1163 6 0 := joinBlocks b3274 b3275
  have b3277 : edgeBlock 12 1163 6 64 := by decide +kernel
  have b3278 : edgeBlock 12 1163 7 0 := joinBlocks b3276 b3277
  have b3279 : edgeBlock 12 1163 7 128 := by decide +kernel
  exact ⟨b3268, b3269, b3270, b3271, b3278, b3279⟩

set_option maxHeartbeats 0 in
private theorem grp205 : edgeBlock 13 239 4 0 := by
  have b3280 : edgeBlock 12 1163 8 0 := joinBlocks grp204.2.2.2.2.1 grp204.2.2.2.2.2
  have b3281 : edgeBlock 12 1163 8 256 := by decide +kernel
  have b3282 : edgeBlock 12 1163 9 0 := joinBlocks b3280 b3281
  have b3283 : edgeBlock 12 1163 9 512 := by decide +kernel
  have b3284 : edgeBlock 12 1163 10 0 := joinBlocks b3282 b3283
  have b3285 : edgeBlock 12 1163 10 1024 := by decide +kernel
  have b3286 : edgeBlock 12 1163 11 0 := joinBlocks b3284 b3285
  have b3287 : passed 13 1163 := fromEdges (by decide +kernel) b3286
  have b3288 : edgeBlock 13 239 0 1 := fromChild (p := 1163) (by decide +kernel) b3287
  have b3289 : edgeBlock 13 239 1 0 := joinBlocks grp204.2.2.2.1 b3288
  have b3290 : edgeBlock 13 239 1 2 := by decide +kernel
  have b3291 : edgeBlock 13 239 2 0 := joinBlocks b3289 b3290
  have b3292 : edgeBlock 13 239 2 4 := by decide +kernel
  have b3293 : edgeBlock 13 239 3 0 := joinBlocks b3291 b3292
  have b3294 : edgeBlock 13 239 3 8 := by decide +kernel
  have b3295 : edgeBlock 13 239 4 0 := joinBlocks b3293 b3294
  exact b3295

set_option maxHeartbeats 0 in
private theorem grp206 : edgeBlock 13 239 12 0 := by
  have b3296 : edgeBlock 13 239 4 16 := by decide +kernel
  have b3297 : edgeBlock 13 239 5 0 := joinBlocks grp205 b3296
  have b3298 : edgeBlock 13 239 5 32 := by decide +kernel
  have b3299 : edgeBlock 13 239 6 0 := joinBlocks b3297 b3298
  have b3300 : edgeBlock 13 239 6 64 := by decide +kernel
  have b3301 : edgeBlock 13 239 7 0 := joinBlocks b3299 b3300
  have b3302 : edgeBlock 13 239 7 128 := by decide +kernel
  have b3303 : edgeBlock 13 239 8 0 := joinBlocks b3301 b3302
  have b3304 : edgeBlock 13 239 8 256 := by decide +kernel
  have b3305 : edgeBlock 13 239 9 0 := joinBlocks b3303 b3304
  have b3306 : edgeBlock 13 239 9 512 := by decide +kernel
  have b3307 : edgeBlock 13 239 10 0 := joinBlocks b3305 b3306
  have b3308 : edgeBlock 13 239 10 1024 := by decide +kernel
  have b3309 : edgeBlock 13 239 11 0 := joinBlocks b3307 b3308
  have b3310 : edgeBlock 13 239 11 2048 := by decide +kernel
  have b3311 : edgeBlock 13 239 12 0 := joinBlocks b3309 b3310
  exact b3311

set_option maxHeartbeats 0 in
private theorem grp207 : seedBlock 0 110 ∧ edgeBlock 13 241 8 0 ∧ edgeBlock 13 241 8 256 := by
  have b3312 : passed 14 239 := fromEdges (by decide +kernel) grp206
  have b3313 : seedBlock 0 110 := seedFromChild b3312
  have b3314 : edgeBlock 13 241 2 0 := by decide +kernel
  have b3315 : edgeBlock 13 241 2 4 := by decide +kernel
  have b3316 : edgeBlock 13 241 3 0 := joinBlocks b3314 b3315
  have b3317 : edgeBlock 13 241 3 8 := by decide +kernel
  have b3318 : edgeBlock 13 241 4 0 := joinBlocks b3316 b3317
  have b3319 : edgeBlock 13 241 4 16 := by decide +kernel
  have b3320 : edgeBlock 13 241 5 0 := joinBlocks b3318 b3319
  have b3321 : edgeBlock 13 241 5 32 := by decide +kernel
  have b3322 : edgeBlock 13 241 6 0 := joinBlocks b3320 b3321
  have b3323 : edgeBlock 13 241 6 64 := by decide +kernel
  have b3324 : edgeBlock 13 241 7 0 := joinBlocks b3322 b3323
  have b3325 : edgeBlock 13 241 7 128 := by decide +kernel
  have b3326 : edgeBlock 13 241 8 0 := joinBlocks b3324 b3325
  have b3327 : edgeBlock 13 241 8 256 := by decide +kernel
  exact ⟨b3313, b3326, b3327⟩

set_option maxHeartbeats 0 in
private theorem grp208 : seedBlock 4 96 ∧ seedBlock 3 112 ∧ seedBlock 2 120 ∧ seedBlock 1 124 := by
  have b3328 : edgeBlock 13 241 9 0 := joinBlocks grp207.2.1 grp207.2.2
  have b3329 : edgeBlock 13 241 9 512 := by decide +kernel
  have b3330 : edgeBlock 13 241 10 0 := joinBlocks b3328 b3329
  have b3331 : edgeBlock 13 241 10 1024 := by decide +kernel
  have b3332 : edgeBlock 13 241 11 0 := joinBlocks b3330 b3331
  have b3333 : edgeBlock 13 241 11 2048 := by decide +kernel
  have b3334 : edgeBlock 13 241 12 0 := joinBlocks b3332 b3333
  have b3335 : passed 14 241 := fromEdges (by decide +kernel) b3334
  have b3336 : seedBlock 0 111 := seedFromChild b3335
  have b3337 : seedBlock 1 110 := joinBlocks grp207.1 b3336
  have b3338 : seedBlock 2 108 := joinBlocks grp204.2.2.1 b3337
  have b3339 : seedBlock 3 104 := joinBlocks grp204.2.1 b3338
  have b3340 : seedBlock 4 96 := joinBlocks grp204.1 b3339
  have b3341 : seedBlock 3 112 := by decide +kernel
  have b3342 : seedBlock 2 120 := by decide +kernel
  have b3343 : seedBlock 1 124 := by decide +kernel
  exact ⟨b3340, b3341, b3342, b3343⟩

set_option maxHeartbeats 0 in
private theorem grp209 : seedBlock 7 0 ∧ seedBlock 1 128 := by
  have b3344 : edgeBlock 13 271 9 0 := by decide +kernel
  have b3345 : edgeBlock 13 271 9 512 := by decide +kernel
  have b3346 : edgeBlock 13 271 10 0 := joinBlocks b3344 b3345
  have b3347 : edgeBlock 13 271 10 1024 := by decide +kernel
  have b3348 : edgeBlock 13 271 11 0 := joinBlocks b3346 b3347
  have b3349 : passed 14 271 := fromEdges (by decide +kernel) b3348
  have b3350 : seedBlock 0 126 := seedFromChild b3349
  have b3351 : seedBlock 0 127 := by decide +kernel
  have b3352 : seedBlock 1 126 := joinBlocks b3350 b3351
  have b3353 : seedBlock 2 124 := joinBlocks grp208.2.2.2 b3352
  have b3354 : seedBlock 3 120 := joinBlocks grp208.2.2.1 b3353
  have b3355 : seedBlock 4 112 := joinBlocks grp208.2.1 b3354
  have b3356 : seedBlock 5 96 := joinBlocks grp208.1 b3355
  have b3357 : seedBlock 6 64 := joinBlocks grp202.1 b3356
  have b3358 : seedBlock 7 0 := joinBlocks grp177.1 b3357
  have b3359 : seedBlock 1 128 := by decide +kernel
  exact ⟨b3358, b3359⟩

set_option maxHeartbeats 0 in
private theorem grp210 : seedBlock 3 128 := by
  have b3360 : seedBlock 0 130 := by decide +kernel
  have b3361 : edgeBlock 13 281 7 0 := by decide +kernel
  have b3362 : edgeBlock 13 281 7 128 := by decide +kernel
  have b3363 : edgeBlock 13 281 8 0 := joinBlocks b3361 b3362
  have b3364 : edgeBlock 13 281 8 256 := by decide +kernel
  have b3365 : edgeBlock 13 281 9 0 := joinBlocks b3363 b3364
  have b3366 : edgeBlock 13 281 9 512 := by decide +kernel
  have b3367 : edgeBlock 13 281 10 0 := joinBlocks b3365 b3366
  have b3368 : edgeBlock 13 281 10 1024 := by decide +kernel
  have b3369 : edgeBlock 13 281 11 0 := joinBlocks b3367 b3368
  have b3370 : passed 14 281 := fromEdges (by decide +kernel) b3369
  have b3371 : seedBlock 0 131 := seedFromChild b3370
  have b3372 : seedBlock 1 130 := joinBlocks b3360 b3371
  have b3373 : seedBlock 2 128 := joinBlocks grp209.2 b3372
  have b3374 : seedBlock 2 132 := by decide +kernel
  have b3375 : seedBlock 3 128 := joinBlocks b3373 b3374
  exact b3375

set_option maxHeartbeats 0 in
private theorem grp211 : seedBlock 4 128 ∧ seedBlock 1 144 ∧ seedBlock 0 146 := by
  have b3376 : seedBlock 3 136 := by decide +kernel
  have b3377 : seedBlock 4 128 := joinBlocks grp210 b3376
  have b3378 : seedBlock 1 144 := by decide +kernel
  have b3379 : edgeBlock 13 311 6 0 := by decide +kernel
  have b3380 : edgeBlock 13 311 6 64 := by decide +kernel
  have b3381 : edgeBlock 13 311 7 0 := joinBlocks b3379 b3380
  have b3382 : edgeBlock 13 311 7 128 := by decide +kernel
  have b3383 : edgeBlock 13 311 8 0 := joinBlocks b3381 b3382
  have b3384 : edgeBlock 13 311 8 256 := by decide +kernel
  have b3385 : edgeBlock 13 311 9 0 := joinBlocks b3383 b3384
  have b3386 : edgeBlock 13 311 9 512 := by decide +kernel
  have b3387 : edgeBlock 13 311 10 0 := joinBlocks b3385 b3386
  have b3388 : edgeBlock 13 311 10 1024 := by decide +kernel
  have b3389 : edgeBlock 13 311 11 0 := joinBlocks b3387 b3388
  have b3390 : passed 14 311 := fromEdges (by decide +kernel) b3389
  have b3391 : seedBlock 0 146 := seedFromChild b3390
  exact ⟨b3377, b3378, b3391⟩

set_option maxHeartbeats 0 in
private theorem grp212 : seedBlock 2 144 ∧ seedBlock 0 148 ∧ edgeBlock 13 317 2 0 ∧ edgeBlock 13 317 2 4 := by
  have b3392 : seedBlock 0 147 := by decide +kernel
  have b3393 : seedBlock 1 146 := joinBlocks grp211.2.2 b3392
  have b3394 : seedBlock 2 144 := joinBlocks grp211.2.1 b3393
  have b3395 : seedBlock 0 148 := by decide +kernel
  have b3396 : edgeBlock 12 1123 9 0 := by decide +kernel
  have b3397 : edgeBlock 12 1123 9 512 := by decide +kernel
  have b3398 : edgeBlock 12 1123 10 0 := joinBlocks b3396 b3397
  have b3399 : edgeBlock 12 1123 10 1024 := by decide +kernel
  have b3400 : edgeBlock 12 1123 11 0 := joinBlocks b3398 b3399
  have b3401 : passed 13 1123 := fromEdges (by decide +kernel) b3400
  have b3402 : edgeBlock 13 317 0 0 := fromChild (p := 1123) (by decide +kernel) b3401
  have b3403 : edgeBlock 13 317 0 1 := by decide +kernel
  have b3404 : edgeBlock 13 317 1 0 := joinBlocks b3402 b3403
  have b3405 : edgeBlock 13 317 1 2 := by decide +kernel
  have b3406 : edgeBlock 13 317 2 0 := joinBlocks b3404 b3405
  have b3407 : edgeBlock 13 317 2 4 := by decide +kernel
  exact ⟨b3394, b3395, b3406, b3407⟩

set_option maxHeartbeats 0 in
private theorem grp213 : edgeBlock 13 317 10 0 ∧ edgeBlock 13 317 10 1024 := by
  have b3408 : edgeBlock 13 317 3 0 := joinBlocks grp212.2.2.1 grp212.2.2.2
  have b3409 : edgeBlock 13 317 3 8 := by decide +kernel
  have b3410 : edgeBlock 13 317 4 0 := joinBlocks b3408 b3409
  have b3411 : edgeBlock 13 317 4 16 := by decide +kernel
  have b3412 : edgeBlock 13 317 5 0 := joinBlocks b3410 b3411
  have b3413 : edgeBlock 13 317 5 32 := by decide +kernel
  have b3414 : edgeBlock 13 317 6 0 := joinBlocks b3412 b3413
  have b3415 : edgeBlock 13 317 6 64 := by decide +kernel
  have b3416 : edgeBlock 13 317 7 0 := joinBlocks b3414 b3415
  have b3417 : edgeBlock 13 317 7 128 := by decide +kernel
  have b3418 : edgeBlock 13 317 8 0 := joinBlocks b3416 b3417
  have b3419 : edgeBlock 13 317 8 256 := by decide +kernel
  have b3420 : edgeBlock 13 317 9 0 := joinBlocks b3418 b3419
  have b3421 : edgeBlock 13 317 9 512 := by decide +kernel
  have b3422 : edgeBlock 13 317 10 0 := joinBlocks b3420 b3421
  have b3423 : edgeBlock 13 317 10 1024 := by decide +kernel
  exact ⟨b3422, b3423⟩

set_option maxHeartbeats 0 in
private theorem grp214 : seedBlock 5 128 ∧ seedBlock 2 160 ∧ edgeBlock 13 347 0 0 ∧ edgeBlock 12 3049 4 0 ∧ edgeBlock 12 3049 4 16 := by
  have b3424 : edgeBlock 13 317 11 0 := joinBlocks grp213.1 grp213.2
  have b3425 : passed 14 317 := fromEdges (by decide +kernel) b3424
  have b3426 : seedBlock 0 149 := seedFromChild b3425
  have b3427 : seedBlock 1 148 := joinBlocks grp212.2.1 b3426
  have b3428 : seedBlock 1 150 := by decide +kernel
  have b3429 : seedBlock 2 148 := joinBlocks b3427 b3428
  have b3430 : seedBlock 3 144 := joinBlocks grp212.1 b3429
  have b3431 : seedBlock 3 152 := by decide +kernel
  have b3432 : seedBlock 4 144 := joinBlocks b3430 b3431
  have b3433 : seedBlock 5 128 := joinBlocks grp211.1 b3432
  have b3434 : seedBlock 2 160 := by decide +kernel
  have b3435 : edgeBlock 13 347 0 0 := by decide +kernel
  have b3436 : edgeBlock 12 3049 3 0 := by decide +kernel
  have b3437 : edgeBlock 12 3049 3 8 := by decide +kernel
  have b3438 : edgeBlock 12 3049 4 0 := joinBlocks b3436 b3437
  have b3439 : edgeBlock 12 3049 4 16 := by decide +kernel
  exact ⟨b3433, b3434, b3435, b3438, b3439⟩

set_option maxHeartbeats 0 in
private theorem grp215 : edgeBlock 13 347 2 0 := by
  have b3440 : edgeBlock 12 3049 5 0 := joinBlocks grp214.2.2.2.1 grp214.2.2.2.2
  have b3441 : edgeBlock 12 3049 5 32 := by decide +kernel
  have b3442 : edgeBlock 12 3049 6 0 := joinBlocks b3440 b3441
  have b3443 : edgeBlock 12 3049 6 64 := by decide +kernel
  have b3444 : edgeBlock 12 3049 7 0 := joinBlocks b3442 b3443
  have b3445 : edgeBlock 12 3049 7 128 := by decide +kernel
  have b3446 : edgeBlock 12 3049 8 0 := joinBlocks b3444 b3445
  have b3447 : edgeBlock 12 3049 8 256 := by decide +kernel
  have b3448 : edgeBlock 12 3049 9 0 := joinBlocks b3446 b3447
  have b3449 : edgeBlock 12 3049 9 512 := by decide +kernel
  have b3450 : edgeBlock 12 3049 10 0 := joinBlocks b3448 b3449
  have b3451 : passed 13 3049 := fromEdges (by decide +kernel) b3450
  have b3452 : edgeBlock 13 347 0 1 := fromChild (p := 3049) (by decide +kernel) b3451
  have b3453 : edgeBlock 13 347 1 0 := joinBlocks grp214.2.2.1 b3452
  have b3454 : edgeBlock 13 347 1 2 := by decide +kernel
  have b3455 : edgeBlock 13 347 2 0 := joinBlocks b3453 b3454
  exact b3455

set_option maxHeartbeats 0 in
private theorem grp216 : edgeBlock 13 347 10 0 := by
  have b3456 : edgeBlock 13 347 2 4 := by decide +kernel
  have b3457 : edgeBlock 13 347 3 0 := joinBlocks grp215 b3456
  have b3458 : edgeBlock 13 347 3 8 := by decide +kernel
  have b3459 : edgeBlock 13 347 4 0 := joinBlocks b3457 b3458
  have b3460 : edgeBlock 13 347 4 16 := by decide +kernel
  have b3461 : edgeBlock 13 347 5 0 := joinBlocks b3459 b3460
  have b3462 : edgeBlock 13 347 5 32 := by decide +kernel
  have b3463 : edgeBlock 13 347 6 0 := joinBlocks b3461 b3462
  have b3464 : edgeBlock 13 347 6 64 := by decide +kernel
  have b3465 : edgeBlock 13 347 7 0 := joinBlocks b3463 b3464
  have b3466 : edgeBlock 13 347 7 128 := by decide +kernel
  have b3467 : edgeBlock 13 347 8 0 := joinBlocks b3465 b3466
  have b3468 : edgeBlock 13 347 8 256 := by decide +kernel
  have b3469 : edgeBlock 13 347 9 0 := joinBlocks b3467 b3468
  have b3470 : edgeBlock 13 347 9 512 := by decide +kernel
  have b3471 : edgeBlock 13 347 10 0 := joinBlocks b3469 b3470
  exact b3471

set_option maxHeartbeats 0 in
private theorem grp217 : seedBlock 3 160 ∧ seedBlock 2 168 ∧ seedBlock 1 172 ∧ edgeBlock 13 367 10 0 := by
  have b3472 : edgeBlock 13 347 10 1024 := by decide +kernel
  have b3473 : edgeBlock 13 347 11 0 := joinBlocks grp216 b3472
  have b3474 : passed 14 347 := fromEdges (by decide +kernel) b3473
  have b3475 : seedBlock 0 164 := seedFromChild b3474
  have b3476 : seedBlock 0 165 := by decide +kernel
  have b3477 : seedBlock 1 164 := joinBlocks b3475 b3476
  have b3478 : seedBlock 1 166 := by decide +kernel
  have b3479 : seedBlock 2 164 := joinBlocks b3477 b3478
  have b3480 : seedBlock 3 160 := joinBlocks grp214.2.1 b3479
  have b3481 : seedBlock 2 168 := by decide +kernel
  have b3482 : seedBlock 1 172 := by decide +kernel
  have b3483 : edgeBlock 13 367 8 0 := by decide +kernel
  have b3484 : edgeBlock 13 367 8 256 := by decide +kernel
  have b3485 : edgeBlock 13 367 9 0 := joinBlocks b3483 b3484
  have b3486 : edgeBlock 13 367 9 512 := by decide +kernel
  have b3487 : edgeBlock 13 367 10 0 := joinBlocks b3485 b3486
  exact ⟨b3480, b3481, b3482, b3487⟩

set_option maxHeartbeats 0 in
private theorem grp218 : seedBlock 4 160 ∧ seedBlock 2 176 ∧ edgeBlock 13 379 2 0 ∧ edgeBlock 13 379 2 4 := by
  have b3488 : edgeBlock 13 367 10 1024 := by decide +kernel
  have b3489 : edgeBlock 13 367 11 0 := joinBlocks grp217.2.2.2 b3488
  have b3490 : passed 14 367 := fromEdges (by decide +kernel) b3489
  have b3491 : seedBlock 0 174 := seedFromChild b3490
  have b3492 : seedBlock 0 175 := by decide +kernel
  have b3493 : seedBlock 1 174 := joinBlocks b3491 b3492
  have b3494 : seedBlock 2 172 := joinBlocks grp217.2.2.1 b3493
  have b3495 : seedBlock 3 168 := joinBlocks grp217.2.1 b3494
  have b3496 : seedBlock 4 160 := joinBlocks grp217.1 b3495
  have b3497 : seedBlock 2 176 := by decide +kernel
  have b3498 : edgeBlock 13 379 1 0 := by decide +kernel
  have b3499 : edgeBlock 13 379 1 2 := by decide +kernel
  have b3500 : edgeBlock 13 379 2 0 := joinBlocks b3498 b3499
  have b3501 : edgeBlock 13 379 1 4 := by decide +kernel
  have b3502 : edgeBlock 13 379 1 6 := by decide +kernel
  have b3503 : edgeBlock 13 379 2 4 := joinBlocks b3501 b3502
  exact ⟨b3496, b3497, b3500, b3503⟩

set_option maxHeartbeats 0 in
private theorem grp219 : edgeBlock 13 379 10 0 ∧ edgeBlock 13 379 10 1024 := by
  have b3504 : edgeBlock 13 379 3 0 := joinBlocks grp218.2.2.1 grp218.2.2.2
  have b3505 : edgeBlock 13 379 3 8 := by decide +kernel
  have b3506 : edgeBlock 13 379 4 0 := joinBlocks b3504 b3505
  have b3507 : edgeBlock 13 379 4 16 := by decide +kernel
  have b3508 : edgeBlock 13 379 5 0 := joinBlocks b3506 b3507
  have b3509 : edgeBlock 13 379 5 32 := by decide +kernel
  have b3510 : edgeBlock 13 379 6 0 := joinBlocks b3508 b3509
  have b3511 : edgeBlock 13 379 6 64 := by decide +kernel
  have b3512 : edgeBlock 13 379 7 0 := joinBlocks b3510 b3511
  have b3513 : edgeBlock 13 379 7 128 := by decide +kernel
  have b3514 : edgeBlock 13 379 8 0 := joinBlocks b3512 b3513
  have b3515 : edgeBlock 13 379 8 256 := by decide +kernel
  have b3516 : edgeBlock 13 379 9 0 := joinBlocks b3514 b3515
  have b3517 : edgeBlock 13 379 9 512 := by decide +kernel
  have b3518 : edgeBlock 13 379 10 0 := joinBlocks b3516 b3517
  have b3519 : edgeBlock 13 379 10 1024 := by decide +kernel
  exact ⟨b3518, b3519⟩

set_option maxHeartbeats 0 in
private theorem grp220 : seedBlock 3 176 ∧ seedBlock 0 184 ∧ edgeBlock 12 1231 0 0 := by
  have b3520 : edgeBlock 13 379 11 0 := joinBlocks grp219.1 grp219.2
  have b3521 : passed 14 379 := fromEdges (by decide +kernel) b3520
  have b3522 : seedBlock 0 180 := seedFromChild b3521
  have b3523 : seedBlock 0 181 := by decide +kernel
  have b3524 : seedBlock 1 180 := joinBlocks b3522 b3523
  have b3525 : seedBlock 1 182 := by decide +kernel
  have b3526 : seedBlock 2 180 := joinBlocks b3524 b3525
  have b3527 : seedBlock 3 176 := joinBlocks grp218.2.1 b3526
  have b3528 : seedBlock 0 184 := by decide +kernel
  have b3529 : edgeBlock 11 6659 9 0 := by decide +kernel
  have b3530 : edgeBlock 11 6659 9 512 := by decide +kernel
  have b3531 : edgeBlock 11 6659 10 0 := joinBlocks b3529 b3530
  have b3532 : edgeBlock 11 6659 10 1024 := by decide +kernel
  have b3533 : edgeBlock 11 6659 11 0 := joinBlocks b3531 b3532
  have b3534 : passed 12 6659 := fromEdges (by decide +kernel) b3533
  have b3535 : edgeBlock 12 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b3534
  exact ⟨b3527, b3528, b3535⟩

set_option maxHeartbeats 0 in
private theorem grp221 : edgeBlock 12 1231 8 0 := by
  have b3536 : edgeBlock 12 1231 0 1 := by decide +kernel
  have b3537 : edgeBlock 12 1231 1 0 := joinBlocks grp220.2.2 b3536
  have b3538 : edgeBlock 12 1231 1 2 := by decide +kernel
  have b3539 : edgeBlock 12 1231 2 0 := joinBlocks b3537 b3538
  have b3540 : edgeBlock 12 1231 2 4 := by decide +kernel
  have b3541 : edgeBlock 12 1231 3 0 := joinBlocks b3539 b3540
  have b3542 : edgeBlock 12 1231 3 8 := by decide +kernel
  have b3543 : edgeBlock 12 1231 4 0 := joinBlocks b3541 b3542
  have b3544 : edgeBlock 12 1231 4 16 := by decide +kernel
  have b3545 : edgeBlock 12 1231 5 0 := joinBlocks b3543 b3544
  have b3546 : edgeBlock 12 1231 5 32 := by decide +kernel
  have b3547 : edgeBlock 12 1231 6 0 := joinBlocks b3545 b3546
  have b3548 : edgeBlock 12 1231 6 64 := by decide +kernel
  have b3549 : edgeBlock 12 1231 7 0 := joinBlocks b3547 b3548
  have b3550 : edgeBlock 12 1231 7 128 := by decide +kernel
  have b3551 : edgeBlock 12 1231 8 0 := joinBlocks b3549 b3550
  exact b3551

set_option maxHeartbeats 0 in
private theorem grp222 : edgeBlock 13 389 4 0 := by
  have b3552 : edgeBlock 12 1231 8 256 := by decide +kernel
  have b3553 : edgeBlock 12 1231 9 0 := joinBlocks grp221 b3552
  have b3554 : edgeBlock 12 1231 9 512 := by decide +kernel
  have b3555 : edgeBlock 12 1231 10 0 := joinBlocks b3553 b3554
  have b3556 : edgeBlock 12 1231 10 1024 := by decide +kernel
  have b3557 : edgeBlock 12 1231 11 0 := joinBlocks b3555 b3556
  have b3558 : passed 13 1231 := fromEdges (by decide +kernel) b3557
  have b3559 : edgeBlock 13 389 0 0 := fromChild (p := 1231) (by decide +kernel) b3558
  have b3560 : edgeBlock 13 389 0 1 := by decide +kernel
  have b3561 : edgeBlock 13 389 1 0 := joinBlocks b3559 b3560
  have b3562 : edgeBlock 13 389 1 2 := by decide +kernel
  have b3563 : edgeBlock 13 389 2 0 := joinBlocks b3561 b3562
  have b3564 : edgeBlock 13 389 2 4 := by decide +kernel
  have b3565 : edgeBlock 13 389 3 0 := joinBlocks b3563 b3564
  have b3566 : edgeBlock 13 389 3 8 := by decide +kernel
  have b3567 : edgeBlock 13 389 4 0 := joinBlocks b3565 b3566
  exact b3567

set_option maxHeartbeats 0 in
private theorem grp223 : seedBlock 0 185 := by
  have b3568 : edgeBlock 13 389 4 16 := by decide +kernel
  have b3569 : edgeBlock 13 389 5 0 := joinBlocks grp222 b3568
  have b3570 : edgeBlock 13 389 5 32 := by decide +kernel
  have b3571 : edgeBlock 13 389 6 0 := joinBlocks b3569 b3570
  have b3572 : edgeBlock 13 389 6 64 := by decide +kernel
  have b3573 : edgeBlock 13 389 7 0 := joinBlocks b3571 b3572
  have b3574 : edgeBlock 13 389 7 128 := by decide +kernel
  have b3575 : edgeBlock 13 389 8 0 := joinBlocks b3573 b3574
  have b3576 : edgeBlock 13 389 8 256 := by decide +kernel
  have b3577 : edgeBlock 13 389 9 0 := joinBlocks b3575 b3576
  have b3578 : edgeBlock 13 389 9 512 := by decide +kernel
  have b3579 : edgeBlock 13 389 10 0 := joinBlocks b3577 b3578
  have b3580 : edgeBlock 13 389 10 1024 := by decide +kernel
  have b3581 : edgeBlock 13 389 11 0 := joinBlocks b3579 b3580
  have b3582 : passed 14 389 := fromEdges (by decide +kernel) b3581
  have b3583 : seedBlock 0 185 := seedFromChild b3582
  exact b3583

set_option maxHeartbeats 0 in
private theorem grp224 : seedBlock 6 128 ∧ seedBlock 3 192 ∧ edgeBlock 13 419 0 0 ∧ edgeBlock 12 2797 3 0 ∧ edgeBlock 12 2797 3 8 := by
  have b3584 : seedBlock 1 184 := joinBlocks grp220.2.1 grp223
  have b3585 : seedBlock 1 186 := by decide +kernel
  have b3586 : seedBlock 2 184 := joinBlocks b3584 b3585
  have b3587 : seedBlock 1 188 := by decide +kernel
  have b3588 : seedBlock 1 190 := by decide +kernel
  have b3589 : seedBlock 2 188 := joinBlocks b3587 b3588
  have b3590 : seedBlock 3 184 := joinBlocks b3586 b3589
  have b3591 : seedBlock 4 176 := joinBlocks grp220.1 b3590
  have b3592 : seedBlock 5 160 := joinBlocks grp218.1 b3591
  have b3593 : seedBlock 6 128 := joinBlocks grp214.1 b3592
  have b3594 : seedBlock 3 192 := by decide +kernel
  have b3595 : edgeBlock 13 419 0 0 := by decide +kernel
  have b3596 : edgeBlock 12 2797 2 0 := by decide +kernel
  have b3597 : edgeBlock 12 2797 2 4 := by decide +kernel
  have b3598 : edgeBlock 12 2797 3 0 := joinBlocks b3596 b3597
  have b3599 : edgeBlock 12 2797 3 8 := by decide +kernel
  exact ⟨b3593, b3594, b3595, b3598, b3599⟩

set_option maxHeartbeats 0 in
private theorem grp225 : edgeBlock 13 419 1 0 := by
  have b3600 : edgeBlock 12 2797 4 0 := joinBlocks grp224.2.2.2.1 grp224.2.2.2.2
  have b3601 : edgeBlock 12 2797 4 16 := by decide +kernel
  have b3602 : edgeBlock 12 2797 5 0 := joinBlocks b3600 b3601
  have b3603 : edgeBlock 12 2797 5 32 := by decide +kernel
  have b3604 : edgeBlock 12 2797 6 0 := joinBlocks b3602 b3603
  have b3605 : edgeBlock 12 2797 6 64 := by decide +kernel
  have b3606 : edgeBlock 12 2797 7 0 := joinBlocks b3604 b3605
  have b3607 : edgeBlock 12 2797 7 128 := by decide +kernel
  have b3608 : edgeBlock 12 2797 8 0 := joinBlocks b3606 b3607
  have b3609 : edgeBlock 12 2797 8 256 := by decide +kernel
  have b3610 : edgeBlock 12 2797 9 0 := joinBlocks b3608 b3609
  have b3611 : edgeBlock 12 2797 9 512 := by decide +kernel
  have b3612 : edgeBlock 12 2797 10 0 := joinBlocks b3610 b3611
  have b3613 : passed 13 2797 := fromEdges (by decide +kernel) b3612
  have b3614 : edgeBlock 13 419 0 1 := fromChild (p := 2797) (by decide +kernel) b3613
  have b3615 : edgeBlock 13 419 1 0 := joinBlocks grp224.2.2.1 b3614
  exact b3615

set_option maxHeartbeats 0 in
private theorem grp226 : edgeBlock 13 419 9 0 := by
  have b3616 : edgeBlock 13 419 1 2 := by decide +kernel
  have b3617 : edgeBlock 13 419 2 0 := joinBlocks grp225 b3616
  have b3618 : edgeBlock 13 419 2 4 := by decide +kernel
  have b3619 : edgeBlock 13 419 3 0 := joinBlocks b3617 b3618
  have b3620 : edgeBlock 13 419 3 8 := by decide +kernel
  have b3621 : edgeBlock 13 419 4 0 := joinBlocks b3619 b3620
  have b3622 : edgeBlock 13 419 4 16 := by decide +kernel
  have b3623 : edgeBlock 13 419 5 0 := joinBlocks b3621 b3622
  have b3624 : edgeBlock 13 419 5 32 := by decide +kernel
  have b3625 : edgeBlock 13 419 6 0 := joinBlocks b3623 b3624
  have b3626 : edgeBlock 13 419 6 64 := by decide +kernel
  have b3627 : edgeBlock 13 419 7 0 := joinBlocks b3625 b3626
  have b3628 : edgeBlock 13 419 7 128 := by decide +kernel
  have b3629 : edgeBlock 13 419 8 0 := joinBlocks b3627 b3628
  have b3630 : edgeBlock 13 419 8 256 := by decide +kernel
  have b3631 : edgeBlock 13 419 9 0 := joinBlocks b3629 b3630
  exact b3631

set_option maxHeartbeats 0 in
private theorem grp227 : seedBlock 4 192 ∧ seedBlock 4 208 := by
  have b3632 : edgeBlock 13 419 9 512 := by decide +kernel
  have b3633 : edgeBlock 13 419 10 0 := joinBlocks grp226 b3632
  have b3634 : edgeBlock 13 419 10 1024 := by decide +kernel
  have b3635 : edgeBlock 13 419 11 0 := joinBlocks b3633 b3634
  have b3636 : passed 14 419 := fromEdges (by decide +kernel) b3635
  have b3637 : seedBlock 0 200 := seedFromChild b3636
  have b3638 : seedBlock 0 201 := by decide +kernel
  have b3639 : seedBlock 1 200 := joinBlocks b3637 b3638
  have b3640 : seedBlock 1 202 := by decide +kernel
  have b3641 : seedBlock 2 200 := joinBlocks b3639 b3640
  have b3642 : seedBlock 2 204 := by decide +kernel
  have b3643 : seedBlock 3 200 := joinBlocks b3641 b3642
  have b3644 : seedBlock 4 192 := joinBlocks grp224.2.1 b3643
  have b3645 : seedBlock 3 208 := by decide +kernel
  have b3646 : seedBlock 3 216 := by decide +kernel
  have b3647 : seedBlock 4 208 := joinBlocks b3645 b3646
  exact ⟨b3644, b3647⟩

set_option maxHeartbeats 0 in
private theorem grp228 : seedBlock 5 192 ∧ seedBlock 4 224 ∧ seedBlock 2 240 ∧ seedBlock 2 244 := by
  have b3648 : seedBlock 5 192 := joinBlocks grp227.1 grp227.2
  have b3649 : seedBlock 4 224 := by decide +kernel
  have b3650 : edgeBlock 13 499 8 0 := by decide +kernel
  have b3651 : edgeBlock 13 499 8 256 := by decide +kernel
  have b3652 : edgeBlock 13 499 9 0 := joinBlocks b3650 b3651
  have b3653 : edgeBlock 13 499 9 512 := by decide +kernel
  have b3654 : edgeBlock 13 499 10 0 := joinBlocks b3652 b3653
  have b3655 : edgeBlock 13 499 10 1024 := by decide +kernel
  have b3656 : edgeBlock 13 499 11 0 := joinBlocks b3654 b3655
  have b3657 : passed 14 499 := fromEdges (by decide +kernel) b3656
  have b3658 : seedBlock 0 240 := seedFromChild b3657
  have b3659 : seedBlock 0 241 := by decide +kernel
  have b3660 : seedBlock 1 240 := joinBlocks b3658 b3659
  have b3661 : seedBlock 1 242 := by decide +kernel
  have b3662 : seedBlock 2 240 := joinBlocks b3660 b3661
  have b3663 : seedBlock 2 244 := by decide +kernel
  exact ⟨b3648, b3649, b3662, b3663⟩

set_option maxHeartbeats 0 in
private theorem grp229 : seedBlock 8 0 ∧ seedBlock 3 256 ∧ edgeBlock 13 547 7 0 ∧ edgeBlock 13 547 7 128 := by
  have b3664 : seedBlock 3 240 := joinBlocks grp228.2.2.1 grp228.2.2.2
  have b3665 : seedBlock 3 248 := by decide +kernel
  have b3666 : seedBlock 4 240 := joinBlocks b3664 b3665
  have b3667 : seedBlock 5 224 := joinBlocks grp228.2.1 b3666
  have b3668 : seedBlock 6 192 := joinBlocks grp228.1 b3667
  have b3669 : seedBlock 7 128 := joinBlocks grp224.1 b3668
  have b3670 : seedBlock 8 0 := joinBlocks grp209.1 b3669
  have b3671 : seedBlock 3 256 := by decide +kernel
  have b3672 : edgeBlock 13 547 4 0 := by decide +kernel
  have b3673 : edgeBlock 13 547 4 16 := by decide +kernel
  have b3674 : edgeBlock 13 547 5 0 := joinBlocks b3672 b3673
  have b3675 : edgeBlock 13 547 5 32 := by decide +kernel
  have b3676 : edgeBlock 13 547 6 0 := joinBlocks b3674 b3675
  have b3677 : edgeBlock 13 547 6 64 := by decide +kernel
  have b3678 : edgeBlock 13 547 7 0 := joinBlocks b3676 b3677
  have b3679 : edgeBlock 13 547 7 128 := by decide +kernel
  exact ⟨b3670, b3671, b3678, b3679⟩

set_option maxHeartbeats 0 in
private theorem grp230 : seedBlock 2 264 ∧ seedBlock 0 268 ∧ edgeBlock 13 557 4 0 ∧ edgeBlock 13 557 4 16 := by
  have b3680 : edgeBlock 13 547 8 0 := joinBlocks grp229.2.2.1 grp229.2.2.2
  have b3681 : edgeBlock 13 547 8 256 := by decide +kernel
  have b3682 : edgeBlock 13 547 9 0 := joinBlocks b3680 b3681
  have b3683 : edgeBlock 13 547 9 512 := by decide +kernel
  have b3684 : edgeBlock 13 547 10 0 := joinBlocks b3682 b3683
  have b3685 : passed 14 547 := fromEdges (by decide +kernel) b3684
  have b3686 : seedBlock 0 264 := seedFromChild b3685
  have b3687 : seedBlock 0 265 := by decide +kernel
  have b3688 : seedBlock 1 264 := joinBlocks b3686 b3687
  have b3689 : seedBlock 1 266 := by decide +kernel
  have b3690 : seedBlock 2 264 := joinBlocks b3688 b3689
  have b3691 : seedBlock 0 268 := by decide +kernel
  have b3692 : edgeBlock 13 557 3 0 := by decide +kernel
  have b3693 : edgeBlock 13 557 3 8 := by decide +kernel
  have b3694 : edgeBlock 13 557 4 0 := joinBlocks b3692 b3693
  have b3695 : edgeBlock 13 557 4 16 := by decide +kernel
  exact ⟨b3690, b3691, b3694, b3695⟩

set_option maxHeartbeats 0 in
private theorem grp231 : seedBlock 2 268 := by
  have b3696 : edgeBlock 13 557 5 0 := joinBlocks grp230.2.2.1 grp230.2.2.2
  have b3697 : edgeBlock 13 557 5 32 := by decide +kernel
  have b3698 : edgeBlock 13 557 6 0 := joinBlocks b3696 b3697
  have b3699 : edgeBlock 13 557 6 64 := by decide +kernel
  have b3700 : edgeBlock 13 557 7 0 := joinBlocks b3698 b3699
  have b3701 : edgeBlock 13 557 7 128 := by decide +kernel
  have b3702 : edgeBlock 13 557 8 0 := joinBlocks b3700 b3701
  have b3703 : edgeBlock 13 557 8 256 := by decide +kernel
  have b3704 : edgeBlock 13 557 9 0 := joinBlocks b3702 b3703
  have b3705 : edgeBlock 13 557 9 512 := by decide +kernel
  have b3706 : edgeBlock 13 557 10 0 := joinBlocks b3704 b3705
  have b3707 : passed 14 557 := fromEdges (by decide +kernel) b3706
  have b3708 : seedBlock 0 269 := seedFromChild b3707
  have b3709 : seedBlock 1 268 := joinBlocks grp230.2.1 b3708
  have b3710 : seedBlock 1 270 := by decide +kernel
  have b3711 : seedBlock 2 268 := joinBlocks b3709 b3710
  exact b3711

set_option maxHeartbeats 0 in
private theorem grp232 : seedBlock 4 256 ∧ seedBlock 1 272 ∧ seedBlock 0 274 := by
  have b3712 : seedBlock 3 264 := joinBlocks grp230.1 grp231
  have b3713 : seedBlock 4 256 := joinBlocks grp229.2.1 b3712
  have b3714 : edgeBlock 13 563 6 0 := by decide +kernel
  have b3715 : edgeBlock 13 563 6 64 := by decide +kernel
  have b3716 : edgeBlock 13 563 7 0 := joinBlocks b3714 b3715
  have b3717 : edgeBlock 13 563 7 128 := by decide +kernel
  have b3718 : edgeBlock 13 563 8 0 := joinBlocks b3716 b3717
  have b3719 : edgeBlock 13 563 8 256 := by decide +kernel
  have b3720 : edgeBlock 13 563 9 0 := joinBlocks b3718 b3719
  have b3721 : edgeBlock 13 563 9 512 := by decide +kernel
  have b3722 : edgeBlock 13 563 10 0 := joinBlocks b3720 b3721
  have b3723 : passed 14 563 := fromEdges (by decide +kernel) b3722
  have b3724 : seedBlock 0 272 := seedFromChild b3723
  have b3725 : seedBlock 0 273 := by decide +kernel
  have b3726 : seedBlock 1 272 := joinBlocks b3724 b3725
  have b3727 : seedBlock 0 274 := by decide +kernel
  exact ⟨b3713, b3726, b3727⟩

set_option maxHeartbeats 0 in
private theorem grp233 : edgeBlock 13 569 0 0 ∧ edgeBlock 13 569 0 1 := by
  have b3728 : edgeBlock 12 2957 4 0 := by decide +kernel
  have b3729 : edgeBlock 12 2957 4 16 := by decide +kernel
  have b3730 : edgeBlock 12 2957 5 0 := joinBlocks b3728 b3729
  have b3731 : edgeBlock 12 2957 5 32 := by decide +kernel
  have b3732 : edgeBlock 12 2957 6 0 := joinBlocks b3730 b3731
  have b3733 : edgeBlock 12 2957 6 64 := by decide +kernel
  have b3734 : edgeBlock 12 2957 7 0 := joinBlocks b3732 b3733
  have b3735 : edgeBlock 12 2957 7 128 := by decide +kernel
  have b3736 : edgeBlock 12 2957 8 0 := joinBlocks b3734 b3735
  have b3737 : edgeBlock 12 2957 8 256 := by decide +kernel
  have b3738 : edgeBlock 12 2957 9 0 := joinBlocks b3736 b3737
  have b3739 : edgeBlock 12 2957 9 512 := by decide +kernel
  have b3740 : edgeBlock 12 2957 10 0 := joinBlocks b3738 b3739
  have b3741 : passed 13 2957 := fromEdges (by decide +kernel) b3740
  have b3742 : edgeBlock 13 569 0 0 := fromChild (p := 2957) (by decide +kernel) b3741
  have b3743 : edgeBlock 13 569 0 1 := by decide +kernel
  exact ⟨b3742, b3743⟩

set_option maxHeartbeats 0 in
private theorem grp234 : edgeBlock 13 569 8 0 ∧ edgeBlock 13 569 8 256 := by
  have b3744 : edgeBlock 13 569 1 0 := joinBlocks grp233.1 grp233.2
  have b3745 : edgeBlock 13 569 1 2 := by decide +kernel
  have b3746 : edgeBlock 13 569 2 0 := joinBlocks b3744 b3745
  have b3747 : edgeBlock 13 569 2 4 := by decide +kernel
  have b3748 : edgeBlock 13 569 3 0 := joinBlocks b3746 b3747
  have b3749 : edgeBlock 13 569 3 8 := by decide +kernel
  have b3750 : edgeBlock 13 569 4 0 := joinBlocks b3748 b3749
  have b3751 : edgeBlock 13 569 4 16 := by decide +kernel
  have b3752 : edgeBlock 13 569 5 0 := joinBlocks b3750 b3751
  have b3753 : edgeBlock 13 569 5 32 := by decide +kernel
  have b3754 : edgeBlock 13 569 6 0 := joinBlocks b3752 b3753
  have b3755 : edgeBlock 13 569 6 64 := by decide +kernel
  have b3756 : edgeBlock 13 569 7 0 := joinBlocks b3754 b3755
  have b3757 : edgeBlock 13 569 7 128 := by decide +kernel
  have b3758 : edgeBlock 13 569 8 0 := joinBlocks b3756 b3757
  have b3759 : edgeBlock 13 569 8 256 := by decide +kernel
  exact ⟨b3758, b3759⟩

set_option maxHeartbeats 0 in
private theorem grp235 : seedBlock 5 256 := by
  have b3760 : edgeBlock 13 569 9 0 := joinBlocks grp234.1 grp234.2
  have b3761 : edgeBlock 13 569 9 512 := by decide +kernel
  have b3762 : edgeBlock 13 569 10 0 := joinBlocks b3760 b3761
  have b3763 : passed 14 569 := fromEdges (by decide +kernel) b3762
  have b3764 : seedBlock 0 275 := seedFromChild b3763
  have b3765 : seedBlock 1 274 := joinBlocks grp232.2.2 b3764
  have b3766 : seedBlock 2 272 := joinBlocks grp232.2.1 b3765
  have b3767 : seedBlock 2 276 := by decide +kernel
  have b3768 : seedBlock 3 272 := joinBlocks b3766 b3767
  have b3769 : seedBlock 2 280 := by decide +kernel
  have b3770 : seedBlock 1 284 := by decide +kernel
  have b3771 : seedBlock 1 286 := by decide +kernel
  have b3772 : seedBlock 2 284 := joinBlocks b3770 b3771
  have b3773 : seedBlock 3 280 := joinBlocks b3769 b3772
  have b3774 : seedBlock 4 272 := joinBlocks b3768 b3773
  have b3775 : seedBlock 5 256 := joinBlocks grp232.1 b3774
  exact b3775

set_option maxHeartbeats 0 in
private theorem grp236 : seedBlock 3 288 ∧ seedBlock 0 296 ∧ passed 14 613 := by
  have b3776 : seedBlock 3 288 := by decide +kernel
  have b3777 : seedBlock 0 296 := by decide +kernel
  have b3778 : edgeBlock 13 613 4 0 := by decide +kernel
  have b3779 : edgeBlock 13 613 4 16 := by decide +kernel
  have b3780 : edgeBlock 13 613 5 0 := joinBlocks b3778 b3779
  have b3781 : edgeBlock 13 613 5 32 := by decide +kernel
  have b3782 : edgeBlock 13 613 6 0 := joinBlocks b3780 b3781
  have b3783 : edgeBlock 13 613 6 64 := by decide +kernel
  have b3784 : edgeBlock 13 613 7 0 := joinBlocks b3782 b3783
  have b3785 : edgeBlock 13 613 7 128 := by decide +kernel
  have b3786 : edgeBlock 13 613 8 0 := joinBlocks b3784 b3785
  have b3787 : edgeBlock 13 613 8 256 := by decide +kernel
  have b3788 : edgeBlock 13 613 9 0 := joinBlocks b3786 b3787
  have b3789 : edgeBlock 13 613 9 512 := by decide +kernel
  have b3790 : edgeBlock 13 613 10 0 := joinBlocks b3788 b3789
  have b3791 : passed 14 613 := fromEdges (by decide +kernel) b3790
  exact ⟨b3776, b3777, b3791⟩

set_option maxHeartbeats 0 in
private theorem grp237 : seedBlock 4 288 ∧ seedBlock 2 304 ∧ seedBlock 1 308 ∧ seedBlock 0 310 ∧ edgeBlock 13 641 6 0 ∧ edgeBlock 13 641 6 64 := by
  have b3792 : seedBlock 0 297 := seedFromChild grp236.2.2
  have b3793 : seedBlock 1 296 := joinBlocks grp236.2.1 b3792
  have b3794 : seedBlock 1 298 := by decide +kernel
  have b3795 : seedBlock 2 296 := joinBlocks b3793 b3794
  have b3796 : seedBlock 2 300 := by decide +kernel
  have b3797 : seedBlock 3 296 := joinBlocks b3795 b3796
  have b3798 : seedBlock 4 288 := joinBlocks grp236.1 b3797
  have b3799 : seedBlock 2 304 := by decide +kernel
  have b3800 : seedBlock 1 308 := by decide +kernel
  have b3801 : seedBlock 0 310 := by decide +kernel
  have b3802 : edgeBlock 13 641 4 0 := by decide +kernel
  have b3803 : edgeBlock 13 641 4 16 := by decide +kernel
  have b3804 : edgeBlock 13 641 5 0 := joinBlocks b3802 b3803
  have b3805 : edgeBlock 13 641 5 32 := by decide +kernel
  have b3806 : edgeBlock 13 641 6 0 := joinBlocks b3804 b3805
  have b3807 : edgeBlock 13 641 6 64 := by decide +kernel
  exact ⟨b3798, b3799, b3800, b3801, b3806, b3807⟩

set_option maxHeartbeats 0 in
private theorem grp238 : seedBlock 6 256 := by
  have b3808 : edgeBlock 13 641 7 0 := joinBlocks grp237.2.2.2.2.1 grp237.2.2.2.2.2
  have b3809 : edgeBlock 13 641 7 128 := by decide +kernel
  have b3810 : edgeBlock 13 641 8 0 := joinBlocks b3808 b3809
  have b3811 : edgeBlock 13 641 8 256 := by decide +kernel
  have b3812 : edgeBlock 13 641 9 0 := joinBlocks b3810 b3811
  have b3813 : edgeBlock 13 641 9 512 := by decide +kernel
  have b3814 : edgeBlock 13 641 10 0 := joinBlocks b3812 b3813
  have b3815 : passed 14 641 := fromEdges (by decide +kernel) b3814
  have b3816 : seedBlock 0 311 := seedFromChild b3815
  have b3817 : seedBlock 1 310 := joinBlocks grp237.2.2.2.1 b3816
  have b3818 : seedBlock 2 308 := joinBlocks grp237.2.2.1 b3817
  have b3819 : seedBlock 3 304 := joinBlocks grp237.2.1 b3818
  have b3820 : seedBlock 3 312 := by decide +kernel
  have b3821 : seedBlock 4 304 := joinBlocks b3819 b3820
  have b3822 : seedBlock 5 288 := joinBlocks grp237.1 b3821
  have b3823 : seedBlock 6 256 := joinBlocks grp235 b3822
  exact b3823

set_option maxHeartbeats 0 in
private theorem grp239 : edgeBlock 13 659 8 0 ∧ edgeBlock 13 659 8 256 := by
  have b3824 : edgeBlock 13 659 1 0 := by decide +kernel
  have b3825 : edgeBlock 13 659 1 2 := by decide +kernel
  have b3826 : edgeBlock 13 659 2 0 := joinBlocks b3824 b3825
  have b3827 : edgeBlock 13 659 2 4 := by decide +kernel
  have b3828 : edgeBlock 13 659 3 0 := joinBlocks b3826 b3827
  have b3829 : edgeBlock 13 659 3 8 := by decide +kernel
  have b3830 : edgeBlock 13 659 4 0 := joinBlocks b3828 b3829
  have b3831 : edgeBlock 13 659 4 16 := by decide +kernel
  have b3832 : edgeBlock 13 659 5 0 := joinBlocks b3830 b3831
  have b3833 : edgeBlock 13 659 5 32 := by decide +kernel
  have b3834 : edgeBlock 13 659 6 0 := joinBlocks b3832 b3833
  have b3835 : edgeBlock 13 659 6 64 := by decide +kernel
  have b3836 : edgeBlock 13 659 7 0 := joinBlocks b3834 b3835
  have b3837 : edgeBlock 13 659 7 128 := by decide +kernel
  have b3838 : edgeBlock 13 659 8 0 := joinBlocks b3836 b3837
  have b3839 : edgeBlock 13 659 8 256 := by decide +kernel
  exact ⟨b3838, b3839⟩

set_option maxHeartbeats 0 in
private theorem grp240 : seedBlock 5 320 ∧ seedBlock 3 352 := by
  have b3840 : edgeBlock 13 659 9 0 := joinBlocks grp239.1 grp239.2
  have b3841 : edgeBlock 13 659 9 512 := by decide +kernel
  have b3842 : edgeBlock 13 659 10 0 := joinBlocks b3840 b3841
  have b3843 : passed 14 659 := fromEdges (by decide +kernel) b3842
  have b3844 : seedBlock 0 320 := seedFromChild b3843
  have b3845 : seedBlock 0 321 := by decide +kernel
  have b3846 : seedBlock 1 320 := joinBlocks b3844 b3845
  have b3847 : seedBlock 1 322 := by decide +kernel
  have b3848 : seedBlock 2 320 := joinBlocks b3846 b3847
  have b3849 : seedBlock 2 324 := by decide +kernel
  have b3850 : seedBlock 3 320 := joinBlocks b3848 b3849
  have b3851 : seedBlock 3 328 := by decide +kernel
  have b3852 : seedBlock 4 320 := joinBlocks b3850 b3851
  have b3853 : seedBlock 4 336 := by decide +kernel
  have b3854 : seedBlock 5 320 := joinBlocks b3852 b3853
  have b3855 : seedBlock 3 352 := by decide +kernel
  exact ⟨b3854, b3855⟩

set_option maxHeartbeats 0 in
private theorem grp241 : seedBlock 7 256 ∧ seedBlock 3 384 ∧ seedBlock 1 392 ∧ seedBlock 0 394 ∧ edgeBlock 13 809 7 0 := by
  have b3856 : seedBlock 3 360 := by decide +kernel
  have b3857 : seedBlock 4 352 := joinBlocks grp240.2 b3856
  have b3858 : seedBlock 2 368 := by decide +kernel
  have b3859 : seedBlock 2 372 := by decide +kernel
  have b3860 : seedBlock 3 368 := joinBlocks b3858 b3859
  have b3861 : seedBlock 3 376 := by decide +kernel
  have b3862 : seedBlock 4 368 := joinBlocks b3860 b3861
  have b3863 : seedBlock 5 352 := joinBlocks b3857 b3862
  have b3864 : seedBlock 6 320 := joinBlocks grp240.1 b3863
  have b3865 : seedBlock 7 256 := joinBlocks grp238 b3864
  have b3866 : seedBlock 3 384 := by decide +kernel
  have b3867 : seedBlock 1 392 := by decide +kernel
  have b3868 : seedBlock 0 394 := by decide +kernel
  have b3869 : edgeBlock 13 809 6 0 := by decide +kernel
  have b3870 : edgeBlock 13 809 6 64 := by decide +kernel
  have b3871 : edgeBlock 13 809 7 0 := joinBlocks b3869 b3870
  exact ⟨b3865, b3866, b3867, b3868, b3871⟩

set_option maxHeartbeats 0 in
private theorem grp242 : seedBlock 5 384 ∧ seedBlock 3 416 := by
  have b3872 : edgeBlock 13 809 7 128 := by decide +kernel
  have b3873 : edgeBlock 13 809 8 0 := joinBlocks grp241.2.2.2.2 b3872
  have b3874 : edgeBlock 13 809 8 256 := by decide +kernel
  have b3875 : edgeBlock 13 809 9 0 := joinBlocks b3873 b3874
  have b3876 : edgeBlock 13 809 9 512 := by decide +kernel
  have b3877 : edgeBlock 13 809 10 0 := joinBlocks b3875 b3876
  have b3878 : passed 14 809 := fromEdges (by decide +kernel) b3877
  have b3879 : seedBlock 0 395 := seedFromChild b3878
  have b3880 : seedBlock 1 394 := joinBlocks grp241.2.2.2.1 b3879
  have b3881 : seedBlock 2 392 := joinBlocks grp241.2.2.1 b3880
  have b3882 : seedBlock 2 396 := by decide +kernel
  have b3883 : seedBlock 3 392 := joinBlocks b3881 b3882
  have b3884 : seedBlock 4 384 := joinBlocks grp241.2.1 b3883
  have b3885 : seedBlock 4 400 := by decide +kernel
  have b3886 : seedBlock 5 384 := joinBlocks b3884 b3885
  have b3887 : seedBlock 3 416 := by decide +kernel
  exact ⟨b3886, b3887⟩

set_option maxHeartbeats 0 in
private theorem grp243 : seedBlock 6 384 ∧ seedBlock 5 448 ∧ seedBlock 4 480 ∧ seedBlock 2 496 ∧ seedBlock 1 500 ∧ seedBlock 1 502 := by
  have b3888 : seedBlock 3 424 := by decide +kernel
  have b3889 : seedBlock 4 416 := joinBlocks grp242.2 b3888
  have b3890 : seedBlock 4 432 := by decide +kernel
  have b3891 : seedBlock 5 416 := joinBlocks b3889 b3890
  have b3892 : seedBlock 6 384 := joinBlocks grp242.1 b3891
  have b3893 : seedBlock 4 448 := by decide +kernel
  have b3894 : seedBlock 4 464 := by decide +kernel
  have b3895 : seedBlock 5 448 := joinBlocks b3893 b3894
  have b3896 : seedBlock 3 480 := by decide +kernel
  have b3897 : seedBlock 3 488 := by decide +kernel
  have b3898 : seedBlock 4 480 := joinBlocks b3896 b3897
  have b3899 : seedBlock 2 496 := by decide +kernel
  have b3900 : seedBlock 0 500 := by decide +kernel
  have b3901 : seedBlock 0 501 := by decide +kernel
  have b3902 : seedBlock 1 500 := joinBlocks b3900 b3901
  have b3903 : seedBlock 1 502 := by decide +kernel
  exact ⟨b3892, b3895, b3898, b3899, b3902, b3903⟩

set_option maxHeartbeats 0 in
private theorem grp244 : seedBlock 9 0 ∧ seedBlock 6 512 ∧ seedBlock 4 576 ∧ seedBlock 4 592 := by
  have b3904 : seedBlock 2 500 := joinBlocks grp243.2.2.2.2.1 grp243.2.2.2.2.2
  have b3905 : seedBlock 3 496 := joinBlocks grp243.2.2.2.1 b3904
  have b3906 : seedBlock 3 504 := by decide +kernel
  have b3907 : seedBlock 4 496 := joinBlocks b3905 b3906
  have b3908 : seedBlock 5 480 := joinBlocks grp243.2.2.1 b3907
  have b3909 : seedBlock 6 448 := joinBlocks grp243.2.1 b3908
  have b3910 : seedBlock 7 384 := joinBlocks grp243.1 b3909
  have b3911 : seedBlock 8 256 := joinBlocks grp241.1 b3910
  have b3912 : seedBlock 9 0 := joinBlocks grp229.1 b3911
  have b3913 : seedBlock 4 512 := by decide +kernel
  have b3914 : seedBlock 4 528 := by decide +kernel
  have b3915 : seedBlock 5 512 := joinBlocks b3913 b3914
  have b3916 : seedBlock 5 544 := by decide +kernel
  have b3917 : seedBlock 6 512 := joinBlocks b3915 b3916
  have b3918 : seedBlock 4 576 := by decide +kernel
  have b3919 : seedBlock 4 592 := by decide +kernel
  exact ⟨b3912, b3917, b3918, b3919⟩

set_option maxHeartbeats 0 in
private theorem grp245 : seedBlock 7 512 ∧ seedBlock 6 640 ∧ seedBlock 5 704 ∧ seedBlock 4 736 ∧ seedBlock 4 752 := by
  have b3920 : seedBlock 5 576 := joinBlocks grp244.2.2.1 grp244.2.2.2
  have b3921 : seedBlock 4 608 := by decide +kernel
  have b3922 : seedBlock 3 624 := by decide +kernel
  have b3923 : seedBlock 3 632 := by decide +kernel
  have b3924 : seedBlock 4 624 := joinBlocks b3922 b3923
  have b3925 : seedBlock 5 608 := joinBlocks b3921 b3924
  have b3926 : seedBlock 6 576 := joinBlocks b3920 b3925
  have b3927 : seedBlock 7 512 := joinBlocks grp244.2.1 b3926
  have b3928 : seedBlock 5 640 := by decide +kernel
  have b3929 : seedBlock 4 672 := by decide +kernel
  have b3930 : seedBlock 4 688 := by decide +kernel
  have b3931 : seedBlock 5 672 := joinBlocks b3929 b3930
  have b3932 : seedBlock 6 640 := joinBlocks b3928 b3931
  have b3933 : seedBlock 5 704 := by decide +kernel
  have b3934 : seedBlock 4 736 := by decide +kernel
  have b3935 : seedBlock 4 752 := by decide +kernel
  exact ⟨b3927, b3932, b3933, b3934, b3935⟩

set_option maxHeartbeats 0 in
private theorem grp246 : seedBlock 8 512 ∧ seedBlock 7 768 ∧ seedBlock 5 896 := by
  have b3936 : seedBlock 5 736 := joinBlocks grp245.2.2.2.1 grp245.2.2.2.2
  have b3937 : seedBlock 6 704 := joinBlocks grp245.2.2.1 b3936
  have b3938 : seedBlock 7 640 := joinBlocks grp245.2.1 b3937
  have b3939 : seedBlock 8 512 := joinBlocks grp245.1 b3938
  have b3940 : seedBlock 4 768 := by decide +kernel
  have b3941 : seedBlock 4 784 := by decide +kernel
  have b3942 : seedBlock 5 768 := joinBlocks b3940 b3941
  have b3943 : seedBlock 4 800 := by decide +kernel
  have b3944 : seedBlock 4 816 := by decide +kernel
  have b3945 : seedBlock 5 800 := joinBlocks b3943 b3944
  have b3946 : seedBlock 6 768 := joinBlocks b3942 b3945
  have b3947 : seedBlock 5 832 := by decide +kernel
  have b3948 : seedBlock 5 864 := by decide +kernel
  have b3949 : seedBlock 6 832 := joinBlocks b3947 b3948
  have b3950 : seedBlock 7 768 := joinBlocks b3946 b3949
  have b3951 : seedBlock 5 896 := by decide +kernel
  exact ⟨b3939, b3950, b3951⟩

set_option maxHeartbeats 0 in
private theorem grp247 : seedBlock 10 0 ∧ seedBlock 7 1024 := by
  have b3952 : seedBlock 5 928 := by decide +kernel
  have b3953 : seedBlock 6 896 := joinBlocks grp246.2.2 b3952
  have b3954 : seedBlock 5 960 := by decide +kernel
  have b3955 : seedBlock 5 992 := by decide +kernel
  have b3956 : seedBlock 6 960 := joinBlocks b3954 b3955
  have b3957 : seedBlock 7 896 := joinBlocks b3953 b3956
  have b3958 : seedBlock 8 768 := joinBlocks grp246.2.1 b3957
  have b3959 : seedBlock 9 512 := joinBlocks grp246.1 b3958
  have b3960 : seedBlock 10 0 := joinBlocks grp244.1 b3959
  have b3961 : seedBlock 5 1024 := by decide +kernel
  have b3962 : seedBlock 5 1056 := by decide +kernel
  have b3963 : seedBlock 6 1024 := joinBlocks b3961 b3962
  have b3964 : seedBlock 5 1088 := by decide +kernel
  have b3965 : seedBlock 5 1120 := by decide +kernel
  have b3966 : seedBlock 6 1088 := joinBlocks b3964 b3965
  have b3967 : seedBlock 7 1024 := joinBlocks b3963 b3966
  exact ⟨b3960, b3967⟩

set_option maxHeartbeats 0 in
private theorem grp248 : seedBlock 8 1024 ∧ seedBlock 7 1280 ∧ seedBlock 6 1408 := by
  have b3968 : seedBlock 5 1152 := by decide +kernel
  have b3969 : seedBlock 5 1184 := by decide +kernel
  have b3970 : seedBlock 6 1152 := joinBlocks b3968 b3969
  have b3971 : seedBlock 6 1216 := by decide +kernel
  have b3972 : seedBlock 7 1152 := joinBlocks b3970 b3971
  have b3973 : seedBlock 8 1024 := joinBlocks grp247.2 b3972
  have b3974 : seedBlock 5 1280 := by decide +kernel
  have b3975 : seedBlock 5 1312 := by decide +kernel
  have b3976 : seedBlock 6 1280 := joinBlocks b3974 b3975
  have b3977 : seedBlock 5 1344 := by decide +kernel
  have b3978 : seedBlock 5 1376 := by decide +kernel
  have b3979 : seedBlock 6 1344 := joinBlocks b3977 b3978
  have b3980 : seedBlock 7 1280 := joinBlocks b3976 b3979
  have b3981 : seedBlock 5 1408 := by decide +kernel
  have b3982 : seedBlock 5 1440 := by decide +kernel
  have b3983 : seedBlock 6 1408 := joinBlocks b3981 b3982
  exact ⟨b3973, b3980, b3983⟩

set_option maxHeartbeats 0 in
private theorem grp249 : seedBlock 9 1024 ∧ seedBlock 8 1536 ∧ seedBlock 7 1792 ∧ seedBlock 6 1920 ∧ seedBlock 6 1984 := by
  have b3984 : seedBlock 5 1472 := by decide +kernel
  have b3985 : seedBlock 5 1504 := by decide +kernel
  have b3986 : seedBlock 6 1472 := joinBlocks b3984 b3985
  have b3987 : seedBlock 7 1408 := joinBlocks grp248.2.2 b3986
  have b3988 : seedBlock 8 1280 := joinBlocks grp248.2.1 b3987
  have b3989 : seedBlock 9 1024 := joinBlocks grp248.1 b3988
  have b3990 : seedBlock 6 1536 := by decide +kernel
  have b3991 : seedBlock 6 1600 := by decide +kernel
  have b3992 : seedBlock 7 1536 := joinBlocks b3990 b3991
  have b3993 : seedBlock 7 1664 := by decide +kernel
  have b3994 : seedBlock 8 1536 := joinBlocks b3992 b3993
  have b3995 : seedBlock 6 1792 := by decide +kernel
  have b3996 : seedBlock 6 1856 := by decide +kernel
  have b3997 : seedBlock 7 1792 := joinBlocks b3995 b3996
  have b3998 : seedBlock 6 1920 := by decide +kernel
  have b3999 : seedBlock 6 1984 := by decide +kernel
  exact ⟨b3989, b3994, b3997, b3998, b3999⟩

set_option maxHeartbeats 0 in
private theorem grp250 : seedBlock 11 0 ∧ seedBlock 9 2048 ∧ seedBlock 7 2560 ∧ seedBlock 7 2688 := by
  have b4000 : seedBlock 7 1920 := joinBlocks grp249.2.2.2.1 grp249.2.2.2.2
  have b4001 : seedBlock 8 1792 := joinBlocks grp249.2.2.1 b4000
  have b4002 : seedBlock 9 1536 := joinBlocks grp249.2.1 b4001
  have b4003 : seedBlock 10 1024 := joinBlocks grp249.1 b4002
  have b4004 : seedBlock 11 0 := joinBlocks grp247.1 b4003
  have b4005 : seedBlock 6 2048 := by decide +kernel
  have b4006 : seedBlock 6 2112 := by decide +kernel
  have b4007 : seedBlock 7 2048 := joinBlocks b4005 b4006
  have b4008 : seedBlock 7 2176 := by decide +kernel
  have b4009 : seedBlock 8 2048 := joinBlocks b4007 b4008
  have b4010 : seedBlock 7 2304 := by decide +kernel
  have b4011 : seedBlock 7 2432 := by decide +kernel
  have b4012 : seedBlock 8 2304 := joinBlocks b4010 b4011
  have b4013 : seedBlock 9 2048 := joinBlocks b4009 b4012
  have b4014 : seedBlock 7 2560 := by decide +kernel
  have b4015 : seedBlock 7 2688 := by decide +kernel
  exact ⟨b4004, b4013, b4014, b4015⟩

set_option maxHeartbeats 0 in
private theorem grp251 : seedBlock 10 2048 ∧ seedBlock 9 3072 ∧ seedBlock 9 3584 := by
  have b4016 : seedBlock 8 2560 := joinBlocks grp250.2.2.1 grp250.2.2.2
  have b4017 : seedBlock 7 2816 := by decide +kernel
  have b4018 : seedBlock 7 2944 := by decide +kernel
  have b4019 : seedBlock 8 2816 := joinBlocks b4017 b4018
  have b4020 : seedBlock 9 2560 := joinBlocks b4016 b4019
  have b4021 : seedBlock 10 2048 := joinBlocks grp250.2.1 b4020
  have b4022 : seedBlock 7 3072 := by decide +kernel
  have b4023 : seedBlock 7 3200 := by decide +kernel
  have b4024 : seedBlock 8 3072 := joinBlocks b4022 b4023
  have b4025 : seedBlock 7 3328 := by decide +kernel
  have b4026 : seedBlock 7 3456 := by decide +kernel
  have b4027 : seedBlock 8 3328 := joinBlocks b4025 b4026
  have b4028 : seedBlock 9 3072 := joinBlocks b4024 b4027
  have b4029 : seedBlock 8 3584 := by decide +kernel
  have b4030 : seedBlock 8 3840 := by decide +kernel
  have b4031 : seedBlock 9 3584 := joinBlocks b4029 b4030
  exact ⟨b4021, b4028, b4031⟩

set_option maxHeartbeats 0 in
private theorem grp252 : seedBlock 12 0 ∧ seedBlock 11 4096 ∧ seedBlock 9 6144 ∧ seedBlock 9 6656 := by
  have b4032 : seedBlock 10 3072 := joinBlocks grp251.2.1 grp251.2.2
  have b4033 : seedBlock 11 2048 := joinBlocks grp251.1 b4032
  have b4034 : seedBlock 12 0 := joinBlocks grp250.1 b4033
  have b4035 : seedBlock 8 4096 := by decide +kernel
  have b4036 : seedBlock 8 4352 := by decide +kernel
  have b4037 : seedBlock 9 4096 := joinBlocks b4035 b4036
  have b4038 : seedBlock 8 4608 := by decide +kernel
  have b4039 : seedBlock 8 4864 := by decide +kernel
  have b4040 : seedBlock 9 4608 := joinBlocks b4038 b4039
  have b4041 : seedBlock 10 4096 := joinBlocks b4037 b4040
  have b4042 : seedBlock 9 5120 := by decide +kernel
  have b4043 : seedBlock 9 5632 := by decide +kernel
  have b4044 : seedBlock 10 5120 := joinBlocks b4042 b4043
  have b4045 : seedBlock 11 4096 := joinBlocks b4041 b4044
  have b4046 : seedBlock 9 6144 := by decide +kernel
  have b4047 : seedBlock 9 6656 := by decide +kernel
  exact ⟨b4034, b4045, b4046, b4047⟩

set_option maxHeartbeats 0 in
private theorem grp253 : seedBlock 13 0 ∧ seedBlock 12 8192 := by
  have b4048 : seedBlock 10 6144 := joinBlocks grp252.2.2.1 grp252.2.2.2
  have b4049 : seedBlock 9 7168 := by decide +kernel
  have b4050 : seedBlock 9 7680 := by decide +kernel
  have b4051 : seedBlock 10 7168 := joinBlocks b4049 b4050
  have b4052 : seedBlock 11 6144 := joinBlocks b4048 b4051
  have b4053 : seedBlock 12 4096 := joinBlocks grp252.2.1 b4052
  have b4054 : seedBlock 13 0 := joinBlocks grp252.1 b4053
  have b4055 : seedBlock 9 8192 := by decide +kernel
  have b4056 : seedBlock 9 8704 := by decide +kernel
  have b4057 : seedBlock 10 8192 := joinBlocks b4055 b4056
  have b4058 : seedBlock 10 9216 := by decide +kernel
  have b4059 : seedBlock 11 8192 := joinBlocks b4057 b4058
  have b4060 : seedBlock 10 10240 := by decide +kernel
  have b4061 : seedBlock 10 11264 := by decide +kernel
  have b4062 : seedBlock 11 10240 := joinBlocks b4060 b4061
  have b4063 : seedBlock 12 8192 := joinBlocks b4059 b4062
  exact ⟨b4054, b4063⟩

set_option maxHeartbeats 0 in
private theorem grp254 : seedBlock 14 0 ∧ seedBlock 13 16384 ∧ seedBlock 11 24576 ∧ seedBlock 11 26624 := by
  have b4064 : seedBlock 10 12288 := by decide +kernel
  have b4065 : seedBlock 10 13312 := by decide +kernel
  have b4066 : seedBlock 11 12288 := joinBlocks b4064 b4065
  have b4067 : seedBlock 11 14336 := by decide +kernel
  have b4068 : seedBlock 12 12288 := joinBlocks b4066 b4067
  have b4069 : seedBlock 13 8192 := joinBlocks grp253.2 b4068
  have b4070 : seedBlock 14 0 := joinBlocks grp253.1 b4069
  have b4071 : seedBlock 11 16384 := by decide +kernel
  have b4072 : seedBlock 11 18432 := by decide +kernel
  have b4073 : seedBlock 12 16384 := joinBlocks b4071 b4072
  have b4074 : seedBlock 11 20480 := by decide +kernel
  have b4075 : seedBlock 11 22528 := by decide +kernel
  have b4076 : seedBlock 12 20480 := joinBlocks b4074 b4075
  have b4077 : seedBlock 13 16384 := joinBlocks b4073 b4076
  have b4078 : seedBlock 11 24576 := by decide +kernel
  have b4079 : seedBlock 11 26624 := by decide +kernel
  exact ⟨b4070, b4077, b4078, b4079⟩

set_option maxHeartbeats 0 in
private theorem grp255 : seedBlock 15 0 ∧ seedBlock 14 32768 ∧ seedBlock 13 49152 ∧ seedBlock 12 57344 := by
  have b4080 : seedBlock 12 24576 := joinBlocks grp254.2.2.1 grp254.2.2.2
  have b4081 : seedBlock 12 28672 := by decide +kernel
  have b4082 : seedBlock 13 24576 := joinBlocks b4080 b4081
  have b4083 : seedBlock 14 16384 := joinBlocks grp254.2.1 b4082
  have b4084 : seedBlock 15 0 := joinBlocks grp254.1 b4083
  have b4085 : seedBlock 12 32768 := by decide +kernel
  have b4086 : seedBlock 12 36864 := by decide +kernel
  have b4087 : seedBlock 13 32768 := joinBlocks b4085 b4086
  have b4088 : seedBlock 12 40960 := by decide +kernel
  have b4089 : seedBlock 12 45056 := by decide +kernel
  have b4090 : seedBlock 13 40960 := joinBlocks b4088 b4089
  have b4091 : seedBlock 14 32768 := joinBlocks b4087 b4090
  have b4092 : seedBlock 12 49152 := by decide +kernel
  have b4093 : seedBlock 12 53248 := by decide +kernel
  have b4094 : seedBlock 13 49152 := joinBlocks b4092 b4093
  have b4095 : seedBlock 12 57344 := by decide +kernel
  exact ⟨b4084, b4091, b4094, b4095⟩

set_option maxHeartbeats 0 in
private theorem grp256 : seedBlock 16 0 ∧ seedBlock 14 65536 ∧ seedBlock 13 81920 ∧ seedBlock 12 90112 := by
  have b4096 : seedBlock 12 61440 := by decide +kernel
  have b4097 : seedBlock 13 57344 := joinBlocks grp255.2.2.2 b4096
  have b4098 : seedBlock 14 49152 := joinBlocks grp255.2.2.1 b4097
  have b4099 : seedBlock 15 32768 := joinBlocks grp255.2.1 b4098
  have b4100 : seedBlock 16 0 := joinBlocks grp255.1 b4099
  have b4101 : seedBlock 12 65536 := by decide +kernel
  have b4102 : seedBlock 12 69632 := by decide +kernel
  have b4103 : seedBlock 13 65536 := joinBlocks b4101 b4102
  have b4104 : seedBlock 12 73728 := by decide +kernel
  have b4105 : seedBlock 12 77824 := by decide +kernel
  have b4106 : seedBlock 13 73728 := joinBlocks b4104 b4105
  have b4107 : seedBlock 14 65536 := joinBlocks b4103 b4106
  have b4108 : seedBlock 12 81920 := by decide +kernel
  have b4109 : seedBlock 12 86016 := by decide +kernel
  have b4110 : seedBlock 13 81920 := joinBlocks b4108 b4109
  have b4111 : seedBlock 12 90112 := by decide +kernel
  exact ⟨b4100, b4107, b4110, b4111⟩

set_option maxHeartbeats 0 in
private theorem grp257 : seedBlock 17 0 := by
  have b4112 : seedBlock 12 94208 := by decide +kernel
  have b4113 : seedBlock 13 90112 := joinBlocks grp256.2.2.2 b4112
  have b4114 : seedBlock 14 81920 := joinBlocks grp256.2.2.1 b4113
  have b4115 : seedBlock 15 65536 := joinBlocks grp256.2.1 b4114
  have b4116 : seedBlock 13 98304 := by decide +kernel
  have b4117 : seedBlock 13 106496 := by decide +kernel
  have b4118 : seedBlock 14 98304 := joinBlocks b4116 b4117
  have b4119 : seedBlock 13 114688 := by decide +kernel
  have b4120 : seedBlock 13 122880 := by decide +kernel
  have b4121 : seedBlock 14 114688 := joinBlocks b4119 b4120
  have b4122 : seedBlock 15 98304 := joinBlocks b4118 b4121
  have b4123 : seedBlock 16 65536 := joinBlocks b4115 b4122
  have b4124 : seedBlock 17 0 := joinBlocks grp256.1 b4123
  exact b4124

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 14) (bad : ¬ (OMA.S_oeis_a235146.revbits q).Prime) : passed 14 q :=
  seed_of_blocks grp257 q hp ho lo hi bad

end A235146Index15

namespace A235146Index15
open A235146Bridge A235146StableSeed OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 56805452899997) : A235145 k ≤ 14 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 56805452899996
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse48 leaf
    (fun n h => A235146WideReverse.reverse48_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 46 ≤ 48))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index15Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 15} 56805452899997 := by
  refine ⟨A235146RecordOrbits.N56805452899997.preperiod, ?_⟩
  intro k hk
  change A235145 k = 15 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega

theorem directional_counterexample :
    IsLeast {k : ℕ | A235145 k = 15} 56805452899997 ∧ A056539 56805452899997 < 56805452899997 := by
  refine ⟨minimum, ?_⟩
  rw [A235146RecordOrbits.N56805452899997.transformed]
  decide

end A235146Index15
