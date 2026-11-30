import OMAStatements.S_oeis_a235146

/-! The least initial value of preperiod fourteen in OEIS A235145 is 3920224684927.
The certificate checks all smaller inputs and the witness orbit in the kernel.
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

namespace A235146Chain

open OMA.S_oeis_a235146 A235146Bridge

inductive UpChain : ℕ → ℕ → Prop
  | base {p : ℕ} (hp : p.Prime) (hlo : 19 ≤ p) : UpChain 0 p
  | step {d p q c : ℕ} (hp : p.Prime)
      (hrev : revbits (q*c) = p) (heq : revbits p = q*c)
      (hc : 3 ≤ c) (hod : c % 2 = 1) (prev : UpChain d q) :
      UpChain (d+1) p

theorem of_bad {h p : ℕ} (hp : p.Prime) (hn : ¬ Good h p) : UpChain h p := by
  induction h generalizing p with
  | zero =>
    apply UpChain.base hp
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
    refine UpChain.step hp ?_ hc (by have := Nat.odd_iff.mp hcodd; omega)
      (Nat.odd_iff.mp hcodd) (ih hprime hbad)
    rw [← hc]
    exact reversal_involutive hpodd

end A235146Chain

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

namespace N3920224684927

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

private theorem step0 : A235027 3920224684927 = 4377752892455 := by
  exact mapped3920224684927

private theorem step1 : A235027 4377752892455 = 4744053836575 := by
  change A235027 (5*875550578491) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped875550578491]

private theorem step2 : A235027 4744053836575 = 6437960685125 := by
  change A235027 (5*5*189762153463) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped189762153463]

private theorem step3 : A235027 6437960685125 = 5066176383625 := by
  change A235027 (5*5*5*51503685481) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped51503685481]

private theorem step4 : A235027 5066176383625 = 6440057614375 := by
  change A235027 (5*5*5*7*5789915867) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped5789915867]

private theorem step5 : A235027 6440057614375 = 6197624103125 := by
  change A235027 (5*5*5*5*7*11*133819379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped133819379]

private theorem step6 : A235027 6197624103125 = 6440057903125 := by
  change A235027 (5*5*5*5*5*7*13*21793843) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped21793843]

private theorem step7 : A235027 6440057903125 = 6683194984375 := by
  change A235027 (5*5*5*5*5*7*7*11*3823411) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped3823411]

private theorem step8 : A235027 6683194984375 = 7433391109375 := by
  change A235027 (5*5*5*5*5*5*7*7*13*671467) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped671467]

private theorem step9 : A235027 7433391109375 = 16337507265625 := by
  change A235027 (5*5*5*5*5*5*7*7*11*11*80239) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped80239]

private theorem step10 : A235027 16337507265625 = 9799062109375 := by
  change A235027 (5*5*5*5*5*5*5*7*7*13*13*25253) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped25253]

private theorem step11 : A235027 9799062109375 = 23293547265625 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*11*4231) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped4231]

private theorem step12 : A235027 23293547265625 = 25765673828125 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*13*13*19*379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped19, mapped379]

private theorem step13 : A235027 25765673828125 = 31134619140625 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*7*7*11*11*89) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped89]

private theorem step14 : A235027 31134619140625 = 26344677734375 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*7*7*7*11*13*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

private theorem step15 : A235027 26344677734375 = 31134619140625 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*7*7*7*11*11*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

theorem preperiod : A235145 3920224684927 = 14 := by
  have h0 : A235027^[0] 3920224684927 = 3920224684927 := rfl
  have h1 : A235027^[1] 3920224684927 = 4377752892455 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 3920224684927 = 4744053836575 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 3920224684927 = 6437960685125 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 3920224684927 = 5066176383625 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 3920224684927 = 6440057614375 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 3920224684927 = 6197624103125 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 3920224684927 = 6440057903125 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 3920224684927 = 6683194984375 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 3920224684927 = 7433391109375 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 3920224684927 = 16337507265625 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 3920224684927 = 9799062109375 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 3920224684927 = 23293547265625 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  have h13 : A235027^[13] 3920224684927 = 25765673828125 := by
    rw [show 13 = 12+1 by rfl, iterate_succ_apply', h12, step12]
  have h14 : A235027^[14] 3920224684927 = 31134619140625 := by
    rw [show 14 = 13+1 by rfl, iterate_succ_apply', h13, step13]
  have h15 : A235027^[15] 3920224684927 = 26344677734375 := by
    rw [show 15 = 14+1 by rfl, iterate_succ_apply', h14, step14]
  have h16 : A235027^[16] 3920224684927 = 31134619140625 := by
    rw [show 16 = 15+1 by rfl, iterate_succ_apply', h15, step15]
  apply A235146Orbit.exact_preperiod (d := 13)
  · exact h16.trans h14.symm
  · change A235027^[15] 3920224684927 ≠ A235027^[13] 3920224684927
    rw [h15, h13]
    decide

theorem transformed : A056539 3920224684927 = 4377752892455 := by decide

end N3920224684927

end A235146RecordOrbits

namespace A235146Index14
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

/-- After removing r nonlinear prime-factor steps from a 42-bit input,
the next composite reversal has at most 42-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 3920224684926 else (2^(44-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(42-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index14

namespace A235146Index14
open A235146WideReverse

def candidates : List ℕ := [
  649430785519, 931155140897, 957828034573, 1118266188383, 1168695224789,
  1198053578503, 1200350462011, 1230298907479, 1280908612267, 1305859549429,
  1426930764163, 1588023466889, 1702970324453, 1706559630079, 1740790932301,
  1873352481059, 1875555948923, 2037502263611, 2082633474199, 2166426975551,
  2233749322183, 2303824470583, 2314979919061, 2331445487071, 2334169692067,
  2349024356911, 2360904182719, 2369509216951, 2418024966169, 2491393836973,
  2550340410719, 2612578061273, 2632316036293, 2652071630081, 2725135345591,
  2822954562871, 2827059746573, 3032554574239, 3081945274871, 3093152794799,
  3103354996459, 3112241810273, 3127604354317, 3185342648143, 3245309285279,
  3256342211413, 3280895156249, 3344868052627, 3380947270747, 3386602955821,
  3421140223021, 3488740409387, 3559652424487, 3569770497407, 3576473185853,
  3607877785643, 3608953709429, 3654794461639, 3659392300813, 3679799994067,
  3708368105531, 3717234171341, 3730282692043, 3735282303563, 3761960685079,
  3791333192653, 3808145648903, 3835549720949, 3837426516229, 3837775475887,
  3896266883611, 3903969930557, 3911307912541]

def leaf (p : ℕ) : Bool := candidates.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 13 || !possible p || scan A235146WideReverse.reverse48 leaf 13 p

end A235146Index14

namespace A235146Index14
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(42-2*r)-1)/q - 3)/2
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

theorem seedFromChild {i : ℕ} (child : passed 13 (2*i+19)) : seedBlock 0 i := by
  change scan reverse48 leaf 13 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(42-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 15 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 13) : passed 13 q := by
  have small : q ≤ 52428 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 15) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Index14

namespace A235146Index14
open A235146Enumeration (of_allBefore)

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 13) :
    cap r < 2^(42-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 13) :
    cap (r+1) = (2^(42-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^42, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 13 →
      scan rev leaf 13 q = true)
    {p : ℕ} (chain : UpChain 13 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 13) (hpbound : p ≤ cap (13-d)) :
      scan rev leaf (13-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 13-(d+1)
      have hrlt : r < 13 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(42-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(42-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 13-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(42-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(42-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index14

/-!
The terminal reverse-search frontier contains 73 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 13`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index14Leaves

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

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p331 : Nat.Prime 331 := by norm_num

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p613 : Nat.Prime 613 := by norm_num

private theorem p691 : Nat.Prime 691 := by norm_num

private theorem p733 : Nat.Prime 733 := by norm_num

private theorem p739 : Nat.Prime 739 := by norm_num

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p769 : Nat.Prime 769 := by norm_num

private theorem p797 : Nat.Prime 797 := by norm_num

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p823 : Nat.Prime 823 := by norm_num

private theorem p947 : Nat.Prime 947 := by norm_num

private theorem p1093 : Nat.Prime 1093 := by norm_num

private theorem p1129 : Nat.Prime 1129 := by norm_num

private theorem p1181 : Nat.Prime 1181 := by norm_num

private theorem p1193 : Nat.Prime 1193 := by norm_num

private theorem p1201 : Nat.Prime 1201 := by norm_num

private theorem p1279 : Nat.Prime 1279 := by norm_num

private theorem p1297 : Nat.Prime 1297 := by norm_num

private theorem p1303 : Nat.Prime 1303 := by norm_num

private theorem p1481 : Nat.Prime 1481 := by norm_num

private theorem p1487 : Nat.Prime 1487 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1741 : Nat.Prime 1741 := by norm_num

private theorem p1861 : Nat.Prime 1861 := by norm_num

private theorem p1949 : Nat.Prime 1949 := by norm_num

private theorem p1987 : Nat.Prime 1987 := by norm_num

private theorem p2069 : Nat.Prime 2069 := by norm_num

private theorem p2083 : Nat.Prime 2083 := by norm_num

private theorem p2207 : Nat.Prime 2207 := by norm_num

private theorem p2243 : Nat.Prime 2243 := by norm_num

private theorem p2269 : Nat.Prime 2269 := by norm_num

private theorem p2281 : Nat.Prime 2281 := by norm_num

private theorem p2351 : Nat.Prime 2351 := by norm_num

private theorem p2393 : Nat.Prime 2393 := by norm_num

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p2473 : Nat.Prime 2473 := by norm_num

private theorem p2689 : Nat.Prime 2689 := by norm_num

private theorem p2903 : Nat.Prime 2903 := by norm_num

private theorem p3121 : Nat.Prime 3121 := by norm_num

private theorem p3137 : Nat.Prime 3137 := by norm_num

private theorem p3301 : Nat.Prime 3301 := by norm_num

private theorem p3347 : Nat.Prime 3347 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4373 : Nat.Prime 4373 := by norm_num

private theorem p4561 : Nat.Prime 4561 := by norm_num

private theorem p4657 : Nat.Prime 4657 := by norm_num

private theorem p4663 : Nat.Prime 4663 := by norm_num

private theorem p4703 : Nat.Prime 4703 := by norm_num

private theorem p4733 : Nat.Prime 4733 := by norm_num

private theorem p5309 : Nat.Prime 5309 := by norm_num

private theorem p5333 : Nat.Prime 5333 := by norm_num

private theorem p5393 : Nat.Prime 5393 := by norm_num

private theorem p5477 : Nat.Prime 5477 := by norm_num

private theorem p6053 : Nat.Prime 6053 := by norm_num

private theorem p6089 : Nat.Prime 6089 := by norm_num

private theorem p7561 : Nat.Prime 7561 := by norm_num

private theorem p8009 : Nat.Prime 8009 := by norm_num

private theorem p8863 : Nat.Prime 8863 := by norm_num

private theorem p9941 : Nat.Prime 9941 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p5051 : Nat.Prime 5051 := by norm_num

private theorem p10103 : Nat.Prime 10103 :=
  lucas 10103 5 [2, 5051] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5051 primeNil))

private theorem p5399 : Nat.Prime 5399 := by norm_num

private theorem p10799 : Nat.Prime 10799 :=
  lucas 10799 19 [2, 5399] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5399 primeNil))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p15289 : Nat.Prime 15289 :=
  lucas 15289 11 [2, 2, 2, 3, 7, 7, 13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p13 primeNil)))))))

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p15937 : Nat.Prime 15937 :=
  lucas 15937 7 [2, 2, 2, 2, 2, 2, 3, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p83 primeNil))))))))

private theorem p16699 : Nat.Prime 16699 :=
  lucas 16699 3 [2, 3, 11, 11, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p11 (primeCons p23 primeNil)))))

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 :=
  lucas 17989 2 [2, 2, 3, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1499 primeNil))))

private theorem p19801 : Nat.Prime 19801 :=
  lucas 19801 13 [2, 2, 2, 3, 3, 5, 5, 11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p11 primeNil))))))))

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p21277 : Nat.Prime 21277 :=
  lucas 21277 6 [2, 2, 3, 3, 3, 197] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p197 primeNil))))))

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p23873 : Nat.Prime 23873 :=
  lucas 23873 3 [2, 2, 2, 2, 2, 2, 373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p373 primeNil)))))))

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p24107 : Nat.Prime 24107 :=
  lucas 24107 2 [2, 17, 709] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p709 primeNil)))

private theorem p367 : Nat.Prime 367 := by norm_num

private theorem p24223 : Nat.Prime 24223 :=
  lucas 24223 3 [2, 3, 11, 367] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p367 primeNil))))

private theorem p641 : Nat.Prime 641 := by norm_num

private theorem p24359 : Nat.Prime 24359 :=
  lucas 24359 11 [2, 19, 641] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p641 primeNil)))

private theorem p523 : Nat.Prime 523 := by norm_num

private theorem p27197 : Nat.Prime 27197 :=
  lucas 27197 2 [2, 2, 13, 523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p523 primeNil))))

private theorem p27691 : Nat.Prime 27691 :=
  lucas 27691 3 [2, 3, 5, 13, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p13 (primeCons p71 primeNil)))))

private theorem p30431 : Nat.Prime 30431 :=
  lucas 30431 11 [2, 5, 17, 179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p17 (primeCons p179 primeNil))))

private theorem p1609 : Nat.Prime 1609 := by norm_num

private theorem p16091 : Nat.Prime 16091 :=
  lucas 16091 6 [2, 5, 1609] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1609 primeNil)))

private theorem p32183 : Nat.Prime 32183 :=
  lucas 32183 5 [2, 16091] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p16091 primeNil))

private theorem p997 : Nat.Prime 997 := by norm_num

private theorem p47857 : Nat.Prime 47857 :=
  lucas 47857 7 [2, 2, 2, 2, 3, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p997 primeNil))))))

private theorem p2971 : Nat.Prime 2971 := by norm_num

private theorem p53479 : Nat.Prime 53479 :=
  lucas 53479 3 [2, 3, 3, 2971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p2971 primeNil))))

private theorem p66683 : Nat.Prime 66683 :=
  lucas 66683 5 [2, 7, 11, 433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p11 (primeCons p433 primeNil))))

private theorem p3727 : Nat.Prime 3727 := by norm_num

private theorem p89449 : Nat.Prime 89449 :=
  lucas 89449 11 [2, 2, 2, 3, 3727] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3727 primeNil)))))

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p91711 : Nat.Prime 91711 :=
  lucas 91711 11 [2, 3, 3, 5, 1019] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p1019 primeNil)))))

private theorem p94349 : Nat.Prime 94349 :=
  lucas 94349 2 [2, 2, 103, 229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p103 (primeCons p229 primeNil))))

private theorem p96017 : Nat.Prime 96017 :=
  lucas 96017 3 [2, 2, 2, 2, 17, 353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p353 primeNil))))))

private theorem p109891 : Nat.Prime 109891 :=
  lucas 109891 2 [2, 3, 3, 3, 5, 11, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p37 primeNil)))))))

private theorem p123059 : Nat.Prime 123059 :=
  lucas 123059 2 [2, 13, 4733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p4733 primeNil)))

private theorem p129229 : Nat.Prime 129229 :=
  lucas 129229 2 [2, 2, 3, 11, 11, 89] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p11 (primeCons p89 primeNil))))))

private theorem p132721 : Nat.Prime 132721 :=
  lucas 132721 22 [2, 2, 2, 2, 3, 5, 7, 79] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p79 primeNil))))))))

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p154877 : Nat.Prime 154877 :=
  lucas 154877 2 [2, 2, 31, 1249] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p1249 primeNil))))

private theorem p155191 : Nat.Prime 155191 :=
  lucas 155191 6 [2, 3, 5, 7, 739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p739 primeNil)))))

private theorem p14653 : Nat.Prime 14653 :=
  lucas 14653 2 [2, 2, 3, 3, 11, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p37 primeNil))))))

private theorem p175837 : Nat.Prime 175837 :=
  lucas 175837 2 [2, 2, 3, 14653] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p14653 primeNil))))

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p195817 : Nat.Prime 195817 :=
  lucas 195817 5 [2, 2, 2, 3, 41, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p199 primeNil))))))

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p46261 : Nat.Prime 46261 :=
  lucas 46261 2 [2, 2, 3, 3, 5, 257] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p257 primeNil))))))

private theorem p277567 : Nat.Prime 277567 :=
  lucas 277567 3 [2, 3, 46261] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p46261 primeNil)))

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p13757 : Nat.Prime 13757 :=
  lucas 13757 2 [2, 2, 19, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p181 primeNil))))

private theorem p357683 : Nat.Prime 357683 :=
  lucas 357683 2 [2, 13, 13757] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p13757 primeNil)))

private theorem p358987 : Nat.Prime 358987 :=
  lucas 358987 3 [2, 3, 19, 47, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p19 (primeCons p47 (primeCons p67 primeNil)))))

private theorem p191459 : Nat.Prime 191459 :=
  lucas 191459 2 [2, 29, 3301] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p29 (primeCons p3301 primeNil)))

private theorem p382919 : Nat.Prime 382919 :=
  lucas 382919 11 [2, 191459] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p191459 primeNil))

private theorem p1361 : Nat.Prime 1361 := by norm_num

private theorem p419189 : Nat.Prime 419189 :=
  lucas 419189 2 [2, 2, 7, 11, 1361] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p11 (primeCons p1361 primeNil)))))

private theorem p484751 : Nat.Prime 484751 :=
  lucas 484751 7 [2, 5, 5, 5, 7, 277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p277 primeNil))))))

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p247451 : Nat.Prime 247451 :=
  lucas 247451 2 [2, 5, 5, 7, 7, 101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p101 primeNil))))))

private theorem p494903 : Nat.Prime 494903 :=
  lucas 494903 5 [2, 247451] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p247451 primeNil))

private theorem p1733 : Nat.Prime 1733 := by norm_num

private theorem p686269 : Nat.Prime 686269 :=
  lucas 686269 6 [2, 2, 3, 3, 11, 1733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p1733 primeNil))))))

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p730753 : Nat.Prime 730753 :=
  lucas 730753 5 [2, 2, 2, 2, 2, 2, 2, 3, 11, 173] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p173 primeNil))))))))))

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p767323 : Nat.Prime 767323 :=
  lucas 767323 2 [2, 3, 3, 47, 907] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p47 (primeCons p907 primeNil)))))

private theorem p6247 : Nat.Prime 6247 := by norm_num

private theorem p774629 : Nat.Prime 774629 :=
  lucas 774629 2 [2, 2, 31, 6247] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p6247 primeNil))))

private theorem p727 : Nat.Prime 727 := by norm_num

private theorem p20357 : Nat.Prime 20357 :=
  lucas 20357 2 [2, 2, 7, 727] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p727 primeNil))))

private theorem p895709 : Nat.Prime 895709 :=
  lucas 895709 2 [2, 2, 11, 20357] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p20357 primeNil))))

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p1063201 : Nat.Prime 1063201 :=
  lucas 1063201 7 [2, 2, 2, 2, 2, 3, 5, 5, 443] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p443 primeNil)))))))))

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p1065277 : Nat.Prime 1065277 :=
  lucas 1065277 2 [2, 2, 3, 3, 127, 233] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p127 (primeCons p233 primeNil))))))

private theorem p6079 : Nat.Prime 6079 := by norm_num

private theorem p1592699 : Nat.Prime 1592699 :=
  lucas 1592699 2 [2, 131, 6079] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p131 (primeCons p6079 primeNil)))

private theorem p4673 : Nat.Prime 4673 := by norm_num

private theorem p1915931 : Nat.Prime 1915931 :=
  lucas 1915931 2 [2, 5, 41, 4673] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p41 (primeCons p4673 primeNil))))

private theorem p827 : Nat.Prime 827 := by norm_num

private theorem p3331157 : Nat.Prime 3331157 :=
  lucas 3331157 2 [2, 2, 19, 53, 827] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p53 (primeCons p827 primeNil)))))

private theorem p17317 : Nat.Prime 17317 :=
  lucas 17317 2 [2, 2, 3, 3, 13, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p37 primeNil))))))

private theorem p103903 : Nat.Prime 103903 :=
  lucas 103903 3 [2, 3, 17317] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p17317 primeNil)))

private theorem p4363927 : Nat.Prime 4363927 :=
  lucas 4363927 5 [2, 3, 7, 103903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p103903 primeNil))))

private theorem p1409 : Nat.Prime 1409 := by norm_num

private theorem p2209313 : Nat.Prime 2209313 :=
  lucas 2209313 3 [2, 2, 2, 2, 2, 7, 7, 1409] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p1409 primeNil))))))))

private theorem p4418627 : Nat.Prime 4418627 :=
  lucas 4418627 2 [2, 2209313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2209313 primeNil))

private theorem p1559 : Nat.Prime 1559 := by norm_num

private theorem p330509 : Nat.Prime 330509 :=
  lucas 330509 2 [2, 2, 53, 1559] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p53 (primeCons p1559 primeNil))))

private theorem p2644073 : Nat.Prime 2644073 :=
  lucas 2644073 3 [2, 2, 2, 330509] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p330509 primeNil))))

private theorem p5288147 : Nat.Prime 5288147 :=
  lucas 5288147 2 [2, 2644073] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2644073 primeNil))

private theorem p201401 : Nat.Prime 201401 :=
  lucas 201401 3 [2, 2, 2, 5, 5, 19, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p19 (primeCons p53 primeNil)))))))

private theorem p402803 : Nat.Prime 402803 :=
  lucas 402803 2 [2, 201401] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p201401 primeNil))

private theorem p5639243 : Nat.Prime 5639243 :=
  lucas 5639243 2 [2, 7, 402803] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p402803 primeNil)))

private theorem p5747701 : Nat.Prime 5747701 :=
  lucas 5747701 2 [2, 2, 3, 5, 5, 7, 7, 17, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p17 (primeCons p23 primeNil)))))))))

private theorem p49801 : Nat.Prime 49801 :=
  lucas 49801 13 [2, 2, 2, 3, 5, 5, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p83 primeNil)))))))

private theorem p6573733 : Nat.Prime 6573733 :=
  lucas 6573733 2 [2, 2, 3, 11, 49801] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p49801 primeNil)))))

private theorem p1459 : Nat.Prime 1459 := by norm_num

private theorem p14591 : Nat.Prime 14591 :=
  lucas 14591 11 [2, 5, 1459] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1459 primeNil)))

private theorem p87547 : Nat.Prime 87547 :=
  lucas 87547 2 [2, 3, 14591] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p14591 primeNil)))

private theorem p6653573 : Nat.Prime 6653573 :=
  lucas 6653573 2 [2, 2, 19, 87547] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p87547 primeNil))))

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p4129 : Nat.Prime 4129 := by norm_num

private theorem p16771999 : Nat.Prime 16771999 :=
  lucas 16771999 3 [2, 3, 677, 4129] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p677 (primeCons p4129 primeNil))))

private theorem p2333 : Nat.Prime 2333 := by norm_num

private theorem p18155407 : Nat.Prime 18155407 :=
  lucas 18155407 5 [2, 3, 1297, 2333] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p1297 (primeCons p2333 primeNil))))

private theorem p1907 : Nat.Prime 1907 := by norm_num

private theorem p72467 : Nat.Prime 72467 :=
  lucas 72467 2 [2, 19, 1907] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p1907 primeNil)))

private theorem p18696487 : Nat.Prime 18696487 :=
  lucas 18696487 3 [2, 3, 43, 72467] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p43 (primeCons p72467 primeNil))))

private theorem p419 : Nat.Prime 419 := by norm_num

private theorem p3457 : Nat.Prime 3457 := by norm_num

private theorem p20278763 : Nat.Prime 20278763 :=
  lucas 20278763 2 [2, 7, 419, 3457] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p419 (primeCons p3457 primeNil))))

private theorem p1399 : Nat.Prime 1399 := by norm_num

private theorem p2887 : Nat.Prime 2887 := by norm_num

private theorem p24233479 : Nat.Prime 24233479 :=
  lucas 24233479 3 [2, 3, 1399, 2887] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p1399 (primeCons p2887 primeNil))))

private theorem p15733 : Nat.Prime 15733 :=
  lucas 15733 6 [2, 2, 3, 3, 19, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p19 (primeCons p23 primeNil))))))

private theorem p377593 : Nat.Prime 377593 :=
  lucas 377593 10 [2, 2, 2, 3, 15733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p15733 primeNil)))))

private theorem p4531117 : Nat.Prime 4531117 :=
  lucas 4531117 2 [2, 2, 3, 377593] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p377593 primeNil))))

private theorem p27186703 : Nat.Prime 27186703 :=
  lucas 27186703 6 [2, 3, 4531117] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p4531117 primeNil)))

private theorem p7013 : Nat.Prime 7013 := by norm_num

private theorem p29959537 : Nat.Prime 29959537 :=
  lucas 29959537 5 [2, 2, 2, 2, 3, 89, 7013] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p89 (primeCons p7013 primeNil)))))))

private theorem p12101 : Nat.Prime 12101 :=
  lucas 12101 3 [2, 2, 5, 5, 11, 11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p11 primeNil))))))

private theorem p24203 : Nat.Prime 24203 :=
  lucas 24203 2 [2, 12101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p12101 primeNil))

private theorem p31512307 : Nat.Prime 31512307 :=
  lucas 31512307 2 [2, 3, 7, 31, 24203] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p31 (primeCons p24203 primeNil)))))

private theorem p17851 : Nat.Prime 17851 :=
  lucas 17851 2 [2, 3, 5, 5, 7, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p17 primeNil))))))

private theorem p31703377 : Nat.Prime 31703377 :=
  lucas 31703377 7 [2, 2, 2, 2, 3, 37, 17851] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p37 (primeCons p17851 primeNil)))))))

private theorem p499 : Nat.Prime 499 := by norm_num

private theorem p32529811 : Nat.Prime 32529811 :=
  lucas 32529811 2 [2, 3, 5, 41, 53, 499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p41 (primeCons p53 (primeCons p499 primeNil))))))

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p903347 : Nat.Prime 903347 :=
  lucas 903347 2 [2, 17, 163, 163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p163 (primeCons p163 primeNil))))

private theorem p34327187 : Nat.Prime 34327187 :=
  lucas 34327187 2 [2, 19, 903347] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p903347 primeNil)))

private theorem p1334681 : Nat.Prime 1334681 :=
  lucas 1334681 3 [2, 2, 2, 5, 61, 547] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p61 (primeCons p547 primeNil))))))

private theorem p34701707 : Nat.Prime 34701707 :=
  lucas 34701707 2 [2, 13, 1334681] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p1334681 primeNil)))

private theorem p14669 : Nat.Prime 14669 :=
  lucas 14669 2 [2, 2, 19, 193] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p193 primeNil))))

private theorem p54920737 : Nat.Prime 54920737 :=
  lucas 54920737 10 [2, 2, 2, 2, 2, 3, 3, 13, 14669] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p14669 primeNil)))))))))

private theorem p1468561 : Nat.Prime 1468561 :=
  lucas 1468561 7 [2, 2, 2, 2, 3, 5, 29, 211] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p29 (primeCons p211 primeNil))))))))

private theorem p102799271 : Nat.Prime 102799271 :=
  lucas 102799271 7 [2, 5, 7, 1468561] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p1468561 primeNil))))

private theorem p38861 : Nat.Prime 38861 :=
  lucas 38861 14 [2, 2, 5, 29, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p29 (primeCons p67 primeNil)))))

private theorem p77723 : Nat.Prime 77723 :=
  lucas 77723 2 [2, 38861] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p38861 primeNil))

private theorem p3886151 : Nat.Prime 3886151 :=
  lucas 3886151 11 [2, 5, 5, 77723] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p77723 primeNil))))

private theorem p124356833 : Nat.Prime 124356833 :=
  lucas 124356833 3 [2, 2, 2, 2, 2, 3886151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3886151 primeNil))))))

private theorem p172993 : Nat.Prime 172993 :=
  lucas 172993 5 [2, 2, 2, 2, 2, 2, 3, 17, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p53 primeNil)))))))))

private theorem p691973 : Nat.Prime 691973 :=
  lucas 691973 2 [2, 2, 172993] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p172993 primeNil)))

private theorem p182680873 : Nat.Prime 182680873 :=
  lucas 182680873 5 [2, 2, 2, 3, 11, 691973] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p691973 primeNil))))))

private theorem p7549 : Nat.Prime 7549 := by norm_num

private theorem p254763653 : Nat.Prime 254763653 :=
  lucas 254763653 2 [2, 2, 11, 13, 59, 7549] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p13 (primeCons p59 (primeCons p7549 primeNil))))))

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p5021 : Nat.Prime 5021 := by norm_num

private theorem p83571090553 : Nat.Prime 83571090553 :=
  lucas 83571090553 7 [2, 2, 2, 3, 3, 3, 251, 307, 5021] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p251 (primeCons p307 (primeCons p5021 primeNil)))))))))

private theorem p563 : Nat.Prime 563 := by norm_num

private theorem p613549 : Nat.Prime 613549 :=
  lucas 613549 2 [2, 2, 3, 3, 3, 13, 19, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p19 (primeCons p23 primeNil))))))))

private theorem p20860667 : Nat.Prime 20860667 :=
  lucas 20860667 2 [2, 17, 613549] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p613549 primeNil)))

private theorem p140934666253 : Nat.Prime 140934666253 :=
  lucas 140934666253 2 [2, 2, 3, 563, 20860667] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p563 (primeCons p20860667 primeNil)))))

private theorem p3257 : Nat.Prime 3257 := by norm_num

private theorem p45599 : Nat.Prime 45599 :=
  lucas 45599 7 [2, 7, 3257] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p3257 primeNil)))

private theorem p237535678771 : Nat.Prime 237535678771 :=
  lucas 237535678771 2 [2, 3, 5, 13, 19, 19, 37, 45599] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p13 (primeCons p19 (primeCons p19 (primeCons p37 (primeCons p45599 primeNil))))))))

private theorem p21893 : Nat.Prime 21893 :=
  lucas 21893 2 [2, 2, 13, 421] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p421 primeNil))))

private theorem p43787 : Nat.Prime 43787 :=
  lucas 43787 2 [2, 21893] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p21893 primeNil))

private theorem p288078613831 : Nat.Prime 288078613831 :=
  lucas 288078613831 3 [2, 3, 3, 3, 5, 7, 59, 59, 43787] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p59 (primeCons p59 (primeCons p43787 primeNil)))))))))

private theorem p3391 : Nat.Prime 3391 := by norm_num

private theorem p565449251 : Nat.Prime 565449251 :=
  lucas 565449251 2 [2, 5, 5, 5, 23, 29, 3391] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p23 (primeCons p29 (primeCons p3391 primeNil)))))))

private theorem p3392695507 : Nat.Prime 3392695507 :=
  lucas 3392695507 3 [2, 3, 565449251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p565449251 primeNil)))

private theorem p400338069827 : Nat.Prime 400338069827 :=
  lucas 400338069827 2 [2, 59, 3392695507] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p59 (primeCons p3392695507 primeNil)))

private theorem p2273 : Nat.Prime 2273 := by norm_num

private theorem p8069 : Nat.Prime 8069 := by norm_num

private theorem p387313 : Nat.Prime 387313 :=
  lucas 387313 5 [2, 2, 2, 2, 3, 8069] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p8069 primeNil))))))

private theorem p142618716739 : Nat.Prime 142618716739 :=
  lucas 142618716739 2 [2, 3, 3, 3, 3, 2273, 387313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p2273 (primeCons p387313 primeNil)))))))

private theorem p570474866957 : Nat.Prime 570474866957 :=
  lucas 570474866957 2 [2, 2, 142618716739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p142618716739 primeNil)))

private theorem p503 : Nat.Prime 503 := by norm_num

private theorem p4153 : Nat.Prime 4153 := by norm_num

private theorem p613063509403 : Nat.Prime 613063509403 :=
  lucas 613063509403 2 [2, 3, 41, 503, 1193, 4153] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p503 (primeCons p1193 (primeCons p4153 primeNil))))))

private theorem p647 : Nat.Prime 647 := by norm_num

private theorem p12941 : Nat.Prime 12941 :=
  lucas 12941 2 [2, 2, 5, 647] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p647 primeNil))))

private theorem p1218110449 : Nat.Prime 1218110449 :=
  lucas 1218110449 7 [2, 2, 2, 2, 3, 37, 53, 12941] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p37 (primeCons p53 (primeCons p12941 primeNil))))))))

private theorem p728430048503 : Nat.Prime 728430048503 :=
  lucas 728430048503 5 [2, 13, 23, 1218110449] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p23 (primeCons p1218110449 primeNil))))

private theorem p7351 : Nat.Prime 7351 := by norm_num

private theorem p1009 : Nat.Prime 1009 := by norm_num

private theorem p72649 : Nat.Prime 72649 :=
  lucas 72649 7 [2, 2, 2, 3, 3, 1009] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1009 primeNil))))))

private theorem p839515280029 : Nat.Prime 839515280029 :=
  lucas 839515280029 2 [2, 2, 3, 131, 7351, 72649] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p131 (primeCons p7351 (primeCons p72649 primeNil))))))

private theorem g7_5 : Good 7 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 7

private theorem g7_37 : Good 7 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 7

private theorem g8_5 : Good 8 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 8

private theorem g8_7 : Good 8 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 8

private theorem g8_13 : Good 8 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 8

private theorem g8_23 : Good 8 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 8

private theorem g8_37 : Good 8 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 8

private theorem g8_43 : Good 8 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 8

private theorem g8_157 : Good 8 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g7_5 (goodCons p37 g7_37 (goodNil 7)))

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

private theorem g9_23 : Good 9 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 9

private theorem g9_29 : Good 9 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 9

private theorem g9_41 : Good 9 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 9

private theorem g9_43 : Good 9 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 9

private theorem g9_53 : Good 9 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 9

private theorem g9_103 : Good 9 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g8_5 (goodCons p23 g8_23 (goodNil 8)))

private theorem g9_107 : Good 9 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 9

private theorem g9_157 : Good 9 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g8_5 (goodCons p37 g8_37 (goodNil 8)))

private theorem g9_277 : Good 9 277 :=
  goodBase (base_of_rev_prime p277 ((show revbits 277 = 337 from by decide +kernel).symm ▸ p337)) 9

private theorem g9_283 : Good 9 283 :=
  goodBase (base_of_rev_prime p283 ((show revbits 283 = 433 from by decide +kernel).symm ▸ p433)) 9

private theorem g9_1279 : Good 9 1279 :=
  goodFactors [13, 157] (by decide +kernel) (goodCons p13 g8_13 (goodCons p157 g8_157 (goodNil 8)))

private theorem g9_2351 : Good 9 2351 :=
  goodFactors [7, 13, 43] (by decide +kernel) (goodCons p7 g8_7 (goodCons p13 g8_13 (goodCons p43 g8_43 (goodNil 8))))

private theorem g10_5 : Good 10 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 10

private theorem g10_7 : Good 10 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 10

private theorem g10_11 : Good 10 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 10

private theorem g10_13 : Good 10 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 10

private theorem g10_17 : Good 10 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 10

private theorem g10_19 : Good 10 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodNil 9)))

private theorem g10_23 : Good 10 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 10

private theorem g10_41 : Good 10 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 10

private theorem g10_53 : Good 10 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 10

private theorem g10_67 : Good 10 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 10

private theorem g10_73 : Good 10 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 10

private theorem g10_79 : Good 10 79 :=
  goodFactors [11, 11] (by decide +kernel) (goodCons p11 g9_11 (goodCons p11 g9_11 (goodNil 9)))

private theorem g10_89 : Good 10 89 :=
  goodFactors [7, 11] (by decide +kernel) (goodCons p7 g9_7 (goodCons p11 g9_11 (goodNil 9)))

private theorem g10_103 : Good 10 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g9_5 (goodCons p23 g9_23 (goodNil 9)))

private theorem g10_107 : Good 10 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 10

private theorem g10_131 : Good 10 131 :=
  goodBase (base_of_rev_prime p131 ((show revbits 131 = 193 from by decide +kernel).symm ▸ p193)) 10

private theorem g10_179 : Good 10 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g9_5 (goodCons p41 g9_41 (goodNil 9)))

private theorem g10_211 : Good 10 211 :=
  goodFactors [7, 29] (by decide +kernel) (goodCons p7 g9_7 (goodCons p29 g9_29 (goodNil 9)))

private theorem g10_269 : Good 10 269 :=
  goodBase (base_of_rev_prime p269 ((show revbits 269 = 353 from by decide +kernel).symm ▸ p353)) 10

private theorem g10_331 : Good 10 331 :=
  goodBase (base_of_rev_prime p331 ((show revbits 331 = 421 from by decide +kernel).symm ▸ p421)) 10

private theorem g10_337 : Good 10 337 :=
  goodBase (base_of_rev_prime p337 ((show revbits 337 = 277 from by decide +kernel).symm ▸ p277)) 10

private theorem g10_547 : Good 10 547 :=
  goodFactors [5, 157] (by decide +kernel) (goodCons p5 g9_5 (goodCons p157 g9_157 (goodNil 9)))

private theorem g10_761 : Good 10 761 :=
  goodFactors [7, 7, 13] (by decide +kernel) (goodCons p7 g9_7 (goodCons p7 g9_7 (goodCons p13 g9_13 (goodNil 9))))

private theorem g10_797 : Good 10 797 :=
  goodBase (base_of_rev_prime p797 ((show revbits 797 = 739 from by decide +kernel).symm ▸ p739)) 10

private theorem g10_823 : Good 10 823 :=
  goodBase (base_of_rev_prime p823 ((show revbits 823 = 947 from by decide +kernel).symm ▸ p947)) 10

private theorem g10_1181 : Good 10 1181 :=
  goodBase (base_of_rev_prime p1181 ((show revbits 1181 = 1481 from by decide +kernel).symm ▸ p1481)) 10

private theorem g10_1193 : Good 10 1193 :=
  goodBase (base_of_rev_prime p1193 ((show revbits 1193 = 1193 from by decide +kernel).symm ▸ p1193)) 10

private theorem g10_1567 : Good 10 1567 :=
  goodBase (base_of_rev_prime p1567 ((show revbits 1567 = 1987 from by decide +kernel).symm ▸ p1987)) 10

private theorem g10_3301 : Good 10 3301 :=
  goodFactors [5, 5, 107] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p107 g9_107 (goodNil 9))))

private theorem g10_5393 : Good 10 5393 :=
  goodBase (base_of_rev_prime p5393 ((show revbits 5393 = 4373 from by decide +kernel).symm ▸ p4373)) 10

private theorem g10_8863 : Good 10 8863 :=
  goodFactors [7, 43, 53] (by decide +kernel) (goodCons p7 g9_7 (goodCons p43 g9_43 (goodCons p53 g9_53 (goodNil 9))))

private theorem g10_10103 : Good 10 10103 :=
  goodBase (base_of_rev_prime p10103 ((show revbits 10103 = 15289 from by decide +kernel).symm ▸ p15289)) 10

private theorem g10_32183 : Good 10 32183 :=
  goodBase (base_of_rev_prime p32183 ((show revbits 32183 = 30431 from by decide +kernel).symm ▸ p30431)) 10

private theorem g10_53479 : Good 10 53479 :=
  goodFactors [11, 19, 283] (by decide +kernel) (goodCons p11 g9_11 (goodCons p19 g9_19 (goodCons p283 g9_283 (goodNil 9))))

private theorem g10_155191 : Good 10 155191 :=
  goodFactors [103, 2351] (by decide +kernel) (goodCons p103 g9_103 (goodCons p2351 g9_2351 (goodNil 9)))

private theorem g10_1915931 : Good 10 1915931 :=
  goodFactors [5, 277, 1279] (by decide +kernel) (goodCons p5 g9_5 (goodCons p277 g9_277 (goodCons p1279 g9_1279 (goodNil 9))))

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

private theorem g11_29 : Good 11 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 11

private theorem g11_31 : Good 11 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 11

private theorem g11_41 : Good 11 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 11

private theorem g11_47 : Good 11 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 11

private theorem g11_53 : Good 11 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 11

private theorem g11_59 : Good 11 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g10_5 (goodCons p11 g10_11 (goodNil 10)))

private theorem g11_71 : Good 11 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 11

private theorem g11_73 : Good 11 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 11

private theorem g11_107 : Good 11 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 11

private theorem g11_109 : Good 11 109 :=
  goodFactors [7, 13] (by decide +kernel) (goodCons p7 g10_7 (goodCons p13 g10_13 (goodNil 10)))

private theorem g11_149 : Good 11 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g10_13 (goodCons p13 g10_13 (goodNil 10)))

private theorem g11_229 : Good 11 229 :=
  goodBase (base_of_rev_prime p229 ((show revbits 229 = 167 from by decide +kernel).symm ▸ p167)) 11

private theorem g11_239 : Good 11 239 :=
  goodFactors [13, 19] (by decide +kernel) (goodCons p13 g10_13 (goodCons p19 g10_19 (goodNil 10)))

private theorem g11_337 : Good 11 337 :=
  goodBase (base_of_rev_prime p337 ((show revbits 337 = 277 from by decide +kernel).symm ▸ p277)) 11

private theorem g11_379 : Good 11 379 :=
  goodFactors [5, 89] (by decide +kernel) (goodCons p5 g10_5 (goodCons p89 g10_89 (goodNil 10)))

private theorem g11_577 : Good 11 577 :=
  goodBase (base_of_rev_prime p577 ((show revbits 577 = 521 from by decide +kernel).symm ▸ p521)) 11

private theorem g11_613 : Good 11 613 :=
  goodFactors [5, 7, 19] (by decide +kernel) (goodCons p5 g10_5 (goodCons p7 g10_7 (goodCons p19 g10_19 (goodNil 10))))

private theorem g11_691 : Good 11 691 :=
  goodBase (base_of_rev_prime p691 ((show revbits 691 = 821 from by decide +kernel).symm ▸ p821)) 11

private theorem g11_733 : Good 11 733 :=
  goodFactors [7, 107] (by decide +kernel) (goodCons p7 g10_7 (goodCons p107 g10_107 (goodNil 10)))

private theorem g11_739 : Good 11 739 :=
  goodBase (base_of_rev_prime p739 ((show revbits 739 = 797 from by decide +kernel).symm ▸ p797)) 11

private theorem g11_769 : Good 11 769 :=
  goodFactors [5, 103] (by decide +kernel) (goodCons p5 g10_5 (goodCons p103 g10_103 (goodNil 10)))

private theorem g11_1129 : Good 11 1129 :=
  goodBase (base_of_rev_prime p1129 ((show revbits 1129 = 1201 from by decide +kernel).symm ▸ p1201)) 11

private theorem g11_1297 : Good 11 1297 :=
  goodBase (base_of_rev_prime p1297 ((show revbits 1297 = 1093 from by decide +kernel).symm ▸ p1093)) 11

private theorem g11_2083 : Good 11 2083 :=
  goodBase (base_of_rev_prime p2083 ((show revbits 2083 = 3137 from by decide +kernel).symm ▸ p3137)) 11

private theorem g11_2207 : Good 11 2207 :=
  goodFactors [5, 797] (by decide +kernel) (goodCons p5 g10_5 (goodCons p797 g10_797 (goodNil 10)))

private theorem g11_2243 : Good 11 2243 :=
  goodBase (base_of_rev_prime p2243 ((show revbits 2243 = 3121 from by decide +kernel).symm ▸ p3121)) 11

private theorem g11_2269 : Good 11 2269 :=
  goodFactors [41, 73] (by decide +kernel) (goodCons p41 g10_41 (goodCons p73 g10_73 (goodNil 10)))

private theorem g11_2417 : Good 11 2417 :=
  goodBase (base_of_rev_prime p2417 ((show revbits 2417 = 2281 from by decide +kernel).symm ▸ p2281)) 11

private theorem g11_2903 : Good 11 2903 :=
  goodFactors [13, 17, 17] (by decide +kernel) (goodCons p13 g10_13 (goodCons p17 g10_17 (goodCons p17 g10_17 (goodNil 10))))

private theorem g11_3347 : Good 11 3347 :=
  goodFactors [13, 13, 19] (by decide +kernel) (goodCons p13 g10_13 (goodCons p13 g10_13 (goodCons p19 g10_19 (goodNil 10))))

private theorem g11_4157 : Good 11 4157 :=
  goodFactors [11, 547] (by decide +kernel) (goodCons p11 g10_11 (goodCons p547 g10_547 (goodNil 10)))

private theorem g11_4657 : Good 11 4657 :=
  goodFactors [67, 67] (by decide +kernel) (goodCons p67 g10_67 (goodCons p67 g10_67 (goodNil 10)))

private theorem g11_4703 : Good 11 4703 :=
  goodBase (base_of_rev_prime p4703 ((show revbits 4703 = 8009 from by decide +kernel).symm ▸ p8009)) 11

private theorem g11_5309 : Good 11 5309 :=
  goodBase (base_of_rev_prime p5309 ((show revbits 5309 = 6053 from by decide +kernel).symm ▸ p6053)) 11

private theorem g11_9941 : Good 11 9941 :=
  goodFactors [7, 1567] (by decide +kernel) (goodCons p7 g10_7 (goodCons p1567 g10_1567 (goodNil 10)))

private theorem g11_10799 : Good 11 10799 :=
  goodFactors [19, 823] (by decide +kernel) (goodCons p19 g10_19 (goodCons p823 g10_823 (goodNil 10)))

private theorem g11_15937 : Good 11 15937 :=
  goodFactors [7, 1193] (by decide +kernel) (goodCons p7 g10_7 (goodCons p1193 g10_1193 (goodNil 10)))

private theorem g11_24359 : Good 11 24359 :=
  goodFactors [7, 53, 79] (by decide +kernel) (goodCons p7 g10_7 (goodCons p53 g10_53 (goodCons p79 g10_79 (goodNil 10))))

private theorem g11_27691 : Good 11 27691 :=
  goodFactors [23, 1181] (by decide +kernel) (goodCons p23 g10_23 (goodCons p1181 g10_1181 (goodNil 10)))

private theorem g11_66683 : Good 11 66683 :=
  goodFactors [7, 7, 11, 211] (by decide +kernel) (goodCons p7 g10_7 (goodCons p7 g10_7 (goodCons p11 g10_11 (goodCons p211 g10_211 (goodNil 10)))))

private theorem g11_94349 : Good 11 94349 :=
  goodFactors [269, 337] (by decide +kernel) (goodCons p269 g10_269 (goodCons p337 g10_337 (goodNil 10)))

private theorem g11_96017 : Good 11 96017 :=
  goodFactors [13, 5393] (by decide +kernel) (goodCons p13 g10_13 (goodCons p5393 g10_5393 (goodNil 10)))

private theorem g11_109891 : Good 11 109891 :=
  goodFactors [131, 761] (by decide +kernel) (goodCons p131 g10_131 (goodCons p761 g10_761 (goodNil 10)))

private theorem g11_123059 : Good 11 123059 :=
  goodFactors [5, 5, 13, 17, 19] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5 g10_5 (goodCons p13 g10_13 (goodCons p17 g10_17 (goodCons p19 g10_19 (goodNil 10))))))

private theorem g11_175837 : Good 11 175837 :=
  goodFactors [19, 10103] (by decide +kernel) (goodCons p19 g10_19 (goodCons p10103 g10_10103 (goodNil 10)))

private theorem g11_195817 : Good 11 195817 :=
  goodBase (base_of_rev_prime p195817 ((show revbits 195817 = 154877 from by decide +kernel).symm ▸ p154877)) 11

private theorem g11_357683 : Good 11 357683 :=
  goodBase (base_of_rev_prime p357683 ((show revbits 357683 = 419189 from by decide +kernel).symm ▸ p419189)) 11

private theorem g11_774629 : Good 11 774629 :=
  goodBase (base_of_rev_prime p774629 ((show revbits 774629 = 686269 from by decide +kernel).symm ▸ p686269)) 11

private theorem g11_1063201 : Good 11 1063201 :=
  goodFactors [7, 155191] (by decide +kernel) (goodCons p7 g10_7 (goodCons p155191 g10_155191 (goodNil 10)))

private theorem g11_4363927 : Good 11 4363927 :=
  goodFactors [7, 331, 3301] (by decide +kernel) (goodCons p7 g10_7 (goodCons p331 g10_331 (goodCons p3301 g10_3301 (goodNil 10))))

private theorem g11_4418627 : Good 11 4418627 :=
  goodFactors [7, 17, 53479] (by decide +kernel) (goodCons p7 g10_7 (goodCons p17 g10_17 (goodCons p53479 g10_53479 (goodNil 10))))

private theorem g11_5288147 : Good 11 5288147 :=
  goodBase (base_of_rev_prime p5288147 ((show revbits 5288147 = 6653573 from by decide +kernel).symm ▸ p6653573)) 11

private theorem g11_5747701 : Good 11 5747701 :=
  goodFactors [179, 32183] (by decide +kernel) (goodCons p179 g10_179 (goodCons p32183 g10_32183 (goodNil 10)))

private theorem g11_18155407 : Good 11 18155407 :=
  goodBase (base_of_rev_prime p18155407 ((show revbits 18155407 = 31703377 from by decide +kernel).symm ▸ p31703377)) 11

private theorem g11_31512307 : Good 11 31512307 :=
  goodBase (base_of_rev_prime p31512307 ((show revbits 31512307 = 27186703 from by decide +kernel).symm ▸ p27186703)) 11

private theorem g11_83571090553 : Good 11 83571090553 :=
  goodFactors [5, 8863, 1915931] (by decide +kernel) (goodCons p5 g10_5 (goodCons p8863 g10_8863 (goodCons p1915931 g10_1915931 (goodNil 10))))

private theorem g12_5 : Good 12 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 12

private theorem g12_7 : Good 12 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 12

private theorem g12_13 : Good 12 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 12

private theorem g12_29 : Good 12 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 12

private theorem g12_37 : Good 12 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 12

private theorem g12_1487 : Good 12 1487 :=
  goodBase (base_of_rev_prime p1487 ((show revbits 1487 = 1949 from by decide +kernel).symm ▸ p1949)) 12

private theorem g12_1741 : Good 12 1741 :=
  goodFactors [5, 7, 41] (by decide +kernel) (goodCons p5 g11_5 (goodCons p7 g11_7 (goodCons p41 g11_41 (goodNil 11))))

private theorem g12_1861 : Good 12 1861 :=
  goodBase (base_of_rev_prime p1861 ((show revbits 1861 = 1303 from by decide +kernel).symm ▸ p1303)) 12

private theorem g12_2069 : Good 12 2069 :=
  goodBase (base_of_rev_prime p2069 ((show revbits 2069 = 2689 from by decide +kernel).symm ▸ p2689)) 12

private theorem g12_2393 : Good 12 2393 :=
  goodBase (base_of_rev_prime p2393 ((show revbits 2393 = 2473 from by decide +kernel).symm ▸ p2473)) 12

private theorem g12_4561 : Good 12 4561 :=
  goodFactors [5, 19, 47] (by decide +kernel) (goodCons p5 g11_5 (goodCons p19 g11_19 (goodCons p47 g11_47 (goodNil 11))))

private theorem g12_4663 : Good 12 4663 :=
  goodBase (base_of_rev_prime p4663 ((show revbits 4663 = 7561 from by decide +kernel).symm ▸ p7561)) 12

private theorem g12_5477 : Good 12 5477 :=
  goodBase (base_of_rev_prime p5477 ((show revbits 5477 = 5333 from by decide +kernel).symm ▸ p5333)) 12

private theorem g12_6089 : Good 12 6089 :=
  goodBase (base_of_rev_prime p6089 ((show revbits 6089 = 4733 from by decide +kernel).symm ▸ p4733)) 12

private theorem g12_16699 : Good 12 16699 :=
  goodFactors [5, 5, 1129] (by decide +kernel) (goodCons p5 g11_5 (goodCons p5 g11_5 (goodCons p1129 g11_1129 (goodNil 11))))

private theorem g12_17989 : Good 12 17989 :=
  goodFactors [5, 4157] (by decide +kernel) (goodCons p5 g11_5 (goodCons p4157 g11_4157 (goodNil 11)))

private theorem g12_19801 : Good 12 19801 :=
  goodBase (base_of_rev_prime p19801 ((show revbits 19801 = 19801 from by decide +kernel).symm ▸ p19801)) 12

private theorem g12_21277 : Good 12 21277 :=
  goodFactors [7, 31, 109] (by decide +kernel) (goodCons p7 g11_7 (goodCons p31 g11_31 (goodCons p109 g11_109 (goodNil 11))))

private theorem g12_23873 : Good 12 23873 :=
  goodFactors [29, 577] (by decide +kernel) (goodCons p29 g11_29 (goodCons p577 g11_577 (goodNil 11)))

private theorem g12_24223 : Good 12 24223 :=
  goodFactors [11, 2903] (by decide +kernel) (goodCons p11 g11_11 (goodCons p2903 g11_2903 (goodNil 11)))

private theorem g12_27197 : Good 12 27197 :=
  goodBase (base_of_rev_prime p27197 ((show revbits 27197 = 24107 from by decide +kernel).symm ▸ p24107)) 12

private theorem g12_47857 : Good 12 47857 :=
  goodFactors [7, 7, 7, 107] (by decide +kernel) (goodCons p7 g11_7 (goodCons p7 g11_7 (goodCons p7 g11_7 (goodCons p107 g11_107 (goodNil 11)))))

private theorem g12_89449 : Good 12 89449 :=
  goodFactors [229, 337] (by decide +kernel) (goodCons p229 g11_229 (goodCons p337 g11_337 (goodNil 11)))

private theorem g12_129229 : Good 12 129229 :=
  goodBase (base_of_rev_prime p129229 ((show revbits 129229 = 91711 from by decide +kernel).symm ▸ p91711)) 12

private theorem g12_132721 : Good 12 132721 :=
  goodFactors [31, 4703] (by decide +kernel) (goodCons p31 g11_31 (goodCons p4703 g11_4703 (goodNil 11)))

private theorem g12_277567 : Good 12 277567 :=
  goodFactors [29, 47, 379] (by decide +kernel) (goodCons p29 g11_29 (goodCons p47 g11_47 (goodCons p379 g11_379 (goodNil 11))))

private theorem g12_358987 : Good 12 358987 :=
  goodFactors [11, 53, 739] (by decide +kernel) (goodCons p11 g11_11 (goodCons p53 g11_53 (goodCons p739 g11_739 (goodNil 11))))

private theorem g12_382919 : Good 12 382919 :=
  goodFactors [7, 66683] (by decide +kernel) (goodCons p7 g11_7 (goodCons p66683 g11_66683 (goodNil 11)))

private theorem g12_484751 : Good 12 484751 :=
  goodBase (base_of_rev_prime p484751 ((show revbits 484751 = 494903 from by decide +kernel).symm ▸ p494903)) 12

private theorem g12_730753 : Good 12 730753 :=
  goodFactors [13, 59, 691] (by decide +kernel) (goodCons p13 g11_13 (goodCons p59 g11_59 (goodCons p691 g11_691 (goodNil 11))))

private theorem g12_895709 : Good 12 895709 :=
  goodBase (base_of_rev_prime p895709 ((show revbits 895709 = 767323 from by decide +kernel).symm ▸ p767323)) 12

private theorem g12_1065277 : Good 12 1065277 :=
  goodFactors [11, 13, 10799] (by decide +kernel) (goodCons p11 g11_11 (goodCons p13 g11_13 (goodCons p10799 g11_10799 (goodNil 11))))

private theorem g12_1592699 : Good 12 1592699 :=
  goodFactors [19, 96017] (by decide +kernel) (goodCons p19 g11_19 (goodCons p96017 g11_96017 (goodNil 11)))

private theorem g12_3331157 : Good 12 3331157 :=
  goodFactors [7, 7, 17, 3347] (by decide +kernel) (goodCons p7 g11_7 (goodCons p7 g11_7 (goodCons p17 g11_17 (goodCons p3347 g11_3347 (goodNil 11)))))

private theorem g12_5639243 : Good 12 5639243 :=
  goodFactors [73, 94349] (by decide +kernel) (goodCons p73 g11_73 (goodCons p94349 g11_94349 (goodNil 11)))

private theorem g12_6573733 : Good 12 6573733 :=
  goodFactors [2243, 2417] (by decide +kernel) (goodCons p2243 g11_2243 (goodCons p2417 g11_2417 (goodNil 11)))

private theorem g12_16771999 : Good 12 16771999 :=
  goodFactors [149, 109891] (by decide +kernel) (goodCons p149 g11_149 (goodCons p109891 g11_109891 (goodNil 11)))

private theorem g12_18696487 : Good 12 18696487 :=
  goodBase (base_of_rev_prime p18696487 ((show revbits 18696487 = 29959537 from by decide +kernel).symm ▸ p29959537)) 12

private theorem g12_20278763 : Good 12 20278763 :=
  goodFactors [17, 733, 2269] (by decide +kernel) (goodCons p17 g11_17 (goodCons p733 g11_733 (goodCons p2269 g11_2269 (goodNil 11))))

private theorem g12_24233479 : Good 12 24233479 :=
  goodFactors [239, 123059] (by decide +kernel) (goodCons p239 g11_239 (goodCons p123059 g11_123059 (goodNil 11)))

private theorem g12_32529811 : Good 12 32529811 :=
  goodFactors [5, 5288147] (by decide +kernel) (goodCons p5 g11_5 (goodCons p5288147 g11_5288147 (goodNil 11)))

private theorem g12_34327187 : Good 12 34327187 :=
  goodFactors [5309, 9941] (by decide +kernel) (goodCons p5309 g11_5309 (goodCons p9941 g11_9941 (goodNil 11)))

private theorem g12_54920737 : Good 12 54920737 :=
  goodBase (base_of_rev_prime p54920737 ((show revbits 54920737 = 34701707 from by decide +kernel).symm ▸ p34701707)) 12

private theorem g12_102799271 : Good 12 102799271 :=
  goodFactors [337, 357683] (by decide +kernel) (goodCons p337 g11_337 (goodCons p357683 g11_357683 (goodNil 11)))

private theorem g12_124356833 : Good 12 124356833 :=
  goodFactors [71, 769, 1297] (by decide +kernel) (goodCons p71 g11_71 (goodCons p769 g11_769 (goodCons p1297 g11_1297 (goodNil 11))))

private theorem g12_182680873 : Good 12 182680873 :=
  goodFactors [19, 337, 24359] (by decide +kernel) (goodCons p19 g11_19 (goodCons p337 g11_337 (goodCons p24359 g11_24359 (goodNil 11))))

private theorem g12_254763653 : Good 12 254763653 :=
  goodFactors [5, 5, 5, 613, 2207] (by decide +kernel) (goodCons p5 g11_5 (goodCons p5 g11_5 (goodCons p5 g11_5 (goodCons p613 g11_613 (goodCons p2207 g11_2207 (goodNil 11))))))

private theorem g12_140934666253 : Good 12 140934666253 :=
  goodFactors [5, 2083, 18155407] (by decide +kernel) (goodCons p5 g11_5 (goodCons p2083 g11_2083 (goodCons p18155407 g11_18155407 (goodNil 11))))

private theorem g12_237535678771 : Good 12 237535678771 :=
  goodFactors [5, 9941, 4418627] (by decide +kernel) (goodCons p5 g11_5 (goodCons p9941 g11_9941 (goodCons p4418627 g11_4418627 (goodNil 11))))

private theorem g12_288078613831 : Good 12 288078613831 :=
  goodFactors [7, 15937, 4363927] (by decide +kernel) (goodCons p7 g11_7 (goodCons p15937 g11_15937 (goodCons p4363927 g11_4363927 (goodNil 11))))

private theorem g12_400338069827 : Good 12 400338069827 :=
  goodFactors [5, 83571090553] (by decide +kernel) (goodCons p5 g11_5 (goodCons p83571090553 g11_83571090553 (goodNil 11)))

private theorem g12_570474866957 : Good 12 570474866957 :=
  goodFactors [5, 195817, 774629] (by decide +kernel) (goodCons p5 g11_5 (goodCons p195817 g11_195817 (goodCons p774629 g11_774629 (goodNil 11))))

private theorem g12_613063509403 : Good 12 613063509403 :=
  goodFactors [5, 175837, 1063201] (by decide +kernel) (goodCons p5 g11_5 (goodCons p175837 g11_175837 (goodCons p1063201 g11_1063201 (goodNil 11))))

private theorem g12_728430048503 : Good 12 728430048503 :=
  goodFactors [7, 4657, 31512307] (by decide +kernel) (goodCons p7 g11_7 (goodCons p4657 g11_4657 (goodCons p31512307 g11_31512307 (goodNil 11))))

private theorem g12_839515280029 : Good 12 839515280029 :=
  goodFactors [5, 27691, 5747701] (by decide +kernel) (goodCons p5 g11_5 (goodCons p27691 g11_27691 (goodCons p5747701 g11_5747701 (goodNil 11))))

private theorem g13_931155140897 : Good 13 931155140897 :=
  goodFactors [5, 6089, 18696487] (by decide +kernel) (goodCons p5 g12_5 (goodCons p6089 g12_6089 (goodCons p18696487 g12_18696487 (goodNil 12))))

private theorem g13_1200350462011 : Good 13 1200350462011 :=
  goodFactors [5, 2069, 182680873] (by decide +kernel) (goodCons p5 g12_5 (goodCons p2069 g12_2069 (goodCons p182680873 g12_182680873 (goodNil 12))))

private theorem g13_1230298907479 : Good 13 1230298907479 :=
  goodFactors [7, 288078613831] (by decide +kernel) (goodCons p7 g12_7 (goodCons p288078613831 g12_288078613831 (goodNil 12)))

private theorem g13_1305859549429 : Good 13 1305859549429 :=
  goodFactors [5, 5477, 54920737] (by decide +kernel) (goodCons p5 g12_5 (goodCons p5477 g12_5477 (goodCons p54920737 g12_54920737 (goodNil 12))))

private theorem g13_1426930764163 : Good 13 1426930764163 :=
  goodFactors [7, 237535678771] (by decide +kernel) (goodCons p7 g12_7 (goodCons p237535678771 g12_237535678771 (goodNil 12)))

private theorem g13_1588023466889 : Good 13 1588023466889 :=
  goodFactors [7, 1741, 102799271] (by decide +kernel) (goodCons p7 g12_7 (goodCons p1741 g12_1741 (goodCons p102799271 g12_102799271 (goodNil 12))))

private theorem g13_1875555948923 : Good 13 1875555948923 :=
  goodFactors [5, 358987, 1065277] (by decide +kernel) (goodCons p5 g12_5 (goodCons p358987 g12_358987 (goodCons p1065277 g12_1065277 (goodNil 12))))

private theorem g13_2037502263611 : Good 13 2037502263611 :=
  goodFactors [5, 1487, 254763653] (by decide +kernel) (goodCons p5 g12_5 (goodCons p1487 g12_1487 (goodCons p254763653 g12_254763653 (goodNil 12))))

private theorem g13_2082633474199 : Good 13 2082633474199 :=
  goodFactors [5, 400338069827] (by decide +kernel) (goodCons p5 g12_5 (goodCons p400338069827 g12_400338069827 (goodNil 12)))

private theorem g13_2166426975551 : Good 13 2166426975551 :=
  goodFactors [5, 484751, 895709] (by decide +kernel) (goodCons p5 g12_5 (goodCons p484751 g12_484751 (goodCons p895709 g12_895709 (goodNil 12))))

private theorem g13_2233749322183 : Good 13 2233749322183 :=
  goodFactors [13, 5477, 54920737] (by decide +kernel) (goodCons p13 g12_13 (goodCons p5477 g12_5477 (goodCons p54920737 g12_54920737 (goodNil 12))))

private theorem g13_2303824470583 : Good 13 2303824470583 :=
  goodFactors [7, 4663, 124356833] (by decide +kernel) (goodCons p7 g12_7 (goodCons p4663 g12_4663 (goodCons p124356833 g12_124356833 (goodNil 12))))

private theorem g13_2314979919061 : Good 13 2314979919061 :=
  goodFactors [5, 89449, 6573733] (by decide +kernel) (goodCons p5 g12_5 (goodCons p89449 g12_89449 (goodCons p6573733 g12_6573733 (goodNil 12))))

private theorem g13_2349024356911 : Good 13 2349024356911 :=
  goodFactors [5, 839515280029] (by decide +kernel) (goodCons p5 g12_5 (goodCons p839515280029 g12_839515280029 (goodNil 12)))

private theorem g13_2550340410719 : Good 13 2550340410719 :=
  goodFactors [7, 1861, 16699, 19801] (by decide +kernel) (goodCons p7 g12_7 (goodCons p1861 g12_1861 (goodCons p16699 g12_16699 (goodCons p19801 g12_19801 (goodNil 12)))))

private theorem g13_2632316036293 : Good 13 2632316036293 :=
  goodFactors [7, 23873, 16771999] (by decide +kernel) (goodCons p7 g12_7 (goodCons p23873 g12_23873 (goodCons p16771999 g12_16771999 (goodNil 12))))

private theorem g13_2652071630081 : Good 13 2652071630081 :=
  goodFactors [5, 277567, 1592699] (by decide +kernel) (goodCons p5 g12_5 (goodCons p277567 g12_277567 (goodCons p1592699 g12_1592699 (goodNil 12))))

private theorem g13_2725135345591 : Good 13 2725135345591 :=
  goodFactors [29, 140934666253] (by decide +kernel) (goodCons p29 g12_29 (goodCons p140934666253 g12_140934666253 (goodNil 12)))

private theorem g13_3245309285279 : Good 13 3245309285279 :=
  goodFactors [7, 613063509403] (by decide +kernel) (goodCons p7 g12_7 (goodCons p613063509403 g12_613063509403 (goodNil 12)))

private theorem g13_3256342211413 : Good 13 3256342211413 :=
  goodFactors [5, 24223, 24233479] (by decide +kernel) (goodCons p5 g12_5 (goodCons p24223 g12_24223 (goodCons p24233479 g12_24233479 (goodNil 12))))

private theorem g13_3280895156249 : Good 13 3280895156249 :=
  goodFactors [5, 2393, 4561, 47857] (by decide +kernel) (goodCons p5 g12_5 (goodCons p2393 g12_2393 (goodCons p4561 g12_4561 (goodCons p47857 g12_47857 (goodNil 12)))))

private theorem g13_3344868052627 : Good 13 3344868052627 :=
  goodFactors [5, 21277, 32529811] (by decide +kernel) (goodCons p5 g12_5 (goodCons p21277 g12_21277 (goodCons p32529811 g12_32529811 (goodNil 12))))

private theorem g13_3386602955821 : Good 13 3386602955821 :=
  goodFactors [7, 132721, 3331157] (by decide +kernel) (goodCons p7 g12_7 (goodCons p132721 g12_132721 (goodCons p3331157 g12_3331157 (goodNil 12))))

private theorem g13_3488740409387 : Good 13 3488740409387 :=
  goodFactors [5, 728430048503] (by decide +kernel) (goodCons p5 g12_5 (goodCons p728430048503 g12_728430048503 (goodNil 12)))

private theorem g13_3607877785643 : Good 13 3607877785643 :=
  goodFactors [5, 129229, 5639243] (by decide +kernel) (goodCons p5 g12_5 (goodCons p129229 g12_129229 (goodCons p5639243 g12_5639243 (goodNil 12))))

private theorem g13_3717234171341 : Good 13 3717234171341 :=
  goodFactors [5, 17989, 34327187] (by decide +kernel) (goodCons p5 g12_5 (goodCons p17989 g12_17989 (goodCons p34327187 g12_34327187 (goodNil 12))))

private theorem g13_3730282692043 : Good 13 3730282692043 :=
  goodFactors [13, 382919, 730753] (by decide +kernel) (goodCons p13 g12_13 (goodCons p382919 g12_382919 (goodCons p730753 g12_730753 (goodNil 12))))

private theorem g13_3761960685079 : Good 13 3761960685079 :=
  goodFactors [7, 570474866957] (by decide +kernel) (goodCons p7 g12_7 (goodCons p570474866957 g12_570474866957 (goodNil 12)))

private theorem g13_3837426516229 : Good 13 3837426516229 :=
  goodFactors [5, 27197, 20278763] (by decide +kernel) (goodCons p5 g12_5 (goodCons p27197 g12_27197 (goodCons p20278763 g12_20278763 (goodNil 12))))

private theorem g13_3837775475887 : Good 13 3837775475887 :=
  goodFactors [37, 6089, 18696487] (by decide +kernel) (goodCons p37 g12_37 (goodCons p6089 g12_6089 (goodCons p18696487 g12_18696487 (goodNil 12))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index14.leaf p = true) : Good 13 p := by
  have hmem : p ∈ A235146Index14.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index14.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (Nat.dvd_prime hp).mp (show 33107 ∣ 649430785519 from ⟨19616117, rfl⟩)
    omega
  · exact g13_931155140897
  · have h := (Nat.dvd_prime hp).mp (show 137443 ∣ 957828034573 from ⟨6968911, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 833197 ∣ 1118266188383 from ⟨1342139, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1787 ∣ 1168695224789 from ⟨653998447, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 71471 ∣ 1198053578503 from ⟨16762793, rfl⟩)
    omega
  · exact g13_1200350462011
  · exact g13_1230298907479
  · have h := (Nat.dvd_prime hp).mp (show 1879 ∣ 1280908612267 from ⟨681696973, rfl⟩)
    omega
  · exact g13_1305859549429
  · exact g13_1426930764163
  · exact g13_1588023466889
  · have h := (Nat.dvd_prime hp).mp (show 35221 ∣ 1702970324453 from ⟨48350993, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 29303 ∣ 1706559630079 from ⟨58238393, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 8863 ∣ 1740790932301 from ⟨196411027, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1373 ∣ 1873352481059 from ⟨1364422783, rfl⟩)
    omega
  · exact g13_1875555948923
  · exact g13_2037502263611
  · exact g13_2082633474199
  · exact g13_2166426975551
  · exact g13_2233749322183
  · exact g13_2303824470583
  · exact g13_2314979919061
  · have h := (Nat.dvd_prime hp).mp (show 5791 ∣ 2331445487071 from ⟨402598081, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 561097 ∣ 2334169692067 from ⟨4160011, rfl⟩)
    omega
  · exact g13_2349024356911
  · have h := (Nat.dvd_prime hp).mp (show 1021 ∣ 2360904182719 from ⟨2312344939, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1439 ∣ 2369509216951 from ⟨1646636009, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3733 ∣ 2418024966169 from ⟨647743093, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 27743 ∣ 2491393836973 from ⟨89802611, rfl⟩)
    omega
  · exact g13_2550340410719
  · have h := (Nat.dvd_prime hp).mp (show 2239 ∣ 2612578061273 from ⟨1166850407, rfl⟩)
    omega
  · exact g13_2632316036293
  · exact g13_2652071630081
  · exact g13_2725135345591
  · have h := (Nat.dvd_prime hp).mp (show 747497 ∣ 2822954562871 from ⟨3776543, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 807559 ∣ 2827059746573 from ⟨3500747, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3109 ∣ 3032554574239 from ⟨975411571, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 8389 ∣ 3081945274871 from ⟨367379339, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 28163 ∣ 3093152794799 from ⟨109830373, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 61927 ∣ 3103354996459 from ⟨50113117, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 5021 ∣ 3112241810273 from ⟨619845013, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 273929 ∣ 3127604354317 from ⟨11417573, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2677 ∣ 3185342648143 from ⟨1189892659, rfl⟩)
    omega
  · exact g13_3245309285279
  · exact g13_3256342211413
  · exact g13_3280895156249
  · exact g13_3344868052627
  · have h := (Nat.dvd_prime hp).mp (show 1301 ∣ 3380947270747 from ⟨2598729647, rfl⟩)
    omega
  · exact g13_3386602955821
  · have h := (Nat.dvd_prime hp).mp (show 831221 ∣ 3421140223021 from ⟨4115801, rfl⟩)
    omega
  · exact g13_3488740409387
  · have h := (Nat.dvd_prime hp).mp (show 28753 ∣ 3559652424487 from ⟨123801079, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 5303 ∣ 3569770497407 from ⟨673160569, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1260899 ∣ 3576473185853 from ⟨2836447, rfl⟩)
    omega
  · exact g13_3607877785643
  · have h := (Nat.dvd_prime hp).mp (show 732073 ∣ 3608953709429 from ⟨4929773, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1153 ∣ 3654794461639 from ⟨3169813063, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 218923 ∣ 3659392300813 from ⟨16715431, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1187 ∣ 3679799994067 from ⟨3100084241, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2267 ∣ 3708368105531 from ⟨1635804193, rfl⟩)
    omega
  · exact g13_3717234171341
  · exact g13_3730282692043
  · have h := (Nat.dvd_prime hp).mp (show 1762921 ∣ 3735282303563 from ⟨2118803, rfl⟩)
    omega
  · exact g13_3761960685079
  · have h := (Nat.dvd_prime hp).mp (show 659077 ∣ 3791333192653 from ⟨5752489, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 19141 ∣ 3808145648903 from ⟨198952283, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 112129 ∣ 3835549720949 from ⟨34206581, rfl⟩)
    omega
  · exact g13_3837426516229
  · exact g13_3837775475887
  · have h := (Nat.dvd_prime hp).mp (show 7207 ∣ 3896266883611 from ⟨540622573, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 634927 ∣ 3903969930557 from ⟨6148691, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1114697 ∣ 3911307912541 from ⟨3508853, rfl⟩)
    omega

end A235146Index14Leaves

namespace A235146Index14

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 12 19 1 0 ∧ edgeBlock 12 19 0 2 ∧ edgeBlock 11 139 0 0 ∧ edgeBlock 10 719 0 0 ∧ edgeBlock 8 23773 6 0 ∧ edgeBlock 8 23773 6 64 := by
  have b0 : edgeBlock 12 19 1 0 := by decide +kernel
  have b1 : edgeBlock 12 19 0 2 := by decide +kernel
  have b2 : edgeBlock 11 139 0 0 := by decide +kernel
  have b3 : edgeBlock 10 719 0 0 := by decide +kernel
  have b4 : edgeBlock 8 23773 1 0 := by decide +kernel
  have b5 : edgeBlock 8 23773 0 2 := by decide +kernel
  have b6 : edgeBlock 7 260863 5 0 := by decide +kernel
  have b7 : edgeBlock 7 260863 5 32 := by decide +kernel
  have b8 : edgeBlock 7 260863 6 0 := joinBlocks b6 b7
  have b9 : edgeBlock 7 260863 6 64 := by decide +kernel
  have b10 : edgeBlock 7 260863 7 0 := joinBlocks b8 b9
  have b11 : edgeBlock 7 260863 7 128 := by decide +kernel
  have b12 : edgeBlock 7 260863 8 0 := joinBlocks b10 b11
  have b13 : edgeBlock 7 260863 8 256 := by decide +kernel
  have b14 : edgeBlock 7 260863 9 0 := joinBlocks b12 b13
  have b15 : edgeBlock 7 260863 9 512 := by decide +kernel
  have b16 : edgeBlock 7 260863 10 0 := joinBlocks b14 b15
  have b17 : passed 8 260863 := fromEdges (by decide +kernel) b16
  have b18 : edgeBlock 8 23773 0 3 := fromChild (p := 260863) (by decide +kernel) b17
  have b19 : edgeBlock 8 23773 1 2 := joinBlocks b5 b18
  have b20 : edgeBlock 8 23773 2 0 := joinBlocks b4 b19
  have b21 : edgeBlock 8 23773 2 4 := by decide +kernel
  have b22 : edgeBlock 8 23773 3 0 := joinBlocks b20 b21
  have b23 : edgeBlock 8 23773 3 8 := by decide +kernel
  have b24 : edgeBlock 8 23773 4 0 := joinBlocks b22 b23
  have b25 : edgeBlock 8 23773 3 16 := by decide +kernel
  have b26 : edgeBlock 8 23773 3 24 := by decide +kernel
  have b27 : edgeBlock 8 23773 4 16 := joinBlocks b25 b26
  have b28 : edgeBlock 8 23773 5 0 := joinBlocks b24 b27
  have b29 : edgeBlock 8 23773 5 32 := by decide +kernel
  have b30 : edgeBlock 8 23773 6 0 := joinBlocks b28 b29
  have b31 : edgeBlock 8 23773 6 64 := by decide +kernel
  exact ⟨b0, b1, b2, b3, b30, b31⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 9 4793 1 0 ∧ edgeBlock 9 4793 0 2 ∧ edgeBlock 8 53171 3 0 ∧ edgeBlock 8 53171 3 8 := by
  have b32 : edgeBlock 8 23773 7 0 := joinBlocks grp0.2.2.2.2.1 grp0.2.2.2.2.2
  have b33 : edgeBlock 8 23773 7 128 := by decide +kernel
  have b34 : edgeBlock 8 23773 8 0 := joinBlocks b32 b33
  have b35 : edgeBlock 8 23773 8 256 := by decide +kernel
  have b36 : edgeBlock 8 23773 9 0 := joinBlocks b34 b35
  have b37 : edgeBlock 8 23773 9 512 := by decide +kernel
  have b38 : edgeBlock 8 23773 10 0 := joinBlocks b36 b37
  have b39 : edgeBlock 8 23773 10 1024 := by decide +kernel
  have b40 : edgeBlock 8 23773 11 0 := joinBlocks b38 b39
  have b41 : passed 9 23773 := fromEdges (by decide +kernel) b40
  have b42 : edgeBlock 9 4793 0 0 := fromChild (p := 23773) (by decide +kernel) b41
  have b43 : edgeBlock 9 4793 0 1 := by decide +kernel
  have b44 : edgeBlock 9 4793 1 0 := joinBlocks b42 b43
  have b45 : edgeBlock 9 4793 0 2 := by decide +kernel
  have b46 : edgeBlock 8 53171 2 0 := by decide +kernel
  have b47 : edgeBlock 7 951061 7 0 := by decide +kernel
  have b48 : edgeBlock 7 951061 7 128 := by decide +kernel
  have b49 : edgeBlock 7 951061 8 0 := joinBlocks b47 b48
  have b50 : passed 8 951061 := fromEdges (by decide +kernel) b49
  have b51 : edgeBlock 8 53171 0 4 := fromChild (p := 951061) (by decide +kernel) b50
  have b52 : edgeBlock 8 53171 0 5 := by decide +kernel
  have b53 : edgeBlock 8 53171 1 4 := joinBlocks b51 b52
  have b54 : edgeBlock 8 53171 0 6 := by decide +kernel
  have b55 : edgeBlock 7 599407 7 0 := by decide +kernel
  have b56 : edgeBlock 7 599407 7 128 := by decide +kernel
  have b57 : edgeBlock 7 599407 8 0 := joinBlocks b55 b56
  have b58 : passed 8 599407 := fromEdges (by decide +kernel) b57
  have b59 : edgeBlock 8 53171 0 7 := fromChild (p := 599407) (by decide +kernel) b58
  have b60 : edgeBlock 8 53171 1 6 := joinBlocks b54 b59
  have b61 : edgeBlock 8 53171 2 4 := joinBlocks b53 b60
  have b62 : edgeBlock 8 53171 3 0 := joinBlocks b46 b61
  have b63 : edgeBlock 8 53171 3 8 := by decide +kernel
  exact ⟨b44, b45, b62, b63⟩

set_option maxHeartbeats 0 in
private theorem grp2 : edgeBlock 9 4793 2 0 ∧ edgeBlock 8 42703 8 0 := by
  have b64 : edgeBlock 8 53171 4 0 := joinBlocks grp1.2.2.1 grp1.2.2.2
  have b65 : edgeBlock 8 53171 4 16 := by decide +kernel
  have b66 : edgeBlock 8 53171 5 0 := joinBlocks b64 b65
  have b67 : edgeBlock 8 53171 5 32 := by decide +kernel
  have b68 : edgeBlock 8 53171 6 0 := joinBlocks b66 b67
  have b69 : edgeBlock 8 53171 6 64 := by decide +kernel
  have b70 : edgeBlock 8 53171 7 0 := joinBlocks b68 b69
  have b71 : edgeBlock 8 53171 7 128 := by decide +kernel
  have b72 : edgeBlock 8 53171 8 0 := joinBlocks b70 b71
  have b73 : edgeBlock 8 53171 8 256 := by decide +kernel
  have b74 : edgeBlock 8 53171 9 0 := joinBlocks b72 b73
  have b75 : edgeBlock 8 53171 9 512 := by decide +kernel
  have b76 : edgeBlock 8 53171 10 0 := joinBlocks b74 b75
  have b77 : passed 9 53171 := fromEdges (by decide +kernel) b76
  have b78 : edgeBlock 9 4793 0 3 := fromChild (p := 53171) (by decide +kernel) b77
  have b79 : edgeBlock 9 4793 1 2 := joinBlocks grp1.2.1 b78
  have b80 : edgeBlock 9 4793 2 0 := joinBlocks grp1.1 b79
  have b81 : edgeBlock 8 42703 2 0 := by decide +kernel
  have b82 : edgeBlock 8 42703 1 4 := by decide +kernel
  have b83 : edgeBlock 8 42703 1 6 := by decide +kernel
  have b84 : edgeBlock 8 42703 2 4 := joinBlocks b82 b83
  have b85 : edgeBlock 8 42703 3 0 := joinBlocks b81 b84
  have b86 : edgeBlock 8 42703 3 8 := by decide +kernel
  have b87 : edgeBlock 8 42703 4 0 := joinBlocks b85 b86
  have b88 : edgeBlock 8 42703 4 16 := by decide +kernel
  have b89 : edgeBlock 8 42703 5 0 := joinBlocks b87 b88
  have b90 : edgeBlock 8 42703 5 32 := by decide +kernel
  have b91 : edgeBlock 8 42703 6 0 := joinBlocks b89 b90
  have b92 : edgeBlock 8 42703 6 64 := by decide +kernel
  have b93 : edgeBlock 8 42703 7 0 := joinBlocks b91 b92
  have b94 : edgeBlock 8 42703 7 128 := by decide +kernel
  have b95 : edgeBlock 8 42703 8 0 := joinBlocks b93 b94
  exact ⟨b80, b95⟩

set_option maxHeartbeats 0 in
private theorem grp3 : passed 10 4793 := by
  have b96 : edgeBlock 8 42703 8 256 := by decide +kernel
  have b97 : edgeBlock 8 42703 9 0 := joinBlocks grp2.2 b96
  have b98 : edgeBlock 8 42703 9 512 := by decide +kernel
  have b99 : edgeBlock 8 42703 10 0 := joinBlocks b97 b98
  have b100 : passed 9 42703 := fromEdges (by decide +kernel) b99
  have b101 : edgeBlock 9 4793 0 4 := fromChild (p := 42703) (by decide +kernel) b100
  have b102 : edgeBlock 9 4793 0 5 := by decide +kernel
  have b103 : edgeBlock 9 4793 1 4 := joinBlocks b101 b102
  have b104 : edgeBlock 9 4793 1 6 := by decide +kernel
  have b105 : edgeBlock 9 4793 2 4 := joinBlocks b103 b104
  have b106 : edgeBlock 9 4793 3 0 := joinBlocks grp2.1 b105
  have b107 : edgeBlock 9 4793 3 8 := by decide +kernel
  have b108 : edgeBlock 9 4793 4 0 := joinBlocks b106 b107
  have b109 : edgeBlock 9 4793 3 16 := by decide +kernel
  have b110 : edgeBlock 9 4793 3 24 := by decide +kernel
  have b111 : edgeBlock 9 4793 4 16 := joinBlocks b109 b110
  have b112 : edgeBlock 9 4793 5 0 := joinBlocks b108 b111
  have b113 : edgeBlock 9 4793 5 32 := by decide +kernel
  have b114 : edgeBlock 9 4793 6 0 := joinBlocks b112 b113
  have b115 : edgeBlock 9 4793 5 64 := by decide +kernel
  have b116 : edgeBlock 9 4793 5 96 := by decide +kernel
  have b117 : edgeBlock 9 4793 6 64 := joinBlocks b115 b116
  have b118 : edgeBlock 9 4793 7 0 := joinBlocks b114 b117
  have b119 : edgeBlock 9 4793 7 128 := by decide +kernel
  have b120 : edgeBlock 9 4793 8 0 := joinBlocks b118 b119
  have b121 : edgeBlock 9 4793 8 256 := by decide +kernel
  have b122 : edgeBlock 9 4793 9 0 := joinBlocks b120 b121
  have b123 : edgeBlock 9 4793 9 512 := by decide +kernel
  have b124 : edgeBlock 9 4793 10 0 := joinBlocks b122 b123
  have b125 : edgeBlock 9 4793 10 1024 := by decide +kernel
  have b126 : edgeBlock 9 4793 11 0 := joinBlocks b124 b125
  have b127 : passed 10 4793 := fromEdges (by decide +kernel) b126
  exact b127

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 10 719 4 0 ∧ edgeBlock 10 719 1 16 ∧ edgeBlock 10 719 0 18 ∧ edgeBlock 9 20879 4 0 ∧ edgeBlock 9 20879 4 16 := by
  have b128 : edgeBlock 10 719 0 1 := fromChild (p := 4793) (by decide +kernel) grp3
  have b129 : edgeBlock 10 719 1 0 := joinBlocks grp0.2.2.2.1 b128
  have b130 : edgeBlock 10 719 1 2 := by decide +kernel
  have b131 : edgeBlock 10 719 2 0 := joinBlocks b129 b130
  have b132 : edgeBlock 10 719 1 4 := by decide +kernel
  have b133 : edgeBlock 9 16253 4 0 := by decide +kernel
  have b134 : edgeBlock 9 16253 4 16 := by decide +kernel
  have b135 : edgeBlock 9 16253 5 0 := joinBlocks b133 b134
  have b136 : edgeBlock 9 16253 5 32 := by decide +kernel
  have b137 : edgeBlock 9 16253 6 0 := joinBlocks b135 b136
  have b138 : edgeBlock 9 16253 6 64 := by decide +kernel
  have b139 : edgeBlock 9 16253 7 0 := joinBlocks b137 b138
  have b140 : edgeBlock 9 16253 7 128 := by decide +kernel
  have b141 : edgeBlock 9 16253 8 0 := joinBlocks b139 b140
  have b142 : edgeBlock 9 16253 8 256 := by decide +kernel
  have b143 : edgeBlock 9 16253 9 0 := joinBlocks b141 b142
  have b144 : edgeBlock 9 16253 9 512 := by decide +kernel
  have b145 : edgeBlock 9 16253 10 0 := joinBlocks b143 b144
  have b146 : passed 10 16253 := fromEdges (by decide +kernel) b145
  have b147 : edgeBlock 10 719 0 6 := fromChild (p := 16253) (by decide +kernel) b146
  have b148 : edgeBlock 10 719 0 7 := by decide +kernel
  have b149 : edgeBlock 10 719 1 6 := joinBlocks b147 b148
  have b150 : edgeBlock 10 719 2 4 := joinBlocks b132 b149
  have b151 : edgeBlock 10 719 3 0 := joinBlocks b131 b150
  have b152 : edgeBlock 10 719 3 8 := by decide +kernel
  have b153 : edgeBlock 10 719 4 0 := joinBlocks b151 b152
  have b154 : edgeBlock 10 719 1 16 := by decide +kernel
  have b155 : edgeBlock 10 719 0 18 := by decide +kernel
  have b156 : edgeBlock 9 20879 3 0 := by decide +kernel
  have b157 : edgeBlock 9 20879 3 8 := by decide +kernel
  have b158 : edgeBlock 9 20879 4 0 := joinBlocks b156 b157
  have b159 : edgeBlock 9 20879 4 16 := by decide +kernel
  exact ⟨b153, b154, b155, b158, b159⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 10 719 3 16 ∧ edgeBlock 10 719 1 24 ∧ edgeBlock 10 719 0 26 ∧ edgeBlock 9 44453 8 0 := by
  have b160 : edgeBlock 9 20879 5 0 := joinBlocks grp4.2.2.2.1 grp4.2.2.2.2
  have b161 : edgeBlock 9 20879 5 32 := by decide +kernel
  have b162 : edgeBlock 9 20879 6 0 := joinBlocks b160 b161
  have b163 : edgeBlock 9 20879 6 64 := by decide +kernel
  have b164 : edgeBlock 9 20879 7 0 := joinBlocks b162 b163
  have b165 : edgeBlock 9 20879 7 128 := by decide +kernel
  have b166 : edgeBlock 9 20879 8 0 := joinBlocks b164 b165
  have b167 : edgeBlock 9 20879 8 256 := by decide +kernel
  have b168 : edgeBlock 9 20879 9 0 := joinBlocks b166 b167
  have b169 : passed 10 20879 := fromEdges (by decide +kernel) b168
  have b170 : edgeBlock 10 719 0 19 := fromChild (p := 20879) (by decide +kernel) b169
  have b171 : edgeBlock 10 719 1 18 := joinBlocks grp4.2.2.1 b170
  have b172 : edgeBlock 10 719 2 16 := joinBlocks grp4.2.1 b171
  have b173 : edgeBlock 10 719 2 20 := by decide +kernel
  have b174 : edgeBlock 10 719 3 16 := joinBlocks b172 b173
  have b175 : edgeBlock 10 719 1 24 := by decide +kernel
  have b176 : edgeBlock 10 719 0 26 := by decide +kernel
  have b177 : edgeBlock 9 44453 1 0 := by decide +kernel
  have b178 : edgeBlock 9 44453 1 2 := by decide +kernel
  have b179 : edgeBlock 9 44453 2 0 := joinBlocks b177 b178
  have b180 : edgeBlock 9 44453 2 4 := by decide +kernel
  have b181 : edgeBlock 9 44453 3 0 := joinBlocks b179 b180
  have b182 : edgeBlock 9 44453 3 8 := by decide +kernel
  have b183 : edgeBlock 9 44453 4 0 := joinBlocks b181 b182
  have b184 : edgeBlock 9 44453 4 16 := by decide +kernel
  have b185 : edgeBlock 9 44453 5 0 := joinBlocks b183 b184
  have b186 : edgeBlock 9 44453 5 32 := by decide +kernel
  have b187 : edgeBlock 9 44453 6 0 := joinBlocks b185 b186
  have b188 : edgeBlock 9 44453 6 64 := by decide +kernel
  have b189 : edgeBlock 9 44453 7 0 := joinBlocks b187 b188
  have b190 : edgeBlock 9 44453 7 128 := by decide +kernel
  have b191 : edgeBlock 9 44453 8 0 := joinBlocks b189 b190
  exact ⟨b174, b175, b176, b191⟩

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 10 719 9 0 := by
  have b192 : passed 10 44453 := fromEdges (by decide +kernel) grp5.2.2.2
  have b193 : edgeBlock 10 719 0 27 := fromChild (p := 44453) (by decide +kernel) b192
  have b194 : edgeBlock 10 719 1 26 := joinBlocks grp5.2.2.1 b193
  have b195 : edgeBlock 10 719 2 24 := joinBlocks grp5.2.1 b194
  have b196 : edgeBlock 10 719 2 28 := by decide +kernel
  have b197 : edgeBlock 10 719 3 24 := joinBlocks b195 b196
  have b198 : edgeBlock 10 719 4 16 := joinBlocks grp5.1 b197
  have b199 : edgeBlock 10 719 5 0 := joinBlocks grp4.1 b198
  have b200 : edgeBlock 10 719 3 32 := by decide +kernel
  have b201 : edgeBlock 10 719 3 40 := by decide +kernel
  have b202 : edgeBlock 10 719 4 32 := joinBlocks b200 b201
  have b203 : edgeBlock 10 719 4 48 := by decide +kernel
  have b204 : edgeBlock 10 719 5 32 := joinBlocks b202 b203
  have b205 : edgeBlock 10 719 6 0 := joinBlocks b199 b204
  have b206 : edgeBlock 10 719 2 64 := by decide +kernel
  have b207 : edgeBlock 10 719 2 68 := by decide +kernel
  have b208 : edgeBlock 10 719 3 64 := joinBlocks b206 b207
  have b209 : edgeBlock 10 719 3 72 := by decide +kernel
  have b210 : edgeBlock 10 719 4 64 := joinBlocks b208 b209
  have b211 : edgeBlock 10 719 4 80 := by decide +kernel
  have b212 : edgeBlock 10 719 5 64 := joinBlocks b210 b211
  have b213 : edgeBlock 10 719 5 96 := by decide +kernel
  have b214 : edgeBlock 10 719 6 64 := joinBlocks b212 b213
  have b215 : edgeBlock 10 719 7 0 := joinBlocks b205 b214
  have b216 : edgeBlock 10 719 6 128 := by decide +kernel
  have b217 : edgeBlock 10 719 6 192 := by decide +kernel
  have b218 : edgeBlock 10 719 7 128 := joinBlocks b216 b217
  have b219 : edgeBlock 10 719 8 0 := joinBlocks b215 b218
  have b220 : edgeBlock 10 719 7 256 := by decide +kernel
  have b221 : edgeBlock 10 719 7 384 := by decide +kernel
  have b222 : edgeBlock 10 719 8 256 := joinBlocks b220 b221
  have b223 : edgeBlock 10 719 9 0 := joinBlocks b219 b222
  exact b223

set_option maxHeartbeats 0 in
private theorem grp7 : edgeBlock 11 139 1 0 ∧ edgeBlock 11 139 0 2 ∧ edgeBlock 10 1277 1 0 ∧ edgeBlock 10 1277 0 2 ∧ passed 10 16091 := by
  have b224 : edgeBlock 10 719 8 512 := by decide +kernel
  have b225 : edgeBlock 10 719 8 768 := by decide +kernel
  have b226 : edgeBlock 10 719 9 512 := joinBlocks b224 b225
  have b227 : edgeBlock 10 719 10 0 := joinBlocks grp6 b226
  have b228 : edgeBlock 10 719 9 1024 := by decide +kernel
  have b229 : edgeBlock 10 719 9 1536 := by decide +kernel
  have b230 : edgeBlock 10 719 10 1024 := joinBlocks b228 b229
  have b231 : edgeBlock 10 719 11 0 := joinBlocks b227 b230
  have b232 : edgeBlock 10 719 9 2048 := by decide +kernel
  have b233 : edgeBlock 10 719 9 2560 := by decide +kernel
  have b234 : edgeBlock 10 719 10 2048 := joinBlocks b232 b233
  have b235 : edgeBlock 10 719 10 3072 := by decide +kernel
  have b236 : edgeBlock 10 719 11 2048 := joinBlocks b234 b235
  have b237 : edgeBlock 10 719 12 0 := joinBlocks b231 b236
  have b238 : passed 11 719 := fromEdges (by decide +kernel) b237
  have b239 : edgeBlock 11 139 0 1 := fromChild (p := 719) (by decide +kernel) b238
  have b240 : edgeBlock 11 139 1 0 := joinBlocks grp0.2.2.1 b239
  have b241 : edgeBlock 11 139 0 2 := by decide +kernel
  have b242 : edgeBlock 10 1277 1 0 := by decide +kernel
  have b243 : edgeBlock 10 1277 0 2 := by decide +kernel
  have b244 : edgeBlock 9 16091 5 0 := by decide +kernel
  have b245 : edgeBlock 9 16091 5 32 := by decide +kernel
  have b246 : edgeBlock 9 16091 6 0 := joinBlocks b244 b245
  have b247 : edgeBlock 9 16091 6 64 := by decide +kernel
  have b248 : edgeBlock 9 16091 7 0 := joinBlocks b246 b247
  have b249 : edgeBlock 9 16091 7 128 := by decide +kernel
  have b250 : edgeBlock 9 16091 8 0 := joinBlocks b248 b249
  have b251 : edgeBlock 9 16091 8 256 := by decide +kernel
  have b252 : edgeBlock 9 16091 9 0 := joinBlocks b250 b251
  have b253 : edgeBlock 9 16091 9 512 := by decide +kernel
  have b254 : edgeBlock 9 16091 10 0 := joinBlocks b252 b253
  have b255 : passed 10 16091 := fromEdges (by decide +kernel) b254
  exact ⟨b240, b241, b242, b243, b255⟩

set_option maxHeartbeats 0 in
private theorem grp8 : edgeBlock 10 1277 5 0 ∧ edgeBlock 10 1277 4 32 := by
  have b256 : edgeBlock 10 1277 0 3 := fromChild (p := 16091) (by decide +kernel) grp7.2.2.2.2
  have b257 : edgeBlock 10 1277 1 2 := joinBlocks grp7.2.2.2.1 b256
  have b258 : edgeBlock 10 1277 2 0 := joinBlocks grp7.2.2.1 b257
  have b259 : edgeBlock 9 19841 2 0 := by decide +kernel
  have b260 : edgeBlock 9 19841 1 4 := by decide +kernel
  have b261 : edgeBlock 9 19841 1 6 := by decide +kernel
  have b262 : edgeBlock 9 19841 2 4 := joinBlocks b260 b261
  have b263 : edgeBlock 9 19841 3 0 := joinBlocks b259 b262
  have b264 : edgeBlock 9 19841 3 8 := by decide +kernel
  have b265 : edgeBlock 9 19841 4 0 := joinBlocks b263 b264
  have b266 : edgeBlock 9 19841 4 16 := by decide +kernel
  have b267 : edgeBlock 9 19841 5 0 := joinBlocks b265 b266
  have b268 : edgeBlock 9 19841 5 32 := by decide +kernel
  have b269 : edgeBlock 9 19841 6 0 := joinBlocks b267 b268
  have b270 : edgeBlock 9 19841 6 64 := by decide +kernel
  have b271 : edgeBlock 9 19841 7 0 := joinBlocks b269 b270
  have b272 : edgeBlock 9 19841 7 128 := by decide +kernel
  have b273 : edgeBlock 9 19841 8 0 := joinBlocks b271 b272
  have b274 : edgeBlock 9 19841 8 256 := by decide +kernel
  have b275 : edgeBlock 9 19841 9 0 := joinBlocks b273 b274
  have b276 : passed 10 19841 := fromEdges (by decide +kernel) b275
  have b277 : edgeBlock 10 1277 0 4 := fromChild (p := 19841) (by decide +kernel) b276
  have b278 : edgeBlock 10 1277 0 5 := by decide +kernel
  have b279 : edgeBlock 10 1277 1 4 := joinBlocks b277 b278
  have b280 : edgeBlock 10 1277 1 6 := by decide +kernel
  have b281 : edgeBlock 10 1277 2 4 := joinBlocks b279 b280
  have b282 : edgeBlock 10 1277 3 0 := joinBlocks b258 b281
  have b283 : edgeBlock 10 1277 3 8 := by decide +kernel
  have b284 : edgeBlock 10 1277 4 0 := joinBlocks b282 b283
  have b285 : edgeBlock 10 1277 4 16 := by decide +kernel
  have b286 : edgeBlock 10 1277 5 0 := joinBlocks b284 b285
  have b287 : edgeBlock 10 1277 4 32 := by decide +kernel
  exact ⟨b286, b287⟩

set_option maxHeartbeats 0 in
private theorem grp9 : edgeBlock 11 139 2 0 ∧ edgeBlock 11 139 1 4 ∧ edgeBlock 11 139 0 6 ∧ edgeBlock 8 36899 6 0 := by
  have b288 : edgeBlock 10 1277 4 48 := by decide +kernel
  have b289 : edgeBlock 10 1277 5 32 := joinBlocks grp8.2 b288
  have b290 : edgeBlock 10 1277 6 0 := joinBlocks grp8.1 b289
  have b291 : edgeBlock 10 1277 6 64 := by decide +kernel
  have b292 : edgeBlock 10 1277 7 0 := joinBlocks b290 b291
  have b293 : edgeBlock 10 1277 7 128 := by decide +kernel
  have b294 : edgeBlock 10 1277 8 0 := joinBlocks b292 b293
  have b295 : edgeBlock 10 1277 8 256 := by decide +kernel
  have b296 : edgeBlock 10 1277 9 0 := joinBlocks b294 b295
  have b297 : edgeBlock 10 1277 9 512 := by decide +kernel
  have b298 : edgeBlock 10 1277 10 0 := joinBlocks b296 b297
  have b299 : edgeBlock 10 1277 10 1024 := by decide +kernel
  have b300 : edgeBlock 10 1277 11 0 := joinBlocks b298 b299
  have b301 : passed 11 1277 := fromEdges (by decide +kernel) b300
  have b302 : edgeBlock 11 139 0 3 := fromChild (p := 1277) (by decide +kernel) b301
  have b303 : edgeBlock 11 139 1 2 := joinBlocks grp7.2.1 b302
  have b304 : edgeBlock 11 139 2 0 := joinBlocks grp7.1 b303
  have b305 : edgeBlock 11 139 1 4 := by decide +kernel
  have b306 : edgeBlock 10 3529 6 0 := by decide +kernel
  have b307 : edgeBlock 10 3529 6 64 := by decide +kernel
  have b308 : edgeBlock 10 3529 7 0 := joinBlocks b306 b307
  have b309 : edgeBlock 10 3529 7 128 := by decide +kernel
  have b310 : edgeBlock 10 3529 8 0 := joinBlocks b308 b309
  have b311 : edgeBlock 10 3529 8 256 := by decide +kernel
  have b312 : edgeBlock 10 3529 9 0 := joinBlocks b310 b311
  have b313 : edgeBlock 10 3529 9 512 := by decide +kernel
  have b314 : edgeBlock 10 3529 10 0 := joinBlocks b312 b313
  have b315 : passed 11 3529 := fromEdges (by decide +kernel) b314
  have b316 : edgeBlock 11 139 0 6 := fromChild (p := 3529) (by decide +kernel) b315
  have b317 : edgeBlock 8 36899 5 0 := by decide +kernel
  have b318 : edgeBlock 8 36899 5 32 := by decide +kernel
  have b319 : edgeBlock 8 36899 6 0 := joinBlocks b317 b318
  exact ⟨b304, b305, b316, b319⟩

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 9 10037 10 0 := by
  have b320 : edgeBlock 8 36899 6 64 := by decide +kernel
  have b321 : edgeBlock 8 36899 7 0 := joinBlocks grp9.2.2.2 b320
  have b322 : edgeBlock 8 36899 7 128 := by decide +kernel
  have b323 : edgeBlock 8 36899 8 0 := joinBlocks b321 b322
  have b324 : edgeBlock 8 36899 8 256 := by decide +kernel
  have b325 : edgeBlock 8 36899 9 0 := joinBlocks b323 b324
  have b326 : edgeBlock 8 36899 9 512 := by decide +kernel
  have b327 : edgeBlock 8 36899 10 0 := joinBlocks b325 b326
  have b328 : passed 9 36899 := fromEdges (by decide +kernel) b327
  have b329 : edgeBlock 9 10037 0 0 := fromChild (p := 36899) (by decide +kernel) b328
  have b330 : edgeBlock 9 10037 0 1 := by decide +kernel
  have b331 : edgeBlock 9 10037 1 0 := joinBlocks b329 b330
  have b332 : edgeBlock 9 10037 1 2 := by decide +kernel
  have b333 : edgeBlock 9 10037 2 0 := joinBlocks b331 b332
  have b334 : edgeBlock 9 10037 2 4 := by decide +kernel
  have b335 : edgeBlock 9 10037 3 0 := joinBlocks b333 b334
  have b336 : edgeBlock 9 10037 3 8 := by decide +kernel
  have b337 : edgeBlock 9 10037 4 0 := joinBlocks b335 b336
  have b338 : edgeBlock 9 10037 3 16 := by decide +kernel
  have b339 : edgeBlock 9 10037 3 24 := by decide +kernel
  have b340 : edgeBlock 9 10037 4 16 := joinBlocks b338 b339
  have b341 : edgeBlock 9 10037 5 0 := joinBlocks b337 b340
  have b342 : edgeBlock 9 10037 5 32 := by decide +kernel
  have b343 : edgeBlock 9 10037 6 0 := joinBlocks b341 b342
  have b344 : edgeBlock 9 10037 6 64 := by decide +kernel
  have b345 : edgeBlock 9 10037 7 0 := joinBlocks b343 b344
  have b346 : edgeBlock 9 10037 7 128 := by decide +kernel
  have b347 : edgeBlock 9 10037 8 0 := joinBlocks b345 b346
  have b348 : edgeBlock 9 10037 8 256 := by decide +kernel
  have b349 : edgeBlock 9 10037 9 0 := joinBlocks b347 b348
  have b350 : edgeBlock 9 10037 9 512 := by decide +kernel
  have b351 : edgeBlock 9 10037 10 0 := joinBlocks b349 b350
  exact b351

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 10 2213 2 0 ∧ edgeBlock 9 17159 1 0 ∧ edgeBlock 9 17159 0 2 ∧ edgeBlock 8 182813 4 0 ∧ edgeBlock 8 182813 4 16 := by
  have b352 : passed 10 10037 := fromEdges (by decide +kernel) grp10
  have b353 : edgeBlock 10 2213 0 0 := fromChild (p := 10037) (by decide +kernel) b352
  have b354 : edgeBlock 10 2213 0 1 := by decide +kernel
  have b355 : edgeBlock 10 2213 1 0 := joinBlocks b353 b354
  have b356 : edgeBlock 10 2213 1 2 := by decide +kernel
  have b357 : edgeBlock 10 2213 2 0 := joinBlocks b355 b356
  have b358 : edgeBlock 9 17159 1 0 := by decide +kernel
  have b359 : edgeBlock 9 17159 0 2 := by decide +kernel
  have b360 : edgeBlock 7 562427 2 0 := by decide +kernel
  have b361 : edgeBlock 7 562427 2 4 := by decide +kernel
  have b362 : edgeBlock 7 562427 3 0 := joinBlocks b360 b361
  have b363 : edgeBlock 7 562427 3 8 := by decide +kernel
  have b364 : edgeBlock 7 562427 4 0 := joinBlocks b362 b363
  have b365 : edgeBlock 7 562427 4 16 := by decide +kernel
  have b366 : edgeBlock 7 562427 5 0 := joinBlocks b364 b365
  have b367 : edgeBlock 7 562427 5 32 := by decide +kernel
  have b368 : edgeBlock 7 562427 6 0 := joinBlocks b366 b367
  have b369 : edgeBlock 7 562427 6 64 := by decide +kernel
  have b370 : edgeBlock 7 562427 7 0 := joinBlocks b368 b369
  have b371 : edgeBlock 7 562427 7 128 := by decide +kernel
  have b372 : edgeBlock 7 562427 8 0 := joinBlocks b370 b371
  have b373 : passed 8 562427 := fromEdges (by decide +kernel) b372
  have b374 : edgeBlock 8 182813 0 0 := fromChild (p := 562427) (by decide +kernel) b373
  have b375 : edgeBlock 8 182813 0 1 := by decide +kernel
  have b376 : edgeBlock 8 182813 1 0 := joinBlocks b374 b375
  have b377 : edgeBlock 8 182813 1 2 := by decide +kernel
  have b378 : edgeBlock 8 182813 2 0 := joinBlocks b376 b377
  have b379 : edgeBlock 8 182813 2 4 := by decide +kernel
  have b380 : edgeBlock 8 182813 3 0 := joinBlocks b378 b379
  have b381 : edgeBlock 8 182813 3 8 := by decide +kernel
  have b382 : edgeBlock 8 182813 4 0 := joinBlocks b380 b381
  have b383 : edgeBlock 8 182813 4 16 := by decide +kernel
  exact ⟨b357, b358, b359, b382, b383⟩

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 10 2213 3 0 := by
  have b384 : edgeBlock 8 182813 5 0 := joinBlocks grp11.2.2.2.1 grp11.2.2.2.2
  have b385 : edgeBlock 8 182813 5 32 := by decide +kernel
  have b386 : edgeBlock 8 182813 6 0 := joinBlocks b384 b385
  have b387 : edgeBlock 8 182813 6 64 := by decide +kernel
  have b388 : edgeBlock 8 182813 7 0 := joinBlocks b386 b387
  have b389 : edgeBlock 8 182813 7 128 := by decide +kernel
  have b390 : edgeBlock 8 182813 8 0 := joinBlocks b388 b389
  have b391 : passed 9 182813 := fromEdges (by decide +kernel) b390
  have b392 : edgeBlock 9 17159 0 3 := fromChild (p := 182813) (by decide +kernel) b391
  have b393 : edgeBlock 9 17159 1 2 := joinBlocks grp11.2.2.1 b392
  have b394 : edgeBlock 9 17159 2 0 := joinBlocks grp11.2.1 b393
  have b395 : edgeBlock 9 17159 2 4 := by decide +kernel
  have b396 : edgeBlock 9 17159 3 0 := joinBlocks b394 b395
  have b397 : edgeBlock 9 17159 3 8 := by decide +kernel
  have b398 : edgeBlock 9 17159 4 0 := joinBlocks b396 b397
  have b399 : edgeBlock 9 17159 4 16 := by decide +kernel
  have b400 : edgeBlock 9 17159 5 0 := joinBlocks b398 b399
  have b401 : edgeBlock 9 17159 5 32 := by decide +kernel
  have b402 : edgeBlock 9 17159 6 0 := joinBlocks b400 b401
  have b403 : edgeBlock 9 17159 6 64 := by decide +kernel
  have b404 : edgeBlock 9 17159 7 0 := joinBlocks b402 b403
  have b405 : edgeBlock 9 17159 7 128 := by decide +kernel
  have b406 : edgeBlock 9 17159 8 0 := joinBlocks b404 b405
  have b407 : edgeBlock 9 17159 8 256 := by decide +kernel
  have b408 : edgeBlock 9 17159 9 0 := joinBlocks b406 b407
  have b409 : passed 10 17159 := fromEdges (by decide +kernel) b408
  have b410 : edgeBlock 10 2213 0 4 := fromChild (p := 17159) (by decide +kernel) b409
  have b411 : edgeBlock 10 2213 0 5 := by decide +kernel
  have b412 : edgeBlock 10 2213 1 4 := joinBlocks b410 b411
  have b413 : edgeBlock 10 2213 1 6 := by decide +kernel
  have b414 : edgeBlock 10 2213 2 4 := joinBlocks b412 b413
  have b415 : edgeBlock 10 2213 3 0 := joinBlocks grp11.1 b414
  exact b415

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 11 139 4 0 ∧ edgeBlock 11 139 1 16 ∧ edgeBlock 11 139 0 18 ∧ edgeBlock 10 4957 7 0 := by
  have b416 : edgeBlock 10 2213 3 8 := by decide +kernel
  have b417 : edgeBlock 10 2213 4 0 := joinBlocks grp12 b416
  have b418 : edgeBlock 10 2213 4 16 := by decide +kernel
  have b419 : edgeBlock 10 2213 5 0 := joinBlocks b417 b418
  have b420 : edgeBlock 10 2213 5 32 := by decide +kernel
  have b421 : edgeBlock 10 2213 6 0 := joinBlocks b419 b420
  have b422 : edgeBlock 10 2213 6 64 := by decide +kernel
  have b423 : edgeBlock 10 2213 7 0 := joinBlocks b421 b422
  have b424 : edgeBlock 10 2213 7 128 := by decide +kernel
  have b425 : edgeBlock 10 2213 8 0 := joinBlocks b423 b424
  have b426 : edgeBlock 10 2213 8 256 := by decide +kernel
  have b427 : edgeBlock 10 2213 9 0 := joinBlocks b425 b426
  have b428 : edgeBlock 10 2213 9 512 := by decide +kernel
  have b429 : edgeBlock 10 2213 10 0 := joinBlocks b427 b428
  have b430 : passed 11 2213 := fromEdges (by decide +kernel) b429
  have b431 : edgeBlock 11 139 0 7 := fromChild (p := 2213) (by decide +kernel) b430
  have b432 : edgeBlock 11 139 1 6 := joinBlocks grp9.2.2.1 b431
  have b433 : edgeBlock 11 139 2 4 := joinBlocks grp9.2.1 b432
  have b434 : edgeBlock 11 139 3 0 := joinBlocks grp9.1 b433
  have b435 : edgeBlock 11 139 3 8 := by decide +kernel
  have b436 : edgeBlock 11 139 4 0 := joinBlocks b434 b435
  have b437 : edgeBlock 11 139 1 16 := by decide +kernel
  have b438 : edgeBlock 10 6221 6 0 := by decide +kernel
  have b439 : edgeBlock 10 6221 6 64 := by decide +kernel
  have b440 : edgeBlock 10 6221 7 0 := joinBlocks b438 b439
  have b441 : edgeBlock 10 6221 7 128 := by decide +kernel
  have b442 : edgeBlock 10 6221 8 0 := joinBlocks b440 b441
  have b443 : edgeBlock 10 6221 8 256 := by decide +kernel
  have b444 : edgeBlock 10 6221 9 0 := joinBlocks b442 b443
  have b445 : passed 11 6221 := fromEdges (by decide +kernel) b444
  have b446 : edgeBlock 11 139 0 18 := fromChild (p := 6221) (by decide +kernel) b445
  have b447 : edgeBlock 10 4957 7 0 := by decide +kernel
  exact ⟨b436, b437, b446, b447⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 11 139 2 16 ∧ edgeBlock 11 139 0 20 ∧ edgeBlock 10 5171 3 0 := by
  have b448 : edgeBlock 10 4957 7 128 := by decide +kernel
  have b449 : edgeBlock 10 4957 8 0 := joinBlocks grp13.2.2.2 b448
  have b450 : edgeBlock 10 4957 8 256 := by decide +kernel
  have b451 : edgeBlock 10 4957 9 0 := joinBlocks b449 b450
  have b452 : passed 11 4957 := fromEdges (by decide +kernel) b451
  have b453 : edgeBlock 11 139 0 19 := fromChild (p := 4957) (by decide +kernel) b452
  have b454 : edgeBlock 11 139 1 18 := joinBlocks grp13.2.2.1 b453
  have b455 : edgeBlock 11 139 2 16 := joinBlocks grp13.2.1 b454
  have b456 : edgeBlock 11 139 0 20 := by decide +kernel
  have b457 : edgeBlock 10 5171 1 0 := by decide +kernel
  have b458 : edgeBlock 10 5171 0 2 := by decide +kernel
  have b459 : edgeBlock 9 35963 1 0 := by decide +kernel
  have b460 : edgeBlock 9 35963 1 2 := by decide +kernel
  have b461 : edgeBlock 9 35963 2 0 := joinBlocks b459 b460
  have b462 : edgeBlock 9 35963 2 4 := by decide +kernel
  have b463 : edgeBlock 9 35963 3 0 := joinBlocks b461 b462
  have b464 : edgeBlock 9 35963 3 8 := by decide +kernel
  have b465 : edgeBlock 9 35963 4 0 := joinBlocks b463 b464
  have b466 : edgeBlock 9 35963 4 16 := by decide +kernel
  have b467 : edgeBlock 9 35963 5 0 := joinBlocks b465 b466
  have b468 : edgeBlock 9 35963 5 32 := by decide +kernel
  have b469 : edgeBlock 9 35963 6 0 := joinBlocks b467 b468
  have b470 : edgeBlock 9 35963 6 64 := by decide +kernel
  have b471 : edgeBlock 9 35963 7 0 := joinBlocks b469 b470
  have b472 : edgeBlock 9 35963 7 128 := by decide +kernel
  have b473 : edgeBlock 9 35963 8 0 := joinBlocks b471 b472
  have b474 : passed 10 35963 := fromEdges (by decide +kernel) b473
  have b475 : edgeBlock 10 5171 0 3 := fromChild (p := 35963) (by decide +kernel) b474
  have b476 : edgeBlock 10 5171 1 2 := joinBlocks b458 b475
  have b477 : edgeBlock 10 5171 2 0 := joinBlocks b457 b476
  have b478 : edgeBlock 10 5171 2 4 := by decide +kernel
  have b479 : edgeBlock 10 5171 3 0 := joinBlocks b477 b478
  exact ⟨b455, b456, b479⟩

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 11 139 3 16 ∧ edgeBlock 11 139 0 24 ∧ edgeBlock 10 6007 0 0 ∧ edgeBlock 8 161093 3 0 ∧ edgeBlock 8 161093 3 8 := by
  have b480 : edgeBlock 10 5171 3 8 := by decide +kernel
  have b481 : edgeBlock 10 5171 4 0 := joinBlocks grp14.2.2 b480
  have b482 : edgeBlock 10 5171 4 16 := by decide +kernel
  have b483 : edgeBlock 10 5171 5 0 := joinBlocks b481 b482
  have b484 : edgeBlock 10 5171 5 32 := by decide +kernel
  have b485 : edgeBlock 10 5171 6 0 := joinBlocks b483 b484
  have b486 : edgeBlock 10 5171 6 64 := by decide +kernel
  have b487 : edgeBlock 10 5171 7 0 := joinBlocks b485 b486
  have b488 : edgeBlock 10 5171 7 128 := by decide +kernel
  have b489 : edgeBlock 10 5171 8 0 := joinBlocks b487 b488
  have b490 : edgeBlock 10 5171 8 256 := by decide +kernel
  have b491 : edgeBlock 10 5171 9 0 := joinBlocks b489 b490
  have b492 : passed 11 5171 := fromEdges (by decide +kernel) b491
  have b493 : edgeBlock 11 139 0 21 := fromChild (p := 5171) (by decide +kernel) b492
  have b494 : edgeBlock 11 139 1 20 := joinBlocks grp14.2.1 b493
  have b495 : edgeBlock 11 139 1 22 := by decide +kernel
  have b496 : edgeBlock 11 139 2 20 := joinBlocks b494 b495
  have b497 : edgeBlock 11 139 3 16 := joinBlocks grp14.1 b496
  have b498 : edgeBlock 11 139 0 24 := by decide +kernel
  have b499 : edgeBlock 9 25943 6 0 := by decide +kernel
  have b500 : edgeBlock 9 25943 6 64 := by decide +kernel
  have b501 : edgeBlock 9 25943 7 0 := joinBlocks b499 b500
  have b502 : edgeBlock 9 25943 7 128 := by decide +kernel
  have b503 : edgeBlock 9 25943 8 0 := joinBlocks b501 b502
  have b504 : edgeBlock 9 25943 8 256 := by decide +kernel
  have b505 : edgeBlock 9 25943 9 0 := joinBlocks b503 b504
  have b506 : passed 10 25943 := fromEdges (by decide +kernel) b505
  have b507 : edgeBlock 10 6007 0 0 := fromChild (p := 25943) (by decide +kernel) b506
  have b508 : edgeBlock 8 161093 2 0 := by decide +kernel
  have b509 : edgeBlock 8 161093 2 4 := by decide +kernel
  have b510 : edgeBlock 8 161093 3 0 := joinBlocks b508 b509
  have b511 : edgeBlock 8 161093 3 8 := by decide +kernel
  exact ⟨b497, b498, b507, b510, b511⟩

set_option maxHeartbeats 0 in
private theorem grp16 : edgeBlock 10 6007 2 0 := by
  have b512 : edgeBlock 8 161093 4 0 := joinBlocks grp15.2.2.2.1 grp15.2.2.2.2
  have b513 : edgeBlock 8 161093 4 16 := by decide +kernel
  have b514 : edgeBlock 8 161093 5 0 := joinBlocks b512 b513
  have b515 : edgeBlock 8 161093 5 32 := by decide +kernel
  have b516 : edgeBlock 8 161093 6 0 := joinBlocks b514 b515
  have b517 : edgeBlock 8 161093 6 64 := by decide +kernel
  have b518 : edgeBlock 8 161093 7 0 := joinBlocks b516 b517
  have b519 : edgeBlock 8 161093 7 128 := by decide +kernel
  have b520 : edgeBlock 8 161093 8 0 := joinBlocks b518 b519
  have b521 : passed 9 161093 := fromEdges (by decide +kernel) b520
  have b522 : edgeBlock 9 33317 0 0 := fromChild (p := 161093) (by decide +kernel) b521
  have b523 : edgeBlock 9 33317 0 1 := by decide +kernel
  have b524 : edgeBlock 9 33317 1 0 := joinBlocks b522 b523
  have b525 : edgeBlock 9 33317 1 2 := by decide +kernel
  have b526 : edgeBlock 9 33317 2 0 := joinBlocks b524 b525
  have b527 : edgeBlock 9 33317 2 4 := by decide +kernel
  have b528 : edgeBlock 9 33317 3 0 := joinBlocks b526 b527
  have b529 : edgeBlock 9 33317 3 8 := by decide +kernel
  have b530 : edgeBlock 9 33317 4 0 := joinBlocks b528 b529
  have b531 : edgeBlock 9 33317 4 16 := by decide +kernel
  have b532 : edgeBlock 9 33317 5 0 := joinBlocks b530 b531
  have b533 : edgeBlock 9 33317 5 32 := by decide +kernel
  have b534 : edgeBlock 9 33317 6 0 := joinBlocks b532 b533
  have b535 : edgeBlock 9 33317 6 64 := by decide +kernel
  have b536 : edgeBlock 9 33317 7 0 := joinBlocks b534 b535
  have b537 : edgeBlock 9 33317 7 128 := by decide +kernel
  have b538 : edgeBlock 9 33317 8 0 := joinBlocks b536 b537
  have b539 : passed 10 33317 := fromEdges (by decide +kernel) b538
  have b540 : edgeBlock 10 6007 0 1 := fromChild (p := 33317) (by decide +kernel) b539
  have b541 : edgeBlock 10 6007 1 0 := joinBlocks grp15.2.2.1 b540
  have b542 : edgeBlock 10 6007 1 2 := by decide +kernel
  have b543 : edgeBlock 10 6007 2 0 := joinBlocks b541 b542
  exact b543

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 11 139 5 0 ∧ edgeBlock 11 139 0 32 ∧ edgeBlock 10 11353 4 0 ∧ edgeBlock 10 11353 4 16 := by
  have b544 : edgeBlock 10 6007 2 4 := by decide +kernel
  have b545 : edgeBlock 10 6007 3 0 := joinBlocks grp16 b544
  have b546 : edgeBlock 10 6007 3 8 := by decide +kernel
  have b547 : edgeBlock 10 6007 4 0 := joinBlocks b545 b546
  have b548 : edgeBlock 10 6007 4 16 := by decide +kernel
  have b549 : edgeBlock 10 6007 5 0 := joinBlocks b547 b548
  have b550 : edgeBlock 10 6007 5 32 := by decide +kernel
  have b551 : edgeBlock 10 6007 6 0 := joinBlocks b549 b550
  have b552 : edgeBlock 10 6007 6 64 := by decide +kernel
  have b553 : edgeBlock 10 6007 7 0 := joinBlocks b551 b552
  have b554 : edgeBlock 10 6007 7 128 := by decide +kernel
  have b555 : edgeBlock 10 6007 8 0 := joinBlocks b553 b554
  have b556 : edgeBlock 10 6007 8 256 := by decide +kernel
  have b557 : edgeBlock 10 6007 9 0 := joinBlocks b555 b556
  have b558 : passed 11 6007 := fromEdges (by decide +kernel) b557
  have b559 : edgeBlock 11 139 0 25 := fromChild (p := 6007) (by decide +kernel) b558
  have b560 : edgeBlock 11 139 1 24 := joinBlocks grp15.2.1 b559
  have b561 : edgeBlock 11 139 1 26 := by decide +kernel
  have b562 : edgeBlock 11 139 2 24 := joinBlocks b560 b561
  have b563 : edgeBlock 11 139 2 28 := by decide +kernel
  have b564 : edgeBlock 11 139 3 24 := joinBlocks b562 b563
  have b565 : edgeBlock 11 139 4 16 := joinBlocks grp15.1 b564
  have b566 : edgeBlock 11 139 5 0 := joinBlocks grp13.1 b565
  have b567 : edgeBlock 11 139 0 32 := by decide +kernel
  have b568 : edgeBlock 10 11353 1 0 := by decide +kernel
  have b569 : edgeBlock 10 11353 1 2 := by decide +kernel
  have b570 : edgeBlock 10 11353 2 0 := joinBlocks b568 b569
  have b571 : edgeBlock 10 11353 2 4 := by decide +kernel
  have b572 : edgeBlock 10 11353 3 0 := joinBlocks b570 b571
  have b573 : edgeBlock 10 11353 3 8 := by decide +kernel
  have b574 : edgeBlock 10 11353 4 0 := joinBlocks b572 b573
  have b575 : edgeBlock 10 11353 4 16 := by decide +kernel
  exact ⟨b566, b567, b574, b575⟩

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 11 139 8 0 ∧ edgeBlock 11 139 7 256 := by
  have b576 : edgeBlock 10 11353 5 0 := joinBlocks grp17.2.2.1 grp17.2.2.2
  have b577 : edgeBlock 10 11353 5 32 := by decide +kernel
  have b578 : edgeBlock 10 11353 6 0 := joinBlocks b576 b577
  have b579 : edgeBlock 10 11353 6 64 := by decide +kernel
  have b580 : edgeBlock 10 11353 7 0 := joinBlocks b578 b579
  have b581 : edgeBlock 10 11353 7 128 := by decide +kernel
  have b582 : edgeBlock 10 11353 8 0 := joinBlocks b580 b581
  have b583 : passed 11 11353 := fromEdges (by decide +kernel) b582
  have b584 : edgeBlock 11 139 0 33 := fromChild (p := 11353) (by decide +kernel) b583
  have b585 : edgeBlock 11 139 1 32 := joinBlocks grp17.2.1 b584
  have b586 : edgeBlock 11 139 1 34 := by decide +kernel
  have b587 : edgeBlock 11 139 2 32 := joinBlocks b585 b586
  have b588 : edgeBlock 11 139 2 36 := by decide +kernel
  have b589 : edgeBlock 11 139 3 32 := joinBlocks b587 b588
  have b590 : edgeBlock 11 139 3 40 := by decide +kernel
  have b591 : edgeBlock 11 139 4 32 := joinBlocks b589 b590
  have b592 : edgeBlock 11 139 4 48 := by decide +kernel
  have b593 : edgeBlock 11 139 5 32 := joinBlocks b591 b592
  have b594 : edgeBlock 11 139 6 0 := joinBlocks grp17.1 b593
  have b595 : edgeBlock 11 139 4 64 := by decide +kernel
  have b596 : edgeBlock 11 139 4 80 := by decide +kernel
  have b597 : edgeBlock 11 139 5 64 := joinBlocks b595 b596
  have b598 : edgeBlock 11 139 5 96 := by decide +kernel
  have b599 : edgeBlock 11 139 6 64 := joinBlocks b597 b598
  have b600 : edgeBlock 11 139 7 0 := joinBlocks b594 b599
  have b601 : edgeBlock 11 139 5 128 := by decide +kernel
  have b602 : edgeBlock 11 139 5 160 := by decide +kernel
  have b603 : edgeBlock 11 139 6 128 := joinBlocks b601 b602
  have b604 : edgeBlock 11 139 6 192 := by decide +kernel
  have b605 : edgeBlock 11 139 7 128 := joinBlocks b603 b604
  have b606 : edgeBlock 11 139 8 0 := joinBlocks b600 b605
  have b607 : edgeBlock 11 139 7 256 := by decide +kernel
  exact ⟨b606, b607⟩

set_option maxHeartbeats 0 in
private theorem grp19 : edgeBlock 12 19 2 0 ∧ edgeBlock 11 239 0 0 ∧ edgeBlock 10 1163 1 0 ∧ edgeBlock 10 1163 0 2 ∧ edgeBlock 9 10211 2 0 ∧ edgeBlock 9 10211 1 4 ∧ edgeBlock 9 10211 0 6 ∧ edgeBlock 8 159421 8 0 := by
  have b608 : edgeBlock 11 139 7 384 := by decide +kernel
  have b609 : edgeBlock 11 139 8 256 := joinBlocks grp18.2 b608
  have b610 : edgeBlock 11 139 9 0 := joinBlocks grp18.1 b609
  have b611 : edgeBlock 11 139 8 512 := by decide +kernel
  have b612 : edgeBlock 11 139 8 768 := by decide +kernel
  have b613 : edgeBlock 11 139 9 512 := joinBlocks b611 b612
  have b614 : edgeBlock 11 139 10 0 := joinBlocks b610 b613
  have b615 : edgeBlock 11 139 9 1024 := by decide +kernel
  have b616 : edgeBlock 11 139 9 1536 := by decide +kernel
  have b617 : edgeBlock 11 139 10 1024 := joinBlocks b615 b616
  have b618 : edgeBlock 11 139 11 0 := joinBlocks b614 b617
  have b619 : edgeBlock 11 139 9 2048 := by decide +kernel
  have b620 : edgeBlock 11 139 9 2560 := by decide +kernel
  have b621 : edgeBlock 11 139 10 2048 := joinBlocks b619 b620
  have b622 : edgeBlock 11 139 10 3072 := by decide +kernel
  have b623 : edgeBlock 11 139 11 2048 := joinBlocks b621 b622
  have b624 : edgeBlock 11 139 12 0 := joinBlocks b618 b623
  have b625 : passed 12 139 := fromEdges (by decide +kernel) b624
  have b626 : edgeBlock 12 19 0 3 := fromChild (p := 139) (by decide +kernel) b625
  have b627 : edgeBlock 12 19 1 2 := joinBlocks grp0.2.1 b626
  have b628 : edgeBlock 12 19 2 0 := joinBlocks grp0.1 b627
  have b629 : edgeBlock 11 239 0 0 := by decide +kernel
  have b630 : edgeBlock 10 1163 1 0 := by decide +kernel
  have b631 : edgeBlock 10 1163 0 2 := by decide +kernel
  have b632 : edgeBlock 9 10211 2 0 := by decide +kernel
  have b633 : edgeBlock 9 10211 1 4 := by decide +kernel
  have b634 : edgeBlock 9 10211 0 6 := by decide +kernel
  have b635 : edgeBlock 8 159421 6 0 := by decide +kernel
  have b636 : edgeBlock 8 159421 6 64 := by decide +kernel
  have b637 : edgeBlock 8 159421 7 0 := joinBlocks b635 b636
  have b638 : edgeBlock 8 159421 7 128 := by decide +kernel
  have b639 : edgeBlock 8 159421 8 0 := joinBlocks b637 b638
  exact ⟨b628, b629, b630, b631, b632, b633, b634, b639⟩

set_option maxHeartbeats 0 in
private theorem grp20 : edgeBlock 10 1163 3 0 ∧ edgeBlock 10 1163 1 8 ∧ edgeBlock 9 25799 0 0 ∧ edgeBlock 8 145933 6 0 := by
  have b640 : passed 9 159421 := fromEdges (by decide +kernel) grp19.2.2.2.2.2.2.2
  have b641 : edgeBlock 9 10211 0 7 := fromChild (p := 159421) (by decide +kernel) b640
  have b642 : edgeBlock 9 10211 1 6 := joinBlocks grp19.2.2.2.2.2.2.1 b641
  have b643 : edgeBlock 9 10211 2 4 := joinBlocks grp19.2.2.2.2.2.1 b642
  have b644 : edgeBlock 9 10211 3 0 := joinBlocks grp19.2.2.2.2.1 b643
  have b645 : edgeBlock 9 10211 3 8 := by decide +kernel
  have b646 : edgeBlock 9 10211 4 0 := joinBlocks b644 b645
  have b647 : edgeBlock 9 10211 4 16 := by decide +kernel
  have b648 : edgeBlock 9 10211 5 0 := joinBlocks b646 b647
  have b649 : edgeBlock 9 10211 5 32 := by decide +kernel
  have b650 : edgeBlock 9 10211 6 0 := joinBlocks b648 b649
  have b651 : edgeBlock 9 10211 6 64 := by decide +kernel
  have b652 : edgeBlock 9 10211 7 0 := joinBlocks b650 b651
  have b653 : edgeBlock 9 10211 7 128 := by decide +kernel
  have b654 : edgeBlock 9 10211 8 0 := joinBlocks b652 b653
  have b655 : edgeBlock 9 10211 8 256 := by decide +kernel
  have b656 : edgeBlock 9 10211 9 0 := joinBlocks b654 b655
  have b657 : edgeBlock 9 10211 9 512 := by decide +kernel
  have b658 : edgeBlock 9 10211 10 0 := joinBlocks b656 b657
  have b659 : passed 10 10211 := fromEdges (by decide +kernel) b658
  have b660 : edgeBlock 10 1163 0 3 := fromChild (p := 10211) (by decide +kernel) b659
  have b661 : edgeBlock 10 1163 1 2 := joinBlocks grp19.2.2.2.1 b660
  have b662 : edgeBlock 10 1163 2 0 := joinBlocks grp19.2.2.1 b661
  have b663 : edgeBlock 10 1163 2 4 := by decide +kernel
  have b664 : edgeBlock 10 1163 3 0 := joinBlocks b662 b663
  have b665 : edgeBlock 10 1163 1 8 := by decide +kernel
  have b666 : edgeBlock 9 25799 0 0 := by decide +kernel
  have b667 : edgeBlock 8 145933 4 0 := by decide +kernel
  have b668 : edgeBlock 8 145933 4 16 := by decide +kernel
  have b669 : edgeBlock 8 145933 5 0 := joinBlocks b667 b668
  have b670 : edgeBlock 8 145933 5 32 := by decide +kernel
  have b671 : edgeBlock 8 145933 6 0 := joinBlocks b669 b670
  exact ⟨b664, b665, b666, b671⟩

set_option maxHeartbeats 0 in
private theorem grp21 : edgeBlock 10 1163 4 0 ∧ edgeBlock 10 1163 1 16 := by
  have b672 : edgeBlock 8 145933 6 64 := by decide +kernel
  have b673 : edgeBlock 8 145933 7 0 := joinBlocks grp20.2.2.2 b672
  have b674 : edgeBlock 8 145933 7 128 := by decide +kernel
  have b675 : edgeBlock 8 145933 8 0 := joinBlocks b673 b674
  have b676 : passed 9 145933 := fromEdges (by decide +kernel) b675
  have b677 : edgeBlock 9 25799 0 1 := fromChild (p := 145933) (by decide +kernel) b676
  have b678 : edgeBlock 9 25799 1 0 := joinBlocks grp20.2.2.1 b677
  have b679 : edgeBlock 9 25799 1 2 := by decide +kernel
  have b680 : edgeBlock 9 25799 2 0 := joinBlocks b678 b679
  have b681 : edgeBlock 9 25799 2 4 := by decide +kernel
  have b682 : edgeBlock 9 25799 3 0 := joinBlocks b680 b681
  have b683 : edgeBlock 9 25799 3 8 := by decide +kernel
  have b684 : edgeBlock 9 25799 4 0 := joinBlocks b682 b683
  have b685 : edgeBlock 9 25799 4 16 := by decide +kernel
  have b686 : edgeBlock 9 25799 5 0 := joinBlocks b684 b685
  have b687 : edgeBlock 9 25799 5 32 := by decide +kernel
  have b688 : edgeBlock 9 25799 6 0 := joinBlocks b686 b687
  have b689 : edgeBlock 9 25799 6 64 := by decide +kernel
  have b690 : edgeBlock 9 25799 7 0 := joinBlocks b688 b689
  have b691 : edgeBlock 9 25799 7 128 := by decide +kernel
  have b692 : edgeBlock 9 25799 8 0 := joinBlocks b690 b691
  have b693 : edgeBlock 9 25799 8 256 := by decide +kernel
  have b694 : edgeBlock 9 25799 9 0 := joinBlocks b692 b693
  have b695 : passed 10 25799 := fromEdges (by decide +kernel) b694
  have b696 : edgeBlock 10 1163 0 10 := fromChild (p := 25799) (by decide +kernel) b695
  have b697 : edgeBlock 10 1163 0 11 := by decide +kernel
  have b698 : edgeBlock 10 1163 1 10 := joinBlocks b696 b697
  have b699 : edgeBlock 10 1163 2 8 := joinBlocks grp20.2.1 b698
  have b700 : edgeBlock 10 1163 2 12 := by decide +kernel
  have b701 : edgeBlock 10 1163 3 8 := joinBlocks b699 b700
  have b702 : edgeBlock 10 1163 4 0 := joinBlocks grp20.1 b701
  have b703 : edgeBlock 10 1163 1 16 := by decide +kernel
  exact ⟨b702, b703⟩

set_option maxHeartbeats 0 in
private theorem grp22 : edgeBlock 10 1163 7 0 ∧ edgeBlock 10 1163 7 128 := by
  have b704 : edgeBlock 10 1163 0 18 := by decide +kernel
  have b705 : edgeBlock 10 1163 0 19 := by decide +kernel
  have b706 : edgeBlock 10 1163 1 18 := joinBlocks b704 b705
  have b707 : edgeBlock 10 1163 2 16 := joinBlocks grp21.2 b706
  have b708 : edgeBlock 10 1163 0 20 := by decide +kernel
  have b709 : edgeBlock 9 41387 3 0 := by decide +kernel
  have b710 : edgeBlock 9 41387 3 8 := by decide +kernel
  have b711 : edgeBlock 9 41387 4 0 := joinBlocks b709 b710
  have b712 : edgeBlock 9 41387 4 16 := by decide +kernel
  have b713 : edgeBlock 9 41387 5 0 := joinBlocks b711 b712
  have b714 : edgeBlock 9 41387 5 32 := by decide +kernel
  have b715 : edgeBlock 9 41387 6 0 := joinBlocks b713 b714
  have b716 : edgeBlock 9 41387 6 64 := by decide +kernel
  have b717 : edgeBlock 9 41387 7 0 := joinBlocks b715 b716
  have b718 : edgeBlock 9 41387 7 128 := by decide +kernel
  have b719 : edgeBlock 9 41387 8 0 := joinBlocks b717 b718
  have b720 : passed 10 41387 := fromEdges (by decide +kernel) b719
  have b721 : edgeBlock 10 1163 0 21 := fromChild (p := 41387) (by decide +kernel) b720
  have b722 : edgeBlock 10 1163 1 20 := joinBlocks b708 b721
  have b723 : edgeBlock 10 1163 1 22 := by decide +kernel
  have b724 : edgeBlock 10 1163 2 20 := joinBlocks b722 b723
  have b725 : edgeBlock 10 1163 3 16 := joinBlocks b707 b724
  have b726 : edgeBlock 10 1163 3 24 := by decide +kernel
  have b727 : edgeBlock 10 1163 4 16 := joinBlocks b725 b726
  have b728 : edgeBlock 10 1163 5 0 := joinBlocks grp21.1 b727
  have b729 : edgeBlock 10 1163 4 32 := by decide +kernel
  have b730 : edgeBlock 10 1163 4 48 := by decide +kernel
  have b731 : edgeBlock 10 1163 5 32 := joinBlocks b729 b730
  have b732 : edgeBlock 10 1163 6 0 := joinBlocks b728 b731
  have b733 : edgeBlock 10 1163 6 64 := by decide +kernel
  have b734 : edgeBlock 10 1163 7 0 := joinBlocks b732 b733
  have b735 : edgeBlock 10 1163 7 128 := by decide +kernel
  exact ⟨b734, b735⟩

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 11 239 3 0 ∧ edgeBlock 11 239 1 8 ∧ edgeBlock 11 239 1 10 := by
  have b736 : edgeBlock 10 1163 8 0 := joinBlocks grp22.1 grp22.2
  have b737 : edgeBlock 10 1163 8 256 := by decide +kernel
  have b738 : edgeBlock 10 1163 9 0 := joinBlocks b736 b737
  have b739 : edgeBlock 10 1163 9 512 := by decide +kernel
  have b740 : edgeBlock 10 1163 10 0 := joinBlocks b738 b739
  have b741 : edgeBlock 10 1163 9 1024 := by decide +kernel
  have b742 : edgeBlock 10 1163 9 1536 := by decide +kernel
  have b743 : edgeBlock 10 1163 10 1024 := joinBlocks b741 b742
  have b744 : edgeBlock 10 1163 11 0 := joinBlocks b740 b743
  have b745 : passed 11 1163 := fromEdges (by decide +kernel) b744
  have b746 : edgeBlock 11 239 0 1 := fromChild (p := 1163) (by decide +kernel) b745
  have b747 : edgeBlock 11 239 1 0 := joinBlocks grp19.2.1 b746
  have b748 : edgeBlock 11 239 1 2 := by decide +kernel
  have b749 : edgeBlock 11 239 2 0 := joinBlocks b747 b748
  have b750 : edgeBlock 11 239 2 4 := by decide +kernel
  have b751 : edgeBlock 11 239 3 0 := joinBlocks b749 b750
  have b752 : edgeBlock 11 239 0 8 := by decide +kernel
  have b753 : edgeBlock 10 5077 4 0 := by decide +kernel
  have b754 : edgeBlock 10 5077 4 16 := by decide +kernel
  have b755 : edgeBlock 10 5077 5 0 := joinBlocks b753 b754
  have b756 : edgeBlock 10 5077 5 32 := by decide +kernel
  have b757 : edgeBlock 10 5077 6 0 := joinBlocks b755 b756
  have b758 : edgeBlock 10 5077 6 64 := by decide +kernel
  have b759 : edgeBlock 10 5077 7 0 := joinBlocks b757 b758
  have b760 : edgeBlock 10 5077 7 128 := by decide +kernel
  have b761 : edgeBlock 10 5077 8 0 := joinBlocks b759 b760
  have b762 : edgeBlock 10 5077 8 256 := by decide +kernel
  have b763 : edgeBlock 10 5077 9 0 := joinBlocks b761 b762
  have b764 : passed 11 5077 := fromEdges (by decide +kernel) b763
  have b765 : edgeBlock 11 239 0 9 := fromChild (p := 5077) (by decide +kernel) b764
  have b766 : edgeBlock 11 239 1 8 := joinBlocks b752 b765
  have b767 : edgeBlock 11 239 1 10 := by decide +kernel
  exact ⟨b751, b766, b767⟩

set_option maxHeartbeats 0 in
private theorem grp24 : edgeBlock 11 239 4 0 ∧ edgeBlock 11 239 2 16 ∧ edgeBlock 11 239 0 20 ∧ edgeBlock 10 8693 7 0 ∧ edgeBlock 10 8693 7 128 := by
  have b768 : edgeBlock 11 239 2 8 := joinBlocks grp23.2.1 grp23.2.2
  have b769 : edgeBlock 10 6427 8 0 := by decide +kernel
  have b770 : edgeBlock 10 6427 8 256 := by decide +kernel
  have b771 : edgeBlock 10 6427 9 0 := joinBlocks b769 b770
  have b772 : passed 11 6427 := fromEdges (by decide +kernel) b771
  have b773 : edgeBlock 11 239 0 12 := fromChild (p := 6427) (by decide +kernel) b772
  have b774 : edgeBlock 10 4583 4 0 := by decide +kernel
  have b775 : edgeBlock 10 4583 4 16 := by decide +kernel
  have b776 : edgeBlock 10 4583 5 0 := joinBlocks b774 b775
  have b777 : edgeBlock 10 4583 5 32 := by decide +kernel
  have b778 : edgeBlock 10 4583 6 0 := joinBlocks b776 b777
  have b779 : edgeBlock 10 4583 6 64 := by decide +kernel
  have b780 : edgeBlock 10 4583 7 0 := joinBlocks b778 b779
  have b781 : edgeBlock 10 4583 7 128 := by decide +kernel
  have b782 : edgeBlock 10 4583 8 0 := joinBlocks b780 b781
  have b783 : edgeBlock 10 4583 8 256 := by decide +kernel
  have b784 : edgeBlock 10 4583 9 0 := joinBlocks b782 b783
  have b785 : passed 11 4583 := fromEdges (by decide +kernel) b784
  have b786 : edgeBlock 11 239 0 13 := fromChild (p := 4583) (by decide +kernel) b785
  have b787 : edgeBlock 11 239 1 12 := joinBlocks b773 b786
  have b788 : edgeBlock 11 239 1 14 := by decide +kernel
  have b789 : edgeBlock 11 239 2 12 := joinBlocks b787 b788
  have b790 : edgeBlock 11 239 3 8 := joinBlocks b768 b789
  have b791 : edgeBlock 11 239 4 0 := joinBlocks grp23.1 b790
  have b792 : edgeBlock 11 239 2 16 := by decide +kernel
  have b793 : edgeBlock 11 239 0 20 := by decide +kernel
  have b794 : edgeBlock 10 8693 5 0 := by decide +kernel
  have b795 : edgeBlock 10 8693 5 32 := by decide +kernel
  have b796 : edgeBlock 10 8693 6 0 := joinBlocks b794 b795
  have b797 : edgeBlock 10 8693 6 64 := by decide +kernel
  have b798 : edgeBlock 10 8693 7 0 := joinBlocks b796 b797
  have b799 : edgeBlock 10 8693 7 128 := by decide +kernel
  exact ⟨b791, b792, b793, b798, b799⟩

set_option maxHeartbeats 0 in
private theorem grp25 : edgeBlock 11 239 12 0 := by
  have b800 : edgeBlock 10 8693 8 0 := joinBlocks grp24.2.2.2.1 grp24.2.2.2.2
  have b801 : passed 11 8693 := fromEdges (by decide +kernel) b800
  have b802 : edgeBlock 11 239 0 21 := fromChild (p := 8693) (by decide +kernel) b801
  have b803 : edgeBlock 11 239 1 20 := joinBlocks grp24.2.2.1 b802
  have b804 : edgeBlock 11 239 1 22 := by decide +kernel
  have b805 : edgeBlock 11 239 2 20 := joinBlocks b803 b804
  have b806 : edgeBlock 11 239 3 16 := joinBlocks grp24.2.1 b805
  have b807 : edgeBlock 11 239 3 24 := by decide +kernel
  have b808 : edgeBlock 11 239 4 16 := joinBlocks b806 b807
  have b809 : edgeBlock 11 239 5 0 := joinBlocks grp24.1 b808
  have b810 : edgeBlock 11 239 4 32 := by decide +kernel
  have b811 : edgeBlock 11 239 4 48 := by decide +kernel
  have b812 : edgeBlock 11 239 5 32 := joinBlocks b810 b811
  have b813 : edgeBlock 11 239 6 0 := joinBlocks b809 b812
  have b814 : edgeBlock 11 239 6 64 := by decide +kernel
  have b815 : edgeBlock 11 239 7 0 := joinBlocks b813 b814
  have b816 : edgeBlock 11 239 6 128 := by decide +kernel
  have b817 : edgeBlock 11 239 6 192 := by decide +kernel
  have b818 : edgeBlock 11 239 7 128 := joinBlocks b816 b817
  have b819 : edgeBlock 11 239 8 0 := joinBlocks b815 b818
  have b820 : edgeBlock 11 239 8 256 := by decide +kernel
  have b821 : edgeBlock 11 239 9 0 := joinBlocks b819 b820
  have b822 : edgeBlock 11 239 9 512 := by decide +kernel
  have b823 : edgeBlock 11 239 10 0 := joinBlocks b821 b822
  have b824 : edgeBlock 11 239 9 1024 := by decide +kernel
  have b825 : edgeBlock 11 239 9 1536 := by decide +kernel
  have b826 : edgeBlock 11 239 10 1024 := joinBlocks b824 b825
  have b827 : edgeBlock 11 239 11 0 := joinBlocks b823 b826
  have b828 : edgeBlock 11 239 10 2048 := by decide +kernel
  have b829 : edgeBlock 11 239 10 3072 := by decide +kernel
  have b830 : edgeBlock 11 239 11 2048 := joinBlocks b828 b829
  have b831 : edgeBlock 11 239 12 0 := joinBlocks b827 b830
  exact b831

set_option maxHeartbeats 0 in
private theorem grp26 : edgeBlock 12 19 1 4 ∧ edgeBlock 9 6659 0 0 ∧ edgeBlock 8 43117 7 0 := by
  have b832 : passed 12 239 := fromEdges (by decide +kernel) grp25
  have b833 : edgeBlock 12 19 0 4 := fromChild (p := 239) (by decide +kernel) b832
  have b834 : edgeBlock 12 19 0 5 := by decide +kernel
  have b835 : edgeBlock 12 19 1 4 := joinBlocks b833 b834
  have b836 : edgeBlock 9 6659 0 0 := by decide +kernel
  have b837 : edgeBlock 8 43117 1 0 := by decide +kernel
  have b838 : edgeBlock 8 43117 0 2 := by decide +kernel
  have b839 : edgeBlock 7 502247 4 0 := by decide +kernel
  have b840 : edgeBlock 7 502247 4 16 := by decide +kernel
  have b841 : edgeBlock 7 502247 5 0 := joinBlocks b839 b840
  have b842 : edgeBlock 7 502247 5 32 := by decide +kernel
  have b843 : edgeBlock 7 502247 6 0 := joinBlocks b841 b842
  have b844 : edgeBlock 7 502247 6 64 := by decide +kernel
  have b845 : edgeBlock 7 502247 7 0 := joinBlocks b843 b844
  have b846 : edgeBlock 7 502247 7 128 := by decide +kernel
  have b847 : edgeBlock 7 502247 8 0 := joinBlocks b845 b846
  have b848 : edgeBlock 7 502247 8 256 := by decide +kernel
  have b849 : edgeBlock 7 502247 9 0 := joinBlocks b847 b848
  have b850 : passed 8 502247 := fromEdges (by decide +kernel) b849
  have b851 : edgeBlock 8 43117 0 3 := fromChild (p := 502247) (by decide +kernel) b850
  have b852 : edgeBlock 8 43117 1 2 := joinBlocks b838 b851
  have b853 : edgeBlock 8 43117 2 0 := joinBlocks b837 b852
  have b854 : edgeBlock 8 43117 2 4 := by decide +kernel
  have b855 : edgeBlock 8 43117 3 0 := joinBlocks b853 b854
  have b856 : edgeBlock 8 43117 3 8 := by decide +kernel
  have b857 : edgeBlock 8 43117 4 0 := joinBlocks b855 b856
  have b858 : edgeBlock 8 43117 4 16 := by decide +kernel
  have b859 : edgeBlock 8 43117 5 0 := joinBlocks b857 b858
  have b860 : edgeBlock 8 43117 5 32 := by decide +kernel
  have b861 : edgeBlock 8 43117 6 0 := joinBlocks b859 b860
  have b862 : edgeBlock 8 43117 6 64 := by decide +kernel
  have b863 : edgeBlock 8 43117 7 0 := joinBlocks b861 b862
  exact ⟨b835, b836, b863⟩

set_option maxHeartbeats 0 in
private theorem grp27 : edgeBlock 9 6659 6 0 ∧ edgeBlock 9 6659 6 64 := by
  have b864 : edgeBlock 8 43117 7 128 := by decide +kernel
  have b865 : edgeBlock 8 43117 8 0 := joinBlocks grp26.2.2 b864
  have b866 : edgeBlock 8 43117 8 256 := by decide +kernel
  have b867 : edgeBlock 8 43117 9 0 := joinBlocks b865 b866
  have b868 : edgeBlock 8 43117 9 512 := by decide +kernel
  have b869 : edgeBlock 8 43117 10 0 := joinBlocks b867 b868
  have b870 : passed 9 43117 := fromEdges (by decide +kernel) b869
  have b871 : edgeBlock 9 6659 0 1 := fromChild (p := 43117) (by decide +kernel) b870
  have b872 : edgeBlock 9 6659 1 0 := joinBlocks grp26.2.1 b871
  have b873 : edgeBlock 9 6659 1 2 := by decide +kernel
  have b874 : edgeBlock 9 6659 2 0 := joinBlocks b872 b873
  have b875 : edgeBlock 9 6659 1 4 := by decide +kernel
  have b876 : edgeBlock 9 6659 0 6 := by decide +kernel
  have b877 : edgeBlock 8 80111 7 0 := by decide +kernel
  have b878 : edgeBlock 8 80111 7 128 := by decide +kernel
  have b879 : edgeBlock 8 80111 8 0 := joinBlocks b877 b878
  have b880 : edgeBlock 8 80111 8 256 := by decide +kernel
  have b881 : edgeBlock 8 80111 9 0 := joinBlocks b879 b880
  have b882 : passed 9 80111 := fromEdges (by decide +kernel) b881
  have b883 : edgeBlock 9 6659 0 7 := fromChild (p := 80111) (by decide +kernel) b882
  have b884 : edgeBlock 9 6659 1 6 := joinBlocks b876 b883
  have b885 : edgeBlock 9 6659 2 4 := joinBlocks b875 b884
  have b886 : edgeBlock 9 6659 3 0 := joinBlocks b874 b885
  have b887 : edgeBlock 9 6659 3 8 := by decide +kernel
  have b888 : edgeBlock 9 6659 4 0 := joinBlocks b886 b887
  have b889 : edgeBlock 9 6659 3 16 := by decide +kernel
  have b890 : edgeBlock 9 6659 3 24 := by decide +kernel
  have b891 : edgeBlock 9 6659 4 16 := joinBlocks b889 b890
  have b892 : edgeBlock 9 6659 5 0 := joinBlocks b888 b891
  have b893 : edgeBlock 9 6659 5 32 := by decide +kernel
  have b894 : edgeBlock 9 6659 6 0 := joinBlocks b892 b893
  have b895 : edgeBlock 9 6659 6 64 := by decide +kernel
  exact ⟨b894, b895⟩

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 10 1231 3 0 ∧ edgeBlock 10 1231 1 8 ∧ edgeBlock 9 30223 4 0 ∧ edgeBlock 9 30223 4 16 := by
  have b896 : edgeBlock 9 6659 7 0 := joinBlocks grp27.1 grp27.2
  have b897 : edgeBlock 9 6659 7 128 := by decide +kernel
  have b898 : edgeBlock 9 6659 8 0 := joinBlocks b896 b897
  have b899 : edgeBlock 9 6659 8 256 := by decide +kernel
  have b900 : edgeBlock 9 6659 9 0 := joinBlocks b898 b899
  have b901 : edgeBlock 9 6659 9 512 := by decide +kernel
  have b902 : edgeBlock 9 6659 10 0 := joinBlocks b900 b901
  have b903 : edgeBlock 9 6659 10 1024 := by decide +kernel
  have b904 : edgeBlock 9 6659 11 0 := joinBlocks b902 b903
  have b905 : passed 10 6659 := fromEdges (by decide +kernel) b904
  have b906 : edgeBlock 10 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b905
  have b907 : edgeBlock 10 1231 0 1 := by decide +kernel
  have b908 : edgeBlock 10 1231 1 0 := joinBlocks b906 b907
  have b909 : edgeBlock 10 1231 1 2 := by decide +kernel
  have b910 : edgeBlock 10 1231 2 0 := joinBlocks b908 b909
  have b911 : edgeBlock 10 1231 1 4 := by decide +kernel
  have b912 : edgeBlock 10 1231 0 6 := by decide +kernel
  have b913 : edgeBlock 9 23917 7 0 := by decide +kernel
  have b914 : edgeBlock 9 23917 7 128 := by decide +kernel
  have b915 : edgeBlock 9 23917 8 0 := joinBlocks b913 b914
  have b916 : edgeBlock 9 23917 8 256 := by decide +kernel
  have b917 : edgeBlock 9 23917 9 0 := joinBlocks b915 b916
  have b918 : passed 10 23917 := fromEdges (by decide +kernel) b917
  have b919 : edgeBlock 10 1231 0 7 := fromChild (p := 23917) (by decide +kernel) b918
  have b920 : edgeBlock 10 1231 1 6 := joinBlocks b912 b919
  have b921 : edgeBlock 10 1231 2 4 := joinBlocks b911 b920
  have b922 : edgeBlock 10 1231 3 0 := joinBlocks b910 b921
  have b923 : edgeBlock 10 1231 1 8 := by decide +kernel
  have b924 : edgeBlock 9 30223 3 0 := by decide +kernel
  have b925 : edgeBlock 9 30223 3 8 := by decide +kernel
  have b926 : edgeBlock 9 30223 4 0 := joinBlocks b924 b925
  have b927 : edgeBlock 9 30223 4 16 := by decide +kernel
  exact ⟨b922, b923, b926, b927⟩

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 10 1231 7 0 ∧ edgeBlock 10 1231 7 128 := by
  have b928 : edgeBlock 9 30223 5 0 := joinBlocks grp28.2.2.1 grp28.2.2.2
  have b929 : edgeBlock 9 30223 5 32 := by decide +kernel
  have b930 : edgeBlock 9 30223 6 0 := joinBlocks b928 b929
  have b931 : edgeBlock 9 30223 6 64 := by decide +kernel
  have b932 : edgeBlock 9 30223 7 0 := joinBlocks b930 b931
  have b933 : edgeBlock 9 30223 7 128 := by decide +kernel
  have b934 : edgeBlock 9 30223 8 0 := joinBlocks b932 b933
  have b935 : edgeBlock 9 30223 8 256 := by decide +kernel
  have b936 : edgeBlock 9 30223 9 0 := joinBlocks b934 b935
  have b937 : passed 10 30223 := fromEdges (by decide +kernel) b936
  have b938 : edgeBlock 10 1231 0 10 := fromChild (p := 30223) (by decide +kernel) b937
  have b939 : edgeBlock 10 1231 0 11 := by decide +kernel
  have b940 : edgeBlock 10 1231 1 10 := joinBlocks b938 b939
  have b941 : edgeBlock 10 1231 2 8 := joinBlocks grp28.2.1 b940
  have b942 : edgeBlock 10 1231 2 12 := by decide +kernel
  have b943 : edgeBlock 10 1231 3 8 := joinBlocks b941 b942
  have b944 : edgeBlock 10 1231 4 0 := joinBlocks grp28.1 b943
  have b945 : edgeBlock 10 1231 2 16 := by decide +kernel
  have b946 : edgeBlock 10 1231 2 20 := by decide +kernel
  have b947 : edgeBlock 10 1231 3 16 := joinBlocks b945 b946
  have b948 : edgeBlock 10 1231 3 24 := by decide +kernel
  have b949 : edgeBlock 10 1231 4 16 := joinBlocks b947 b948
  have b950 : edgeBlock 10 1231 5 0 := joinBlocks b944 b949
  have b951 : edgeBlock 10 1231 5 32 := by decide +kernel
  have b952 : edgeBlock 10 1231 6 0 := joinBlocks b950 b951
  have b953 : edgeBlock 10 1231 5 64 := by decide +kernel
  have b954 : edgeBlock 10 1231 5 96 := by decide +kernel
  have b955 : edgeBlock 10 1231 6 64 := joinBlocks b953 b954
  have b956 : edgeBlock 10 1231 7 0 := joinBlocks b952 b955
  have b957 : edgeBlock 10 1231 6 128 := by decide +kernel
  have b958 : edgeBlock 10 1231 6 192 := by decide +kernel
  have b959 : edgeBlock 10 1231 7 128 := joinBlocks b957 b958
  exact ⟨b956, b959⟩

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 11 389 2 0 ∧ edgeBlock 10 4217 0 0 ∧ passed 10 31079 := by
  have b960 : edgeBlock 10 1231 8 0 := joinBlocks grp29.1 grp29.2
  have b961 : edgeBlock 10 1231 8 256 := by decide +kernel
  have b962 : edgeBlock 10 1231 9 0 := joinBlocks b960 b961
  have b963 : edgeBlock 10 1231 9 512 := by decide +kernel
  have b964 : edgeBlock 10 1231 10 0 := joinBlocks b962 b963
  have b965 : edgeBlock 10 1231 9 1024 := by decide +kernel
  have b966 : edgeBlock 10 1231 9 1536 := by decide +kernel
  have b967 : edgeBlock 10 1231 10 1024 := joinBlocks b965 b966
  have b968 : edgeBlock 10 1231 11 0 := joinBlocks b964 b967
  have b969 : passed 11 1231 := fromEdges (by decide +kernel) b968
  have b970 : edgeBlock 11 389 0 0 := fromChild (p := 1231) (by decide +kernel) b969
  have b971 : edgeBlock 11 389 0 1 := by decide +kernel
  have b972 : edgeBlock 11 389 1 0 := joinBlocks b970 b971
  have b973 : edgeBlock 11 389 1 2 := by decide +kernel
  have b974 : edgeBlock 11 389 2 0 := joinBlocks b972 b973
  have b975 : edgeBlock 10 4217 0 0 := by decide +kernel
  have b976 : edgeBlock 9 31079 2 0 := by decide +kernel
  have b977 : edgeBlock 9 31079 2 4 := by decide +kernel
  have b978 : edgeBlock 9 31079 3 0 := joinBlocks b976 b977
  have b979 : edgeBlock 9 31079 3 8 := by decide +kernel
  have b980 : edgeBlock 9 31079 4 0 := joinBlocks b978 b979
  have b981 : edgeBlock 9 31079 4 16 := by decide +kernel
  have b982 : edgeBlock 9 31079 5 0 := joinBlocks b980 b981
  have b983 : edgeBlock 9 31079 5 32 := by decide +kernel
  have b984 : edgeBlock 9 31079 6 0 := joinBlocks b982 b983
  have b985 : edgeBlock 9 31079 6 64 := by decide +kernel
  have b986 : edgeBlock 9 31079 7 0 := joinBlocks b984 b985
  have b987 : edgeBlock 9 31079 7 128 := by decide +kernel
  have b988 : edgeBlock 9 31079 8 0 := joinBlocks b986 b987
  have b989 : edgeBlock 9 31079 8 256 := by decide +kernel
  have b990 : edgeBlock 9 31079 9 0 := joinBlocks b988 b989
  have b991 : passed 10 31079 := fromEdges (by decide +kernel) b990
  exact ⟨b974, b975, b991⟩

set_option maxHeartbeats 0 in
private theorem grp31 : edgeBlock 11 389 1 4 ∧ edgeBlock 11 389 0 6 ∧ edgeBlock 10 8039 0 0 ∧ edgeBlock 9 35803 7 0 ∧ edgeBlock 9 35803 7 128 := by
  have b992 : edgeBlock 10 4217 0 1 := fromChild (p := 31079) (by decide +kernel) grp30.2.2
  have b993 : edgeBlock 10 4217 1 0 := joinBlocks grp30.2.1 b992
  have b994 : edgeBlock 10 4217 1 2 := by decide +kernel
  have b995 : edgeBlock 10 4217 2 0 := joinBlocks b993 b994
  have b996 : edgeBlock 10 4217 2 4 := by decide +kernel
  have b997 : edgeBlock 10 4217 3 0 := joinBlocks b995 b996
  have b998 : edgeBlock 10 4217 3 8 := by decide +kernel
  have b999 : edgeBlock 10 4217 4 0 := joinBlocks b997 b998
  have b1000 : edgeBlock 10 4217 4 16 := by decide +kernel
  have b1001 : edgeBlock 10 4217 5 0 := joinBlocks b999 b1000
  have b1002 : edgeBlock 10 4217 5 32 := by decide +kernel
  have b1003 : edgeBlock 10 4217 6 0 := joinBlocks b1001 b1002
  have b1004 : edgeBlock 10 4217 6 64 := by decide +kernel
  have b1005 : edgeBlock 10 4217 7 0 := joinBlocks b1003 b1004
  have b1006 : edgeBlock 10 4217 7 128 := by decide +kernel
  have b1007 : edgeBlock 10 4217 8 0 := joinBlocks b1005 b1006
  have b1008 : edgeBlock 10 4217 8 256 := by decide +kernel
  have b1009 : edgeBlock 10 4217 9 0 := joinBlocks b1007 b1008
  have b1010 : passed 11 4217 := fromEdges (by decide +kernel) b1009
  have b1011 : edgeBlock 11 389 0 4 := fromChild (p := 4217) (by decide +kernel) b1010
  have b1012 : edgeBlock 11 389 0 5 := by decide +kernel
  have b1013 : edgeBlock 11 389 1 4 := joinBlocks b1011 b1012
  have b1014 : edgeBlock 11 389 0 6 := by decide +kernel
  have b1015 : edgeBlock 10 8039 0 0 := by decide +kernel
  have b1016 : edgeBlock 9 35803 4 0 := by decide +kernel
  have b1017 : edgeBlock 9 35803 4 16 := by decide +kernel
  have b1018 : edgeBlock 9 35803 5 0 := joinBlocks b1016 b1017
  have b1019 : edgeBlock 9 35803 5 32 := by decide +kernel
  have b1020 : edgeBlock 9 35803 6 0 := joinBlocks b1018 b1019
  have b1021 : edgeBlock 9 35803 6 64 := by decide +kernel
  have b1022 : edgeBlock 9 35803 7 0 := joinBlocks b1020 b1021
  have b1023 : edgeBlock 9 35803 7 128 := by decide +kernel
  exact ⟨b1013, b1014, b1015, b1022, b1023⟩

set_option maxHeartbeats 0 in
private theorem grp32 : edgeBlock 11 389 4 0 ∧ edgeBlock 11 389 4 16 := by
  have b1024 : edgeBlock 9 35803 8 0 := joinBlocks grp31.2.2.2.1 grp31.2.2.2.2
  have b1025 : passed 10 35803 := fromEdges (by decide +kernel) b1024
  have b1026 : edgeBlock 10 8039 0 1 := fromChild (p := 35803) (by decide +kernel) b1025
  have b1027 : edgeBlock 10 8039 1 0 := joinBlocks grp31.2.2.1 b1026
  have b1028 : edgeBlock 10 8039 1 2 := by decide +kernel
  have b1029 : edgeBlock 10 8039 2 0 := joinBlocks b1027 b1028
  have b1030 : edgeBlock 10 8039 2 4 := by decide +kernel
  have b1031 : edgeBlock 10 8039 3 0 := joinBlocks b1029 b1030
  have b1032 : edgeBlock 10 8039 3 8 := by decide +kernel
  have b1033 : edgeBlock 10 8039 4 0 := joinBlocks b1031 b1032
  have b1034 : edgeBlock 10 8039 4 16 := by decide +kernel
  have b1035 : edgeBlock 10 8039 5 0 := joinBlocks b1033 b1034
  have b1036 : edgeBlock 10 8039 5 32 := by decide +kernel
  have b1037 : edgeBlock 10 8039 6 0 := joinBlocks b1035 b1036
  have b1038 : edgeBlock 10 8039 6 64 := by decide +kernel
  have b1039 : edgeBlock 10 8039 7 0 := joinBlocks b1037 b1038
  have b1040 : edgeBlock 10 8039 7 128 := by decide +kernel
  have b1041 : edgeBlock 10 8039 8 0 := joinBlocks b1039 b1040
  have b1042 : edgeBlock 10 8039 8 256 := by decide +kernel
  have b1043 : edgeBlock 10 8039 9 0 := joinBlocks b1041 b1042
  have b1044 : passed 11 8039 := fromEdges (by decide +kernel) b1043
  have b1045 : edgeBlock 11 389 0 7 := fromChild (p := 8039) (by decide +kernel) b1044
  have b1046 : edgeBlock 11 389 1 6 := joinBlocks grp31.2.1 b1045
  have b1047 : edgeBlock 11 389 2 4 := joinBlocks grp31.1 b1046
  have b1048 : edgeBlock 11 389 3 0 := joinBlocks grp30.1 b1047
  have b1049 : edgeBlock 11 389 3 8 := by decide +kernel
  have b1050 : edgeBlock 11 389 4 0 := joinBlocks b1048 b1049
  have b1051 : edgeBlock 11 389 3 16 := by decide +kernel
  have b1052 : edgeBlock 11 389 2 24 := by decide +kernel
  have b1053 : edgeBlock 11 389 2 28 := by decide +kernel
  have b1054 : edgeBlock 11 389 3 24 := joinBlocks b1052 b1053
  have b1055 : edgeBlock 11 389 4 16 := joinBlocks b1051 b1054
  exact ⟨b1050, b1055⟩

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 12 19 3 0 ∧ edgeBlock 12 19 0 8 ∧ edgeBlock 11 347 0 0 ∧ edgeBlock 9 11383 0 0 ∧ edgeBlock 8 67033 1 0 ∧ edgeBlock 8 67033 1 2 := by
  have b1056 : edgeBlock 11 389 5 0 := joinBlocks grp32.1 grp32.2
  have b1057 : edgeBlock 11 389 5 32 := by decide +kernel
  have b1058 : edgeBlock 11 389 6 0 := joinBlocks b1056 b1057
  have b1059 : edgeBlock 11 389 6 64 := by decide +kernel
  have b1060 : edgeBlock 11 389 7 0 := joinBlocks b1058 b1059
  have b1061 : edgeBlock 11 389 7 128 := by decide +kernel
  have b1062 : edgeBlock 11 389 8 0 := joinBlocks b1060 b1061
  have b1063 : edgeBlock 11 389 8 256 := by decide +kernel
  have b1064 : edgeBlock 11 389 9 0 := joinBlocks b1062 b1063
  have b1065 : edgeBlock 11 389 9 512 := by decide +kernel
  have b1066 : edgeBlock 11 389 10 0 := joinBlocks b1064 b1065
  have b1067 : edgeBlock 11 389 10 1024 := by decide +kernel
  have b1068 : edgeBlock 11 389 11 0 := joinBlocks b1066 b1067
  have b1069 : passed 12 389 := fromEdges (by decide +kernel) b1068
  have b1070 : edgeBlock 12 19 0 6 := fromChild (p := 389) (by decide +kernel) b1069
  have b1071 : edgeBlock 12 19 0 7 := by decide +kernel
  have b1072 : edgeBlock 12 19 1 6 := joinBlocks b1070 b1071
  have b1073 : edgeBlock 12 19 2 4 := joinBlocks grp26.1 b1072
  have b1074 : edgeBlock 12 19 3 0 := joinBlocks grp19.1 b1073
  have b1075 : edgeBlock 12 19 0 8 := by decide +kernel
  have b1076 : edgeBlock 11 347 0 0 := by decide +kernel
  have b1077 : edgeBlock 9 11383 0 0 := by decide +kernel
  have b1078 : edgeBlock 7 386501 7 0 := by decide +kernel
  have b1079 : edgeBlock 7 386501 7 128 := by decide +kernel
  have b1080 : edgeBlock 7 386501 8 0 := joinBlocks b1078 b1079
  have b1081 : edgeBlock 7 386501 8 256 := by decide +kernel
  have b1082 : edgeBlock 7 386501 9 0 := joinBlocks b1080 b1081
  have b1083 : passed 8 386501 := fromEdges (by decide +kernel) b1082
  have b1084 : edgeBlock 8 67033 0 0 := fromChild (p := 386501) (by decide +kernel) b1083
  have b1085 : edgeBlock 8 67033 0 1 := by decide +kernel
  have b1086 : edgeBlock 8 67033 1 0 := joinBlocks b1084 b1085
  have b1087 : edgeBlock 8 67033 1 2 := by decide +kernel
  exact ⟨b1074, b1075, b1076, b1077, b1086, b1087⟩

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 9 11383 8 0 := by
  have b1088 : edgeBlock 8 67033 2 0 := joinBlocks grp33.2.2.2.2.1 grp33.2.2.2.2.2
  have b1089 : edgeBlock 8 67033 2 4 := by decide +kernel
  have b1090 : edgeBlock 8 67033 3 0 := joinBlocks b1088 b1089
  have b1091 : edgeBlock 8 67033 3 8 := by decide +kernel
  have b1092 : edgeBlock 8 67033 4 0 := joinBlocks b1090 b1091
  have b1093 : edgeBlock 8 67033 4 16 := by decide +kernel
  have b1094 : edgeBlock 8 67033 5 0 := joinBlocks b1092 b1093
  have b1095 : edgeBlock 8 67033 5 32 := by decide +kernel
  have b1096 : edgeBlock 8 67033 6 0 := joinBlocks b1094 b1095
  have b1097 : edgeBlock 8 67033 6 64 := by decide +kernel
  have b1098 : edgeBlock 8 67033 7 0 := joinBlocks b1096 b1097
  have b1099 : edgeBlock 8 67033 7 128 := by decide +kernel
  have b1100 : edgeBlock 8 67033 8 0 := joinBlocks b1098 b1099
  have b1101 : edgeBlock 8 67033 8 256 := by decide +kernel
  have b1102 : edgeBlock 8 67033 9 0 := joinBlocks b1100 b1101
  have b1103 : passed 9 67033 := fromEdges (by decide +kernel) b1102
  have b1104 : edgeBlock 9 11383 0 1 := fromChild (p := 67033) (by decide +kernel) b1103
  have b1105 : edgeBlock 9 11383 1 0 := joinBlocks grp33.2.2.2.1 b1104
  have b1106 : edgeBlock 9 11383 1 2 := by decide +kernel
  have b1107 : edgeBlock 9 11383 2 0 := joinBlocks b1105 b1106
  have b1108 : edgeBlock 9 11383 2 4 := by decide +kernel
  have b1109 : edgeBlock 9 11383 3 0 := joinBlocks b1107 b1108
  have b1110 : edgeBlock 9 11383 3 8 := by decide +kernel
  have b1111 : edgeBlock 9 11383 4 0 := joinBlocks b1109 b1110
  have b1112 : edgeBlock 9 11383 4 16 := by decide +kernel
  have b1113 : edgeBlock 9 11383 5 0 := joinBlocks b1111 b1112
  have b1114 : edgeBlock 9 11383 5 32 := by decide +kernel
  have b1115 : edgeBlock 9 11383 6 0 := joinBlocks b1113 b1114
  have b1116 : edgeBlock 9 11383 6 64 := by decide +kernel
  have b1117 : edgeBlock 9 11383 7 0 := joinBlocks b1115 b1116
  have b1118 : edgeBlock 9 11383 7 128 := by decide +kernel
  have b1119 : edgeBlock 9 11383 8 0 := joinBlocks b1117 b1118
  exact b1119

set_option maxHeartbeats 0 in
private theorem grp35 : edgeBlock 10 3049 3 0 := by
  have b1120 : edgeBlock 9 11383 8 256 := by decide +kernel
  have b1121 : edgeBlock 9 11383 9 0 := joinBlocks grp34 b1120
  have b1122 : edgeBlock 9 11383 9 512 := by decide +kernel
  have b1123 : edgeBlock 9 11383 10 0 := joinBlocks b1121 b1122
  have b1124 : passed 10 11383 := fromEdges (by decide +kernel) b1123
  have b1125 : edgeBlock 10 3049 0 0 := fromChild (p := 11383) (by decide +kernel) b1124
  have b1126 : edgeBlock 10 3049 0 1 := by decide +kernel
  have b1127 : edgeBlock 10 3049 1 0 := joinBlocks b1125 b1126
  have b1128 : edgeBlock 10 3049 1 2 := by decide +kernel
  have b1129 : edgeBlock 10 3049 2 0 := joinBlocks b1127 b1128
  have b1130 : edgeBlock 10 3049 1 4 := by decide +kernel
  have b1131 : edgeBlock 9 40531 1 0 := by decide +kernel
  have b1132 : edgeBlock 9 40531 1 2 := by decide +kernel
  have b1133 : edgeBlock 9 40531 2 0 := joinBlocks b1131 b1132
  have b1134 : edgeBlock 9 40531 2 4 := by decide +kernel
  have b1135 : edgeBlock 9 40531 3 0 := joinBlocks b1133 b1134
  have b1136 : edgeBlock 9 40531 3 8 := by decide +kernel
  have b1137 : edgeBlock 9 40531 4 0 := joinBlocks b1135 b1136
  have b1138 : edgeBlock 9 40531 4 16 := by decide +kernel
  have b1139 : edgeBlock 9 40531 5 0 := joinBlocks b1137 b1138
  have b1140 : edgeBlock 9 40531 5 32 := by decide +kernel
  have b1141 : edgeBlock 9 40531 6 0 := joinBlocks b1139 b1140
  have b1142 : edgeBlock 9 40531 6 64 := by decide +kernel
  have b1143 : edgeBlock 9 40531 7 0 := joinBlocks b1141 b1142
  have b1144 : edgeBlock 9 40531 7 128 := by decide +kernel
  have b1145 : edgeBlock 9 40531 8 0 := joinBlocks b1143 b1144
  have b1146 : passed 10 40531 := fromEdges (by decide +kernel) b1145
  have b1147 : edgeBlock 10 3049 0 6 := fromChild (p := 40531) (by decide +kernel) b1146
  have b1148 : edgeBlock 10 3049 0 7 := by decide +kernel
  have b1149 : edgeBlock 10 3049 1 6 := joinBlocks b1147 b1148
  have b1150 : edgeBlock 10 3049 2 4 := joinBlocks b1130 b1149
  have b1151 : edgeBlock 10 3049 3 0 := joinBlocks b1129 b1150
  exact b1151

set_option maxHeartbeats 0 in
private theorem grp36 : edgeBlock 11 347 1 0 ∧ edgeBlock 11 347 0 2 ∧ edgeBlock 10 2423 1 0 ∧ edgeBlock 10 2423 0 2 ∧ edgeBlock 9 23563 7 0 ∧ edgeBlock 9 23563 7 128 := by
  have b1152 : edgeBlock 10 3049 3 8 := by decide +kernel
  have b1153 : edgeBlock 10 3049 4 0 := joinBlocks grp35 b1152
  have b1154 : edgeBlock 10 3049 4 16 := by decide +kernel
  have b1155 : edgeBlock 10 3049 5 0 := joinBlocks b1153 b1154
  have b1156 : edgeBlock 10 3049 5 32 := by decide +kernel
  have b1157 : edgeBlock 10 3049 6 0 := joinBlocks b1155 b1156
  have b1158 : edgeBlock 10 3049 6 64 := by decide +kernel
  have b1159 : edgeBlock 10 3049 7 0 := joinBlocks b1157 b1158
  have b1160 : edgeBlock 10 3049 7 128 := by decide +kernel
  have b1161 : edgeBlock 10 3049 8 0 := joinBlocks b1159 b1160
  have b1162 : edgeBlock 10 3049 8 256 := by decide +kernel
  have b1163 : edgeBlock 10 3049 9 0 := joinBlocks b1161 b1162
  have b1164 : edgeBlock 10 3049 9 512 := by decide +kernel
  have b1165 : edgeBlock 10 3049 10 0 := joinBlocks b1163 b1164
  have b1166 : passed 11 3049 := fromEdges (by decide +kernel) b1165
  have b1167 : edgeBlock 11 347 0 1 := fromChild (p := 3049) (by decide +kernel) b1166
  have b1168 : edgeBlock 11 347 1 0 := joinBlocks grp33.2.2.1 b1167
  have b1169 : edgeBlock 11 347 0 2 := by decide +kernel
  have b1170 : edgeBlock 10 2423 0 0 := by decide +kernel
  have b1171 : edgeBlock 9 16673 6 0 := by decide +kernel
  have b1172 : edgeBlock 9 16673 6 64 := by decide +kernel
  have b1173 : edgeBlock 9 16673 7 0 := joinBlocks b1171 b1172
  have b1174 : edgeBlock 9 16673 7 128 := by decide +kernel
  have b1175 : edgeBlock 9 16673 8 0 := joinBlocks b1173 b1174
  have b1176 : edgeBlock 9 16673 8 256 := by decide +kernel
  have b1177 : edgeBlock 9 16673 9 0 := joinBlocks b1175 b1176
  have b1178 : passed 10 16673 := fromEdges (by decide +kernel) b1177
  have b1179 : edgeBlock 10 2423 0 1 := fromChild (p := 16673) (by decide +kernel) b1178
  have b1180 : edgeBlock 10 2423 1 0 := joinBlocks b1170 b1179
  have b1181 : edgeBlock 10 2423 0 2 := by decide +kernel
  have b1182 : edgeBlock 9 23563 7 0 := by decide +kernel
  have b1183 : edgeBlock 9 23563 7 128 := by decide +kernel
  exact ⟨b1168, b1169, b1180, b1181, b1182, b1183⟩

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 11 347 2 0 ∧ edgeBlock 11 347 1 4 := by
  have b1184 : edgeBlock 9 23563 8 0 := joinBlocks grp36.2.2.2.2.1 grp36.2.2.2.2.2
  have b1185 : edgeBlock 9 23563 8 256 := by decide +kernel
  have b1186 : edgeBlock 9 23563 9 0 := joinBlocks b1184 b1185
  have b1187 : passed 10 23563 := fromEdges (by decide +kernel) b1186
  have b1188 : edgeBlock 10 2423 0 3 := fromChild (p := 23563) (by decide +kernel) b1187
  have b1189 : edgeBlock 10 2423 1 2 := joinBlocks grp36.2.2.2.1 b1188
  have b1190 : edgeBlock 10 2423 2 0 := joinBlocks grp36.2.2.1 b1189
  have b1191 : edgeBlock 10 2423 2 4 := by decide +kernel
  have b1192 : edgeBlock 10 2423 3 0 := joinBlocks b1190 b1191
  have b1193 : edgeBlock 10 2423 1 8 := by decide +kernel
  have b1194 : edgeBlock 10 2423 1 10 := by decide +kernel
  have b1195 : edgeBlock 10 2423 2 8 := joinBlocks b1193 b1194
  have b1196 : edgeBlock 10 2423 2 12 := by decide +kernel
  have b1197 : edgeBlock 10 2423 3 8 := joinBlocks b1195 b1196
  have b1198 : edgeBlock 10 2423 4 0 := joinBlocks b1192 b1197
  have b1199 : edgeBlock 10 2423 4 16 := by decide +kernel
  have b1200 : edgeBlock 10 2423 5 0 := joinBlocks b1198 b1199
  have b1201 : edgeBlock 10 2423 5 32 := by decide +kernel
  have b1202 : edgeBlock 10 2423 6 0 := joinBlocks b1200 b1201
  have b1203 : edgeBlock 10 2423 6 64 := by decide +kernel
  have b1204 : edgeBlock 10 2423 7 0 := joinBlocks b1202 b1203
  have b1205 : edgeBlock 10 2423 7 128 := by decide +kernel
  have b1206 : edgeBlock 10 2423 8 0 := joinBlocks b1204 b1205
  have b1207 : edgeBlock 10 2423 8 256 := by decide +kernel
  have b1208 : edgeBlock 10 2423 9 0 := joinBlocks b1206 b1207
  have b1209 : edgeBlock 10 2423 9 512 := by decide +kernel
  have b1210 : edgeBlock 10 2423 10 0 := joinBlocks b1208 b1209
  have b1211 : passed 11 2423 := fromEdges (by decide +kernel) b1210
  have b1212 : edgeBlock 11 347 0 3 := fromChild (p := 2423) (by decide +kernel) b1211
  have b1213 : edgeBlock 11 347 1 2 := joinBlocks grp36.2.1 b1212
  have b1214 : edgeBlock 11 347 2 0 := joinBlocks grp36.1 b1213
  have b1215 : edgeBlock 11 347 1 4 := by decide +kernel
  exact ⟨b1214, b1215⟩

set_option maxHeartbeats 0 in
private theorem grp38 : edgeBlock 11 347 6 0 ∧ edgeBlock 11 347 6 64 := by
  have b1216 : edgeBlock 11 347 0 6 := by decide +kernel
  have b1217 : edgeBlock 10 4211 2 0 := by decide +kernel
  have b1218 : edgeBlock 10 4211 2 4 := by decide +kernel
  have b1219 : edgeBlock 10 4211 3 0 := joinBlocks b1217 b1218
  have b1220 : edgeBlock 10 4211 3 8 := by decide +kernel
  have b1221 : edgeBlock 10 4211 4 0 := joinBlocks b1219 b1220
  have b1222 : edgeBlock 10 4211 4 16 := by decide +kernel
  have b1223 : edgeBlock 10 4211 5 0 := joinBlocks b1221 b1222
  have b1224 : edgeBlock 10 4211 5 32 := by decide +kernel
  have b1225 : edgeBlock 10 4211 6 0 := joinBlocks b1223 b1224
  have b1226 : edgeBlock 10 4211 6 64 := by decide +kernel
  have b1227 : edgeBlock 10 4211 7 0 := joinBlocks b1225 b1226
  have b1228 : edgeBlock 10 4211 7 128 := by decide +kernel
  have b1229 : edgeBlock 10 4211 8 0 := joinBlocks b1227 b1228
  have b1230 : edgeBlock 10 4211 8 256 := by decide +kernel
  have b1231 : edgeBlock 10 4211 9 0 := joinBlocks b1229 b1230
  have b1232 : passed 11 4211 := fromEdges (by decide +kernel) b1231
  have b1233 : edgeBlock 11 347 0 7 := fromChild (p := 4211) (by decide +kernel) b1232
  have b1234 : edgeBlock 11 347 1 6 := joinBlocks b1216 b1233
  have b1235 : edgeBlock 11 347 2 4 := joinBlocks grp37.2 b1234
  have b1236 : edgeBlock 11 347 3 0 := joinBlocks grp37.1 b1235
  have b1237 : edgeBlock 11 347 3 8 := by decide +kernel
  have b1238 : edgeBlock 11 347 4 0 := joinBlocks b1236 b1237
  have b1239 : edgeBlock 11 347 3 16 := by decide +kernel
  have b1240 : edgeBlock 11 347 3 24 := by decide +kernel
  have b1241 : edgeBlock 11 347 4 16 := joinBlocks b1239 b1240
  have b1242 : edgeBlock 11 347 5 0 := joinBlocks b1238 b1241
  have b1243 : edgeBlock 11 347 5 32 := by decide +kernel
  have b1244 : edgeBlock 11 347 6 0 := joinBlocks b1242 b1243
  have b1245 : edgeBlock 11 347 5 64 := by decide +kernel
  have b1246 : edgeBlock 11 347 5 96 := by decide +kernel
  have b1247 : edgeBlock 11 347 6 64 := joinBlocks b1245 b1246
  exact ⟨b1244, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp39 : passed 12 347 ∧ edgeBlock 12 19 1 8 ∧ edgeBlock 11 439 4 0 ∧ edgeBlock 11 439 4 16 := by
  have b1248 : edgeBlock 11 347 7 0 := joinBlocks grp38.1 grp38.2
  have b1249 : edgeBlock 11 347 7 128 := by decide +kernel
  have b1250 : edgeBlock 11 347 8 0 := joinBlocks b1248 b1249
  have b1251 : edgeBlock 11 347 8 256 := by decide +kernel
  have b1252 : edgeBlock 11 347 9 0 := joinBlocks b1250 b1251
  have b1253 : edgeBlock 11 347 9 512 := by decide +kernel
  have b1254 : edgeBlock 11 347 10 0 := joinBlocks b1252 b1253
  have b1255 : edgeBlock 11 347 10 1024 := by decide +kernel
  have b1256 : edgeBlock 11 347 11 0 := joinBlocks b1254 b1255
  have b1257 : passed 12 347 := fromEdges (by decide +kernel) b1256
  have b1258 : edgeBlock 12 19 0 9 := fromChild (p := 347) (by decide +kernel) b1257
  have b1259 : edgeBlock 12 19 1 8 := joinBlocks grp33.2.1 b1258
  have b1260 : edgeBlock 10 3217 6 0 := by decide +kernel
  have b1261 : edgeBlock 10 3217 6 64 := by decide +kernel
  have b1262 : edgeBlock 10 3217 7 0 := joinBlocks b1260 b1261
  have b1263 : edgeBlock 10 3217 7 128 := by decide +kernel
  have b1264 : edgeBlock 10 3217 8 0 := joinBlocks b1262 b1263
  have b1265 : edgeBlock 10 3217 8 256 := by decide +kernel
  have b1266 : edgeBlock 10 3217 9 0 := joinBlocks b1264 b1265
  have b1267 : edgeBlock 10 3217 9 512 := by decide +kernel
  have b1268 : edgeBlock 10 3217 10 0 := joinBlocks b1266 b1267
  have b1269 : passed 11 3217 := fromEdges (by decide +kernel) b1268
  have b1270 : edgeBlock 11 439 0 0 := fromChild (p := 3217) (by decide +kernel) b1269
  have b1271 : edgeBlock 11 439 0 1 := by decide +kernel
  have b1272 : edgeBlock 11 439 1 0 := joinBlocks b1270 b1271
  have b1273 : edgeBlock 11 439 1 2 := by decide +kernel
  have b1274 : edgeBlock 11 439 2 0 := joinBlocks b1272 b1273
  have b1275 : edgeBlock 11 439 2 4 := by decide +kernel
  have b1276 : edgeBlock 11 439 3 0 := joinBlocks b1274 b1275
  have b1277 : edgeBlock 11 439 3 8 := by decide +kernel
  have b1278 : edgeBlock 11 439 4 0 := joinBlocks b1276 b1277
  have b1279 : edgeBlock 11 439 4 16 := by decide +kernel
  exact ⟨b1257, b1259, b1278, b1279⟩

set_option maxHeartbeats 0 in
private theorem grp40 : edgeBlock 12 19 2 8 ∧ edgeBlock 12 19 1 12 ∧ edgeBlock 12 19 0 14 ∧ passed 10 9187 := by
  have b1280 : edgeBlock 11 439 5 0 := joinBlocks grp39.2.2.1 grp39.2.2.2
  have b1281 : edgeBlock 11 439 5 32 := by decide +kernel
  have b1282 : edgeBlock 11 439 6 0 := joinBlocks b1280 b1281
  have b1283 : edgeBlock 11 439 6 64 := by decide +kernel
  have b1284 : edgeBlock 11 439 7 0 := joinBlocks b1282 b1283
  have b1285 : edgeBlock 11 439 7 128 := by decide +kernel
  have b1286 : edgeBlock 11 439 8 0 := joinBlocks b1284 b1285
  have b1287 : edgeBlock 11 439 8 256 := by decide +kernel
  have b1288 : edgeBlock 11 439 9 0 := joinBlocks b1286 b1287
  have b1289 : edgeBlock 11 439 9 512 := by decide +kernel
  have b1290 : edgeBlock 11 439 10 0 := joinBlocks b1288 b1289
  have b1291 : edgeBlock 11 439 10 1024 := by decide +kernel
  have b1292 : edgeBlock 11 439 11 0 := joinBlocks b1290 b1291
  have b1293 : passed 12 439 := fromEdges (by decide +kernel) b1292
  have b1294 : edgeBlock 12 19 0 10 := fromChild (p := 439) (by decide +kernel) b1293
  have b1295 : edgeBlock 12 19 0 11 := by decide +kernel
  have b1296 : edgeBlock 12 19 1 10 := joinBlocks b1294 b1295
  have b1297 : edgeBlock 12 19 2 8 := joinBlocks grp39.2.1 b1296
  have b1298 : edgeBlock 12 19 1 12 := by decide +kernel
  have b1299 : edgeBlock 12 19 0 14 := by decide +kernel
  have b1300 : edgeBlock 9 9187 5 0 := by decide +kernel
  have b1301 : edgeBlock 9 9187 5 32 := by decide +kernel
  have b1302 : edgeBlock 9 9187 6 0 := joinBlocks b1300 b1301
  have b1303 : edgeBlock 9 9187 6 64 := by decide +kernel
  have b1304 : edgeBlock 9 9187 7 0 := joinBlocks b1302 b1303
  have b1305 : edgeBlock 9 9187 7 128 := by decide +kernel
  have b1306 : edgeBlock 9 9187 8 0 := joinBlocks b1304 b1305
  have b1307 : edgeBlock 9 9187 8 256 := by decide +kernel
  have b1308 : edgeBlock 9 9187 9 0 := joinBlocks b1306 b1307
  have b1309 : edgeBlock 9 9187 9 512 := by decide +kernel
  have b1310 : edgeBlock 9 9187 10 0 := joinBlocks b1308 b1309
  have b1311 : passed 10 9187 := fromEdges (by decide +kernel) b1310
  exact ⟨b1297, b1298, b1299, b1311⟩

set_option maxHeartbeats 0 in
private theorem grp41 : edgeBlock 11 613 1 0 ∧ edgeBlock 11 613 0 2 ∧ edgeBlock 10 7499 8 0 ∧ edgeBlock 10 7499 8 256 := by
  have b1312 : edgeBlock 10 2557 0 0 := fromChild (p := 9187) (by decide +kernel) grp40.2.2.2
  have b1313 : edgeBlock 10 2557 0 1 := by decide +kernel
  have b1314 : edgeBlock 10 2557 1 0 := joinBlocks b1312 b1313
  have b1315 : edgeBlock 10 2557 1 2 := by decide +kernel
  have b1316 : edgeBlock 10 2557 2 0 := joinBlocks b1314 b1315
  have b1317 : edgeBlock 10 2557 2 4 := by decide +kernel
  have b1318 : edgeBlock 10 2557 3 0 := joinBlocks b1316 b1317
  have b1319 : edgeBlock 10 2557 3 8 := by decide +kernel
  have b1320 : edgeBlock 10 2557 4 0 := joinBlocks b1318 b1319
  have b1321 : edgeBlock 10 2557 4 16 := by decide +kernel
  have b1322 : edgeBlock 10 2557 5 0 := joinBlocks b1320 b1321
  have b1323 : edgeBlock 10 2557 5 32 := by decide +kernel
  have b1324 : edgeBlock 10 2557 6 0 := joinBlocks b1322 b1323
  have b1325 : edgeBlock 10 2557 6 64 := by decide +kernel
  have b1326 : edgeBlock 10 2557 7 0 := joinBlocks b1324 b1325
  have b1327 : edgeBlock 10 2557 7 128 := by decide +kernel
  have b1328 : edgeBlock 10 2557 8 0 := joinBlocks b1326 b1327
  have b1329 : edgeBlock 10 2557 8 256 := by decide +kernel
  have b1330 : edgeBlock 10 2557 9 0 := joinBlocks b1328 b1329
  have b1331 : edgeBlock 10 2557 9 512 := by decide +kernel
  have b1332 : edgeBlock 10 2557 10 0 := joinBlocks b1330 b1331
  have b1333 : passed 11 2557 := fromEdges (by decide +kernel) b1332
  have b1334 : edgeBlock 11 613 0 0 := fromChild (p := 2557) (by decide +kernel) b1333
  have b1335 : edgeBlock 11 613 0 1 := by decide +kernel
  have b1336 : edgeBlock 11 613 1 0 := joinBlocks b1334 b1335
  have b1337 : edgeBlock 11 613 0 2 := by decide +kernel
  have b1338 : edgeBlock 10 7499 6 0 := by decide +kernel
  have b1339 : edgeBlock 10 7499 6 64 := by decide +kernel
  have b1340 : edgeBlock 10 7499 7 0 := joinBlocks b1338 b1339
  have b1341 : edgeBlock 10 7499 7 128 := by decide +kernel
  have b1342 : edgeBlock 10 7499 8 0 := joinBlocks b1340 b1341
  have b1343 : edgeBlock 10 7499 8 256 := by decide +kernel
  exact ⟨b1336, b1337, b1342, b1343⟩

set_option maxHeartbeats 0 in
private theorem grp42 : edgeBlock 12 19 4 0 ∧ edgeBlock 10 4729 4 0 := by
  have b1344 : edgeBlock 10 7499 9 0 := joinBlocks grp41.2.2.1 grp41.2.2.2
  have b1345 : passed 11 7499 := fromEdges (by decide +kernel) b1344
  have b1346 : edgeBlock 11 613 0 3 := fromChild (p := 7499) (by decide +kernel) b1345
  have b1347 : edgeBlock 11 613 1 2 := joinBlocks grp41.2.1 b1346
  have b1348 : edgeBlock 11 613 2 0 := joinBlocks grp41.1 b1347
  have b1349 : edgeBlock 11 613 2 4 := by decide +kernel
  have b1350 : edgeBlock 11 613 3 0 := joinBlocks b1348 b1349
  have b1351 : edgeBlock 11 613 3 8 := by decide +kernel
  have b1352 : edgeBlock 11 613 4 0 := joinBlocks b1350 b1351
  have b1353 : edgeBlock 11 613 3 16 := by decide +kernel
  have b1354 : edgeBlock 11 613 3 24 := by decide +kernel
  have b1355 : edgeBlock 11 613 4 16 := joinBlocks b1353 b1354
  have b1356 : edgeBlock 11 613 5 0 := joinBlocks b1352 b1355
  have b1357 : edgeBlock 11 613 5 32 := by decide +kernel
  have b1358 : edgeBlock 11 613 6 0 := joinBlocks b1356 b1357
  have b1359 : edgeBlock 11 613 6 64 := by decide +kernel
  have b1360 : edgeBlock 11 613 7 0 := joinBlocks b1358 b1359
  have b1361 : edgeBlock 11 613 7 128 := by decide +kernel
  have b1362 : edgeBlock 11 613 8 0 := joinBlocks b1360 b1361
  have b1363 : edgeBlock 11 613 8 256 := by decide +kernel
  have b1364 : edgeBlock 11 613 9 0 := joinBlocks b1362 b1363
  have b1365 : edgeBlock 11 613 9 512 := by decide +kernel
  have b1366 : edgeBlock 11 613 10 0 := joinBlocks b1364 b1365
  have b1367 : passed 12 613 := fromEdges (by decide +kernel) b1366
  have b1368 : edgeBlock 12 19 0 15 := fromChild (p := 613) (by decide +kernel) b1367
  have b1369 : edgeBlock 12 19 1 14 := joinBlocks grp40.2.2.1 b1368
  have b1370 : edgeBlock 12 19 2 12 := joinBlocks grp40.2.1 b1369
  have b1371 : edgeBlock 12 19 3 8 := joinBlocks grp40.1 b1370
  have b1372 : edgeBlock 12 19 4 0 := joinBlocks grp33.1 b1371
  have b1373 : edgeBlock 10 4729 3 0 := by decide +kernel
  have b1374 : edgeBlock 10 4729 3 8 := by decide +kernel
  have b1375 : edgeBlock 10 4729 4 0 := joinBlocks b1373 b1374
  exact ⟨b1372, b1375⟩

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 11 1013 10 0 := by
  have b1376 : edgeBlock 10 4729 4 16 := by decide +kernel
  have b1377 : edgeBlock 10 4729 5 0 := joinBlocks grp42.2 b1376
  have b1378 : edgeBlock 10 4729 5 32 := by decide +kernel
  have b1379 : edgeBlock 10 4729 6 0 := joinBlocks b1377 b1378
  have b1380 : edgeBlock 10 4729 6 64 := by decide +kernel
  have b1381 : edgeBlock 10 4729 7 0 := joinBlocks b1379 b1380
  have b1382 : edgeBlock 10 4729 7 128 := by decide +kernel
  have b1383 : edgeBlock 10 4729 8 0 := joinBlocks b1381 b1382
  have b1384 : edgeBlock 10 4729 8 256 := by decide +kernel
  have b1385 : edgeBlock 10 4729 9 0 := joinBlocks b1383 b1384
  have b1386 : passed 11 4729 := fromEdges (by decide +kernel) b1385
  have b1387 : edgeBlock 11 1013 0 0 := fromChild (p := 4729) (by decide +kernel) b1386
  have b1388 : edgeBlock 11 1013 0 1 := by decide +kernel
  have b1389 : edgeBlock 11 1013 1 0 := joinBlocks b1387 b1388
  have b1390 : edgeBlock 11 1013 1 2 := by decide +kernel
  have b1391 : edgeBlock 11 1013 2 0 := joinBlocks b1389 b1390
  have b1392 : edgeBlock 11 1013 2 4 := by decide +kernel
  have b1393 : edgeBlock 11 1013 3 0 := joinBlocks b1391 b1392
  have b1394 : edgeBlock 11 1013 3 8 := by decide +kernel
  have b1395 : edgeBlock 11 1013 4 0 := joinBlocks b1393 b1394
  have b1396 : edgeBlock 11 1013 4 16 := by decide +kernel
  have b1397 : edgeBlock 11 1013 5 0 := joinBlocks b1395 b1396
  have b1398 : edgeBlock 11 1013 5 32 := by decide +kernel
  have b1399 : edgeBlock 11 1013 6 0 := joinBlocks b1397 b1398
  have b1400 : edgeBlock 11 1013 6 64 := by decide +kernel
  have b1401 : edgeBlock 11 1013 7 0 := joinBlocks b1399 b1400
  have b1402 : edgeBlock 11 1013 7 128 := by decide +kernel
  have b1403 : edgeBlock 11 1013 8 0 := joinBlocks b1401 b1402
  have b1404 : edgeBlock 11 1013 8 256 := by decide +kernel
  have b1405 : edgeBlock 11 1013 9 0 := joinBlocks b1403 b1404
  have b1406 : edgeBlock 11 1013 9 512 := by decide +kernel
  have b1407 : edgeBlock 11 1013 10 0 := joinBlocks b1405 b1406
  exact b1407

set_option maxHeartbeats 0 in
private theorem grp44 : passed 12 1013 ∧ edgeBlock 12 19 1 16 ∧ edgeBlock 12 19 0 18 ∧ edgeBlock 11 563 2 0 := by
  have b1408 : passed 12 1013 := fromEdges (by decide +kernel) grp43
  have b1409 : edgeBlock 12 19 0 16 := fromChild (p := 1013) (by decide +kernel) b1408
  have b1410 : edgeBlock 12 19 0 17 := by decide +kernel
  have b1411 : edgeBlock 12 19 1 16 := joinBlocks b1409 b1410
  have b1412 : edgeBlock 12 19 0 18 := by decide +kernel
  have b1413 : edgeBlock 11 563 0 0 := by decide +kernel
  have b1414 : edgeBlock 10 2671 4 0 := by decide +kernel
  have b1415 : edgeBlock 10 2671 4 16 := by decide +kernel
  have b1416 : edgeBlock 10 2671 5 0 := joinBlocks b1414 b1415
  have b1417 : edgeBlock 10 2671 5 32 := by decide +kernel
  have b1418 : edgeBlock 10 2671 6 0 := joinBlocks b1416 b1417
  have b1419 : edgeBlock 10 2671 6 64 := by decide +kernel
  have b1420 : edgeBlock 10 2671 7 0 := joinBlocks b1418 b1419
  have b1421 : edgeBlock 10 2671 7 128 := by decide +kernel
  have b1422 : edgeBlock 10 2671 8 0 := joinBlocks b1420 b1421
  have b1423 : edgeBlock 10 2671 8 256 := by decide +kernel
  have b1424 : edgeBlock 10 2671 9 0 := joinBlocks b1422 b1423
  have b1425 : edgeBlock 10 2671 9 512 := by decide +kernel
  have b1426 : edgeBlock 10 2671 10 0 := joinBlocks b1424 b1425
  have b1427 : passed 11 2671 := fromEdges (by decide +kernel) b1426
  have b1428 : edgeBlock 11 563 0 1 := fromChild (p := 2671) (by decide +kernel) b1427
  have b1429 : edgeBlock 11 563 1 0 := joinBlocks b1413 b1428
  have b1430 : edgeBlock 11 563 0 2 := by decide +kernel
  have b1431 : edgeBlock 10 4483 7 0 := by decide +kernel
  have b1432 : edgeBlock 10 4483 7 128 := by decide +kernel
  have b1433 : edgeBlock 10 4483 8 0 := joinBlocks b1431 b1432
  have b1434 : edgeBlock 10 4483 8 256 := by decide +kernel
  have b1435 : edgeBlock 10 4483 9 0 := joinBlocks b1433 b1434
  have b1436 : passed 11 4483 := fromEdges (by decide +kernel) b1435
  have b1437 : edgeBlock 11 563 0 3 := fromChild (p := 4483) (by decide +kernel) b1436
  have b1438 : edgeBlock 11 563 1 2 := joinBlocks b1430 b1437
  have b1439 : edgeBlock 11 563 2 0 := joinBlocks b1429 b1438
  exact ⟨b1408, b1411, b1412, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp45 : edgeBlock 11 563 4 0 ∧ edgeBlock 11 563 1 16 ∧ edgeBlock 11 563 0 18 := by
  have b1440 : edgeBlock 11 563 1 4 := by decide +kernel
  have b1441 : edgeBlock 9 45599 7 0 := by decide +kernel
  have b1442 : edgeBlock 9 45599 7 128 := by decide +kernel
  have b1443 : edgeBlock 9 45599 8 0 := joinBlocks b1441 b1442
  have b1444 : passed 10 45599 := fromEdges (by decide +kernel) b1443
  have b1445 : edgeBlock 10 12713 0 0 := fromChild (p := 45599) (by decide +kernel) b1444
  have b1446 : edgeBlock 10 12713 0 1 := by decide +kernel
  have b1447 : edgeBlock 10 12713 1 0 := joinBlocks b1445 b1446
  have b1448 : edgeBlock 10 12713 1 2 := by decide +kernel
  have b1449 : edgeBlock 10 12713 2 0 := joinBlocks b1447 b1448
  have b1450 : edgeBlock 10 12713 2 4 := by decide +kernel
  have b1451 : edgeBlock 10 12713 3 0 := joinBlocks b1449 b1450
  have b1452 : edgeBlock 10 12713 3 8 := by decide +kernel
  have b1453 : edgeBlock 10 12713 4 0 := joinBlocks b1451 b1452
  have b1454 : edgeBlock 10 12713 4 16 := by decide +kernel
  have b1455 : edgeBlock 10 12713 5 0 := joinBlocks b1453 b1454
  have b1456 : edgeBlock 10 12713 5 32 := by decide +kernel
  have b1457 : edgeBlock 10 12713 6 0 := joinBlocks b1455 b1456
  have b1458 : edgeBlock 10 12713 6 64 := by decide +kernel
  have b1459 : edgeBlock 10 12713 7 0 := joinBlocks b1457 b1458
  have b1460 : edgeBlock 10 12713 7 128 := by decide +kernel
  have b1461 : edgeBlock 10 12713 8 0 := joinBlocks b1459 b1460
  have b1462 : passed 11 12713 := fromEdges (by decide +kernel) b1461
  have b1463 : edgeBlock 11 563 0 6 := fromChild (p := 12713) (by decide +kernel) b1462
  have b1464 : edgeBlock 11 563 0 7 := by decide +kernel
  have b1465 : edgeBlock 11 563 1 6 := joinBlocks b1463 b1464
  have b1466 : edgeBlock 11 563 2 4 := joinBlocks b1440 b1465
  have b1467 : edgeBlock 11 563 3 0 := joinBlocks grp44.2.2.2 b1466
  have b1468 : edgeBlock 11 563 3 8 := by decide +kernel
  have b1469 : edgeBlock 11 563 4 0 := joinBlocks b1467 b1468
  have b1470 : edgeBlock 11 563 1 16 := by decide +kernel
  have b1471 : edgeBlock 11 563 0 18 := by decide +kernel
  exact ⟨b1469, b1470, b1471⟩

set_option maxHeartbeats 0 in
private theorem grp46 : passed 12 563 ∧ edgeBlock 12 19 3 16 ∧ edgeBlock 11 991 2 0 ∧ edgeBlock 11 991 2 4 := by
  have b1472 : edgeBlock 10 17597 6 0 := by decide +kernel
  have b1473 : edgeBlock 10 17597 6 64 := by decide +kernel
  have b1474 : edgeBlock 10 17597 7 0 := joinBlocks b1472 b1473
  have b1475 : passed 11 17597 := fromEdges (by decide +kernel) b1474
  have b1476 : edgeBlock 11 563 0 19 := fromChild (p := 17597) (by decide +kernel) b1475
  have b1477 : edgeBlock 11 563 1 18 := joinBlocks grp45.2.2 b1476
  have b1478 : edgeBlock 11 563 2 16 := joinBlocks grp45.2.1 b1477
  have b1479 : edgeBlock 11 563 2 20 := by decide +kernel
  have b1480 : edgeBlock 11 563 3 16 := joinBlocks b1478 b1479
  have b1481 : edgeBlock 11 563 3 24 := by decide +kernel
  have b1482 : edgeBlock 11 563 4 16 := joinBlocks b1480 b1481
  have b1483 : edgeBlock 11 563 5 0 := joinBlocks grp45.1 b1482
  have b1484 : edgeBlock 11 563 5 32 := by decide +kernel
  have b1485 : edgeBlock 11 563 6 0 := joinBlocks b1483 b1484
  have b1486 : edgeBlock 11 563 6 64 := by decide +kernel
  have b1487 : edgeBlock 11 563 7 0 := joinBlocks b1485 b1486
  have b1488 : edgeBlock 11 563 7 128 := by decide +kernel
  have b1489 : edgeBlock 11 563 8 0 := joinBlocks b1487 b1488
  have b1490 : edgeBlock 11 563 8 256 := by decide +kernel
  have b1491 : edgeBlock 11 563 9 0 := joinBlocks b1489 b1490
  have b1492 : edgeBlock 11 563 9 512 := by decide +kernel
  have b1493 : edgeBlock 11 563 10 0 := joinBlocks b1491 b1492
  have b1494 : passed 12 563 := fromEdges (by decide +kernel) b1493
  have b1495 : edgeBlock 12 19 0 19 := fromChild (p := 563) (by decide +kernel) b1494
  have b1496 : edgeBlock 12 19 1 18 := joinBlocks grp44.2.2.1 b1495
  have b1497 : edgeBlock 12 19 2 16 := joinBlocks grp44.2.1 b1496
  have b1498 : edgeBlock 12 19 2 20 := by decide +kernel
  have b1499 : edgeBlock 12 19 3 16 := joinBlocks b1497 b1498
  have b1500 : edgeBlock 11 991 1 0 := by decide +kernel
  have b1501 : edgeBlock 11 991 1 2 := by decide +kernel
  have b1502 : edgeBlock 11 991 2 0 := joinBlocks b1500 b1501
  have b1503 : edgeBlock 11 991 2 4 := by decide +kernel
  exact ⟨b1494, b1499, b1502, b1503⟩

set_option maxHeartbeats 0 in
private theorem grp47 : passed 12 991 ∧ edgeBlock 12 19 2 24 ∧ passed 12 1801 ∧ edgeBlock 12 19 2 28 := by
  have b1504 : edgeBlock 11 991 3 0 := joinBlocks grp46.2.2.1 grp46.2.2.2
  have b1505 : edgeBlock 11 991 3 8 := by decide +kernel
  have b1506 : edgeBlock 11 991 4 0 := joinBlocks b1504 b1505
  have b1507 : edgeBlock 11 991 4 16 := by decide +kernel
  have b1508 : edgeBlock 11 991 5 0 := joinBlocks b1506 b1507
  have b1509 : edgeBlock 11 991 5 32 := by decide +kernel
  have b1510 : edgeBlock 11 991 6 0 := joinBlocks b1508 b1509
  have b1511 : edgeBlock 11 991 6 64 := by decide +kernel
  have b1512 : edgeBlock 11 991 7 0 := joinBlocks b1510 b1511
  have b1513 : edgeBlock 11 991 7 128 := by decide +kernel
  have b1514 : edgeBlock 11 991 8 0 := joinBlocks b1512 b1513
  have b1515 : edgeBlock 11 991 8 256 := by decide +kernel
  have b1516 : edgeBlock 11 991 9 0 := joinBlocks b1514 b1515
  have b1517 : edgeBlock 11 991 9 512 := by decide +kernel
  have b1518 : edgeBlock 11 991 10 0 := joinBlocks b1516 b1517
  have b1519 : passed 12 991 := fromEdges (by decide +kernel) b1518
  have b1520 : edgeBlock 12 19 0 24 := fromChild (p := 991) (by decide +kernel) b1519
  have b1521 : edgeBlock 12 19 0 25 := by decide +kernel
  have b1522 : edgeBlock 12 19 1 24 := joinBlocks b1520 b1521
  have b1523 : edgeBlock 12 19 1 26 := by decide +kernel
  have b1524 : edgeBlock 12 19 2 24 := joinBlocks b1522 b1523
  have b1525 : edgeBlock 11 1801 7 0 := by decide +kernel
  have b1526 : edgeBlock 11 1801 7 128 := by decide +kernel
  have b1527 : edgeBlock 11 1801 8 0 := joinBlocks b1525 b1526
  have b1528 : edgeBlock 11 1801 8 256 := by decide +kernel
  have b1529 : edgeBlock 11 1801 9 0 := joinBlocks b1527 b1528
  have b1530 : passed 12 1801 := fromEdges (by decide +kernel) b1529
  have b1531 : edgeBlock 12 19 0 28 := fromChild (p := 1801) (by decide +kernel) b1530
  have b1532 : edgeBlock 12 19 0 29 := by decide +kernel
  have b1533 : edgeBlock 12 19 1 28 := joinBlocks b1531 b1532
  have b1534 : edgeBlock 12 19 1 30 := by decide +kernel
  have b1535 : edgeBlock 12 19 2 28 := joinBlocks b1533 b1534
  exact ⟨b1519, b1524, b1530, b1535⟩

set_option maxHeartbeats 0 in
private theorem grp48 : edgeBlock 12 19 5 0 ∧ passed 12 1301 ∧ edgeBlock 12 19 2 32 ∧ edgeBlock 12 19 1 36 ∧ edgeBlock 12 19 0 38 ∧ edgeBlock 11 1187 5 0 ∧ edgeBlock 11 1187 5 32 := by
  have b1536 : edgeBlock 12 19 3 24 := joinBlocks grp47.2.1 grp47.2.2.2
  have b1537 : edgeBlock 12 19 4 16 := joinBlocks grp46.2.1 b1536
  have b1538 : edgeBlock 12 19 5 0 := joinBlocks grp42.1 b1537
  have b1539 : edgeBlock 12 19 0 32 := by decide +kernel
  have b1540 : edgeBlock 11 1301 8 0 := by decide +kernel
  have b1541 : edgeBlock 11 1301 8 256 := by decide +kernel
  have b1542 : edgeBlock 11 1301 9 0 := joinBlocks b1540 b1541
  have b1543 : passed 12 1301 := fromEdges (by decide +kernel) b1542
  have b1544 : edgeBlock 12 19 0 33 := fromChild (p := 1301) (by decide +kernel) b1543
  have b1545 : edgeBlock 12 19 1 32 := joinBlocks b1539 b1544
  have b1546 : edgeBlock 12 19 1 34 := by decide +kernel
  have b1547 : edgeBlock 12 19 2 32 := joinBlocks b1545 b1546
  have b1548 : edgeBlock 11 1901 7 0 := by decide +kernel
  have b1549 : edgeBlock 11 1901 7 128 := by decide +kernel
  have b1550 : edgeBlock 11 1901 8 0 := joinBlocks b1548 b1549
  have b1551 : edgeBlock 11 1901 8 256 := by decide +kernel
  have b1552 : edgeBlock 11 1901 9 0 := joinBlocks b1550 b1551
  have b1553 : passed 12 1901 := fromEdges (by decide +kernel) b1552
  have b1554 : edgeBlock 12 19 0 36 := fromChild (p := 1901) (by decide +kernel) b1553
  have b1555 : edgeBlock 12 19 0 37 := by decide +kernel
  have b1556 : edgeBlock 12 19 1 36 := joinBlocks b1554 b1555
  have b1557 : edgeBlock 12 19 0 38 := by decide +kernel
  have b1558 : edgeBlock 11 1187 2 0 := by decide +kernel
  have b1559 : edgeBlock 11 1187 1 4 := by decide +kernel
  have b1560 : edgeBlock 11 1187 1 6 := by decide +kernel
  have b1561 : edgeBlock 11 1187 2 4 := joinBlocks b1559 b1560
  have b1562 : edgeBlock 11 1187 3 0 := joinBlocks b1558 b1561
  have b1563 : edgeBlock 11 1187 3 8 := by decide +kernel
  have b1564 : edgeBlock 11 1187 4 0 := joinBlocks b1562 b1563
  have b1565 : edgeBlock 11 1187 4 16 := by decide +kernel
  have b1566 : edgeBlock 11 1187 5 0 := joinBlocks b1564 b1565
  have b1567 : edgeBlock 11 1187 5 32 := by decide +kernel
  exact ⟨b1538, b1543, b1547, b1556, b1557, b1566, b1567⟩

set_option maxHeartbeats 0 in
private theorem grp49 : passed 12 1187 ∧ edgeBlock 12 19 4 32 ∧ edgeBlock 11 2039 0 0 ∧ edgeBlock 11 2039 0 1 := by
  have b1568 : edgeBlock 11 1187 6 0 := joinBlocks grp48.2.2.2.2.2.1 grp48.2.2.2.2.2.2
  have b1569 : edgeBlock 11 1187 6 64 := by decide +kernel
  have b1570 : edgeBlock 11 1187 7 0 := joinBlocks b1568 b1569
  have b1571 : edgeBlock 11 1187 7 128 := by decide +kernel
  have b1572 : edgeBlock 11 1187 8 0 := joinBlocks b1570 b1571
  have b1573 : edgeBlock 11 1187 8 256 := by decide +kernel
  have b1574 : edgeBlock 11 1187 9 0 := joinBlocks b1572 b1573
  have b1575 : passed 12 1187 := fromEdges (by decide +kernel) b1574
  have b1576 : edgeBlock 12 19 0 39 := fromChild (p := 1187) (by decide +kernel) b1575
  have b1577 : edgeBlock 12 19 1 38 := joinBlocks grp48.2.2.2.2.1 b1576
  have b1578 : edgeBlock 12 19 2 36 := joinBlocks grp48.2.2.2.1 b1577
  have b1579 : edgeBlock 12 19 3 32 := joinBlocks grp48.2.2.1 b1578
  have b1580 : edgeBlock 12 19 1 40 := by decide +kernel
  have b1581 : edgeBlock 12 19 0 42 := by decide +kernel
  have b1582 : edgeBlock 11 1051 5 0 := by decide +kernel
  have b1583 : edgeBlock 11 1051 5 32 := by decide +kernel
  have b1584 : edgeBlock 11 1051 6 0 := joinBlocks b1582 b1583
  have b1585 : edgeBlock 11 1051 6 64 := by decide +kernel
  have b1586 : edgeBlock 11 1051 7 0 := joinBlocks b1584 b1585
  have b1587 : edgeBlock 11 1051 7 128 := by decide +kernel
  have b1588 : edgeBlock 11 1051 8 0 := joinBlocks b1586 b1587
  have b1589 : edgeBlock 11 1051 8 256 := by decide +kernel
  have b1590 : edgeBlock 11 1051 9 0 := joinBlocks b1588 b1589
  have b1591 : passed 12 1051 := fromEdges (by decide +kernel) b1590
  have b1592 : edgeBlock 12 19 0 43 := fromChild (p := 1051) (by decide +kernel) b1591
  have b1593 : edgeBlock 12 19 1 42 := joinBlocks b1581 b1592
  have b1594 : edgeBlock 12 19 2 40 := joinBlocks b1580 b1593
  have b1595 : edgeBlock 12 19 2 44 := by decide +kernel
  have b1596 : edgeBlock 12 19 3 40 := joinBlocks b1594 b1595
  have b1597 : edgeBlock 12 19 4 32 := joinBlocks b1579 b1596
  have b1598 : edgeBlock 11 2039 0 0 := by decide +kernel
  have b1599 : edgeBlock 11 2039 0 1 := by decide +kernel
  exact ⟨b1575, b1597, b1598, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp50 : passed 12 2039 ∧ edgeBlock 12 19 0 48 ∧ edgeBlock 11 1327 3 0 := by
  have b1600 : edgeBlock 11 2039 1 0 := joinBlocks grp49.2.2.1 grp49.2.2.2
  have b1601 : edgeBlock 11 2039 1 2 := by decide +kernel
  have b1602 : edgeBlock 11 2039 2 0 := joinBlocks b1600 b1601
  have b1603 : edgeBlock 11 2039 2 4 := by decide +kernel
  have b1604 : edgeBlock 11 2039 3 0 := joinBlocks b1602 b1603
  have b1605 : edgeBlock 11 2039 3 8 := by decide +kernel
  have b1606 : edgeBlock 11 2039 4 0 := joinBlocks b1604 b1605
  have b1607 : edgeBlock 11 2039 4 16 := by decide +kernel
  have b1608 : edgeBlock 11 2039 5 0 := joinBlocks b1606 b1607
  have b1609 : edgeBlock 11 2039 5 32 := by decide +kernel
  have b1610 : edgeBlock 11 2039 6 0 := joinBlocks b1608 b1609
  have b1611 : edgeBlock 11 2039 6 64 := by decide +kernel
  have b1612 : edgeBlock 11 2039 7 0 := joinBlocks b1610 b1611
  have b1613 : edgeBlock 11 2039 7 128 := by decide +kernel
  have b1614 : edgeBlock 11 2039 8 0 := joinBlocks b1612 b1613
  have b1615 : passed 12 2039 := fromEdges (by decide +kernel) b1614
  have b1616 : edgeBlock 12 19 0 48 := fromChild (p := 2039) (by decide +kernel) b1615
  have b1617 : edgeBlock 10 6899 6 0 := by decide +kernel
  have b1618 : edgeBlock 10 6899 6 64 := by decide +kernel
  have b1619 : edgeBlock 10 6899 7 0 := joinBlocks b1617 b1618
  have b1620 : edgeBlock 10 6899 7 128 := by decide +kernel
  have b1621 : edgeBlock 10 6899 8 0 := joinBlocks b1619 b1620
  have b1622 : edgeBlock 10 6899 8 256 := by decide +kernel
  have b1623 : edgeBlock 10 6899 9 0 := joinBlocks b1621 b1622
  have b1624 : passed 11 6899 := fromEdges (by decide +kernel) b1623
  have b1625 : edgeBlock 11 1327 0 0 := fromChild (p := 6899) (by decide +kernel) b1624
  have b1626 : edgeBlock 11 1327 0 1 := by decide +kernel
  have b1627 : edgeBlock 11 1327 1 0 := joinBlocks b1625 b1626
  have b1628 : edgeBlock 11 1327 1 2 := by decide +kernel
  have b1629 : edgeBlock 11 1327 2 0 := joinBlocks b1627 b1628
  have b1630 : edgeBlock 11 1327 2 4 := by decide +kernel
  have b1631 : edgeBlock 11 1327 3 0 := joinBlocks b1629 b1630
  exact ⟨b1615, b1616, b1631⟩

set_option maxHeartbeats 0 in
private theorem grp51 : passed 12 1327 ∧ edgeBlock 12 19 1 48 ∧ edgeBlock 12 19 0 50 ∧ edgeBlock 11 1151 3 0 ∧ edgeBlock 11 1151 3 8 := by
  have b1632 : edgeBlock 11 1327 3 8 := by decide +kernel
  have b1633 : edgeBlock 11 1327 4 0 := joinBlocks grp50.2.2 b1632
  have b1634 : edgeBlock 11 1327 4 16 := by decide +kernel
  have b1635 : edgeBlock 11 1327 5 0 := joinBlocks b1633 b1634
  have b1636 : edgeBlock 11 1327 5 32 := by decide +kernel
  have b1637 : edgeBlock 11 1327 6 0 := joinBlocks b1635 b1636
  have b1638 : edgeBlock 11 1327 6 64 := by decide +kernel
  have b1639 : edgeBlock 11 1327 7 0 := joinBlocks b1637 b1638
  have b1640 : edgeBlock 11 1327 7 128 := by decide +kernel
  have b1641 : edgeBlock 11 1327 8 0 := joinBlocks b1639 b1640
  have b1642 : edgeBlock 11 1327 8 256 := by decide +kernel
  have b1643 : edgeBlock 11 1327 9 0 := joinBlocks b1641 b1642
  have b1644 : passed 12 1327 := fromEdges (by decide +kernel) b1643
  have b1645 : edgeBlock 12 19 0 49 := fromChild (p := 1327) (by decide +kernel) b1644
  have b1646 : edgeBlock 12 19 1 48 := joinBlocks grp50.2.1 b1645
  have b1647 : edgeBlock 12 19 0 50 := by decide +kernel
  have b1648 : edgeBlock 11 1151 0 0 := by decide +kernel
  have b1649 : edgeBlock 10 5087 6 0 := by decide +kernel
  have b1650 : edgeBlock 10 5087 6 64 := by decide +kernel
  have b1651 : edgeBlock 10 5087 7 0 := joinBlocks b1649 b1650
  have b1652 : edgeBlock 10 5087 7 128 := by decide +kernel
  have b1653 : edgeBlock 10 5087 8 0 := joinBlocks b1651 b1652
  have b1654 : edgeBlock 10 5087 8 256 := by decide +kernel
  have b1655 : edgeBlock 10 5087 9 0 := joinBlocks b1653 b1654
  have b1656 : passed 11 5087 := fromEdges (by decide +kernel) b1655
  have b1657 : edgeBlock 11 1151 0 1 := fromChild (p := 5087) (by decide +kernel) b1656
  have b1658 : edgeBlock 11 1151 1 0 := joinBlocks b1648 b1657
  have b1659 : edgeBlock 11 1151 1 2 := by decide +kernel
  have b1660 : edgeBlock 11 1151 2 0 := joinBlocks b1658 b1659
  have b1661 : edgeBlock 11 1151 2 4 := by decide +kernel
  have b1662 : edgeBlock 11 1151 3 0 := joinBlocks b1660 b1661
  have b1663 : edgeBlock 11 1151 3 8 := by decide +kernel
  exact ⟨b1644, b1646, b1647, b1662, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp52 : passed 12 1151 ∧ passed 12 2521 ∧ edgeBlock 12 19 6 0 ∧ edgeBlock 12 19 1 64 := by
  have b1664 : edgeBlock 11 1151 4 0 := joinBlocks grp51.2.2.2.1 grp51.2.2.2.2
  have b1665 : edgeBlock 11 1151 4 16 := by decide +kernel
  have b1666 : edgeBlock 11 1151 5 0 := joinBlocks b1664 b1665
  have b1667 : edgeBlock 11 1151 5 32 := by decide +kernel
  have b1668 : edgeBlock 11 1151 6 0 := joinBlocks b1666 b1667
  have b1669 : edgeBlock 11 1151 6 64 := by decide +kernel
  have b1670 : edgeBlock 11 1151 7 0 := joinBlocks b1668 b1669
  have b1671 : edgeBlock 11 1151 7 128 := by decide +kernel
  have b1672 : edgeBlock 11 1151 8 0 := joinBlocks b1670 b1671
  have b1673 : edgeBlock 11 1151 8 256 := by decide +kernel
  have b1674 : edgeBlock 11 1151 9 0 := joinBlocks b1672 b1673
  have b1675 : passed 12 1151 := fromEdges (by decide +kernel) b1674
  have b1676 : edgeBlock 12 19 0 51 := fromChild (p := 1151) (by decide +kernel) b1675
  have b1677 : edgeBlock 12 19 1 50 := joinBlocks grp51.2.2.1 b1676
  have b1678 : edgeBlock 12 19 2 48 := joinBlocks grp51.2.1 b1677
  have b1679 : edgeBlock 12 19 2 52 := by decide +kernel
  have b1680 : edgeBlock 12 19 3 48 := joinBlocks b1678 b1679
  have b1681 : edgeBlock 12 19 2 56 := by decide +kernel
  have b1682 : edgeBlock 12 19 1 60 := by decide +kernel
  have b1683 : edgeBlock 12 19 0 62 := by decide +kernel
  have b1684 : edgeBlock 11 2521 7 0 := by decide +kernel
  have b1685 : edgeBlock 11 2521 7 128 := by decide +kernel
  have b1686 : edgeBlock 11 2521 8 0 := joinBlocks b1684 b1685
  have b1687 : passed 12 2521 := fromEdges (by decide +kernel) b1686
  have b1688 : edgeBlock 12 19 0 63 := fromChild (p := 2521) (by decide +kernel) b1687
  have b1689 : edgeBlock 12 19 1 62 := joinBlocks b1683 b1688
  have b1690 : edgeBlock 12 19 2 60 := joinBlocks b1682 b1689
  have b1691 : edgeBlock 12 19 3 56 := joinBlocks b1681 b1690
  have b1692 : edgeBlock 12 19 4 48 := joinBlocks b1680 b1691
  have b1693 : edgeBlock 12 19 5 32 := joinBlocks grp49.2.1 b1692
  have b1694 : edgeBlock 12 19 6 0 := joinBlocks grp48.1 b1693
  have b1695 : edgeBlock 12 19 1 64 := by decide +kernel
  exact ⟨b1675, b1687, b1694, b1695⟩

set_option maxHeartbeats 0 in
private theorem grp53 : passed 12 2213 ∧ edgeBlock 12 19 5 64 := by
  have b1696 : edgeBlock 12 19 0 66 := by decide +kernel
  have b1697 : edgeBlock 11 2213 2 0 := by decide +kernel
  have b1698 : edgeBlock 11 2213 2 4 := by decide +kernel
  have b1699 : edgeBlock 11 2213 3 0 := joinBlocks b1697 b1698
  have b1700 : edgeBlock 11 2213 3 8 := by decide +kernel
  have b1701 : edgeBlock 11 2213 4 0 := joinBlocks b1699 b1700
  have b1702 : edgeBlock 11 2213 4 16 := by decide +kernel
  have b1703 : edgeBlock 11 2213 5 0 := joinBlocks b1701 b1702
  have b1704 : edgeBlock 11 2213 5 32 := by decide +kernel
  have b1705 : edgeBlock 11 2213 6 0 := joinBlocks b1703 b1704
  have b1706 : edgeBlock 11 2213 6 64 := by decide +kernel
  have b1707 : edgeBlock 11 2213 7 0 := joinBlocks b1705 b1706
  have b1708 : edgeBlock 11 2213 7 128 := by decide +kernel
  have b1709 : edgeBlock 11 2213 8 0 := joinBlocks b1707 b1708
  have b1710 : passed 12 2213 := fromEdges (by decide +kernel) b1709
  have b1711 : edgeBlock 12 19 0 67 := fromChild (p := 2213) (by decide +kernel) b1710
  have b1712 : edgeBlock 12 19 1 66 := joinBlocks b1696 b1711
  have b1713 : edgeBlock 12 19 2 64 := joinBlocks grp52.2.2.2 b1712
  have b1714 : edgeBlock 12 19 2 68 := by decide +kernel
  have b1715 : edgeBlock 12 19 3 64 := joinBlocks b1713 b1714
  have b1716 : edgeBlock 12 19 3 72 := by decide +kernel
  have b1717 : edgeBlock 12 19 4 64 := joinBlocks b1715 b1716
  have b1718 : edgeBlock 12 19 1 80 := by decide +kernel
  have b1719 : edgeBlock 12 19 1 82 := by decide +kernel
  have b1720 : edgeBlock 12 19 2 80 := joinBlocks b1718 b1719
  have b1721 : edgeBlock 12 19 2 84 := by decide +kernel
  have b1722 : edgeBlock 12 19 3 80 := joinBlocks b1720 b1721
  have b1723 : edgeBlock 12 19 2 88 := by decide +kernel
  have b1724 : edgeBlock 12 19 2 92 := by decide +kernel
  have b1725 : edgeBlock 12 19 3 88 := joinBlocks b1723 b1724
  have b1726 : edgeBlock 12 19 4 80 := joinBlocks b1722 b1725
  have b1727 : edgeBlock 12 19 5 64 := joinBlocks b1717 b1726
  exact ⟨b1710, b1727⟩

set_option maxHeartbeats 0 in
private theorem grp54 : edgeBlock 12 19 8 0 ∧ edgeBlock 12 19 5 256 := by
  have b1728 : edgeBlock 12 19 4 96 := by decide +kernel
  have b1729 : edgeBlock 12 19 3 112 := by decide +kernel
  have b1730 : edgeBlock 12 19 3 120 := by decide +kernel
  have b1731 : edgeBlock 12 19 4 112 := joinBlocks b1729 b1730
  have b1732 : edgeBlock 12 19 5 96 := joinBlocks b1728 b1731
  have b1733 : edgeBlock 12 19 6 64 := joinBlocks grp53.2 b1732
  have b1734 : edgeBlock 12 19 7 0 := joinBlocks grp52.2.2.1 b1733
  have b1735 : edgeBlock 12 19 4 128 := by decide +kernel
  have b1736 : edgeBlock 12 19 3 144 := by decide +kernel
  have b1737 : edgeBlock 12 19 3 152 := by decide +kernel
  have b1738 : edgeBlock 12 19 4 144 := joinBlocks b1736 b1737
  have b1739 : edgeBlock 12 19 5 128 := joinBlocks b1735 b1738
  have b1740 : edgeBlock 12 19 4 160 := by decide +kernel
  have b1741 : edgeBlock 12 19 3 176 := by decide +kernel
  have b1742 : edgeBlock 12 19 1 184 := by decide +kernel
  have b1743 : edgeBlock 12 19 1 186 := by decide +kernel
  have b1744 : edgeBlock 12 19 2 184 := joinBlocks b1742 b1743
  have b1745 : edgeBlock 12 19 2 188 := by decide +kernel
  have b1746 : edgeBlock 12 19 3 184 := joinBlocks b1744 b1745
  have b1747 : edgeBlock 12 19 4 176 := joinBlocks b1741 b1746
  have b1748 : edgeBlock 12 19 5 160 := joinBlocks b1740 b1747
  have b1749 : edgeBlock 12 19 6 128 := joinBlocks b1739 b1748
  have b1750 : edgeBlock 12 19 3 192 := by decide +kernel
  have b1751 : edgeBlock 12 19 3 200 := by decide +kernel
  have b1752 : edgeBlock 12 19 4 192 := joinBlocks b1750 b1751
  have b1753 : edgeBlock 12 19 4 208 := by decide +kernel
  have b1754 : edgeBlock 12 19 5 192 := joinBlocks b1752 b1753
  have b1755 : edgeBlock 12 19 5 224 := by decide +kernel
  have b1756 : edgeBlock 12 19 6 192 := joinBlocks b1754 b1755
  have b1757 : edgeBlock 12 19 7 128 := joinBlocks b1749 b1756
  have b1758 : edgeBlock 12 19 8 0 := joinBlocks b1734 b1757
  have b1759 : edgeBlock 12 19 5 256 := by decide +kernel
  exact ⟨b1758, b1759⟩

set_option maxHeartbeats 0 in
private theorem grp55 : edgeBlock 12 19 10 0 ∧ edgeBlock 12 19 9 1024 ∧ edgeBlock 12 19 8 1536 ∧ edgeBlock 12 19 8 1792 := by
  have b1760 : edgeBlock 12 19 5 288 := by decide +kernel
  have b1761 : edgeBlock 12 19 6 256 := joinBlocks grp54.2 b1760
  have b1762 : edgeBlock 12 19 5 320 := by decide +kernel
  have b1763 : edgeBlock 12 19 5 352 := by decide +kernel
  have b1764 : edgeBlock 12 19 6 320 := joinBlocks b1762 b1763
  have b1765 : edgeBlock 12 19 7 256 := joinBlocks b1761 b1764
  have b1766 : edgeBlock 12 19 5 384 := by decide +kernel
  have b1767 : edgeBlock 12 19 5 416 := by decide +kernel
  have b1768 : edgeBlock 12 19 6 384 := joinBlocks b1766 b1767
  have b1769 : edgeBlock 12 19 6 448 := by decide +kernel
  have b1770 : edgeBlock 12 19 7 384 := joinBlocks b1768 b1769
  have b1771 : edgeBlock 12 19 8 256 := joinBlocks b1765 b1770
  have b1772 : edgeBlock 12 19 9 0 := joinBlocks grp54.1 b1771
  have b1773 : edgeBlock 12 19 6 512 := by decide +kernel
  have b1774 : edgeBlock 12 19 6 576 := by decide +kernel
  have b1775 : edgeBlock 12 19 7 512 := joinBlocks b1773 b1774
  have b1776 : edgeBlock 12 19 6 640 := by decide +kernel
  have b1777 : edgeBlock 12 19 6 704 := by decide +kernel
  have b1778 : edgeBlock 12 19 7 640 := joinBlocks b1776 b1777
  have b1779 : edgeBlock 12 19 8 512 := joinBlocks b1775 b1778
  have b1780 : edgeBlock 12 19 7 768 := by decide +kernel
  have b1781 : edgeBlock 12 19 7 896 := by decide +kernel
  have b1782 : edgeBlock 12 19 8 768 := joinBlocks b1780 b1781
  have b1783 : edgeBlock 12 19 9 512 := joinBlocks b1779 b1782
  have b1784 : edgeBlock 12 19 10 0 := joinBlocks b1772 b1783
  have b1785 : edgeBlock 12 19 7 1024 := by decide +kernel
  have b1786 : edgeBlock 12 19 7 1152 := by decide +kernel
  have b1787 : edgeBlock 12 19 8 1024 := joinBlocks b1785 b1786
  have b1788 : edgeBlock 12 19 8 1280 := by decide +kernel
  have b1789 : edgeBlock 12 19 9 1024 := joinBlocks b1787 b1788
  have b1790 : edgeBlock 12 19 8 1536 := by decide +kernel
  have b1791 : edgeBlock 12 19 8 1792 := by decide +kernel
  exact ⟨b1784, b1789, b1790, b1791⟩

set_option maxHeartbeats 0 in
private theorem grp56 : seedBlock 1 0 ∧ edgeBlock 10 769 2 0 ∧ edgeBlock 9 11321 0 0 ∧ edgeBlock 8 123737 1 0 := by
  have b1792 : edgeBlock 12 19 9 1536 := joinBlocks grp55.2.2.1 grp55.2.2.2
  have b1793 : edgeBlock 12 19 10 1024 := joinBlocks grp55.2.1 b1792
  have b1794 : edgeBlock 12 19 11 0 := joinBlocks grp55.1 b1793
  have b1795 : edgeBlock 12 19 9 2048 := by decide +kernel
  have b1796 : edgeBlock 12 19 9 2560 := by decide +kernel
  have b1797 : edgeBlock 12 19 10 2048 := joinBlocks b1795 b1796
  have b1798 : edgeBlock 12 19 9 3072 := by decide +kernel
  have b1799 : edgeBlock 12 19 9 3584 := by decide +kernel
  have b1800 : edgeBlock 12 19 10 3072 := joinBlocks b1798 b1799
  have b1801 : edgeBlock 12 19 11 2048 := joinBlocks b1797 b1800
  have b1802 : edgeBlock 12 19 12 0 := joinBlocks b1794 b1801
  have b1803 : edgeBlock 12 19 9 4096 := by decide +kernel
  have b1804 : edgeBlock 12 19 9 4608 := by decide +kernel
  have b1805 : edgeBlock 12 19 10 4096 := joinBlocks b1803 b1804
  have b1806 : edgeBlock 12 19 9 5120 := by decide +kernel
  have b1807 : edgeBlock 12 19 9 5632 := by decide +kernel
  have b1808 : edgeBlock 12 19 10 5120 := joinBlocks b1806 b1807
  have b1809 : edgeBlock 12 19 11 4096 := joinBlocks b1805 b1808
  have b1810 : edgeBlock 12 19 9 6144 := by decide +kernel
  have b1811 : edgeBlock 12 19 9 6656 := by decide +kernel
  have b1812 : edgeBlock 12 19 10 6144 := joinBlocks b1810 b1811
  have b1813 : edgeBlock 12 19 10 7168 := by decide +kernel
  have b1814 : edgeBlock 12 19 11 6144 := joinBlocks b1812 b1813
  have b1815 : edgeBlock 12 19 12 4096 := joinBlocks b1809 b1814
  have b1816 : edgeBlock 12 19 13 0 := joinBlocks b1802 b1815
  have b1817 : passed 13 19 := fromEdges (by decide +kernel) b1816
  have b1818 : seedBlock 0 0 := seedFromChild b1817
  have b1819 : seedBlock 0 1 := by decide +kernel
  have b1820 : seedBlock 1 0 := joinBlocks b1818 b1819
  have b1821 : edgeBlock 10 769 2 0 := by decide +kernel
  have b1822 : edgeBlock 9 11321 0 0 := by decide +kernel
  have b1823 : edgeBlock 8 123737 1 0 := by decide +kernel
  exact ⟨b1820, b1821, b1822, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp57 : edgeBlock 9 11321 2 0 ∧ edgeBlock 9 11321 1 4 ∧ edgeBlock 8 151517 0 0 ∧ edgeBlock 8 151517 0 1 := by
  have b1824 : edgeBlock 8 123737 1 2 := by decide +kernel
  have b1825 : edgeBlock 8 123737 2 0 := joinBlocks grp56.2.2.2 b1824
  have b1826 : edgeBlock 8 123737 2 4 := by decide +kernel
  have b1827 : edgeBlock 8 123737 3 0 := joinBlocks b1825 b1826
  have b1828 : edgeBlock 8 123737 3 8 := by decide +kernel
  have b1829 : edgeBlock 8 123737 4 0 := joinBlocks b1827 b1828
  have b1830 : edgeBlock 8 123737 4 16 := by decide +kernel
  have b1831 : edgeBlock 8 123737 5 0 := joinBlocks b1829 b1830
  have b1832 : edgeBlock 8 123737 5 32 := by decide +kernel
  have b1833 : edgeBlock 8 123737 6 0 := joinBlocks b1831 b1832
  have b1834 : edgeBlock 8 123737 6 64 := by decide +kernel
  have b1835 : edgeBlock 8 123737 7 0 := joinBlocks b1833 b1834
  have b1836 : edgeBlock 8 123737 7 128 := by decide +kernel
  have b1837 : edgeBlock 8 123737 8 0 := joinBlocks b1835 b1836
  have b1838 : edgeBlock 8 123737 8 256 := by decide +kernel
  have b1839 : edgeBlock 8 123737 9 0 := joinBlocks b1837 b1838
  have b1840 : passed 9 123737 := fromEdges (by decide +kernel) b1839
  have b1841 : edgeBlock 9 11321 0 1 := fromChild (p := 123737) (by decide +kernel) b1840
  have b1842 : edgeBlock 9 11321 1 0 := joinBlocks grp56.2.2.1 b1841
  have b1843 : edgeBlock 9 11321 1 2 := by decide +kernel
  have b1844 : edgeBlock 9 11321 2 0 := joinBlocks b1842 b1843
  have b1845 : edgeBlock 9 11321 1 4 := by decide +kernel
  have b1846 : edgeBlock 7 569117 5 0 := by decide +kernel
  have b1847 : edgeBlock 7 569117 5 32 := by decide +kernel
  have b1848 : edgeBlock 7 569117 6 0 := joinBlocks b1846 b1847
  have b1849 : edgeBlock 7 569117 6 64 := by decide +kernel
  have b1850 : edgeBlock 7 569117 7 0 := joinBlocks b1848 b1849
  have b1851 : edgeBlock 7 569117 7 128 := by decide +kernel
  have b1852 : edgeBlock 7 569117 8 0 := joinBlocks b1850 b1851
  have b1853 : passed 8 569117 := fromEdges (by decide +kernel) b1852
  have b1854 : edgeBlock 8 151517 0 0 := fromChild (p := 569117) (by decide +kernel) b1853
  have b1855 : edgeBlock 8 151517 0 1 := by decide +kernel
  exact ⟨b1844, b1845, b1854, b1855⟩

set_option maxHeartbeats 0 in
private theorem grp58 : edgeBlock 9 11321 8 0 ∧ edgeBlock 9 11321 8 256 := by
  have b1856 : edgeBlock 8 151517 1 0 := joinBlocks grp57.2.2.1 grp57.2.2.2
  have b1857 : edgeBlock 8 151517 1 2 := by decide +kernel
  have b1858 : edgeBlock 8 151517 2 0 := joinBlocks b1856 b1857
  have b1859 : edgeBlock 8 151517 2 4 := by decide +kernel
  have b1860 : edgeBlock 8 151517 3 0 := joinBlocks b1858 b1859
  have b1861 : edgeBlock 8 151517 3 8 := by decide +kernel
  have b1862 : edgeBlock 8 151517 4 0 := joinBlocks b1860 b1861
  have b1863 : edgeBlock 8 151517 4 16 := by decide +kernel
  have b1864 : edgeBlock 8 151517 5 0 := joinBlocks b1862 b1863
  have b1865 : edgeBlock 8 151517 5 32 := by decide +kernel
  have b1866 : edgeBlock 8 151517 6 0 := joinBlocks b1864 b1865
  have b1867 : edgeBlock 8 151517 6 64 := by decide +kernel
  have b1868 : edgeBlock 8 151517 7 0 := joinBlocks b1866 b1867
  have b1869 : edgeBlock 8 151517 7 128 := by decide +kernel
  have b1870 : edgeBlock 8 151517 8 0 := joinBlocks b1868 b1869
  have b1871 : passed 9 151517 := fromEdges (by decide +kernel) b1870
  have b1872 : edgeBlock 9 11321 0 6 := fromChild (p := 151517) (by decide +kernel) b1871
  have b1873 : edgeBlock 9 11321 0 7 := by decide +kernel
  have b1874 : edgeBlock 9 11321 1 6 := joinBlocks b1872 b1873
  have b1875 : edgeBlock 9 11321 2 4 := joinBlocks grp57.2.1 b1874
  have b1876 : edgeBlock 9 11321 3 0 := joinBlocks grp57.1 b1875
  have b1877 : edgeBlock 9 11321 3 8 := by decide +kernel
  have b1878 : edgeBlock 9 11321 4 0 := joinBlocks b1876 b1877
  have b1879 : edgeBlock 9 11321 4 16 := by decide +kernel
  have b1880 : edgeBlock 9 11321 5 0 := joinBlocks b1878 b1879
  have b1881 : edgeBlock 9 11321 5 32 := by decide +kernel
  have b1882 : edgeBlock 9 11321 6 0 := joinBlocks b1880 b1881
  have b1883 : edgeBlock 9 11321 6 64 := by decide +kernel
  have b1884 : edgeBlock 9 11321 7 0 := joinBlocks b1882 b1883
  have b1885 : edgeBlock 9 11321 7 128 := by decide +kernel
  have b1886 : edgeBlock 9 11321 8 0 := joinBlocks b1884 b1885
  have b1887 : edgeBlock 9 11321 8 256 := by decide +kernel
  exact ⟨b1886, b1887⟩

set_option maxHeartbeats 0 in
private theorem grp59 : edgeBlock 10 769 7 0 ∧ edgeBlock 10 769 6 128 ∧ edgeBlock 10 769 6 192 := by
  have b1888 : edgeBlock 9 11321 9 0 := joinBlocks grp58.1 grp58.2
  have b1889 : edgeBlock 9 11321 9 512 := by decide +kernel
  have b1890 : edgeBlock 9 11321 10 0 := joinBlocks b1888 b1889
  have b1891 : passed 10 11321 := fromEdges (by decide +kernel) b1890
  have b1892 : edgeBlock 10 769 0 4 := fromChild (p := 11321) (by decide +kernel) b1891
  have b1893 : edgeBlock 10 769 0 5 := by decide +kernel
  have b1894 : edgeBlock 10 769 1 4 := joinBlocks b1892 b1893
  have b1895 : edgeBlock 10 769 1 6 := by decide +kernel
  have b1896 : edgeBlock 10 769 2 4 := joinBlocks b1894 b1895
  have b1897 : edgeBlock 10 769 3 0 := joinBlocks grp56.2.1 b1896
  have b1898 : edgeBlock 10 769 2 8 := by decide +kernel
  have b1899 : edgeBlock 10 769 1 12 := by decide +kernel
  have b1900 : edgeBlock 10 769 1 14 := by decide +kernel
  have b1901 : edgeBlock 10 769 2 12 := joinBlocks b1899 b1900
  have b1902 : edgeBlock 10 769 3 8 := joinBlocks b1898 b1901
  have b1903 : edgeBlock 10 769 4 0 := joinBlocks b1897 b1902
  have b1904 : edgeBlock 10 769 3 16 := by decide +kernel
  have b1905 : edgeBlock 10 769 3 24 := by decide +kernel
  have b1906 : edgeBlock 10 769 4 16 := joinBlocks b1904 b1905
  have b1907 : edgeBlock 10 769 5 0 := joinBlocks b1903 b1906
  have b1908 : edgeBlock 10 769 4 32 := by decide +kernel
  have b1909 : edgeBlock 10 769 4 48 := by decide +kernel
  have b1910 : edgeBlock 10 769 5 32 := joinBlocks b1908 b1909
  have b1911 : edgeBlock 10 769 6 0 := joinBlocks b1907 b1910
  have b1912 : edgeBlock 10 769 4 64 := by decide +kernel
  have b1913 : edgeBlock 10 769 4 80 := by decide +kernel
  have b1914 : edgeBlock 10 769 5 64 := joinBlocks b1912 b1913
  have b1915 : edgeBlock 10 769 5 96 := by decide +kernel
  have b1916 : edgeBlock 10 769 6 64 := joinBlocks b1914 b1915
  have b1917 : edgeBlock 10 769 7 0 := joinBlocks b1911 b1916
  have b1918 : edgeBlock 10 769 6 128 := by decide +kernel
  have b1919 : edgeBlock 10 769 6 192 := by decide +kernel
  exact ⟨b1917, b1918, b1919⟩

set_option maxHeartbeats 0 in
private theorem grp60 : edgeBlock 11 103 0 0 ∧ edgeBlock 10 557 1 0 ∧ edgeBlock 10 557 0 2 ∧ edgeBlock 6 524599 4 0 ∧ edgeBlock 6 524599 4 16 := by
  have b1920 : edgeBlock 10 769 7 128 := joinBlocks grp59.2.1 grp59.2.2
  have b1921 : edgeBlock 10 769 8 0 := joinBlocks grp59.1 b1920
  have b1922 : edgeBlock 10 769 7 256 := by decide +kernel
  have b1923 : edgeBlock 10 769 7 384 := by decide +kernel
  have b1924 : edgeBlock 10 769 8 256 := joinBlocks b1922 b1923
  have b1925 : edgeBlock 10 769 9 0 := joinBlocks b1921 b1924
  have b1926 : edgeBlock 10 769 9 512 := by decide +kernel
  have b1927 : edgeBlock 10 769 10 0 := joinBlocks b1925 b1926
  have b1928 : edgeBlock 10 769 9 1024 := by decide +kernel
  have b1929 : edgeBlock 10 769 9 1536 := by decide +kernel
  have b1930 : edgeBlock 10 769 10 1024 := joinBlocks b1928 b1929
  have b1931 : edgeBlock 10 769 11 0 := joinBlocks b1927 b1930
  have b1932 : edgeBlock 10 769 10 2048 := by decide +kernel
  have b1933 : edgeBlock 10 769 10 3072 := by decide +kernel
  have b1934 : edgeBlock 10 769 11 2048 := joinBlocks b1932 b1933
  have b1935 : edgeBlock 10 769 12 0 := joinBlocks b1931 b1934
  have b1936 : passed 11 769 := fromEdges (by decide +kernel) b1935
  have b1937 : edgeBlock 11 103 0 0 := fromChild (p := 769) (by decide +kernel) b1936
  have b1938 : edgeBlock 10 557 1 0 := by decide +kernel
  have b1939 : edgeBlock 10 557 0 2 := by decide +kernel
  have b1940 : edgeBlock 6 524599 2 0 := by decide +kernel
  have b1941 : edgeBlock 6 524599 2 4 := by decide +kernel
  have b1942 : edgeBlock 6 524599 3 0 := joinBlocks b1940 b1941
  have b1943 : edgeBlock 6 524599 3 8 := by decide +kernel
  have b1944 : edgeBlock 6 524599 4 0 := joinBlocks b1942 b1943
  have b1945 : edgeBlock 6 524599 1 16 := by decide +kernel
  have b1946 : edgeBlock 6 524599 1 18 := by decide +kernel
  have b1947 : edgeBlock 6 524599 2 16 := joinBlocks b1945 b1946
  have b1948 : edgeBlock 6 524599 2 20 := by decide +kernel
  have b1949 : edgeBlock 6 524599 3 16 := joinBlocks b1947 b1948
  have b1950 : edgeBlock 6 524599 3 24 := by decide +kernel
  have b1951 : edgeBlock 6 524599 4 16 := joinBlocks b1949 b1950
  exact ⟨b1937, b1938, b1939, b1944, b1951⟩

set_option maxHeartbeats 0 in
private theorem grp61 : edgeBlock 7 193741 8 0 ∧ edgeBlock 7 193741 8 256 := by
  have b1952 : edgeBlock 6 524599 5 0 := joinBlocks grp60.2.2.2.1 grp60.2.2.2.2
  have b1953 : edgeBlock 6 524599 5 32 := by decide +kernel
  have b1954 : edgeBlock 6 524599 6 0 := joinBlocks b1952 b1953
  have b1955 : edgeBlock 6 524599 6 64 := by decide +kernel
  have b1956 : edgeBlock 6 524599 7 0 := joinBlocks b1954 b1955
  have b1957 : edgeBlock 6 524599 7 128 := by decide +kernel
  have b1958 : edgeBlock 6 524599 8 0 := joinBlocks b1956 b1957
  have b1959 : edgeBlock 6 524599 8 256 := by decide +kernel
  have b1960 : edgeBlock 6 524599 9 0 := joinBlocks b1958 b1959
  have b1961 : edgeBlock 6 524599 9 512 := by decide +kernel
  have b1962 : edgeBlock 6 524599 10 0 := joinBlocks b1960 b1961
  have b1963 : passed 7 524599 := fromEdges (by decide +kernel) b1962
  have b1964 : edgeBlock 7 193741 0 0 := fromChild (p := 524599) (by decide +kernel) b1963
  have b1965 : edgeBlock 7 193741 0 1 := by decide +kernel
  have b1966 : edgeBlock 7 193741 1 0 := joinBlocks b1964 b1965
  have b1967 : edgeBlock 7 193741 1 2 := by decide +kernel
  have b1968 : edgeBlock 7 193741 2 0 := joinBlocks b1966 b1967
  have b1969 : edgeBlock 7 193741 2 4 := by decide +kernel
  have b1970 : edgeBlock 7 193741 3 0 := joinBlocks b1968 b1969
  have b1971 : edgeBlock 7 193741 3 8 := by decide +kernel
  have b1972 : edgeBlock 7 193741 4 0 := joinBlocks b1970 b1971
  have b1973 : edgeBlock 7 193741 3 16 := by decide +kernel
  have b1974 : edgeBlock 7 193741 3 24 := by decide +kernel
  have b1975 : edgeBlock 7 193741 4 16 := joinBlocks b1973 b1974
  have b1976 : edgeBlock 7 193741 5 0 := joinBlocks b1972 b1975
  have b1977 : edgeBlock 7 193741 5 32 := by decide +kernel
  have b1978 : edgeBlock 7 193741 6 0 := joinBlocks b1976 b1977
  have b1979 : edgeBlock 7 193741 6 64 := by decide +kernel
  have b1980 : edgeBlock 7 193741 7 0 := joinBlocks b1978 b1979
  have b1981 : edgeBlock 7 193741 7 128 := by decide +kernel
  have b1982 : edgeBlock 7 193741 8 0 := joinBlocks b1980 b1981
  have b1983 : edgeBlock 7 193741 8 256 := by decide +kernel
  exact ⟨b1982, b1983⟩

set_option maxHeartbeats 0 in
private theorem grp62 : edgeBlock 8 36697 2 0 ∧ edgeBlock 7 331543 7 0 := by
  have b1984 : edgeBlock 7 193741 9 0 := joinBlocks grp61.1 grp61.2
  have b1985 : edgeBlock 7 193741 9 512 := by decide +kernel
  have b1986 : edgeBlock 7 193741 10 0 := joinBlocks b1984 b1985
  have b1987 : passed 8 193741 := fromEdges (by decide +kernel) b1986
  have b1988 : edgeBlock 8 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b1987
  have b1989 : edgeBlock 7 252767 4 0 := by decide +kernel
  have b1990 : edgeBlock 7 252767 4 16 := by decide +kernel
  have b1991 : edgeBlock 7 252767 5 0 := joinBlocks b1989 b1990
  have b1992 : edgeBlock 7 252767 5 32 := by decide +kernel
  have b1993 : edgeBlock 7 252767 6 0 := joinBlocks b1991 b1992
  have b1994 : edgeBlock 7 252767 6 64 := by decide +kernel
  have b1995 : edgeBlock 7 252767 7 0 := joinBlocks b1993 b1994
  have b1996 : edgeBlock 7 252767 7 128 := by decide +kernel
  have b1997 : edgeBlock 7 252767 8 0 := joinBlocks b1995 b1996
  have b1998 : edgeBlock 7 252767 8 256 := by decide +kernel
  have b1999 : edgeBlock 7 252767 9 0 := joinBlocks b1997 b1998
  have b2000 : edgeBlock 7 252767 9 512 := by decide +kernel
  have b2001 : edgeBlock 7 252767 10 0 := joinBlocks b1999 b2000
  have b2002 : passed 8 252767 := fromEdges (by decide +kernel) b2001
  have b2003 : edgeBlock 8 36697 0 1 := fromChild (p := 252767) (by decide +kernel) b2002
  have b2004 : edgeBlock 8 36697 1 0 := joinBlocks b1988 b2003
  have b2005 : edgeBlock 8 36697 1 2 := by decide +kernel
  have b2006 : edgeBlock 8 36697 2 0 := joinBlocks b2004 b2005
  have b2007 : edgeBlock 7 331543 3 0 := by decide +kernel
  have b2008 : edgeBlock 7 331543 3 8 := by decide +kernel
  have b2009 : edgeBlock 7 331543 4 0 := joinBlocks b2007 b2008
  have b2010 : edgeBlock 7 331543 4 16 := by decide +kernel
  have b2011 : edgeBlock 7 331543 5 0 := joinBlocks b2009 b2010
  have b2012 : edgeBlock 7 331543 5 32 := by decide +kernel
  have b2013 : edgeBlock 7 331543 6 0 := joinBlocks b2011 b2012
  have b2014 : edgeBlock 7 331543 6 64 := by decide +kernel
  have b2015 : edgeBlock 7 331543 7 0 := joinBlocks b2013 b2014
  exact ⟨b2006, b2015⟩

set_option maxHeartbeats 0 in
private theorem grp63 : edgeBlock 9 7933 2 0 ∧ edgeBlock 9 7933 2 4 := by
  have b2016 : edgeBlock 7 331543 7 128 := by decide +kernel
  have b2017 : edgeBlock 7 331543 8 0 := joinBlocks grp62.2 b2016
  have b2018 : edgeBlock 7 331543 8 256 := by decide +kernel
  have b2019 : edgeBlock 7 331543 9 0 := joinBlocks b2017 b2018
  have b2020 : passed 8 331543 := fromEdges (by decide +kernel) b2019
  have b2021 : edgeBlock 8 36697 0 4 := fromChild (p := 331543) (by decide +kernel) b2020
  have b2022 : edgeBlock 8 36697 0 5 := by decide +kernel
  have b2023 : edgeBlock 8 36697 1 4 := joinBlocks b2021 b2022
  have b2024 : edgeBlock 8 36697 1 6 := by decide +kernel
  have b2025 : edgeBlock 8 36697 2 4 := joinBlocks b2023 b2024
  have b2026 : edgeBlock 8 36697 3 0 := joinBlocks grp62.1 b2025
  have b2027 : edgeBlock 8 36697 3 8 := by decide +kernel
  have b2028 : edgeBlock 8 36697 4 0 := joinBlocks b2026 b2027
  have b2029 : edgeBlock 8 36697 4 16 := by decide +kernel
  have b2030 : edgeBlock 8 36697 5 0 := joinBlocks b2028 b2029
  have b2031 : edgeBlock 8 36697 5 32 := by decide +kernel
  have b2032 : edgeBlock 8 36697 6 0 := joinBlocks b2030 b2031
  have b2033 : edgeBlock 8 36697 6 64 := by decide +kernel
  have b2034 : edgeBlock 8 36697 7 0 := joinBlocks b2032 b2033
  have b2035 : edgeBlock 8 36697 7 128 := by decide +kernel
  have b2036 : edgeBlock 8 36697 8 0 := joinBlocks b2034 b2035
  have b2037 : edgeBlock 8 36697 8 256 := by decide +kernel
  have b2038 : edgeBlock 8 36697 9 0 := joinBlocks b2036 b2037
  have b2039 : edgeBlock 8 36697 9 512 := by decide +kernel
  have b2040 : edgeBlock 8 36697 10 0 := joinBlocks b2038 b2039
  have b2041 : passed 9 36697 := fromEdges (by decide +kernel) b2040
  have b2042 : edgeBlock 9 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b2041
  have b2043 : edgeBlock 9 7933 0 1 := by decide +kernel
  have b2044 : edgeBlock 9 7933 1 0 := joinBlocks b2042 b2043
  have b2045 : edgeBlock 9 7933 1 2 := by decide +kernel
  have b2046 : edgeBlock 9 7933 2 0 := joinBlocks b2044 b2045
  have b2047 : edgeBlock 9 7933 2 4 := by decide +kernel
  exact ⟨b2046, b2047⟩

set_option maxHeartbeats 0 in
private theorem grp64 : edgeBlock 9 7933 3 0 ∧ edgeBlock 9 7933 2 8 ∧ edgeBlock 8 152839 5 0 ∧ edgeBlock 8 152839 5 32 := by
  have b2048 : edgeBlock 9 7933 3 0 := joinBlocks grp63.1 grp63.2
  have b2049 : edgeBlock 9 7933 1 8 := by decide +kernel
  have b2050 : edgeBlock 8 177539 1 0 := by decide +kernel
  have b2051 : edgeBlock 8 177539 0 2 := by decide +kernel
  have b2052 : edgeBlock 7 1091191 6 0 := by decide +kernel
  have b2053 : edgeBlock 7 1091191 6 64 := by decide +kernel
  have b2054 : edgeBlock 7 1091191 7 0 := joinBlocks b2052 b2053
  have b2055 : passed 8 1091191 := fromEdges (by decide +kernel) b2054
  have b2056 : edgeBlock 8 177539 0 3 := fromChild (p := 1091191) (by decide +kernel) b2055
  have b2057 : edgeBlock 8 177539 1 2 := joinBlocks b2051 b2056
  have b2058 : edgeBlock 8 177539 2 0 := joinBlocks b2050 b2057
  have b2059 : edgeBlock 8 177539 2 4 := by decide +kernel
  have b2060 : edgeBlock 8 177539 3 0 := joinBlocks b2058 b2059
  have b2061 : edgeBlock 8 177539 3 8 := by decide +kernel
  have b2062 : edgeBlock 8 177539 4 0 := joinBlocks b2060 b2061
  have b2063 : edgeBlock 8 177539 4 16 := by decide +kernel
  have b2064 : edgeBlock 8 177539 5 0 := joinBlocks b2062 b2063
  have b2065 : edgeBlock 8 177539 5 32 := by decide +kernel
  have b2066 : edgeBlock 8 177539 6 0 := joinBlocks b2064 b2065
  have b2067 : edgeBlock 8 177539 6 64 := by decide +kernel
  have b2068 : edgeBlock 8 177539 7 0 := joinBlocks b2066 b2067
  have b2069 : edgeBlock 8 177539 7 128 := by decide +kernel
  have b2070 : edgeBlock 8 177539 8 0 := joinBlocks b2068 b2069
  have b2071 : passed 9 177539 := fromEdges (by decide +kernel) b2070
  have b2072 : edgeBlock 9 7933 0 10 := fromChild (p := 177539) (by decide +kernel) b2071
  have b2073 : edgeBlock 9 7933 0 11 := by decide +kernel
  have b2074 : edgeBlock 9 7933 1 10 := joinBlocks b2072 b2073
  have b2075 : edgeBlock 9 7933 2 8 := joinBlocks b2049 b2074
  have b2076 : edgeBlock 8 152839 4 0 := by decide +kernel
  have b2077 : edgeBlock 8 152839 4 16 := by decide +kernel
  have b2078 : edgeBlock 8 152839 5 0 := joinBlocks b2076 b2077
  have b2079 : edgeBlock 8 152839 5 32 := by decide +kernel
  exact ⟨b2048, b2075, b2078, b2079⟩

set_option maxHeartbeats 0 in
private theorem grp65 : edgeBlock 10 557 2 0 ∧ edgeBlock 8 25453 2 0 := by
  have b2080 : edgeBlock 8 152839 6 0 := joinBlocks grp64.2.2.1 grp64.2.2.2
  have b2081 : edgeBlock 8 152839 6 64 := by decide +kernel
  have b2082 : edgeBlock 8 152839 7 0 := joinBlocks b2080 b2081
  have b2083 : edgeBlock 8 152839 7 128 := by decide +kernel
  have b2084 : edgeBlock 8 152839 8 0 := joinBlocks b2082 b2083
  have b2085 : passed 9 152839 := fromEdges (by decide +kernel) b2084
  have b2086 : edgeBlock 9 7933 0 12 := fromChild (p := 152839) (by decide +kernel) b2085
  have b2087 : edgeBlock 9 7933 0 13 := by decide +kernel
  have b2088 : edgeBlock 9 7933 1 12 := joinBlocks b2086 b2087
  have b2089 : edgeBlock 9 7933 1 14 := by decide +kernel
  have b2090 : edgeBlock 9 7933 2 12 := joinBlocks b2088 b2089
  have b2091 : edgeBlock 9 7933 3 8 := joinBlocks grp64.2.1 b2090
  have b2092 : edgeBlock 9 7933 4 0 := joinBlocks grp64.1 b2091
  have b2093 : edgeBlock 9 7933 4 16 := by decide +kernel
  have b2094 : edgeBlock 9 7933 5 0 := joinBlocks b2092 b2093
  have b2095 : edgeBlock 9 7933 5 32 := by decide +kernel
  have b2096 : edgeBlock 9 7933 6 0 := joinBlocks b2094 b2095
  have b2097 : edgeBlock 9 7933 6 64 := by decide +kernel
  have b2098 : edgeBlock 9 7933 7 0 := joinBlocks b2096 b2097
  have b2099 : edgeBlock 9 7933 7 128 := by decide +kernel
  have b2100 : edgeBlock 9 7933 8 0 := joinBlocks b2098 b2099
  have b2101 : edgeBlock 9 7933 8 256 := by decide +kernel
  have b2102 : edgeBlock 9 7933 9 0 := joinBlocks b2100 b2101
  have b2103 : edgeBlock 9 7933 9 512 := by decide +kernel
  have b2104 : edgeBlock 9 7933 10 0 := joinBlocks b2102 b2103
  have b2105 : edgeBlock 9 7933 10 1024 := by decide +kernel
  have b2106 : edgeBlock 9 7933 11 0 := joinBlocks b2104 b2105
  have b2107 : passed 10 7933 := fromEdges (by decide +kernel) b2106
  have b2108 : edgeBlock 10 557 0 3 := fromChild (p := 7933) (by decide +kernel) b2107
  have b2109 : edgeBlock 10 557 1 2 := joinBlocks grp60.2.2.1 b2108
  have b2110 : edgeBlock 10 557 2 0 := joinBlocks grp60.2.1 b2109
  have b2111 : edgeBlock 8 25453 2 0 := by decide +kernel
  exact ⟨b2110, b2111⟩

set_option maxHeartbeats 0 in
private theorem grp66 : edgeBlock 8 25453 8 0 := by
  have b2112 : edgeBlock 8 25453 1 4 := by decide +kernel
  have b2113 : edgeBlock 7 385739 3 0 := by decide +kernel
  have b2114 : edgeBlock 7 385739 3 8 := by decide +kernel
  have b2115 : edgeBlock 7 385739 4 0 := joinBlocks b2113 b2114
  have b2116 : edgeBlock 7 385739 4 16 := by decide +kernel
  have b2117 : edgeBlock 7 385739 5 0 := joinBlocks b2115 b2116
  have b2118 : edgeBlock 7 385739 5 32 := by decide +kernel
  have b2119 : edgeBlock 7 385739 6 0 := joinBlocks b2117 b2118
  have b2120 : edgeBlock 7 385739 6 64 := by decide +kernel
  have b2121 : edgeBlock 7 385739 7 0 := joinBlocks b2119 b2120
  have b2122 : edgeBlock 7 385739 7 128 := by decide +kernel
  have b2123 : edgeBlock 7 385739 8 0 := joinBlocks b2121 b2122
  have b2124 : edgeBlock 7 385739 8 256 := by decide +kernel
  have b2125 : edgeBlock 7 385739 9 0 := joinBlocks b2123 b2124
  have b2126 : passed 8 385739 := fromEdges (by decide +kernel) b2125
  have b2127 : edgeBlock 8 25453 0 6 := fromChild (p := 385739) (by decide +kernel) b2126
  have b2128 : edgeBlock 8 25453 0 7 := by decide +kernel
  have b2129 : edgeBlock 8 25453 1 6 := joinBlocks b2127 b2128
  have b2130 : edgeBlock 8 25453 2 4 := joinBlocks b2112 b2129
  have b2131 : edgeBlock 8 25453 3 0 := joinBlocks grp65.2 b2130
  have b2132 : edgeBlock 8 25453 3 8 := by decide +kernel
  have b2133 : edgeBlock 8 25453 4 0 := joinBlocks b2131 b2132
  have b2134 : edgeBlock 8 25453 3 16 := by decide +kernel
  have b2135 : edgeBlock 8 25453 3 24 := by decide +kernel
  have b2136 : edgeBlock 8 25453 4 16 := joinBlocks b2134 b2135
  have b2137 : edgeBlock 8 25453 5 0 := joinBlocks b2133 b2136
  have b2138 : edgeBlock 8 25453 5 32 := by decide +kernel
  have b2139 : edgeBlock 8 25453 6 0 := joinBlocks b2137 b2138
  have b2140 : edgeBlock 8 25453 6 64 := by decide +kernel
  have b2141 : edgeBlock 8 25453 7 0 := joinBlocks b2139 b2140
  have b2142 : edgeBlock 8 25453 7 128 := by decide +kernel
  have b2143 : edgeBlock 8 25453 8 0 := joinBlocks b2141 b2142
  exact b2143

set_option maxHeartbeats 0 in
private theorem grp67 : edgeBlock 9 4679 4 0 ∧ edgeBlock 9 4679 2 16 ∧ edgeBlock 9 4679 0 20 ∧ edgeBlock 8 148331 6 0 ∧ edgeBlock 8 148331 6 64 := by
  have b2144 : edgeBlock 8 25453 8 256 := by decide +kernel
  have b2145 : edgeBlock 8 25453 9 0 := joinBlocks grp66 b2144
  have b2146 : edgeBlock 8 25453 9 512 := by decide +kernel
  have b2147 : edgeBlock 8 25453 10 0 := joinBlocks b2145 b2146
  have b2148 : edgeBlock 8 25453 10 1024 := by decide +kernel
  have b2149 : edgeBlock 8 25453 11 0 := joinBlocks b2147 b2148
  have b2150 : passed 9 25453 := fromEdges (by decide +kernel) b2149
  have b2151 : edgeBlock 9 4679 0 0 := fromChild (p := 25453) (by decide +kernel) b2150
  have b2152 : edgeBlock 9 4679 0 1 := by decide +kernel
  have b2153 : edgeBlock 9 4679 1 0 := joinBlocks b2151 b2152
  have b2154 : edgeBlock 9 4679 1 2 := by decide +kernel
  have b2155 : edgeBlock 9 4679 2 0 := joinBlocks b2153 b2154
  have b2156 : edgeBlock 9 4679 2 4 := by decide +kernel
  have b2157 : edgeBlock 9 4679 3 0 := joinBlocks b2155 b2156
  have b2158 : edgeBlock 9 4679 0 8 := by decide +kernel
  have b2159 : edgeBlock 8 68683 8 0 := by decide +kernel
  have b2160 : edgeBlock 8 68683 8 256 := by decide +kernel
  have b2161 : edgeBlock 8 68683 9 0 := joinBlocks b2159 b2160
  have b2162 : passed 9 68683 := fromEdges (by decide +kernel) b2161
  have b2163 : edgeBlock 9 4679 0 9 := fromChild (p := 68683) (by decide +kernel) b2162
  have b2164 : edgeBlock 9 4679 1 8 := joinBlocks b2158 b2163
  have b2165 : edgeBlock 9 4679 1 10 := by decide +kernel
  have b2166 : edgeBlock 9 4679 2 8 := joinBlocks b2164 b2165
  have b2167 : edgeBlock 9 4679 2 12 := by decide +kernel
  have b2168 : edgeBlock 9 4679 3 8 := joinBlocks b2166 b2167
  have b2169 : edgeBlock 9 4679 4 0 := joinBlocks b2157 b2168
  have b2170 : edgeBlock 9 4679 2 16 := by decide +kernel
  have b2171 : edgeBlock 9 4679 0 20 := by decide +kernel
  have b2172 : edgeBlock 8 148331 5 0 := by decide +kernel
  have b2173 : edgeBlock 8 148331 5 32 := by decide +kernel
  have b2174 : edgeBlock 8 148331 6 0 := joinBlocks b2172 b2173
  have b2175 : edgeBlock 8 148331 6 64 := by decide +kernel
  exact ⟨b2169, b2170, b2171, b2174, b2175⟩

set_option maxHeartbeats 0 in
private theorem grp68 : edgeBlock 10 557 1 4 ∧ edgeBlock 10 557 0 6 ∧ edgeBlock 9 15013 1 0 := by
  have b2176 : edgeBlock 8 148331 7 0 := joinBlocks grp67.2.2.2.1 grp67.2.2.2.2
  have b2177 : edgeBlock 8 148331 7 128 := by decide +kernel
  have b2178 : edgeBlock 8 148331 8 0 := joinBlocks b2176 b2177
  have b2179 : passed 9 148331 := fromEdges (by decide +kernel) b2178
  have b2180 : edgeBlock 9 4679 0 21 := fromChild (p := 148331) (by decide +kernel) b2179
  have b2181 : edgeBlock 9 4679 1 20 := joinBlocks grp67.2.2.1 b2180
  have b2182 : edgeBlock 9 4679 1 22 := by decide +kernel
  have b2183 : edgeBlock 9 4679 2 20 := joinBlocks b2181 b2182
  have b2184 : edgeBlock 9 4679 3 16 := joinBlocks grp67.2.1 b2183
  have b2185 : edgeBlock 9 4679 3 24 := by decide +kernel
  have b2186 : edgeBlock 9 4679 4 16 := joinBlocks b2184 b2185
  have b2187 : edgeBlock 9 4679 5 0 := joinBlocks grp67.1 b2186
  have b2188 : edgeBlock 9 4679 4 32 := by decide +kernel
  have b2189 : edgeBlock 9 4679 4 48 := by decide +kernel
  have b2190 : edgeBlock 9 4679 5 32 := joinBlocks b2188 b2189
  have b2191 : edgeBlock 9 4679 6 0 := joinBlocks b2187 b2190
  have b2192 : edgeBlock 9 4679 6 64 := by decide +kernel
  have b2193 : edgeBlock 9 4679 7 0 := joinBlocks b2191 b2192
  have b2194 : edgeBlock 9 4679 7 128 := by decide +kernel
  have b2195 : edgeBlock 9 4679 8 0 := joinBlocks b2193 b2194
  have b2196 : edgeBlock 9 4679 8 256 := by decide +kernel
  have b2197 : edgeBlock 9 4679 9 0 := joinBlocks b2195 b2196
  have b2198 : edgeBlock 9 4679 9 512 := by decide +kernel
  have b2199 : edgeBlock 9 4679 10 0 := joinBlocks b2197 b2198
  have b2200 : edgeBlock 9 4679 10 1024 := by decide +kernel
  have b2201 : edgeBlock 9 4679 11 0 := joinBlocks b2199 b2200
  have b2202 : passed 10 4679 := fromEdges (by decide +kernel) b2201
  have b2203 : edgeBlock 10 557 0 4 := fromChild (p := 4679) (by decide +kernel) b2202
  have b2204 : edgeBlock 10 557 0 5 := by decide +kernel
  have b2205 : edgeBlock 10 557 1 4 := joinBlocks b2203 b2204
  have b2206 : edgeBlock 10 557 0 6 := by decide +kernel
  have b2207 : edgeBlock 9 15013 1 0 := by decide +kernel
  exact ⟨b2205, b2206, b2207⟩

set_option maxHeartbeats 0 in
private theorem grp69 : edgeBlock 9 15013 2 0 ∧ edgeBlock 9 15013 0 4 ∧ edgeBlock 9 15013 0 5 := by
  have b2208 : edgeBlock 9 15013 0 2 := by decide +kernel
  have b2209 : edgeBlock 8 238213 4 0 := by decide +kernel
  have b2210 : edgeBlock 8 238213 4 16 := by decide +kernel
  have b2211 : edgeBlock 8 238213 5 0 := joinBlocks b2209 b2210
  have b2212 : edgeBlock 8 238213 5 32 := by decide +kernel
  have b2213 : edgeBlock 8 238213 6 0 := joinBlocks b2211 b2212
  have b2214 : edgeBlock 8 238213 6 64 := by decide +kernel
  have b2215 : edgeBlock 8 238213 7 0 := joinBlocks b2213 b2214
  have b2216 : edgeBlock 8 238213 7 128 := by decide +kernel
  have b2217 : edgeBlock 8 238213 8 0 := joinBlocks b2215 b2216
  have b2218 : passed 9 238213 := fromEdges (by decide +kernel) b2217
  have b2219 : edgeBlock 9 15013 0 3 := fromChild (p := 238213) (by decide +kernel) b2218
  have b2220 : edgeBlock 9 15013 1 2 := joinBlocks b2208 b2219
  have b2221 : edgeBlock 9 15013 2 0 := joinBlocks grp68.2.2 b2220
  have b2222 : edgeBlock 8 137597 1 0 := by decide +kernel
  have b2223 : edgeBlock 8 137597 1 2 := by decide +kernel
  have b2224 : edgeBlock 8 137597 2 0 := joinBlocks b2222 b2223
  have b2225 : edgeBlock 8 137597 2 4 := by decide +kernel
  have b2226 : edgeBlock 8 137597 3 0 := joinBlocks b2224 b2225
  have b2227 : edgeBlock 8 137597 3 8 := by decide +kernel
  have b2228 : edgeBlock 8 137597 4 0 := joinBlocks b2226 b2227
  have b2229 : edgeBlock 8 137597 4 16 := by decide +kernel
  have b2230 : edgeBlock 8 137597 5 0 := joinBlocks b2228 b2229
  have b2231 : edgeBlock 8 137597 5 32 := by decide +kernel
  have b2232 : edgeBlock 8 137597 6 0 := joinBlocks b2230 b2231
  have b2233 : edgeBlock 8 137597 6 64 := by decide +kernel
  have b2234 : edgeBlock 8 137597 7 0 := joinBlocks b2232 b2233
  have b2235 : edgeBlock 8 137597 7 128 := by decide +kernel
  have b2236 : edgeBlock 8 137597 8 0 := joinBlocks b2234 b2235
  have b2237 : passed 9 137597 := fromEdges (by decide +kernel) b2236
  have b2238 : edgeBlock 9 15013 0 4 := fromChild (p := 137597) (by decide +kernel) b2237
  have b2239 : edgeBlock 9 15013 0 5 := by decide +kernel
  exact ⟨b2221, b2238, b2239⟩

set_option maxHeartbeats 0 in
private theorem grp70 : edgeBlock 10 557 3 0 ∧ edgeBlock 10 557 0 8 ∧ edgeBlock 9 13331 6 0 ∧ edgeBlock 9 13331 6 64 := by
  have b2240 : edgeBlock 9 15013 1 4 := joinBlocks grp69.2.1 grp69.2.2
  have b2241 : edgeBlock 9 15013 1 6 := by decide +kernel
  have b2242 : edgeBlock 9 15013 2 4 := joinBlocks b2240 b2241
  have b2243 : edgeBlock 9 15013 3 0 := joinBlocks grp69.1 b2242
  have b2244 : edgeBlock 9 15013 3 8 := by decide +kernel
  have b2245 : edgeBlock 9 15013 4 0 := joinBlocks b2243 b2244
  have b2246 : edgeBlock 9 15013 4 16 := by decide +kernel
  have b2247 : edgeBlock 9 15013 5 0 := joinBlocks b2245 b2246
  have b2248 : edgeBlock 9 15013 5 32 := by decide +kernel
  have b2249 : edgeBlock 9 15013 6 0 := joinBlocks b2247 b2248
  have b2250 : edgeBlock 9 15013 6 64 := by decide +kernel
  have b2251 : edgeBlock 9 15013 7 0 := joinBlocks b2249 b2250
  have b2252 : edgeBlock 9 15013 7 128 := by decide +kernel
  have b2253 : edgeBlock 9 15013 8 0 := joinBlocks b2251 b2252
  have b2254 : edgeBlock 9 15013 8 256 := by decide +kernel
  have b2255 : edgeBlock 9 15013 9 0 := joinBlocks b2253 b2254
  have b2256 : edgeBlock 9 15013 9 512 := by decide +kernel
  have b2257 : edgeBlock 9 15013 10 0 := joinBlocks b2255 b2256
  have b2258 : passed 10 15013 := fromEdges (by decide +kernel) b2257
  have b2259 : edgeBlock 10 557 0 7 := fromChild (p := 15013) (by decide +kernel) b2258
  have b2260 : edgeBlock 10 557 1 6 := joinBlocks grp68.2.1 b2259
  have b2261 : edgeBlock 10 557 2 4 := joinBlocks grp68.1 b2260
  have b2262 : edgeBlock 10 557 3 0 := joinBlocks grp65.1 b2261
  have b2263 : edgeBlock 10 557 0 8 := by decide +kernel
  have b2264 : edgeBlock 9 13331 3 0 := by decide +kernel
  have b2265 : edgeBlock 9 13331 3 8 := by decide +kernel
  have b2266 : edgeBlock 9 13331 4 0 := joinBlocks b2264 b2265
  have b2267 : edgeBlock 9 13331 4 16 := by decide +kernel
  have b2268 : edgeBlock 9 13331 5 0 := joinBlocks b2266 b2267
  have b2269 : edgeBlock 9 13331 5 32 := by decide +kernel
  have b2270 : edgeBlock 9 13331 6 0 := joinBlocks b2268 b2269
  have b2271 : edgeBlock 9 13331 6 64 := by decide +kernel
  exact ⟨b2262, b2263, b2270, b2271⟩

set_option maxHeartbeats 0 in
private theorem grp71 : edgeBlock 10 557 2 8 ∧ edgeBlock 9 9791 1 0 ∧ edgeBlock 9 9791 0 2 ∧ edgeBlock 8 88651 4 0 ∧ edgeBlock 8 88651 4 16 := by
  have b2272 : edgeBlock 9 13331 7 0 := joinBlocks grp70.2.2.1 grp70.2.2.2
  have b2273 : edgeBlock 9 13331 7 128 := by decide +kernel
  have b2274 : edgeBlock 9 13331 8 0 := joinBlocks b2272 b2273
  have b2275 : edgeBlock 9 13331 8 256 := by decide +kernel
  have b2276 : edgeBlock 9 13331 9 0 := joinBlocks b2274 b2275
  have b2277 : edgeBlock 9 13331 9 512 := by decide +kernel
  have b2278 : edgeBlock 9 13331 10 0 := joinBlocks b2276 b2277
  have b2279 : passed 10 13331 := fromEdges (by decide +kernel) b2278
  have b2280 : edgeBlock 10 557 0 9 := fromChild (p := 13331) (by decide +kernel) b2279
  have b2281 : edgeBlock 10 557 1 8 := joinBlocks grp70.2.1 b2280
  have b2282 : edgeBlock 9 10651 4 0 := by decide +kernel
  have b2283 : edgeBlock 9 10651 4 16 := by decide +kernel
  have b2284 : edgeBlock 9 10651 5 0 := joinBlocks b2282 b2283
  have b2285 : edgeBlock 9 10651 5 32 := by decide +kernel
  have b2286 : edgeBlock 9 10651 6 0 := joinBlocks b2284 b2285
  have b2287 : edgeBlock 9 10651 6 64 := by decide +kernel
  have b2288 : edgeBlock 9 10651 7 0 := joinBlocks b2286 b2287
  have b2289 : edgeBlock 9 10651 7 128 := by decide +kernel
  have b2290 : edgeBlock 9 10651 8 0 := joinBlocks b2288 b2289
  have b2291 : edgeBlock 9 10651 8 256 := by decide +kernel
  have b2292 : edgeBlock 9 10651 9 0 := joinBlocks b2290 b2291
  have b2293 : edgeBlock 9 10651 9 512 := by decide +kernel
  have b2294 : edgeBlock 9 10651 10 0 := joinBlocks b2292 b2293
  have b2295 : passed 10 10651 := fromEdges (by decide +kernel) b2294
  have b2296 : edgeBlock 10 557 0 10 := fromChild (p := 10651) (by decide +kernel) b2295
  have b2297 : edgeBlock 10 557 0 11 := by decide +kernel
  have b2298 : edgeBlock 10 557 1 10 := joinBlocks b2296 b2297
  have b2299 : edgeBlock 10 557 2 8 := joinBlocks b2281 b2298
  have b2300 : edgeBlock 9 9791 1 0 := by decide +kernel
  have b2301 : edgeBlock 9 9791 0 2 := by decide +kernel
  have b2302 : edgeBlock 8 88651 4 0 := by decide +kernel
  have b2303 : edgeBlock 8 88651 4 16 := by decide +kernel
  exact ⟨b2299, b2300, b2301, b2302, b2303⟩

set_option maxHeartbeats 0 in
private theorem grp72 : edgeBlock 9 9791 5 0 ∧ edgeBlock 9 9791 5 32 := by
  have b2304 : edgeBlock 8 88651 5 0 := joinBlocks grp71.2.2.2.1 grp71.2.2.2.2
  have b2305 : edgeBlock 8 88651 5 32 := by decide +kernel
  have b2306 : edgeBlock 8 88651 6 0 := joinBlocks b2304 b2305
  have b2307 : edgeBlock 8 88651 6 64 := by decide +kernel
  have b2308 : edgeBlock 8 88651 7 0 := joinBlocks b2306 b2307
  have b2309 : edgeBlock 8 88651 7 128 := by decide +kernel
  have b2310 : edgeBlock 8 88651 8 0 := joinBlocks b2308 b2309
  have b2311 : edgeBlock 8 88651 8 256 := by decide +kernel
  have b2312 : edgeBlock 8 88651 9 0 := joinBlocks b2310 b2311
  have b2313 : passed 9 88651 := fromEdges (by decide +kernel) b2312
  have b2314 : edgeBlock 9 9791 0 3 := fromChild (p := 88651) (by decide +kernel) b2313
  have b2315 : edgeBlock 9 9791 1 2 := joinBlocks grp71.2.2.1 b2314
  have b2316 : edgeBlock 9 9791 2 0 := joinBlocks grp71.2.1 b2315
  have b2317 : edgeBlock 9 9791 2 4 := by decide +kernel
  have b2318 : edgeBlock 9 9791 3 0 := joinBlocks b2316 b2317
  have b2319 : edgeBlock 9 9791 0 8 := by decide +kernel
  have b2320 : edgeBlock 8 153563 6 0 := by decide +kernel
  have b2321 : edgeBlock 8 153563 6 64 := by decide +kernel
  have b2322 : edgeBlock 8 153563 7 0 := joinBlocks b2320 b2321
  have b2323 : edgeBlock 8 153563 7 128 := by decide +kernel
  have b2324 : edgeBlock 8 153563 8 0 := joinBlocks b2322 b2323
  have b2325 : passed 9 153563 := fromEdges (by decide +kernel) b2324
  have b2326 : edgeBlock 9 9791 0 9 := fromChild (p := 153563) (by decide +kernel) b2325
  have b2327 : edgeBlock 9 9791 1 8 := joinBlocks b2319 b2326
  have b2328 : edgeBlock 9 9791 1 10 := by decide +kernel
  have b2329 : edgeBlock 9 9791 2 8 := joinBlocks b2327 b2328
  have b2330 : edgeBlock 9 9791 2 12 := by decide +kernel
  have b2331 : edgeBlock 9 9791 3 8 := joinBlocks b2329 b2330
  have b2332 : edgeBlock 9 9791 4 0 := joinBlocks b2318 b2331
  have b2333 : edgeBlock 9 9791 4 16 := by decide +kernel
  have b2334 : edgeBlock 9 9791 5 0 := joinBlocks b2332 b2333
  have b2335 : edgeBlock 9 9791 5 32 := by decide +kernel
  exact ⟨b2334, b2335⟩

set_option maxHeartbeats 0 in
private theorem grp73 : edgeBlock 10 557 4 0 ∧ edgeBlock 10 557 2 16 := by
  have b2336 : edgeBlock 9 9791 6 0 := joinBlocks grp72.1 grp72.2
  have b2337 : edgeBlock 9 9791 6 64 := by decide +kernel
  have b2338 : edgeBlock 9 9791 7 0 := joinBlocks b2336 b2337
  have b2339 : edgeBlock 9 9791 7 128 := by decide +kernel
  have b2340 : edgeBlock 9 9791 8 0 := joinBlocks b2338 b2339
  have b2341 : edgeBlock 9 9791 8 256 := by decide +kernel
  have b2342 : edgeBlock 9 9791 9 0 := joinBlocks b2340 b2341
  have b2343 : edgeBlock 9 9791 9 512 := by decide +kernel
  have b2344 : edgeBlock 9 9791 10 0 := joinBlocks b2342 b2343
  have b2345 : passed 10 9791 := fromEdges (by decide +kernel) b2344
  have b2346 : edgeBlock 10 557 0 12 := fromChild (p := 9791) (by decide +kernel) b2345
  have b2347 : edgeBlock 10 557 0 13 := by decide +kernel
  have b2348 : edgeBlock 10 557 1 12 := joinBlocks b2346 b2347
  have b2349 : edgeBlock 10 557 0 14 := by decide +kernel
  have b2350 : edgeBlock 9 29209 8 0 := by decide +kernel
  have b2351 : edgeBlock 9 29209 8 256 := by decide +kernel
  have b2352 : edgeBlock 9 29209 9 0 := joinBlocks b2350 b2351
  have b2353 : passed 10 29209 := fromEdges (by decide +kernel) b2352
  have b2354 : edgeBlock 10 557 0 15 := fromChild (p := 29209) (by decide +kernel) b2353
  have b2355 : edgeBlock 10 557 1 14 := joinBlocks b2349 b2354
  have b2356 : edgeBlock 10 557 2 12 := joinBlocks b2348 b2355
  have b2357 : edgeBlock 10 557 3 8 := joinBlocks grp71.1 b2356
  have b2358 : edgeBlock 10 557 4 0 := joinBlocks grp70.1 b2357
  have b2359 : edgeBlock 10 557 1 16 := by decide +kernel
  have b2360 : edgeBlock 9 22093 8 0 := by decide +kernel
  have b2361 : edgeBlock 9 22093 8 256 := by decide +kernel
  have b2362 : edgeBlock 9 22093 9 0 := joinBlocks b2360 b2361
  have b2363 : passed 10 22093 := fromEdges (by decide +kernel) b2362
  have b2364 : edgeBlock 10 557 0 18 := fromChild (p := 22093) (by decide +kernel) b2363
  have b2365 : edgeBlock 10 557 0 19 := by decide +kernel
  have b2366 : edgeBlock 10 557 1 18 := joinBlocks b2364 b2365
  have b2367 : edgeBlock 10 557 2 16 := joinBlocks b2359 b2366
  exact ⟨b2358, b2367⟩

set_option maxHeartbeats 0 in
private theorem grp74 : edgeBlock 10 557 6 0 ∧ edgeBlock 10 557 6 64 := by
  have b2368 : edgeBlock 10 557 2 20 := by decide +kernel
  have b2369 : edgeBlock 10 557 3 16 := joinBlocks grp73.2 b2368
  have b2370 : edgeBlock 10 557 3 24 := by decide +kernel
  have b2371 : edgeBlock 10 557 4 16 := joinBlocks b2369 b2370
  have b2372 : edgeBlock 10 557 5 0 := joinBlocks grp73.1 b2371
  have b2373 : edgeBlock 10 557 2 32 := by decide +kernel
  have b2374 : edgeBlock 10 557 1 36 := by decide +kernel
  have b2375 : edgeBlock 10 557 1 38 := by decide +kernel
  have b2376 : edgeBlock 10 557 2 36 := joinBlocks b2374 b2375
  have b2377 : edgeBlock 10 557 3 32 := joinBlocks b2373 b2376
  have b2378 : edgeBlock 10 557 2 40 := by decide +kernel
  have b2379 : edgeBlock 10 557 1 44 := by decide +kernel
  have b2380 : edgeBlock 9 45259 5 0 := by decide +kernel
  have b2381 : edgeBlock 9 45259 5 32 := by decide +kernel
  have b2382 : edgeBlock 9 45259 6 0 := joinBlocks b2380 b2381
  have b2383 : edgeBlock 9 45259 6 64 := by decide +kernel
  have b2384 : edgeBlock 9 45259 7 0 := joinBlocks b2382 b2383
  have b2385 : edgeBlock 9 45259 7 128 := by decide +kernel
  have b2386 : edgeBlock 9 45259 8 0 := joinBlocks b2384 b2385
  have b2387 : passed 10 45259 := fromEdges (by decide +kernel) b2386
  have b2388 : edgeBlock 10 557 0 46 := fromChild (p := 45259) (by decide +kernel) b2387
  have b2389 : edgeBlock 10 557 0 47 := by decide +kernel
  have b2390 : edgeBlock 10 557 1 46 := joinBlocks b2388 b2389
  have b2391 : edgeBlock 10 557 2 44 := joinBlocks b2379 b2390
  have b2392 : edgeBlock 10 557 3 40 := joinBlocks b2378 b2391
  have b2393 : edgeBlock 10 557 4 32 := joinBlocks b2377 b2392
  have b2394 : edgeBlock 10 557 4 48 := by decide +kernel
  have b2395 : edgeBlock 10 557 5 32 := joinBlocks b2393 b2394
  have b2396 : edgeBlock 10 557 6 0 := joinBlocks b2372 b2395
  have b2397 : edgeBlock 10 557 5 64 := by decide +kernel
  have b2398 : edgeBlock 10 557 5 96 := by decide +kernel
  have b2399 : edgeBlock 10 557 6 64 := joinBlocks b2397 b2398
  exact ⟨b2396, b2399⟩

set_option maxHeartbeats 0 in
private theorem grp75 : edgeBlock 11 103 2 0 := by
  have b2400 : edgeBlock 10 557 7 0 := joinBlocks grp74.1 grp74.2
  have b2401 : edgeBlock 10 557 5 128 := by decide +kernel
  have b2402 : edgeBlock 10 557 5 160 := by decide +kernel
  have b2403 : edgeBlock 10 557 6 128 := joinBlocks b2401 b2402
  have b2404 : edgeBlock 10 557 6 192 := by decide +kernel
  have b2405 : edgeBlock 10 557 7 128 := joinBlocks b2403 b2404
  have b2406 : edgeBlock 10 557 8 0 := joinBlocks b2400 b2405
  have b2407 : edgeBlock 10 557 7 256 := by decide +kernel
  have b2408 : edgeBlock 10 557 7 384 := by decide +kernel
  have b2409 : edgeBlock 10 557 8 256 := joinBlocks b2407 b2408
  have b2410 : edgeBlock 10 557 9 0 := joinBlocks b2406 b2409
  have b2411 : edgeBlock 10 557 8 512 := by decide +kernel
  have b2412 : edgeBlock 10 557 8 768 := by decide +kernel
  have b2413 : edgeBlock 10 557 9 512 := joinBlocks b2411 b2412
  have b2414 : edgeBlock 10 557 10 0 := joinBlocks b2410 b2413
  have b2415 : edgeBlock 10 557 9 1024 := by decide +kernel
  have b2416 : edgeBlock 10 557 9 1536 := by decide +kernel
  have b2417 : edgeBlock 10 557 10 1024 := joinBlocks b2415 b2416
  have b2418 : edgeBlock 10 557 11 0 := joinBlocks b2414 b2417
  have b2419 : edgeBlock 10 557 9 2048 := by decide +kernel
  have b2420 : edgeBlock 10 557 9 2560 := by decide +kernel
  have b2421 : edgeBlock 10 557 10 2048 := joinBlocks b2419 b2420
  have b2422 : edgeBlock 10 557 9 3072 := by decide +kernel
  have b2423 : edgeBlock 10 557 9 3584 := by decide +kernel
  have b2424 : edgeBlock 10 557 10 3072 := joinBlocks b2422 b2423
  have b2425 : edgeBlock 10 557 11 2048 := joinBlocks b2421 b2424
  have b2426 : edgeBlock 10 557 12 0 := joinBlocks b2418 b2425
  have b2427 : passed 11 557 := fromEdges (by decide +kernel) b2426
  have b2428 : edgeBlock 11 103 0 1 := fromChild (p := 557) (by decide +kernel) b2427
  have b2429 : edgeBlock 11 103 1 0 := joinBlocks grp60.1 b2428
  have b2430 : edgeBlock 11 103 1 2 := by decide +kernel
  have b2431 : edgeBlock 11 103 2 0 := joinBlocks b2429 b2430
  exact b2431

set_option maxHeartbeats 0 in
private theorem grp76 : edgeBlock 11 103 1 4 ∧ edgeBlock 11 103 0 6 ∧ edgeBlock 9 6899 2 0 ∧ edgeBlock 9 6899 1 4 ∧ edgeBlock 9 6899 0 6 ∧ edgeBlock 9 6899 0 7 := by
  have b2432 : edgeBlock 11 103 1 4 := by decide +kernel
  have b2433 : edgeBlock 11 103 0 6 := by decide +kernel
  have b2434 : edgeBlock 9 6899 2 0 := by decide +kernel
  have b2435 : edgeBlock 9 6899 1 4 := by decide +kernel
  have b2436 : edgeBlock 7 399023 7 0 := by decide +kernel
  have b2437 : edgeBlock 7 399023 7 128 := by decide +kernel
  have b2438 : edgeBlock 7 399023 8 0 := joinBlocks b2436 b2437
  have b2439 : edgeBlock 7 399023 8 256 := by decide +kernel
  have b2440 : edgeBlock 7 399023 9 0 := joinBlocks b2438 b2439
  have b2441 : passed 8 399023 := fromEdges (by decide +kernel) b2440
  have b2442 : edgeBlock 8 100519 0 0 := fromChild (p := 399023) (by decide +kernel) b2441
  have b2443 : edgeBlock 8 100519 0 1 := by decide +kernel
  have b2444 : edgeBlock 8 100519 1 0 := joinBlocks b2442 b2443
  have b2445 : edgeBlock 8 100519 1 2 := by decide +kernel
  have b2446 : edgeBlock 8 100519 2 0 := joinBlocks b2444 b2445
  have b2447 : edgeBlock 8 100519 2 4 := by decide +kernel
  have b2448 : edgeBlock 8 100519 3 0 := joinBlocks b2446 b2447
  have b2449 : edgeBlock 8 100519 3 8 := by decide +kernel
  have b2450 : edgeBlock 8 100519 4 0 := joinBlocks b2448 b2449
  have b2451 : edgeBlock 8 100519 4 16 := by decide +kernel
  have b2452 : edgeBlock 8 100519 5 0 := joinBlocks b2450 b2451
  have b2453 : edgeBlock 8 100519 5 32 := by decide +kernel
  have b2454 : edgeBlock 8 100519 6 0 := joinBlocks b2452 b2453
  have b2455 : edgeBlock 8 100519 6 64 := by decide +kernel
  have b2456 : edgeBlock 8 100519 7 0 := joinBlocks b2454 b2455
  have b2457 : edgeBlock 8 100519 7 128 := by decide +kernel
  have b2458 : edgeBlock 8 100519 8 0 := joinBlocks b2456 b2457
  have b2459 : edgeBlock 8 100519 8 256 := by decide +kernel
  have b2460 : edgeBlock 8 100519 9 0 := joinBlocks b2458 b2459
  have b2461 : passed 9 100519 := fromEdges (by decide +kernel) b2460
  have b2462 : edgeBlock 9 6899 0 6 := fromChild (p := 100519) (by decide +kernel) b2461
  have b2463 : edgeBlock 9 6899 0 7 := by decide +kernel
  exact ⟨b2432, b2433, b2434, b2435, b2462, b2463⟩

set_option maxHeartbeats 0 in
private theorem grp77 : edgeBlock 10 1327 3 0 ∧ edgeBlock 10 1327 3 8 := by
  have b2464 : edgeBlock 9 6899 1 6 := joinBlocks grp76.2.2.2.2.1 grp76.2.2.2.2.2
  have b2465 : edgeBlock 9 6899 2 4 := joinBlocks grp76.2.2.2.1 b2464
  have b2466 : edgeBlock 9 6899 3 0 := joinBlocks grp76.2.2.1 b2465
  have b2467 : edgeBlock 9 6899 3 8 := by decide +kernel
  have b2468 : edgeBlock 9 6899 4 0 := joinBlocks b2466 b2467
  have b2469 : edgeBlock 9 6899 2 16 := by decide +kernel
  have b2470 : edgeBlock 9 6899 2 20 := by decide +kernel
  have b2471 : edgeBlock 9 6899 3 16 := joinBlocks b2469 b2470
  have b2472 : edgeBlock 9 6899 3 24 := by decide +kernel
  have b2473 : edgeBlock 9 6899 4 16 := joinBlocks b2471 b2472
  have b2474 : edgeBlock 9 6899 5 0 := joinBlocks b2468 b2473
  have b2475 : edgeBlock 9 6899 5 32 := by decide +kernel
  have b2476 : edgeBlock 9 6899 6 0 := joinBlocks b2474 b2475
  have b2477 : edgeBlock 9 6899 6 64 := by decide +kernel
  have b2478 : edgeBlock 9 6899 7 0 := joinBlocks b2476 b2477
  have b2479 : edgeBlock 9 6899 7 128 := by decide +kernel
  have b2480 : edgeBlock 9 6899 8 0 := joinBlocks b2478 b2479
  have b2481 : edgeBlock 9 6899 8 256 := by decide +kernel
  have b2482 : edgeBlock 9 6899 9 0 := joinBlocks b2480 b2481
  have b2483 : edgeBlock 9 6899 9 512 := by decide +kernel
  have b2484 : edgeBlock 9 6899 10 0 := joinBlocks b2482 b2483
  have b2485 : edgeBlock 9 6899 10 1024 := by decide +kernel
  have b2486 : edgeBlock 9 6899 11 0 := joinBlocks b2484 b2485
  have b2487 : passed 10 6899 := fromEdges (by decide +kernel) b2486
  have b2488 : edgeBlock 10 1327 0 0 := fromChild (p := 6899) (by decide +kernel) b2487
  have b2489 : edgeBlock 10 1327 0 1 := by decide +kernel
  have b2490 : edgeBlock 10 1327 1 0 := joinBlocks b2488 b2489
  have b2491 : edgeBlock 10 1327 1 2 := by decide +kernel
  have b2492 : edgeBlock 10 1327 2 0 := joinBlocks b2490 b2491
  have b2493 : edgeBlock 10 1327 2 4 := by decide +kernel
  have b2494 : edgeBlock 10 1327 3 0 := joinBlocks b2492 b2493
  have b2495 : edgeBlock 10 1327 3 8 := by decide +kernel
  exact ⟨b2494, b2495⟩

set_option maxHeartbeats 0 in
private theorem grp78 : edgeBlock 11 103 3 0 ∧ edgeBlock 11 103 0 8 ∧ edgeBlock 10 2089 1 0 ∧ edgeBlock 10 2089 0 2 ∧ edgeBlock 8 65839 9 0 := by
  have b2496 : edgeBlock 10 1327 4 0 := joinBlocks grp77.1 grp77.2
  have b2497 : edgeBlock 10 1327 3 16 := by decide +kernel
  have b2498 : edgeBlock 10 1327 2 24 := by decide +kernel
  have b2499 : edgeBlock 10 1327 2 28 := by decide +kernel
  have b2500 : edgeBlock 10 1327 3 24 := joinBlocks b2498 b2499
  have b2501 : edgeBlock 10 1327 4 16 := joinBlocks b2497 b2500
  have b2502 : edgeBlock 10 1327 5 0 := joinBlocks b2496 b2501
  have b2503 : edgeBlock 10 1327 5 32 := by decide +kernel
  have b2504 : edgeBlock 10 1327 6 0 := joinBlocks b2502 b2503
  have b2505 : edgeBlock 10 1327 6 64 := by decide +kernel
  have b2506 : edgeBlock 10 1327 7 0 := joinBlocks b2504 b2505
  have b2507 : edgeBlock 10 1327 7 128 := by decide +kernel
  have b2508 : edgeBlock 10 1327 8 0 := joinBlocks b2506 b2507
  have b2509 : edgeBlock 10 1327 8 256 := by decide +kernel
  have b2510 : edgeBlock 10 1327 9 0 := joinBlocks b2508 b2509
  have b2511 : edgeBlock 10 1327 9 512 := by decide +kernel
  have b2512 : edgeBlock 10 1327 10 0 := joinBlocks b2510 b2511
  have b2513 : edgeBlock 10 1327 10 1024 := by decide +kernel
  have b2514 : edgeBlock 10 1327 11 0 := joinBlocks b2512 b2513
  have b2515 : passed 11 1327 := fromEdges (by decide +kernel) b2514
  have b2516 : edgeBlock 11 103 0 7 := fromChild (p := 1327) (by decide +kernel) b2515
  have b2517 : edgeBlock 11 103 1 6 := joinBlocks grp76.2.1 b2516
  have b2518 : edgeBlock 11 103 2 4 := joinBlocks grp76.1 b2517
  have b2519 : edgeBlock 11 103 3 0 := joinBlocks grp75 b2518
  have b2520 : edgeBlock 11 103 0 8 := by decide +kernel
  have b2521 : edgeBlock 10 2089 1 0 := by decide +kernel
  have b2522 : edgeBlock 10 2089 0 2 := by decide +kernel
  have b2523 : edgeBlock 8 65839 7 0 := by decide +kernel
  have b2524 : edgeBlock 8 65839 7 128 := by decide +kernel
  have b2525 : edgeBlock 8 65839 8 0 := joinBlocks b2523 b2524
  have b2526 : edgeBlock 8 65839 8 256 := by decide +kernel
  have b2527 : edgeBlock 8 65839 9 0 := joinBlocks b2525 b2526
  exact ⟨b2519, b2520, b2521, b2522, b2527⟩

set_option maxHeartbeats 0 in
private theorem grp79 : edgeBlock 10 2089 6 0 := by
  have b2528 : passed 9 65839 := fromEdges (by decide +kernel) grp78.2.2.2.2
  have b2529 : edgeBlock 9 25037 0 0 := fromChild (p := 65839) (by decide +kernel) b2528
  have b2530 : edgeBlock 9 25037 0 1 := by decide +kernel
  have b2531 : edgeBlock 9 25037 1 0 := joinBlocks b2529 b2530
  have b2532 : edgeBlock 9 25037 1 2 := by decide +kernel
  have b2533 : edgeBlock 9 25037 2 0 := joinBlocks b2531 b2532
  have b2534 : edgeBlock 9 25037 2 4 := by decide +kernel
  have b2535 : edgeBlock 9 25037 3 0 := joinBlocks b2533 b2534
  have b2536 : edgeBlock 9 25037 3 8 := by decide +kernel
  have b2537 : edgeBlock 9 25037 4 0 := joinBlocks b2535 b2536
  have b2538 : edgeBlock 9 25037 4 16 := by decide +kernel
  have b2539 : edgeBlock 9 25037 5 0 := joinBlocks b2537 b2538
  have b2540 : edgeBlock 9 25037 5 32 := by decide +kernel
  have b2541 : edgeBlock 9 25037 6 0 := joinBlocks b2539 b2540
  have b2542 : edgeBlock 9 25037 6 64 := by decide +kernel
  have b2543 : edgeBlock 9 25037 7 0 := joinBlocks b2541 b2542
  have b2544 : edgeBlock 9 25037 7 128 := by decide +kernel
  have b2545 : edgeBlock 9 25037 8 0 := joinBlocks b2543 b2544
  have b2546 : edgeBlock 9 25037 8 256 := by decide +kernel
  have b2547 : edgeBlock 9 25037 9 0 := joinBlocks b2545 b2546
  have b2548 : passed 10 25037 := fromEdges (by decide +kernel) b2547
  have b2549 : edgeBlock 10 2089 0 3 := fromChild (p := 25037) (by decide +kernel) b2548
  have b2550 : edgeBlock 10 2089 1 2 := joinBlocks grp78.2.2.2.1 b2549
  have b2551 : edgeBlock 10 2089 2 0 := joinBlocks grp78.2.2.1 b2550
  have b2552 : edgeBlock 10 2089 2 4 := by decide +kernel
  have b2553 : edgeBlock 10 2089 3 0 := joinBlocks b2551 b2552
  have b2554 : edgeBlock 10 2089 3 8 := by decide +kernel
  have b2555 : edgeBlock 10 2089 4 0 := joinBlocks b2553 b2554
  have b2556 : edgeBlock 10 2089 4 16 := by decide +kernel
  have b2557 : edgeBlock 10 2089 5 0 := joinBlocks b2555 b2556
  have b2558 : edgeBlock 10 2089 5 32 := by decide +kernel
  have b2559 : edgeBlock 10 2089 6 0 := joinBlocks b2557 b2558
  exact b2559

set_option maxHeartbeats 0 in
private theorem grp80 : edgeBlock 11 103 2 8 ∧ edgeBlock 11 103 0 12 ∧ edgeBlock 10 2531 9 0 ∧ edgeBlock 10 2531 9 512 := by
  have b2560 : edgeBlock 10 2089 6 64 := by decide +kernel
  have b2561 : edgeBlock 10 2089 7 0 := joinBlocks grp79 b2560
  have b2562 : edgeBlock 10 2089 7 128 := by decide +kernel
  have b2563 : edgeBlock 10 2089 8 0 := joinBlocks b2561 b2562
  have b2564 : edgeBlock 10 2089 8 256 := by decide +kernel
  have b2565 : edgeBlock 10 2089 9 0 := joinBlocks b2563 b2564
  have b2566 : edgeBlock 10 2089 9 512 := by decide +kernel
  have b2567 : edgeBlock 10 2089 10 0 := joinBlocks b2565 b2566
  have b2568 : passed 11 2089 := fromEdges (by decide +kernel) b2567
  have b2569 : edgeBlock 11 103 0 9 := fromChild (p := 2089) (by decide +kernel) b2568
  have b2570 : edgeBlock 11 103 1 8 := joinBlocks grp78.2.1 b2569
  have b2571 : edgeBlock 11 103 1 10 := by decide +kernel
  have b2572 : edgeBlock 11 103 2 8 := joinBlocks b2570 b2571
  have b2573 : edgeBlock 11 103 0 12 := by decide +kernel
  have b2574 : edgeBlock 10 2531 2 0 := by decide +kernel
  have b2575 : edgeBlock 10 2531 1 4 := by decide +kernel
  have b2576 : edgeBlock 10 2531 1 6 := by decide +kernel
  have b2577 : edgeBlock 10 2531 2 4 := joinBlocks b2575 b2576
  have b2578 : edgeBlock 10 2531 3 0 := joinBlocks b2574 b2577
  have b2579 : edgeBlock 10 2531 3 8 := by decide +kernel
  have b2580 : edgeBlock 10 2531 4 0 := joinBlocks b2578 b2579
  have b2581 : edgeBlock 10 2531 4 16 := by decide +kernel
  have b2582 : edgeBlock 10 2531 5 0 := joinBlocks b2580 b2581
  have b2583 : edgeBlock 10 2531 5 32 := by decide +kernel
  have b2584 : edgeBlock 10 2531 6 0 := joinBlocks b2582 b2583
  have b2585 : edgeBlock 10 2531 6 64 := by decide +kernel
  have b2586 : edgeBlock 10 2531 7 0 := joinBlocks b2584 b2585
  have b2587 : edgeBlock 10 2531 7 128 := by decide +kernel
  have b2588 : edgeBlock 10 2531 8 0 := joinBlocks b2586 b2587
  have b2589 : edgeBlock 10 2531 8 256 := by decide +kernel
  have b2590 : edgeBlock 10 2531 9 0 := joinBlocks b2588 b2589
  have b2591 : edgeBlock 10 2531 9 512 := by decide +kernel
  exact ⟨b2572, b2573, b2590, b2591⟩

set_option maxHeartbeats 0 in
private theorem grp81 : edgeBlock 11 103 4 0 ∧ edgeBlock 9 12959 2 0 ∧ edgeBlock 9 12959 2 4 := by
  have b2592 : edgeBlock 10 2531 10 0 := joinBlocks grp80.2.2.1 grp80.2.2.2
  have b2593 : passed 11 2531 := fromEdges (by decide +kernel) b2592
  have b2594 : edgeBlock 11 103 0 13 := fromChild (p := 2531) (by decide +kernel) b2593
  have b2595 : edgeBlock 11 103 1 12 := joinBlocks grp80.2.1 b2594
  have b2596 : edgeBlock 11 103 1 14 := by decide +kernel
  have b2597 : edgeBlock 11 103 2 12 := joinBlocks b2595 b2596
  have b2598 : edgeBlock 11 103 3 8 := joinBlocks grp80.1 b2597
  have b2599 : edgeBlock 11 103 4 0 := joinBlocks grp78.1 b2598
  have b2600 : edgeBlock 8 55487 4 0 := by decide +kernel
  have b2601 : edgeBlock 8 55487 4 16 := by decide +kernel
  have b2602 : edgeBlock 8 55487 5 0 := joinBlocks b2600 b2601
  have b2603 : edgeBlock 8 55487 5 32 := by decide +kernel
  have b2604 : edgeBlock 8 55487 6 0 := joinBlocks b2602 b2603
  have b2605 : edgeBlock 8 55487 6 64 := by decide +kernel
  have b2606 : edgeBlock 8 55487 7 0 := joinBlocks b2604 b2605
  have b2607 : edgeBlock 8 55487 7 128 := by decide +kernel
  have b2608 : edgeBlock 8 55487 8 0 := joinBlocks b2606 b2607
  have b2609 : edgeBlock 8 55487 8 256 := by decide +kernel
  have b2610 : edgeBlock 8 55487 9 0 := joinBlocks b2608 b2609
  have b2611 : edgeBlock 8 55487 9 512 := by decide +kernel
  have b2612 : edgeBlock 8 55487 10 0 := joinBlocks b2610 b2611
  have b2613 : passed 9 55487 := fromEdges (by decide +kernel) b2612
  have b2614 : edgeBlock 9 12959 0 0 := fromChild (p := 55487) (by decide +kernel) b2613
  have b2615 : edgeBlock 8 78989 8 0 := by decide +kernel
  have b2616 : edgeBlock 8 78989 8 256 := by decide +kernel
  have b2617 : edgeBlock 8 78989 9 0 := joinBlocks b2615 b2616
  have b2618 : passed 9 78989 := fromEdges (by decide +kernel) b2617
  have b2619 : edgeBlock 9 12959 0 1 := fromChild (p := 78989) (by decide +kernel) b2618
  have b2620 : edgeBlock 9 12959 1 0 := joinBlocks b2614 b2619
  have b2621 : edgeBlock 9 12959 1 2 := by decide +kernel
  have b2622 : edgeBlock 9 12959 2 0 := joinBlocks b2620 b2621
  have b2623 : edgeBlock 9 12959 2 4 := by decide +kernel
  exact ⟨b2599, b2622, b2623⟩

set_option maxHeartbeats 0 in
private theorem grp82 : edgeBlock 10 3191 7 0 ∧ edgeBlock 10 3191 7 128 := by
  have b2624 : edgeBlock 9 12959 3 0 := joinBlocks grp81.2.1 grp81.2.2
  have b2625 : edgeBlock 9 12959 3 8 := by decide +kernel
  have b2626 : edgeBlock 9 12959 4 0 := joinBlocks b2624 b2625
  have b2627 : edgeBlock 9 12959 4 16 := by decide +kernel
  have b2628 : edgeBlock 9 12959 5 0 := joinBlocks b2626 b2627
  have b2629 : edgeBlock 9 12959 5 32 := by decide +kernel
  have b2630 : edgeBlock 9 12959 6 0 := joinBlocks b2628 b2629
  have b2631 : edgeBlock 9 12959 6 64 := by decide +kernel
  have b2632 : edgeBlock 9 12959 7 0 := joinBlocks b2630 b2631
  have b2633 : edgeBlock 9 12959 7 128 := by decide +kernel
  have b2634 : edgeBlock 9 12959 8 0 := joinBlocks b2632 b2633
  have b2635 : edgeBlock 9 12959 8 256 := by decide +kernel
  have b2636 : edgeBlock 9 12959 9 0 := joinBlocks b2634 b2635
  have b2637 : edgeBlock 9 12959 9 512 := by decide +kernel
  have b2638 : edgeBlock 9 12959 10 0 := joinBlocks b2636 b2637
  have b2639 : passed 10 12959 := fromEdges (by decide +kernel) b2638
  have b2640 : edgeBlock 10 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b2639
  have b2641 : edgeBlock 10 3191 0 1 := by decide +kernel
  have b2642 : edgeBlock 10 3191 1 0 := joinBlocks b2640 b2641
  have b2643 : edgeBlock 10 3191 1 2 := by decide +kernel
  have b2644 : edgeBlock 10 3191 2 0 := joinBlocks b2642 b2643
  have b2645 : edgeBlock 10 3191 2 4 := by decide +kernel
  have b2646 : edgeBlock 10 3191 3 0 := joinBlocks b2644 b2645
  have b2647 : edgeBlock 10 3191 3 8 := by decide +kernel
  have b2648 : edgeBlock 10 3191 4 0 := joinBlocks b2646 b2647
  have b2649 : edgeBlock 10 3191 4 16 := by decide +kernel
  have b2650 : edgeBlock 10 3191 5 0 := joinBlocks b2648 b2649
  have b2651 : edgeBlock 10 3191 5 32 := by decide +kernel
  have b2652 : edgeBlock 10 3191 6 0 := joinBlocks b2650 b2651
  have b2653 : edgeBlock 10 3191 6 64 := by decide +kernel
  have b2654 : edgeBlock 10 3191 7 0 := joinBlocks b2652 b2653
  have b2655 : edgeBlock 10 3191 7 128 := by decide +kernel
  exact ⟨b2654, b2655⟩

set_option maxHeartbeats 0 in
private theorem grp83 : edgeBlock 11 103 3 16 ∧ edgeBlock 11 103 2 24 ∧ edgeBlock 10 6691 0 0 ∧ edgeBlock 8 135899 8 0 := by
  have b2656 : edgeBlock 10 3191 8 0 := joinBlocks grp82.1 grp82.2
  have b2657 : edgeBlock 10 3191 8 256 := by decide +kernel
  have b2658 : edgeBlock 10 3191 9 0 := joinBlocks b2656 b2657
  have b2659 : edgeBlock 10 3191 9 512 := by decide +kernel
  have b2660 : edgeBlock 10 3191 10 0 := joinBlocks b2658 b2659
  have b2661 : passed 11 3191 := fromEdges (by decide +kernel) b2660
  have b2662 : edgeBlock 11 103 0 16 := fromChild (p := 3191) (by decide +kernel) b2661
  have b2663 : edgeBlock 11 103 0 17 := by decide +kernel
  have b2664 : edgeBlock 11 103 1 16 := joinBlocks b2662 b2663
  have b2665 : edgeBlock 11 103 1 18 := by decide +kernel
  have b2666 : edgeBlock 11 103 2 16 := joinBlocks b2664 b2665
  have b2667 : edgeBlock 11 103 2 20 := by decide +kernel
  have b2668 : edgeBlock 11 103 3 16 := joinBlocks b2666 b2667
  have b2669 : edgeBlock 11 103 2 24 := by decide +kernel
  have b2670 : edgeBlock 10 6691 0 0 := by decide +kernel
  have b2671 : edgeBlock 8 135899 0 0 := by decide +kernel
  have b2672 : edgeBlock 8 135899 0 1 := by decide +kernel
  have b2673 : edgeBlock 8 135899 1 0 := joinBlocks b2671 b2672
  have b2674 : edgeBlock 8 135899 1 2 := by decide +kernel
  have b2675 : edgeBlock 8 135899 2 0 := joinBlocks b2673 b2674
  have b2676 : edgeBlock 8 135899 2 4 := by decide +kernel
  have b2677 : edgeBlock 8 135899 3 0 := joinBlocks b2675 b2676
  have b2678 : edgeBlock 8 135899 3 8 := by decide +kernel
  have b2679 : edgeBlock 8 135899 4 0 := joinBlocks b2677 b2678
  have b2680 : edgeBlock 8 135899 4 16 := by decide +kernel
  have b2681 : edgeBlock 8 135899 5 0 := joinBlocks b2679 b2680
  have b2682 : edgeBlock 8 135899 5 32 := by decide +kernel
  have b2683 : edgeBlock 8 135899 6 0 := joinBlocks b2681 b2682
  have b2684 : edgeBlock 8 135899 6 64 := by decide +kernel
  have b2685 : edgeBlock 8 135899 7 0 := joinBlocks b2683 b2684
  have b2686 : edgeBlock 8 135899 7 128 := by decide +kernel
  have b2687 : edgeBlock 8 135899 8 0 := joinBlocks b2685 b2686
  exact ⟨b2668, b2669, b2670, b2687⟩

set_option maxHeartbeats 0 in
private theorem grp84 : edgeBlock 10 6691 6 0 ∧ edgeBlock 10 6691 6 64 := by
  have b2688 : passed 9 135899 := fromEdges (by decide +kernel) grp83.2.2.2
  have b2689 : edgeBlock 9 44909 0 0 := fromChild (p := 135899) (by decide +kernel) b2688
  have b2690 : edgeBlock 9 44909 0 1 := by decide +kernel
  have b2691 : edgeBlock 9 44909 1 0 := joinBlocks b2689 b2690
  have b2692 : edgeBlock 9 44909 1 2 := by decide +kernel
  have b2693 : edgeBlock 9 44909 2 0 := joinBlocks b2691 b2692
  have b2694 : edgeBlock 9 44909 2 4 := by decide +kernel
  have b2695 : edgeBlock 9 44909 3 0 := joinBlocks b2693 b2694
  have b2696 : edgeBlock 9 44909 3 8 := by decide +kernel
  have b2697 : edgeBlock 9 44909 4 0 := joinBlocks b2695 b2696
  have b2698 : edgeBlock 9 44909 4 16 := by decide +kernel
  have b2699 : edgeBlock 9 44909 5 0 := joinBlocks b2697 b2698
  have b2700 : edgeBlock 9 44909 5 32 := by decide +kernel
  have b2701 : edgeBlock 9 44909 6 0 := joinBlocks b2699 b2700
  have b2702 : edgeBlock 9 44909 6 64 := by decide +kernel
  have b2703 : edgeBlock 9 44909 7 0 := joinBlocks b2701 b2702
  have b2704 : edgeBlock 9 44909 7 128 := by decide +kernel
  have b2705 : edgeBlock 9 44909 8 0 := joinBlocks b2703 b2704
  have b2706 : passed 10 44909 := fromEdges (by decide +kernel) b2705
  have b2707 : edgeBlock 10 6691 0 1 := fromChild (p := 44909) (by decide +kernel) b2706
  have b2708 : edgeBlock 10 6691 1 0 := joinBlocks grp83.2.2.1 b2707
  have b2709 : edgeBlock 10 6691 1 2 := by decide +kernel
  have b2710 : edgeBlock 10 6691 2 0 := joinBlocks b2708 b2709
  have b2711 : edgeBlock 10 6691 2 4 := by decide +kernel
  have b2712 : edgeBlock 10 6691 3 0 := joinBlocks b2710 b2711
  have b2713 : edgeBlock 10 6691 3 8 := by decide +kernel
  have b2714 : edgeBlock 10 6691 4 0 := joinBlocks b2712 b2713
  have b2715 : edgeBlock 10 6691 4 16 := by decide +kernel
  have b2716 : edgeBlock 10 6691 5 0 := joinBlocks b2714 b2715
  have b2717 : edgeBlock 10 6691 5 32 := by decide +kernel
  have b2718 : edgeBlock 10 6691 6 0 := joinBlocks b2716 b2717
  have b2719 : edgeBlock 10 6691 6 64 := by decide +kernel
  exact ⟨b2718, b2719⟩

set_option maxHeartbeats 0 in
private theorem grp85 : edgeBlock 11 103 5 0 ∧ edgeBlock 11 103 0 32 ∧ edgeBlock 10 4391 6 0 := by
  have b2720 : edgeBlock 10 6691 7 0 := joinBlocks grp84.1 grp84.2
  have b2721 : edgeBlock 10 6691 7 128 := by decide +kernel
  have b2722 : edgeBlock 10 6691 8 0 := joinBlocks b2720 b2721
  have b2723 : edgeBlock 10 6691 8 256 := by decide +kernel
  have b2724 : edgeBlock 10 6691 9 0 := joinBlocks b2722 b2723
  have b2725 : passed 11 6691 := fromEdges (by decide +kernel) b2724
  have b2726 : edgeBlock 11 103 0 28 := fromChild (p := 6691) (by decide +kernel) b2725
  have b2727 : edgeBlock 11 103 0 29 := by decide +kernel
  have b2728 : edgeBlock 11 103 1 28 := joinBlocks b2726 b2727
  have b2729 : edgeBlock 10 7307 3 0 := by decide +kernel
  have b2730 : edgeBlock 10 7307 3 8 := by decide +kernel
  have b2731 : edgeBlock 10 7307 4 0 := joinBlocks b2729 b2730
  have b2732 : edgeBlock 10 7307 4 16 := by decide +kernel
  have b2733 : edgeBlock 10 7307 5 0 := joinBlocks b2731 b2732
  have b2734 : edgeBlock 10 7307 5 32 := by decide +kernel
  have b2735 : edgeBlock 10 7307 6 0 := joinBlocks b2733 b2734
  have b2736 : edgeBlock 10 7307 6 64 := by decide +kernel
  have b2737 : edgeBlock 10 7307 7 0 := joinBlocks b2735 b2736
  have b2738 : edgeBlock 10 7307 7 128 := by decide +kernel
  have b2739 : edgeBlock 10 7307 8 0 := joinBlocks b2737 b2738
  have b2740 : edgeBlock 10 7307 8 256 := by decide +kernel
  have b2741 : edgeBlock 10 7307 9 0 := joinBlocks b2739 b2740
  have b2742 : passed 11 7307 := fromEdges (by decide +kernel) b2741
  have b2743 : edgeBlock 11 103 0 30 := fromChild (p := 7307) (by decide +kernel) b2742
  have b2744 : edgeBlock 11 103 0 31 := by decide +kernel
  have b2745 : edgeBlock 11 103 1 30 := joinBlocks b2743 b2744
  have b2746 : edgeBlock 11 103 2 28 := joinBlocks b2728 b2745
  have b2747 : edgeBlock 11 103 3 24 := joinBlocks grp83.2.1 b2746
  have b2748 : edgeBlock 11 103 4 16 := joinBlocks grp83.1 b2747
  have b2749 : edgeBlock 11 103 5 0 := joinBlocks grp81.1 b2748
  have b2750 : edgeBlock 11 103 0 32 := by decide +kernel
  have b2751 : edgeBlock 10 4391 6 0 := by decide +kernel
  exact ⟨b2749, b2750, b2751⟩

set_option maxHeartbeats 0 in
private theorem grp86 : edgeBlock 11 103 6 0 ∧ edgeBlock 11 103 2 64 ∧ edgeBlock 11 103 0 68 ∧ edgeBlock 10 9319 7 0 ∧ edgeBlock 10 9319 7 128 := by
  have b2752 : edgeBlock 10 4391 6 64 := by decide +kernel
  have b2753 : edgeBlock 10 4391 7 0 := joinBlocks grp85.2.2 b2752
  have b2754 : edgeBlock 10 4391 7 128 := by decide +kernel
  have b2755 : edgeBlock 10 4391 8 0 := joinBlocks b2753 b2754
  have b2756 : edgeBlock 10 4391 8 256 := by decide +kernel
  have b2757 : edgeBlock 10 4391 9 0 := joinBlocks b2755 b2756
  have b2758 : passed 11 4391 := fromEdges (by decide +kernel) b2757
  have b2759 : edgeBlock 11 103 0 33 := fromChild (p := 4391) (by decide +kernel) b2758
  have b2760 : edgeBlock 11 103 1 32 := joinBlocks grp85.2.1 b2759
  have b2761 : edgeBlock 11 103 1 34 := by decide +kernel
  have b2762 : edgeBlock 11 103 2 32 := joinBlocks b2760 b2761
  have b2763 : edgeBlock 11 103 1 36 := by decide +kernel
  have b2764 : edgeBlock 11 103 1 38 := by decide +kernel
  have b2765 : edgeBlock 11 103 2 36 := joinBlocks b2763 b2764
  have b2766 : edgeBlock 11 103 3 32 := joinBlocks b2762 b2765
  have b2767 : edgeBlock 11 103 2 40 := by decide +kernel
  have b2768 : edgeBlock 11 103 2 44 := by decide +kernel
  have b2769 : edgeBlock 11 103 3 40 := joinBlocks b2767 b2768
  have b2770 : edgeBlock 11 103 4 32 := joinBlocks b2766 b2769
  have b2771 : edgeBlock 11 103 1 48 := by decide +kernel
  have b2772 : edgeBlock 11 103 1 50 := by decide +kernel
  have b2773 : edgeBlock 11 103 2 48 := joinBlocks b2771 b2772
  have b2774 : edgeBlock 11 103 2 52 := by decide +kernel
  have b2775 : edgeBlock 11 103 3 48 := joinBlocks b2773 b2774
  have b2776 : edgeBlock 11 103 3 56 := by decide +kernel
  have b2777 : edgeBlock 11 103 4 48 := joinBlocks b2775 b2776
  have b2778 : edgeBlock 11 103 5 32 := joinBlocks b2770 b2777
  have b2779 : edgeBlock 11 103 6 0 := joinBlocks grp85.1 b2778
  have b2780 : edgeBlock 11 103 2 64 := by decide +kernel
  have b2781 : edgeBlock 11 103 0 68 := by decide +kernel
  have b2782 : edgeBlock 10 9319 7 0 := by decide +kernel
  have b2783 : edgeBlock 10 9319 7 128 := by decide +kernel
  exact ⟨b2779, b2780, b2781, b2782, b2783⟩

set_option maxHeartbeats 0 in
private theorem grp87 : edgeBlock 11 103 8 0 ∧ edgeBlock 11 103 5 256 ∧ edgeBlock 11 103 5 288 := by
  have b2784 : edgeBlock 10 9319 8 0 := joinBlocks grp86.2.2.2.1 grp86.2.2.2.2
  have b2785 : passed 11 9319 := fromEdges (by decide +kernel) b2784
  have b2786 : edgeBlock 11 103 0 69 := fromChild (p := 9319) (by decide +kernel) b2785
  have b2787 : edgeBlock 11 103 1 68 := joinBlocks grp86.2.2.1 b2786
  have b2788 : edgeBlock 11 103 1 70 := by decide +kernel
  have b2789 : edgeBlock 11 103 2 68 := joinBlocks b2787 b2788
  have b2790 : edgeBlock 11 103 3 64 := joinBlocks grp86.2.1 b2789
  have b2791 : edgeBlock 11 103 3 72 := by decide +kernel
  have b2792 : edgeBlock 11 103 4 64 := joinBlocks b2790 b2791
  have b2793 : edgeBlock 11 103 4 80 := by decide +kernel
  have b2794 : edgeBlock 11 103 5 64 := joinBlocks b2792 b2793
  have b2795 : edgeBlock 11 103 4 96 := by decide +kernel
  have b2796 : edgeBlock 11 103 3 112 := by decide +kernel
  have b2797 : edgeBlock 11 103 3 120 := by decide +kernel
  have b2798 : edgeBlock 11 103 4 112 := joinBlocks b2796 b2797
  have b2799 : edgeBlock 11 103 5 96 := joinBlocks b2795 b2798
  have b2800 : edgeBlock 11 103 6 64 := joinBlocks b2794 b2799
  have b2801 : edgeBlock 11 103 7 0 := joinBlocks grp86.1 b2800
  have b2802 : edgeBlock 11 103 3 128 := by decide +kernel
  have b2803 : edgeBlock 11 103 3 136 := by decide +kernel
  have b2804 : edgeBlock 11 103 4 128 := joinBlocks b2802 b2803
  have b2805 : edgeBlock 11 103 4 144 := by decide +kernel
  have b2806 : edgeBlock 11 103 5 128 := joinBlocks b2804 b2805
  have b2807 : edgeBlock 11 103 5 160 := by decide +kernel
  have b2808 : edgeBlock 11 103 6 128 := joinBlocks b2806 b2807
  have b2809 : edgeBlock 11 103 6 192 := by decide +kernel
  have b2810 : edgeBlock 11 103 7 128 := joinBlocks b2808 b2809
  have b2811 : edgeBlock 11 103 8 0 := joinBlocks b2801 b2810
  have b2812 : edgeBlock 11 103 5 256 := by decide +kernel
  have b2813 : edgeBlock 11 103 4 288 := by decide +kernel
  have b2814 : edgeBlock 11 103 4 304 := by decide +kernel
  have b2815 : edgeBlock 11 103 5 288 := joinBlocks b2813 b2814
  exact ⟨b2811, b2812, b2815⟩

set_option maxHeartbeats 0 in
private theorem grp88 : edgeBlock 11 103 12 0 ∧ edgeBlock 11 103 11 4096 ∧ edgeBlock 11 103 10 6144 := by
  have b2816 : edgeBlock 11 103 6 256 := joinBlocks grp87.2.1 grp87.2.2
  have b2817 : edgeBlock 11 103 6 320 := by decide +kernel
  have b2818 : edgeBlock 11 103 7 256 := joinBlocks b2816 b2817
  have b2819 : edgeBlock 11 103 7 384 := by decide +kernel
  have b2820 : edgeBlock 11 103 8 256 := joinBlocks b2818 b2819
  have b2821 : edgeBlock 11 103 9 0 := joinBlocks grp87.1 b2820
  have b2822 : edgeBlock 11 103 7 512 := by decide +kernel
  have b2823 : edgeBlock 11 103 7 640 := by decide +kernel
  have b2824 : edgeBlock 11 103 8 512 := joinBlocks b2822 b2823
  have b2825 : edgeBlock 11 103 8 768 := by decide +kernel
  have b2826 : edgeBlock 11 103 9 512 := joinBlocks b2824 b2825
  have b2827 : edgeBlock 11 103 10 0 := joinBlocks b2821 b2826
  have b2828 : edgeBlock 11 103 8 1024 := by decide +kernel
  have b2829 : edgeBlock 11 103 8 1280 := by decide +kernel
  have b2830 : edgeBlock 11 103 9 1024 := joinBlocks b2828 b2829
  have b2831 : edgeBlock 11 103 9 1536 := by decide +kernel
  have b2832 : edgeBlock 11 103 10 1024 := joinBlocks b2830 b2831
  have b2833 : edgeBlock 11 103 11 0 := joinBlocks b2827 b2832
  have b2834 : edgeBlock 11 103 9 2048 := by decide +kernel
  have b2835 : edgeBlock 11 103 9 2560 := by decide +kernel
  have b2836 : edgeBlock 11 103 10 2048 := joinBlocks b2834 b2835
  have b2837 : edgeBlock 11 103 9 3072 := by decide +kernel
  have b2838 : edgeBlock 11 103 9 3584 := by decide +kernel
  have b2839 : edgeBlock 11 103 10 3072 := joinBlocks b2837 b2838
  have b2840 : edgeBlock 11 103 11 2048 := joinBlocks b2836 b2839
  have b2841 : edgeBlock 11 103 12 0 := joinBlocks b2833 b2840
  have b2842 : edgeBlock 11 103 9 4096 := by decide +kernel
  have b2843 : edgeBlock 11 103 9 4608 := by decide +kernel
  have b2844 : edgeBlock 11 103 10 4096 := joinBlocks b2842 b2843
  have b2845 : edgeBlock 11 103 10 5120 := by decide +kernel
  have b2846 : edgeBlock 11 103 11 4096 := joinBlocks b2844 b2845
  have b2847 : edgeBlock 11 103 10 6144 := by decide +kernel
  exact ⟨b2841, b2846, b2847⟩

set_option maxHeartbeats 0 in
private theorem grp89 : edgeBlock 12 23 1 0 ∧ edgeBlock 12 23 0 2 ∧ edgeBlock 10 887 1 0 ∧ edgeBlock 10 887 0 2 ∧ edgeBlock 9 11801 6 0 := by
  have b2848 : edgeBlock 11 103 10 7168 := by decide +kernel
  have b2849 : edgeBlock 11 103 11 6144 := joinBlocks grp88.2.2 b2848
  have b2850 : edgeBlock 11 103 12 4096 := joinBlocks grp88.2.1 b2849
  have b2851 : edgeBlock 11 103 13 0 := joinBlocks grp88.1 b2850
  have b2852 : passed 12 103 := fromEdges (by decide +kernel) b2851
  have b2853 : edgeBlock 12 23 0 0 := fromChild (p := 103) (by decide +kernel) b2852
  have b2854 : edgeBlock 12 23 0 1 := by decide +kernel
  have b2855 : edgeBlock 12 23 1 0 := joinBlocks b2853 b2854
  have b2856 : edgeBlock 12 23 0 2 := by decide +kernel
  have b2857 : edgeBlock 9 6481 4 0 := by decide +kernel
  have b2858 : edgeBlock 9 6481 4 16 := by decide +kernel
  have b2859 : edgeBlock 9 6481 5 0 := joinBlocks b2857 b2858
  have b2860 : edgeBlock 9 6481 5 32 := by decide +kernel
  have b2861 : edgeBlock 9 6481 6 0 := joinBlocks b2859 b2860
  have b2862 : edgeBlock 9 6481 6 64 := by decide +kernel
  have b2863 : edgeBlock 9 6481 7 0 := joinBlocks b2861 b2862
  have b2864 : edgeBlock 9 6481 7 128 := by decide +kernel
  have b2865 : edgeBlock 9 6481 8 0 := joinBlocks b2863 b2864
  have b2866 : edgeBlock 9 6481 8 256 := by decide +kernel
  have b2867 : edgeBlock 9 6481 9 0 := joinBlocks b2865 b2866
  have b2868 : edgeBlock 9 6481 9 512 := by decide +kernel
  have b2869 : edgeBlock 9 6481 10 0 := joinBlocks b2867 b2868
  have b2870 : edgeBlock 9 6481 10 1024 := by decide +kernel
  have b2871 : edgeBlock 9 6481 11 0 := joinBlocks b2869 b2870
  have b2872 : passed 10 6481 := fromEdges (by decide +kernel) b2871
  have b2873 : edgeBlock 10 887 0 0 := fromChild (p := 6481) (by decide +kernel) b2872
  have b2874 : edgeBlock 10 887 0 1 := by decide +kernel
  have b2875 : edgeBlock 10 887 1 0 := joinBlocks b2873 b2874
  have b2876 : edgeBlock 10 887 0 2 := by decide +kernel
  have b2877 : edgeBlock 9 11801 5 0 := by decide +kernel
  have b2878 : edgeBlock 9 11801 5 32 := by decide +kernel
  have b2879 : edgeBlock 9 11801 6 0 := joinBlocks b2877 b2878
  exact ⟨b2855, b2856, b2875, b2876, b2879⟩

set_option maxHeartbeats 0 in
private theorem grp90 : edgeBlock 10 887 3 0 ∧ edgeBlock 10 887 0 8 ∧ edgeBlock 9 18169 9 0 := by
  have b2880 : edgeBlock 9 11801 6 64 := by decide +kernel
  have b2881 : edgeBlock 9 11801 7 0 := joinBlocks grp89.2.2.2.2 b2880
  have b2882 : edgeBlock 9 11801 7 128 := by decide +kernel
  have b2883 : edgeBlock 9 11801 8 0 := joinBlocks b2881 b2882
  have b2884 : edgeBlock 9 11801 8 256 := by decide +kernel
  have b2885 : edgeBlock 9 11801 9 0 := joinBlocks b2883 b2884
  have b2886 : edgeBlock 9 11801 9 512 := by decide +kernel
  have b2887 : edgeBlock 9 11801 10 0 := joinBlocks b2885 b2886
  have b2888 : passed 10 11801 := fromEdges (by decide +kernel) b2887
  have b2889 : edgeBlock 10 887 0 3 := fromChild (p := 11801) (by decide +kernel) b2888
  have b2890 : edgeBlock 10 887 1 2 := joinBlocks grp89.2.2.2.1 b2889
  have b2891 : edgeBlock 10 887 2 0 := joinBlocks grp89.2.2.1 b2890
  have b2892 : edgeBlock 10 887 2 4 := by decide +kernel
  have b2893 : edgeBlock 10 887 3 0 := joinBlocks b2891 b2892
  have b2894 : edgeBlock 10 887 0 8 := by decide +kernel
  have b2895 : edgeBlock 9 18169 2 0 := by decide +kernel
  have b2896 : edgeBlock 9 18169 1 4 := by decide +kernel
  have b2897 : edgeBlock 9 18169 1 6 := by decide +kernel
  have b2898 : edgeBlock 9 18169 2 4 := joinBlocks b2896 b2897
  have b2899 : edgeBlock 9 18169 3 0 := joinBlocks b2895 b2898
  have b2900 : edgeBlock 9 18169 3 8 := by decide +kernel
  have b2901 : edgeBlock 9 18169 4 0 := joinBlocks b2899 b2900
  have b2902 : edgeBlock 9 18169 4 16 := by decide +kernel
  have b2903 : edgeBlock 9 18169 5 0 := joinBlocks b2901 b2902
  have b2904 : edgeBlock 9 18169 5 32 := by decide +kernel
  have b2905 : edgeBlock 9 18169 6 0 := joinBlocks b2903 b2904
  have b2906 : edgeBlock 9 18169 6 64 := by decide +kernel
  have b2907 : edgeBlock 9 18169 7 0 := joinBlocks b2905 b2906
  have b2908 : edgeBlock 9 18169 7 128 := by decide +kernel
  have b2909 : edgeBlock 9 18169 8 0 := joinBlocks b2907 b2908
  have b2910 : edgeBlock 9 18169 8 256 := by decide +kernel
  have b2911 : edgeBlock 9 18169 9 0 := joinBlocks b2909 b2910
  exact ⟨b2893, b2894, b2911⟩

set_option maxHeartbeats 0 in
private theorem grp91 : edgeBlock 10 887 11 0 ∧ edgeBlock 10 887 10 2048 ∧ edgeBlock 10 887 10 3072 := by
  have b2912 : passed 10 18169 := fromEdges (by decide +kernel) grp90.2.2
  have b2913 : edgeBlock 10 887 0 9 := fromChild (p := 18169) (by decide +kernel) b2912
  have b2914 : edgeBlock 10 887 1 8 := joinBlocks grp90.2.1 b2913
  have b2915 : edgeBlock 10 887 1 10 := by decide +kernel
  have b2916 : edgeBlock 10 887 2 8 := joinBlocks b2914 b2915
  have b2917 : edgeBlock 10 887 2 12 := by decide +kernel
  have b2918 : edgeBlock 10 887 3 8 := joinBlocks b2916 b2917
  have b2919 : edgeBlock 10 887 4 0 := joinBlocks grp90.1 b2918
  have b2920 : edgeBlock 10 887 3 16 := by decide +kernel
  have b2921 : edgeBlock 10 887 3 24 := by decide +kernel
  have b2922 : edgeBlock 10 887 4 16 := joinBlocks b2920 b2921
  have b2923 : edgeBlock 10 887 5 0 := joinBlocks b2919 b2922
  have b2924 : edgeBlock 10 887 3 32 := by decide +kernel
  have b2925 : edgeBlock 10 887 3 40 := by decide +kernel
  have b2926 : edgeBlock 10 887 4 32 := joinBlocks b2924 b2925
  have b2927 : edgeBlock 10 887 4 48 := by decide +kernel
  have b2928 : edgeBlock 10 887 5 32 := joinBlocks b2926 b2927
  have b2929 : edgeBlock 10 887 6 0 := joinBlocks b2923 b2928
  have b2930 : edgeBlock 10 887 6 64 := by decide +kernel
  have b2931 : edgeBlock 10 887 7 0 := joinBlocks b2929 b2930
  have b2932 : edgeBlock 10 887 7 128 := by decide +kernel
  have b2933 : edgeBlock 10 887 8 0 := joinBlocks b2931 b2932
  have b2934 : edgeBlock 10 887 8 256 := by decide +kernel
  have b2935 : edgeBlock 10 887 9 0 := joinBlocks b2933 b2934
  have b2936 : edgeBlock 10 887 9 512 := by decide +kernel
  have b2937 : edgeBlock 10 887 10 0 := joinBlocks b2935 b2936
  have b2938 : edgeBlock 10 887 9 1024 := by decide +kernel
  have b2939 : edgeBlock 10 887 9 1536 := by decide +kernel
  have b2940 : edgeBlock 10 887 10 1024 := joinBlocks b2938 b2939
  have b2941 : edgeBlock 10 887 11 0 := joinBlocks b2937 b2940
  have b2942 : edgeBlock 10 887 10 2048 := by decide +kernel
  have b2943 : edgeBlock 10 887 10 3072 := by decide +kernel
  exact ⟨b2941, b2942, b2943⟩

set_option maxHeartbeats 0 in
private theorem grp92 : edgeBlock 11 191 2 0 ∧ edgeBlock 11 191 1 4 ∧ edgeBlock 10 3923 10 0 := by
  have b2944 : edgeBlock 10 887 11 2048 := joinBlocks grp91.2.1 grp91.2.2
  have b2945 : edgeBlock 10 887 12 0 := joinBlocks grp91.1 b2944
  have b2946 : passed 11 887 := fromEdges (by decide +kernel) b2945
  have b2947 : edgeBlock 11 191 0 0 := fromChild (p := 887) (by decide +kernel) b2946
  have b2948 : edgeBlock 11 191 0 1 := by decide +kernel
  have b2949 : edgeBlock 11 191 1 0 := joinBlocks b2947 b2948
  have b2950 : edgeBlock 11 191 0 2 := by decide +kernel
  have b2951 : edgeBlock 10 2753 4 0 := by decide +kernel
  have b2952 : edgeBlock 10 2753 4 16 := by decide +kernel
  have b2953 : edgeBlock 10 2753 5 0 := joinBlocks b2951 b2952
  have b2954 : edgeBlock 10 2753 5 32 := by decide +kernel
  have b2955 : edgeBlock 10 2753 6 0 := joinBlocks b2953 b2954
  have b2956 : edgeBlock 10 2753 6 64 := by decide +kernel
  have b2957 : edgeBlock 10 2753 7 0 := joinBlocks b2955 b2956
  have b2958 : edgeBlock 10 2753 7 128 := by decide +kernel
  have b2959 : edgeBlock 10 2753 8 0 := joinBlocks b2957 b2958
  have b2960 : edgeBlock 10 2753 8 256 := by decide +kernel
  have b2961 : edgeBlock 10 2753 9 0 := joinBlocks b2959 b2960
  have b2962 : edgeBlock 10 2753 9 512 := by decide +kernel
  have b2963 : edgeBlock 10 2753 10 0 := joinBlocks b2961 b2962
  have b2964 : passed 11 2753 := fromEdges (by decide +kernel) b2963
  have b2965 : edgeBlock 11 191 0 3 := fromChild (p := 2753) (by decide +kernel) b2964
  have b2966 : edgeBlock 11 191 1 2 := joinBlocks b2950 b2965
  have b2967 : edgeBlock 11 191 2 0 := joinBlocks b2949 b2966
  have b2968 : edgeBlock 11 191 1 4 := by decide +kernel
  have b2969 : edgeBlock 10 3923 7 0 := by decide +kernel
  have b2970 : edgeBlock 10 3923 7 128 := by decide +kernel
  have b2971 : edgeBlock 10 3923 8 0 := joinBlocks b2969 b2970
  have b2972 : edgeBlock 10 3923 8 256 := by decide +kernel
  have b2973 : edgeBlock 10 3923 9 0 := joinBlocks b2971 b2972
  have b2974 : edgeBlock 10 3923 9 512 := by decide +kernel
  have b2975 : edgeBlock 10 3923 10 0 := joinBlocks b2973 b2974
  exact ⟨b2967, b2968, b2975⟩

set_option maxHeartbeats 0 in
private theorem grp93 : edgeBlock 11 191 3 0 ∧ edgeBlock 11 191 2 8 ∧ edgeBlock 11 191 0 12 ∧ edgeBlock 8 81749 6 0 ∧ edgeBlock 8 81749 6 64 := by
  have b2976 : passed 11 3923 := fromEdges (by decide +kernel) grp92.2.2
  have b2977 : edgeBlock 11 191 0 6 := fromChild (p := 3923) (by decide +kernel) b2976
  have b2978 : edgeBlock 10 2887 3 0 := by decide +kernel
  have b2979 : edgeBlock 10 2887 3 8 := by decide +kernel
  have b2980 : edgeBlock 10 2887 4 0 := joinBlocks b2978 b2979
  have b2981 : edgeBlock 10 2887 4 16 := by decide +kernel
  have b2982 : edgeBlock 10 2887 5 0 := joinBlocks b2980 b2981
  have b2983 : edgeBlock 10 2887 5 32 := by decide +kernel
  have b2984 : edgeBlock 10 2887 6 0 := joinBlocks b2982 b2983
  have b2985 : edgeBlock 10 2887 6 64 := by decide +kernel
  have b2986 : edgeBlock 10 2887 7 0 := joinBlocks b2984 b2985
  have b2987 : edgeBlock 10 2887 7 128 := by decide +kernel
  have b2988 : edgeBlock 10 2887 8 0 := joinBlocks b2986 b2987
  have b2989 : edgeBlock 10 2887 8 256 := by decide +kernel
  have b2990 : edgeBlock 10 2887 9 0 := joinBlocks b2988 b2989
  have b2991 : edgeBlock 10 2887 9 512 := by decide +kernel
  have b2992 : edgeBlock 10 2887 10 0 := joinBlocks b2990 b2991
  have b2993 : passed 11 2887 := fromEdges (by decide +kernel) b2992
  have b2994 : edgeBlock 11 191 0 7 := fromChild (p := 2887) (by decide +kernel) b2993
  have b2995 : edgeBlock 11 191 1 6 := joinBlocks b2977 b2994
  have b2996 : edgeBlock 11 191 2 4 := joinBlocks grp92.2.1 b2995
  have b2997 : edgeBlock 11 191 3 0 := joinBlocks grp92.1 b2996
  have b2998 : edgeBlock 11 191 2 8 := by decide +kernel
  have b2999 : edgeBlock 11 191 0 12 := by decide +kernel
  have b3000 : edgeBlock 8 81749 3 0 := by decide +kernel
  have b3001 : edgeBlock 8 81749 3 8 := by decide +kernel
  have b3002 : edgeBlock 8 81749 4 0 := joinBlocks b3000 b3001
  have b3003 : edgeBlock 8 81749 4 16 := by decide +kernel
  have b3004 : edgeBlock 8 81749 5 0 := joinBlocks b3002 b3003
  have b3005 : edgeBlock 8 81749 5 32 := by decide +kernel
  have b3006 : edgeBlock 8 81749 6 0 := joinBlocks b3004 b3005
  have b3007 : edgeBlock 8 81749 6 64 := by decide +kernel
  exact ⟨b2997, b2998, b2999, b3006, b3007⟩

set_option maxHeartbeats 0 in
private theorem grp94 : edgeBlock 10 4253 0 0 ∧ edgeBlock 9 26903 6 0 := by
  have b3008 : edgeBlock 8 81749 7 0 := joinBlocks grp93.2.2.2.1 grp93.2.2.2.2
  have b3009 : edgeBlock 8 81749 7 128 := by decide +kernel
  have b3010 : edgeBlock 8 81749 8 0 := joinBlocks b3008 b3009
  have b3011 : edgeBlock 8 81749 8 256 := by decide +kernel
  have b3012 : edgeBlock 8 81749 9 0 := joinBlocks b3010 b3011
  have b3013 : passed 9 81749 := fromEdges (by decide +kernel) b3012
  have b3014 : edgeBlock 9 17509 0 0 := fromChild (p := 81749) (by decide +kernel) b3013
  have b3015 : edgeBlock 9 17509 0 1 := by decide +kernel
  have b3016 : edgeBlock 9 17509 1 0 := joinBlocks b3014 b3015
  have b3017 : edgeBlock 9 17509 1 2 := by decide +kernel
  have b3018 : edgeBlock 9 17509 2 0 := joinBlocks b3016 b3017
  have b3019 : edgeBlock 9 17509 2 4 := by decide +kernel
  have b3020 : edgeBlock 9 17509 3 0 := joinBlocks b3018 b3019
  have b3021 : edgeBlock 9 17509 3 8 := by decide +kernel
  have b3022 : edgeBlock 9 17509 4 0 := joinBlocks b3020 b3021
  have b3023 : edgeBlock 9 17509 4 16 := by decide +kernel
  have b3024 : edgeBlock 9 17509 5 0 := joinBlocks b3022 b3023
  have b3025 : edgeBlock 9 17509 5 32 := by decide +kernel
  have b3026 : edgeBlock 9 17509 6 0 := joinBlocks b3024 b3025
  have b3027 : edgeBlock 9 17509 6 64 := by decide +kernel
  have b3028 : edgeBlock 9 17509 7 0 := joinBlocks b3026 b3027
  have b3029 : edgeBlock 9 17509 7 128 := by decide +kernel
  have b3030 : edgeBlock 9 17509 8 0 := joinBlocks b3028 b3029
  have b3031 : edgeBlock 9 17509 8 256 := by decide +kernel
  have b3032 : edgeBlock 9 17509 9 0 := joinBlocks b3030 b3031
  have b3033 : passed 10 17509 := fromEdges (by decide +kernel) b3032
  have b3034 : edgeBlock 10 4253 0 0 := fromChild (p := 17509) (by decide +kernel) b3033
  have b3035 : edgeBlock 9 26903 4 0 := by decide +kernel
  have b3036 : edgeBlock 9 26903 4 16 := by decide +kernel
  have b3037 : edgeBlock 9 26903 5 0 := joinBlocks b3035 b3036
  have b3038 : edgeBlock 9 26903 5 32 := by decide +kernel
  have b3039 : edgeBlock 9 26903 6 0 := joinBlocks b3037 b3038
  exact ⟨b3034, b3039⟩

set_option maxHeartbeats 0 in
private theorem grp95 : edgeBlock 11 191 4 0 := by
  have b3040 : edgeBlock 9 26903 6 64 := by decide +kernel
  have b3041 : edgeBlock 9 26903 7 0 := joinBlocks grp94.2 b3040
  have b3042 : edgeBlock 9 26903 7 128 := by decide +kernel
  have b3043 : edgeBlock 9 26903 8 0 := joinBlocks b3041 b3042
  have b3044 : edgeBlock 9 26903 8 256 := by decide +kernel
  have b3045 : edgeBlock 9 26903 9 0 := joinBlocks b3043 b3044
  have b3046 : passed 10 26903 := fromEdges (by decide +kernel) b3045
  have b3047 : edgeBlock 10 4253 0 1 := fromChild (p := 26903) (by decide +kernel) b3046
  have b3048 : edgeBlock 10 4253 1 0 := joinBlocks grp94.1 b3047
  have b3049 : edgeBlock 10 4253 1 2 := by decide +kernel
  have b3050 : edgeBlock 10 4253 2 0 := joinBlocks b3048 b3049
  have b3051 : edgeBlock 10 4253 2 4 := by decide +kernel
  have b3052 : edgeBlock 10 4253 3 0 := joinBlocks b3050 b3051
  have b3053 : edgeBlock 10 4253 3 8 := by decide +kernel
  have b3054 : edgeBlock 10 4253 4 0 := joinBlocks b3052 b3053
  have b3055 : edgeBlock 10 4253 4 16 := by decide +kernel
  have b3056 : edgeBlock 10 4253 5 0 := joinBlocks b3054 b3055
  have b3057 : edgeBlock 10 4253 5 32 := by decide +kernel
  have b3058 : edgeBlock 10 4253 6 0 := joinBlocks b3056 b3057
  have b3059 : edgeBlock 10 4253 6 64 := by decide +kernel
  have b3060 : edgeBlock 10 4253 7 0 := joinBlocks b3058 b3059
  have b3061 : edgeBlock 10 4253 7 128 := by decide +kernel
  have b3062 : edgeBlock 10 4253 8 0 := joinBlocks b3060 b3061
  have b3063 : edgeBlock 10 4253 8 256 := by decide +kernel
  have b3064 : edgeBlock 10 4253 9 0 := joinBlocks b3062 b3063
  have b3065 : passed 11 4253 := fromEdges (by decide +kernel) b3064
  have b3066 : edgeBlock 11 191 0 13 := fromChild (p := 4253) (by decide +kernel) b3065
  have b3067 : edgeBlock 11 191 1 12 := joinBlocks grp93.2.2.1 b3066
  have b3068 : edgeBlock 11 191 1 14 := by decide +kernel
  have b3069 : edgeBlock 11 191 2 12 := joinBlocks b3067 b3068
  have b3070 : edgeBlock 11 191 3 8 := joinBlocks grp93.2.1 b3069
  have b3071 : edgeBlock 11 191 4 0 := joinBlocks grp93.1 b3070
  exact b3071

set_option maxHeartbeats 0 in
private theorem grp96 : edgeBlock 11 191 8 0 ∧ edgeBlock 11 191 6 256 ∧ edgeBlock 11 191 6 320 := by
  have b3072 : edgeBlock 11 191 1 16 := by decide +kernel
  have b3073 : edgeBlock 11 191 1 18 := by decide +kernel
  have b3074 : edgeBlock 11 191 2 16 := joinBlocks b3072 b3073
  have b3075 : edgeBlock 11 191 2 20 := by decide +kernel
  have b3076 : edgeBlock 11 191 3 16 := joinBlocks b3074 b3075
  have b3077 : edgeBlock 11 191 3 24 := by decide +kernel
  have b3078 : edgeBlock 11 191 4 16 := joinBlocks b3076 b3077
  have b3079 : edgeBlock 11 191 5 0 := joinBlocks grp95 b3078
  have b3080 : edgeBlock 11 191 3 32 := by decide +kernel
  have b3081 : edgeBlock 11 191 3 40 := by decide +kernel
  have b3082 : edgeBlock 11 191 4 32 := joinBlocks b3080 b3081
  have b3083 : edgeBlock 11 191 4 48 := by decide +kernel
  have b3084 : edgeBlock 11 191 5 32 := joinBlocks b3082 b3083
  have b3085 : edgeBlock 11 191 6 0 := joinBlocks b3079 b3084
  have b3086 : edgeBlock 11 191 3 64 := by decide +kernel
  have b3087 : edgeBlock 11 191 3 72 := by decide +kernel
  have b3088 : edgeBlock 11 191 4 64 := joinBlocks b3086 b3087
  have b3089 : edgeBlock 11 191 4 80 := by decide +kernel
  have b3090 : edgeBlock 11 191 5 64 := joinBlocks b3088 b3089
  have b3091 : edgeBlock 11 191 5 96 := by decide +kernel
  have b3092 : edgeBlock 11 191 6 64 := joinBlocks b3090 b3091
  have b3093 : edgeBlock 11 191 7 0 := joinBlocks b3085 b3092
  have b3094 : edgeBlock 11 191 4 128 := by decide +kernel
  have b3095 : edgeBlock 11 191 4 144 := by decide +kernel
  have b3096 : edgeBlock 11 191 5 128 := joinBlocks b3094 b3095
  have b3097 : edgeBlock 11 191 5 160 := by decide +kernel
  have b3098 : edgeBlock 11 191 6 128 := joinBlocks b3096 b3097
  have b3099 : edgeBlock 11 191 6 192 := by decide +kernel
  have b3100 : edgeBlock 11 191 7 128 := joinBlocks b3098 b3099
  have b3101 : edgeBlock 11 191 8 0 := joinBlocks b3093 b3100
  have b3102 : edgeBlock 11 191 6 256 := by decide +kernel
  have b3103 : edgeBlock 11 191 6 320 := by decide +kernel
  exact ⟨b3101, b3102, b3103⟩

set_option maxHeartbeats 0 in
private theorem grp97 : edgeBlock 12 23 3 0 ∧ edgeBlock 12 23 1 8 ∧ edgeBlock 11 1009 7 0 := by
  have b3104 : edgeBlock 11 191 7 256 := joinBlocks grp96.2.1 grp96.2.2
  have b3105 : edgeBlock 11 191 7 384 := by decide +kernel
  have b3106 : edgeBlock 11 191 8 256 := joinBlocks b3104 b3105
  have b3107 : edgeBlock 11 191 9 0 := joinBlocks grp96.1 b3106
  have b3108 : edgeBlock 11 191 8 512 := by decide +kernel
  have b3109 : edgeBlock 11 191 8 768 := by decide +kernel
  have b3110 : edgeBlock 11 191 9 512 := joinBlocks b3108 b3109
  have b3111 : edgeBlock 11 191 10 0 := joinBlocks b3107 b3110
  have b3112 : edgeBlock 11 191 9 1024 := by decide +kernel
  have b3113 : edgeBlock 11 191 9 1536 := by decide +kernel
  have b3114 : edgeBlock 11 191 10 1024 := joinBlocks b3112 b3113
  have b3115 : edgeBlock 11 191 11 0 := joinBlocks b3111 b3114
  have b3116 : edgeBlock 11 191 10 2048 := by decide +kernel
  have b3117 : edgeBlock 11 191 10 3072 := by decide +kernel
  have b3118 : edgeBlock 11 191 11 2048 := joinBlocks b3116 b3117
  have b3119 : edgeBlock 11 191 12 0 := joinBlocks b3115 b3118
  have b3120 : passed 12 191 := fromEdges (by decide +kernel) b3119
  have b3121 : edgeBlock 12 23 0 3 := fromChild (p := 191) (by decide +kernel) b3120
  have b3122 : edgeBlock 12 23 1 2 := joinBlocks grp89.2.1 b3121
  have b3123 : edgeBlock 12 23 2 0 := joinBlocks grp89.1 b3122
  have b3124 : edgeBlock 12 23 1 4 := by decide +kernel
  have b3125 : edgeBlock 12 23 0 6 := by decide +kernel
  have b3126 : edgeBlock 12 23 0 7 := fromChild (p := 347) (by decide +kernel) grp39.1
  have b3127 : edgeBlock 12 23 1 6 := joinBlocks b3125 b3126
  have b3128 : edgeBlock 12 23 2 4 := joinBlocks b3124 b3127
  have b3129 : edgeBlock 12 23 3 0 := joinBlocks b3123 b3128
  have b3130 : edgeBlock 12 23 1 8 := by decide +kernel
  have b3131 : edgeBlock 11 1009 5 0 := by decide +kernel
  have b3132 : edgeBlock 11 1009 5 32 := by decide +kernel
  have b3133 : edgeBlock 11 1009 6 0 := joinBlocks b3131 b3132
  have b3134 : edgeBlock 11 1009 6 64 := by decide +kernel
  have b3135 : edgeBlock 11 1009 7 0 := joinBlocks b3133 b3134
  exact ⟨b3129, b3130, b3135⟩

set_option maxHeartbeats 0 in
private theorem grp98 : edgeBlock 12 23 2 8 ∧ edgeBlock 12 23 1 12 ∧ edgeBlock 12 23 0 14 ∧ edgeBlock 10 4019 0 0 ∧ edgeBlock 8 116107 0 0 ∧ edgeBlock 8 116107 0 1 := by
  have b3136 : edgeBlock 11 1009 7 128 := by decide +kernel
  have b3137 : edgeBlock 11 1009 8 0 := joinBlocks grp97.2.2 b3136
  have b3138 : edgeBlock 11 1009 8 256 := by decide +kernel
  have b3139 : edgeBlock 11 1009 9 0 := joinBlocks b3137 b3138
  have b3140 : edgeBlock 11 1009 9 512 := by decide +kernel
  have b3141 : edgeBlock 11 1009 10 0 := joinBlocks b3139 b3140
  have b3142 : passed 12 1009 := fromEdges (by decide +kernel) b3141
  have b3143 : edgeBlock 12 23 0 10 := fromChild (p := 1009) (by decide +kernel) b3142
  have b3144 : edgeBlock 12 23 0 11 := by decide +kernel
  have b3145 : edgeBlock 12 23 1 10 := joinBlocks b3143 b3144
  have b3146 : edgeBlock 12 23 2 8 := joinBlocks grp97.2.1 b3145
  have b3147 : edgeBlock 12 23 1 12 := by decide +kernel
  have b3148 : edgeBlock 12 23 0 14 := by decide +kernel
  have b3149 : edgeBlock 9 32569 6 0 := by decide +kernel
  have b3150 : edgeBlock 9 32569 6 64 := by decide +kernel
  have b3151 : edgeBlock 9 32569 7 0 := joinBlocks b3149 b3150
  have b3152 : edgeBlock 9 32569 7 128 := by decide +kernel
  have b3153 : edgeBlock 9 32569 8 0 := joinBlocks b3151 b3152
  have b3154 : edgeBlock 9 32569 8 256 := by decide +kernel
  have b3155 : edgeBlock 9 32569 9 0 := joinBlocks b3153 b3154
  have b3156 : passed 10 32569 := fromEdges (by decide +kernel) b3155
  have b3157 : edgeBlock 10 4019 0 0 := fromChild (p := 32569) (by decide +kernel) b3156
  have b3158 : edgeBlock 8 116107 0 0 := by decide +kernel
  have b3159 : edgeBlock 7 734819 5 0 := by decide +kernel
  have b3160 : edgeBlock 7 734819 5 32 := by decide +kernel
  have b3161 : edgeBlock 7 734819 6 0 := joinBlocks b3159 b3160
  have b3162 : edgeBlock 7 734819 6 64 := by decide +kernel
  have b3163 : edgeBlock 7 734819 7 0 := joinBlocks b3161 b3162
  have b3164 : edgeBlock 7 734819 7 128 := by decide +kernel
  have b3165 : edgeBlock 7 734819 8 0 := joinBlocks b3163 b3164
  have b3166 : passed 8 734819 := fromEdges (by decide +kernel) b3165
  have b3167 : edgeBlock 8 116107 0 1 := fromChild (p := 734819) (by decide +kernel) b3166
  exact ⟨b3146, b3147, b3148, b3157, b3158, b3167⟩

set_option maxHeartbeats 0 in
private theorem grp99 : edgeBlock 9 21467 6 0 ∧ edgeBlock 9 21467 6 64 := by
  have b3168 : edgeBlock 8 116107 1 0 := joinBlocks grp98.2.2.2.2.1 grp98.2.2.2.2.2
  have b3169 : edgeBlock 8 116107 1 2 := by decide +kernel
  have b3170 : edgeBlock 8 116107 2 0 := joinBlocks b3168 b3169
  have b3171 : edgeBlock 8 116107 2 4 := by decide +kernel
  have b3172 : edgeBlock 8 116107 3 0 := joinBlocks b3170 b3171
  have b3173 : edgeBlock 8 116107 3 8 := by decide +kernel
  have b3174 : edgeBlock 8 116107 4 0 := joinBlocks b3172 b3173
  have b3175 : edgeBlock 8 116107 4 16 := by decide +kernel
  have b3176 : edgeBlock 8 116107 5 0 := joinBlocks b3174 b3175
  have b3177 : edgeBlock 8 116107 5 32 := by decide +kernel
  have b3178 : edgeBlock 8 116107 6 0 := joinBlocks b3176 b3177
  have b3179 : edgeBlock 8 116107 6 64 := by decide +kernel
  have b3180 : edgeBlock 8 116107 7 0 := joinBlocks b3178 b3179
  have b3181 : edgeBlock 8 116107 7 128 := by decide +kernel
  have b3182 : edgeBlock 8 116107 8 0 := joinBlocks b3180 b3181
  have b3183 : edgeBlock 8 116107 8 256 := by decide +kernel
  have b3184 : edgeBlock 8 116107 9 0 := joinBlocks b3182 b3183
  have b3185 : passed 9 116107 := fromEdges (by decide +kernel) b3184
  have b3186 : edgeBlock 9 21467 0 0 := fromChild (p := 116107) (by decide +kernel) b3185
  have b3187 : edgeBlock 9 21467 0 1 := by decide +kernel
  have b3188 : edgeBlock 9 21467 1 0 := joinBlocks b3186 b3187
  have b3189 : edgeBlock 9 21467 1 2 := by decide +kernel
  have b3190 : edgeBlock 9 21467 2 0 := joinBlocks b3188 b3189
  have b3191 : edgeBlock 9 21467 2 4 := by decide +kernel
  have b3192 : edgeBlock 9 21467 3 0 := joinBlocks b3190 b3191
  have b3193 : edgeBlock 9 21467 3 8 := by decide +kernel
  have b3194 : edgeBlock 9 21467 4 0 := joinBlocks b3192 b3193
  have b3195 : edgeBlock 9 21467 4 16 := by decide +kernel
  have b3196 : edgeBlock 9 21467 5 0 := joinBlocks b3194 b3195
  have b3197 : edgeBlock 9 21467 5 32 := by decide +kernel
  have b3198 : edgeBlock 9 21467 6 0 := joinBlocks b3196 b3197
  have b3199 : edgeBlock 9 21467 6 64 := by decide +kernel
  exact ⟨b3198, b3199⟩

set_option maxHeartbeats 0 in
private theorem grp100 : edgeBlock 11 659 1 0 ∧ edgeBlock 11 659 0 2 ∧ edgeBlock 10 4423 1 0 := by
  have b3200 : edgeBlock 9 21467 7 0 := joinBlocks grp99.1 grp99.2
  have b3201 : edgeBlock 9 21467 7 128 := by decide +kernel
  have b3202 : edgeBlock 9 21467 8 0 := joinBlocks b3200 b3201
  have b3203 : edgeBlock 9 21467 8 256 := by decide +kernel
  have b3204 : edgeBlock 9 21467 9 0 := joinBlocks b3202 b3203
  have b3205 : passed 10 21467 := fromEdges (by decide +kernel) b3204
  have b3206 : edgeBlock 10 4019 0 1 := fromChild (p := 21467) (by decide +kernel) b3205
  have b3207 : edgeBlock 10 4019 1 0 := joinBlocks grp98.2.2.2.1 b3206
  have b3208 : edgeBlock 10 4019 1 2 := by decide +kernel
  have b3209 : edgeBlock 10 4019 2 0 := joinBlocks b3207 b3208
  have b3210 : edgeBlock 10 4019 2 4 := by decide +kernel
  have b3211 : edgeBlock 10 4019 3 0 := joinBlocks b3209 b3210
  have b3212 : edgeBlock 10 4019 3 8 := by decide +kernel
  have b3213 : edgeBlock 10 4019 4 0 := joinBlocks b3211 b3212
  have b3214 : edgeBlock 10 4019 4 16 := by decide +kernel
  have b3215 : edgeBlock 10 4019 5 0 := joinBlocks b3213 b3214
  have b3216 : edgeBlock 10 4019 5 32 := by decide +kernel
  have b3217 : edgeBlock 10 4019 6 0 := joinBlocks b3215 b3216
  have b3218 : edgeBlock 10 4019 6 64 := by decide +kernel
  have b3219 : edgeBlock 10 4019 7 0 := joinBlocks b3217 b3218
  have b3220 : edgeBlock 10 4019 7 128 := by decide +kernel
  have b3221 : edgeBlock 10 4019 8 0 := joinBlocks b3219 b3220
  have b3222 : edgeBlock 10 4019 8 256 := by decide +kernel
  have b3223 : edgeBlock 10 4019 9 0 := joinBlocks b3221 b3222
  have b3224 : edgeBlock 10 4019 9 512 := by decide +kernel
  have b3225 : edgeBlock 10 4019 10 0 := joinBlocks b3223 b3224
  have b3226 : passed 11 4019 := fromEdges (by decide +kernel) b3225
  have b3227 : edgeBlock 11 659 0 0 := fromChild (p := 4019) (by decide +kernel) b3226
  have b3228 : edgeBlock 11 659 0 1 := by decide +kernel
  have b3229 : edgeBlock 11 659 1 0 := joinBlocks b3227 b3228
  have b3230 : edgeBlock 11 659 0 2 := by decide +kernel
  have b3231 : edgeBlock 10 4423 1 0 := by decide +kernel
  exact ⟨b3229, b3230, b3231⟩

set_option maxHeartbeats 0 in
private theorem grp101 : edgeBlock 11 659 5 0 := by
  have b3232 : edgeBlock 10 4423 0 2 := by decide +kernel
  have b3233 : edgeBlock 9 45181 7 0 := by decide +kernel
  have b3234 : edgeBlock 9 45181 7 128 := by decide +kernel
  have b3235 : edgeBlock 9 45181 8 0 := joinBlocks b3233 b3234
  have b3236 : passed 10 45181 := fromEdges (by decide +kernel) b3235
  have b3237 : edgeBlock 10 4423 0 3 := fromChild (p := 45181) (by decide +kernel) b3236
  have b3238 : edgeBlock 10 4423 1 2 := joinBlocks b3232 b3237
  have b3239 : edgeBlock 10 4423 2 0 := joinBlocks grp100.2.2 b3238
  have b3240 : edgeBlock 10 4423 2 4 := by decide +kernel
  have b3241 : edgeBlock 10 4423 3 0 := joinBlocks b3239 b3240
  have b3242 : edgeBlock 10 4423 3 8 := by decide +kernel
  have b3243 : edgeBlock 10 4423 4 0 := joinBlocks b3241 b3242
  have b3244 : edgeBlock 10 4423 4 16 := by decide +kernel
  have b3245 : edgeBlock 10 4423 5 0 := joinBlocks b3243 b3244
  have b3246 : edgeBlock 10 4423 5 32 := by decide +kernel
  have b3247 : edgeBlock 10 4423 6 0 := joinBlocks b3245 b3246
  have b3248 : edgeBlock 10 4423 6 64 := by decide +kernel
  have b3249 : edgeBlock 10 4423 7 0 := joinBlocks b3247 b3248
  have b3250 : edgeBlock 10 4423 7 128 := by decide +kernel
  have b3251 : edgeBlock 10 4423 8 0 := joinBlocks b3249 b3250
  have b3252 : edgeBlock 10 4423 8 256 := by decide +kernel
  have b3253 : edgeBlock 10 4423 9 0 := joinBlocks b3251 b3252
  have b3254 : passed 11 4423 := fromEdges (by decide +kernel) b3253
  have b3255 : edgeBlock 11 659 0 3 := fromChild (p := 4423) (by decide +kernel) b3254
  have b3256 : edgeBlock 11 659 1 2 := joinBlocks grp100.2.1 b3255
  have b3257 : edgeBlock 11 659 2 0 := joinBlocks grp100.1 b3256
  have b3258 : edgeBlock 11 659 2 4 := by decide +kernel
  have b3259 : edgeBlock 11 659 3 0 := joinBlocks b3257 b3258
  have b3260 : edgeBlock 11 659 3 8 := by decide +kernel
  have b3261 : edgeBlock 11 659 4 0 := joinBlocks b3259 b3260
  have b3262 : edgeBlock 11 659 4 16 := by decide +kernel
  have b3263 : edgeBlock 11 659 5 0 := joinBlocks b3261 b3262
  exact b3263

set_option maxHeartbeats 0 in
private theorem grp102 : edgeBlock 12 23 4 0 ∧ passed 12 811 ∧ edgeBlock 12 23 1 16 ∧ edgeBlock 10 6553 7 0 := by
  have b3264 : edgeBlock 11 659 5 32 := by decide +kernel
  have b3265 : edgeBlock 11 659 6 0 := joinBlocks grp101 b3264
  have b3266 : edgeBlock 11 659 6 64 := by decide +kernel
  have b3267 : edgeBlock 11 659 7 0 := joinBlocks b3265 b3266
  have b3268 : edgeBlock 11 659 7 128 := by decide +kernel
  have b3269 : edgeBlock 11 659 8 0 := joinBlocks b3267 b3268
  have b3270 : edgeBlock 11 659 8 256 := by decide +kernel
  have b3271 : edgeBlock 11 659 9 0 := joinBlocks b3269 b3270
  have b3272 : edgeBlock 11 659 9 512 := by decide +kernel
  have b3273 : edgeBlock 11 659 10 0 := joinBlocks b3271 b3272
  have b3274 : passed 12 659 := fromEdges (by decide +kernel) b3273
  have b3275 : edgeBlock 12 23 0 15 := fromChild (p := 659) (by decide +kernel) b3274
  have b3276 : edgeBlock 12 23 1 14 := joinBlocks grp98.2.2.1 b3275
  have b3277 : edgeBlock 12 23 2 12 := joinBlocks grp98.2.1 b3276
  have b3278 : edgeBlock 12 23 3 8 := joinBlocks grp98.1 b3277
  have b3279 : edgeBlock 12 23 4 0 := joinBlocks grp97.1 b3278
  have b3280 : edgeBlock 11 811 6 0 := by decide +kernel
  have b3281 : edgeBlock 11 811 6 64 := by decide +kernel
  have b3282 : edgeBlock 11 811 7 0 := joinBlocks b3280 b3281
  have b3283 : edgeBlock 11 811 7 128 := by decide +kernel
  have b3284 : edgeBlock 11 811 8 0 := joinBlocks b3282 b3283
  have b3285 : edgeBlock 11 811 8 256 := by decide +kernel
  have b3286 : edgeBlock 11 811 9 0 := joinBlocks b3284 b3285
  have b3287 : edgeBlock 11 811 9 512 := by decide +kernel
  have b3288 : edgeBlock 11 811 10 0 := joinBlocks b3286 b3287
  have b3289 : passed 12 811 := fromEdges (by decide +kernel) b3288
  have b3290 : edgeBlock 12 23 0 16 := fromChild (p := 811) (by decide +kernel) b3289
  have b3291 : edgeBlock 12 23 0 17 := by decide +kernel
  have b3292 : edgeBlock 12 23 1 16 := joinBlocks b3290 b3291
  have b3293 : edgeBlock 10 6553 6 0 := by decide +kernel
  have b3294 : edgeBlock 10 6553 6 64 := by decide +kernel
  have b3295 : edgeBlock 10 6553 7 0 := joinBlocks b3293 b3294
  exact ⟨b3279, b3289, b3292, b3295⟩

set_option maxHeartbeats 0 in
private theorem grp103 : passed 12 983 ∧ edgeBlock 12 23 0 18 ∧ edgeBlock 11 751 1 0 ∧ edgeBlock 11 751 0 2 ∧ edgeBlock 10 10369 6 0 ∧ edgeBlock 10 10369 6 64 := by
  have b3296 : edgeBlock 10 6553 7 128 := by decide +kernel
  have b3297 : edgeBlock 10 6553 8 0 := joinBlocks grp102.2.2.2 b3296
  have b3298 : edgeBlock 10 6553 8 256 := by decide +kernel
  have b3299 : edgeBlock 10 6553 9 0 := joinBlocks b3297 b3298
  have b3300 : passed 11 6553 := fromEdges (by decide +kernel) b3299
  have b3301 : edgeBlock 11 983 0 0 := fromChild (p := 6553) (by decide +kernel) b3300
  have b3302 : edgeBlock 11 983 0 1 := by decide +kernel
  have b3303 : edgeBlock 11 983 1 0 := joinBlocks b3301 b3302
  have b3304 : edgeBlock 11 983 1 2 := by decide +kernel
  have b3305 : edgeBlock 11 983 2 0 := joinBlocks b3303 b3304
  have b3306 : edgeBlock 11 983 2 4 := by decide +kernel
  have b3307 : edgeBlock 11 983 3 0 := joinBlocks b3305 b3306
  have b3308 : edgeBlock 11 983 3 8 := by decide +kernel
  have b3309 : edgeBlock 11 983 4 0 := joinBlocks b3307 b3308
  have b3310 : edgeBlock 11 983 4 16 := by decide +kernel
  have b3311 : edgeBlock 11 983 5 0 := joinBlocks b3309 b3310
  have b3312 : edgeBlock 11 983 5 32 := by decide +kernel
  have b3313 : edgeBlock 11 983 6 0 := joinBlocks b3311 b3312
  have b3314 : edgeBlock 11 983 6 64 := by decide +kernel
  have b3315 : edgeBlock 11 983 7 0 := joinBlocks b3313 b3314
  have b3316 : edgeBlock 11 983 7 128 := by decide +kernel
  have b3317 : edgeBlock 11 983 8 0 := joinBlocks b3315 b3316
  have b3318 : edgeBlock 11 983 8 256 := by decide +kernel
  have b3319 : edgeBlock 11 983 9 0 := joinBlocks b3317 b3318
  have b3320 : edgeBlock 11 983 9 512 := by decide +kernel
  have b3321 : edgeBlock 11 983 10 0 := joinBlocks b3319 b3320
  have b3322 : passed 12 983 := fromEdges (by decide +kernel) b3321
  have b3323 : edgeBlock 12 23 0 18 := fromChild (p := 983) (by decide +kernel) b3322
  have b3324 : edgeBlock 11 751 1 0 := by decide +kernel
  have b3325 : edgeBlock 11 751 0 2 := by decide +kernel
  have b3326 : edgeBlock 10 10369 6 0 := by decide +kernel
  have b3327 : edgeBlock 10 10369 6 64 := by decide +kernel
  exact ⟨b3322, b3323, b3324, b3325, b3326, b3327⟩

set_option maxHeartbeats 0 in
private theorem grp104 : passed 12 751 ∧ edgeBlock 12 23 2 16 ∧ edgeBlock 12 23 0 20 ∧ edgeBlock 11 1249 4 0 ∧ edgeBlock 11 1249 4 16 := by
  have b3328 : edgeBlock 10 10369 7 0 := joinBlocks grp103.2.2.2.2.1 grp103.2.2.2.2.2
  have b3329 : edgeBlock 10 10369 7 128 := by decide +kernel
  have b3330 : edgeBlock 10 10369 8 0 := joinBlocks b3328 b3329
  have b3331 : passed 11 10369 := fromEdges (by decide +kernel) b3330
  have b3332 : edgeBlock 11 751 0 3 := fromChild (p := 10369) (by decide +kernel) b3331
  have b3333 : edgeBlock 11 751 1 2 := joinBlocks grp103.2.2.2.1 b3332
  have b3334 : edgeBlock 11 751 2 0 := joinBlocks grp103.2.2.1 b3333
  have b3335 : edgeBlock 11 751 2 4 := by decide +kernel
  have b3336 : edgeBlock 11 751 3 0 := joinBlocks b3334 b3335
  have b3337 : edgeBlock 11 751 3 8 := by decide +kernel
  have b3338 : edgeBlock 11 751 4 0 := joinBlocks b3336 b3337
  have b3339 : edgeBlock 11 751 4 16 := by decide +kernel
  have b3340 : edgeBlock 11 751 5 0 := joinBlocks b3338 b3339
  have b3341 : edgeBlock 11 751 5 32 := by decide +kernel
  have b3342 : edgeBlock 11 751 6 0 := joinBlocks b3340 b3341
  have b3343 : edgeBlock 11 751 6 64 := by decide +kernel
  have b3344 : edgeBlock 11 751 7 0 := joinBlocks b3342 b3343
  have b3345 : edgeBlock 11 751 7 128 := by decide +kernel
  have b3346 : edgeBlock 11 751 8 0 := joinBlocks b3344 b3345
  have b3347 : edgeBlock 11 751 8 256 := by decide +kernel
  have b3348 : edgeBlock 11 751 9 0 := joinBlocks b3346 b3347
  have b3349 : edgeBlock 11 751 9 512 := by decide +kernel
  have b3350 : edgeBlock 11 751 10 0 := joinBlocks b3348 b3349
  have b3351 : passed 12 751 := fromEdges (by decide +kernel) b3350
  have b3352 : edgeBlock 12 23 0 19 := fromChild (p := 751) (by decide +kernel) b3351
  have b3353 : edgeBlock 12 23 1 18 := joinBlocks grp103.2.1 b3352
  have b3354 : edgeBlock 12 23 2 16 := joinBlocks grp102.2.2.1 b3353
  have b3355 : edgeBlock 12 23 0 20 := by decide +kernel
  have b3356 : edgeBlock 11 1249 3 0 := by decide +kernel
  have b3357 : edgeBlock 11 1249 3 8 := by decide +kernel
  have b3358 : edgeBlock 11 1249 4 0 := joinBlocks b3356 b3357
  have b3359 : edgeBlock 11 1249 4 16 := by decide +kernel
  exact ⟨b3351, b3354, b3355, b3358, b3359⟩

set_option maxHeartbeats 0 in
private theorem grp105 : passed 12 1249 ∧ edgeBlock 12 23 3 16 ∧ passed 12 1429 ∧ edgeBlock 12 23 2 24 ∧ edgeBlock 12 23 1 28 ∧ edgeBlock 12 23 0 30 ∧ edgeBlock 10 7699 4 0 ∧ edgeBlock 10 7699 4 16 := by
  have b3360 : edgeBlock 11 1249 5 0 := joinBlocks grp104.2.2.2.1 grp104.2.2.2.2
  have b3361 : edgeBlock 11 1249 5 32 := by decide +kernel
  have b3362 : edgeBlock 11 1249 6 0 := joinBlocks b3360 b3361
  have b3363 : edgeBlock 11 1249 6 64 := by decide +kernel
  have b3364 : edgeBlock 11 1249 7 0 := joinBlocks b3362 b3363
  have b3365 : edgeBlock 11 1249 7 128 := by decide +kernel
  have b3366 : edgeBlock 11 1249 8 0 := joinBlocks b3364 b3365
  have b3367 : edgeBlock 11 1249 8 256 := by decide +kernel
  have b3368 : edgeBlock 11 1249 9 0 := joinBlocks b3366 b3367
  have b3369 : passed 12 1249 := fromEdges (by decide +kernel) b3368
  have b3370 : edgeBlock 12 23 0 21 := fromChild (p := 1249) (by decide +kernel) b3369
  have b3371 : edgeBlock 12 23 1 20 := joinBlocks grp104.2.2.1 b3370
  have b3372 : edgeBlock 12 23 1 22 := by decide +kernel
  have b3373 : edgeBlock 12 23 2 20 := joinBlocks b3371 b3372
  have b3374 : edgeBlock 12 23 3 16 := joinBlocks grp104.2.1 b3373
  have b3375 : edgeBlock 12 23 1 24 := by decide +kernel
  have b3376 : edgeBlock 12 23 0 26 := by decide +kernel
  have b3377 : edgeBlock 11 1429 6 0 := by decide +kernel
  have b3378 : edgeBlock 11 1429 6 64 := by decide +kernel
  have b3379 : edgeBlock 11 1429 7 0 := joinBlocks b3377 b3378
  have b3380 : edgeBlock 11 1429 7 128 := by decide +kernel
  have b3381 : edgeBlock 11 1429 8 0 := joinBlocks b3379 b3380
  have b3382 : edgeBlock 11 1429 8 256 := by decide +kernel
  have b3383 : edgeBlock 11 1429 9 0 := joinBlocks b3381 b3382
  have b3384 : passed 12 1429 := fromEdges (by decide +kernel) b3383
  have b3385 : edgeBlock 12 23 0 27 := fromChild (p := 1429) (by decide +kernel) b3384
  have b3386 : edgeBlock 12 23 1 26 := joinBlocks b3376 b3385
  have b3387 : edgeBlock 12 23 2 24 := joinBlocks b3375 b3386
  have b3388 : edgeBlock 12 23 1 28 := by decide +kernel
  have b3389 : edgeBlock 12 23 0 30 := by decide +kernel
  have b3390 : edgeBlock 10 7699 4 0 := by decide +kernel
  have b3391 : edgeBlock 10 7699 4 16 := by decide +kernel
  exact ⟨b3369, b3374, b3384, b3387, b3388, b3389, b3390, b3391⟩

set_option maxHeartbeats 0 in
private theorem grp106 : passed 12 1283 ∧ edgeBlock 12 23 1 30 := by
  have b3392 : edgeBlock 10 7699 5 0 := joinBlocks grp105.2.2.2.2.2.2.1 grp105.2.2.2.2.2.2.2
  have b3393 : edgeBlock 10 7699 5 32 := by decide +kernel
  have b3394 : edgeBlock 10 7699 6 0 := joinBlocks b3392 b3393
  have b3395 : edgeBlock 10 7699 6 64 := by decide +kernel
  have b3396 : edgeBlock 10 7699 7 0 := joinBlocks b3394 b3395
  have b3397 : edgeBlock 10 7699 7 128 := by decide +kernel
  have b3398 : edgeBlock 10 7699 8 0 := joinBlocks b3396 b3397
  have b3399 : edgeBlock 10 7699 8 256 := by decide +kernel
  have b3400 : edgeBlock 10 7699 9 0 := joinBlocks b3398 b3399
  have b3401 : passed 11 7699 := fromEdges (by decide +kernel) b3400
  have b3402 : edgeBlock 11 1283 0 0 := fromChild (p := 7699) (by decide +kernel) b3401
  have b3403 : edgeBlock 11 1283 0 1 := by decide +kernel
  have b3404 : edgeBlock 11 1283 1 0 := joinBlocks b3402 b3403
  have b3405 : edgeBlock 11 1283 1 2 := by decide +kernel
  have b3406 : edgeBlock 11 1283 2 0 := joinBlocks b3404 b3405
  have b3407 : edgeBlock 11 1283 2 4 := by decide +kernel
  have b3408 : edgeBlock 11 1283 3 0 := joinBlocks b3406 b3407
  have b3409 : edgeBlock 11 1283 3 8 := by decide +kernel
  have b3410 : edgeBlock 11 1283 4 0 := joinBlocks b3408 b3409
  have b3411 : edgeBlock 11 1283 4 16 := by decide +kernel
  have b3412 : edgeBlock 11 1283 5 0 := joinBlocks b3410 b3411
  have b3413 : edgeBlock 11 1283 5 32 := by decide +kernel
  have b3414 : edgeBlock 11 1283 6 0 := joinBlocks b3412 b3413
  have b3415 : edgeBlock 11 1283 6 64 := by decide +kernel
  have b3416 : edgeBlock 11 1283 7 0 := joinBlocks b3414 b3415
  have b3417 : edgeBlock 11 1283 7 128 := by decide +kernel
  have b3418 : edgeBlock 11 1283 8 0 := joinBlocks b3416 b3417
  have b3419 : edgeBlock 11 1283 8 256 := by decide +kernel
  have b3420 : edgeBlock 11 1283 9 0 := joinBlocks b3418 b3419
  have b3421 : passed 12 1283 := fromEdges (by decide +kernel) b3420
  have b3422 : edgeBlock 12 23 0 31 := fromChild (p := 1283) (by decide +kernel) b3421
  have b3423 : edgeBlock 12 23 1 30 := joinBlocks grp105.2.2.2.2.2.1 b3422
  exact ⟨b3421, b3423⟩

set_option maxHeartbeats 0 in
private theorem grp107 : edgeBlock 12 23 5 0 ∧ passed 12 1931 ∧ edgeBlock 12 23 2 32 ∧ edgeBlock 12 23 0 36 ∧ edgeBlock 10 6397 6 0 ∧ edgeBlock 10 6397 6 64 := by
  have b3424 : edgeBlock 12 23 2 28 := joinBlocks grp105.2.2.2.2.1 grp106.2
  have b3425 : edgeBlock 12 23 3 24 := joinBlocks grp105.2.2.2.1 b3424
  have b3426 : edgeBlock 12 23 4 16 := joinBlocks grp105.2.1 b3425
  have b3427 : edgeBlock 12 23 5 0 := joinBlocks grp102.1 b3426
  have b3428 : edgeBlock 12 23 1 32 := by decide +kernel
  have b3429 : edgeBlock 11 1931 3 0 := by decide +kernel
  have b3430 : edgeBlock 11 1931 3 8 := by decide +kernel
  have b3431 : edgeBlock 11 1931 4 0 := joinBlocks b3429 b3430
  have b3432 : edgeBlock 11 1931 4 16 := by decide +kernel
  have b3433 : edgeBlock 11 1931 5 0 := joinBlocks b3431 b3432
  have b3434 : edgeBlock 11 1931 5 32 := by decide +kernel
  have b3435 : edgeBlock 11 1931 6 0 := joinBlocks b3433 b3434
  have b3436 : edgeBlock 11 1931 6 64 := by decide +kernel
  have b3437 : edgeBlock 11 1931 7 0 := joinBlocks b3435 b3436
  have b3438 : edgeBlock 11 1931 7 128 := by decide +kernel
  have b3439 : edgeBlock 11 1931 8 0 := joinBlocks b3437 b3438
  have b3440 : edgeBlock 11 1931 8 256 := by decide +kernel
  have b3441 : edgeBlock 11 1931 9 0 := joinBlocks b3439 b3440
  have b3442 : passed 12 1931 := fromEdges (by decide +kernel) b3441
  have b3443 : edgeBlock 12 23 0 34 := fromChild (p := 1931) (by decide +kernel) b3442
  have b3444 : edgeBlock 12 23 0 35 := by decide +kernel
  have b3445 : edgeBlock 12 23 1 34 := joinBlocks b3443 b3444
  have b3446 : edgeBlock 12 23 2 32 := joinBlocks b3428 b3445
  have b3447 : edgeBlock 11 1723 7 0 := by decide +kernel
  have b3448 : edgeBlock 11 1723 7 128 := by decide +kernel
  have b3449 : edgeBlock 11 1723 8 0 := joinBlocks b3447 b3448
  have b3450 : edgeBlock 11 1723 8 256 := by decide +kernel
  have b3451 : edgeBlock 11 1723 9 0 := joinBlocks b3449 b3450
  have b3452 : passed 12 1723 := fromEdges (by decide +kernel) b3451
  have b3453 : edgeBlock 12 23 0 36 := fromChild (p := 1723) (by decide +kernel) b3452
  have b3454 : edgeBlock 10 6397 6 0 := by decide +kernel
  have b3455 : edgeBlock 10 6397 6 64 := by decide +kernel
  exact ⟨b3427, b3442, b3446, b3453, b3454, b3455⟩

set_option maxHeartbeats 0 in
private theorem grp108 : passed 12 1223 ∧ edgeBlock 12 23 1 36 ∧ edgeBlock 12 23 0 38 ∧ edgeBlock 10 6491 2 0 := by
  have b3456 : edgeBlock 10 6397 7 0 := joinBlocks grp107.2.2.2.2.1 grp107.2.2.2.2.2
  have b3457 : edgeBlock 10 6397 7 128 := by decide +kernel
  have b3458 : edgeBlock 10 6397 8 0 := joinBlocks b3456 b3457
  have b3459 : edgeBlock 10 6397 8 256 := by decide +kernel
  have b3460 : edgeBlock 10 6397 9 0 := joinBlocks b3458 b3459
  have b3461 : passed 11 6397 := fromEdges (by decide +kernel) b3460
  have b3462 : edgeBlock 11 1223 0 0 := fromChild (p := 6397) (by decide +kernel) b3461
  have b3463 : edgeBlock 11 1223 0 1 := by decide +kernel
  have b3464 : edgeBlock 11 1223 1 0 := joinBlocks b3462 b3463
  have b3465 : edgeBlock 11 1223 1 2 := by decide +kernel
  have b3466 : edgeBlock 11 1223 2 0 := joinBlocks b3464 b3465
  have b3467 : edgeBlock 11 1223 2 4 := by decide +kernel
  have b3468 : edgeBlock 11 1223 3 0 := joinBlocks b3466 b3467
  have b3469 : edgeBlock 11 1223 3 8 := by decide +kernel
  have b3470 : edgeBlock 11 1223 4 0 := joinBlocks b3468 b3469
  have b3471 : edgeBlock 11 1223 4 16 := by decide +kernel
  have b3472 : edgeBlock 11 1223 5 0 := joinBlocks b3470 b3471
  have b3473 : edgeBlock 11 1223 5 32 := by decide +kernel
  have b3474 : edgeBlock 11 1223 6 0 := joinBlocks b3472 b3473
  have b3475 : edgeBlock 11 1223 6 64 := by decide +kernel
  have b3476 : edgeBlock 11 1223 7 0 := joinBlocks b3474 b3475
  have b3477 : edgeBlock 11 1223 7 128 := by decide +kernel
  have b3478 : edgeBlock 11 1223 8 0 := joinBlocks b3476 b3477
  have b3479 : edgeBlock 11 1223 8 256 := by decide +kernel
  have b3480 : edgeBlock 11 1223 9 0 := joinBlocks b3478 b3479
  have b3481 : passed 12 1223 := fromEdges (by decide +kernel) b3480
  have b3482 : edgeBlock 12 23 0 37 := fromChild (p := 1223) (by decide +kernel) b3481
  have b3483 : edgeBlock 12 23 1 36 := joinBlocks grp107.2.2.2.1 b3482
  have b3484 : edgeBlock 12 23 0 38 := by decide +kernel
  have b3485 : edgeBlock 10 6491 1 0 := by decide +kernel
  have b3486 : edgeBlock 10 6491 1 2 := by decide +kernel
  have b3487 : edgeBlock 10 6491 2 0 := joinBlocks b3485 b3486
  exact ⟨b3481, b3483, b3484, b3487⟩

set_option maxHeartbeats 0 in
private theorem grp109 : edgeBlock 11 1399 8 0 := by
  have b3488 : edgeBlock 10 6491 2 4 := by decide +kernel
  have b3489 : edgeBlock 10 6491 3 0 := joinBlocks grp108.2.2.2 b3488
  have b3490 : edgeBlock 10 6491 3 8 := by decide +kernel
  have b3491 : edgeBlock 10 6491 4 0 := joinBlocks b3489 b3490
  have b3492 : edgeBlock 10 6491 4 16 := by decide +kernel
  have b3493 : edgeBlock 10 6491 5 0 := joinBlocks b3491 b3492
  have b3494 : edgeBlock 10 6491 5 32 := by decide +kernel
  have b3495 : edgeBlock 10 6491 6 0 := joinBlocks b3493 b3494
  have b3496 : edgeBlock 10 6491 6 64 := by decide +kernel
  have b3497 : edgeBlock 10 6491 7 0 := joinBlocks b3495 b3496
  have b3498 : edgeBlock 10 6491 7 128 := by decide +kernel
  have b3499 : edgeBlock 10 6491 8 0 := joinBlocks b3497 b3498
  have b3500 : edgeBlock 10 6491 8 256 := by decide +kernel
  have b3501 : edgeBlock 10 6491 9 0 := joinBlocks b3499 b3500
  have b3502 : passed 11 6491 := fromEdges (by decide +kernel) b3501
  have b3503 : edgeBlock 11 1399 0 0 := fromChild (p := 6491) (by decide +kernel) b3502
  have b3504 : edgeBlock 11 1399 0 1 := by decide +kernel
  have b3505 : edgeBlock 11 1399 1 0 := joinBlocks b3503 b3504
  have b3506 : edgeBlock 11 1399 1 2 := by decide +kernel
  have b3507 : edgeBlock 11 1399 2 0 := joinBlocks b3505 b3506
  have b3508 : edgeBlock 11 1399 2 4 := by decide +kernel
  have b3509 : edgeBlock 11 1399 3 0 := joinBlocks b3507 b3508
  have b3510 : edgeBlock 11 1399 3 8 := by decide +kernel
  have b3511 : edgeBlock 11 1399 4 0 := joinBlocks b3509 b3510
  have b3512 : edgeBlock 11 1399 4 16 := by decide +kernel
  have b3513 : edgeBlock 11 1399 5 0 := joinBlocks b3511 b3512
  have b3514 : edgeBlock 11 1399 5 32 := by decide +kernel
  have b3515 : edgeBlock 11 1399 6 0 := joinBlocks b3513 b3514
  have b3516 : edgeBlock 11 1399 6 64 := by decide +kernel
  have b3517 : edgeBlock 11 1399 7 0 := joinBlocks b3515 b3516
  have b3518 : edgeBlock 11 1399 7 128 := by decide +kernel
  have b3519 : edgeBlock 11 1399 8 0 := joinBlocks b3517 b3518
  exact b3519

set_option maxHeartbeats 0 in
private theorem grp110 : passed 12 1399 ∧ edgeBlock 12 23 3 32 ∧ edgeBlock 11 1583 0 0 ∧ edgeBlock 9 37357 2 0 ∧ edgeBlock 9 37357 2 4 := by
  have b3520 : edgeBlock 11 1399 8 256 := by decide +kernel
  have b3521 : edgeBlock 11 1399 9 0 := joinBlocks grp109 b3520
  have b3522 : passed 12 1399 := fromEdges (by decide +kernel) b3521
  have b3523 : edgeBlock 12 23 0 39 := fromChild (p := 1399) (by decide +kernel) b3522
  have b3524 : edgeBlock 12 23 1 38 := joinBlocks grp108.2.2.1 b3523
  have b3525 : edgeBlock 12 23 2 36 := joinBlocks grp108.2.1 b3524
  have b3526 : edgeBlock 12 23 3 32 := joinBlocks grp107.2.2.1 b3525
  have b3527 : edgeBlock 11 1583 0 0 := by decide +kernel
  have b3528 : edgeBlock 8 136813 0 0 := by decide +kernel
  have b3529 : edgeBlock 8 136813 0 1 := by decide +kernel
  have b3530 : edgeBlock 8 136813 1 0 := joinBlocks b3528 b3529
  have b3531 : edgeBlock 8 136813 1 2 := by decide +kernel
  have b3532 : edgeBlock 8 136813 2 0 := joinBlocks b3530 b3531
  have b3533 : edgeBlock 8 136813 2 4 := by decide +kernel
  have b3534 : edgeBlock 8 136813 3 0 := joinBlocks b3532 b3533
  have b3535 : edgeBlock 8 136813 3 8 := by decide +kernel
  have b3536 : edgeBlock 8 136813 4 0 := joinBlocks b3534 b3535
  have b3537 : edgeBlock 8 136813 4 16 := by decide +kernel
  have b3538 : edgeBlock 8 136813 5 0 := joinBlocks b3536 b3537
  have b3539 : edgeBlock 8 136813 5 32 := by decide +kernel
  have b3540 : edgeBlock 8 136813 6 0 := joinBlocks b3538 b3539
  have b3541 : edgeBlock 8 136813 6 64 := by decide +kernel
  have b3542 : edgeBlock 8 136813 7 0 := joinBlocks b3540 b3541
  have b3543 : edgeBlock 8 136813 7 128 := by decide +kernel
  have b3544 : edgeBlock 8 136813 8 0 := joinBlocks b3542 b3543
  have b3545 : passed 9 136813 := fromEdges (by decide +kernel) b3544
  have b3546 : edgeBlock 9 37357 0 0 := fromChild (p := 136813) (by decide +kernel) b3545
  have b3547 : edgeBlock 9 37357 0 1 := by decide +kernel
  have b3548 : edgeBlock 9 37357 1 0 := joinBlocks b3546 b3547
  have b3549 : edgeBlock 9 37357 1 2 := by decide +kernel
  have b3550 : edgeBlock 9 37357 2 0 := joinBlocks b3548 b3549
  have b3551 : edgeBlock 9 37357 2 4 := by decide +kernel
  exact ⟨b3522, b3526, b3527, b3550, b3551⟩

set_option maxHeartbeats 0 in
private theorem grp111 : edgeBlock 11 1583 1 0 := by
  have b3552 : edgeBlock 9 37357 3 0 := joinBlocks grp110.2.2.2.1 grp110.2.2.2.2
  have b3553 : edgeBlock 9 37357 3 8 := by decide +kernel
  have b3554 : edgeBlock 9 37357 4 0 := joinBlocks b3552 b3553
  have b3555 : edgeBlock 9 37357 4 16 := by decide +kernel
  have b3556 : edgeBlock 9 37357 5 0 := joinBlocks b3554 b3555
  have b3557 : edgeBlock 9 37357 5 32 := by decide +kernel
  have b3558 : edgeBlock 9 37357 6 0 := joinBlocks b3556 b3557
  have b3559 : edgeBlock 9 37357 6 64 := by decide +kernel
  have b3560 : edgeBlock 9 37357 7 0 := joinBlocks b3558 b3559
  have b3561 : edgeBlock 9 37357 7 128 := by decide +kernel
  have b3562 : edgeBlock 9 37357 8 0 := joinBlocks b3560 b3561
  have b3563 : passed 10 37357 := fromEdges (by decide +kernel) b3562
  have b3564 : edgeBlock 10 9397 0 0 := fromChild (p := 37357) (by decide +kernel) b3563
  have b3565 : edgeBlock 10 9397 0 1 := by decide +kernel
  have b3566 : edgeBlock 10 9397 1 0 := joinBlocks b3564 b3565
  have b3567 : edgeBlock 10 9397 1 2 := by decide +kernel
  have b3568 : edgeBlock 10 9397 2 0 := joinBlocks b3566 b3567
  have b3569 : edgeBlock 10 9397 2 4 := by decide +kernel
  have b3570 : edgeBlock 10 9397 3 0 := joinBlocks b3568 b3569
  have b3571 : edgeBlock 10 9397 3 8 := by decide +kernel
  have b3572 : edgeBlock 10 9397 4 0 := joinBlocks b3570 b3571
  have b3573 : edgeBlock 10 9397 4 16 := by decide +kernel
  have b3574 : edgeBlock 10 9397 5 0 := joinBlocks b3572 b3573
  have b3575 : edgeBlock 10 9397 5 32 := by decide +kernel
  have b3576 : edgeBlock 10 9397 6 0 := joinBlocks b3574 b3575
  have b3577 : edgeBlock 10 9397 6 64 := by decide +kernel
  have b3578 : edgeBlock 10 9397 7 0 := joinBlocks b3576 b3577
  have b3579 : edgeBlock 10 9397 7 128 := by decide +kernel
  have b3580 : edgeBlock 10 9397 8 0 := joinBlocks b3578 b3579
  have b3581 : passed 11 9397 := fromEdges (by decide +kernel) b3580
  have b3582 : edgeBlock 11 1583 0 1 := fromChild (p := 9397) (by decide +kernel) b3581
  have b3583 : edgeBlock 11 1583 1 0 := joinBlocks grp110.2.2.1 b3582
  exact b3583

set_option maxHeartbeats 0 in
private theorem grp112 : edgeBlock 12 23 4 32 ∧ edgeBlock 12 23 3 48 := by
  have b3584 : edgeBlock 11 1583 1 2 := by decide +kernel
  have b3585 : edgeBlock 11 1583 2 0 := joinBlocks grp111 b3584
  have b3586 : edgeBlock 11 1583 2 4 := by decide +kernel
  have b3587 : edgeBlock 11 1583 3 0 := joinBlocks b3585 b3586
  have b3588 : edgeBlock 11 1583 3 8 := by decide +kernel
  have b3589 : edgeBlock 11 1583 4 0 := joinBlocks b3587 b3588
  have b3590 : edgeBlock 11 1583 4 16 := by decide +kernel
  have b3591 : edgeBlock 11 1583 5 0 := joinBlocks b3589 b3590
  have b3592 : edgeBlock 11 1583 5 32 := by decide +kernel
  have b3593 : edgeBlock 11 1583 6 0 := joinBlocks b3591 b3592
  have b3594 : edgeBlock 11 1583 6 64 := by decide +kernel
  have b3595 : edgeBlock 11 1583 7 0 := joinBlocks b3593 b3594
  have b3596 : edgeBlock 11 1583 7 128 := by decide +kernel
  have b3597 : edgeBlock 11 1583 8 0 := joinBlocks b3595 b3596
  have b3598 : edgeBlock 11 1583 8 256 := by decide +kernel
  have b3599 : edgeBlock 11 1583 9 0 := joinBlocks b3597 b3598
  have b3600 : passed 12 1583 := fromEdges (by decide +kernel) b3599
  have b3601 : edgeBlock 12 23 0 40 := fromChild (p := 1583) (by decide +kernel) b3600
  have b3602 : edgeBlock 12 23 0 41 := by decide +kernel
  have b3603 : edgeBlock 12 23 1 40 := joinBlocks b3601 b3602
  have b3604 : edgeBlock 12 23 1 42 := by decide +kernel
  have b3605 : edgeBlock 12 23 2 40 := joinBlocks b3603 b3604
  have b3606 : edgeBlock 12 23 2 44 := by decide +kernel
  have b3607 : edgeBlock 12 23 3 40 := joinBlocks b3605 b3606
  have b3608 : edgeBlock 12 23 4 32 := joinBlocks grp110.2.1 b3607
  have b3609 : edgeBlock 12 23 0 48 := by decide +kernel
  have b3610 : edgeBlock 12 23 0 49 := by decide +kernel
  have b3611 : edgeBlock 12 23 1 48 := joinBlocks b3609 b3610
  have b3612 : edgeBlock 12 23 1 50 := by decide +kernel
  have b3613 : edgeBlock 12 23 2 48 := joinBlocks b3611 b3612
  have b3614 : edgeBlock 12 23 2 52 := by decide +kernel
  have b3615 : edgeBlock 12 23 3 48 := joinBlocks b3613 b3614
  exact ⟨b3608, b3615⟩

set_option maxHeartbeats 0 in
private theorem grp113 : passed 12 2621 ∧ edgeBlock 12 23 6 0 ∧ edgeBlock 12 23 3 64 ∧ passed 12 2203 ∧ edgeBlock 12 23 2 72 := by
  have b3616 : edgeBlock 12 23 2 56 := by decide +kernel
  have b3617 : edgeBlock 12 23 1 60 := by decide +kernel
  have b3618 : edgeBlock 12 23 0 62 := by decide +kernel
  have b3619 : edgeBlock 11 2621 3 0 := by decide +kernel
  have b3620 : edgeBlock 11 2621 3 8 := by decide +kernel
  have b3621 : edgeBlock 11 2621 4 0 := joinBlocks b3619 b3620
  have b3622 : edgeBlock 11 2621 4 16 := by decide +kernel
  have b3623 : edgeBlock 11 2621 5 0 := joinBlocks b3621 b3622
  have b3624 : edgeBlock 11 2621 5 32 := by decide +kernel
  have b3625 : edgeBlock 11 2621 6 0 := joinBlocks b3623 b3624
  have b3626 : edgeBlock 11 2621 6 64 := by decide +kernel
  have b3627 : edgeBlock 11 2621 7 0 := joinBlocks b3625 b3626
  have b3628 : edgeBlock 11 2621 7 128 := by decide +kernel
  have b3629 : edgeBlock 11 2621 8 0 := joinBlocks b3627 b3628
  have b3630 : passed 12 2621 := fromEdges (by decide +kernel) b3629
  have b3631 : edgeBlock 12 23 0 63 := fromChild (p := 2621) (by decide +kernel) b3630
  have b3632 : edgeBlock 12 23 1 62 := joinBlocks b3618 b3631
  have b3633 : edgeBlock 12 23 2 60 := joinBlocks b3617 b3632
  have b3634 : edgeBlock 12 23 3 56 := joinBlocks b3616 b3633
  have b3635 : edgeBlock 12 23 4 48 := joinBlocks grp112.2 b3634
  have b3636 : edgeBlock 12 23 5 32 := joinBlocks grp112.1 b3635
  have b3637 : edgeBlock 12 23 6 0 := joinBlocks grp107.1 b3636
  have b3638 : edgeBlock 12 23 3 64 := by decide +kernel
  have b3639 : edgeBlock 12 23 0 72 := by decide +kernel
  have b3640 : edgeBlock 11 2203 7 0 := by decide +kernel
  have b3641 : edgeBlock 11 2203 7 128 := by decide +kernel
  have b3642 : edgeBlock 11 2203 8 0 := joinBlocks b3640 b3641
  have b3643 : passed 12 2203 := fromEdges (by decide +kernel) b3642
  have b3644 : edgeBlock 12 23 0 73 := fromChild (p := 2203) (by decide +kernel) b3643
  have b3645 : edgeBlock 12 23 1 72 := joinBlocks b3639 b3644
  have b3646 : edgeBlock 12 23 1 74 := by decide +kernel
  have b3647 : edgeBlock 12 23 2 72 := joinBlocks b3645 b3646
  exact ⟨b3630, b3637, b3638, b3643, b3647⟩

set_option maxHeartbeats 0 in
private theorem grp114 : passed 12 2647 ∧ edgeBlock 12 23 7 0 ∧ edgeBlock 12 23 5 128 ∧ edgeBlock 12 23 3 160 := by
  have b3648 : edgeBlock 12 23 1 76 := by decide +kernel
  have b3649 : edgeBlock 12 23 0 78 := by decide +kernel
  have b3650 : edgeBlock 11 2647 6 0 := by decide +kernel
  have b3651 : edgeBlock 11 2647 6 64 := by decide +kernel
  have b3652 : edgeBlock 11 2647 7 0 := joinBlocks b3650 b3651
  have b3653 : edgeBlock 11 2647 7 128 := by decide +kernel
  have b3654 : edgeBlock 11 2647 8 0 := joinBlocks b3652 b3653
  have b3655 : passed 12 2647 := fromEdges (by decide +kernel) b3654
  have b3656 : edgeBlock 12 23 0 79 := fromChild (p := 2647) (by decide +kernel) b3655
  have b3657 : edgeBlock 12 23 1 78 := joinBlocks b3649 b3656
  have b3658 : edgeBlock 12 23 2 76 := joinBlocks b3648 b3657
  have b3659 : edgeBlock 12 23 3 72 := joinBlocks grp113.2.2.2.2 b3658
  have b3660 : edgeBlock 12 23 4 64 := joinBlocks grp113.2.2.1 b3659
  have b3661 : edgeBlock 12 23 1 80 := by decide +kernel
  have b3662 : edgeBlock 12 23 1 82 := by decide +kernel
  have b3663 : edgeBlock 12 23 2 80 := joinBlocks b3661 b3662
  have b3664 : edgeBlock 12 23 2 84 := by decide +kernel
  have b3665 : edgeBlock 12 23 3 80 := joinBlocks b3663 b3664
  have b3666 : edgeBlock 12 23 3 88 := by decide +kernel
  have b3667 : edgeBlock 12 23 4 80 := joinBlocks b3665 b3666
  have b3668 : edgeBlock 12 23 5 64 := joinBlocks b3660 b3667
  have b3669 : edgeBlock 12 23 3 96 := by decide +kernel
  have b3670 : edgeBlock 12 23 3 104 := by decide +kernel
  have b3671 : edgeBlock 12 23 4 96 := joinBlocks b3669 b3670
  have b3672 : edgeBlock 12 23 4 112 := by decide +kernel
  have b3673 : edgeBlock 12 23 5 96 := joinBlocks b3671 b3672
  have b3674 : edgeBlock 12 23 6 64 := joinBlocks b3668 b3673
  have b3675 : edgeBlock 12 23 7 0 := joinBlocks grp113.2.1 b3674
  have b3676 : edgeBlock 12 23 4 128 := by decide +kernel
  have b3677 : edgeBlock 12 23 4 144 := by decide +kernel
  have b3678 : edgeBlock 12 23 5 128 := joinBlocks b3676 b3677
  have b3679 : edgeBlock 12 23 3 160 := by decide +kernel
  exact ⟨b3655, b3675, b3678, b3679⟩

set_option maxHeartbeats 0 in
private theorem grp115 : edgeBlock 12 23 10 0 ∧ edgeBlock 12 23 8 1024 ∧ edgeBlock 12 23 8 1280 := by
  have b3680 : edgeBlock 12 23 3 168 := by decide +kernel
  have b3681 : edgeBlock 12 23 4 160 := joinBlocks grp114.2.2.2 b3680
  have b3682 : edgeBlock 12 23 4 176 := by decide +kernel
  have b3683 : edgeBlock 12 23 5 160 := joinBlocks b3681 b3682
  have b3684 : edgeBlock 12 23 6 128 := joinBlocks grp114.2.2.1 b3683
  have b3685 : edgeBlock 12 23 6 192 := by decide +kernel
  have b3686 : edgeBlock 12 23 7 128 := joinBlocks b3684 b3685
  have b3687 : edgeBlock 12 23 8 0 := joinBlocks grp114.2.1 b3686
  have b3688 : edgeBlock 12 23 4 256 := by decide +kernel
  have b3689 : edgeBlock 12 23 4 272 := by decide +kernel
  have b3690 : edgeBlock 12 23 5 256 := joinBlocks b3688 b3689
  have b3691 : edgeBlock 12 23 5 288 := by decide +kernel
  have b3692 : edgeBlock 12 23 6 256 := joinBlocks b3690 b3691
  have b3693 : edgeBlock 12 23 6 320 := by decide +kernel
  have b3694 : edgeBlock 12 23 7 256 := joinBlocks b3692 b3693
  have b3695 : edgeBlock 12 23 6 384 := by decide +kernel
  have b3696 : edgeBlock 12 23 6 448 := by decide +kernel
  have b3697 : edgeBlock 12 23 7 384 := joinBlocks b3695 b3696
  have b3698 : edgeBlock 12 23 8 256 := joinBlocks b3694 b3697
  have b3699 : edgeBlock 12 23 9 0 := joinBlocks b3687 b3698
  have b3700 : edgeBlock 12 23 6 512 := by decide +kernel
  have b3701 : edgeBlock 12 23 6 576 := by decide +kernel
  have b3702 : edgeBlock 12 23 7 512 := joinBlocks b3700 b3701
  have b3703 : edgeBlock 12 23 7 640 := by decide +kernel
  have b3704 : edgeBlock 12 23 8 512 := joinBlocks b3702 b3703
  have b3705 : edgeBlock 12 23 7 768 := by decide +kernel
  have b3706 : edgeBlock 12 23 7 896 := by decide +kernel
  have b3707 : edgeBlock 12 23 8 768 := joinBlocks b3705 b3706
  have b3708 : edgeBlock 12 23 9 512 := joinBlocks b3704 b3707
  have b3709 : edgeBlock 12 23 10 0 := joinBlocks b3699 b3708
  have b3710 : edgeBlock 12 23 8 1024 := by decide +kernel
  have b3711 : edgeBlock 12 23 8 1280 := by decide +kernel
  exact ⟨b3709, b3710, b3711⟩

set_option maxHeartbeats 0 in
private theorem grp116 : seedBlock 2 0 ∧ seedBlock 0 4 ∧ edgeBlock 11 137 1 0 ∧ edgeBlock 11 137 0 2 ∧ edgeBlock 10 1597 2 0 ∧ edgeBlock 10 1597 1 4 := by
  have b3712 : edgeBlock 12 23 9 1024 := joinBlocks grp115.2.1 grp115.2.2
  have b3713 : edgeBlock 12 23 9 1536 := by decide +kernel
  have b3714 : edgeBlock 12 23 10 1024 := joinBlocks b3712 b3713
  have b3715 : edgeBlock 12 23 11 0 := joinBlocks grp115.1 b3714
  have b3716 : edgeBlock 12 23 9 2048 := by decide +kernel
  have b3717 : edgeBlock 12 23 9 2560 := by decide +kernel
  have b3718 : edgeBlock 12 23 10 2048 := joinBlocks b3716 b3717
  have b3719 : edgeBlock 12 23 9 3072 := by decide +kernel
  have b3720 : edgeBlock 12 23 9 3584 := by decide +kernel
  have b3721 : edgeBlock 12 23 10 3072 := joinBlocks b3719 b3720
  have b3722 : edgeBlock 12 23 11 2048 := joinBlocks b3718 b3721
  have b3723 : edgeBlock 12 23 12 0 := joinBlocks b3715 b3722
  have b3724 : edgeBlock 12 23 9 4096 := by decide +kernel
  have b3725 : edgeBlock 12 23 9 4608 := by decide +kernel
  have b3726 : edgeBlock 12 23 10 4096 := joinBlocks b3724 b3725
  have b3727 : edgeBlock 12 23 10 5120 := by decide +kernel
  have b3728 : edgeBlock 12 23 11 4096 := joinBlocks b3726 b3727
  have b3729 : edgeBlock 12 23 10 6144 := by decide +kernel
  have b3730 : edgeBlock 12 23 10 7168 := by decide +kernel
  have b3731 : edgeBlock 12 23 11 6144 := joinBlocks b3729 b3730
  have b3732 : edgeBlock 12 23 12 4096 := joinBlocks b3728 b3731
  have b3733 : edgeBlock 12 23 13 0 := joinBlocks b3723 b3732
  have b3734 : passed 13 23 := fromEdges (by decide +kernel) b3733
  have b3735 : seedBlock 0 2 := seedFromChild b3734
  have b3736 : seedBlock 0 3 := by decide +kernel
  have b3737 : seedBlock 1 2 := joinBlocks b3735 b3736
  have b3738 : seedBlock 2 0 := joinBlocks grp56.1 b3737
  have b3739 : seedBlock 0 4 := by decide +kernel
  have b3740 : edgeBlock 11 137 1 0 := by decide +kernel
  have b3741 : edgeBlock 11 137 0 2 := by decide +kernel
  have b3742 : edgeBlock 10 1597 2 0 := by decide +kernel
  have b3743 : edgeBlock 10 1597 1 4 := by decide +kernel
  exact ⟨b3738, b3739, b3740, b3741, b3742, b3743⟩

set_option maxHeartbeats 0 in
private theorem grp117 : edgeBlock 10 1597 4 0 ∧ edgeBlock 10 1597 1 16 ∧ passed 10 41983 := by
  have b3744 : edgeBlock 9 22571 6 0 := by decide +kernel
  have b3745 : edgeBlock 9 22571 6 64 := by decide +kernel
  have b3746 : edgeBlock 9 22571 7 0 := joinBlocks b3744 b3745
  have b3747 : edgeBlock 9 22571 7 128 := by decide +kernel
  have b3748 : edgeBlock 9 22571 8 0 := joinBlocks b3746 b3747
  have b3749 : edgeBlock 9 22571 8 256 := by decide +kernel
  have b3750 : edgeBlock 9 22571 9 0 := joinBlocks b3748 b3749
  have b3751 : passed 10 22571 := fromEdges (by decide +kernel) b3750
  have b3752 : edgeBlock 10 1597 0 6 := fromChild (p := 22571) (by decide +kernel) b3751
  have b3753 : edgeBlock 10 1597 0 7 := by decide +kernel
  have b3754 : edgeBlock 10 1597 1 6 := joinBlocks b3752 b3753
  have b3755 : edgeBlock 10 1597 2 4 := joinBlocks grp116.2.2.2.2.2 b3754
  have b3756 : edgeBlock 10 1597 3 0 := joinBlocks grp116.2.2.2.2.1 b3755
  have b3757 : edgeBlock 10 1597 3 8 := by decide +kernel
  have b3758 : edgeBlock 10 1597 4 0 := joinBlocks b3756 b3757
  have b3759 : edgeBlock 10 1597 1 16 := by decide +kernel
  have b3760 : edgeBlock 9 41983 1 0 := by decide +kernel
  have b3761 : edgeBlock 9 41983 1 2 := by decide +kernel
  have b3762 : edgeBlock 9 41983 2 0 := joinBlocks b3760 b3761
  have b3763 : edgeBlock 9 41983 2 4 := by decide +kernel
  have b3764 : edgeBlock 9 41983 3 0 := joinBlocks b3762 b3763
  have b3765 : edgeBlock 9 41983 3 8 := by decide +kernel
  have b3766 : edgeBlock 9 41983 4 0 := joinBlocks b3764 b3765
  have b3767 : edgeBlock 9 41983 4 16 := by decide +kernel
  have b3768 : edgeBlock 9 41983 5 0 := joinBlocks b3766 b3767
  have b3769 : edgeBlock 9 41983 5 32 := by decide +kernel
  have b3770 : edgeBlock 9 41983 6 0 := joinBlocks b3768 b3769
  have b3771 : edgeBlock 9 41983 6 64 := by decide +kernel
  have b3772 : edgeBlock 9 41983 7 0 := joinBlocks b3770 b3771
  have b3773 : edgeBlock 9 41983 7 128 := by decide +kernel
  have b3774 : edgeBlock 9 41983 8 0 := joinBlocks b3772 b3773
  have b3775 : passed 10 41983 := fromEdges (by decide +kernel) b3774
  exact ⟨b3758, b3759, b3775⟩

set_option maxHeartbeats 0 in
private theorem grp118 : edgeBlock 11 137 2 0 ∧ edgeBlock 11 137 1 4 ∧ edgeBlock 10 2441 2 0 ∧ edgeBlock 9 22511 8 0 := by
  have b3776 : edgeBlock 10 1597 0 18 := fromChild (p := 41983) (by decide +kernel) grp117.2.2
  have b3777 : edgeBlock 10 1597 0 19 := by decide +kernel
  have b3778 : edgeBlock 10 1597 1 18 := joinBlocks b3776 b3777
  have b3779 : edgeBlock 10 1597 2 16 := joinBlocks grp117.2.1 b3778
  have b3780 : edgeBlock 10 1597 2 20 := by decide +kernel
  have b3781 : edgeBlock 10 1597 3 16 := joinBlocks b3779 b3780
  have b3782 : edgeBlock 10 1597 3 24 := by decide +kernel
  have b3783 : edgeBlock 10 1597 4 16 := joinBlocks b3781 b3782
  have b3784 : edgeBlock 10 1597 5 0 := joinBlocks grp117.1 b3783
  have b3785 : edgeBlock 10 1597 3 32 := by decide +kernel
  have b3786 : edgeBlock 10 1597 3 40 := by decide +kernel
  have b3787 : edgeBlock 10 1597 4 32 := joinBlocks b3785 b3786
  have b3788 : edgeBlock 10 1597 4 48 := by decide +kernel
  have b3789 : edgeBlock 10 1597 5 32 := joinBlocks b3787 b3788
  have b3790 : edgeBlock 10 1597 6 0 := joinBlocks b3784 b3789
  have b3791 : edgeBlock 10 1597 6 64 := by decide +kernel
  have b3792 : edgeBlock 10 1597 7 0 := joinBlocks b3790 b3791
  have b3793 : edgeBlock 10 1597 7 128 := by decide +kernel
  have b3794 : edgeBlock 10 1597 8 0 := joinBlocks b3792 b3793
  have b3795 : edgeBlock 10 1597 8 256 := by decide +kernel
  have b3796 : edgeBlock 10 1597 9 0 := joinBlocks b3794 b3795
  have b3797 : edgeBlock 10 1597 9 512 := by decide +kernel
  have b3798 : edgeBlock 10 1597 10 0 := joinBlocks b3796 b3797
  have b3799 : edgeBlock 10 1597 10 1024 := by decide +kernel
  have b3800 : edgeBlock 10 1597 11 0 := joinBlocks b3798 b3799
  have b3801 : passed 11 1597 := fromEdges (by decide +kernel) b3800
  have b3802 : edgeBlock 11 137 0 3 := fromChild (p := 1597) (by decide +kernel) b3801
  have b3803 : edgeBlock 11 137 1 2 := joinBlocks grp116.2.2.2.1 b3802
  have b3804 : edgeBlock 11 137 2 0 := joinBlocks grp116.2.2.1 b3803
  have b3805 : edgeBlock 11 137 1 4 := by decide +kernel
  have b3806 : edgeBlock 10 2441 2 0 := by decide +kernel
  have b3807 : edgeBlock 9 22511 8 0 := by decide +kernel
  exact ⟨b3804, b3805, b3806, b3807⟩

set_option maxHeartbeats 0 in
private theorem grp119 : edgeBlock 11 137 3 0 ∧ edgeBlock 11 137 2 8 ∧ edgeBlock 9 13907 5 0 ∧ edgeBlock 9 13907 5 32 := by
  have b3808 : edgeBlock 9 22511 8 256 := by decide +kernel
  have b3809 : edgeBlock 9 22511 9 0 := joinBlocks grp118.2.2.2 b3808
  have b3810 : passed 10 22511 := fromEdges (by decide +kernel) b3809
  have b3811 : edgeBlock 10 2441 0 4 := fromChild (p := 22511) (by decide +kernel) b3810
  have b3812 : edgeBlock 10 2441 0 5 := by decide +kernel
  have b3813 : edgeBlock 10 2441 1 4 := joinBlocks b3811 b3812
  have b3814 : edgeBlock 10 2441 1 6 := by decide +kernel
  have b3815 : edgeBlock 10 2441 2 4 := joinBlocks b3813 b3814
  have b3816 : edgeBlock 10 2441 3 0 := joinBlocks grp118.2.2.1 b3815
  have b3817 : edgeBlock 10 2441 3 8 := by decide +kernel
  have b3818 : edgeBlock 10 2441 4 0 := joinBlocks b3816 b3817
  have b3819 : edgeBlock 10 2441 4 16 := by decide +kernel
  have b3820 : edgeBlock 10 2441 5 0 := joinBlocks b3818 b3819
  have b3821 : edgeBlock 10 2441 5 32 := by decide +kernel
  have b3822 : edgeBlock 10 2441 6 0 := joinBlocks b3820 b3821
  have b3823 : edgeBlock 10 2441 6 64 := by decide +kernel
  have b3824 : edgeBlock 10 2441 7 0 := joinBlocks b3822 b3823
  have b3825 : edgeBlock 10 2441 7 128 := by decide +kernel
  have b3826 : edgeBlock 10 2441 8 0 := joinBlocks b3824 b3825
  have b3827 : edgeBlock 10 2441 8 256 := by decide +kernel
  have b3828 : edgeBlock 10 2441 9 0 := joinBlocks b3826 b3827
  have b3829 : edgeBlock 10 2441 9 512 := by decide +kernel
  have b3830 : edgeBlock 10 2441 10 0 := joinBlocks b3828 b3829
  have b3831 : passed 11 2441 := fromEdges (by decide +kernel) b3830
  have b3832 : edgeBlock 11 137 0 6 := fromChild (p := 2441) (by decide +kernel) b3831
  have b3833 : edgeBlock 11 137 0 7 := by decide +kernel
  have b3834 : edgeBlock 11 137 1 6 := joinBlocks b3832 b3833
  have b3835 : edgeBlock 11 137 2 4 := joinBlocks grp118.2.1 b3834
  have b3836 : edgeBlock 11 137 3 0 := joinBlocks grp118.1 b3835
  have b3837 : edgeBlock 11 137 2 8 := by decide +kernel
  have b3838 : edgeBlock 9 13907 5 0 := by decide +kernel
  have b3839 : edgeBlock 9 13907 5 32 := by decide +kernel
  exact ⟨b3836, b3837, b3838, b3839⟩

set_option maxHeartbeats 0 in
private theorem grp120 : edgeBlock 10 2591 7 0 ∧ edgeBlock 10 2591 7 128 := by
  have b3840 : edgeBlock 9 13907 6 0 := joinBlocks grp119.2.2.1 grp119.2.2.2
  have b3841 : edgeBlock 9 13907 6 64 := by decide +kernel
  have b3842 : edgeBlock 9 13907 7 0 := joinBlocks b3840 b3841
  have b3843 : edgeBlock 9 13907 7 128 := by decide +kernel
  have b3844 : edgeBlock 9 13907 8 0 := joinBlocks b3842 b3843
  have b3845 : edgeBlock 9 13907 8 256 := by decide +kernel
  have b3846 : edgeBlock 9 13907 9 0 := joinBlocks b3844 b3845
  have b3847 : edgeBlock 9 13907 9 512 := by decide +kernel
  have b3848 : edgeBlock 9 13907 10 0 := joinBlocks b3846 b3847
  have b3849 : passed 10 13907 := fromEdges (by decide +kernel) b3848
  have b3850 : edgeBlock 10 2591 0 0 := fromChild (p := 13907) (by decide +kernel) b3849
  have b3851 : edgeBlock 9 19889 7 0 := by decide +kernel
  have b3852 : edgeBlock 9 19889 7 128 := by decide +kernel
  have b3853 : edgeBlock 9 19889 8 0 := joinBlocks b3851 b3852
  have b3854 : edgeBlock 9 19889 8 256 := by decide +kernel
  have b3855 : edgeBlock 9 19889 9 0 := joinBlocks b3853 b3854
  have b3856 : passed 10 19889 := fromEdges (by decide +kernel) b3855
  have b3857 : edgeBlock 10 2591 0 1 := fromChild (p := 19889) (by decide +kernel) b3856
  have b3858 : edgeBlock 10 2591 1 0 := joinBlocks b3850 b3857
  have b3859 : edgeBlock 10 2591 1 2 := by decide +kernel
  have b3860 : edgeBlock 10 2591 2 0 := joinBlocks b3858 b3859
  have b3861 : edgeBlock 10 2591 2 4 := by decide +kernel
  have b3862 : edgeBlock 10 2591 3 0 := joinBlocks b3860 b3861
  have b3863 : edgeBlock 10 2591 3 8 := by decide +kernel
  have b3864 : edgeBlock 10 2591 4 0 := joinBlocks b3862 b3863
  have b3865 : edgeBlock 10 2591 4 16 := by decide +kernel
  have b3866 : edgeBlock 10 2591 5 0 := joinBlocks b3864 b3865
  have b3867 : edgeBlock 10 2591 5 32 := by decide +kernel
  have b3868 : edgeBlock 10 2591 6 0 := joinBlocks b3866 b3867
  have b3869 : edgeBlock 10 2591 6 64 := by decide +kernel
  have b3870 : edgeBlock 10 2591 7 0 := joinBlocks b3868 b3869
  have b3871 : edgeBlock 10 2591 7 128 := by decide +kernel
  exact ⟨b3870, b3871⟩

set_option maxHeartbeats 0 in
private theorem grp121 : edgeBlock 11 137 4 0 ∧ edgeBlock 11 137 1 16 ∧ passed 11 4597 := by
  have b3872 : edgeBlock 10 2591 8 0 := joinBlocks grp120.1 grp120.2
  have b3873 : edgeBlock 10 2591 8 256 := by decide +kernel
  have b3874 : edgeBlock 10 2591 9 0 := joinBlocks b3872 b3873
  have b3875 : edgeBlock 10 2591 9 512 := by decide +kernel
  have b3876 : edgeBlock 10 2591 10 0 := joinBlocks b3874 b3875
  have b3877 : passed 11 2591 := fromEdges (by decide +kernel) b3876
  have b3878 : edgeBlock 11 137 0 12 := fromChild (p := 2591) (by decide +kernel) b3877
  have b3879 : edgeBlock 10 7457 5 0 := by decide +kernel
  have b3880 : edgeBlock 10 7457 5 32 := by decide +kernel
  have b3881 : edgeBlock 10 7457 6 0 := joinBlocks b3879 b3880
  have b3882 : edgeBlock 10 7457 6 64 := by decide +kernel
  have b3883 : edgeBlock 10 7457 7 0 := joinBlocks b3881 b3882
  have b3884 : edgeBlock 10 7457 7 128 := by decide +kernel
  have b3885 : edgeBlock 10 7457 8 0 := joinBlocks b3883 b3884
  have b3886 : edgeBlock 10 7457 8 256 := by decide +kernel
  have b3887 : edgeBlock 10 7457 9 0 := joinBlocks b3885 b3886
  have b3888 : passed 11 7457 := fromEdges (by decide +kernel) b3887
  have b3889 : edgeBlock 11 137 0 13 := fromChild (p := 7457) (by decide +kernel) b3888
  have b3890 : edgeBlock 11 137 1 12 := joinBlocks b3878 b3889
  have b3891 : edgeBlock 11 137 1 14 := by decide +kernel
  have b3892 : edgeBlock 11 137 2 12 := joinBlocks b3890 b3891
  have b3893 : edgeBlock 11 137 3 8 := joinBlocks grp119.2.1 b3892
  have b3894 : edgeBlock 11 137 4 0 := joinBlocks grp119.1 b3893
  have b3895 : edgeBlock 11 137 1 16 := by decide +kernel
  have b3896 : edgeBlock 10 4597 6 0 := by decide +kernel
  have b3897 : edgeBlock 10 4597 6 64 := by decide +kernel
  have b3898 : edgeBlock 10 4597 7 0 := joinBlocks b3896 b3897
  have b3899 : edgeBlock 10 4597 7 128 := by decide +kernel
  have b3900 : edgeBlock 10 4597 8 0 := joinBlocks b3898 b3899
  have b3901 : edgeBlock 10 4597 8 256 := by decide +kernel
  have b3902 : edgeBlock 10 4597 9 0 := joinBlocks b3900 b3901
  have b3903 : passed 11 4597 := fromEdges (by decide +kernel) b3902
  exact ⟨b3894, b3895, b3903⟩

set_option maxHeartbeats 0 in
private theorem grp122 : edgeBlock 11 137 2 16 := by
  have b3904 : edgeBlock 11 137 0 18 := fromChild (p := 4597) (by decide +kernel) grp121.2.2
  have b3905 : edgeBlock 9 17551 6 0 := by decide +kernel
  have b3906 : edgeBlock 9 17551 6 64 := by decide +kernel
  have b3907 : edgeBlock 9 17551 7 0 := joinBlocks b3905 b3906
  have b3908 : edgeBlock 9 17551 7 128 := by decide +kernel
  have b3909 : edgeBlock 9 17551 8 0 := joinBlocks b3907 b3908
  have b3910 : edgeBlock 9 17551 8 256 := by decide +kernel
  have b3911 : edgeBlock 9 17551 9 0 := joinBlocks b3909 b3910
  have b3912 : passed 10 17551 := fromEdges (by decide +kernel) b3911
  have b3913 : edgeBlock 10 6173 0 0 := fromChild (p := 17551) (by decide +kernel) b3912
  have b3914 : edgeBlock 10 6173 0 1 := by decide +kernel
  have b3915 : edgeBlock 10 6173 1 0 := joinBlocks b3913 b3914
  have b3916 : edgeBlock 10 6173 1 2 := by decide +kernel
  have b3917 : edgeBlock 10 6173 2 0 := joinBlocks b3915 b3916
  have b3918 : edgeBlock 10 6173 2 4 := by decide +kernel
  have b3919 : edgeBlock 10 6173 3 0 := joinBlocks b3917 b3918
  have b3920 : edgeBlock 10 6173 3 8 := by decide +kernel
  have b3921 : edgeBlock 10 6173 4 0 := joinBlocks b3919 b3920
  have b3922 : edgeBlock 10 6173 4 16 := by decide +kernel
  have b3923 : edgeBlock 10 6173 5 0 := joinBlocks b3921 b3922
  have b3924 : edgeBlock 10 6173 5 32 := by decide +kernel
  have b3925 : edgeBlock 10 6173 6 0 := joinBlocks b3923 b3924
  have b3926 : edgeBlock 10 6173 6 64 := by decide +kernel
  have b3927 : edgeBlock 10 6173 7 0 := joinBlocks b3925 b3926
  have b3928 : edgeBlock 10 6173 7 128 := by decide +kernel
  have b3929 : edgeBlock 10 6173 8 0 := joinBlocks b3927 b3928
  have b3930 : edgeBlock 10 6173 8 256 := by decide +kernel
  have b3931 : edgeBlock 10 6173 9 0 := joinBlocks b3929 b3930
  have b3932 : passed 11 6173 := fromEdges (by decide +kernel) b3931
  have b3933 : edgeBlock 11 137 0 19 := fromChild (p := 6173) (by decide +kernel) b3932
  have b3934 : edgeBlock 11 137 1 18 := joinBlocks b3904 b3933
  have b3935 : edgeBlock 11 137 2 16 := joinBlocks grp121.2.1 b3934
  exact b3935

set_option maxHeartbeats 0 in
private theorem grp123 : edgeBlock 11 137 5 0 ∧ edgeBlock 11 137 1 32 ∧ edgeBlock 10 8761 1 0 ∧ edgeBlock 10 8761 1 2 := by
  have b3936 : edgeBlock 11 137 1 20 := by decide +kernel
  have b3937 : edgeBlock 10 5003 0 0 := by decide +kernel
  have b3938 : edgeBlock 10 5003 0 1 := by decide +kernel
  have b3939 : edgeBlock 10 5003 1 0 := joinBlocks b3937 b3938
  have b3940 : edgeBlock 10 5003 1 2 := by decide +kernel
  have b3941 : edgeBlock 10 5003 2 0 := joinBlocks b3939 b3940
  have b3942 : edgeBlock 10 5003 2 4 := by decide +kernel
  have b3943 : edgeBlock 10 5003 3 0 := joinBlocks b3941 b3942
  have b3944 : edgeBlock 10 5003 3 8 := by decide +kernel
  have b3945 : edgeBlock 10 5003 4 0 := joinBlocks b3943 b3944
  have b3946 : edgeBlock 10 5003 4 16 := by decide +kernel
  have b3947 : edgeBlock 10 5003 5 0 := joinBlocks b3945 b3946
  have b3948 : edgeBlock 10 5003 5 32 := by decide +kernel
  have b3949 : edgeBlock 10 5003 6 0 := joinBlocks b3947 b3948
  have b3950 : edgeBlock 10 5003 6 64 := by decide +kernel
  have b3951 : edgeBlock 10 5003 7 0 := joinBlocks b3949 b3950
  have b3952 : edgeBlock 10 5003 7 128 := by decide +kernel
  have b3953 : edgeBlock 10 5003 8 0 := joinBlocks b3951 b3952
  have b3954 : edgeBlock 10 5003 8 256 := by decide +kernel
  have b3955 : edgeBlock 10 5003 9 0 := joinBlocks b3953 b3954
  have b3956 : passed 11 5003 := fromEdges (by decide +kernel) b3955
  have b3957 : edgeBlock 11 137 0 22 := fromChild (p := 5003) (by decide +kernel) b3956
  have b3958 : edgeBlock 11 137 0 23 := by decide +kernel
  have b3959 : edgeBlock 11 137 1 22 := joinBlocks b3957 b3958
  have b3960 : edgeBlock 11 137 2 20 := joinBlocks b3936 b3959
  have b3961 : edgeBlock 11 137 3 16 := joinBlocks grp122 b3960
  have b3962 : edgeBlock 11 137 3 24 := by decide +kernel
  have b3963 : edgeBlock 11 137 4 16 := joinBlocks b3961 b3962
  have b3964 : edgeBlock 11 137 5 0 := joinBlocks grp121.1 b3963
  have b3965 : edgeBlock 11 137 1 32 := by decide +kernel
  have b3966 : edgeBlock 10 8761 1 0 := by decide +kernel
  have b3967 : edgeBlock 10 8761 1 2 := by decide +kernel
  exact ⟨b3964, b3965, b3966, b3967⟩

set_option maxHeartbeats 0 in
private theorem grp124 : edgeBlock 11 137 6 0 ∧ edgeBlock 11 137 5 64 := by
  have b3968 : edgeBlock 10 8761 2 0 := joinBlocks grp123.2.2.1 grp123.2.2.2
  have b3969 : edgeBlock 10 8761 2 4 := by decide +kernel
  have b3970 : edgeBlock 10 8761 3 0 := joinBlocks b3968 b3969
  have b3971 : edgeBlock 10 8761 3 8 := by decide +kernel
  have b3972 : edgeBlock 10 8761 4 0 := joinBlocks b3970 b3971
  have b3973 : edgeBlock 10 8761 4 16 := by decide +kernel
  have b3974 : edgeBlock 10 8761 5 0 := joinBlocks b3972 b3973
  have b3975 : edgeBlock 10 8761 5 32 := by decide +kernel
  have b3976 : edgeBlock 10 8761 6 0 := joinBlocks b3974 b3975
  have b3977 : edgeBlock 10 8761 6 64 := by decide +kernel
  have b3978 : edgeBlock 10 8761 7 0 := joinBlocks b3976 b3977
  have b3979 : edgeBlock 10 8761 7 128 := by decide +kernel
  have b3980 : edgeBlock 10 8761 8 0 := joinBlocks b3978 b3979
  have b3981 : passed 11 8761 := fromEdges (by decide +kernel) b3980
  have b3982 : edgeBlock 11 137 0 34 := fromChild (p := 8761) (by decide +kernel) b3981
  have b3983 : edgeBlock 11 137 0 35 := by decide +kernel
  have b3984 : edgeBlock 11 137 1 34 := joinBlocks b3982 b3983
  have b3985 : edgeBlock 11 137 2 32 := joinBlocks grp123.2.1 b3984
  have b3986 : edgeBlock 11 137 2 36 := by decide +kernel
  have b3987 : edgeBlock 11 137 3 32 := joinBlocks b3985 b3986
  have b3988 : edgeBlock 11 137 3 40 := by decide +kernel
  have b3989 : edgeBlock 11 137 4 32 := joinBlocks b3987 b3988
  have b3990 : edgeBlock 11 137 3 48 := by decide +kernel
  have b3991 : edgeBlock 11 137 3 56 := by decide +kernel
  have b3992 : edgeBlock 11 137 4 48 := joinBlocks b3990 b3991
  have b3993 : edgeBlock 11 137 5 32 := joinBlocks b3989 b3992
  have b3994 : edgeBlock 11 137 6 0 := joinBlocks grp123.1 b3993
  have b3995 : edgeBlock 11 137 4 64 := by decide +kernel
  have b3996 : edgeBlock 11 137 3 80 := by decide +kernel
  have b3997 : edgeBlock 11 137 3 88 := by decide +kernel
  have b3998 : edgeBlock 11 137 4 80 := joinBlocks b3996 b3997
  have b3999 : edgeBlock 11 137 5 64 := joinBlocks b3995 b3998
  exact ⟨b3994, b3999⟩

set_option maxHeartbeats 0 in
private theorem grp125 : passed 12 137 := by
  have b4000 : edgeBlock 11 137 5 96 := by decide +kernel
  have b4001 : edgeBlock 11 137 6 64 := joinBlocks grp124.2 b4000
  have b4002 : edgeBlock 11 137 7 0 := joinBlocks grp124.1 b4001
  have b4003 : edgeBlock 11 137 6 128 := by decide +kernel
  have b4004 : edgeBlock 11 137 5 192 := by decide +kernel
  have b4005 : edgeBlock 11 137 5 224 := by decide +kernel
  have b4006 : edgeBlock 11 137 6 192 := joinBlocks b4004 b4005
  have b4007 : edgeBlock 11 137 7 128 := joinBlocks b4003 b4006
  have b4008 : edgeBlock 11 137 8 0 := joinBlocks b4002 b4007
  have b4009 : edgeBlock 11 137 6 256 := by decide +kernel
  have b4010 : edgeBlock 11 137 6 320 := by decide +kernel
  have b4011 : edgeBlock 11 137 7 256 := joinBlocks b4009 b4010
  have b4012 : edgeBlock 11 137 7 384 := by decide +kernel
  have b4013 : edgeBlock 11 137 8 256 := joinBlocks b4011 b4012
  have b4014 : edgeBlock 11 137 9 0 := joinBlocks b4008 b4013
  have b4015 : edgeBlock 11 137 8 512 := by decide +kernel
  have b4016 : edgeBlock 11 137 8 768 := by decide +kernel
  have b4017 : edgeBlock 11 137 9 512 := joinBlocks b4015 b4016
  have b4018 : edgeBlock 11 137 10 0 := joinBlocks b4014 b4017
  have b4019 : edgeBlock 11 137 9 1024 := by decide +kernel
  have b4020 : edgeBlock 11 137 9 1536 := by decide +kernel
  have b4021 : edgeBlock 11 137 10 1024 := joinBlocks b4019 b4020
  have b4022 : edgeBlock 11 137 11 0 := joinBlocks b4018 b4021
  have b4023 : edgeBlock 11 137 9 2048 := by decide +kernel
  have b4024 : edgeBlock 11 137 9 2560 := by decide +kernel
  have b4025 : edgeBlock 11 137 10 2048 := joinBlocks b4023 b4024
  have b4026 : edgeBlock 11 137 9 3072 := by decide +kernel
  have b4027 : edgeBlock 11 137 9 3584 := by decide +kernel
  have b4028 : edgeBlock 11 137 10 3072 := joinBlocks b4026 b4027
  have b4029 : edgeBlock 11 137 11 2048 := joinBlocks b4025 b4028
  have b4030 : edgeBlock 11 137 12 0 := joinBlocks b4022 b4029
  have b4031 : passed 12 137 := fromEdges (by decide +kernel) b4030
  exact b4031

set_option maxHeartbeats 0 in
private theorem grp126 : edgeBlock 12 29 0 0 ∧ edgeBlock 11 211 2 0 ∧ edgeBlock 10 3797 8 0 ∧ edgeBlock 10 3797 8 256 := by
  have b4032 : edgeBlock 12 29 0 0 := fromChild (p := 137) (by decide +kernel) grp125
  have b4033 : edgeBlock 11 211 2 0 := by decide +kernel
  have b4034 : edgeBlock 10 3797 0 0 := by decide +kernel
  have b4035 : edgeBlock 9 26099 4 0 := by decide +kernel
  have b4036 : edgeBlock 9 26099 4 16 := by decide +kernel
  have b4037 : edgeBlock 9 26099 5 0 := joinBlocks b4035 b4036
  have b4038 : edgeBlock 9 26099 5 32 := by decide +kernel
  have b4039 : edgeBlock 9 26099 6 0 := joinBlocks b4037 b4038
  have b4040 : edgeBlock 9 26099 6 64 := by decide +kernel
  have b4041 : edgeBlock 9 26099 7 0 := joinBlocks b4039 b4040
  have b4042 : edgeBlock 9 26099 7 128 := by decide +kernel
  have b4043 : edgeBlock 9 26099 8 0 := joinBlocks b4041 b4042
  have b4044 : edgeBlock 9 26099 8 256 := by decide +kernel
  have b4045 : edgeBlock 9 26099 9 0 := joinBlocks b4043 b4044
  have b4046 : passed 10 26099 := fromEdges (by decide +kernel) b4045
  have b4047 : edgeBlock 10 3797 0 1 := fromChild (p := 26099) (by decide +kernel) b4046
  have b4048 : edgeBlock 10 3797 1 0 := joinBlocks b4034 b4047
  have b4049 : edgeBlock 10 3797 1 2 := by decide +kernel
  have b4050 : edgeBlock 10 3797 2 0 := joinBlocks b4048 b4049
  have b4051 : edgeBlock 10 3797 2 4 := by decide +kernel
  have b4052 : edgeBlock 10 3797 3 0 := joinBlocks b4050 b4051
  have b4053 : edgeBlock 10 3797 3 8 := by decide +kernel
  have b4054 : edgeBlock 10 3797 4 0 := joinBlocks b4052 b4053
  have b4055 : edgeBlock 10 3797 4 16 := by decide +kernel
  have b4056 : edgeBlock 10 3797 5 0 := joinBlocks b4054 b4055
  have b4057 : edgeBlock 10 3797 5 32 := by decide +kernel
  have b4058 : edgeBlock 10 3797 6 0 := joinBlocks b4056 b4057
  have b4059 : edgeBlock 10 3797 6 64 := by decide +kernel
  have b4060 : edgeBlock 10 3797 7 0 := joinBlocks b4058 b4059
  have b4061 : edgeBlock 10 3797 7 128 := by decide +kernel
  have b4062 : edgeBlock 10 3797 8 0 := joinBlocks b4060 b4061
  have b4063 : edgeBlock 10 3797 8 256 := by decide +kernel
  exact ⟨b4032, b4033, b4062, b4063⟩

set_option maxHeartbeats 0 in
private theorem grp127 : edgeBlock 11 211 1 4 ∧ edgeBlock 11 211 1 6 := by
  have b4064 : edgeBlock 10 3797 9 0 := joinBlocks grp126.2.2.1 grp126.2.2.2
  have b4065 : edgeBlock 10 3797 9 512 := by decide +kernel
  have b4066 : edgeBlock 10 3797 10 0 := joinBlocks b4064 b4065
  have b4067 : passed 11 3797 := fromEdges (by decide +kernel) b4066
  have b4068 : edgeBlock 11 211 0 4 := fromChild (p := 3797) (by decide +kernel) b4067
  have b4069 : edgeBlock 11 211 0 5 := by decide +kernel
  have b4070 : edgeBlock 11 211 1 4 := joinBlocks b4068 b4069
  have b4071 : edgeBlock 10 3079 7 0 := by decide +kernel
  have b4072 : edgeBlock 10 3079 7 128 := by decide +kernel
  have b4073 : edgeBlock 10 3079 8 0 := joinBlocks b4071 b4072
  have b4074 : edgeBlock 10 3079 8 256 := by decide +kernel
  have b4075 : edgeBlock 10 3079 9 0 := joinBlocks b4073 b4074
  have b4076 : edgeBlock 10 3079 9 512 := by decide +kernel
  have b4077 : edgeBlock 10 3079 10 0 := joinBlocks b4075 b4076
  have b4078 : passed 11 3079 := fromEdges (by decide +kernel) b4077
  have b4079 : edgeBlock 11 211 0 6 := fromChild (p := 3079) (by decide +kernel) b4078
  have b4080 : edgeBlock 10 2399 4 0 := by decide +kernel
  have b4081 : edgeBlock 10 2399 4 16 := by decide +kernel
  have b4082 : edgeBlock 10 2399 5 0 := joinBlocks b4080 b4081
  have b4083 : edgeBlock 10 2399 5 32 := by decide +kernel
  have b4084 : edgeBlock 10 2399 6 0 := joinBlocks b4082 b4083
  have b4085 : edgeBlock 10 2399 6 64 := by decide +kernel
  have b4086 : edgeBlock 10 2399 7 0 := joinBlocks b4084 b4085
  have b4087 : edgeBlock 10 2399 7 128 := by decide +kernel
  have b4088 : edgeBlock 10 2399 8 0 := joinBlocks b4086 b4087
  have b4089 : edgeBlock 10 2399 8 256 := by decide +kernel
  have b4090 : edgeBlock 10 2399 9 0 := joinBlocks b4088 b4089
  have b4091 : edgeBlock 10 2399 9 512 := by decide +kernel
  have b4092 : edgeBlock 10 2399 10 0 := joinBlocks b4090 b4091
  have b4093 : passed 11 2399 := fromEdges (by decide +kernel) b4092
  have b4094 : edgeBlock 11 211 0 7 := fromChild (p := 2399) (by decide +kernel) b4093
  have b4095 : edgeBlock 11 211 1 6 := joinBlocks b4079 b4094
  exact ⟨b4070, b4095⟩

set_option maxHeartbeats 0 in
private theorem grp128 : edgeBlock 11 211 3 0 ∧ edgeBlock 11 211 1 8 ∧ edgeBlock 10 6949 1 0 := by
  have b4096 : edgeBlock 11 211 2 4 := joinBlocks grp127.1 grp127.2
  have b4097 : edgeBlock 11 211 3 0 := joinBlocks grp126.2.1 b4096
  have b4098 : edgeBlock 11 211 1 8 := by decide +kernel
  have b4099 : edgeBlock 10 6949 0 0 := by decide +kernel
  have b4100 : edgeBlock 8 145679 5 0 := by decide +kernel
  have b4101 : edgeBlock 8 145679 5 32 := by decide +kernel
  have b4102 : edgeBlock 8 145679 6 0 := joinBlocks b4100 b4101
  have b4103 : edgeBlock 8 145679 6 64 := by decide +kernel
  have b4104 : edgeBlock 8 145679 7 0 := joinBlocks b4102 b4103
  have b4105 : edgeBlock 8 145679 7 128 := by decide +kernel
  have b4106 : edgeBlock 8 145679 8 0 := joinBlocks b4104 b4105
  have b4107 : passed 9 145679 := fromEdges (by decide +kernel) b4106
  have b4108 : edgeBlock 9 49277 0 0 := fromChild (p := 145679) (by decide +kernel) b4107
  have b4109 : edgeBlock 9 49277 0 1 := by decide +kernel
  have b4110 : edgeBlock 9 49277 1 0 := joinBlocks b4108 b4109
  have b4111 : edgeBlock 9 49277 1 2 := by decide +kernel
  have b4112 : edgeBlock 9 49277 2 0 := joinBlocks b4110 b4111
  have b4113 : edgeBlock 9 49277 2 4 := by decide +kernel
  have b4114 : edgeBlock 9 49277 3 0 := joinBlocks b4112 b4113
  have b4115 : edgeBlock 9 49277 3 8 := by decide +kernel
  have b4116 : edgeBlock 9 49277 4 0 := joinBlocks b4114 b4115
  have b4117 : edgeBlock 9 49277 4 16 := by decide +kernel
  have b4118 : edgeBlock 9 49277 5 0 := joinBlocks b4116 b4117
  have b4119 : edgeBlock 9 49277 5 32 := by decide +kernel
  have b4120 : edgeBlock 9 49277 6 0 := joinBlocks b4118 b4119
  have b4121 : edgeBlock 9 49277 6 64 := by decide +kernel
  have b4122 : edgeBlock 9 49277 7 0 := joinBlocks b4120 b4121
  have b4123 : edgeBlock 9 49277 7 128 := by decide +kernel
  have b4124 : edgeBlock 9 49277 8 0 := joinBlocks b4122 b4123
  have b4125 : passed 10 49277 := fromEdges (by decide +kernel) b4124
  have b4126 : edgeBlock 10 6949 0 1 := fromChild (p := 49277) (by decide +kernel) b4125
  have b4127 : edgeBlock 10 6949 1 0 := joinBlocks b4099 b4126
  exact ⟨b4097, b4098, b4127⟩

set_option maxHeartbeats 0 in
private theorem grp129 : edgeBlock 11 211 2 8 ∧ edgeBlock 11 211 1 12 ∧ edgeBlock 11 211 0 14 ∧ edgeBlock 10 4967 0 0 := by
  have b4128 : edgeBlock 10 6949 1 2 := by decide +kernel
  have b4129 : edgeBlock 10 6949 2 0 := joinBlocks grp128.2.2 b4128
  have b4130 : edgeBlock 10 6949 2 4 := by decide +kernel
  have b4131 : edgeBlock 10 6949 3 0 := joinBlocks b4129 b4130
  have b4132 : edgeBlock 10 6949 3 8 := by decide +kernel
  have b4133 : edgeBlock 10 6949 4 0 := joinBlocks b4131 b4132
  have b4134 : edgeBlock 10 6949 4 16 := by decide +kernel
  have b4135 : edgeBlock 10 6949 5 0 := joinBlocks b4133 b4134
  have b4136 : edgeBlock 10 6949 5 32 := by decide +kernel
  have b4137 : edgeBlock 10 6949 6 0 := joinBlocks b4135 b4136
  have b4138 : edgeBlock 10 6949 6 64 := by decide +kernel
  have b4139 : edgeBlock 10 6949 7 0 := joinBlocks b4137 b4138
  have b4140 : edgeBlock 10 6949 7 128 := by decide +kernel
  have b4141 : edgeBlock 10 6949 8 0 := joinBlocks b4139 b4140
  have b4142 : edgeBlock 10 6949 8 256 := by decide +kernel
  have b4143 : edgeBlock 10 6949 9 0 := joinBlocks b4141 b4142
  have b4144 : passed 11 6949 := fromEdges (by decide +kernel) b4143
  have b4145 : edgeBlock 11 211 0 10 := fromChild (p := 6949) (by decide +kernel) b4144
  have b4146 : edgeBlock 11 211 0 11 := by decide +kernel
  have b4147 : edgeBlock 11 211 1 10 := joinBlocks b4145 b4146
  have b4148 : edgeBlock 11 211 2 8 := joinBlocks grp128.2.1 b4147
  have b4149 : edgeBlock 11 211 0 12 := by decide +kernel
  have b4150 : edgeBlock 10 5683 7 0 := by decide +kernel
  have b4151 : edgeBlock 10 5683 7 128 := by decide +kernel
  have b4152 : edgeBlock 10 5683 8 0 := joinBlocks b4150 b4151
  have b4153 : edgeBlock 10 5683 8 256 := by decide +kernel
  have b4154 : edgeBlock 10 5683 9 0 := joinBlocks b4152 b4153
  have b4155 : passed 11 5683 := fromEdges (by decide +kernel) b4154
  have b4156 : edgeBlock 11 211 0 13 := fromChild (p := 5683) (by decide +kernel) b4155
  have b4157 : edgeBlock 11 211 1 12 := joinBlocks b4149 b4156
  have b4158 : edgeBlock 11 211 0 14 := by decide +kernel
  have b4159 : edgeBlock 10 4967 0 0 := by decide +kernel
  exact ⟨b4148, b4157, b4158, b4159⟩

set_option maxHeartbeats 0 in
private theorem grp130 : edgeBlock 10 4967 9 0 := by
  have b4160 : edgeBlock 9 35809 2 0 := by decide +kernel
  have b4161 : edgeBlock 9 35809 2 4 := by decide +kernel
  have b4162 : edgeBlock 9 35809 3 0 := joinBlocks b4160 b4161
  have b4163 : edgeBlock 9 35809 3 8 := by decide +kernel
  have b4164 : edgeBlock 9 35809 4 0 := joinBlocks b4162 b4163
  have b4165 : edgeBlock 9 35809 4 16 := by decide +kernel
  have b4166 : edgeBlock 9 35809 5 0 := joinBlocks b4164 b4165
  have b4167 : edgeBlock 9 35809 5 32 := by decide +kernel
  have b4168 : edgeBlock 9 35809 6 0 := joinBlocks b4166 b4167
  have b4169 : edgeBlock 9 35809 6 64 := by decide +kernel
  have b4170 : edgeBlock 9 35809 7 0 := joinBlocks b4168 b4169
  have b4171 : edgeBlock 9 35809 7 128 := by decide +kernel
  have b4172 : edgeBlock 9 35809 8 0 := joinBlocks b4170 b4171
  have b4173 : passed 10 35809 := fromEdges (by decide +kernel) b4172
  have b4174 : edgeBlock 10 4967 0 1 := fromChild (p := 35809) (by decide +kernel) b4173
  have b4175 : edgeBlock 10 4967 1 0 := joinBlocks grp129.2.2.2 b4174
  have b4176 : edgeBlock 10 4967 1 2 := by decide +kernel
  have b4177 : edgeBlock 10 4967 2 0 := joinBlocks b4175 b4176
  have b4178 : edgeBlock 10 4967 2 4 := by decide +kernel
  have b4179 : edgeBlock 10 4967 3 0 := joinBlocks b4177 b4178
  have b4180 : edgeBlock 10 4967 3 8 := by decide +kernel
  have b4181 : edgeBlock 10 4967 4 0 := joinBlocks b4179 b4180
  have b4182 : edgeBlock 10 4967 4 16 := by decide +kernel
  have b4183 : edgeBlock 10 4967 5 0 := joinBlocks b4181 b4182
  have b4184 : edgeBlock 10 4967 5 32 := by decide +kernel
  have b4185 : edgeBlock 10 4967 6 0 := joinBlocks b4183 b4184
  have b4186 : edgeBlock 10 4967 6 64 := by decide +kernel
  have b4187 : edgeBlock 10 4967 7 0 := joinBlocks b4185 b4186
  have b4188 : edgeBlock 10 4967 7 128 := by decide +kernel
  have b4189 : edgeBlock 10 4967 8 0 := joinBlocks b4187 b4188
  have b4190 : edgeBlock 10 4967 8 256 := by decide +kernel
  have b4191 : edgeBlock 10 4967 9 0 := joinBlocks b4189 b4190
  exact b4191

set_option maxHeartbeats 0 in
private theorem grp131 : edgeBlock 11 211 10 0 := by
  have b4192 : passed 11 4967 := fromEdges (by decide +kernel) grp130
  have b4193 : edgeBlock 11 211 0 15 := fromChild (p := 4967) (by decide +kernel) b4192
  have b4194 : edgeBlock 11 211 1 14 := joinBlocks grp129.2.2.1 b4193
  have b4195 : edgeBlock 11 211 2 12 := joinBlocks grp129.2.1 b4194
  have b4196 : edgeBlock 11 211 3 8 := joinBlocks grp129.1 b4195
  have b4197 : edgeBlock 11 211 4 0 := joinBlocks grp128.1 b4196
  have b4198 : edgeBlock 11 211 1 16 := by decide +kernel
  have b4199 : edgeBlock 11 211 0 18 := by decide +kernel
  have b4200 : edgeBlock 11 211 0 19 := by decide +kernel
  have b4201 : edgeBlock 11 211 1 18 := joinBlocks b4199 b4200
  have b4202 : edgeBlock 11 211 2 16 := joinBlocks b4198 b4201
  have b4203 : edgeBlock 11 211 2 20 := by decide +kernel
  have b4204 : edgeBlock 11 211 3 16 := joinBlocks b4202 b4203
  have b4205 : edgeBlock 11 211 3 24 := by decide +kernel
  have b4206 : edgeBlock 11 211 4 16 := joinBlocks b4204 b4205
  have b4207 : edgeBlock 11 211 5 0 := joinBlocks b4197 b4206
  have b4208 : edgeBlock 11 211 5 32 := by decide +kernel
  have b4209 : edgeBlock 11 211 6 0 := joinBlocks b4207 b4208
  have b4210 : edgeBlock 11 211 3 64 := by decide +kernel
  have b4211 : edgeBlock 11 211 3 72 := by decide +kernel
  have b4212 : edgeBlock 11 211 4 64 := joinBlocks b4210 b4211
  have b4213 : edgeBlock 11 211 4 80 := by decide +kernel
  have b4214 : edgeBlock 11 211 5 64 := joinBlocks b4212 b4213
  have b4215 : edgeBlock 11 211 5 96 := by decide +kernel
  have b4216 : edgeBlock 11 211 6 64 := joinBlocks b4214 b4215
  have b4217 : edgeBlock 11 211 7 0 := joinBlocks b4209 b4216
  have b4218 : edgeBlock 11 211 7 128 := by decide +kernel
  have b4219 : edgeBlock 11 211 8 0 := joinBlocks b4217 b4218
  have b4220 : edgeBlock 11 211 8 256 := by decide +kernel
  have b4221 : edgeBlock 11 211 9 0 := joinBlocks b4219 b4220
  have b4222 : edgeBlock 11 211 9 512 := by decide +kernel
  have b4223 : edgeBlock 11 211 10 0 := joinBlocks b4221 b4222
  exact b4223

set_option maxHeartbeats 0 in
private theorem grp132 : edgeBlock 12 29 2 0 ∧ edgeBlock 10 1123 2 0 ∧ edgeBlock 10 1123 1 4 ∧ edgeBlock 10 1123 0 6 ∧ edgeBlock 9 19813 4 0 ∧ edgeBlock 9 19813 4 16 := by
  have b4224 : edgeBlock 11 211 9 1024 := by decide +kernel
  have b4225 : edgeBlock 11 211 9 1536 := by decide +kernel
  have b4226 : edgeBlock 11 211 10 1024 := joinBlocks b4224 b4225
  have b4227 : edgeBlock 11 211 11 0 := joinBlocks grp131 b4226
  have b4228 : edgeBlock 11 211 10 2048 := by decide +kernel
  have b4229 : edgeBlock 11 211 10 3072 := by decide +kernel
  have b4230 : edgeBlock 11 211 11 2048 := joinBlocks b4228 b4229
  have b4231 : edgeBlock 11 211 12 0 := joinBlocks b4227 b4230
  have b4232 : passed 12 211 := fromEdges (by decide +kernel) b4231
  have b4233 : edgeBlock 12 29 0 1 := fromChild (p := 211) (by decide +kernel) b4232
  have b4234 : edgeBlock 12 29 1 0 := joinBlocks grp126.1 b4233
  have b4235 : edgeBlock 12 29 1 2 := by decide +kernel
  have b4236 : edgeBlock 12 29 2 0 := joinBlocks b4234 b4235
  have b4237 : edgeBlock 10 1123 2 0 := by decide +kernel
  have b4238 : edgeBlock 10 1123 1 4 := by decide +kernel
  have b4239 : edgeBlock 10 1123 0 6 := by decide +kernel
  have b4240 : edgeBlock 9 19813 2 0 := by decide +kernel
  have b4241 : edgeBlock 8 135647 6 0 := by decide +kernel
  have b4242 : edgeBlock 8 135647 6 64 := by decide +kernel
  have b4243 : edgeBlock 8 135647 7 0 := joinBlocks b4241 b4242
  have b4244 : edgeBlock 8 135647 7 128 := by decide +kernel
  have b4245 : edgeBlock 8 135647 8 0 := joinBlocks b4243 b4244
  have b4246 : passed 9 135647 := fromEdges (by decide +kernel) b4245
  have b4247 : edgeBlock 9 19813 0 4 := fromChild (p := 135647) (by decide +kernel) b4246
  have b4248 : edgeBlock 9 19813 0 5 := by decide +kernel
  have b4249 : edgeBlock 9 19813 1 4 := joinBlocks b4247 b4248
  have b4250 : edgeBlock 9 19813 1 6 := by decide +kernel
  have b4251 : edgeBlock 9 19813 2 4 := joinBlocks b4249 b4250
  have b4252 : edgeBlock 9 19813 3 0 := joinBlocks b4240 b4251
  have b4253 : edgeBlock 9 19813 3 8 := by decide +kernel
  have b4254 : edgeBlock 9 19813 4 0 := joinBlocks b4252 b4253
  have b4255 : edgeBlock 9 19813 4 16 := by decide +kernel
  exact ⟨b4236, b4237, b4238, b4239, b4254, b4255⟩

set_option maxHeartbeats 0 in
private theorem grp133 : edgeBlock 10 1123 8 0 := by
  have b4256 : edgeBlock 9 19813 5 0 := joinBlocks grp132.2.2.2.2.1 grp132.2.2.2.2.2
  have b4257 : edgeBlock 9 19813 5 32 := by decide +kernel
  have b4258 : edgeBlock 9 19813 6 0 := joinBlocks b4256 b4257
  have b4259 : edgeBlock 9 19813 6 64 := by decide +kernel
  have b4260 : edgeBlock 9 19813 7 0 := joinBlocks b4258 b4259
  have b4261 : edgeBlock 9 19813 7 128 := by decide +kernel
  have b4262 : edgeBlock 9 19813 8 0 := joinBlocks b4260 b4261
  have b4263 : edgeBlock 9 19813 8 256 := by decide +kernel
  have b4264 : edgeBlock 9 19813 9 0 := joinBlocks b4262 b4263
  have b4265 : passed 10 19813 := fromEdges (by decide +kernel) b4264
  have b4266 : edgeBlock 10 1123 0 7 := fromChild (p := 19813) (by decide +kernel) b4265
  have b4267 : edgeBlock 10 1123 1 6 := joinBlocks grp132.2.2.2.1 b4266
  have b4268 : edgeBlock 10 1123 2 4 := joinBlocks grp132.2.2.1 b4267
  have b4269 : edgeBlock 10 1123 3 0 := joinBlocks grp132.2.1 b4268
  have b4270 : edgeBlock 10 1123 2 8 := by decide +kernel
  have b4271 : edgeBlock 10 1123 1 12 := by decide +kernel
  have b4272 : edgeBlock 10 1123 1 14 := by decide +kernel
  have b4273 : edgeBlock 10 1123 2 12 := joinBlocks b4271 b4272
  have b4274 : edgeBlock 10 1123 3 8 := joinBlocks b4270 b4273
  have b4275 : edgeBlock 10 1123 4 0 := joinBlocks b4269 b4274
  have b4276 : edgeBlock 10 1123 3 16 := by decide +kernel
  have b4277 : edgeBlock 10 1123 3 24 := by decide +kernel
  have b4278 : edgeBlock 10 1123 4 16 := joinBlocks b4276 b4277
  have b4279 : edgeBlock 10 1123 5 0 := joinBlocks b4275 b4278
  have b4280 : edgeBlock 10 1123 4 32 := by decide +kernel
  have b4281 : edgeBlock 10 1123 4 48 := by decide +kernel
  have b4282 : edgeBlock 10 1123 5 32 := joinBlocks b4280 b4281
  have b4283 : edgeBlock 10 1123 6 0 := joinBlocks b4279 b4282
  have b4284 : edgeBlock 10 1123 6 64 := by decide +kernel
  have b4285 : edgeBlock 10 1123 7 0 := joinBlocks b4283 b4284
  have b4286 : edgeBlock 10 1123 7 128 := by decide +kernel
  have b4287 : edgeBlock 10 1123 8 0 := joinBlocks b4285 b4286
  exact b4287

set_option maxHeartbeats 0 in
private theorem grp134 : edgeBlock 11 317 2 0 ∧ edgeBlock 11 317 1 4 ∧ edgeBlock 9 19259 1 0 := by
  have b4288 : edgeBlock 10 1123 8 256 := by decide +kernel
  have b4289 : edgeBlock 10 1123 9 0 := joinBlocks grp133 b4288
  have b4290 : edgeBlock 10 1123 9 512 := by decide +kernel
  have b4291 : edgeBlock 10 1123 10 0 := joinBlocks b4289 b4290
  have b4292 : edgeBlock 10 1123 9 1024 := by decide +kernel
  have b4293 : edgeBlock 10 1123 9 1536 := by decide +kernel
  have b4294 : edgeBlock 10 1123 10 1024 := joinBlocks b4292 b4293
  have b4295 : edgeBlock 10 1123 11 0 := joinBlocks b4291 b4294
  have b4296 : passed 11 1123 := fromEdges (by decide +kernel) b4295
  have b4297 : edgeBlock 11 317 0 0 := fromChild (p := 1123) (by decide +kernel) b4296
  have b4298 : edgeBlock 11 317 0 1 := by decide +kernel
  have b4299 : edgeBlock 11 317 1 0 := joinBlocks b4297 b4298
  have b4300 : edgeBlock 11 317 1 2 := by decide +kernel
  have b4301 : edgeBlock 11 317 2 0 := joinBlocks b4299 b4300
  have b4302 : edgeBlock 11 317 1 4 := by decide +kernel
  have b4303 : edgeBlock 8 116797 3 0 := by decide +kernel
  have b4304 : edgeBlock 8 116797 3 8 := by decide +kernel
  have b4305 : edgeBlock 8 116797 4 0 := joinBlocks b4303 b4304
  have b4306 : edgeBlock 8 116797 4 16 := by decide +kernel
  have b4307 : edgeBlock 8 116797 5 0 := joinBlocks b4305 b4306
  have b4308 : edgeBlock 8 116797 5 32 := by decide +kernel
  have b4309 : edgeBlock 8 116797 6 0 := joinBlocks b4307 b4308
  have b4310 : edgeBlock 8 116797 6 64 := by decide +kernel
  have b4311 : edgeBlock 8 116797 7 0 := joinBlocks b4309 b4310
  have b4312 : edgeBlock 8 116797 7 128 := by decide +kernel
  have b4313 : edgeBlock 8 116797 8 0 := joinBlocks b4311 b4312
  have b4314 : edgeBlock 8 116797 8 256 := by decide +kernel
  have b4315 : edgeBlock 8 116797 9 0 := joinBlocks b4313 b4314
  have b4316 : passed 9 116797 := fromEdges (by decide +kernel) b4315
  have b4317 : edgeBlock 9 19259 0 0 := fromChild (p := 116797) (by decide +kernel) b4316
  have b4318 : edgeBlock 9 19259 0 1 := by decide +kernel
  have b4319 : edgeBlock 9 19259 1 0 := joinBlocks b4317 b4318
  exact ⟨b4301, b4302, b4319⟩

set_option maxHeartbeats 0 in
private theorem grp135 : edgeBlock 10 5653 7 0 := by
  have b4320 : edgeBlock 9 19259 1 2 := by decide +kernel
  have b4321 : edgeBlock 9 19259 2 0 := joinBlocks grp134.2.2 b4320
  have b4322 : edgeBlock 9 19259 2 4 := by decide +kernel
  have b4323 : edgeBlock 9 19259 3 0 := joinBlocks b4321 b4322
  have b4324 : edgeBlock 9 19259 3 8 := by decide +kernel
  have b4325 : edgeBlock 9 19259 4 0 := joinBlocks b4323 b4324
  have b4326 : edgeBlock 9 19259 4 16 := by decide +kernel
  have b4327 : edgeBlock 9 19259 5 0 := joinBlocks b4325 b4326
  have b4328 : edgeBlock 9 19259 5 32 := by decide +kernel
  have b4329 : edgeBlock 9 19259 6 0 := joinBlocks b4327 b4328
  have b4330 : edgeBlock 9 19259 6 64 := by decide +kernel
  have b4331 : edgeBlock 9 19259 7 0 := joinBlocks b4329 b4330
  have b4332 : edgeBlock 9 19259 7 128 := by decide +kernel
  have b4333 : edgeBlock 9 19259 8 0 := joinBlocks b4331 b4332
  have b4334 : edgeBlock 9 19259 8 256 := by decide +kernel
  have b4335 : edgeBlock 9 19259 9 0 := joinBlocks b4333 b4334
  have b4336 : passed 10 19259 := fromEdges (by decide +kernel) b4335
  have b4337 : edgeBlock 10 5653 0 0 := fromChild (p := 19259) (by decide +kernel) b4336
  have b4338 : edgeBlock 10 5653 0 1 := by decide +kernel
  have b4339 : edgeBlock 10 5653 1 0 := joinBlocks b4337 b4338
  have b4340 : edgeBlock 10 5653 1 2 := by decide +kernel
  have b4341 : edgeBlock 10 5653 2 0 := joinBlocks b4339 b4340
  have b4342 : edgeBlock 10 5653 2 4 := by decide +kernel
  have b4343 : edgeBlock 10 5653 3 0 := joinBlocks b4341 b4342
  have b4344 : edgeBlock 10 5653 3 8 := by decide +kernel
  have b4345 : edgeBlock 10 5653 4 0 := joinBlocks b4343 b4344
  have b4346 : edgeBlock 10 5653 4 16 := by decide +kernel
  have b4347 : edgeBlock 10 5653 5 0 := joinBlocks b4345 b4346
  have b4348 : edgeBlock 10 5653 5 32 := by decide +kernel
  have b4349 : edgeBlock 10 5653 6 0 := joinBlocks b4347 b4348
  have b4350 : edgeBlock 10 5653 6 64 := by decide +kernel
  have b4351 : edgeBlock 10 5653 7 0 := joinBlocks b4349 b4350
  exact b4351

set_option maxHeartbeats 0 in
private theorem grp136 : edgeBlock 11 317 6 0 := by
  have b4352 : edgeBlock 10 5653 7 128 := by decide +kernel
  have b4353 : edgeBlock 10 5653 8 0 := joinBlocks grp135 b4352
  have b4354 : edgeBlock 10 5653 8 256 := by decide +kernel
  have b4355 : edgeBlock 10 5653 9 0 := joinBlocks b4353 b4354
  have b4356 : passed 11 5653 := fromEdges (by decide +kernel) b4355
  have b4357 : edgeBlock 11 317 0 6 := fromChild (p := 5653) (by decide +kernel) b4356
  have b4358 : edgeBlock 10 7229 3 0 := by decide +kernel
  have b4359 : edgeBlock 10 7229 3 8 := by decide +kernel
  have b4360 : edgeBlock 10 7229 4 0 := joinBlocks b4358 b4359
  have b4361 : edgeBlock 10 7229 4 16 := by decide +kernel
  have b4362 : edgeBlock 10 7229 5 0 := joinBlocks b4360 b4361
  have b4363 : edgeBlock 10 7229 5 32 := by decide +kernel
  have b4364 : edgeBlock 10 7229 6 0 := joinBlocks b4362 b4363
  have b4365 : edgeBlock 10 7229 6 64 := by decide +kernel
  have b4366 : edgeBlock 10 7229 7 0 := joinBlocks b4364 b4365
  have b4367 : edgeBlock 10 7229 7 128 := by decide +kernel
  have b4368 : edgeBlock 10 7229 8 0 := joinBlocks b4366 b4367
  have b4369 : edgeBlock 10 7229 8 256 := by decide +kernel
  have b4370 : edgeBlock 10 7229 9 0 := joinBlocks b4368 b4369
  have b4371 : passed 11 7229 := fromEdges (by decide +kernel) b4370
  have b4372 : edgeBlock 11 317 0 7 := fromChild (p := 7229) (by decide +kernel) b4371
  have b4373 : edgeBlock 11 317 1 6 := joinBlocks b4357 b4372
  have b4374 : edgeBlock 11 317 2 4 := joinBlocks grp134.2.1 b4373
  have b4375 : edgeBlock 11 317 3 0 := joinBlocks grp134.1 b4374
  have b4376 : edgeBlock 11 317 3 8 := by decide +kernel
  have b4377 : edgeBlock 11 317 4 0 := joinBlocks b4375 b4376
  have b4378 : edgeBlock 11 317 4 16 := by decide +kernel
  have b4379 : edgeBlock 11 317 5 0 := joinBlocks b4377 b4378
  have b4380 : edgeBlock 11 317 4 32 := by decide +kernel
  have b4381 : edgeBlock 11 317 4 48 := by decide +kernel
  have b4382 : edgeBlock 11 317 5 32 := joinBlocks b4380 b4381
  have b4383 : edgeBlock 11 317 6 0 := joinBlocks b4379 b4382
  exact b4383

set_option maxHeartbeats 0 in
private theorem grp137 : edgeBlock 12 29 1 4 ∧ edgeBlock 11 367 2 0 ∧ edgeBlock 11 367 2 4 := by
  have b4384 : edgeBlock 11 317 6 64 := by decide +kernel
  have b4385 : edgeBlock 11 317 7 0 := joinBlocks grp136 b4384
  have b4386 : edgeBlock 11 317 7 128 := by decide +kernel
  have b4387 : edgeBlock 11 317 8 0 := joinBlocks b4385 b4386
  have b4388 : edgeBlock 11 317 8 256 := by decide +kernel
  have b4389 : edgeBlock 11 317 9 0 := joinBlocks b4387 b4388
  have b4390 : edgeBlock 11 317 9 512 := by decide +kernel
  have b4391 : edgeBlock 11 317 10 0 := joinBlocks b4389 b4390
  have b4392 : edgeBlock 11 317 10 1024 := by decide +kernel
  have b4393 : edgeBlock 11 317 11 0 := joinBlocks b4391 b4392
  have b4394 : passed 12 317 := fromEdges (by decide +kernel) b4393
  have b4395 : edgeBlock 12 29 0 4 := fromChild (p := 317) (by decide +kernel) b4394
  have b4396 : edgeBlock 12 29 0 5 := by decide +kernel
  have b4397 : edgeBlock 12 29 1 4 := joinBlocks b4395 b4396
  have b4398 : edgeBlock 11 367 0 0 := by decide +kernel
  have b4399 : edgeBlock 10 2309 5 0 := by decide +kernel
  have b4400 : edgeBlock 10 2309 5 32 := by decide +kernel
  have b4401 : edgeBlock 10 2309 6 0 := joinBlocks b4399 b4400
  have b4402 : edgeBlock 10 2309 6 64 := by decide +kernel
  have b4403 : edgeBlock 10 2309 7 0 := joinBlocks b4401 b4402
  have b4404 : edgeBlock 10 2309 7 128 := by decide +kernel
  have b4405 : edgeBlock 10 2309 8 0 := joinBlocks b4403 b4404
  have b4406 : edgeBlock 10 2309 8 256 := by decide +kernel
  have b4407 : edgeBlock 10 2309 9 0 := joinBlocks b4405 b4406
  have b4408 : edgeBlock 10 2309 9 512 := by decide +kernel
  have b4409 : edgeBlock 10 2309 10 0 := joinBlocks b4407 b4408
  have b4410 : passed 11 2309 := fromEdges (by decide +kernel) b4409
  have b4411 : edgeBlock 11 367 0 1 := fromChild (p := 2309) (by decide +kernel) b4410
  have b4412 : edgeBlock 11 367 1 0 := joinBlocks b4398 b4411
  have b4413 : edgeBlock 11 367 1 2 := by decide +kernel
  have b4414 : edgeBlock 11 367 2 0 := joinBlocks b4412 b4413
  have b4415 : edgeBlock 11 367 2 4 := by decide +kernel
  exact ⟨b4397, b4414, b4415⟩

set_option maxHeartbeats 0 in
private theorem grp138 : edgeBlock 12 29 3 0 ∧ edgeBlock 12 29 2 8 := by
  have b4416 : edgeBlock 11 367 3 0 := joinBlocks grp137.2.1 grp137.2.2
  have b4417 : edgeBlock 11 367 3 8 := by decide +kernel
  have b4418 : edgeBlock 11 367 4 0 := joinBlocks b4416 b4417
  have b4419 : edgeBlock 11 367 1 16 := by decide +kernel
  have b4420 : edgeBlock 11 367 0 18 := by decide +kernel
  have b4421 : edgeBlock 11 367 0 19 := by decide +kernel
  have b4422 : edgeBlock 11 367 1 18 := joinBlocks b4420 b4421
  have b4423 : edgeBlock 11 367 2 16 := joinBlocks b4419 b4422
  have b4424 : edgeBlock 11 367 2 20 := by decide +kernel
  have b4425 : edgeBlock 11 367 3 16 := joinBlocks b4423 b4424
  have b4426 : edgeBlock 11 367 3 24 := by decide +kernel
  have b4427 : edgeBlock 11 367 4 16 := joinBlocks b4425 b4426
  have b4428 : edgeBlock 11 367 5 0 := joinBlocks b4418 b4427
  have b4429 : edgeBlock 11 367 5 32 := by decide +kernel
  have b4430 : edgeBlock 11 367 6 0 := joinBlocks b4428 b4429
  have b4431 : edgeBlock 11 367 6 64 := by decide +kernel
  have b4432 : edgeBlock 11 367 7 0 := joinBlocks b4430 b4431
  have b4433 : edgeBlock 11 367 7 128 := by decide +kernel
  have b4434 : edgeBlock 11 367 8 0 := joinBlocks b4432 b4433
  have b4435 : edgeBlock 11 367 8 256 := by decide +kernel
  have b4436 : edgeBlock 11 367 9 0 := joinBlocks b4434 b4435
  have b4437 : edgeBlock 11 367 9 512 := by decide +kernel
  have b4438 : edgeBlock 11 367 10 0 := joinBlocks b4436 b4437
  have b4439 : edgeBlock 11 367 10 1024 := by decide +kernel
  have b4440 : edgeBlock 11 367 11 0 := joinBlocks b4438 b4439
  have b4441 : passed 12 367 := fromEdges (by decide +kernel) b4440
  have b4442 : edgeBlock 12 29 0 6 := fromChild (p := 367) (by decide +kernel) b4441
  have b4443 : edgeBlock 12 29 0 7 := by decide +kernel
  have b4444 : edgeBlock 12 29 1 6 := joinBlocks b4442 b4443
  have b4445 : edgeBlock 12 29 2 4 := joinBlocks grp137.1 b4444
  have b4446 : edgeBlock 12 29 3 0 := joinBlocks grp132.1 b4445
  have b4447 : edgeBlock 12 29 2 8 := by decide +kernel
  exact ⟨b4446, b4447⟩

set_option maxHeartbeats 0 in
private theorem grp139 : edgeBlock 11 587 4 0 ∧ edgeBlock 11 587 4 16 := by
  have b4448 : edgeBlock 10 3821 2 0 := by decide +kernel
  have b4449 : edgeBlock 10 3821 2 4 := by decide +kernel
  have b4450 : edgeBlock 10 3821 3 0 := joinBlocks b4448 b4449
  have b4451 : edgeBlock 10 3821 3 8 := by decide +kernel
  have b4452 : edgeBlock 10 3821 4 0 := joinBlocks b4450 b4451
  have b4453 : edgeBlock 10 3821 4 16 := by decide +kernel
  have b4454 : edgeBlock 10 3821 5 0 := joinBlocks b4452 b4453
  have b4455 : edgeBlock 10 3821 5 32 := by decide +kernel
  have b4456 : edgeBlock 10 3821 6 0 := joinBlocks b4454 b4455
  have b4457 : edgeBlock 10 3821 6 64 := by decide +kernel
  have b4458 : edgeBlock 10 3821 7 0 := joinBlocks b4456 b4457
  have b4459 : edgeBlock 10 3821 7 128 := by decide +kernel
  have b4460 : edgeBlock 10 3821 8 0 := joinBlocks b4458 b4459
  have b4461 : edgeBlock 10 3821 8 256 := by decide +kernel
  have b4462 : edgeBlock 10 3821 9 0 := joinBlocks b4460 b4461
  have b4463 : edgeBlock 10 3821 9 512 := by decide +kernel
  have b4464 : edgeBlock 10 3821 10 0 := joinBlocks b4462 b4463
  have b4465 : passed 11 3821 := fromEdges (by decide +kernel) b4464
  have b4466 : edgeBlock 11 587 0 0 := fromChild (p := 3821) (by decide +kernel) b4465
  have b4467 : edgeBlock 11 587 0 1 := by decide +kernel
  have b4468 : edgeBlock 11 587 1 0 := joinBlocks b4466 b4467
  have b4469 : edgeBlock 11 587 1 2 := by decide +kernel
  have b4470 : edgeBlock 11 587 2 0 := joinBlocks b4468 b4469
  have b4471 : edgeBlock 11 587 2 4 := by decide +kernel
  have b4472 : edgeBlock 11 587 3 0 := joinBlocks b4470 b4471
  have b4473 : edgeBlock 11 587 1 8 := by decide +kernel
  have b4474 : edgeBlock 11 587 1 10 := by decide +kernel
  have b4475 : edgeBlock 11 587 2 8 := joinBlocks b4473 b4474
  have b4476 : edgeBlock 11 587 2 12 := by decide +kernel
  have b4477 : edgeBlock 11 587 3 8 := joinBlocks b4475 b4476
  have b4478 : edgeBlock 11 587 4 0 := joinBlocks b4472 b4477
  have b4479 : edgeBlock 11 587 4 16 := by decide +kernel
  exact ⟨b4478, b4479⟩

set_option maxHeartbeats 0 in
private theorem grp140 : edgeBlock 12 29 4 0 ∧ edgeBlock 12 29 1 16 ∧ edgeBlock 11 1321 1 0 ∧ edgeBlock 11 1321 1 2 := by
  have b4480 : edgeBlock 11 587 5 0 := joinBlocks grp139.1 grp139.2
  have b4481 : edgeBlock 11 587 5 32 := by decide +kernel
  have b4482 : edgeBlock 11 587 6 0 := joinBlocks b4480 b4481
  have b4483 : edgeBlock 11 587 6 64 := by decide +kernel
  have b4484 : edgeBlock 11 587 7 0 := joinBlocks b4482 b4483
  have b4485 : edgeBlock 11 587 7 128 := by decide +kernel
  have b4486 : edgeBlock 11 587 8 0 := joinBlocks b4484 b4485
  have b4487 : edgeBlock 11 587 8 256 := by decide +kernel
  have b4488 : edgeBlock 11 587 9 0 := joinBlocks b4486 b4487
  have b4489 : edgeBlock 11 587 9 512 := by decide +kernel
  have b4490 : edgeBlock 11 587 10 0 := joinBlocks b4488 b4489
  have b4491 : passed 12 587 := fromEdges (by decide +kernel) b4490
  have b4492 : edgeBlock 12 29 0 12 := fromChild (p := 587) (by decide +kernel) b4491
  have b4493 : edgeBlock 12 29 0 13 := by decide +kernel
  have b4494 : edgeBlock 12 29 1 12 := joinBlocks b4492 b4493
  have b4495 : edgeBlock 12 29 1 14 := by decide +kernel
  have b4496 : edgeBlock 12 29 2 12 := joinBlocks b4494 b4495
  have b4497 : edgeBlock 12 29 3 8 := joinBlocks grp138.2 b4496
  have b4498 : edgeBlock 12 29 4 0 := joinBlocks grp138.1 b4497
  have b4499 : edgeBlock 12 29 1 16 := by decide +kernel
  have b4500 : edgeBlock 11 1321 1 0 := by decide +kernel
  have b4501 : edgeBlock 11 1321 0 2 := by decide +kernel
  have b4502 : edgeBlock 10 12487 5 0 := by decide +kernel
  have b4503 : edgeBlock 10 12487 5 32 := by decide +kernel
  have b4504 : edgeBlock 10 12487 6 0 := joinBlocks b4502 b4503
  have b4505 : edgeBlock 10 12487 6 64 := by decide +kernel
  have b4506 : edgeBlock 10 12487 7 0 := joinBlocks b4504 b4505
  have b4507 : edgeBlock 10 12487 7 128 := by decide +kernel
  have b4508 : edgeBlock 10 12487 8 0 := joinBlocks b4506 b4507
  have b4509 : passed 11 12487 := fromEdges (by decide +kernel) b4508
  have b4510 : edgeBlock 11 1321 0 3 := fromChild (p := 12487) (by decide +kernel) b4509
  have b4511 : edgeBlock 11 1321 1 2 := joinBlocks b4501 b4510
  exact ⟨b4498, b4499, b4500, b4511⟩

set_option maxHeartbeats 0 in
private theorem grp141 : passed 12 1321 ∧ edgeBlock 12 29 2 16 ∧ edgeBlock 12 29 0 20 ∧ edgeBlock 10 4799 9 0 := by
  have b4512 : edgeBlock 11 1321 2 0 := joinBlocks grp140.2.2.1 grp140.2.2.2
  have b4513 : edgeBlock 11 1321 2 4 := by decide +kernel
  have b4514 : edgeBlock 11 1321 3 0 := joinBlocks b4512 b4513
  have b4515 : edgeBlock 11 1321 3 8 := by decide +kernel
  have b4516 : edgeBlock 11 1321 4 0 := joinBlocks b4514 b4515
  have b4517 : edgeBlock 11 1321 4 16 := by decide +kernel
  have b4518 : edgeBlock 11 1321 5 0 := joinBlocks b4516 b4517
  have b4519 : edgeBlock 11 1321 5 32 := by decide +kernel
  have b4520 : edgeBlock 11 1321 6 0 := joinBlocks b4518 b4519
  have b4521 : edgeBlock 11 1321 6 64 := by decide +kernel
  have b4522 : edgeBlock 11 1321 7 0 := joinBlocks b4520 b4521
  have b4523 : edgeBlock 11 1321 7 128 := by decide +kernel
  have b4524 : edgeBlock 11 1321 8 0 := joinBlocks b4522 b4523
  have b4525 : edgeBlock 11 1321 8 256 := by decide +kernel
  have b4526 : edgeBlock 11 1321 9 0 := joinBlocks b4524 b4525
  have b4527 : passed 12 1321 := fromEdges (by decide +kernel) b4526
  have b4528 : edgeBlock 12 29 0 18 := fromChild (p := 1321) (by decide +kernel) b4527
  have b4529 : edgeBlock 12 29 0 19 := by decide +kernel
  have b4530 : edgeBlock 12 29 1 18 := joinBlocks b4528 b4529
  have b4531 : edgeBlock 12 29 2 16 := joinBlocks grp140.2.1 b4530
  have b4532 : edgeBlock 12 29 0 20 := by decide +kernel
  have b4533 : edgeBlock 10 4799 4 0 := by decide +kernel
  have b4534 : edgeBlock 10 4799 4 16 := by decide +kernel
  have b4535 : edgeBlock 10 4799 5 0 := joinBlocks b4533 b4534
  have b4536 : edgeBlock 10 4799 5 32 := by decide +kernel
  have b4537 : edgeBlock 10 4799 6 0 := joinBlocks b4535 b4536
  have b4538 : edgeBlock 10 4799 6 64 := by decide +kernel
  have b4539 : edgeBlock 10 4799 7 0 := joinBlocks b4537 b4538
  have b4540 : edgeBlock 10 4799 7 128 := by decide +kernel
  have b4541 : edgeBlock 10 4799 8 0 := joinBlocks b4539 b4540
  have b4542 : edgeBlock 10 4799 8 256 := by decide +kernel
  have b4543 : edgeBlock 10 4799 9 0 := joinBlocks b4541 b4542
  exact ⟨b4527, b4531, b4532, b4543⟩

set_option maxHeartbeats 0 in
private theorem grp142 : edgeBlock 11 1621 6 0 := by
  have b4544 : passed 11 4799 := fromEdges (by decide +kernel) grp141.2.2.2
  have b4545 : edgeBlock 11 1621 0 0 := fromChild (p := 4799) (by decide +kernel) b4544
  have b4546 : edgeBlock 10 12941 0 0 := by decide +kernel
  have b4547 : edgeBlock 10 12941 0 1 := by decide +kernel
  have b4548 : edgeBlock 10 12941 1 0 := joinBlocks b4546 b4547
  have b4549 : edgeBlock 10 12941 1 2 := by decide +kernel
  have b4550 : edgeBlock 10 12941 2 0 := joinBlocks b4548 b4549
  have b4551 : edgeBlock 10 12941 2 4 := by decide +kernel
  have b4552 : edgeBlock 10 12941 3 0 := joinBlocks b4550 b4551
  have b4553 : edgeBlock 10 12941 3 8 := by decide +kernel
  have b4554 : edgeBlock 10 12941 4 0 := joinBlocks b4552 b4553
  have b4555 : edgeBlock 10 12941 4 16 := by decide +kernel
  have b4556 : edgeBlock 10 12941 5 0 := joinBlocks b4554 b4555
  have b4557 : edgeBlock 10 12941 5 32 := by decide +kernel
  have b4558 : edgeBlock 10 12941 6 0 := joinBlocks b4556 b4557
  have b4559 : edgeBlock 10 12941 6 64 := by decide +kernel
  have b4560 : edgeBlock 10 12941 7 0 := joinBlocks b4558 b4559
  have b4561 : edgeBlock 10 12941 7 128 := by decide +kernel
  have b4562 : edgeBlock 10 12941 8 0 := joinBlocks b4560 b4561
  have b4563 : passed 11 12941 := fromEdges (by decide +kernel) b4562
  have b4564 : edgeBlock 11 1621 0 1 := fromChild (p := 12941) (by decide +kernel) b4563
  have b4565 : edgeBlock 11 1621 1 0 := joinBlocks b4545 b4564
  have b4566 : edgeBlock 11 1621 1 2 := by decide +kernel
  have b4567 : edgeBlock 11 1621 2 0 := joinBlocks b4565 b4566
  have b4568 : edgeBlock 11 1621 2 4 := by decide +kernel
  have b4569 : edgeBlock 11 1621 3 0 := joinBlocks b4567 b4568
  have b4570 : edgeBlock 11 1621 3 8 := by decide +kernel
  have b4571 : edgeBlock 11 1621 4 0 := joinBlocks b4569 b4570
  have b4572 : edgeBlock 11 1621 4 16 := by decide +kernel
  have b4573 : edgeBlock 11 1621 5 0 := joinBlocks b4571 b4572
  have b4574 : edgeBlock 11 1621 5 32 := by decide +kernel
  have b4575 : edgeBlock 11 1621 6 0 := joinBlocks b4573 b4574
  exact b4575

set_option maxHeartbeats 0 in
private theorem grp143 : passed 12 1621 ∧ edgeBlock 12 29 5 0 ∧ edgeBlock 12 29 3 32 ∧ edgeBlock 12 29 0 40 ∧ edgeBlock 12 29 0 41 := by
  have b4576 : edgeBlock 11 1621 6 64 := by decide +kernel
  have b4577 : edgeBlock 11 1621 7 0 := joinBlocks grp142 b4576
  have b4578 : edgeBlock 11 1621 7 128 := by decide +kernel
  have b4579 : edgeBlock 11 1621 8 0 := joinBlocks b4577 b4578
  have b4580 : edgeBlock 11 1621 8 256 := by decide +kernel
  have b4581 : edgeBlock 11 1621 9 0 := joinBlocks b4579 b4580
  have b4582 : passed 12 1621 := fromEdges (by decide +kernel) b4581
  have b4583 : edgeBlock 12 29 0 21 := fromChild (p := 1621) (by decide +kernel) b4582
  have b4584 : edgeBlock 12 29 1 20 := joinBlocks grp141.2.2.1 b4583
  have b4585 : edgeBlock 12 29 1 22 := by decide +kernel
  have b4586 : edgeBlock 12 29 2 20 := joinBlocks b4584 b4585
  have b4587 : edgeBlock 12 29 3 16 := joinBlocks grp141.2.1 b4586
  have b4588 : edgeBlock 12 29 3 24 := by decide +kernel
  have b4589 : edgeBlock 12 29 4 16 := joinBlocks b4587 b4588
  have b4590 : edgeBlock 12 29 5 0 := joinBlocks grp140.1 b4589
  have b4591 : edgeBlock 12 29 2 32 := by decide +kernel
  have b4592 : edgeBlock 12 29 2 36 := by decide +kernel
  have b4593 : edgeBlock 12 29 3 32 := joinBlocks b4591 b4592
  have b4594 : edgeBlock 11 2137 3 0 := by decide +kernel
  have b4595 : edgeBlock 11 2137 3 8 := by decide +kernel
  have b4596 : edgeBlock 11 2137 4 0 := joinBlocks b4594 b4595
  have b4597 : edgeBlock 11 2137 4 16 := by decide +kernel
  have b4598 : edgeBlock 11 2137 5 0 := joinBlocks b4596 b4597
  have b4599 : edgeBlock 11 2137 5 32 := by decide +kernel
  have b4600 : edgeBlock 11 2137 6 0 := joinBlocks b4598 b4599
  have b4601 : edgeBlock 11 2137 6 64 := by decide +kernel
  have b4602 : edgeBlock 11 2137 7 0 := joinBlocks b4600 b4601
  have b4603 : edgeBlock 11 2137 7 128 := by decide +kernel
  have b4604 : edgeBlock 11 2137 8 0 := joinBlocks b4602 b4603
  have b4605 : passed 12 2137 := fromEdges (by decide +kernel) b4604
  have b4606 : edgeBlock 12 29 0 40 := fromChild (p := 2137) (by decide +kernel) b4605
  have b4607 : edgeBlock 12 29 0 41 := by decide +kernel
  exact ⟨b4582, b4590, b4593, b4606, b4607⟩

set_option maxHeartbeats 0 in
private theorem grp144 : passed 12 2693 ∧ edgeBlock 12 29 4 32 ∧ edgeBlock 12 29 2 48 ∧ passed 12 2467 ∧ edgeBlock 12 29 2 52 := by
  have b4608 : edgeBlock 12 29 1 40 := joinBlocks grp143.2.2.2.1 grp143.2.2.2.2
  have b4609 : edgeBlock 11 2693 7 0 := by decide +kernel
  have b4610 : edgeBlock 11 2693 7 128 := by decide +kernel
  have b4611 : edgeBlock 11 2693 8 0 := joinBlocks b4609 b4610
  have b4612 : passed 12 2693 := fromEdges (by decide +kernel) b4611
  have b4613 : edgeBlock 12 29 0 42 := fromChild (p := 2693) (by decide +kernel) b4612
  have b4614 : edgeBlock 12 29 0 43 := by decide +kernel
  have b4615 : edgeBlock 12 29 1 42 := joinBlocks b4613 b4614
  have b4616 : edgeBlock 12 29 2 40 := joinBlocks b4608 b4615
  have b4617 : edgeBlock 12 29 2 44 := by decide +kernel
  have b4618 : edgeBlock 12 29 3 40 := joinBlocks b4616 b4617
  have b4619 : edgeBlock 12 29 4 32 := joinBlocks grp143.2.2.1 b4618
  have b4620 : edgeBlock 12 29 2 48 := by decide +kernel
  have b4621 : edgeBlock 11 2467 2 0 := by decide +kernel
  have b4622 : edgeBlock 11 2467 2 4 := by decide +kernel
  have b4623 : edgeBlock 11 2467 3 0 := joinBlocks b4621 b4622
  have b4624 : edgeBlock 11 2467 3 8 := by decide +kernel
  have b4625 : edgeBlock 11 2467 4 0 := joinBlocks b4623 b4624
  have b4626 : edgeBlock 11 2467 4 16 := by decide +kernel
  have b4627 : edgeBlock 11 2467 5 0 := joinBlocks b4625 b4626
  have b4628 : edgeBlock 11 2467 5 32 := by decide +kernel
  have b4629 : edgeBlock 11 2467 6 0 := joinBlocks b4627 b4628
  have b4630 : edgeBlock 11 2467 6 64 := by decide +kernel
  have b4631 : edgeBlock 11 2467 7 0 := joinBlocks b4629 b4630
  have b4632 : edgeBlock 11 2467 7 128 := by decide +kernel
  have b4633 : edgeBlock 11 2467 8 0 := joinBlocks b4631 b4632
  have b4634 : passed 12 2467 := fromEdges (by decide +kernel) b4633
  have b4635 : edgeBlock 12 29 0 52 := fromChild (p := 2467) (by decide +kernel) b4634
  have b4636 : edgeBlock 12 29 0 53 := by decide +kernel
  have b4637 : edgeBlock 12 29 1 52 := joinBlocks b4635 b4636
  have b4638 : edgeBlock 12 29 1 54 := by decide +kernel
  have b4639 : edgeBlock 12 29 2 52 := joinBlocks b4637 b4638
  exact ⟨b4612, b4619, b4620, b4634, b4639⟩

set_option maxHeartbeats 0 in
private theorem grp145 : edgeBlock 12 29 8 0 ∧ edgeBlock 12 29 7 256 := by
  have b4640 : edgeBlock 12 29 3 48 := joinBlocks grp144.2.2.1 grp144.2.2.2.2
  have b4641 : edgeBlock 12 29 3 56 := by decide +kernel
  have b4642 : edgeBlock 12 29 4 48 := joinBlocks b4640 b4641
  have b4643 : edgeBlock 12 29 5 32 := joinBlocks grp144.2.1 b4642
  have b4644 : edgeBlock 12 29 6 0 := joinBlocks grp143.2.1 b4643
  have b4645 : edgeBlock 12 29 2 64 := by decide +kernel
  have b4646 : edgeBlock 12 29 2 68 := by decide +kernel
  have b4647 : edgeBlock 12 29 3 64 := joinBlocks b4645 b4646
  have b4648 : edgeBlock 12 29 3 72 := by decide +kernel
  have b4649 : edgeBlock 12 29 4 64 := joinBlocks b4647 b4648
  have b4650 : edgeBlock 12 29 3 80 := by decide +kernel
  have b4651 : edgeBlock 12 29 3 88 := by decide +kernel
  have b4652 : edgeBlock 12 29 4 80 := joinBlocks b4650 b4651
  have b4653 : edgeBlock 12 29 5 64 := joinBlocks b4649 b4652
  have b4654 : edgeBlock 12 29 4 96 := by decide +kernel
  have b4655 : edgeBlock 12 29 3 112 := by decide +kernel
  have b4656 : edgeBlock 12 29 3 120 := by decide +kernel
  have b4657 : edgeBlock 12 29 4 112 := joinBlocks b4655 b4656
  have b4658 : edgeBlock 12 29 5 96 := joinBlocks b4654 b4657
  have b4659 : edgeBlock 12 29 6 64 := joinBlocks b4653 b4658
  have b4660 : edgeBlock 12 29 7 0 := joinBlocks b4644 b4659
  have b4661 : edgeBlock 12 29 5 128 := by decide +kernel
  have b4662 : edgeBlock 12 29 5 160 := by decide +kernel
  have b4663 : edgeBlock 12 29 6 128 := joinBlocks b4661 b4662
  have b4664 : edgeBlock 12 29 5 192 := by decide +kernel
  have b4665 : edgeBlock 12 29 5 224 := by decide +kernel
  have b4666 : edgeBlock 12 29 6 192 := joinBlocks b4664 b4665
  have b4667 : edgeBlock 12 29 7 128 := joinBlocks b4663 b4666
  have b4668 : edgeBlock 12 29 8 0 := joinBlocks b4660 b4667
  have b4669 : edgeBlock 12 29 6 256 := by decide +kernel
  have b4670 : edgeBlock 12 29 6 320 := by decide +kernel
  have b4671 : edgeBlock 12 29 7 256 := joinBlocks b4669 b4670
  exact ⟨b4668, b4671⟩

set_option maxHeartbeats 0 in
private theorem grp146 : edgeBlock 12 29 12 0 ∧ edgeBlock 12 29 11 4096 ∧ edgeBlock 12 29 10 6144 ∧ edgeBlock 12 29 10 7168 := by
  have b4672 : edgeBlock 12 29 6 384 := by decide +kernel
  have b4673 : edgeBlock 12 29 6 448 := by decide +kernel
  have b4674 : edgeBlock 12 29 7 384 := joinBlocks b4672 b4673
  have b4675 : edgeBlock 12 29 8 256 := joinBlocks grp145.2 b4674
  have b4676 : edgeBlock 12 29 9 0 := joinBlocks grp145.1 b4675
  have b4677 : edgeBlock 12 29 7 512 := by decide +kernel
  have b4678 : edgeBlock 12 29 7 640 := by decide +kernel
  have b4679 : edgeBlock 12 29 8 512 := joinBlocks b4677 b4678
  have b4680 : edgeBlock 12 29 7 768 := by decide +kernel
  have b4681 : edgeBlock 12 29 7 896 := by decide +kernel
  have b4682 : edgeBlock 12 29 8 768 := joinBlocks b4680 b4681
  have b4683 : edgeBlock 12 29 9 512 := joinBlocks b4679 b4682
  have b4684 : edgeBlock 12 29 10 0 := joinBlocks b4676 b4683
  have b4685 : edgeBlock 12 29 8 1024 := by decide +kernel
  have b4686 : edgeBlock 12 29 8 1280 := by decide +kernel
  have b4687 : edgeBlock 12 29 9 1024 := joinBlocks b4685 b4686
  have b4688 : edgeBlock 12 29 9 1536 := by decide +kernel
  have b4689 : edgeBlock 12 29 10 1024 := joinBlocks b4687 b4688
  have b4690 : edgeBlock 12 29 11 0 := joinBlocks b4684 b4689
  have b4691 : edgeBlock 12 29 9 2048 := by decide +kernel
  have b4692 : edgeBlock 12 29 9 2560 := by decide +kernel
  have b4693 : edgeBlock 12 29 10 2048 := joinBlocks b4691 b4692
  have b4694 : edgeBlock 12 29 9 3072 := by decide +kernel
  have b4695 : edgeBlock 12 29 9 3584 := by decide +kernel
  have b4696 : edgeBlock 12 29 10 3072 := joinBlocks b4694 b4695
  have b4697 : edgeBlock 12 29 11 2048 := joinBlocks b4693 b4696
  have b4698 : edgeBlock 12 29 12 0 := joinBlocks b4690 b4697
  have b4699 : edgeBlock 12 29 10 4096 := by decide +kernel
  have b4700 : edgeBlock 12 29 10 5120 := by decide +kernel
  have b4701 : edgeBlock 12 29 11 4096 := joinBlocks b4699 b4700
  have b4702 : edgeBlock 12 29 10 6144 := by decide +kernel
  have b4703 : edgeBlock 12 29 10 7168 := by decide +kernel
  exact ⟨b4698, b4701, b4702, b4703⟩

set_option maxHeartbeats 0 in
private theorem grp147 : seedBlock 1 4 ∧ edgeBlock 12 31 4 0 ∧ edgeBlock 12 31 1 16 ∧ passed 12 1913 ∧ edgeBlock 12 31 0 18 ∧ edgeBlock 11 1381 3 0 := by
  have b4704 : edgeBlock 12 29 11 6144 := joinBlocks grp146.2.2.1 grp146.2.2.2
  have b4705 : edgeBlock 12 29 12 4096 := joinBlocks grp146.2.1 b4704
  have b4706 : edgeBlock 12 29 13 0 := joinBlocks grp146.1 b4705
  have b4707 : passed 13 29 := fromEdges (by decide +kernel) b4706
  have b4708 : seedBlock 0 5 := seedFromChild b4707
  have b4709 : seedBlock 1 4 := joinBlocks grp116.2.1 b4708
  have b4710 : edgeBlock 12 31 4 0 := by decide +kernel
  have b4711 : edgeBlock 12 31 1 16 := by decide +kernel
  have b4712 : edgeBlock 11 1913 7 0 := by decide +kernel
  have b4713 : edgeBlock 11 1913 7 128 := by decide +kernel
  have b4714 : edgeBlock 11 1913 8 0 := joinBlocks b4712 b4713
  have b4715 : edgeBlock 11 1913 8 256 := by decide +kernel
  have b4716 : edgeBlock 11 1913 9 0 := joinBlocks b4714 b4715
  have b4717 : passed 12 1913 := fromEdges (by decide +kernel) b4716
  have b4718 : edgeBlock 12 31 0 18 := fromChild (p := 1913) (by decide +kernel) b4717
  have b4719 : edgeBlock 10 5099 5 0 := by decide +kernel
  have b4720 : edgeBlock 10 5099 5 32 := by decide +kernel
  have b4721 : edgeBlock 10 5099 6 0 := joinBlocks b4719 b4720
  have b4722 : edgeBlock 10 5099 6 64 := by decide +kernel
  have b4723 : edgeBlock 10 5099 7 0 := joinBlocks b4721 b4722
  have b4724 : edgeBlock 10 5099 7 128 := by decide +kernel
  have b4725 : edgeBlock 10 5099 8 0 := joinBlocks b4723 b4724
  have b4726 : edgeBlock 10 5099 8 256 := by decide +kernel
  have b4727 : edgeBlock 10 5099 9 0 := joinBlocks b4725 b4726
  have b4728 : passed 11 5099 := fromEdges (by decide +kernel) b4727
  have b4729 : edgeBlock 11 1381 0 0 := fromChild (p := 5099) (by decide +kernel) b4728
  have b4730 : edgeBlock 11 1381 0 1 := by decide +kernel
  have b4731 : edgeBlock 11 1381 1 0 := joinBlocks b4729 b4730
  have b4732 : edgeBlock 11 1381 1 2 := by decide +kernel
  have b4733 : edgeBlock 11 1381 2 0 := joinBlocks b4731 b4732
  have b4734 : edgeBlock 11 1381 2 4 := by decide +kernel
  have b4735 : edgeBlock 11 1381 3 0 := joinBlocks b4733 b4734
  exact ⟨b4709, b4710, b4711, b4717, b4718, b4735⟩

set_option maxHeartbeats 0 in
private theorem grp148 : passed 12 1381 ∧ edgeBlock 12 31 3 16 ∧ edgeBlock 12 31 1 24 ∧ passed 12 1319 ∧ edgeBlock 12 31 1 26 := by
  have b4736 : edgeBlock 11 1381 3 8 := by decide +kernel
  have b4737 : edgeBlock 11 1381 4 0 := joinBlocks grp147.2.2.2.2.2 b4736
  have b4738 : edgeBlock 11 1381 4 16 := by decide +kernel
  have b4739 : edgeBlock 11 1381 5 0 := joinBlocks b4737 b4738
  have b4740 : edgeBlock 11 1381 5 32 := by decide +kernel
  have b4741 : edgeBlock 11 1381 6 0 := joinBlocks b4739 b4740
  have b4742 : edgeBlock 11 1381 6 64 := by decide +kernel
  have b4743 : edgeBlock 11 1381 7 0 := joinBlocks b4741 b4742
  have b4744 : edgeBlock 11 1381 7 128 := by decide +kernel
  have b4745 : edgeBlock 11 1381 8 0 := joinBlocks b4743 b4744
  have b4746 : edgeBlock 11 1381 8 256 := by decide +kernel
  have b4747 : edgeBlock 11 1381 9 0 := joinBlocks b4745 b4746
  have b4748 : passed 12 1381 := fromEdges (by decide +kernel) b4747
  have b4749 : edgeBlock 12 31 0 19 := fromChild (p := 1381) (by decide +kernel) b4748
  have b4750 : edgeBlock 12 31 1 18 := joinBlocks grp147.2.2.2.2.1 b4749
  have b4751 : edgeBlock 12 31 2 16 := joinBlocks grp147.2.2.1 b4750
  have b4752 : edgeBlock 12 31 2 20 := by decide +kernel
  have b4753 : edgeBlock 12 31 3 16 := joinBlocks b4751 b4752
  have b4754 : edgeBlock 12 31 1 24 := by decide +kernel
  have b4755 : edgeBlock 12 31 0 26 := by decide +kernel
  have b4756 : edgeBlock 11 1319 5 0 := by decide +kernel
  have b4757 : edgeBlock 11 1319 5 32 := by decide +kernel
  have b4758 : edgeBlock 11 1319 6 0 := joinBlocks b4756 b4757
  have b4759 : edgeBlock 11 1319 6 64 := by decide +kernel
  have b4760 : edgeBlock 11 1319 7 0 := joinBlocks b4758 b4759
  have b4761 : edgeBlock 11 1319 7 128 := by decide +kernel
  have b4762 : edgeBlock 11 1319 8 0 := joinBlocks b4760 b4761
  have b4763 : edgeBlock 11 1319 8 256 := by decide +kernel
  have b4764 : edgeBlock 11 1319 9 0 := joinBlocks b4762 b4763
  have b4765 : passed 12 1319 := fromEdges (by decide +kernel) b4764
  have b4766 : edgeBlock 12 31 0 27 := fromChild (p := 1319) (by decide +kernel) b4765
  have b4767 : edgeBlock 12 31 1 26 := joinBlocks b4755 b4766
  exact ⟨b4748, b4753, b4754, b4765, b4767⟩

set_option maxHeartbeats 0 in
private theorem grp149 : edgeBlock 12 31 6 0 ∧ edgeBlock 12 31 4 64 ∧ edgeBlock 12 31 3 80 ∧ edgeBlock 12 31 2 88 ∧ passed 12 4253 ∧ edgeBlock 12 31 1 92 ∧ edgeBlock 12 31 1 94 := by
  have b4768 : edgeBlock 12 31 2 24 := joinBlocks grp148.2.2.1 grp148.2.2.2.2
  have b4769 : edgeBlock 12 31 2 28 := by decide +kernel
  have b4770 : edgeBlock 12 31 3 24 := joinBlocks b4768 b4769
  have b4771 : edgeBlock 12 31 4 16 := joinBlocks grp148.2.1 b4770
  have b4772 : edgeBlock 12 31 5 0 := joinBlocks grp147.2.1 b4771
  have b4773 : edgeBlock 12 31 4 32 := by decide +kernel
  have b4774 : edgeBlock 12 31 1 48 := by decide +kernel
  have b4775 : edgeBlock 12 31 1 50 := by decide +kernel
  have b4776 : edgeBlock 12 31 2 48 := joinBlocks b4774 b4775
  have b4777 : edgeBlock 12 31 1 52 := by decide +kernel
  have b4778 : edgeBlock 12 31 0 54 := by decide +kernel
  have b4779 : edgeBlock 12 31 0 55 := by decide +kernel
  have b4780 : edgeBlock 12 31 1 54 := joinBlocks b4778 b4779
  have b4781 : edgeBlock 12 31 2 52 := joinBlocks b4777 b4780
  have b4782 : edgeBlock 12 31 3 48 := joinBlocks b4776 b4781
  have b4783 : edgeBlock 12 31 3 56 := by decide +kernel
  have b4784 : edgeBlock 12 31 4 48 := joinBlocks b4782 b4783
  have b4785 : edgeBlock 12 31 5 32 := joinBlocks b4773 b4784
  have b4786 : edgeBlock 12 31 6 0 := joinBlocks b4772 b4785
  have b4787 : edgeBlock 12 31 4 64 := by decide +kernel
  have b4788 : edgeBlock 12 31 3 80 := by decide +kernel
  have b4789 : edgeBlock 12 31 2 88 := by decide +kernel
  have b4790 : edgeBlock 12 31 0 92 := by decide +kernel
  have b4791 : edgeBlock 11 4253 5 0 := by decide +kernel
  have b4792 : edgeBlock 11 4253 5 32 := by decide +kernel
  have b4793 : edgeBlock 11 4253 6 0 := joinBlocks b4791 b4792
  have b4794 : edgeBlock 11 4253 6 64 := by decide +kernel
  have b4795 : edgeBlock 11 4253 7 0 := joinBlocks b4793 b4794
  have b4796 : passed 12 4253 := fromEdges (by decide +kernel) b4795
  have b4797 : edgeBlock 12 31 0 93 := fromChild (p := 4253) (by decide +kernel) b4796
  have b4798 : edgeBlock 12 31 1 92 := joinBlocks b4790 b4797
  have b4799 : edgeBlock 12 31 1 94 := by decide +kernel
  exact ⟨b4786, b4787, b4788, b4789, b4796, b4798, b4799⟩

set_option maxHeartbeats 0 in
private theorem grp150 : edgeBlock 12 31 12 0 ∧ edgeBlock 12 31 11 4096 := by
  have b4800 : edgeBlock 12 31 2 92 := joinBlocks grp149.2.2.2.2.2.1 grp149.2.2.2.2.2.2
  have b4801 : edgeBlock 12 31 3 88 := joinBlocks grp149.2.2.2.1 b4800
  have b4802 : edgeBlock 12 31 4 80 := joinBlocks grp149.2.2.1 b4801
  have b4803 : edgeBlock 12 31 5 64 := joinBlocks grp149.2.1 b4802
  have b4804 : edgeBlock 12 31 5 96 := by decide +kernel
  have b4805 : edgeBlock 12 31 6 64 := joinBlocks b4803 b4804
  have b4806 : edgeBlock 12 31 7 0 := joinBlocks grp149.1 b4805
  have b4807 : edgeBlock 12 31 6 128 := by decide +kernel
  have b4808 : edgeBlock 12 31 6 192 := by decide +kernel
  have b4809 : edgeBlock 12 31 7 128 := joinBlocks b4807 b4808
  have b4810 : edgeBlock 12 31 8 0 := joinBlocks b4806 b4809
  have b4811 : edgeBlock 12 31 8 256 := by decide +kernel
  have b4812 : edgeBlock 12 31 9 0 := joinBlocks b4810 b4811
  have b4813 : edgeBlock 12 31 8 512 := by decide +kernel
  have b4814 : edgeBlock 12 31 8 768 := by decide +kernel
  have b4815 : edgeBlock 12 31 9 512 := joinBlocks b4813 b4814
  have b4816 : edgeBlock 12 31 10 0 := joinBlocks b4812 b4815
  have b4817 : edgeBlock 12 31 9 1024 := by decide +kernel
  have b4818 : edgeBlock 12 31 9 1536 := by decide +kernel
  have b4819 : edgeBlock 12 31 10 1024 := joinBlocks b4817 b4818
  have b4820 : edgeBlock 12 31 11 0 := joinBlocks b4816 b4819
  have b4821 : edgeBlock 12 31 9 2048 := by decide +kernel
  have b4822 : edgeBlock 12 31 9 2560 := by decide +kernel
  have b4823 : edgeBlock 12 31 10 2048 := joinBlocks b4821 b4822
  have b4824 : edgeBlock 12 31 9 3072 := by decide +kernel
  have b4825 : edgeBlock 12 31 9 3584 := by decide +kernel
  have b4826 : edgeBlock 12 31 10 3072 := joinBlocks b4824 b4825
  have b4827 : edgeBlock 12 31 11 2048 := joinBlocks b4823 b4826
  have b4828 : edgeBlock 12 31 12 0 := joinBlocks b4820 b4827
  have b4829 : edgeBlock 12 31 10 4096 := by decide +kernel
  have b4830 : edgeBlock 12 31 10 5120 := by decide +kernel
  have b4831 : edgeBlock 12 31 11 4096 := joinBlocks b4829 b4830
  exact ⟨b4828, b4831⟩

set_option maxHeartbeats 0 in
private theorem grp151 : seedBlock 3 0 ∧ seedBlock 0 8 ∧ edgeBlock 10 547 1 0 ∧ edgeBlock 10 547 0 2 ∧ edgeBlock 7 79349 0 0 ∧ edgeBlock 6 842209 9 0 := by
  have b4832 : edgeBlock 12 31 10 6144 := by decide +kernel
  have b4833 : edgeBlock 12 31 10 7168 := by decide +kernel
  have b4834 : edgeBlock 12 31 11 6144 := joinBlocks b4832 b4833
  have b4835 : edgeBlock 12 31 12 4096 := joinBlocks grp150.2 b4834
  have b4836 : edgeBlock 12 31 13 0 := joinBlocks grp150.1 b4835
  have b4837 : passed 13 31 := fromEdges (by decide +kernel) b4836
  have b4838 : seedBlock 0 6 := seedFromChild b4837
  have b4839 : seedBlock 0 7 := by decide +kernel
  have b4840 : seedBlock 1 6 := joinBlocks b4838 b4839
  have b4841 : seedBlock 2 4 := joinBlocks grp147.1 b4840
  have b4842 : seedBlock 3 0 := joinBlocks grp116.1 b4841
  have b4843 : seedBlock 0 8 := by decide +kernel
  have b4844 : edgeBlock 10 547 1 0 := by decide +kernel
  have b4845 : edgeBlock 10 547 0 2 := by decide +kernel
  have b4846 : edgeBlock 7 79349 0 0 := by decide +kernel
  have b4847 : edgeBlock 6 842209 2 0 := by decide +kernel
  have b4848 : edgeBlock 6 842209 1 4 := by decide +kernel
  have b4849 : edgeBlock 6 842209 1 6 := by decide +kernel
  have b4850 : edgeBlock 6 842209 2 4 := joinBlocks b4848 b4849
  have b4851 : edgeBlock 6 842209 3 0 := joinBlocks b4847 b4850
  have b4852 : edgeBlock 6 842209 3 8 := by decide +kernel
  have b4853 : edgeBlock 6 842209 4 0 := joinBlocks b4851 b4852
  have b4854 : edgeBlock 6 842209 4 16 := by decide +kernel
  have b4855 : edgeBlock 6 842209 5 0 := joinBlocks b4853 b4854
  have b4856 : edgeBlock 6 842209 5 32 := by decide +kernel
  have b4857 : edgeBlock 6 842209 6 0 := joinBlocks b4855 b4856
  have b4858 : edgeBlock 6 842209 6 64 := by decide +kernel
  have b4859 : edgeBlock 6 842209 7 0 := joinBlocks b4857 b4858
  have b4860 : edgeBlock 6 842209 7 128 := by decide +kernel
  have b4861 : edgeBlock 6 842209 8 0 := joinBlocks b4859 b4860
  have b4862 : edgeBlock 6 842209 8 256 := by decide +kernel
  have b4863 : edgeBlock 6 842209 9 0 := joinBlocks b4861 b4862
  exact ⟨b4842, b4843, b4844, b4845, b4846, b4863⟩

set_option maxHeartbeats 0 in
private theorem grp152 : edgeBlock 7 79349 4 0 ∧ edgeBlock 7 79349 0 16 := by
  have b4864 : edgeBlock 6 842209 9 512 := by decide +kernel
  have b4865 : edgeBlock 6 842209 10 0 := joinBlocks grp151.2.2.2.2.2 b4864
  have b4866 : passed 7 842209 := fromEdges (by decide +kernel) b4865
  have b4867 : edgeBlock 7 79349 0 1 := fromChild (p := 842209) (by decide +kernel) b4866
  have b4868 : edgeBlock 7 79349 1 0 := joinBlocks grp151.2.2.2.2.1 b4867
  have b4869 : edgeBlock 7 79349 1 2 := by decide +kernel
  have b4870 : edgeBlock 7 79349 2 0 := joinBlocks b4868 b4869
  have b4871 : edgeBlock 7 79349 1 4 := by decide +kernel
  have b4872 : edgeBlock 6 1332517 4 0 := by decide +kernel
  have b4873 : edgeBlock 6 1332517 4 16 := by decide +kernel
  have b4874 : edgeBlock 6 1332517 5 0 := joinBlocks b4872 b4873
  have b4875 : edgeBlock 6 1332517 5 32 := by decide +kernel
  have b4876 : edgeBlock 6 1332517 6 0 := joinBlocks b4874 b4875
  have b4877 : edgeBlock 6 1332517 6 64 := by decide +kernel
  have b4878 : edgeBlock 6 1332517 7 0 := joinBlocks b4876 b4877
  have b4879 : edgeBlock 6 1332517 7 128 := by decide +kernel
  have b4880 : edgeBlock 6 1332517 8 0 := joinBlocks b4878 b4879
  have b4881 : edgeBlock 6 1332517 8 256 := by decide +kernel
  have b4882 : edgeBlock 6 1332517 9 0 := joinBlocks b4880 b4881
  have b4883 : passed 7 1332517 := fromEdges (by decide +kernel) b4882
  have b4884 : edgeBlock 7 79349 0 6 := fromChild (p := 1332517) (by decide +kernel) b4883
  have b4885 : edgeBlock 7 79349 0 7 := by decide +kernel
  have b4886 : edgeBlock 7 79349 1 6 := joinBlocks b4884 b4885
  have b4887 : edgeBlock 7 79349 2 4 := joinBlocks b4871 b4886
  have b4888 : edgeBlock 7 79349 3 0 := joinBlocks b4870 b4887
  have b4889 : edgeBlock 7 79349 3 8 := by decide +kernel
  have b4890 : edgeBlock 7 79349 4 0 := joinBlocks b4888 b4889
  have b4891 : edgeBlock 6 2460877 7 0 := by decide +kernel
  have b4892 : edgeBlock 6 2460877 7 128 := by decide +kernel
  have b4893 : edgeBlock 6 2460877 8 0 := joinBlocks b4891 b4892
  have b4894 : passed 7 2460877 := fromEdges (by decide +kernel) b4893
  have b4895 : edgeBlock 7 79349 0 16 := fromChild (p := 2460877) (by decide +kernel) b4894
  exact ⟨b4890, b4895⟩

set_option maxHeartbeats 0 in
private theorem grp153 : edgeBlock 8 17989 2 0 ∧ edgeBlock 7 132647 5 0 := by
  have b4896 : edgeBlock 7 79349 0 17 := by decide +kernel
  have b4897 : edgeBlock 7 79349 1 16 := joinBlocks grp152.2 b4896
  have b4898 : edgeBlock 7 79349 1 18 := by decide +kernel
  have b4899 : edgeBlock 7 79349 2 16 := joinBlocks b4897 b4898
  have b4900 : edgeBlock 7 79349 2 20 := by decide +kernel
  have b4901 : edgeBlock 7 79349 3 16 := joinBlocks b4899 b4900
  have b4902 : edgeBlock 7 79349 3 24 := by decide +kernel
  have b4903 : edgeBlock 7 79349 4 16 := joinBlocks b4901 b4902
  have b4904 : edgeBlock 7 79349 5 0 := joinBlocks grp152.1 b4903
  have b4905 : edgeBlock 7 79349 5 32 := by decide +kernel
  have b4906 : edgeBlock 7 79349 6 0 := joinBlocks b4904 b4905
  have b4907 : edgeBlock 7 79349 5 64 := by decide +kernel
  have b4908 : edgeBlock 7 79349 5 96 := by decide +kernel
  have b4909 : edgeBlock 7 79349 6 64 := joinBlocks b4907 b4908
  have b4910 : edgeBlock 7 79349 7 0 := joinBlocks b4906 b4909
  have b4911 : edgeBlock 7 79349 7 128 := by decide +kernel
  have b4912 : edgeBlock 7 79349 8 0 := joinBlocks b4910 b4911
  have b4913 : edgeBlock 7 79349 8 256 := by decide +kernel
  have b4914 : edgeBlock 7 79349 9 0 := joinBlocks b4912 b4913
  have b4915 : edgeBlock 7 79349 9 512 := by decide +kernel
  have b4916 : edgeBlock 7 79349 10 0 := joinBlocks b4914 b4915
  have b4917 : edgeBlock 7 79349 10 1024 := by decide +kernel
  have b4918 : edgeBlock 7 79349 11 0 := joinBlocks b4916 b4917
  have b4919 : passed 8 79349 := fromEdges (by decide +kernel) b4918
  have b4920 : edgeBlock 8 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b4919
  have b4921 : edgeBlock 8 17989 0 1 := by decide +kernel
  have b4922 : edgeBlock 8 17989 1 0 := joinBlocks b4920 b4921
  have b4923 : edgeBlock 8 17989 1 2 := by decide +kernel
  have b4924 : edgeBlock 8 17989 2 0 := joinBlocks b4922 b4923
  have b4925 : edgeBlock 7 132647 4 0 := by decide +kernel
  have b4926 : edgeBlock 7 132647 4 16 := by decide +kernel
  have b4927 : edgeBlock 7 132647 5 0 := joinBlocks b4925 b4926
  exact ⟨b4924, b4927⟩

set_option maxHeartbeats 0 in
private theorem grp154 : edgeBlock 8 17989 2 4 := by
  have b4928 : edgeBlock 7 132647 5 32 := by decide +kernel
  have b4929 : edgeBlock 7 132647 6 0 := joinBlocks grp153.2 b4928
  have b4930 : edgeBlock 7 132647 6 64 := by decide +kernel
  have b4931 : edgeBlock 7 132647 7 0 := joinBlocks b4929 b4930
  have b4932 : edgeBlock 7 132647 7 128 := by decide +kernel
  have b4933 : edgeBlock 7 132647 8 0 := joinBlocks b4931 b4932
  have b4934 : edgeBlock 7 132647 8 256 := by decide +kernel
  have b4935 : edgeBlock 7 132647 9 0 := joinBlocks b4933 b4934
  have b4936 : edgeBlock 7 132647 9 512 := by decide +kernel
  have b4937 : edgeBlock 7 132647 10 0 := joinBlocks b4935 b4936
  have b4938 : passed 8 132647 := fromEdges (by decide +kernel) b4937
  have b4939 : edgeBlock 8 17989 0 4 := fromChild (p := 132647) (by decide +kernel) b4938
  have b4940 : edgeBlock 8 17989 0 5 := by decide +kernel
  have b4941 : edgeBlock 8 17989 1 4 := joinBlocks b4939 b4940
  have b4942 : edgeBlock 8 17989 0 6 := by decide +kernel
  have b4943 : edgeBlock 7 509797 3 0 := by decide +kernel
  have b4944 : edgeBlock 7 509797 3 8 := by decide +kernel
  have b4945 : edgeBlock 7 509797 4 0 := joinBlocks b4943 b4944
  have b4946 : edgeBlock 7 509797 4 16 := by decide +kernel
  have b4947 : edgeBlock 7 509797 5 0 := joinBlocks b4945 b4946
  have b4948 : edgeBlock 7 509797 5 32 := by decide +kernel
  have b4949 : edgeBlock 7 509797 6 0 := joinBlocks b4947 b4948
  have b4950 : edgeBlock 7 509797 6 64 := by decide +kernel
  have b4951 : edgeBlock 7 509797 7 0 := joinBlocks b4949 b4950
  have b4952 : edgeBlock 7 509797 7 128 := by decide +kernel
  have b4953 : edgeBlock 7 509797 8 0 := joinBlocks b4951 b4952
  have b4954 : edgeBlock 7 509797 8 256 := by decide +kernel
  have b4955 : edgeBlock 7 509797 9 0 := joinBlocks b4953 b4954
  have b4956 : passed 8 509797 := fromEdges (by decide +kernel) b4955
  have b4957 : edgeBlock 8 17989 0 7 := fromChild (p := 509797) (by decide +kernel) b4956
  have b4958 : edgeBlock 8 17989 1 6 := joinBlocks b4942 b4957
  have b4959 : edgeBlock 8 17989 2 4 := joinBlocks b4941 b4958
  exact b4959

set_option maxHeartbeats 0 in
private theorem grp155 : edgeBlock 8 17989 4 0 ∧ edgeBlock 7 654917 7 0 := by
  have b4960 : edgeBlock 8 17989 3 0 := joinBlocks grp153.1 grp154
  have b4961 : edgeBlock 8 17989 3 8 := by decide +kernel
  have b4962 : edgeBlock 8 17989 4 0 := joinBlocks b4960 b4961
  have b4963 : edgeBlock 6 2538467 2 0 := by decide +kernel
  have b4964 : edgeBlock 6 2538467 2 4 := by decide +kernel
  have b4965 : edgeBlock 6 2538467 3 0 := joinBlocks b4963 b4964
  have b4966 : edgeBlock 6 2538467 3 8 := by decide +kernel
  have b4967 : edgeBlock 6 2538467 4 0 := joinBlocks b4965 b4966
  have b4968 : edgeBlock 6 2538467 4 16 := by decide +kernel
  have b4969 : edgeBlock 6 2538467 5 0 := joinBlocks b4967 b4968
  have b4970 : edgeBlock 6 2538467 5 32 := by decide +kernel
  have b4971 : edgeBlock 6 2538467 6 0 := joinBlocks b4969 b4970
  have b4972 : edgeBlock 6 2538467 6 64 := by decide +kernel
  have b4973 : edgeBlock 6 2538467 7 0 := joinBlocks b4971 b4972
  have b4974 : edgeBlock 6 2538467 7 128 := by decide +kernel
  have b4975 : edgeBlock 6 2538467 8 0 := joinBlocks b4973 b4974
  have b4976 : passed 7 2538467 := fromEdges (by decide +kernel) b4975
  have b4977 : edgeBlock 7 654917 0 0 := fromChild (p := 2538467) (by decide +kernel) b4976
  have b4978 : edgeBlock 7 654917 0 1 := by decide +kernel
  have b4979 : edgeBlock 7 654917 1 0 := joinBlocks b4977 b4978
  have b4980 : edgeBlock 7 654917 1 2 := by decide +kernel
  have b4981 : edgeBlock 7 654917 2 0 := joinBlocks b4979 b4980
  have b4982 : edgeBlock 7 654917 2 4 := by decide +kernel
  have b4983 : edgeBlock 7 654917 3 0 := joinBlocks b4981 b4982
  have b4984 : edgeBlock 7 654917 3 8 := by decide +kernel
  have b4985 : edgeBlock 7 654917 4 0 := joinBlocks b4983 b4984
  have b4986 : edgeBlock 7 654917 4 16 := by decide +kernel
  have b4987 : edgeBlock 7 654917 5 0 := joinBlocks b4985 b4986
  have b4988 : edgeBlock 7 654917 5 32 := by decide +kernel
  have b4989 : edgeBlock 7 654917 6 0 := joinBlocks b4987 b4988
  have b4990 : edgeBlock 7 654917 6 64 := by decide +kernel
  have b4991 : edgeBlock 7 654917 7 0 := joinBlocks b4989 b4990
  exact ⟨b4962, b4991⟩

set_option maxHeartbeats 0 in
private theorem grp156 : edgeBlock 9 4157 0 0 ∧ edgeBlock 9 4157 0 1 := by
  have b4992 : edgeBlock 7 654917 7 128 := by decide +kernel
  have b4993 : edgeBlock 7 654917 8 0 := joinBlocks grp155.2 b4992
  have b4994 : passed 8 654917 := fromEdges (by decide +kernel) b4993
  have b4995 : edgeBlock 8 17989 0 16 := fromChild (p := 654917) (by decide +kernel) b4994
  have b4996 : edgeBlock 8 17989 0 17 := by decide +kernel
  have b4997 : edgeBlock 8 17989 1 16 := joinBlocks b4995 b4996
  have b4998 : edgeBlock 8 17989 1 18 := by decide +kernel
  have b4999 : edgeBlock 8 17989 2 16 := joinBlocks b4997 b4998
  have b5000 : edgeBlock 8 17989 2 20 := by decide +kernel
  have b5001 : edgeBlock 8 17989 3 16 := joinBlocks b4999 b5000
  have b5002 : edgeBlock 8 17989 3 24 := by decide +kernel
  have b5003 : edgeBlock 8 17989 4 16 := joinBlocks b5001 b5002
  have b5004 : edgeBlock 8 17989 5 0 := joinBlocks grp155.1 b5003
  have b5005 : edgeBlock 8 17989 4 32 := by decide +kernel
  have b5006 : edgeBlock 8 17989 4 48 := by decide +kernel
  have b5007 : edgeBlock 8 17989 5 32 := joinBlocks b5005 b5006
  have b5008 : edgeBlock 8 17989 6 0 := joinBlocks b5004 b5007
  have b5009 : edgeBlock 8 17989 6 64 := by decide +kernel
  have b5010 : edgeBlock 8 17989 7 0 := joinBlocks b5008 b5009
  have b5011 : edgeBlock 8 17989 7 128 := by decide +kernel
  have b5012 : edgeBlock 8 17989 8 0 := joinBlocks b5010 b5011
  have b5013 : edgeBlock 8 17989 8 256 := by decide +kernel
  have b5014 : edgeBlock 8 17989 9 0 := joinBlocks b5012 b5013
  have b5015 : edgeBlock 8 17989 9 512 := by decide +kernel
  have b5016 : edgeBlock 8 17989 10 0 := joinBlocks b5014 b5015
  have b5017 : edgeBlock 8 17989 9 1024 := by decide +kernel
  have b5018 : edgeBlock 8 17989 9 1536 := by decide +kernel
  have b5019 : edgeBlock 8 17989 10 1024 := joinBlocks b5017 b5018
  have b5020 : edgeBlock 8 17989 11 0 := joinBlocks b5016 b5019
  have b5021 : passed 9 17989 := fromEdges (by decide +kernel) b5020
  have b5022 : edgeBlock 9 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b5021
  have b5023 : edgeBlock 9 4157 0 1 := by decide +kernel
  exact ⟨b5022, b5023⟩

set_option maxHeartbeats 0 in
private theorem grp157 : edgeBlock 9 4157 3 0 ∧ edgeBlock 9 4157 1 8 ∧ edgeBlock 8 89939 1 0 ∧ edgeBlock 8 89939 0 2 ∧ passed 8 561551 := by
  have b5024 : edgeBlock 9 4157 1 0 := joinBlocks grp156.1 grp156.2
  have b5025 : edgeBlock 9 4157 1 2 := by decide +kernel
  have b5026 : edgeBlock 9 4157 2 0 := joinBlocks b5024 b5025
  have b5027 : edgeBlock 9 4157 2 4 := by decide +kernel
  have b5028 : edgeBlock 9 4157 3 0 := joinBlocks b5026 b5027
  have b5029 : edgeBlock 9 4157 1 8 := by decide +kernel
  have b5030 : edgeBlock 8 89939 1 0 := by decide +kernel
  have b5031 : edgeBlock 8 89939 0 2 := by decide +kernel
  have b5032 : edgeBlock 7 561551 0 0 := by decide +kernel
  have b5033 : edgeBlock 6 2480119 6 0 := by decide +kernel
  have b5034 : edgeBlock 6 2480119 6 64 := by decide +kernel
  have b5035 : edgeBlock 6 2480119 7 0 := joinBlocks b5033 b5034
  have b5036 : edgeBlock 6 2480119 7 128 := by decide +kernel
  have b5037 : edgeBlock 6 2480119 8 0 := joinBlocks b5035 b5036
  have b5038 : passed 7 2480119 := fromEdges (by decide +kernel) b5037
  have b5039 : edgeBlock 7 561551 0 1 := fromChild (p := 2480119) (by decide +kernel) b5038
  have b5040 : edgeBlock 7 561551 1 0 := joinBlocks b5032 b5039
  have b5041 : edgeBlock 7 561551 1 2 := by decide +kernel
  have b5042 : edgeBlock 7 561551 2 0 := joinBlocks b5040 b5041
  have b5043 : edgeBlock 7 561551 2 4 := by decide +kernel
  have b5044 : edgeBlock 7 561551 3 0 := joinBlocks b5042 b5043
  have b5045 : edgeBlock 7 561551 3 8 := by decide +kernel
  have b5046 : edgeBlock 7 561551 4 0 := joinBlocks b5044 b5045
  have b5047 : edgeBlock 7 561551 4 16 := by decide +kernel
  have b5048 : edgeBlock 7 561551 5 0 := joinBlocks b5046 b5047
  have b5049 : edgeBlock 7 561551 5 32 := by decide +kernel
  have b5050 : edgeBlock 7 561551 6 0 := joinBlocks b5048 b5049
  have b5051 : edgeBlock 7 561551 6 64 := by decide +kernel
  have b5052 : edgeBlock 7 561551 7 0 := joinBlocks b5050 b5051
  have b5053 : edgeBlock 7 561551 7 128 := by decide +kernel
  have b5054 : edgeBlock 7 561551 8 0 := joinBlocks b5052 b5053
  have b5055 : passed 8 561551 := fromEdges (by decide +kernel) b5054
  exact ⟨b5028, b5029, b5030, b5031, b5055⟩

set_option maxHeartbeats 0 in
private theorem grp158 : edgeBlock 9 4157 2 8 ∧ edgeBlock 8 77527 0 0 ∧ edgeBlock 8 77527 0 1 := by
  have b5056 : edgeBlock 8 89939 0 3 := fromChild (p := 561551) (by decide +kernel) grp157.2.2.2.2
  have b5057 : edgeBlock 8 89939 1 2 := joinBlocks grp157.2.2.2.1 b5056
  have b5058 : edgeBlock 8 89939 2 0 := joinBlocks grp157.2.2.1 b5057
  have b5059 : edgeBlock 8 89939 1 4 := by decide +kernel
  have b5060 : edgeBlock 8 89939 1 6 := by decide +kernel
  have b5061 : edgeBlock 8 89939 2 4 := joinBlocks b5059 b5060
  have b5062 : edgeBlock 8 89939 3 0 := joinBlocks b5058 b5061
  have b5063 : edgeBlock 8 89939 3 8 := by decide +kernel
  have b5064 : edgeBlock 8 89939 4 0 := joinBlocks b5062 b5063
  have b5065 : edgeBlock 8 89939 4 16 := by decide +kernel
  have b5066 : edgeBlock 8 89939 5 0 := joinBlocks b5064 b5065
  have b5067 : edgeBlock 8 89939 5 32 := by decide +kernel
  have b5068 : edgeBlock 8 89939 6 0 := joinBlocks b5066 b5067
  have b5069 : edgeBlock 8 89939 6 64 := by decide +kernel
  have b5070 : edgeBlock 8 89939 7 0 := joinBlocks b5068 b5069
  have b5071 : edgeBlock 8 89939 7 128 := by decide +kernel
  have b5072 : edgeBlock 8 89939 8 0 := joinBlocks b5070 b5071
  have b5073 : edgeBlock 8 89939 8 256 := by decide +kernel
  have b5074 : edgeBlock 8 89939 9 0 := joinBlocks b5072 b5073
  have b5075 : passed 9 89939 := fromEdges (by decide +kernel) b5074
  have b5076 : edgeBlock 9 4157 0 10 := fromChild (p := 89939) (by decide +kernel) b5075
  have b5077 : edgeBlock 9 4157 0 11 := by decide +kernel
  have b5078 : edgeBlock 9 4157 1 10 := joinBlocks b5076 b5077
  have b5079 : edgeBlock 9 4157 2 8 := joinBlocks grp157.2.1 b5078
  have b5080 : edgeBlock 7 418493 7 0 := by decide +kernel
  have b5081 : edgeBlock 7 418493 7 128 := by decide +kernel
  have b5082 : edgeBlock 7 418493 8 0 := joinBlocks b5080 b5081
  have b5083 : edgeBlock 7 418493 8 256 := by decide +kernel
  have b5084 : edgeBlock 7 418493 9 0 := joinBlocks b5082 b5083
  have b5085 : passed 8 418493 := fromEdges (by decide +kernel) b5084
  have b5086 : edgeBlock 8 77527 0 0 := fromChild (p := 418493) (by decide +kernel) b5085
  have b5087 : edgeBlock 8 77527 0 1 := by decide +kernel
  exact ⟨b5079, b5086, b5087⟩

set_option maxHeartbeats 0 in
private theorem grp159 : edgeBlock 9 4157 5 0 ∧ edgeBlock 9 4157 5 32 := by
  have b5088 : edgeBlock 8 77527 1 0 := joinBlocks grp158.2.1 grp158.2.2
  have b5089 : edgeBlock 8 77527 1 2 := by decide +kernel
  have b5090 : edgeBlock 8 77527 2 0 := joinBlocks b5088 b5089
  have b5091 : edgeBlock 8 77527 2 4 := by decide +kernel
  have b5092 : edgeBlock 8 77527 3 0 := joinBlocks b5090 b5091
  have b5093 : edgeBlock 8 77527 3 8 := by decide +kernel
  have b5094 : edgeBlock 8 77527 4 0 := joinBlocks b5092 b5093
  have b5095 : edgeBlock 8 77527 4 16 := by decide +kernel
  have b5096 : edgeBlock 8 77527 5 0 := joinBlocks b5094 b5095
  have b5097 : edgeBlock 8 77527 5 32 := by decide +kernel
  have b5098 : edgeBlock 8 77527 6 0 := joinBlocks b5096 b5097
  have b5099 : edgeBlock 8 77527 6 64 := by decide +kernel
  have b5100 : edgeBlock 8 77527 7 0 := joinBlocks b5098 b5099
  have b5101 : edgeBlock 8 77527 7 128 := by decide +kernel
  have b5102 : edgeBlock 8 77527 8 0 := joinBlocks b5100 b5101
  have b5103 : edgeBlock 8 77527 8 256 := by decide +kernel
  have b5104 : edgeBlock 8 77527 9 0 := joinBlocks b5102 b5103
  have b5105 : passed 9 77527 := fromEdges (by decide +kernel) b5104
  have b5106 : edgeBlock 9 4157 0 12 := fromChild (p := 77527) (by decide +kernel) b5105
  have b5107 : edgeBlock 9 4157 0 13 := by decide +kernel
  have b5108 : edgeBlock 9 4157 1 12 := joinBlocks b5106 b5107
  have b5109 : edgeBlock 9 4157 1 14 := by decide +kernel
  have b5110 : edgeBlock 9 4157 2 12 := joinBlocks b5108 b5109
  have b5111 : edgeBlock 9 4157 3 8 := joinBlocks grp158.1 b5110
  have b5112 : edgeBlock 9 4157 4 0 := joinBlocks grp157.1 b5111
  have b5113 : edgeBlock 9 4157 2 16 := by decide +kernel
  have b5114 : edgeBlock 9 4157 2 20 := by decide +kernel
  have b5115 : edgeBlock 9 4157 3 16 := joinBlocks b5113 b5114
  have b5116 : edgeBlock 9 4157 3 24 := by decide +kernel
  have b5117 : edgeBlock 9 4157 4 16 := joinBlocks b5115 b5116
  have b5118 : edgeBlock 9 4157 5 0 := joinBlocks b5112 b5117
  have b5119 : edgeBlock 9 4157 5 32 := by decide +kernel
  exact ⟨b5118, b5119⟩

set_option maxHeartbeats 0 in
private theorem grp160 : edgeBlock 10 547 3 0 ∧ edgeBlock 10 547 0 8 ∧ edgeBlock 9 10531 6 0 ∧ edgeBlock 9 10531 6 64 := by
  have b5120 : edgeBlock 9 4157 6 0 := joinBlocks grp159.1 grp159.2
  have b5121 : edgeBlock 9 4157 5 64 := by decide +kernel
  have b5122 : edgeBlock 9 4157 5 96 := by decide +kernel
  have b5123 : edgeBlock 9 4157 6 64 := joinBlocks b5121 b5122
  have b5124 : edgeBlock 9 4157 7 0 := joinBlocks b5120 b5123
  have b5125 : edgeBlock 9 4157 7 128 := by decide +kernel
  have b5126 : edgeBlock 9 4157 8 0 := joinBlocks b5124 b5125
  have b5127 : edgeBlock 9 4157 8 256 := by decide +kernel
  have b5128 : edgeBlock 9 4157 9 0 := joinBlocks b5126 b5127
  have b5129 : edgeBlock 9 4157 9 512 := by decide +kernel
  have b5130 : edgeBlock 9 4157 10 0 := joinBlocks b5128 b5129
  have b5131 : edgeBlock 9 4157 9 1024 := by decide +kernel
  have b5132 : edgeBlock 9 4157 9 1536 := by decide +kernel
  have b5133 : edgeBlock 9 4157 10 1024 := joinBlocks b5131 b5132
  have b5134 : edgeBlock 9 4157 11 0 := joinBlocks b5130 b5133
  have b5135 : passed 10 4157 := fromEdges (by decide +kernel) b5134
  have b5136 : edgeBlock 10 547 0 3 := fromChild (p := 4157) (by decide +kernel) b5135
  have b5137 : edgeBlock 10 547 1 2 := joinBlocks grp151.2.2.2.1 b5136
  have b5138 : edgeBlock 10 547 2 0 := joinBlocks grp151.2.2.1 b5137
  have b5139 : edgeBlock 10 547 2 4 := by decide +kernel
  have b5140 : edgeBlock 10 547 3 0 := joinBlocks b5138 b5139
  have b5141 : edgeBlock 10 547 0 8 := by decide +kernel
  have b5142 : edgeBlock 9 10531 3 0 := by decide +kernel
  have b5143 : edgeBlock 9 10531 2 8 := by decide +kernel
  have b5144 : edgeBlock 9 10531 2 12 := by decide +kernel
  have b5145 : edgeBlock 9 10531 3 8 := joinBlocks b5143 b5144
  have b5146 : edgeBlock 9 10531 4 0 := joinBlocks b5142 b5145
  have b5147 : edgeBlock 9 10531 4 16 := by decide +kernel
  have b5148 : edgeBlock 9 10531 5 0 := joinBlocks b5146 b5147
  have b5149 : edgeBlock 9 10531 5 32 := by decide +kernel
  have b5150 : edgeBlock 9 10531 6 0 := joinBlocks b5148 b5149
  have b5151 : edgeBlock 9 10531 6 64 := by decide +kernel
  exact ⟨b5140, b5141, b5150, b5151⟩

set_option maxHeartbeats 0 in
private theorem grp161 : edgeBlock 10 547 4 0 ∧ edgeBlock 10 547 1 16 ∧ edgeBlock 10 547 0 18 ∧ edgeBlock 8 68501 3 0 := by
  have b5152 : edgeBlock 9 10531 7 0 := joinBlocks grp160.2.2.1 grp160.2.2.2
  have b5153 : edgeBlock 9 10531 7 128 := by decide +kernel
  have b5154 : edgeBlock 9 10531 8 0 := joinBlocks b5152 b5153
  have b5155 : edgeBlock 9 10531 8 256 := by decide +kernel
  have b5156 : edgeBlock 9 10531 9 0 := joinBlocks b5154 b5155
  have b5157 : edgeBlock 9 10531 9 512 := by decide +kernel
  have b5158 : edgeBlock 9 10531 10 0 := joinBlocks b5156 b5157
  have b5159 : passed 10 10531 := fromEdges (by decide +kernel) b5158
  have b5160 : edgeBlock 10 547 0 9 := fromChild (p := 10531) (by decide +kernel) b5159
  have b5161 : edgeBlock 10 547 1 8 := joinBlocks grp160.2.1 b5160
  have b5162 : edgeBlock 10 547 1 10 := by decide +kernel
  have b5163 : edgeBlock 10 547 2 8 := joinBlocks b5161 b5162
  have b5164 : edgeBlock 10 547 2 12 := by decide +kernel
  have b5165 : edgeBlock 10 547 3 8 := joinBlocks b5163 b5164
  have b5166 : edgeBlock 10 547 4 0 := joinBlocks grp160.1 b5165
  have b5167 : edgeBlock 10 547 1 16 := by decide +kernel
  have b5168 : edgeBlock 9 27893 8 0 := by decide +kernel
  have b5169 : edgeBlock 9 27893 8 256 := by decide +kernel
  have b5170 : edgeBlock 9 27893 9 0 := joinBlocks b5168 b5169
  have b5171 : passed 10 27893 := fromEdges (by decide +kernel) b5170
  have b5172 : edgeBlock 10 547 0 18 := fromChild (p := 27893) (by decide +kernel) b5171
  have b5173 : edgeBlock 7 310501 8 0 := by decide +kernel
  have b5174 : edgeBlock 7 310501 8 256 := by decide +kernel
  have b5175 : edgeBlock 7 310501 9 0 := joinBlocks b5173 b5174
  have b5176 : passed 8 310501 := fromEdges (by decide +kernel) b5175
  have b5177 : edgeBlock 8 68501 0 0 := fromChild (p := 310501) (by decide +kernel) b5176
  have b5178 : edgeBlock 8 68501 0 1 := by decide +kernel
  have b5179 : edgeBlock 8 68501 1 0 := joinBlocks b5177 b5178
  have b5180 : edgeBlock 8 68501 1 2 := by decide +kernel
  have b5181 : edgeBlock 8 68501 2 0 := joinBlocks b5179 b5180
  have b5182 : edgeBlock 8 68501 2 4 := by decide +kernel
  have b5183 : edgeBlock 8 68501 3 0 := joinBlocks b5181 b5182
  exact ⟨b5166, b5167, b5172, b5183⟩

set_option maxHeartbeats 0 in
private theorem grp162 : edgeBlock 9 17389 9 0 := by
  have b5184 : edgeBlock 8 68501 3 8 := by decide +kernel
  have b5185 : edgeBlock 8 68501 4 0 := joinBlocks grp161.2.2.2 b5184
  have b5186 : edgeBlock 8 68501 4 16 := by decide +kernel
  have b5187 : edgeBlock 8 68501 5 0 := joinBlocks b5185 b5186
  have b5188 : edgeBlock 8 68501 5 32 := by decide +kernel
  have b5189 : edgeBlock 8 68501 6 0 := joinBlocks b5187 b5188
  have b5190 : edgeBlock 8 68501 6 64 := by decide +kernel
  have b5191 : edgeBlock 8 68501 7 0 := joinBlocks b5189 b5190
  have b5192 : edgeBlock 8 68501 7 128 := by decide +kernel
  have b5193 : edgeBlock 8 68501 8 0 := joinBlocks b5191 b5192
  have b5194 : edgeBlock 8 68501 8 256 := by decide +kernel
  have b5195 : edgeBlock 8 68501 9 0 := joinBlocks b5193 b5194
  have b5196 : passed 9 68501 := fromEdges (by decide +kernel) b5195
  have b5197 : edgeBlock 9 17389 0 0 := fromChild (p := 68501) (by decide +kernel) b5196
  have b5198 : edgeBlock 9 17389 0 1 := by decide +kernel
  have b5199 : edgeBlock 9 17389 1 0 := joinBlocks b5197 b5198
  have b5200 : edgeBlock 9 17389 1 2 := by decide +kernel
  have b5201 : edgeBlock 9 17389 2 0 := joinBlocks b5199 b5200
  have b5202 : edgeBlock 9 17389 2 4 := by decide +kernel
  have b5203 : edgeBlock 9 17389 3 0 := joinBlocks b5201 b5202
  have b5204 : edgeBlock 9 17389 3 8 := by decide +kernel
  have b5205 : edgeBlock 9 17389 4 0 := joinBlocks b5203 b5204
  have b5206 : edgeBlock 9 17389 4 16 := by decide +kernel
  have b5207 : edgeBlock 9 17389 5 0 := joinBlocks b5205 b5206
  have b5208 : edgeBlock 9 17389 5 32 := by decide +kernel
  have b5209 : edgeBlock 9 17389 6 0 := joinBlocks b5207 b5208
  have b5210 : edgeBlock 9 17389 6 64 := by decide +kernel
  have b5211 : edgeBlock 9 17389 7 0 := joinBlocks b5209 b5210
  have b5212 : edgeBlock 9 17389 7 128 := by decide +kernel
  have b5213 : edgeBlock 9 17389 8 0 := joinBlocks b5211 b5212
  have b5214 : edgeBlock 9 17389 8 256 := by decide +kernel
  have b5215 : edgeBlock 9 17389 9 0 := joinBlocks b5213 b5214
  exact b5215

set_option maxHeartbeats 0 in
private theorem grp163 : edgeBlock 10 547 3 16 ∧ edgeBlock 10 547 1 24 ∧ edgeBlock 10 547 1 26 := by
  have b5216 : passed 10 17389 := fromEdges (by decide +kernel) grp162
  have b5217 : edgeBlock 10 547 0 19 := fromChild (p := 17389) (by decide +kernel) b5216
  have b5218 : edgeBlock 10 547 1 18 := joinBlocks grp161.2.2.1 b5217
  have b5219 : edgeBlock 10 547 2 16 := joinBlocks grp161.2.1 b5218
  have b5220 : edgeBlock 10 547 1 20 := by decide +kernel
  have b5221 : edgeBlock 9 26251 4 0 := by decide +kernel
  have b5222 : edgeBlock 9 26251 4 16 := by decide +kernel
  have b5223 : edgeBlock 9 26251 5 0 := joinBlocks b5221 b5222
  have b5224 : edgeBlock 9 26251 5 32 := by decide +kernel
  have b5225 : edgeBlock 9 26251 6 0 := joinBlocks b5223 b5224
  have b5226 : edgeBlock 9 26251 6 64 := by decide +kernel
  have b5227 : edgeBlock 9 26251 7 0 := joinBlocks b5225 b5226
  have b5228 : edgeBlock 9 26251 7 128 := by decide +kernel
  have b5229 : edgeBlock 9 26251 8 0 := joinBlocks b5227 b5228
  have b5230 : edgeBlock 9 26251 8 256 := by decide +kernel
  have b5231 : edgeBlock 9 26251 9 0 := joinBlocks b5229 b5230
  have b5232 : passed 10 26251 := fromEdges (by decide +kernel) b5231
  have b5233 : edgeBlock 10 547 0 22 := fromChild (p := 26251) (by decide +kernel) b5232
  have b5234 : edgeBlock 10 547 0 23 := by decide +kernel
  have b5235 : edgeBlock 10 547 1 22 := joinBlocks b5233 b5234
  have b5236 : edgeBlock 10 547 2 20 := joinBlocks b5220 b5235
  have b5237 : edgeBlock 10 547 3 16 := joinBlocks b5219 b5236
  have b5238 : edgeBlock 10 547 1 24 := by decide +kernel
  have b5239 : edgeBlock 10 547 0 26 := by decide +kernel
  have b5240 : edgeBlock 9 17471 7 0 := by decide +kernel
  have b5241 : edgeBlock 9 17471 7 128 := by decide +kernel
  have b5242 : edgeBlock 9 17471 8 0 := joinBlocks b5240 b5241
  have b5243 : edgeBlock 9 17471 8 256 := by decide +kernel
  have b5244 : edgeBlock 9 17471 9 0 := joinBlocks b5242 b5243
  have b5245 : passed 10 17471 := fromEdges (by decide +kernel) b5244
  have b5246 : edgeBlock 10 547 0 27 := fromChild (p := 17471) (by decide +kernel) b5245
  have b5247 : edgeBlock 10 547 1 26 := joinBlocks b5239 b5246
  exact ⟨b5237, b5238, b5247⟩

set_option maxHeartbeats 0 in
private theorem grp164 : edgeBlock 10 547 9 0 ∧ edgeBlock 10 547 9 512 := by
  have b5248 : edgeBlock 10 547 2 24 := joinBlocks grp163.2.1 grp163.2.2
  have b5249 : edgeBlock 10 547 2 28 := by decide +kernel
  have b5250 : edgeBlock 10 547 3 24 := joinBlocks b5248 b5249
  have b5251 : edgeBlock 10 547 4 16 := joinBlocks grp163.1 b5250
  have b5252 : edgeBlock 10 547 5 0 := joinBlocks grp161.1 b5251
  have b5253 : edgeBlock 10 547 4 32 := by decide +kernel
  have b5254 : edgeBlock 10 547 3 48 := by decide +kernel
  have b5255 : edgeBlock 10 547 3 56 := by decide +kernel
  have b5256 : edgeBlock 10 547 4 48 := joinBlocks b5254 b5255
  have b5257 : edgeBlock 10 547 5 32 := joinBlocks b5253 b5256
  have b5258 : edgeBlock 10 547 6 0 := joinBlocks b5252 b5257
  have b5259 : edgeBlock 10 547 4 64 := by decide +kernel
  have b5260 : edgeBlock 10 547 4 80 := by decide +kernel
  have b5261 : edgeBlock 10 547 5 64 := joinBlocks b5259 b5260
  have b5262 : edgeBlock 10 547 5 96 := by decide +kernel
  have b5263 : edgeBlock 10 547 6 64 := joinBlocks b5261 b5262
  have b5264 : edgeBlock 10 547 7 0 := joinBlocks b5258 b5263
  have b5265 : edgeBlock 10 547 6 128 := by decide +kernel
  have b5266 : edgeBlock 10 547 6 192 := by decide +kernel
  have b5267 : edgeBlock 10 547 7 128 := joinBlocks b5265 b5266
  have b5268 : edgeBlock 10 547 8 0 := joinBlocks b5264 b5267
  have b5269 : edgeBlock 10 547 6 256 := by decide +kernel
  have b5270 : edgeBlock 10 547 6 320 := by decide +kernel
  have b5271 : edgeBlock 10 547 7 256 := joinBlocks b5269 b5270
  have b5272 : edgeBlock 10 547 6 384 := by decide +kernel
  have b5273 : edgeBlock 10 547 6 448 := by decide +kernel
  have b5274 : edgeBlock 10 547 7 384 := joinBlocks b5272 b5273
  have b5275 : edgeBlock 10 547 8 256 := joinBlocks b5271 b5274
  have b5276 : edgeBlock 10 547 9 0 := joinBlocks b5268 b5275
  have b5277 : edgeBlock 10 547 8 512 := by decide +kernel
  have b5278 : edgeBlock 10 547 8 768 := by decide +kernel
  have b5279 : edgeBlock 10 547 9 512 := joinBlocks b5277 b5278
  exact ⟨b5276, b5279⟩

set_option maxHeartbeats 0 in
private theorem grp165 : edgeBlock 11 157 1 0 ∧ edgeBlock 11 157 0 2 ∧ edgeBlock 9 14969 2 0 ∧ edgeBlock 9 14969 1 4 ∧ edgeBlock 8 147743 7 0 ∧ edgeBlock 8 147743 7 128 := by
  have b5280 : edgeBlock 10 547 10 0 := joinBlocks grp164.1 grp164.2
  have b5281 : edgeBlock 10 547 9 1024 := by decide +kernel
  have b5282 : edgeBlock 10 547 9 1536 := by decide +kernel
  have b5283 : edgeBlock 10 547 10 1024 := joinBlocks b5281 b5282
  have b5284 : edgeBlock 10 547 11 0 := joinBlocks b5280 b5283
  have b5285 : edgeBlock 10 547 9 2048 := by decide +kernel
  have b5286 : edgeBlock 10 547 9 2560 := by decide +kernel
  have b5287 : edgeBlock 10 547 10 2048 := joinBlocks b5285 b5286
  have b5288 : edgeBlock 10 547 9 3072 := by decide +kernel
  have b5289 : edgeBlock 10 547 9 3584 := by decide +kernel
  have b5290 : edgeBlock 10 547 10 3072 := joinBlocks b5288 b5289
  have b5291 : edgeBlock 10 547 11 2048 := joinBlocks b5287 b5290
  have b5292 : edgeBlock 10 547 12 0 := joinBlocks b5284 b5291
  have b5293 : passed 11 547 := fromEdges (by decide +kernel) b5292
  have b5294 : edgeBlock 11 157 0 0 := fromChild (p := 547) (by decide +kernel) b5293
  have b5295 : edgeBlock 11 157 0 1 := by decide +kernel
  have b5296 : edgeBlock 11 157 1 0 := joinBlocks b5294 b5295
  have b5297 : edgeBlock 11 157 0 2 := by decide +kernel
  have b5298 : edgeBlock 9 14969 2 0 := by decide +kernel
  have b5299 : edgeBlock 9 14969 1 4 := by decide +kernel
  have b5300 : edgeBlock 8 147743 2 0 := by decide +kernel
  have b5301 : edgeBlock 8 147743 2 4 := by decide +kernel
  have b5302 : edgeBlock 8 147743 3 0 := joinBlocks b5300 b5301
  have b5303 : edgeBlock 8 147743 3 8 := by decide +kernel
  have b5304 : edgeBlock 8 147743 4 0 := joinBlocks b5302 b5303
  have b5305 : edgeBlock 8 147743 4 16 := by decide +kernel
  have b5306 : edgeBlock 8 147743 5 0 := joinBlocks b5304 b5305
  have b5307 : edgeBlock 8 147743 5 32 := by decide +kernel
  have b5308 : edgeBlock 8 147743 6 0 := joinBlocks b5306 b5307
  have b5309 : edgeBlock 8 147743 6 64 := by decide +kernel
  have b5310 : edgeBlock 8 147743 7 0 := joinBlocks b5308 b5309
  have b5311 : edgeBlock 8 147743 7 128 := by decide +kernel
  exact ⟨b5296, b5297, b5298, b5299, b5310, b5311⟩

set_option maxHeartbeats 0 in
private theorem grp166 : edgeBlock 10 2027 2 0 ∧ edgeBlock 9 31667 5 0 := by
  have b5312 : edgeBlock 8 147743 8 0 := joinBlocks grp165.2.2.2.2.1 grp165.2.2.2.2.2
  have b5313 : passed 9 147743 := fromEdges (by decide +kernel) b5312
  have b5314 : edgeBlock 9 14969 0 6 := fromChild (p := 147743) (by decide +kernel) b5313
  have b5315 : edgeBlock 9 14969 0 7 := by decide +kernel
  have b5316 : edgeBlock 9 14969 1 6 := joinBlocks b5314 b5315
  have b5317 : edgeBlock 9 14969 2 4 := joinBlocks grp165.2.2.2.1 b5316
  have b5318 : edgeBlock 9 14969 3 0 := joinBlocks grp165.2.2.1 b5317
  have b5319 : edgeBlock 9 14969 2 8 := by decide +kernel
  have b5320 : edgeBlock 9 14969 2 12 := by decide +kernel
  have b5321 : edgeBlock 9 14969 3 8 := joinBlocks b5319 b5320
  have b5322 : edgeBlock 9 14969 4 0 := joinBlocks b5318 b5321
  have b5323 : edgeBlock 9 14969 4 16 := by decide +kernel
  have b5324 : edgeBlock 9 14969 5 0 := joinBlocks b5322 b5323
  have b5325 : edgeBlock 9 14969 5 32 := by decide +kernel
  have b5326 : edgeBlock 9 14969 6 0 := joinBlocks b5324 b5325
  have b5327 : edgeBlock 9 14969 6 64 := by decide +kernel
  have b5328 : edgeBlock 9 14969 7 0 := joinBlocks b5326 b5327
  have b5329 : edgeBlock 9 14969 7 128 := by decide +kernel
  have b5330 : edgeBlock 9 14969 8 0 := joinBlocks b5328 b5329
  have b5331 : edgeBlock 9 14969 8 256 := by decide +kernel
  have b5332 : edgeBlock 9 14969 9 0 := joinBlocks b5330 b5331
  have b5333 : edgeBlock 9 14969 9 512 := by decide +kernel
  have b5334 : edgeBlock 9 14969 10 0 := joinBlocks b5332 b5333
  have b5335 : passed 10 14969 := fromEdges (by decide +kernel) b5334
  have b5336 : edgeBlock 10 2027 0 0 := fromChild (p := 14969) (by decide +kernel) b5335
  have b5337 : edgeBlock 10 2027 0 1 := by decide +kernel
  have b5338 : edgeBlock 10 2027 1 0 := joinBlocks b5336 b5337
  have b5339 : edgeBlock 10 2027 1 2 := by decide +kernel
  have b5340 : edgeBlock 10 2027 2 0 := joinBlocks b5338 b5339
  have b5341 : edgeBlock 9 31667 4 0 := by decide +kernel
  have b5342 : edgeBlock 9 31667 4 16 := by decide +kernel
  have b5343 : edgeBlock 9 31667 5 0 := joinBlocks b5341 b5342
  exact ⟨b5340, b5343⟩

set_option maxHeartbeats 0 in
private theorem grp167 : passed 11 2027 := by
  have b5344 : edgeBlock 9 31667 5 32 := by decide +kernel
  have b5345 : edgeBlock 9 31667 6 0 := joinBlocks grp166.2 b5344
  have b5346 : edgeBlock 9 31667 6 64 := by decide +kernel
  have b5347 : edgeBlock 9 31667 7 0 := joinBlocks b5345 b5346
  have b5348 : edgeBlock 9 31667 7 128 := by decide +kernel
  have b5349 : edgeBlock 9 31667 8 0 := joinBlocks b5347 b5348
  have b5350 : edgeBlock 9 31667 8 256 := by decide +kernel
  have b5351 : edgeBlock 9 31667 9 0 := joinBlocks b5349 b5350
  have b5352 : passed 10 31667 := fromEdges (by decide +kernel) b5351
  have b5353 : edgeBlock 10 2027 0 4 := fromChild (p := 31667) (by decide +kernel) b5352
  have b5354 : edgeBlock 10 2027 0 5 := by decide +kernel
  have b5355 : edgeBlock 10 2027 1 4 := joinBlocks b5353 b5354
  have b5356 : edgeBlock 10 2027 1 6 := by decide +kernel
  have b5357 : edgeBlock 10 2027 2 4 := joinBlocks b5355 b5356
  have b5358 : edgeBlock 10 2027 3 0 := joinBlocks grp166.1 b5357
  have b5359 : edgeBlock 10 2027 3 8 := by decide +kernel
  have b5360 : edgeBlock 10 2027 4 0 := joinBlocks b5358 b5359
  have b5361 : edgeBlock 10 2027 4 16 := by decide +kernel
  have b5362 : edgeBlock 10 2027 5 0 := joinBlocks b5360 b5361
  have b5363 : edgeBlock 10 2027 5 32 := by decide +kernel
  have b5364 : edgeBlock 10 2027 6 0 := joinBlocks b5362 b5363
  have b5365 : edgeBlock 10 2027 6 64 := by decide +kernel
  have b5366 : edgeBlock 10 2027 7 0 := joinBlocks b5364 b5365
  have b5367 : edgeBlock 10 2027 7 128 := by decide +kernel
  have b5368 : edgeBlock 10 2027 8 0 := joinBlocks b5366 b5367
  have b5369 : edgeBlock 10 2027 8 256 := by decide +kernel
  have b5370 : edgeBlock 10 2027 9 0 := joinBlocks b5368 b5369
  have b5371 : edgeBlock 10 2027 9 512 := by decide +kernel
  have b5372 : edgeBlock 10 2027 10 0 := joinBlocks b5370 b5371
  have b5373 : edgeBlock 10 2027 10 1024 := by decide +kernel
  have b5374 : edgeBlock 10 2027 11 0 := joinBlocks b5372 b5373
  have b5375 : passed 11 2027 := fromEdges (by decide +kernel) b5374
  exact b5375

set_option maxHeartbeats 0 in
private theorem grp168 : edgeBlock 11 157 2 0 ∧ edgeBlock 10 1279 2 0 ∧ edgeBlock 9 26497 6 0 ∧ edgeBlock 9 26497 6 64 := by
  have b5376 : edgeBlock 11 157 0 3 := fromChild (p := 2027) (by decide +kernel) grp167
  have b5377 : edgeBlock 11 157 1 2 := joinBlocks grp165.2.1 b5376
  have b5378 : edgeBlock 11 157 2 0 := joinBlocks grp165.1 b5377
  have b5379 : edgeBlock 10 1279 0 0 := by decide +kernel
  have b5380 : edgeBlock 9 10193 2 0 := by decide +kernel
  have b5381 : edgeBlock 9 10193 2 4 := by decide +kernel
  have b5382 : edgeBlock 9 10193 3 0 := joinBlocks b5380 b5381
  have b5383 : edgeBlock 9 10193 3 8 := by decide +kernel
  have b5384 : edgeBlock 9 10193 4 0 := joinBlocks b5382 b5383
  have b5385 : edgeBlock 9 10193 4 16 := by decide +kernel
  have b5386 : edgeBlock 9 10193 5 0 := joinBlocks b5384 b5385
  have b5387 : edgeBlock 9 10193 5 32 := by decide +kernel
  have b5388 : edgeBlock 9 10193 6 0 := joinBlocks b5386 b5387
  have b5389 : edgeBlock 9 10193 6 64 := by decide +kernel
  have b5390 : edgeBlock 9 10193 7 0 := joinBlocks b5388 b5389
  have b5391 : edgeBlock 9 10193 7 128 := by decide +kernel
  have b5392 : edgeBlock 9 10193 8 0 := joinBlocks b5390 b5391
  have b5393 : edgeBlock 9 10193 8 256 := by decide +kernel
  have b5394 : edgeBlock 9 10193 9 0 := joinBlocks b5392 b5393
  have b5395 : edgeBlock 9 10193 9 512 := by decide +kernel
  have b5396 : edgeBlock 9 10193 10 0 := joinBlocks b5394 b5395
  have b5397 : passed 10 10193 := fromEdges (by decide +kernel) b5396
  have b5398 : edgeBlock 10 1279 0 1 := fromChild (p := 10193) (by decide +kernel) b5397
  have b5399 : edgeBlock 10 1279 1 0 := joinBlocks b5379 b5398
  have b5400 : edgeBlock 10 1279 1 2 := by decide +kernel
  have b5401 : edgeBlock 10 1279 2 0 := joinBlocks b5399 b5400
  have b5402 : edgeBlock 9 26497 4 0 := by decide +kernel
  have b5403 : edgeBlock 9 26497 4 16 := by decide +kernel
  have b5404 : edgeBlock 9 26497 5 0 := joinBlocks b5402 b5403
  have b5405 : edgeBlock 9 26497 5 32 := by decide +kernel
  have b5406 : edgeBlock 9 26497 6 0 := joinBlocks b5404 b5405
  have b5407 : edgeBlock 9 26497 6 64 := by decide +kernel
  exact ⟨b5378, b5401, b5406, b5407⟩

set_option maxHeartbeats 0 in
private theorem grp169 : edgeBlock 10 1279 4 0 ∧ edgeBlock 10 1279 2 16 ∧ edgeBlock 10 1279 0 20 ∧ edgeBlock 9 35671 0 0 ∧ edgeBlock 9 35671 0 1 := by
  have b5408 : edgeBlock 9 26497 7 0 := joinBlocks grp168.2.2.1 grp168.2.2.2
  have b5409 : edgeBlock 9 26497 7 128 := by decide +kernel
  have b5410 : edgeBlock 9 26497 8 0 := joinBlocks b5408 b5409
  have b5411 : edgeBlock 9 26497 8 256 := by decide +kernel
  have b5412 : edgeBlock 9 26497 9 0 := joinBlocks b5410 b5411
  have b5413 : passed 10 26497 := fromEdges (by decide +kernel) b5412
  have b5414 : edgeBlock 10 1279 0 4 := fromChild (p := 26497) (by decide +kernel) b5413
  have b5415 : edgeBlock 10 1279 0 5 := by decide +kernel
  have b5416 : edgeBlock 10 1279 1 4 := joinBlocks b5414 b5415
  have b5417 : edgeBlock 10 1279 1 6 := by decide +kernel
  have b5418 : edgeBlock 10 1279 2 4 := joinBlocks b5416 b5417
  have b5419 : edgeBlock 10 1279 3 0 := joinBlocks grp168.2.1 b5418
  have b5420 : edgeBlock 10 1279 1 8 := by decide +kernel
  have b5421 : edgeBlock 9 29599 6 0 := by decide +kernel
  have b5422 : edgeBlock 9 29599 6 64 := by decide +kernel
  have b5423 : edgeBlock 9 29599 7 0 := joinBlocks b5421 b5422
  have b5424 : edgeBlock 9 29599 7 128 := by decide +kernel
  have b5425 : edgeBlock 9 29599 8 0 := joinBlocks b5423 b5424
  have b5426 : edgeBlock 9 29599 8 256 := by decide +kernel
  have b5427 : edgeBlock 9 29599 9 0 := joinBlocks b5425 b5426
  have b5428 : passed 10 29599 := fromEdges (by decide +kernel) b5427
  have b5429 : edgeBlock 10 1279 0 10 := fromChild (p := 29599) (by decide +kernel) b5428
  have b5430 : edgeBlock 10 1279 0 11 := by decide +kernel
  have b5431 : edgeBlock 10 1279 1 10 := joinBlocks b5429 b5430
  have b5432 : edgeBlock 10 1279 2 8 := joinBlocks b5420 b5431
  have b5433 : edgeBlock 10 1279 2 12 := by decide +kernel
  have b5434 : edgeBlock 10 1279 3 8 := joinBlocks b5432 b5433
  have b5435 : edgeBlock 10 1279 4 0 := joinBlocks b5419 b5434
  have b5436 : edgeBlock 10 1279 2 16 := by decide +kernel
  have b5437 : edgeBlock 10 1279 0 20 := by decide +kernel
  have b5438 : edgeBlock 9 35671 0 0 := by decide +kernel
  have b5439 : edgeBlock 9 35671 0 1 := by decide +kernel
  exact ⟨b5435, b5436, b5437, b5438, b5439⟩

set_option maxHeartbeats 0 in
private theorem grp170 : edgeBlock 10 1279 9 0 := by
  have b5440 : edgeBlock 9 35671 1 0 := joinBlocks grp169.2.2.2.1 grp169.2.2.2.2
  have b5441 : edgeBlock 9 35671 1 2 := by decide +kernel
  have b5442 : edgeBlock 9 35671 2 0 := joinBlocks b5440 b5441
  have b5443 : edgeBlock 9 35671 2 4 := by decide +kernel
  have b5444 : edgeBlock 9 35671 3 0 := joinBlocks b5442 b5443
  have b5445 : edgeBlock 9 35671 3 8 := by decide +kernel
  have b5446 : edgeBlock 9 35671 4 0 := joinBlocks b5444 b5445
  have b5447 : edgeBlock 9 35671 4 16 := by decide +kernel
  have b5448 : edgeBlock 9 35671 5 0 := joinBlocks b5446 b5447
  have b5449 : edgeBlock 9 35671 5 32 := by decide +kernel
  have b5450 : edgeBlock 9 35671 6 0 := joinBlocks b5448 b5449
  have b5451 : edgeBlock 9 35671 6 64 := by decide +kernel
  have b5452 : edgeBlock 9 35671 7 0 := joinBlocks b5450 b5451
  have b5453 : edgeBlock 9 35671 7 128 := by decide +kernel
  have b5454 : edgeBlock 9 35671 8 0 := joinBlocks b5452 b5453
  have b5455 : passed 10 35671 := fromEdges (by decide +kernel) b5454
  have b5456 : edgeBlock 10 1279 0 21 := fromChild (p := 35671) (by decide +kernel) b5455
  have b5457 : edgeBlock 10 1279 1 20 := joinBlocks grp169.2.2.1 b5456
  have b5458 : edgeBlock 10 1279 1 22 := by decide +kernel
  have b5459 : edgeBlock 10 1279 2 20 := joinBlocks b5457 b5458
  have b5460 : edgeBlock 10 1279 3 16 := joinBlocks grp169.2.1 b5459
  have b5461 : edgeBlock 10 1279 3 24 := by decide +kernel
  have b5462 : edgeBlock 10 1279 4 16 := joinBlocks b5460 b5461
  have b5463 : edgeBlock 10 1279 5 0 := joinBlocks grp169.1 b5462
  have b5464 : edgeBlock 10 1279 5 32 := by decide +kernel
  have b5465 : edgeBlock 10 1279 6 0 := joinBlocks b5463 b5464
  have b5466 : edgeBlock 10 1279 6 64 := by decide +kernel
  have b5467 : edgeBlock 10 1279 7 0 := joinBlocks b5465 b5466
  have b5468 : edgeBlock 10 1279 7 128 := by decide +kernel
  have b5469 : edgeBlock 10 1279 8 0 := joinBlocks b5467 b5468
  have b5470 : edgeBlock 10 1279 8 256 := by decide +kernel
  have b5471 : edgeBlock 10 1279 9 0 := joinBlocks b5469 b5470
  exact b5471

set_option maxHeartbeats 0 in
private theorem grp171 : edgeBlock 11 157 1 4 ∧ edgeBlock 10 2917 6 0 ∧ edgeBlock 10 2917 6 64 := by
  have b5472 : edgeBlock 10 1279 9 512 := by decide +kernel
  have b5473 : edgeBlock 10 1279 10 0 := joinBlocks grp170 b5472
  have b5474 : edgeBlock 10 1279 10 1024 := by decide +kernel
  have b5475 : edgeBlock 10 1279 11 0 := joinBlocks b5473 b5474
  have b5476 : passed 11 1279 := fromEdges (by decide +kernel) b5475
  have b5477 : edgeBlock 11 157 0 4 := fromChild (p := 1279) (by decide +kernel) b5476
  have b5478 : edgeBlock 11 157 0 5 := by decide +kernel
  have b5479 : edgeBlock 11 157 1 4 := joinBlocks b5477 b5478
  have b5480 : edgeBlock 10 2917 1 0 := by decide +kernel
  have b5481 : edgeBlock 10 2917 0 2 := by decide +kernel
  have b5482 : edgeBlock 9 30047 6 0 := by decide +kernel
  have b5483 : edgeBlock 9 30047 6 64 := by decide +kernel
  have b5484 : edgeBlock 9 30047 7 0 := joinBlocks b5482 b5483
  have b5485 : edgeBlock 9 30047 7 128 := by decide +kernel
  have b5486 : edgeBlock 9 30047 8 0 := joinBlocks b5484 b5485
  have b5487 : edgeBlock 9 30047 8 256 := by decide +kernel
  have b5488 : edgeBlock 9 30047 9 0 := joinBlocks b5486 b5487
  have b5489 : passed 10 30047 := fromEdges (by decide +kernel) b5488
  have b5490 : edgeBlock 10 2917 0 3 := fromChild (p := 30047) (by decide +kernel) b5489
  have b5491 : edgeBlock 10 2917 1 2 := joinBlocks b5481 b5490
  have b5492 : edgeBlock 10 2917 2 0 := joinBlocks b5480 b5491
  have b5493 : edgeBlock 10 2917 2 4 := by decide +kernel
  have b5494 : edgeBlock 10 2917 3 0 := joinBlocks b5492 b5493
  have b5495 : edgeBlock 10 2917 2 8 := by decide +kernel
  have b5496 : edgeBlock 10 2917 2 12 := by decide +kernel
  have b5497 : edgeBlock 10 2917 3 8 := joinBlocks b5495 b5496
  have b5498 : edgeBlock 10 2917 4 0 := joinBlocks b5494 b5497
  have b5499 : edgeBlock 10 2917 4 16 := by decide +kernel
  have b5500 : edgeBlock 10 2917 5 0 := joinBlocks b5498 b5499
  have b5501 : edgeBlock 10 2917 5 32 := by decide +kernel
  have b5502 : edgeBlock 10 2917 6 0 := joinBlocks b5500 b5501
  have b5503 : edgeBlock 10 2917 6 64 := by decide +kernel
  exact ⟨b5479, b5502, b5503⟩

set_option maxHeartbeats 0 in
private theorem grp172 : edgeBlock 11 157 3 0 ∧ edgeBlock 11 157 0 8 ∧ edgeBlock 10 3463 6 0 ∧ edgeBlock 10 3463 6 64 := by
  have b5504 : edgeBlock 10 2917 7 0 := joinBlocks grp171.2.1 grp171.2.2
  have b5505 : edgeBlock 10 2917 7 128 := by decide +kernel
  have b5506 : edgeBlock 10 2917 8 0 := joinBlocks b5504 b5505
  have b5507 : edgeBlock 10 2917 8 256 := by decide +kernel
  have b5508 : edgeBlock 10 2917 9 0 := joinBlocks b5506 b5507
  have b5509 : edgeBlock 10 2917 9 512 := by decide +kernel
  have b5510 : edgeBlock 10 2917 10 0 := joinBlocks b5508 b5509
  have b5511 : passed 11 2917 := fromEdges (by decide +kernel) b5510
  have b5512 : edgeBlock 11 157 0 6 := fromChild (p := 2917) (by decide +kernel) b5511
  have b5513 : edgeBlock 10 3677 4 0 := by decide +kernel
  have b5514 : edgeBlock 10 3677 4 16 := by decide +kernel
  have b5515 : edgeBlock 10 3677 5 0 := joinBlocks b5513 b5514
  have b5516 : edgeBlock 10 3677 5 32 := by decide +kernel
  have b5517 : edgeBlock 10 3677 6 0 := joinBlocks b5515 b5516
  have b5518 : edgeBlock 10 3677 6 64 := by decide +kernel
  have b5519 : edgeBlock 10 3677 7 0 := joinBlocks b5517 b5518
  have b5520 : edgeBlock 10 3677 7 128 := by decide +kernel
  have b5521 : edgeBlock 10 3677 8 0 := joinBlocks b5519 b5520
  have b5522 : edgeBlock 10 3677 8 256 := by decide +kernel
  have b5523 : edgeBlock 10 3677 9 0 := joinBlocks b5521 b5522
  have b5524 : edgeBlock 10 3677 9 512 := by decide +kernel
  have b5525 : edgeBlock 10 3677 10 0 := joinBlocks b5523 b5524
  have b5526 : passed 11 3677 := fromEdges (by decide +kernel) b5525
  have b5527 : edgeBlock 11 157 0 7 := fromChild (p := 3677) (by decide +kernel) b5526
  have b5528 : edgeBlock 11 157 1 6 := joinBlocks b5512 b5527
  have b5529 : edgeBlock 11 157 2 4 := joinBlocks grp171.1 b5528
  have b5530 : edgeBlock 11 157 3 0 := joinBlocks grp168.1 b5529
  have b5531 : edgeBlock 11 157 0 8 := by decide +kernel
  have b5532 : edgeBlock 10 3463 5 0 := by decide +kernel
  have b5533 : edgeBlock 10 3463 5 32 := by decide +kernel
  have b5534 : edgeBlock 10 3463 6 0 := joinBlocks b5532 b5533
  have b5535 : edgeBlock 10 3463 6 64 := by decide +kernel
  exact ⟨b5530, b5531, b5534, b5535⟩

set_option maxHeartbeats 0 in
private theorem grp173 : edgeBlock 11 157 5 0 ∧ edgeBlock 11 157 4 32 := by
  have b5536 : edgeBlock 10 3463 7 0 := joinBlocks grp172.2.2.1 grp172.2.2.2
  have b5537 : edgeBlock 10 3463 7 128 := by decide +kernel
  have b5538 : edgeBlock 10 3463 8 0 := joinBlocks b5536 b5537
  have b5539 : edgeBlock 10 3463 8 256 := by decide +kernel
  have b5540 : edgeBlock 10 3463 9 0 := joinBlocks b5538 b5539
  have b5541 : edgeBlock 10 3463 9 512 := by decide +kernel
  have b5542 : edgeBlock 10 3463 10 0 := joinBlocks b5540 b5541
  have b5543 : passed 11 3463 := fromEdges (by decide +kernel) b5542
  have b5544 : edgeBlock 11 157 0 9 := fromChild (p := 3463) (by decide +kernel) b5543
  have b5545 : edgeBlock 11 157 1 8 := joinBlocks grp172.2.1 b5544
  have b5546 : edgeBlock 11 157 1 10 := by decide +kernel
  have b5547 : edgeBlock 11 157 2 8 := joinBlocks b5545 b5546
  have b5548 : edgeBlock 10 4721 7 0 := by decide +kernel
  have b5549 : edgeBlock 10 4721 7 128 := by decide +kernel
  have b5550 : edgeBlock 10 4721 8 0 := joinBlocks b5548 b5549
  have b5551 : edgeBlock 10 4721 8 256 := by decide +kernel
  have b5552 : edgeBlock 10 4721 9 0 := joinBlocks b5550 b5551
  have b5553 : passed 11 4721 := fromEdges (by decide +kernel) b5552
  have b5554 : edgeBlock 11 157 0 12 := fromChild (p := 4721) (by decide +kernel) b5553
  have b5555 : edgeBlock 11 157 0 13 := by decide +kernel
  have b5556 : edgeBlock 11 157 1 12 := joinBlocks b5554 b5555
  have b5557 : edgeBlock 11 157 1 14 := by decide +kernel
  have b5558 : edgeBlock 11 157 2 12 := joinBlocks b5556 b5557
  have b5559 : edgeBlock 11 157 3 8 := joinBlocks b5547 b5558
  have b5560 : edgeBlock 11 157 4 0 := joinBlocks grp172.1 b5559
  have b5561 : edgeBlock 11 157 2 16 := by decide +kernel
  have b5562 : edgeBlock 11 157 2 20 := by decide +kernel
  have b5563 : edgeBlock 11 157 3 16 := joinBlocks b5561 b5562
  have b5564 : edgeBlock 11 157 3 24 := by decide +kernel
  have b5565 : edgeBlock 11 157 4 16 := joinBlocks b5563 b5564
  have b5566 : edgeBlock 11 157 5 0 := joinBlocks b5560 b5565
  have b5567 : edgeBlock 11 157 4 32 := by decide +kernel
  exact ⟨b5566, b5567⟩

set_option maxHeartbeats 0 in
private theorem grp174 : edgeBlock 11 157 11 0 ∧ edgeBlock 11 157 10 2048 := by
  have b5568 : edgeBlock 11 157 4 48 := by decide +kernel
  have b5569 : edgeBlock 11 157 5 32 := joinBlocks grp173.2 b5568
  have b5570 : edgeBlock 11 157 6 0 := joinBlocks grp173.1 b5569
  have b5571 : edgeBlock 11 157 4 64 := by decide +kernel
  have b5572 : edgeBlock 11 157 4 80 := by decide +kernel
  have b5573 : edgeBlock 11 157 5 64 := joinBlocks b5571 b5572
  have b5574 : edgeBlock 11 157 5 96 := by decide +kernel
  have b5575 : edgeBlock 11 157 6 64 := joinBlocks b5573 b5574
  have b5576 : edgeBlock 11 157 7 0 := joinBlocks b5570 b5575
  have b5577 : edgeBlock 11 157 5 128 := by decide +kernel
  have b5578 : edgeBlock 11 157 5 160 := by decide +kernel
  have b5579 : edgeBlock 11 157 6 128 := joinBlocks b5577 b5578
  have b5580 : edgeBlock 11 157 6 192 := by decide +kernel
  have b5581 : edgeBlock 11 157 7 128 := joinBlocks b5579 b5580
  have b5582 : edgeBlock 11 157 8 0 := joinBlocks b5576 b5581
  have b5583 : edgeBlock 11 157 6 256 := by decide +kernel
  have b5584 : edgeBlock 11 157 6 320 := by decide +kernel
  have b5585 : edgeBlock 11 157 7 256 := joinBlocks b5583 b5584
  have b5586 : edgeBlock 11 157 7 384 := by decide +kernel
  have b5587 : edgeBlock 11 157 8 256 := joinBlocks b5585 b5586
  have b5588 : edgeBlock 11 157 9 0 := joinBlocks b5582 b5587
  have b5589 : edgeBlock 11 157 8 512 := by decide +kernel
  have b5590 : edgeBlock 11 157 8 768 := by decide +kernel
  have b5591 : edgeBlock 11 157 9 512 := joinBlocks b5589 b5590
  have b5592 : edgeBlock 11 157 10 0 := joinBlocks b5588 b5591
  have b5593 : edgeBlock 11 157 9 1024 := by decide +kernel
  have b5594 : edgeBlock 11 157 9 1536 := by decide +kernel
  have b5595 : edgeBlock 11 157 10 1024 := joinBlocks b5593 b5594
  have b5596 : edgeBlock 11 157 11 0 := joinBlocks b5592 b5595
  have b5597 : edgeBlock 11 157 9 2048 := by decide +kernel
  have b5598 : edgeBlock 11 157 9 2560 := by decide +kernel
  have b5599 : edgeBlock 11 157 10 2048 := joinBlocks b5597 b5598
  exact ⟨b5596, b5599⟩

set_option maxHeartbeats 0 in
private theorem grp175 : edgeBlock 12 37 1 0 ∧ edgeBlock 12 37 0 2 ∧ edgeBlock 11 467 1 0 ∧ edgeBlock 11 467 0 2 ∧ edgeBlock 10 4357 6 0 ∧ edgeBlock 10 4357 6 64 := by
  have b5600 : edgeBlock 11 157 10 3072 := by decide +kernel
  have b5601 : edgeBlock 11 157 11 2048 := joinBlocks grp174.2 b5600
  have b5602 : edgeBlock 11 157 12 0 := joinBlocks grp174.1 b5601
  have b5603 : passed 12 157 := fromEdges (by decide +kernel) b5602
  have b5604 : edgeBlock 12 37 0 0 := fromChild (p := 157) (by decide +kernel) b5603
  have b5605 : edgeBlock 12 37 0 1 := by decide +kernel
  have b5606 : edgeBlock 12 37 1 0 := joinBlocks b5604 b5605
  have b5607 : edgeBlock 12 37 0 2 := by decide +kernel
  have b5608 : edgeBlock 11 467 1 0 := by decide +kernel
  have b5609 : edgeBlock 11 467 0 2 := by decide +kernel
  have b5610 : edgeBlock 9 19541 6 0 := by decide +kernel
  have b5611 : edgeBlock 9 19541 6 64 := by decide +kernel
  have b5612 : edgeBlock 9 19541 7 0 := joinBlocks b5610 b5611
  have b5613 : edgeBlock 9 19541 7 128 := by decide +kernel
  have b5614 : edgeBlock 9 19541 8 0 := joinBlocks b5612 b5613
  have b5615 : edgeBlock 9 19541 8 256 := by decide +kernel
  have b5616 : edgeBlock 9 19541 9 0 := joinBlocks b5614 b5615
  have b5617 : passed 10 19541 := fromEdges (by decide +kernel) b5616
  have b5618 : edgeBlock 10 4357 0 0 := fromChild (p := 19541) (by decide +kernel) b5617
  have b5619 : edgeBlock 10 4357 0 1 := by decide +kernel
  have b5620 : edgeBlock 10 4357 1 0 := joinBlocks b5618 b5619
  have b5621 : edgeBlock 10 4357 1 2 := by decide +kernel
  have b5622 : edgeBlock 10 4357 2 0 := joinBlocks b5620 b5621
  have b5623 : edgeBlock 10 4357 2 4 := by decide +kernel
  have b5624 : edgeBlock 10 4357 3 0 := joinBlocks b5622 b5623
  have b5625 : edgeBlock 10 4357 3 8 := by decide +kernel
  have b5626 : edgeBlock 10 4357 4 0 := joinBlocks b5624 b5625
  have b5627 : edgeBlock 10 4357 4 16 := by decide +kernel
  have b5628 : edgeBlock 10 4357 5 0 := joinBlocks b5626 b5627
  have b5629 : edgeBlock 10 4357 5 32 := by decide +kernel
  have b5630 : edgeBlock 10 4357 6 0 := joinBlocks b5628 b5629
  have b5631 : edgeBlock 10 4357 6 64 := by decide +kernel
  exact ⟨b5606, b5607, b5608, b5609, b5630, b5631⟩

set_option maxHeartbeats 0 in
private theorem grp176 : edgeBlock 12 37 2 0 ∧ edgeBlock 11 271 3 0 := by
  have b5632 : edgeBlock 10 4357 7 0 := joinBlocks grp175.2.2.2.2.1 grp175.2.2.2.2.2
  have b5633 : edgeBlock 10 4357 7 128 := by decide +kernel
  have b5634 : edgeBlock 10 4357 8 0 := joinBlocks b5632 b5633
  have b5635 : edgeBlock 10 4357 8 256 := by decide +kernel
  have b5636 : edgeBlock 10 4357 9 0 := joinBlocks b5634 b5635
  have b5637 : passed 11 4357 := fromEdges (by decide +kernel) b5636
  have b5638 : edgeBlock 11 467 0 3 := fromChild (p := 4357) (by decide +kernel) b5637
  have b5639 : edgeBlock 11 467 1 2 := joinBlocks grp175.2.2.2.1 b5638
  have b5640 : edgeBlock 11 467 2 0 := joinBlocks grp175.2.2.1 b5639
  have b5641 : edgeBlock 11 467 2 4 := by decide +kernel
  have b5642 : edgeBlock 11 467 3 0 := joinBlocks b5640 b5641
  have b5643 : edgeBlock 11 467 3 8 := by decide +kernel
  have b5644 : edgeBlock 11 467 4 0 := joinBlocks b5642 b5643
  have b5645 : edgeBlock 11 467 4 16 := by decide +kernel
  have b5646 : edgeBlock 11 467 5 0 := joinBlocks b5644 b5645
  have b5647 : edgeBlock 11 467 5 32 := by decide +kernel
  have b5648 : edgeBlock 11 467 6 0 := joinBlocks b5646 b5647
  have b5649 : edgeBlock 11 467 6 64 := by decide +kernel
  have b5650 : edgeBlock 11 467 7 0 := joinBlocks b5648 b5649
  have b5651 : edgeBlock 11 467 7 128 := by decide +kernel
  have b5652 : edgeBlock 11 467 8 0 := joinBlocks b5650 b5651
  have b5653 : edgeBlock 11 467 8 256 := by decide +kernel
  have b5654 : edgeBlock 11 467 9 0 := joinBlocks b5652 b5653
  have b5655 : edgeBlock 11 467 9 512 := by decide +kernel
  have b5656 : edgeBlock 11 467 10 0 := joinBlocks b5654 b5655
  have b5657 : edgeBlock 11 467 10 1024 := by decide +kernel
  have b5658 : edgeBlock 11 467 11 0 := joinBlocks b5656 b5657
  have b5659 : passed 12 467 := fromEdges (by decide +kernel) b5658
  have b5660 : edgeBlock 12 37 0 3 := fromChild (p := 467) (by decide +kernel) b5659
  have b5661 : edgeBlock 12 37 1 2 := joinBlocks grp175.2.1 b5660
  have b5662 : edgeBlock 12 37 2 0 := joinBlocks grp175.1 b5661
  have b5663 : edgeBlock 11 271 3 0 := by decide +kernel
  exact ⟨b5662, b5663⟩

set_option maxHeartbeats 0 in
private theorem grp177 : edgeBlock 11 271 9 0 := by
  have b5664 : edgeBlock 11 271 0 8 := by decide +kernel
  have b5665 : edgeBlock 10 4931 6 0 := by decide +kernel
  have b5666 : edgeBlock 10 4931 6 64 := by decide +kernel
  have b5667 : edgeBlock 10 4931 7 0 := joinBlocks b5665 b5666
  have b5668 : edgeBlock 10 4931 7 128 := by decide +kernel
  have b5669 : edgeBlock 10 4931 8 0 := joinBlocks b5667 b5668
  have b5670 : edgeBlock 10 4931 8 256 := by decide +kernel
  have b5671 : edgeBlock 10 4931 9 0 := joinBlocks b5669 b5670
  have b5672 : passed 11 4931 := fromEdges (by decide +kernel) b5671
  have b5673 : edgeBlock 11 271 0 9 := fromChild (p := 4931) (by decide +kernel) b5672
  have b5674 : edgeBlock 11 271 1 8 := joinBlocks b5664 b5673
  have b5675 : edgeBlock 11 271 1 10 := by decide +kernel
  have b5676 : edgeBlock 11 271 2 8 := joinBlocks b5674 b5675
  have b5677 : edgeBlock 11 271 2 12 := by decide +kernel
  have b5678 : edgeBlock 11 271 3 8 := joinBlocks b5676 b5677
  have b5679 : edgeBlock 11 271 4 0 := joinBlocks grp176.2 b5678
  have b5680 : edgeBlock 11 271 3 16 := by decide +kernel
  have b5681 : edgeBlock 11 271 3 24 := by decide +kernel
  have b5682 : edgeBlock 11 271 4 16 := joinBlocks b5680 b5681
  have b5683 : edgeBlock 11 271 5 0 := joinBlocks b5679 b5682
  have b5684 : edgeBlock 11 271 4 32 := by decide +kernel
  have b5685 : edgeBlock 11 271 4 48 := by decide +kernel
  have b5686 : edgeBlock 11 271 5 32 := joinBlocks b5684 b5685
  have b5687 : edgeBlock 11 271 6 0 := joinBlocks b5683 b5686
  have b5688 : edgeBlock 11 271 5 64 := by decide +kernel
  have b5689 : edgeBlock 11 271 5 96 := by decide +kernel
  have b5690 : edgeBlock 11 271 6 64 := joinBlocks b5688 b5689
  have b5691 : edgeBlock 11 271 7 0 := joinBlocks b5687 b5690
  have b5692 : edgeBlock 11 271 7 128 := by decide +kernel
  have b5693 : edgeBlock 11 271 8 0 := joinBlocks b5691 b5692
  have b5694 : edgeBlock 11 271 8 256 := by decide +kernel
  have b5695 : edgeBlock 11 271 9 0 := joinBlocks b5693 b5694
  exact b5695

set_option maxHeartbeats 0 in
private theorem grp178 : edgeBlock 12 37 3 0 ∧ edgeBlock 12 37 1 8 ∧ edgeBlock 11 743 0 0 ∧ edgeBlock 10 4421 9 0 := by
  have b5696 : edgeBlock 11 271 9 512 := by decide +kernel
  have b5697 : edgeBlock 11 271 10 0 := joinBlocks grp177 b5696
  have b5698 : edgeBlock 11 271 9 1024 := by decide +kernel
  have b5699 : edgeBlock 11 271 9 1536 := by decide +kernel
  have b5700 : edgeBlock 11 271 10 1024 := joinBlocks b5698 b5699
  have b5701 : edgeBlock 11 271 11 0 := joinBlocks b5697 b5700
  have b5702 : passed 12 271 := fromEdges (by decide +kernel) b5701
  have b5703 : edgeBlock 12 37 0 4 := fromChild (p := 271) (by decide +kernel) b5702
  have b5704 : edgeBlock 12 37 0 5 := by decide +kernel
  have b5705 : edgeBlock 12 37 1 4 := joinBlocks b5703 b5704
  have b5706 : edgeBlock 12 37 0 6 := by decide +kernel
  have b5707 : edgeBlock 12 37 0 7 := fromChild (p := 1013) (by decide +kernel) grp44.1
  have b5708 : edgeBlock 12 37 1 6 := joinBlocks b5706 b5707
  have b5709 : edgeBlock 12 37 2 4 := joinBlocks b5705 b5708
  have b5710 : edgeBlock 12 37 3 0 := joinBlocks grp176.1 b5709
  have b5711 : edgeBlock 12 37 0 8 := by decide +kernel
  have b5712 : edgeBlock 12 37 0 9 := fromChild (p := 811) (by decide +kernel) grp102.2.1
  have b5713 : edgeBlock 12 37 1 8 := joinBlocks b5711 b5712
  have b5714 : edgeBlock 11 743 0 0 := by decide +kernel
  have b5715 : edgeBlock 10 4421 3 0 := by decide +kernel
  have b5716 : edgeBlock 10 4421 3 8 := by decide +kernel
  have b5717 : edgeBlock 10 4421 4 0 := joinBlocks b5715 b5716
  have b5718 : edgeBlock 10 4421 4 16 := by decide +kernel
  have b5719 : edgeBlock 10 4421 5 0 := joinBlocks b5717 b5718
  have b5720 : edgeBlock 10 4421 5 32 := by decide +kernel
  have b5721 : edgeBlock 10 4421 6 0 := joinBlocks b5719 b5720
  have b5722 : edgeBlock 10 4421 6 64 := by decide +kernel
  have b5723 : edgeBlock 10 4421 7 0 := joinBlocks b5721 b5722
  have b5724 : edgeBlock 10 4421 7 128 := by decide +kernel
  have b5725 : edgeBlock 10 4421 8 0 := joinBlocks b5723 b5724
  have b5726 : edgeBlock 10 4421 8 256 := by decide +kernel
  have b5727 : edgeBlock 10 4421 9 0 := joinBlocks b5725 b5726
  exact ⟨b5710, b5713, b5714, b5727⟩

set_option maxHeartbeats 0 in
private theorem grp179 : edgeBlock 12 37 4 0 ∧ edgeBlock 12 37 3 16 ∧ edgeBlock 12 37 2 24 ∧ edgeBlock 12 37 2 28 := by
  have b5728 : passed 11 4421 := fromEdges (by decide +kernel) grp178.2.2.2
  have b5729 : edgeBlock 11 743 0 1 := fromChild (p := 4421) (by decide +kernel) b5728
  have b5730 : edgeBlock 11 743 1 0 := joinBlocks grp178.2.2.1 b5729
  have b5731 : edgeBlock 11 743 1 2 := by decide +kernel
  have b5732 : edgeBlock 11 743 2 0 := joinBlocks b5730 b5731
  have b5733 : edgeBlock 11 743 2 4 := by decide +kernel
  have b5734 : edgeBlock 11 743 3 0 := joinBlocks b5732 b5733
  have b5735 : edgeBlock 11 743 3 8 := by decide +kernel
  have b5736 : edgeBlock 11 743 4 0 := joinBlocks b5734 b5735
  have b5737 : edgeBlock 11 743 4 16 := by decide +kernel
  have b5738 : edgeBlock 11 743 5 0 := joinBlocks b5736 b5737
  have b5739 : edgeBlock 11 743 5 32 := by decide +kernel
  have b5740 : edgeBlock 11 743 6 0 := joinBlocks b5738 b5739
  have b5741 : edgeBlock 11 743 6 64 := by decide +kernel
  have b5742 : edgeBlock 11 743 7 0 := joinBlocks b5740 b5741
  have b5743 : edgeBlock 11 743 7 128 := by decide +kernel
  have b5744 : edgeBlock 11 743 8 0 := joinBlocks b5742 b5743
  have b5745 : edgeBlock 11 743 8 256 := by decide +kernel
  have b5746 : edgeBlock 11 743 9 0 := joinBlocks b5744 b5745
  have b5747 : edgeBlock 11 743 9 512 := by decide +kernel
  have b5748 : edgeBlock 11 743 10 0 := joinBlocks b5746 b5747
  have b5749 : passed 12 743 := fromEdges (by decide +kernel) b5748
  have b5750 : edgeBlock 12 37 0 10 := fromChild (p := 743) (by decide +kernel) b5749
  have b5751 : edgeBlock 12 37 0 11 := by decide +kernel
  have b5752 : edgeBlock 12 37 1 10 := joinBlocks b5750 b5751
  have b5753 : edgeBlock 12 37 2 8 := joinBlocks grp178.2.1 b5752
  have b5754 : edgeBlock 12 37 2 12 := by decide +kernel
  have b5755 : edgeBlock 12 37 3 8 := joinBlocks b5753 b5754
  have b5756 : edgeBlock 12 37 4 0 := joinBlocks grp178.1 b5755
  have b5757 : edgeBlock 12 37 3 16 := by decide +kernel
  have b5758 : edgeBlock 12 37 2 24 := by decide +kernel
  have b5759 : edgeBlock 12 37 2 28 := by decide +kernel
  exact ⟨b5756, b5757, b5758, b5759⟩

set_option maxHeartbeats 0 in
private theorem grp180 : edgeBlock 12 37 5 0 ∧ edgeBlock 12 37 4 32 ∧ edgeBlock 12 37 0 48 ∧ edgeBlock 11 3191 3 0 := by
  have b5760 : edgeBlock 12 37 3 24 := joinBlocks grp179.2.2.1 grp179.2.2.2
  have b5761 : edgeBlock 12 37 4 16 := joinBlocks grp179.2.1 b5760
  have b5762 : edgeBlock 12 37 5 0 := joinBlocks grp179.1 b5761
  have b5763 : edgeBlock 12 37 1 32 := by decide +kernel
  have b5764 : edgeBlock 12 37 1 34 := by decide +kernel
  have b5765 : edgeBlock 12 37 2 32 := joinBlocks b5763 b5764
  have b5766 : edgeBlock 12 37 2 36 := by decide +kernel
  have b5767 : edgeBlock 12 37 3 32 := joinBlocks b5765 b5766
  have b5768 : edgeBlock 12 37 1 40 := by decide +kernel
  have b5769 : edgeBlock 12 37 1 42 := by decide +kernel
  have b5770 : edgeBlock 12 37 2 40 := joinBlocks b5768 b5769
  have b5771 : edgeBlock 12 37 2 44 := by decide +kernel
  have b5772 : edgeBlock 12 37 3 40 := joinBlocks b5770 b5771
  have b5773 : edgeBlock 12 37 4 32 := joinBlocks b5767 b5772
  have b5774 : edgeBlock 12 37 0 48 := by decide +kernel
  have b5775 : edgeBlock 10 12959 4 0 := by decide +kernel
  have b5776 : edgeBlock 10 12959 4 16 := by decide +kernel
  have b5777 : edgeBlock 10 12959 5 0 := joinBlocks b5775 b5776
  have b5778 : edgeBlock 10 12959 5 32 := by decide +kernel
  have b5779 : edgeBlock 10 12959 6 0 := joinBlocks b5777 b5778
  have b5780 : edgeBlock 10 12959 6 64 := by decide +kernel
  have b5781 : edgeBlock 10 12959 7 0 := joinBlocks b5779 b5780
  have b5782 : edgeBlock 10 12959 7 128 := by decide +kernel
  have b5783 : edgeBlock 10 12959 8 0 := joinBlocks b5781 b5782
  have b5784 : passed 11 12959 := fromEdges (by decide +kernel) b5783
  have b5785 : edgeBlock 11 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b5784
  have b5786 : edgeBlock 11 3191 0 1 := by decide +kernel
  have b5787 : edgeBlock 11 3191 1 0 := joinBlocks b5785 b5786
  have b5788 : edgeBlock 11 3191 1 2 := by decide +kernel
  have b5789 : edgeBlock 11 3191 2 0 := joinBlocks b5787 b5788
  have b5790 : edgeBlock 11 3191 2 4 := by decide +kernel
  have b5791 : edgeBlock 11 3191 3 0 := joinBlocks b5789 b5790
  exact ⟨b5762, b5773, b5774, b5791⟩

set_option maxHeartbeats 0 in
private theorem grp181 : passed 12 3191 ∧ passed 12 2111 ∧ edgeBlock 12 37 3 48 ∧ edgeBlock 12 37 3 56 := by
  have b5792 : edgeBlock 11 3191 3 8 := by decide +kernel
  have b5793 : edgeBlock 11 3191 4 0 := joinBlocks grp180.2.2.2 b5792
  have b5794 : edgeBlock 11 3191 4 16 := by decide +kernel
  have b5795 : edgeBlock 11 3191 5 0 := joinBlocks b5793 b5794
  have b5796 : edgeBlock 11 3191 5 32 := by decide +kernel
  have b5797 : edgeBlock 11 3191 6 0 := joinBlocks b5795 b5796
  have b5798 : edgeBlock 11 3191 6 64 := by decide +kernel
  have b5799 : edgeBlock 11 3191 7 0 := joinBlocks b5797 b5798
  have b5800 : edgeBlock 11 3191 7 128 := by decide +kernel
  have b5801 : edgeBlock 11 3191 8 0 := joinBlocks b5799 b5800
  have b5802 : passed 12 3191 := fromEdges (by decide +kernel) b5801
  have b5803 : edgeBlock 12 37 0 49 := fromChild (p := 3191) (by decide +kernel) b5802
  have b5804 : edgeBlock 12 37 1 48 := joinBlocks grp180.2.2.1 b5803
  have b5805 : edgeBlock 12 37 1 50 := by decide +kernel
  have b5806 : edgeBlock 12 37 2 48 := joinBlocks b5804 b5805
  have b5807 : edgeBlock 11 2111 4 0 := by decide +kernel
  have b5808 : edgeBlock 11 2111 4 16 := by decide +kernel
  have b5809 : edgeBlock 11 2111 5 0 := joinBlocks b5807 b5808
  have b5810 : edgeBlock 11 2111 5 32 := by decide +kernel
  have b5811 : edgeBlock 11 2111 6 0 := joinBlocks b5809 b5810
  have b5812 : edgeBlock 11 2111 6 64 := by decide +kernel
  have b5813 : edgeBlock 11 2111 7 0 := joinBlocks b5811 b5812
  have b5814 : edgeBlock 11 2111 7 128 := by decide +kernel
  have b5815 : edgeBlock 11 2111 8 0 := joinBlocks b5813 b5814
  have b5816 : passed 12 2111 := fromEdges (by decide +kernel) b5815
  have b5817 : edgeBlock 12 37 0 52 := fromChild (p := 2111) (by decide +kernel) b5816
  have b5818 : edgeBlock 12 37 0 53 := by decide +kernel
  have b5819 : edgeBlock 12 37 1 52 := joinBlocks b5817 b5818
  have b5820 : edgeBlock 12 37 1 54 := by decide +kernel
  have b5821 : edgeBlock 12 37 2 52 := joinBlocks b5819 b5820
  have b5822 : edgeBlock 12 37 3 48 := joinBlocks b5806 b5821
  have b5823 : edgeBlock 12 37 3 56 := by decide +kernel
  exact ⟨b5802, b5816, b5822, b5823⟩

set_option maxHeartbeats 0 in
private theorem grp182 : edgeBlock 12 37 11 0 ∧ edgeBlock 12 37 11 2048 := by
  have b5824 : edgeBlock 12 37 4 48 := joinBlocks grp181.2.2.1 grp181.2.2.2
  have b5825 : edgeBlock 12 37 5 32 := joinBlocks grp180.2.1 b5824
  have b5826 : edgeBlock 12 37 6 0 := joinBlocks grp180.1 b5825
  have b5827 : edgeBlock 12 37 5 64 := by decide +kernel
  have b5828 : edgeBlock 12 37 5 96 := by decide +kernel
  have b5829 : edgeBlock 12 37 6 64 := joinBlocks b5827 b5828
  have b5830 : edgeBlock 12 37 7 0 := joinBlocks b5826 b5829
  have b5831 : edgeBlock 12 37 6 128 := by decide +kernel
  have b5832 : edgeBlock 12 37 5 192 := by decide +kernel
  have b5833 : edgeBlock 12 37 5 224 := by decide +kernel
  have b5834 : edgeBlock 12 37 6 192 := joinBlocks b5832 b5833
  have b5835 : edgeBlock 12 37 7 128 := joinBlocks b5831 b5834
  have b5836 : edgeBlock 12 37 8 0 := joinBlocks b5830 b5835
  have b5837 : edgeBlock 12 37 6 256 := by decide +kernel
  have b5838 : edgeBlock 12 37 6 320 := by decide +kernel
  have b5839 : edgeBlock 12 37 7 256 := joinBlocks b5837 b5838
  have b5840 : edgeBlock 12 37 7 384 := by decide +kernel
  have b5841 : edgeBlock 12 37 8 256 := joinBlocks b5839 b5840
  have b5842 : edgeBlock 12 37 9 0 := joinBlocks b5836 b5841
  have b5843 : edgeBlock 12 37 8 512 := by decide +kernel
  have b5844 : edgeBlock 12 37 8 768 := by decide +kernel
  have b5845 : edgeBlock 12 37 9 512 := joinBlocks b5843 b5844
  have b5846 : edgeBlock 12 37 10 0 := joinBlocks b5842 b5845
  have b5847 : edgeBlock 12 37 9 1024 := by decide +kernel
  have b5848 : edgeBlock 12 37 9 1536 := by decide +kernel
  have b5849 : edgeBlock 12 37 10 1024 := joinBlocks b5847 b5848
  have b5850 : edgeBlock 12 37 11 0 := joinBlocks b5846 b5849
  have b5851 : edgeBlock 12 37 9 2048 := by decide +kernel
  have b5852 : edgeBlock 12 37 9 2560 := by decide +kernel
  have b5853 : edgeBlock 12 37 10 2048 := joinBlocks b5851 b5852
  have b5854 : edgeBlock 12 37 10 3072 := by decide +kernel
  have b5855 : edgeBlock 12 37 11 2048 := joinBlocks b5853 b5854
  exact ⟨b5850, b5855⟩

set_option maxHeartbeats 0 in
private theorem grp183 : seedBlock 1 8 ∧ seedBlock 0 10 ∧ edgeBlock 9 7417 7 0 := by
  have b5856 : edgeBlock 12 37 12 0 := joinBlocks grp182.1 grp182.2
  have b5857 : passed 13 37 := fromEdges (by decide +kernel) b5856
  have b5858 : seedBlock 0 9 := seedFromChild b5857
  have b5859 : seedBlock 1 8 := joinBlocks grp151.2.1 b5858
  have b5860 : seedBlock 0 10 := by decide +kernel
  have b5861 : edgeBlock 8 47881 6 0 := by decide +kernel
  have b5862 : edgeBlock 8 47881 6 64 := by decide +kernel
  have b5863 : edgeBlock 8 47881 7 0 := joinBlocks b5861 b5862
  have b5864 : edgeBlock 8 47881 7 128 := by decide +kernel
  have b5865 : edgeBlock 8 47881 8 0 := joinBlocks b5863 b5864
  have b5866 : edgeBlock 8 47881 8 256 := by decide +kernel
  have b5867 : edgeBlock 8 47881 9 0 := joinBlocks b5865 b5866
  have b5868 : edgeBlock 8 47881 9 512 := by decide +kernel
  have b5869 : edgeBlock 8 47881 10 0 := joinBlocks b5867 b5868
  have b5870 : passed 9 47881 := fromEdges (by decide +kernel) b5869
  have b5871 : edgeBlock 9 7417 0 0 := fromChild (p := 47881) (by decide +kernel) b5870
  have b5872 : edgeBlock 9 7417 0 1 := by decide +kernel
  have b5873 : edgeBlock 9 7417 1 0 := joinBlocks b5871 b5872
  have b5874 : edgeBlock 9 7417 1 2 := by decide +kernel
  have b5875 : edgeBlock 9 7417 2 0 := joinBlocks b5873 b5874
  have b5876 : edgeBlock 9 7417 2 4 := by decide +kernel
  have b5877 : edgeBlock 9 7417 3 0 := joinBlocks b5875 b5876
  have b5878 : edgeBlock 9 7417 3 8 := by decide +kernel
  have b5879 : edgeBlock 9 7417 4 0 := joinBlocks b5877 b5878
  have b5880 : edgeBlock 9 7417 3 16 := by decide +kernel
  have b5881 : edgeBlock 9 7417 3 24 := by decide +kernel
  have b5882 : edgeBlock 9 7417 4 16 := joinBlocks b5880 b5881
  have b5883 : edgeBlock 9 7417 5 0 := joinBlocks b5879 b5882
  have b5884 : edgeBlock 9 7417 5 32 := by decide +kernel
  have b5885 : edgeBlock 9 7417 6 0 := joinBlocks b5883 b5884
  have b5886 : edgeBlock 9 7417 6 64 := by decide +kernel
  have b5887 : edgeBlock 9 7417 7 0 := joinBlocks b5885 b5886
  exact ⟨b5859, b5860, b5887⟩

set_option maxHeartbeats 0 in
private theorem grp184 : edgeBlock 10 1019 0 0 ∧ edgeBlock 8 29527 1 0 ∧ edgeBlock 8 29527 0 2 := by
  have b5888 : edgeBlock 9 7417 7 128 := by decide +kernel
  have b5889 : edgeBlock 9 7417 8 0 := joinBlocks grp183.2.2 b5888
  have b5890 : edgeBlock 9 7417 8 256 := by decide +kernel
  have b5891 : edgeBlock 9 7417 9 0 := joinBlocks b5889 b5890
  have b5892 : edgeBlock 9 7417 9 512 := by decide +kernel
  have b5893 : edgeBlock 9 7417 10 0 := joinBlocks b5891 b5892
  have b5894 : edgeBlock 9 7417 10 1024 := by decide +kernel
  have b5895 : edgeBlock 9 7417 11 0 := joinBlocks b5893 b5894
  have b5896 : passed 10 7417 := fromEdges (by decide +kernel) b5895
  have b5897 : edgeBlock 10 1019 0 0 := fromChild (p := 7417) (by decide +kernel) b5896
  have b5898 : edgeBlock 7 209929 2 0 := by decide +kernel
  have b5899 : edgeBlock 7 209929 2 4 := by decide +kernel
  have b5900 : edgeBlock 7 209929 3 0 := joinBlocks b5898 b5899
  have b5901 : edgeBlock 7 209929 3 8 := by decide +kernel
  have b5902 : edgeBlock 7 209929 4 0 := joinBlocks b5900 b5901
  have b5903 : edgeBlock 7 209929 4 16 := by decide +kernel
  have b5904 : edgeBlock 7 209929 5 0 := joinBlocks b5902 b5903
  have b5905 : edgeBlock 7 209929 5 32 := by decide +kernel
  have b5906 : edgeBlock 7 209929 6 0 := joinBlocks b5904 b5905
  have b5907 : edgeBlock 7 209929 6 64 := by decide +kernel
  have b5908 : edgeBlock 7 209929 7 0 := joinBlocks b5906 b5907
  have b5909 : edgeBlock 7 209929 7 128 := by decide +kernel
  have b5910 : edgeBlock 7 209929 8 0 := joinBlocks b5908 b5909
  have b5911 : edgeBlock 7 209929 8 256 := by decide +kernel
  have b5912 : edgeBlock 7 209929 9 0 := joinBlocks b5910 b5911
  have b5913 : edgeBlock 7 209929 9 512 := by decide +kernel
  have b5914 : edgeBlock 7 209929 10 0 := joinBlocks b5912 b5913
  have b5915 : passed 8 209929 := fromEdges (by decide +kernel) b5914
  have b5916 : edgeBlock 8 29527 0 0 := fromChild (p := 209929) (by decide +kernel) b5915
  have b5917 : edgeBlock 8 29527 0 1 := by decide +kernel
  have b5918 : edgeBlock 8 29527 1 0 := joinBlocks b5916 b5917
  have b5919 : edgeBlock 8 29527 0 2 := by decide +kernel
  exact ⟨b5897, b5918, b5919⟩

set_option maxHeartbeats 0 in
private theorem grp185 : edgeBlock 8 29527 10 0 ∧ edgeBlock 8 29527 10 1024 := by
  have b5920 : edgeBlock 7 387449 4 0 := by decide +kernel
  have b5921 : edgeBlock 7 387449 4 16 := by decide +kernel
  have b5922 : edgeBlock 7 387449 5 0 := joinBlocks b5920 b5921
  have b5923 : edgeBlock 7 387449 5 32 := by decide +kernel
  have b5924 : edgeBlock 7 387449 6 0 := joinBlocks b5922 b5923
  have b5925 : edgeBlock 7 387449 6 64 := by decide +kernel
  have b5926 : edgeBlock 7 387449 7 0 := joinBlocks b5924 b5925
  have b5927 : edgeBlock 7 387449 7 128 := by decide +kernel
  have b5928 : edgeBlock 7 387449 8 0 := joinBlocks b5926 b5927
  have b5929 : edgeBlock 7 387449 8 256 := by decide +kernel
  have b5930 : edgeBlock 7 387449 9 0 := joinBlocks b5928 b5929
  have b5931 : passed 8 387449 := fromEdges (by decide +kernel) b5930
  have b5932 : edgeBlock 8 29527 0 3 := fromChild (p := 387449) (by decide +kernel) b5931
  have b5933 : edgeBlock 8 29527 1 2 := joinBlocks grp184.2.2 b5932
  have b5934 : edgeBlock 8 29527 2 0 := joinBlocks grp184.2.1 b5933
  have b5935 : edgeBlock 8 29527 2 4 := by decide +kernel
  have b5936 : edgeBlock 8 29527 3 0 := joinBlocks b5934 b5935
  have b5937 : edgeBlock 8 29527 3 8 := by decide +kernel
  have b5938 : edgeBlock 8 29527 4 0 := joinBlocks b5936 b5937
  have b5939 : edgeBlock 8 29527 4 16 := by decide +kernel
  have b5940 : edgeBlock 8 29527 5 0 := joinBlocks b5938 b5939
  have b5941 : edgeBlock 8 29527 5 32 := by decide +kernel
  have b5942 : edgeBlock 8 29527 6 0 := joinBlocks b5940 b5941
  have b5943 : edgeBlock 8 29527 6 64 := by decide +kernel
  have b5944 : edgeBlock 8 29527 7 0 := joinBlocks b5942 b5943
  have b5945 : edgeBlock 8 29527 7 128 := by decide +kernel
  have b5946 : edgeBlock 8 29527 8 0 := joinBlocks b5944 b5945
  have b5947 : edgeBlock 8 29527 8 256 := by decide +kernel
  have b5948 : edgeBlock 8 29527 9 0 := joinBlocks b5946 b5947
  have b5949 : edgeBlock 8 29527 9 512 := by decide +kernel
  have b5950 : edgeBlock 8 29527 10 0 := joinBlocks b5948 b5949
  have b5951 : edgeBlock 8 29527 10 1024 := by decide +kernel
  exact ⟨b5950, b5951⟩

set_option maxHeartbeats 0 in
private theorem grp186 : edgeBlock 9 6011 0 0 ∧ edgeBlock 7 161047 2 0 ∧ edgeBlock 7 161047 1 4 ∧ edgeBlock 7 161047 0 6 ∧ passed 6 9112091 := by
  have b5952 : edgeBlock 8 29527 11 0 := joinBlocks grp185.1 grp185.2
  have b5953 : passed 9 29527 := fromEdges (by decide +kernel) b5952
  have b5954 : edgeBlock 9 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b5953
  have b5955 : edgeBlock 7 161047 2 0 := by decide +kernel
  have b5956 : edgeBlock 6 1739263 5 0 := by decide +kernel
  have b5957 : edgeBlock 6 1739263 5 32 := by decide +kernel
  have b5958 : edgeBlock 6 1739263 6 0 := joinBlocks b5956 b5957
  have b5959 : edgeBlock 6 1739263 6 64 := by decide +kernel
  have b5960 : edgeBlock 6 1739263 7 0 := joinBlocks b5958 b5959
  have b5961 : edgeBlock 6 1739263 7 128 := by decide +kernel
  have b5962 : edgeBlock 6 1739263 8 0 := joinBlocks b5960 b5961
  have b5963 : edgeBlock 6 1739263 8 256 := by decide +kernel
  have b5964 : edgeBlock 6 1739263 9 0 := joinBlocks b5962 b5963
  have b5965 : passed 7 1739263 := fromEdges (by decide +kernel) b5964
  have b5966 : edgeBlock 7 161047 0 4 := fromChild (p := 1739263) (by decide +kernel) b5965
  have b5967 : edgeBlock 7 161047 0 5 := by decide +kernel
  have b5968 : edgeBlock 7 161047 1 4 := joinBlocks b5966 b5967
  have b5969 : edgeBlock 7 161047 0 6 := by decide +kernel
  have b5970 : edgeBlock 5 9112091 2 0 := by decide +kernel
  have b5971 : edgeBlock 5 9112091 2 4 := by decide +kernel
  have b5972 : edgeBlock 5 9112091 3 0 := joinBlocks b5970 b5971
  have b5973 : edgeBlock 5 9112091 3 8 := by decide +kernel
  have b5974 : edgeBlock 5 9112091 4 0 := joinBlocks b5972 b5973
  have b5975 : edgeBlock 5 9112091 4 16 := by decide +kernel
  have b5976 : edgeBlock 5 9112091 5 0 := joinBlocks b5974 b5975
  have b5977 : edgeBlock 5 9112091 5 32 := by decide +kernel
  have b5978 : edgeBlock 5 9112091 6 0 := joinBlocks b5976 b5977
  have b5979 : edgeBlock 5 9112091 6 64 := by decide +kernel
  have b5980 : edgeBlock 5 9112091 7 0 := joinBlocks b5978 b5979
  have b5981 : edgeBlock 5 9112091 7 128 := by decide +kernel
  have b5982 : edgeBlock 5 9112091 8 0 := joinBlocks b5980 b5981
  have b5983 : passed 6 9112091 := fromEdges (by decide +kernel) b5982
  exact ⟨b5954, b5955, b5968, b5969, b5983⟩

set_option maxHeartbeats 0 in
private theorem grp187 : edgeBlock 7 161047 8 0 := by
  have b5984 : edgeBlock 6 2835293 0 0 := fromChild (p := 9112091) (by decide +kernel) grp186.2.2.2.2
  have b5985 : edgeBlock 6 2835293 0 1 := by decide +kernel
  have b5986 : edgeBlock 6 2835293 1 0 := joinBlocks b5984 b5985
  have b5987 : edgeBlock 6 2835293 1 2 := by decide +kernel
  have b5988 : edgeBlock 6 2835293 2 0 := joinBlocks b5986 b5987
  have b5989 : edgeBlock 6 2835293 2 4 := by decide +kernel
  have b5990 : edgeBlock 6 2835293 3 0 := joinBlocks b5988 b5989
  have b5991 : edgeBlock 6 2835293 3 8 := by decide +kernel
  have b5992 : edgeBlock 6 2835293 4 0 := joinBlocks b5990 b5991
  have b5993 : edgeBlock 6 2835293 4 16 := by decide +kernel
  have b5994 : edgeBlock 6 2835293 5 0 := joinBlocks b5992 b5993
  have b5995 : edgeBlock 6 2835293 5 32 := by decide +kernel
  have b5996 : edgeBlock 6 2835293 6 0 := joinBlocks b5994 b5995
  have b5997 : edgeBlock 6 2835293 6 64 := by decide +kernel
  have b5998 : edgeBlock 6 2835293 7 0 := joinBlocks b5996 b5997
  have b5999 : edgeBlock 6 2835293 7 128 := by decide +kernel
  have b6000 : edgeBlock 6 2835293 8 0 := joinBlocks b5998 b5999
  have b6001 : passed 7 2835293 := fromEdges (by decide +kernel) b6000
  have b6002 : edgeBlock 7 161047 0 7 := fromChild (p := 2835293) (by decide +kernel) b6001
  have b6003 : edgeBlock 7 161047 1 6 := joinBlocks grp186.2.2.2.1 b6002
  have b6004 : edgeBlock 7 161047 2 4 := joinBlocks grp186.2.2.1 b6003
  have b6005 : edgeBlock 7 161047 3 0 := joinBlocks grp186.2.1 b6004
  have b6006 : edgeBlock 7 161047 3 8 := by decide +kernel
  have b6007 : edgeBlock 7 161047 4 0 := joinBlocks b6005 b6006
  have b6008 : edgeBlock 7 161047 4 16 := by decide +kernel
  have b6009 : edgeBlock 7 161047 5 0 := joinBlocks b6007 b6008
  have b6010 : edgeBlock 7 161047 5 32 := by decide +kernel
  have b6011 : edgeBlock 7 161047 6 0 := joinBlocks b6009 b6010
  have b6012 : edgeBlock 7 161047 6 64 := by decide +kernel
  have b6013 : edgeBlock 7 161047 7 0 := joinBlocks b6011 b6012
  have b6014 : edgeBlock 7 161047 7 128 := by decide +kernel
  have b6015 : edgeBlock 7 161047 8 0 := joinBlocks b6013 b6014
  exact b6015

set_option maxHeartbeats 0 in
private theorem grp188 : edgeBlock 8 47653 9 0 := by
  have b6016 : edgeBlock 7 161047 8 256 := by decide +kernel
  have b6017 : edgeBlock 7 161047 9 0 := joinBlocks grp187 b6016
  have b6018 : edgeBlock 7 161047 9 512 := by decide +kernel
  have b6019 : edgeBlock 7 161047 10 0 := joinBlocks b6017 b6018
  have b6020 : passed 8 161047 := fromEdges (by decide +kernel) b6019
  have b6021 : edgeBlock 8 47653 0 0 := fromChild (p := 161047) (by decide +kernel) b6020
  have b6022 : edgeBlock 8 47653 0 1 := by decide +kernel
  have b6023 : edgeBlock 8 47653 1 0 := joinBlocks b6021 b6022
  have b6024 : edgeBlock 8 47653 0 2 := by decide +kernel
  have b6025 : edgeBlock 7 479231 7 0 := by decide +kernel
  have b6026 : edgeBlock 7 479231 7 128 := by decide +kernel
  have b6027 : edgeBlock 7 479231 8 0 := joinBlocks b6025 b6026
  have b6028 : edgeBlock 7 479231 8 256 := by decide +kernel
  have b6029 : edgeBlock 7 479231 9 0 := joinBlocks b6027 b6028
  have b6030 : passed 8 479231 := fromEdges (by decide +kernel) b6029
  have b6031 : edgeBlock 8 47653 0 3 := fromChild (p := 479231) (by decide +kernel) b6030
  have b6032 : edgeBlock 8 47653 1 2 := joinBlocks b6024 b6031
  have b6033 : edgeBlock 8 47653 2 0 := joinBlocks b6023 b6032
  have b6034 : edgeBlock 8 47653 2 4 := by decide +kernel
  have b6035 : edgeBlock 8 47653 3 0 := joinBlocks b6033 b6034
  have b6036 : edgeBlock 8 47653 3 8 := by decide +kernel
  have b6037 : edgeBlock 8 47653 4 0 := joinBlocks b6035 b6036
  have b6038 : edgeBlock 8 47653 4 16 := by decide +kernel
  have b6039 : edgeBlock 8 47653 5 0 := joinBlocks b6037 b6038
  have b6040 : edgeBlock 8 47653 5 32 := by decide +kernel
  have b6041 : edgeBlock 8 47653 6 0 := joinBlocks b6039 b6040
  have b6042 : edgeBlock 8 47653 6 64 := by decide +kernel
  have b6043 : edgeBlock 8 47653 7 0 := joinBlocks b6041 b6042
  have b6044 : edgeBlock 8 47653 7 128 := by decide +kernel
  have b6045 : edgeBlock 8 47653 8 0 := joinBlocks b6043 b6044
  have b6046 : edgeBlock 8 47653 8 256 := by decide +kernel
  have b6047 : edgeBlock 8 47653 9 0 := joinBlocks b6045 b6046
  exact b6047

set_option maxHeartbeats 0 in
private theorem grp189 : edgeBlock 9 6011 5 0 ∧ edgeBlock 9 6011 5 32 := by
  have b6048 : edgeBlock 8 47653 9 512 := by decide +kernel
  have b6049 : edgeBlock 8 47653 10 0 := joinBlocks grp188 b6048
  have b6050 : passed 9 47653 := fromEdges (by decide +kernel) b6049
  have b6051 : edgeBlock 9 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b6050
  have b6052 : edgeBlock 9 6011 1 0 := joinBlocks grp186.1 b6051
  have b6053 : edgeBlock 9 6011 1 2 := by decide +kernel
  have b6054 : edgeBlock 9 6011 2 0 := joinBlocks b6052 b6053
  have b6055 : edgeBlock 9 6011 2 4 := by decide +kernel
  have b6056 : edgeBlock 9 6011 3 0 := joinBlocks b6054 b6055
  have b6057 : edgeBlock 9 6011 3 8 := by decide +kernel
  have b6058 : edgeBlock 9 6011 4 0 := joinBlocks b6056 b6057
  have b6059 : edgeBlock 9 6011 1 16 := by decide +kernel
  have b6060 : edgeBlock 9 6011 0 18 := by decide +kernel
  have b6061 : edgeBlock 8 153151 4 0 := by decide +kernel
  have b6062 : edgeBlock 8 153151 4 16 := by decide +kernel
  have b6063 : edgeBlock 8 153151 5 0 := joinBlocks b6061 b6062
  have b6064 : edgeBlock 8 153151 5 32 := by decide +kernel
  have b6065 : edgeBlock 8 153151 6 0 := joinBlocks b6063 b6064
  have b6066 : edgeBlock 8 153151 6 64 := by decide +kernel
  have b6067 : edgeBlock 8 153151 7 0 := joinBlocks b6065 b6066
  have b6068 : edgeBlock 8 153151 7 128 := by decide +kernel
  have b6069 : edgeBlock 8 153151 8 0 := joinBlocks b6067 b6068
  have b6070 : passed 9 153151 := fromEdges (by decide +kernel) b6069
  have b6071 : edgeBlock 9 6011 0 19 := fromChild (p := 153151) (by decide +kernel) b6070
  have b6072 : edgeBlock 9 6011 1 18 := joinBlocks b6060 b6071
  have b6073 : edgeBlock 9 6011 2 16 := joinBlocks b6059 b6072
  have b6074 : edgeBlock 9 6011 2 20 := by decide +kernel
  have b6075 : edgeBlock 9 6011 3 16 := joinBlocks b6073 b6074
  have b6076 : edgeBlock 9 6011 3 24 := by decide +kernel
  have b6077 : edgeBlock 9 6011 4 16 := joinBlocks b6075 b6076
  have b6078 : edgeBlock 9 6011 5 0 := joinBlocks b6058 b6077
  have b6079 : edgeBlock 9 6011 5 32 := by decide +kernel
  exact ⟨b6078, b6079⟩

set_option maxHeartbeats 0 in
private theorem grp190 : edgeBlock 10 1019 1 0 ∧ edgeBlock 10 1019 0 2 ∧ edgeBlock 9 9461 5 0 := by
  have b6080 : edgeBlock 9 6011 6 0 := joinBlocks grp189.1 grp189.2
  have b6081 : edgeBlock 9 6011 6 64 := by decide +kernel
  have b6082 : edgeBlock 9 6011 7 0 := joinBlocks b6080 b6081
  have b6083 : edgeBlock 9 6011 7 128 := by decide +kernel
  have b6084 : edgeBlock 9 6011 8 0 := joinBlocks b6082 b6083
  have b6085 : edgeBlock 9 6011 8 256 := by decide +kernel
  have b6086 : edgeBlock 9 6011 9 0 := joinBlocks b6084 b6085
  have b6087 : edgeBlock 9 6011 9 512 := by decide +kernel
  have b6088 : edgeBlock 9 6011 10 0 := joinBlocks b6086 b6087
  have b6089 : edgeBlock 9 6011 10 1024 := by decide +kernel
  have b6090 : edgeBlock 9 6011 11 0 := joinBlocks b6088 b6089
  have b6091 : passed 10 6011 := fromEdges (by decide +kernel) b6090
  have b6092 : edgeBlock 10 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b6091
  have b6093 : edgeBlock 10 1019 1 0 := joinBlocks grp184.1 b6092
  have b6094 : edgeBlock 10 1019 0 2 := by decide +kernel
  have b6095 : edgeBlock 9 9461 2 0 := by decide +kernel
  have b6096 : edgeBlock 8 72719 7 0 := by decide +kernel
  have b6097 : edgeBlock 8 72719 7 128 := by decide +kernel
  have b6098 : edgeBlock 8 72719 8 0 := joinBlocks b6096 b6097
  have b6099 : edgeBlock 8 72719 8 256 := by decide +kernel
  have b6100 : edgeBlock 8 72719 9 0 := joinBlocks b6098 b6099
  have b6101 : passed 9 72719 := fromEdges (by decide +kernel) b6100
  have b6102 : edgeBlock 9 9461 0 4 := fromChild (p := 72719) (by decide +kernel) b6101
  have b6103 : edgeBlock 9 9461 0 5 := by decide +kernel
  have b6104 : edgeBlock 9 9461 1 4 := joinBlocks b6102 b6103
  have b6105 : edgeBlock 9 9461 1 6 := by decide +kernel
  have b6106 : edgeBlock 9 9461 2 4 := joinBlocks b6104 b6105
  have b6107 : edgeBlock 9 9461 3 0 := joinBlocks b6095 b6106
  have b6108 : edgeBlock 9 9461 3 8 := by decide +kernel
  have b6109 : edgeBlock 9 9461 4 0 := joinBlocks b6107 b6108
  have b6110 : edgeBlock 9 9461 4 16 := by decide +kernel
  have b6111 : edgeBlock 9 9461 5 0 := joinBlocks b6109 b6110
  exact ⟨b6093, b6094, b6111⟩

set_option maxHeartbeats 0 in
private theorem grp191 : edgeBlock 10 1019 4 0 := by
  have b6112 : edgeBlock 9 9461 5 32 := by decide +kernel
  have b6113 : edgeBlock 9 9461 6 0 := joinBlocks grp190.2.2 b6112
  have b6114 : edgeBlock 9 9461 6 64 := by decide +kernel
  have b6115 : edgeBlock 9 9461 7 0 := joinBlocks b6113 b6114
  have b6116 : edgeBlock 9 9461 7 128 := by decide +kernel
  have b6117 : edgeBlock 9 9461 8 0 := joinBlocks b6115 b6116
  have b6118 : edgeBlock 9 9461 8 256 := by decide +kernel
  have b6119 : edgeBlock 9 9461 9 0 := joinBlocks b6117 b6118
  have b6120 : edgeBlock 9 9461 9 512 := by decide +kernel
  have b6121 : edgeBlock 9 9461 10 0 := joinBlocks b6119 b6120
  have b6122 : passed 10 9461 := fromEdges (by decide +kernel) b6121
  have b6123 : edgeBlock 10 1019 0 3 := fromChild (p := 9461) (by decide +kernel) b6122
  have b6124 : edgeBlock 10 1019 1 2 := joinBlocks grp190.2.1 b6123
  have b6125 : edgeBlock 10 1019 2 0 := joinBlocks grp190.1 b6124
  have b6126 : edgeBlock 10 1019 1 4 := by decide +kernel
  have b6127 : edgeBlock 9 27361 5 0 := by decide +kernel
  have b6128 : edgeBlock 9 27361 5 32 := by decide +kernel
  have b6129 : edgeBlock 9 27361 6 0 := joinBlocks b6127 b6128
  have b6130 : edgeBlock 9 27361 6 64 := by decide +kernel
  have b6131 : edgeBlock 9 27361 7 0 := joinBlocks b6129 b6130
  have b6132 : edgeBlock 9 27361 7 128 := by decide +kernel
  have b6133 : edgeBlock 9 27361 8 0 := joinBlocks b6131 b6132
  have b6134 : edgeBlock 9 27361 8 256 := by decide +kernel
  have b6135 : edgeBlock 9 27361 9 0 := joinBlocks b6133 b6134
  have b6136 : passed 10 27361 := fromEdges (by decide +kernel) b6135
  have b6137 : edgeBlock 10 1019 0 6 := fromChild (p := 27361) (by decide +kernel) b6136
  have b6138 : edgeBlock 10 1019 0 7 := by decide +kernel
  have b6139 : edgeBlock 10 1019 1 6 := joinBlocks b6137 b6138
  have b6140 : edgeBlock 10 1019 2 4 := joinBlocks b6126 b6139
  have b6141 : edgeBlock 10 1019 3 0 := joinBlocks b6125 b6140
  have b6142 : edgeBlock 10 1019 3 8 := by decide +kernel
  have b6143 : edgeBlock 10 1019 4 0 := joinBlocks b6141 b6142
  exact b6143

set_option maxHeartbeats 0 in
private theorem grp192 : edgeBlock 10 1019 7 0 := by
  have b6144 : edgeBlock 9 58057 2 0 := by decide +kernel
  have b6145 : edgeBlock 9 58057 2 4 := by decide +kernel
  have b6146 : edgeBlock 9 58057 3 0 := joinBlocks b6144 b6145
  have b6147 : edgeBlock 9 58057 3 8 := by decide +kernel
  have b6148 : edgeBlock 9 58057 4 0 := joinBlocks b6146 b6147
  have b6149 : edgeBlock 9 58057 4 16 := by decide +kernel
  have b6150 : edgeBlock 9 58057 5 0 := joinBlocks b6148 b6149
  have b6151 : edgeBlock 9 58057 5 32 := by decide +kernel
  have b6152 : edgeBlock 9 58057 6 0 := joinBlocks b6150 b6151
  have b6153 : edgeBlock 9 58057 6 64 := by decide +kernel
  have b6154 : edgeBlock 9 58057 7 0 := joinBlocks b6152 b6153
  have b6155 : edgeBlock 9 58057 7 128 := by decide +kernel
  have b6156 : edgeBlock 9 58057 8 0 := joinBlocks b6154 b6155
  have b6157 : passed 10 58057 := fromEdges (by decide +kernel) b6156
  have b6158 : edgeBlock 10 1019 0 16 := fromChild (p := 58057) (by decide +kernel) b6157
  have b6159 : edgeBlock 10 1019 0 17 := by decide +kernel
  have b6160 : edgeBlock 10 1019 1 16 := joinBlocks b6158 b6159
  have b6161 : edgeBlock 10 1019 1 18 := by decide +kernel
  have b6162 : edgeBlock 10 1019 2 16 := joinBlocks b6160 b6161
  have b6163 : edgeBlock 10 1019 2 20 := by decide +kernel
  have b6164 : edgeBlock 10 1019 3 16 := joinBlocks b6162 b6163
  have b6165 : edgeBlock 10 1019 3 24 := by decide +kernel
  have b6166 : edgeBlock 10 1019 4 16 := joinBlocks b6164 b6165
  have b6167 : edgeBlock 10 1019 5 0 := joinBlocks grp191 b6166
  have b6168 : edgeBlock 10 1019 4 32 := by decide +kernel
  have b6169 : edgeBlock 10 1019 4 48 := by decide +kernel
  have b6170 : edgeBlock 10 1019 5 32 := joinBlocks b6168 b6169
  have b6171 : edgeBlock 10 1019 6 0 := joinBlocks b6167 b6170
  have b6172 : edgeBlock 10 1019 5 64 := by decide +kernel
  have b6173 : edgeBlock 10 1019 5 96 := by decide +kernel
  have b6174 : edgeBlock 10 1019 6 64 := joinBlocks b6172 b6173
  have b6175 : edgeBlock 10 1019 7 0 := joinBlocks b6171 b6174
  exact b6175

set_option maxHeartbeats 0 in
private theorem grp193 : edgeBlock 11 179 2 0 ∧ edgeBlock 11 179 1 4 ∧ edgeBlock 11 179 0 6 ∧ edgeBlock 10 2347 0 0 ∧ edgeBlock 9 23041 9 0 := by
  have b6176 : edgeBlock 10 1019 6 128 := by decide +kernel
  have b6177 : edgeBlock 10 1019 6 192 := by decide +kernel
  have b6178 : edgeBlock 10 1019 7 128 := joinBlocks b6176 b6177
  have b6179 : edgeBlock 10 1019 8 0 := joinBlocks grp192 b6178
  have b6180 : edgeBlock 10 1019 8 256 := by decide +kernel
  have b6181 : edgeBlock 10 1019 9 0 := joinBlocks b6179 b6180
  have b6182 : edgeBlock 10 1019 9 512 := by decide +kernel
  have b6183 : edgeBlock 10 1019 10 0 := joinBlocks b6181 b6182
  have b6184 : edgeBlock 10 1019 9 1024 := by decide +kernel
  have b6185 : edgeBlock 10 1019 9 1536 := by decide +kernel
  have b6186 : edgeBlock 10 1019 10 1024 := joinBlocks b6184 b6185
  have b6187 : edgeBlock 10 1019 11 0 := joinBlocks b6183 b6186
  have b6188 : edgeBlock 10 1019 10 2048 := by decide +kernel
  have b6189 : edgeBlock 10 1019 10 3072 := by decide +kernel
  have b6190 : edgeBlock 10 1019 11 2048 := joinBlocks b6188 b6189
  have b6191 : edgeBlock 10 1019 12 0 := joinBlocks b6187 b6190
  have b6192 : passed 11 1019 := fromEdges (by decide +kernel) b6191
  have b6193 : edgeBlock 11 179 0 0 := fromChild (p := 1019) (by decide +kernel) b6192
  have b6194 : edgeBlock 11 179 0 1 := by decide +kernel
  have b6195 : edgeBlock 11 179 1 0 := joinBlocks b6193 b6194
  have b6196 : edgeBlock 11 179 1 2 := by decide +kernel
  have b6197 : edgeBlock 11 179 2 0 := joinBlocks b6195 b6196
  have b6198 : edgeBlock 11 179 1 4 := by decide +kernel
  have b6199 : edgeBlock 11 179 0 6 := by decide +kernel
  have b6200 : edgeBlock 10 2347 0 0 := by decide +kernel
  have b6201 : edgeBlock 9 23041 6 0 := by decide +kernel
  have b6202 : edgeBlock 9 23041 6 64 := by decide +kernel
  have b6203 : edgeBlock 9 23041 7 0 := joinBlocks b6201 b6202
  have b6204 : edgeBlock 9 23041 7 128 := by decide +kernel
  have b6205 : edgeBlock 9 23041 8 0 := joinBlocks b6203 b6204
  have b6206 : edgeBlock 9 23041 8 256 := by decide +kernel
  have b6207 : edgeBlock 9 23041 9 0 := joinBlocks b6205 b6206
  exact ⟨b6197, b6198, b6199, b6200, b6207⟩

set_option maxHeartbeats 0 in
private theorem grp194 : edgeBlock 11 179 3 0 ∧ edgeBlock 11 179 1 8 ∧ edgeBlock 10 7121 6 0 := by
  have b6208 : passed 10 23041 := fromEdges (by decide +kernel) grp193.2.2.2.2
  have b6209 : edgeBlock 10 2347 0 1 := fromChild (p := 23041) (by decide +kernel) b6208
  have b6210 : edgeBlock 10 2347 1 0 := joinBlocks grp193.2.2.2.1 b6209
  have b6211 : edgeBlock 10 2347 1 2 := by decide +kernel
  have b6212 : edgeBlock 10 2347 2 0 := joinBlocks b6210 b6211
  have b6213 : edgeBlock 10 2347 2 4 := by decide +kernel
  have b6214 : edgeBlock 10 2347 3 0 := joinBlocks b6212 b6213
  have b6215 : edgeBlock 10 2347 1 8 := by decide +kernel
  have b6216 : edgeBlock 10 2347 1 10 := by decide +kernel
  have b6217 : edgeBlock 10 2347 2 8 := joinBlocks b6215 b6216
  have b6218 : edgeBlock 10 2347 2 12 := by decide +kernel
  have b6219 : edgeBlock 10 2347 3 8 := joinBlocks b6217 b6218
  have b6220 : edgeBlock 10 2347 4 0 := joinBlocks b6214 b6219
  have b6221 : edgeBlock 10 2347 4 16 := by decide +kernel
  have b6222 : edgeBlock 10 2347 5 0 := joinBlocks b6220 b6221
  have b6223 : edgeBlock 10 2347 5 32 := by decide +kernel
  have b6224 : edgeBlock 10 2347 6 0 := joinBlocks b6222 b6223
  have b6225 : edgeBlock 10 2347 6 64 := by decide +kernel
  have b6226 : edgeBlock 10 2347 7 0 := joinBlocks b6224 b6225
  have b6227 : edgeBlock 10 2347 7 128 := by decide +kernel
  have b6228 : edgeBlock 10 2347 8 0 := joinBlocks b6226 b6227
  have b6229 : edgeBlock 10 2347 8 256 := by decide +kernel
  have b6230 : edgeBlock 10 2347 9 0 := joinBlocks b6228 b6229
  have b6231 : edgeBlock 10 2347 9 512 := by decide +kernel
  have b6232 : edgeBlock 10 2347 10 0 := joinBlocks b6230 b6231
  have b6233 : passed 11 2347 := fromEdges (by decide +kernel) b6232
  have b6234 : edgeBlock 11 179 0 7 := fromChild (p := 2347) (by decide +kernel) b6233
  have b6235 : edgeBlock 11 179 1 6 := joinBlocks grp193.2.2.1 b6234
  have b6236 : edgeBlock 11 179 2 4 := joinBlocks grp193.2.1 b6235
  have b6237 : edgeBlock 11 179 3 0 := joinBlocks grp193.1 b6236
  have b6238 : edgeBlock 11 179 1 8 := by decide +kernel
  have b6239 : edgeBlock 10 7121 6 0 := by decide +kernel
  exact ⟨b6237, b6238, b6239⟩

set_option maxHeartbeats 0 in
private theorem grp195 : edgeBlock 11 179 2 8 ∧ edgeBlock 11 179 1 12 ∧ edgeBlock 11 179 0 14 ∧ edgeBlock 9 31139 4 0 := by
  have b6240 : edgeBlock 10 7121 6 64 := by decide +kernel
  have b6241 : edgeBlock 10 7121 7 0 := joinBlocks grp194.2.2 b6240
  have b6242 : edgeBlock 10 7121 7 128 := by decide +kernel
  have b6243 : edgeBlock 10 7121 8 0 := joinBlocks b6241 b6242
  have b6244 : edgeBlock 10 7121 8 256 := by decide +kernel
  have b6245 : edgeBlock 10 7121 9 0 := joinBlocks b6243 b6244
  have b6246 : passed 11 7121 := fromEdges (by decide +kernel) b6245
  have b6247 : edgeBlock 11 179 0 10 := fromChild (p := 7121) (by decide +kernel) b6246
  have b6248 : edgeBlock 11 179 0 11 := by decide +kernel
  have b6249 : edgeBlock 11 179 1 10 := joinBlocks b6247 b6248
  have b6250 : edgeBlock 11 179 2 8 := joinBlocks grp194.2.1 b6249
  have b6251 : edgeBlock 11 179 0 12 := by decide +kernel
  have b6252 : edgeBlock 10 5813 4 0 := by decide +kernel
  have b6253 : edgeBlock 10 5813 4 16 := by decide +kernel
  have b6254 : edgeBlock 10 5813 5 0 := joinBlocks b6252 b6253
  have b6255 : edgeBlock 10 5813 5 32 := by decide +kernel
  have b6256 : edgeBlock 10 5813 6 0 := joinBlocks b6254 b6255
  have b6257 : edgeBlock 10 5813 6 64 := by decide +kernel
  have b6258 : edgeBlock 10 5813 7 0 := joinBlocks b6256 b6257
  have b6259 : edgeBlock 10 5813 7 128 := by decide +kernel
  have b6260 : edgeBlock 10 5813 8 0 := joinBlocks b6258 b6259
  have b6261 : edgeBlock 10 5813 8 256 := by decide +kernel
  have b6262 : edgeBlock 10 5813 9 0 := joinBlocks b6260 b6261
  have b6263 : passed 11 5813 := fromEdges (by decide +kernel) b6262
  have b6264 : edgeBlock 11 179 0 13 := fromChild (p := 5813) (by decide +kernel) b6263
  have b6265 : edgeBlock 11 179 1 12 := joinBlocks b6251 b6264
  have b6266 : edgeBlock 11 179 0 14 := by decide +kernel
  have b6267 : edgeBlock 9 31139 2 0 := by decide +kernel
  have b6268 : edgeBlock 9 31139 2 4 := by decide +kernel
  have b6269 : edgeBlock 9 31139 3 0 := joinBlocks b6267 b6268
  have b6270 : edgeBlock 9 31139 3 8 := by decide +kernel
  have b6271 : edgeBlock 9 31139 4 0 := joinBlocks b6269 b6270
  exact ⟨b6250, b6265, b6266, b6271⟩

set_option maxHeartbeats 0 in
private theorem grp196 : edgeBlock 11 179 0 15 := by
  have b6272 : edgeBlock 9 31139 4 16 := by decide +kernel
  have b6273 : edgeBlock 9 31139 5 0 := joinBlocks grp195.2.2.2 b6272
  have b6274 : edgeBlock 9 31139 5 32 := by decide +kernel
  have b6275 : edgeBlock 9 31139 6 0 := joinBlocks b6273 b6274
  have b6276 : edgeBlock 9 31139 6 64 := by decide +kernel
  have b6277 : edgeBlock 9 31139 7 0 := joinBlocks b6275 b6276
  have b6278 : edgeBlock 9 31139 7 128 := by decide +kernel
  have b6279 : edgeBlock 9 31139 8 0 := joinBlocks b6277 b6278
  have b6280 : edgeBlock 9 31139 8 256 := by decide +kernel
  have b6281 : edgeBlock 9 31139 9 0 := joinBlocks b6279 b6280
  have b6282 : passed 10 31139 := fromEdges (by decide +kernel) b6281
  have b6283 : edgeBlock 10 5059 0 0 := fromChild (p := 31139) (by decide +kernel) b6282
  have b6284 : edgeBlock 10 5059 0 1 := by decide +kernel
  have b6285 : edgeBlock 10 5059 1 0 := joinBlocks b6283 b6284
  have b6286 : edgeBlock 10 5059 1 2 := by decide +kernel
  have b6287 : edgeBlock 10 5059 2 0 := joinBlocks b6285 b6286
  have b6288 : edgeBlock 10 5059 2 4 := by decide +kernel
  have b6289 : edgeBlock 10 5059 3 0 := joinBlocks b6287 b6288
  have b6290 : edgeBlock 10 5059 3 8 := by decide +kernel
  have b6291 : edgeBlock 10 5059 4 0 := joinBlocks b6289 b6290
  have b6292 : edgeBlock 10 5059 4 16 := by decide +kernel
  have b6293 : edgeBlock 10 5059 5 0 := joinBlocks b6291 b6292
  have b6294 : edgeBlock 10 5059 5 32 := by decide +kernel
  have b6295 : edgeBlock 10 5059 6 0 := joinBlocks b6293 b6294
  have b6296 : edgeBlock 10 5059 6 64 := by decide +kernel
  have b6297 : edgeBlock 10 5059 7 0 := joinBlocks b6295 b6296
  have b6298 : edgeBlock 10 5059 7 128 := by decide +kernel
  have b6299 : edgeBlock 10 5059 8 0 := joinBlocks b6297 b6298
  have b6300 : edgeBlock 10 5059 8 256 := by decide +kernel
  have b6301 : edgeBlock 10 5059 9 0 := joinBlocks b6299 b6300
  have b6302 : passed 11 5059 := fromEdges (by decide +kernel) b6301
  have b6303 : edgeBlock 11 179 0 15 := fromChild (p := 5059) (by decide +kernel) b6302
  exact b6303

set_option maxHeartbeats 0 in
private theorem grp197 : edgeBlock 11 179 7 0 ∧ edgeBlock 11 179 6 128 ∧ edgeBlock 11 179 6 192 := by
  have b6304 : edgeBlock 11 179 1 14 := joinBlocks grp195.2.2.1 grp196
  have b6305 : edgeBlock 11 179 2 12 := joinBlocks grp195.2.1 b6304
  have b6306 : edgeBlock 11 179 3 8 := joinBlocks grp195.1 b6305
  have b6307 : edgeBlock 11 179 4 0 := joinBlocks grp194.1 b6306
  have b6308 : edgeBlock 11 179 2 16 := by decide +kernel
  have b6309 : edgeBlock 11 179 1 20 := by decide +kernel
  have b6310 : edgeBlock 11 179 1 22 := by decide +kernel
  have b6311 : edgeBlock 11 179 2 20 := joinBlocks b6309 b6310
  have b6312 : edgeBlock 11 179 3 16 := joinBlocks b6308 b6311
  have b6313 : edgeBlock 11 179 2 24 := by decide +kernel
  have b6314 : edgeBlock 11 179 1 28 := by decide +kernel
  have b6315 : edgeBlock 11 179 0 30 := by decide +kernel
  have b6316 : edgeBlock 11 179 0 31 := by decide +kernel
  have b6317 : edgeBlock 11 179 1 30 := joinBlocks b6315 b6316
  have b6318 : edgeBlock 11 179 2 28 := joinBlocks b6314 b6317
  have b6319 : edgeBlock 11 179 3 24 := joinBlocks b6313 b6318
  have b6320 : edgeBlock 11 179 4 16 := joinBlocks b6312 b6319
  have b6321 : edgeBlock 11 179 5 0 := joinBlocks b6307 b6320
  have b6322 : edgeBlock 11 179 4 32 := by decide +kernel
  have b6323 : edgeBlock 11 179 4 48 := by decide +kernel
  have b6324 : edgeBlock 11 179 5 32 := joinBlocks b6322 b6323
  have b6325 : edgeBlock 11 179 6 0 := joinBlocks b6321 b6324
  have b6326 : edgeBlock 11 179 4 64 := by decide +kernel
  have b6327 : edgeBlock 11 179 4 80 := by decide +kernel
  have b6328 : edgeBlock 11 179 5 64 := joinBlocks b6326 b6327
  have b6329 : edgeBlock 11 179 5 96 := by decide +kernel
  have b6330 : edgeBlock 11 179 6 64 := joinBlocks b6328 b6329
  have b6331 : edgeBlock 11 179 7 0 := joinBlocks b6325 b6330
  have b6332 : edgeBlock 11 179 5 128 := by decide +kernel
  have b6333 : edgeBlock 11 179 5 160 := by decide +kernel
  have b6334 : edgeBlock 11 179 6 128 := joinBlocks b6332 b6333
  have b6335 : edgeBlock 11 179 6 192 := by decide +kernel
  exact ⟨b6331, b6334, b6335⟩

set_option maxHeartbeats 0 in
private theorem grp198 : edgeBlock 12 41 2 0 ∧ edgeBlock 11 673 7 0 ∧ edgeBlock 11 673 7 128 := by
  have b6336 : edgeBlock 11 179 7 128 := joinBlocks grp197.2.1 grp197.2.2
  have b6337 : edgeBlock 11 179 8 0 := joinBlocks grp197.1 b6336
  have b6338 : edgeBlock 11 179 7 256 := by decide +kernel
  have b6339 : edgeBlock 11 179 7 384 := by decide +kernel
  have b6340 : edgeBlock 11 179 8 256 := joinBlocks b6338 b6339
  have b6341 : edgeBlock 11 179 9 0 := joinBlocks b6337 b6340
  have b6342 : edgeBlock 11 179 9 512 := by decide +kernel
  have b6343 : edgeBlock 11 179 10 0 := joinBlocks b6341 b6342
  have b6344 : edgeBlock 11 179 9 1024 := by decide +kernel
  have b6345 : edgeBlock 11 179 9 1536 := by decide +kernel
  have b6346 : edgeBlock 11 179 10 1024 := joinBlocks b6344 b6345
  have b6347 : edgeBlock 11 179 11 0 := joinBlocks b6343 b6346
  have b6348 : edgeBlock 11 179 10 2048 := by decide +kernel
  have b6349 : edgeBlock 11 179 10 3072 := by decide +kernel
  have b6350 : edgeBlock 11 179 11 2048 := joinBlocks b6348 b6349
  have b6351 : edgeBlock 11 179 12 0 := joinBlocks b6347 b6350
  have b6352 : passed 12 179 := fromEdges (by decide +kernel) b6351
  have b6353 : edgeBlock 12 41 0 0 := fromChild (p := 179) (by decide +kernel) b6352
  have b6354 : edgeBlock 12 41 0 1 := by decide +kernel
  have b6355 : edgeBlock 12 41 1 0 := joinBlocks b6353 b6354
  have b6356 : edgeBlock 12 41 1 2 := by decide +kernel
  have b6357 : edgeBlock 12 41 2 0 := joinBlocks b6355 b6356
  have b6358 : edgeBlock 11 673 3 0 := by decide +kernel
  have b6359 : edgeBlock 11 673 3 8 := by decide +kernel
  have b6360 : edgeBlock 11 673 4 0 := joinBlocks b6358 b6359
  have b6361 : edgeBlock 11 673 4 16 := by decide +kernel
  have b6362 : edgeBlock 11 673 5 0 := joinBlocks b6360 b6361
  have b6363 : edgeBlock 11 673 5 32 := by decide +kernel
  have b6364 : edgeBlock 11 673 6 0 := joinBlocks b6362 b6363
  have b6365 : edgeBlock 11 673 6 64 := by decide +kernel
  have b6366 : edgeBlock 11 673 7 0 := joinBlocks b6364 b6365
  have b6367 : edgeBlock 11 673 7 128 := by decide +kernel
  exact ⟨b6357, b6366, b6367⟩

set_option maxHeartbeats 0 in
private theorem grp199 : edgeBlock 12 41 3 0 ∧ edgeBlock 12 41 2 8 ∧ edgeBlock 12 41 1 12 ∧ edgeBlock 12 41 0 14 ∧ edgeBlock 11 1741 7 0 := by
  have b6368 : edgeBlock 11 673 8 0 := joinBlocks grp198.2.1 grp198.2.2
  have b6369 : edgeBlock 11 673 8 256 := by decide +kernel
  have b6370 : edgeBlock 11 673 9 0 := joinBlocks b6368 b6369
  have b6371 : edgeBlock 11 673 9 512 := by decide +kernel
  have b6372 : edgeBlock 11 673 10 0 := joinBlocks b6370 b6371
  have b6373 : passed 12 673 := fromEdges (by decide +kernel) b6372
  have b6374 : edgeBlock 12 41 0 4 := fromChild (p := 673) (by decide +kernel) b6373
  have b6375 : edgeBlock 12 41 0 5 := by decide +kernel
  have b6376 : edgeBlock 12 41 1 4 := joinBlocks b6374 b6375
  have b6377 : edgeBlock 12 41 1 6 := by decide +kernel
  have b6378 : edgeBlock 12 41 2 4 := joinBlocks b6376 b6377
  have b6379 : edgeBlock 12 41 3 0 := joinBlocks grp198.1 b6378
  have b6380 : edgeBlock 12 41 0 8 := by decide +kernel
  have b6381 : edgeBlock 12 41 0 9 := fromChild (p := 983) (by decide +kernel) grp103.1
  have b6382 : edgeBlock 12 41 1 8 := joinBlocks b6380 b6381
  have b6383 : edgeBlock 12 41 1 10 := by decide +kernel
  have b6384 : edgeBlock 12 41 2 8 := joinBlocks b6382 b6383
  have b6385 : edgeBlock 12 41 0 12 := fromChild (p := 1321) (by decide +kernel) grp141.1
  have b6386 : edgeBlock 12 41 0 13 := fromChild (p := 1913) (by decide +kernel) grp147.2.2.2.1
  have b6387 : edgeBlock 12 41 1 12 := joinBlocks b6385 b6386
  have b6388 : edgeBlock 12 41 0 14 := by decide +kernel
  have b6389 : edgeBlock 11 1741 2 0 := by decide +kernel
  have b6390 : edgeBlock 11 1741 2 4 := by decide +kernel
  have b6391 : edgeBlock 11 1741 3 0 := joinBlocks b6389 b6390
  have b6392 : edgeBlock 11 1741 3 8 := by decide +kernel
  have b6393 : edgeBlock 11 1741 4 0 := joinBlocks b6391 b6392
  have b6394 : edgeBlock 11 1741 4 16 := by decide +kernel
  have b6395 : edgeBlock 11 1741 5 0 := joinBlocks b6393 b6394
  have b6396 : edgeBlock 11 1741 5 32 := by decide +kernel
  have b6397 : edgeBlock 11 1741 6 0 := joinBlocks b6395 b6396
  have b6398 : edgeBlock 11 1741 6 64 := by decide +kernel
  have b6399 : edgeBlock 11 1741 7 0 := joinBlocks b6397 b6398
  exact ⟨b6379, b6384, b6387, b6388, b6399⟩

set_option maxHeartbeats 0 in
private theorem grp200 : passed 12 2617 ∧ edgeBlock 12 41 5 0 ∧ edgeBlock 12 41 1 32 ∧ edgeBlock 11 2269 6 0 := by
  have b6400 : edgeBlock 11 1741 7 128 := by decide +kernel
  have b6401 : edgeBlock 11 1741 8 0 := joinBlocks grp199.2.2.2.2 b6400
  have b6402 : edgeBlock 11 1741 8 256 := by decide +kernel
  have b6403 : edgeBlock 11 1741 9 0 := joinBlocks b6401 b6402
  have b6404 : passed 12 1741 := fromEdges (by decide +kernel) b6403
  have b6405 : edgeBlock 12 41 0 15 := fromChild (p := 1741) (by decide +kernel) b6404
  have b6406 : edgeBlock 12 41 1 14 := joinBlocks grp199.2.2.2.1 b6405
  have b6407 : edgeBlock 12 41 2 12 := joinBlocks grp199.2.2.1 b6406
  have b6408 : edgeBlock 12 41 3 8 := joinBlocks grp199.2.1 b6407
  have b6409 : edgeBlock 12 41 4 0 := joinBlocks grp199.1 b6408
  have b6410 : edgeBlock 12 41 3 16 := by decide +kernel
  have b6411 : edgeBlock 12 41 2 24 := by decide +kernel
  have b6412 : edgeBlock 11 2617 4 0 := by decide +kernel
  have b6413 : edgeBlock 11 2617 4 16 := by decide +kernel
  have b6414 : edgeBlock 11 2617 5 0 := joinBlocks b6412 b6413
  have b6415 : edgeBlock 11 2617 5 32 := by decide +kernel
  have b6416 : edgeBlock 11 2617 6 0 := joinBlocks b6414 b6415
  have b6417 : edgeBlock 11 2617 6 64 := by decide +kernel
  have b6418 : edgeBlock 11 2617 7 0 := joinBlocks b6416 b6417
  have b6419 : edgeBlock 11 2617 7 128 := by decide +kernel
  have b6420 : edgeBlock 11 2617 8 0 := joinBlocks b6418 b6419
  have b6421 : passed 12 2617 := fromEdges (by decide +kernel) b6420
  have b6422 : edgeBlock 12 41 0 28 := fromChild (p := 2617) (by decide +kernel) b6421
  have b6423 : edgeBlock 12 41 0 29 := by decide +kernel
  have b6424 : edgeBlock 12 41 1 28 := joinBlocks b6422 b6423
  have b6425 : edgeBlock 12 41 1 30 := by decide +kernel
  have b6426 : edgeBlock 12 41 2 28 := joinBlocks b6424 b6425
  have b6427 : edgeBlock 12 41 3 24 := joinBlocks b6411 b6426
  have b6428 : edgeBlock 12 41 4 16 := joinBlocks b6410 b6427
  have b6429 : edgeBlock 12 41 5 0 := joinBlocks b6409 b6428
  have b6430 : edgeBlock 12 41 1 32 := by decide +kernel
  have b6431 : edgeBlock 11 2269 6 0 := by decide +kernel
  exact ⟨b6421, b6429, b6430, b6431⟩

set_option maxHeartbeats 0 in
private theorem grp201 : passed 12 2269 ∧ edgeBlock 12 41 7 0 ∧ edgeBlock 12 41 5 128 ∧ edgeBlock 12 41 5 160 := by
  have b6432 : edgeBlock 11 2269 6 64 := by decide +kernel
  have b6433 : edgeBlock 11 2269 7 0 := joinBlocks grp200.2.2.2 b6432
  have b6434 : edgeBlock 11 2269 7 128 := by decide +kernel
  have b6435 : edgeBlock 11 2269 8 0 := joinBlocks b6433 b6434
  have b6436 : passed 12 2269 := fromEdges (by decide +kernel) b6435
  have b6437 : edgeBlock 12 41 0 34 := fromChild (p := 2269) (by decide +kernel) b6436
  have b6438 : edgeBlock 12 41 0 35 := by decide +kernel
  have b6439 : edgeBlock 12 41 1 34 := joinBlocks b6437 b6438
  have b6440 : edgeBlock 12 41 2 32 := joinBlocks grp200.2.2.1 b6439
  have b6441 : edgeBlock 12 41 2 36 := by decide +kernel
  have b6442 : edgeBlock 12 41 3 32 := joinBlocks b6440 b6441
  have b6443 : edgeBlock 12 41 1 40 := by decide +kernel
  have b6444 : edgeBlock 12 41 1 42 := by decide +kernel
  have b6445 : edgeBlock 12 41 2 40 := joinBlocks b6443 b6444
  have b6446 : edgeBlock 12 41 2 44 := by decide +kernel
  have b6447 : edgeBlock 12 41 3 40 := joinBlocks b6445 b6446
  have b6448 : edgeBlock 12 41 4 32 := joinBlocks b6442 b6447
  have b6449 : edgeBlock 12 41 4 48 := by decide +kernel
  have b6450 : edgeBlock 12 41 5 32 := joinBlocks b6448 b6449
  have b6451 : edgeBlock 12 41 6 0 := joinBlocks grp200.2.1 b6450
  have b6452 : edgeBlock 12 41 2 64 := by decide +kernel
  have b6453 : edgeBlock 12 41 2 68 := by decide +kernel
  have b6454 : edgeBlock 12 41 3 64 := joinBlocks b6452 b6453
  have b6455 : edgeBlock 12 41 3 72 := by decide +kernel
  have b6456 : edgeBlock 12 41 4 64 := joinBlocks b6454 b6455
  have b6457 : edgeBlock 12 41 4 80 := by decide +kernel
  have b6458 : edgeBlock 12 41 5 64 := joinBlocks b6456 b6457
  have b6459 : edgeBlock 12 41 5 96 := by decide +kernel
  have b6460 : edgeBlock 12 41 6 64 := joinBlocks b6458 b6459
  have b6461 : edgeBlock 12 41 7 0 := joinBlocks b6451 b6460
  have b6462 : edgeBlock 12 41 5 128 := by decide +kernel
  have b6463 : edgeBlock 12 41 5 160 := by decide +kernel
  exact ⟨b6436, b6461, b6462, b6463⟩

set_option maxHeartbeats 0 in
private theorem grp202 : seedBlock 2 8 ∧ edgeBlock 12 43 1 0 ∧ edgeBlock 12 43 0 2 ∧ edgeBlock 11 311 2 0 ∧ edgeBlock 10 3391 6 0 := by
  have b6464 : edgeBlock 12 41 6 128 := joinBlocks grp201.2.2.1 grp201.2.2.2
  have b6465 : edgeBlock 12 41 6 192 := by decide +kernel
  have b6466 : edgeBlock 12 41 7 128 := joinBlocks b6464 b6465
  have b6467 : edgeBlock 12 41 8 0 := joinBlocks grp201.2.1 b6466
  have b6468 : edgeBlock 12 41 7 256 := by decide +kernel
  have b6469 : edgeBlock 12 41 7 384 := by decide +kernel
  have b6470 : edgeBlock 12 41 8 256 := joinBlocks b6468 b6469
  have b6471 : edgeBlock 12 41 9 0 := joinBlocks b6467 b6470
  have b6472 : edgeBlock 12 41 8 512 := by decide +kernel
  have b6473 : edgeBlock 12 41 8 768 := by decide +kernel
  have b6474 : edgeBlock 12 41 9 512 := joinBlocks b6472 b6473
  have b6475 : edgeBlock 12 41 10 0 := joinBlocks b6471 b6474
  have b6476 : edgeBlock 12 41 9 1024 := by decide +kernel
  have b6477 : edgeBlock 12 41 9 1536 := by decide +kernel
  have b6478 : edgeBlock 12 41 10 1024 := joinBlocks b6476 b6477
  have b6479 : edgeBlock 12 41 11 0 := joinBlocks b6475 b6478
  have b6480 : edgeBlock 12 41 9 2048 := by decide +kernel
  have b6481 : edgeBlock 12 41 9 2560 := by decide +kernel
  have b6482 : edgeBlock 12 41 10 2048 := joinBlocks b6480 b6481
  have b6483 : edgeBlock 12 41 10 3072 := by decide +kernel
  have b6484 : edgeBlock 12 41 11 2048 := joinBlocks b6482 b6483
  have b6485 : edgeBlock 12 41 12 0 := joinBlocks b6479 b6484
  have b6486 : passed 13 41 := fromEdges (by decide +kernel) b6485
  have b6487 : seedBlock 0 11 := seedFromChild b6486
  have b6488 : seedBlock 1 10 := joinBlocks grp183.2.1 b6487
  have b6489 : seedBlock 2 8 := joinBlocks grp183.1 b6488
  have b6490 : edgeBlock 12 43 1 0 := by decide +kernel
  have b6491 : edgeBlock 12 43 0 2 := by decide +kernel
  have b6492 : edgeBlock 11 311 2 0 := by decide +kernel
  have b6493 : edgeBlock 10 3391 5 0 := by decide +kernel
  have b6494 : edgeBlock 10 3391 5 32 := by decide +kernel
  have b6495 : edgeBlock 10 3391 6 0 := joinBlocks b6493 b6494
  exact ⟨b6489, b6490, b6491, b6492, b6495⟩

set_option maxHeartbeats 0 in
private theorem grp203 : edgeBlock 11 311 3 0 ∧ edgeBlock 11 311 0 8 := by
  have b6496 : edgeBlock 10 3391 6 64 := by decide +kernel
  have b6497 : edgeBlock 10 3391 7 0 := joinBlocks grp202.2.2.2.2 b6496
  have b6498 : edgeBlock 10 3391 7 128 := by decide +kernel
  have b6499 : edgeBlock 10 3391 8 0 := joinBlocks b6497 b6498
  have b6500 : edgeBlock 10 3391 8 256 := by decide +kernel
  have b6501 : edgeBlock 10 3391 9 0 := joinBlocks b6499 b6500
  have b6502 : edgeBlock 10 3391 9 512 := by decide +kernel
  have b6503 : edgeBlock 10 3391 10 0 := joinBlocks b6501 b6502
  have b6504 : passed 11 3391 := fromEdges (by decide +kernel) b6503
  have b6505 : edgeBlock 11 311 0 4 := fromChild (p := 3391) (by decide +kernel) b6504
  have b6506 : edgeBlock 11 311 0 5 := by decide +kernel
  have b6507 : edgeBlock 11 311 1 4 := joinBlocks b6505 b6506
  have b6508 : edgeBlock 10 7333 3 0 := by decide +kernel
  have b6509 : edgeBlock 10 7333 3 8 := by decide +kernel
  have b6510 : edgeBlock 10 7333 4 0 := joinBlocks b6508 b6509
  have b6511 : edgeBlock 10 7333 4 16 := by decide +kernel
  have b6512 : edgeBlock 10 7333 5 0 := joinBlocks b6510 b6511
  have b6513 : edgeBlock 10 7333 5 32 := by decide +kernel
  have b6514 : edgeBlock 10 7333 6 0 := joinBlocks b6512 b6513
  have b6515 : edgeBlock 10 7333 6 64 := by decide +kernel
  have b6516 : edgeBlock 10 7333 7 0 := joinBlocks b6514 b6515
  have b6517 : edgeBlock 10 7333 7 128 := by decide +kernel
  have b6518 : edgeBlock 10 7333 8 0 := joinBlocks b6516 b6517
  have b6519 : edgeBlock 10 7333 8 256 := by decide +kernel
  have b6520 : edgeBlock 10 7333 9 0 := joinBlocks b6518 b6519
  have b6521 : passed 11 7333 := fromEdges (by decide +kernel) b6520
  have b6522 : edgeBlock 11 311 0 6 := fromChild (p := 7333) (by decide +kernel) b6521
  have b6523 : edgeBlock 11 311 0 7 := by decide +kernel
  have b6524 : edgeBlock 11 311 1 6 := joinBlocks b6522 b6523
  have b6525 : edgeBlock 11 311 2 4 := joinBlocks b6507 b6524
  have b6526 : edgeBlock 11 311 3 0 := joinBlocks grp202.2.2.2.1 b6525
  have b6527 : edgeBlock 11 311 0 8 := by decide +kernel
  exact ⟨b6526, b6527⟩

set_option maxHeartbeats 0 in
private theorem grp204 : edgeBlock 11 311 4 0 ∧ edgeBlock 11 311 4 16 := by
  have b6528 : edgeBlock 10 4603 5 0 := by decide +kernel
  have b6529 : edgeBlock 10 4603 5 32 := by decide +kernel
  have b6530 : edgeBlock 10 4603 6 0 := joinBlocks b6528 b6529
  have b6531 : edgeBlock 10 4603 6 64 := by decide +kernel
  have b6532 : edgeBlock 10 4603 7 0 := joinBlocks b6530 b6531
  have b6533 : edgeBlock 10 4603 7 128 := by decide +kernel
  have b6534 : edgeBlock 10 4603 8 0 := joinBlocks b6532 b6533
  have b6535 : edgeBlock 10 4603 8 256 := by decide +kernel
  have b6536 : edgeBlock 10 4603 9 0 := joinBlocks b6534 b6535
  have b6537 : passed 11 4603 := fromEdges (by decide +kernel) b6536
  have b6538 : edgeBlock 11 311 0 9 := fromChild (p := 4603) (by decide +kernel) b6537
  have b6539 : edgeBlock 11 311 1 8 := joinBlocks grp203.2 b6538
  have b6540 : edgeBlock 11 311 1 10 := by decide +kernel
  have b6541 : edgeBlock 11 311 2 8 := joinBlocks b6539 b6540
  have b6542 : edgeBlock 11 311 2 12 := by decide +kernel
  have b6543 : edgeBlock 11 311 3 8 := joinBlocks b6541 b6542
  have b6544 : edgeBlock 11 311 4 0 := joinBlocks grp203.1 b6543
  have b6545 : edgeBlock 11 311 1 16 := by decide +kernel
  have b6546 : edgeBlock 11 311 0 18 := by decide +kernel
  have b6547 : edgeBlock 10 12043 6 0 := by decide +kernel
  have b6548 : edgeBlock 10 12043 6 64 := by decide +kernel
  have b6549 : edgeBlock 10 12043 7 0 := joinBlocks b6547 b6548
  have b6550 : edgeBlock 10 12043 7 128 := by decide +kernel
  have b6551 : edgeBlock 10 12043 8 0 := joinBlocks b6549 b6550
  have b6552 : passed 11 12043 := fromEdges (by decide +kernel) b6551
  have b6553 : edgeBlock 11 311 0 19 := fromChild (p := 12043) (by decide +kernel) b6552
  have b6554 : edgeBlock 11 311 1 18 := joinBlocks b6546 b6553
  have b6555 : edgeBlock 11 311 2 16 := joinBlocks b6545 b6554
  have b6556 : edgeBlock 11 311 2 20 := by decide +kernel
  have b6557 : edgeBlock 11 311 3 16 := joinBlocks b6555 b6556
  have b6558 : edgeBlock 11 311 3 24 := by decide +kernel
  have b6559 : edgeBlock 11 311 4 16 := joinBlocks b6557 b6558
  exact ⟨b6544, b6559⟩

set_option maxHeartbeats 0 in
private theorem grp205 : edgeBlock 12 43 2 0 ∧ edgeBlock 11 977 10 0 := by
  have b6560 : edgeBlock 11 311 5 0 := joinBlocks grp204.1 grp204.2
  have b6561 : edgeBlock 11 311 4 32 := by decide +kernel
  have b6562 : edgeBlock 11 311 4 48 := by decide +kernel
  have b6563 : edgeBlock 11 311 5 32 := joinBlocks b6561 b6562
  have b6564 : edgeBlock 11 311 6 0 := joinBlocks b6560 b6563
  have b6565 : edgeBlock 11 311 5 64 := by decide +kernel
  have b6566 : edgeBlock 11 311 5 96 := by decide +kernel
  have b6567 : edgeBlock 11 311 6 64 := joinBlocks b6565 b6566
  have b6568 : edgeBlock 11 311 7 0 := joinBlocks b6564 b6567
  have b6569 : edgeBlock 11 311 7 128 := by decide +kernel
  have b6570 : edgeBlock 11 311 8 0 := joinBlocks b6568 b6569
  have b6571 : edgeBlock 11 311 8 256 := by decide +kernel
  have b6572 : edgeBlock 11 311 9 0 := joinBlocks b6570 b6571
  have b6573 : edgeBlock 11 311 9 512 := by decide +kernel
  have b6574 : edgeBlock 11 311 10 0 := joinBlocks b6572 b6573
  have b6575 : edgeBlock 11 311 10 1024 := by decide +kernel
  have b6576 : edgeBlock 11 311 11 0 := joinBlocks b6574 b6575
  have b6577 : passed 12 311 := fromEdges (by decide +kernel) b6576
  have b6578 : edgeBlock 12 43 0 3 := fromChild (p := 311) (by decide +kernel) b6577
  have b6579 : edgeBlock 12 43 1 2 := joinBlocks grp202.2.2.1 b6578
  have b6580 : edgeBlock 12 43 2 0 := joinBlocks grp202.2.1 b6579
  have b6581 : edgeBlock 11 977 5 0 := by decide +kernel
  have b6582 : edgeBlock 11 977 5 32 := by decide +kernel
  have b6583 : edgeBlock 11 977 6 0 := joinBlocks b6581 b6582
  have b6584 : edgeBlock 11 977 6 64 := by decide +kernel
  have b6585 : edgeBlock 11 977 7 0 := joinBlocks b6583 b6584
  have b6586 : edgeBlock 11 977 7 128 := by decide +kernel
  have b6587 : edgeBlock 11 977 8 0 := joinBlocks b6585 b6586
  have b6588 : edgeBlock 11 977 8 256 := by decide +kernel
  have b6589 : edgeBlock 11 977 9 0 := joinBlocks b6587 b6588
  have b6590 : edgeBlock 11 977 9 512 := by decide +kernel
  have b6591 : edgeBlock 11 977 10 0 := joinBlocks b6589 b6590
  exact ⟨b6580, b6591⟩

set_option maxHeartbeats 0 in
private theorem grp206 : edgeBlock 12 43 1 4 ∧ passed 12 877 := by
  have b6592 : passed 12 977 := fromEdges (by decide +kernel) grp205.2
  have b6593 : edgeBlock 12 43 0 4 := fromChild (p := 977) (by decide +kernel) b6592
  have b6594 : edgeBlock 12 43 0 5 := by decide +kernel
  have b6595 : edgeBlock 12 43 1 4 := joinBlocks b6593 b6594
  have b6596 : edgeBlock 10 4241 7 0 := by decide +kernel
  have b6597 : edgeBlock 10 4241 7 128 := by decide +kernel
  have b6598 : edgeBlock 10 4241 8 0 := joinBlocks b6596 b6597
  have b6599 : edgeBlock 10 4241 8 256 := by decide +kernel
  have b6600 : edgeBlock 10 4241 9 0 := joinBlocks b6598 b6599
  have b6601 : passed 11 4241 := fromEdges (by decide +kernel) b6600
  have b6602 : edgeBlock 11 877 0 0 := fromChild (p := 4241) (by decide +kernel) b6601
  have b6603 : edgeBlock 11 877 0 1 := by decide +kernel
  have b6604 : edgeBlock 11 877 1 0 := joinBlocks b6602 b6603
  have b6605 : edgeBlock 11 877 1 2 := by decide +kernel
  have b6606 : edgeBlock 11 877 2 0 := joinBlocks b6604 b6605
  have b6607 : edgeBlock 11 877 2 4 := by decide +kernel
  have b6608 : edgeBlock 11 877 3 0 := joinBlocks b6606 b6607
  have b6609 : edgeBlock 11 877 3 8 := by decide +kernel
  have b6610 : edgeBlock 11 877 4 0 := joinBlocks b6608 b6609
  have b6611 : edgeBlock 11 877 4 16 := by decide +kernel
  have b6612 : edgeBlock 11 877 5 0 := joinBlocks b6610 b6611
  have b6613 : edgeBlock 11 877 5 32 := by decide +kernel
  have b6614 : edgeBlock 11 877 6 0 := joinBlocks b6612 b6613
  have b6615 : edgeBlock 11 877 6 64 := by decide +kernel
  have b6616 : edgeBlock 11 877 7 0 := joinBlocks b6614 b6615
  have b6617 : edgeBlock 11 877 7 128 := by decide +kernel
  have b6618 : edgeBlock 11 877 8 0 := joinBlocks b6616 b6617
  have b6619 : edgeBlock 11 877 8 256 := by decide +kernel
  have b6620 : edgeBlock 11 877 9 0 := joinBlocks b6618 b6619
  have b6621 : edgeBlock 11 877 9 512 := by decide +kernel
  have b6622 : edgeBlock 11 877 10 0 := joinBlocks b6620 b6621
  have b6623 : passed 12 877 := fromEdges (by decide +kernel) b6622
  exact ⟨b6595, b6623⟩

set_option maxHeartbeats 0 in
private theorem grp207 : edgeBlock 12 43 5 0 ∧ edgeBlock 12 43 3 32 ∧ edgeBlock 12 43 1 40 ∧ edgeBlock 12 43 0 42 ∧ passed 12 2351 := by
  have b6624 : edgeBlock 12 43 0 6 := fromChild (p := 877) (by decide +kernel) grp206.2
  have b6625 : edgeBlock 12 43 0 7 := fromChild (p := 563) (by decide +kernel) grp46.1
  have b6626 : edgeBlock 12 43 1 6 := joinBlocks b6624 b6625
  have b6627 : edgeBlock 12 43 2 4 := joinBlocks grp206.1 b6626
  have b6628 : edgeBlock 12 43 3 0 := joinBlocks grp205.1 b6627
  have b6629 : edgeBlock 12 43 0 8 := by decide +kernel
  have b6630 : edgeBlock 12 43 0 9 := fromChild (p := 751) (by decide +kernel) grp104.1
  have b6631 : edgeBlock 12 43 1 8 := joinBlocks b6629 b6630
  have b6632 : edgeBlock 12 43 1 10 := by decide +kernel
  have b6633 : edgeBlock 12 43 2 8 := joinBlocks b6631 b6632
  have b6634 : edgeBlock 12 43 0 12 := by decide +kernel
  have b6635 : edgeBlock 12 43 0 13 := fromChild (p := 1381) (by decide +kernel) grp148.1
  have b6636 : edgeBlock 12 43 1 12 := joinBlocks b6634 b6635
  have b6637 : edgeBlock 12 43 1 14 := by decide +kernel
  have b6638 : edgeBlock 12 43 2 12 := joinBlocks b6636 b6637
  have b6639 : edgeBlock 12 43 3 8 := joinBlocks b6633 b6638
  have b6640 : edgeBlock 12 43 4 0 := joinBlocks b6628 b6639
  have b6641 : edgeBlock 12 43 4 16 := by decide +kernel
  have b6642 : edgeBlock 12 43 5 0 := joinBlocks b6640 b6641
  have b6643 : edgeBlock 12 43 3 32 := by decide +kernel
  have b6644 : edgeBlock 12 43 1 40 := by decide +kernel
  have b6645 : edgeBlock 12 43 0 42 := by decide +kernel
  have b6646 : edgeBlock 11 2351 4 0 := by decide +kernel
  have b6647 : edgeBlock 11 2351 4 16 := by decide +kernel
  have b6648 : edgeBlock 11 2351 5 0 := joinBlocks b6646 b6647
  have b6649 : edgeBlock 11 2351 5 32 := by decide +kernel
  have b6650 : edgeBlock 11 2351 6 0 := joinBlocks b6648 b6649
  have b6651 : edgeBlock 11 2351 6 64 := by decide +kernel
  have b6652 : edgeBlock 11 2351 7 0 := joinBlocks b6650 b6651
  have b6653 : edgeBlock 11 2351 7 128 := by decide +kernel
  have b6654 : edgeBlock 11 2351 8 0 := joinBlocks b6652 b6653
  have b6655 : passed 12 2351 := fromEdges (by decide +kernel) b6654
  exact ⟨b6642, b6643, b6644, b6645, b6655⟩

set_option maxHeartbeats 0 in
private theorem grp208 : edgeBlock 12 43 8 0 ∧ edgeBlock 12 43 8 256 := by
  have b6656 : edgeBlock 12 43 0 43 := fromChild (p := 2351) (by decide +kernel) grp207.2.2.2.2
  have b6657 : edgeBlock 12 43 1 42 := joinBlocks grp207.2.2.2.1 b6656
  have b6658 : edgeBlock 12 43 2 40 := joinBlocks grp207.2.2.1 b6657
  have b6659 : edgeBlock 12 43 2 44 := by decide +kernel
  have b6660 : edgeBlock 12 43 3 40 := joinBlocks b6658 b6659
  have b6661 : edgeBlock 12 43 4 32 := joinBlocks grp207.2.1 b6660
  have b6662 : edgeBlock 12 43 4 48 := by decide +kernel
  have b6663 : edgeBlock 12 43 5 32 := joinBlocks b6661 b6662
  have b6664 : edgeBlock 12 43 6 0 := joinBlocks grp207.1 b6663
  have b6665 : edgeBlock 12 43 4 64 := by decide +kernel
  have b6666 : edgeBlock 12 43 2 80 := by decide +kernel
  have b6667 : edgeBlock 12 43 2 84 := by decide +kernel
  have b6668 : edgeBlock 12 43 3 80 := joinBlocks b6666 b6667
  have b6669 : edgeBlock 12 43 3 88 := by decide +kernel
  have b6670 : edgeBlock 12 43 4 80 := joinBlocks b6668 b6669
  have b6671 : edgeBlock 12 43 5 64 := joinBlocks b6665 b6670
  have b6672 : edgeBlock 12 43 4 96 := by decide +kernel
  have b6673 : edgeBlock 12 43 4 112 := by decide +kernel
  have b6674 : edgeBlock 12 43 5 96 := joinBlocks b6672 b6673
  have b6675 : edgeBlock 12 43 6 64 := joinBlocks b6671 b6674
  have b6676 : edgeBlock 12 43 7 0 := joinBlocks b6664 b6675
  have b6677 : edgeBlock 12 43 5 128 := by decide +kernel
  have b6678 : edgeBlock 12 43 5 160 := by decide +kernel
  have b6679 : edgeBlock 12 43 6 128 := joinBlocks b6677 b6678
  have b6680 : edgeBlock 12 43 6 192 := by decide +kernel
  have b6681 : edgeBlock 12 43 7 128 := joinBlocks b6679 b6680
  have b6682 : edgeBlock 12 43 8 0 := joinBlocks b6676 b6681
  have b6683 : edgeBlock 12 43 6 256 := by decide +kernel
  have b6684 : edgeBlock 12 43 6 320 := by decide +kernel
  have b6685 : edgeBlock 12 43 7 256 := joinBlocks b6683 b6684
  have b6686 : edgeBlock 12 43 7 384 := by decide +kernel
  have b6687 : edgeBlock 12 43 8 256 := joinBlocks b6685 b6686
  exact ⟨b6682, b6687⟩

set_option maxHeartbeats 0 in
private theorem grp209 : seedBlock 1 12 ∧ edgeBlock 12 47 0 0 ∧ edgeBlock 11 293 3 0 ∧ edgeBlock 11 293 2 8 := by
  have b6688 : edgeBlock 12 43 9 0 := joinBlocks grp208.1 grp208.2
  have b6689 : edgeBlock 12 43 8 512 := by decide +kernel
  have b6690 : edgeBlock 12 43 8 768 := by decide +kernel
  have b6691 : edgeBlock 12 43 9 512 := joinBlocks b6689 b6690
  have b6692 : edgeBlock 12 43 10 0 := joinBlocks b6688 b6691
  have b6693 : edgeBlock 12 43 9 1024 := by decide +kernel
  have b6694 : edgeBlock 12 43 9 1536 := by decide +kernel
  have b6695 : edgeBlock 12 43 10 1024 := joinBlocks b6693 b6694
  have b6696 : edgeBlock 12 43 11 0 := joinBlocks b6692 b6695
  have b6697 : edgeBlock 12 43 9 2048 := by decide +kernel
  have b6698 : edgeBlock 12 43 9 2560 := by decide +kernel
  have b6699 : edgeBlock 12 43 10 2048 := joinBlocks b6697 b6698
  have b6700 : edgeBlock 12 43 10 3072 := by decide +kernel
  have b6701 : edgeBlock 12 43 11 2048 := joinBlocks b6699 b6700
  have b6702 : edgeBlock 12 43 12 0 := joinBlocks b6696 b6701
  have b6703 : passed 13 43 := fromEdges (by decide +kernel) b6702
  have b6704 : seedBlock 0 12 := seedFromChild b6703
  have b6705 : seedBlock 0 13 := by decide +kernel
  have b6706 : seedBlock 1 12 := joinBlocks b6704 b6705
  have b6707 : edgeBlock 12 47 0 0 := by decide +kernel
  have b6708 : edgeBlock 11 293 3 0 := by decide +kernel
  have b6709 : edgeBlock 11 293 1 8 := by decide +kernel
  have b6710 : edgeBlock 10 5927 7 0 := by decide +kernel
  have b6711 : edgeBlock 10 5927 7 128 := by decide +kernel
  have b6712 : edgeBlock 10 5927 8 0 := joinBlocks b6710 b6711
  have b6713 : edgeBlock 10 5927 8 256 := by decide +kernel
  have b6714 : edgeBlock 10 5927 9 0 := joinBlocks b6712 b6713
  have b6715 : passed 11 5927 := fromEdges (by decide +kernel) b6714
  have b6716 : edgeBlock 11 293 0 10 := fromChild (p := 5927) (by decide +kernel) b6715
  have b6717 : edgeBlock 11 293 0 11 := by decide +kernel
  have b6718 : edgeBlock 11 293 1 10 := joinBlocks b6716 b6717
  have b6719 : edgeBlock 11 293 2 8 := joinBlocks b6709 b6718
  exact ⟨b6706, b6707, b6708, b6719⟩

set_option maxHeartbeats 0 in
private theorem grp210 : edgeBlock 12 47 1 0 ∧ edgeBlock 12 47 0 2 ∧ edgeBlock 10 2579 1 0 ∧ edgeBlock 10 2579 0 2 ∧ edgeBlock 9 17851 8 0 := by
  have b6720 : edgeBlock 11 293 2 12 := by decide +kernel
  have b6721 : edgeBlock 11 293 3 8 := joinBlocks grp209.2.2.2 b6720
  have b6722 : edgeBlock 11 293 4 0 := joinBlocks grp209.2.2.1 b6721
  have b6723 : edgeBlock 11 293 3 16 := by decide +kernel
  have b6724 : edgeBlock 11 293 3 24 := by decide +kernel
  have b6725 : edgeBlock 11 293 4 16 := joinBlocks b6723 b6724
  have b6726 : edgeBlock 11 293 5 0 := joinBlocks b6722 b6725
  have b6727 : edgeBlock 11 293 4 32 := by decide +kernel
  have b6728 : edgeBlock 11 293 4 48 := by decide +kernel
  have b6729 : edgeBlock 11 293 5 32 := joinBlocks b6727 b6728
  have b6730 : edgeBlock 11 293 6 0 := joinBlocks b6726 b6729
  have b6731 : edgeBlock 11 293 6 64 := by decide +kernel
  have b6732 : edgeBlock 11 293 7 0 := joinBlocks b6730 b6731
  have b6733 : edgeBlock 11 293 7 128 := by decide +kernel
  have b6734 : edgeBlock 11 293 8 0 := joinBlocks b6732 b6733
  have b6735 : edgeBlock 11 293 8 256 := by decide +kernel
  have b6736 : edgeBlock 11 293 9 0 := joinBlocks b6734 b6735
  have b6737 : edgeBlock 11 293 9 512 := by decide +kernel
  have b6738 : edgeBlock 11 293 10 0 := joinBlocks b6736 b6737
  have b6739 : edgeBlock 11 293 10 1024 := by decide +kernel
  have b6740 : edgeBlock 11 293 11 0 := joinBlocks b6738 b6739
  have b6741 : passed 12 293 := fromEdges (by decide +kernel) b6740
  have b6742 : edgeBlock 12 47 0 1 := fromChild (p := 293) (by decide +kernel) b6741
  have b6743 : edgeBlock 12 47 1 0 := joinBlocks grp209.2.1 b6742
  have b6744 : edgeBlock 12 47 0 2 := by decide +kernel
  have b6745 : edgeBlock 10 2579 1 0 := by decide +kernel
  have b6746 : edgeBlock 10 2579 0 2 := by decide +kernel
  have b6747 : edgeBlock 9 17851 6 0 := by decide +kernel
  have b6748 : edgeBlock 9 17851 6 64 := by decide +kernel
  have b6749 : edgeBlock 9 17851 7 0 := joinBlocks b6747 b6748
  have b6750 : edgeBlock 9 17851 7 128 := by decide +kernel
  have b6751 : edgeBlock 9 17851 8 0 := joinBlocks b6749 b6750
  exact ⟨b6743, b6744, b6745, b6746, b6751⟩

set_option maxHeartbeats 0 in
private theorem grp211 : edgeBlock 10 2579 8 0 := by
  have b6752 : edgeBlock 9 17851 8 256 := by decide +kernel
  have b6753 : edgeBlock 9 17851 9 0 := joinBlocks grp210.2.2.2.2 b6752
  have b6754 : passed 10 17851 := fromEdges (by decide +kernel) b6753
  have b6755 : edgeBlock 10 2579 0 3 := fromChild (p := 17851) (by decide +kernel) b6754
  have b6756 : edgeBlock 10 2579 1 2 := joinBlocks grp210.2.2.2.1 b6755
  have b6757 : edgeBlock 10 2579 2 0 := joinBlocks grp210.2.2.1 b6756
  have b6758 : edgeBlock 10 2579 1 4 := by decide +kernel
  have b6759 : edgeBlock 10 2579 0 6 := by decide +kernel
  have b6760 : edgeBlock 9 38653 4 0 := by decide +kernel
  have b6761 : edgeBlock 9 38653 4 16 := by decide +kernel
  have b6762 : edgeBlock 9 38653 5 0 := joinBlocks b6760 b6761
  have b6763 : edgeBlock 9 38653 5 32 := by decide +kernel
  have b6764 : edgeBlock 9 38653 6 0 := joinBlocks b6762 b6763
  have b6765 : edgeBlock 9 38653 6 64 := by decide +kernel
  have b6766 : edgeBlock 9 38653 7 0 := joinBlocks b6764 b6765
  have b6767 : edgeBlock 9 38653 7 128 := by decide +kernel
  have b6768 : edgeBlock 9 38653 8 0 := joinBlocks b6766 b6767
  have b6769 : passed 10 38653 := fromEdges (by decide +kernel) b6768
  have b6770 : edgeBlock 10 2579 0 7 := fromChild (p := 38653) (by decide +kernel) b6769
  have b6771 : edgeBlock 10 2579 1 6 := joinBlocks b6759 b6770
  have b6772 : edgeBlock 10 2579 2 4 := joinBlocks b6758 b6771
  have b6773 : edgeBlock 10 2579 3 0 := joinBlocks b6757 b6772
  have b6774 : edgeBlock 10 2579 3 8 := by decide +kernel
  have b6775 : edgeBlock 10 2579 4 0 := joinBlocks b6773 b6774
  have b6776 : edgeBlock 10 2579 4 16 := by decide +kernel
  have b6777 : edgeBlock 10 2579 5 0 := joinBlocks b6775 b6776
  have b6778 : edgeBlock 10 2579 5 32 := by decide +kernel
  have b6779 : edgeBlock 10 2579 6 0 := joinBlocks b6777 b6778
  have b6780 : edgeBlock 10 2579 6 64 := by decide +kernel
  have b6781 : edgeBlock 10 2579 7 0 := joinBlocks b6779 b6780
  have b6782 : edgeBlock 10 2579 7 128 := by decide +kernel
  have b6783 : edgeBlock 10 2579 8 0 := joinBlocks b6781 b6782
  exact b6783

set_option maxHeartbeats 0 in
private theorem grp212 : edgeBlock 12 47 2 0 := by
  have b6784 : edgeBlock 10 2579 8 256 := by decide +kernel
  have b6785 : edgeBlock 10 2579 9 0 := joinBlocks grp211 b6784
  have b6786 : edgeBlock 10 2579 9 512 := by decide +kernel
  have b6787 : edgeBlock 10 2579 10 0 := joinBlocks b6785 b6786
  have b6788 : passed 11 2579 := fromEdges (by decide +kernel) b6787
  have b6789 : edgeBlock 11 641 0 0 := fromChild (p := 2579) (by decide +kernel) b6788
  have b6790 : edgeBlock 11 641 0 1 := by decide +kernel
  have b6791 : edgeBlock 11 641 1 0 := joinBlocks b6789 b6790
  have b6792 : edgeBlock 11 641 1 2 := by decide +kernel
  have b6793 : edgeBlock 11 641 2 0 := joinBlocks b6791 b6792
  have b6794 : edgeBlock 11 641 2 4 := by decide +kernel
  have b6795 : edgeBlock 11 641 3 0 := joinBlocks b6793 b6794
  have b6796 : edgeBlock 11 641 3 8 := by decide +kernel
  have b6797 : edgeBlock 11 641 4 0 := joinBlocks b6795 b6796
  have b6798 : edgeBlock 11 641 3 16 := by decide +kernel
  have b6799 : edgeBlock 11 641 3 24 := by decide +kernel
  have b6800 : edgeBlock 11 641 4 16 := joinBlocks b6798 b6799
  have b6801 : edgeBlock 11 641 5 0 := joinBlocks b6797 b6800
  have b6802 : edgeBlock 11 641 5 32 := by decide +kernel
  have b6803 : edgeBlock 11 641 6 0 := joinBlocks b6801 b6802
  have b6804 : edgeBlock 11 641 6 64 := by decide +kernel
  have b6805 : edgeBlock 11 641 7 0 := joinBlocks b6803 b6804
  have b6806 : edgeBlock 11 641 7 128 := by decide +kernel
  have b6807 : edgeBlock 11 641 8 0 := joinBlocks b6805 b6806
  have b6808 : edgeBlock 11 641 8 256 := by decide +kernel
  have b6809 : edgeBlock 11 641 9 0 := joinBlocks b6807 b6808
  have b6810 : edgeBlock 11 641 9 512 := by decide +kernel
  have b6811 : edgeBlock 11 641 10 0 := joinBlocks b6809 b6810
  have b6812 : passed 12 641 := fromEdges (by decide +kernel) b6811
  have b6813 : edgeBlock 12 47 0 3 := fromChild (p := 641) (by decide +kernel) b6812
  have b6814 : edgeBlock 12 47 1 2 := joinBlocks grp210.2.1 b6813
  have b6815 : edgeBlock 12 47 2 0 := joinBlocks grp210.1 b6814
  exact b6815

set_option maxHeartbeats 0 in
private theorem grp213 : passed 12 2741 ∧ edgeBlock 12 47 5 0 := by
  have b6816 : edgeBlock 12 47 2 4 := by decide +kernel
  have b6817 : edgeBlock 12 47 3 0 := joinBlocks grp212 b6816
  have b6818 : edgeBlock 12 47 0 8 := by decide +kernel
  have b6819 : edgeBlock 12 47 0 9 := fromChild (p := 1249) (by decide +kernel) grp105.1
  have b6820 : edgeBlock 12 47 1 8 := joinBlocks b6818 b6819
  have b6821 : edgeBlock 12 47 1 10 := by decide +kernel
  have b6822 : edgeBlock 12 47 2 8 := joinBlocks b6820 b6821
  have b6823 : edgeBlock 12 47 0 12 := fromChild (p := 1621) (by decide +kernel) grp143.1
  have b6824 : edgeBlock 12 47 0 13 := by decide +kernel
  have b6825 : edgeBlock 12 47 1 12 := joinBlocks b6823 b6824
  have b6826 : edgeBlock 12 47 1 14 := by decide +kernel
  have b6827 : edgeBlock 12 47 2 12 := joinBlocks b6825 b6826
  have b6828 : edgeBlock 12 47 3 8 := joinBlocks b6822 b6827
  have b6829 : edgeBlock 12 47 4 0 := joinBlocks b6817 b6828
  have b6830 : edgeBlock 12 47 3 16 := by decide +kernel
  have b6831 : edgeBlock 12 47 1 24 := by decide +kernel
  have b6832 : edgeBlock 12 47 0 26 := by decide +kernel
  have b6833 : edgeBlock 11 2741 5 0 := by decide +kernel
  have b6834 : edgeBlock 11 2741 5 32 := by decide +kernel
  have b6835 : edgeBlock 11 2741 6 0 := joinBlocks b6833 b6834
  have b6836 : edgeBlock 11 2741 6 64 := by decide +kernel
  have b6837 : edgeBlock 11 2741 7 0 := joinBlocks b6835 b6836
  have b6838 : edgeBlock 11 2741 7 128 := by decide +kernel
  have b6839 : edgeBlock 11 2741 8 0 := joinBlocks b6837 b6838
  have b6840 : passed 12 2741 := fromEdges (by decide +kernel) b6839
  have b6841 : edgeBlock 12 47 0 27 := fromChild (p := 2741) (by decide +kernel) b6840
  have b6842 : edgeBlock 12 47 1 26 := joinBlocks b6832 b6841
  have b6843 : edgeBlock 12 47 2 24 := joinBlocks b6831 b6842
  have b6844 : edgeBlock 12 47 2 28 := by decide +kernel
  have b6845 : edgeBlock 12 47 3 24 := joinBlocks b6843 b6844
  have b6846 : edgeBlock 12 47 4 16 := joinBlocks b6830 b6845
  have b6847 : edgeBlock 12 47 5 0 := joinBlocks b6829 b6846
  exact ⟨b6840, b6847⟩

set_option maxHeartbeats 0 in
private theorem grp214 : passed 12 3023 ∧ edgeBlock 12 47 3 32 ∧ edgeBlock 12 47 3 40 := by
  have b6848 : edgeBlock 12 47 2 32 := by decide +kernel
  have b6849 : edgeBlock 12 47 1 36 := by decide +kernel
  have b6850 : edgeBlock 12 47 0 38 := by decide +kernel
  have b6851 : edgeBlock 10 13367 6 0 := by decide +kernel
  have b6852 : edgeBlock 10 13367 6 64 := by decide +kernel
  have b6853 : edgeBlock 10 13367 7 0 := joinBlocks b6851 b6852
  have b6854 : edgeBlock 10 13367 7 128 := by decide +kernel
  have b6855 : edgeBlock 10 13367 8 0 := joinBlocks b6853 b6854
  have b6856 : passed 11 13367 := fromEdges (by decide +kernel) b6855
  have b6857 : edgeBlock 11 3023 0 0 := fromChild (p := 13367) (by decide +kernel) b6856
  have b6858 : edgeBlock 11 3023 0 1 := by decide +kernel
  have b6859 : edgeBlock 11 3023 1 0 := joinBlocks b6857 b6858
  have b6860 : edgeBlock 11 3023 1 2 := by decide +kernel
  have b6861 : edgeBlock 11 3023 2 0 := joinBlocks b6859 b6860
  have b6862 : edgeBlock 11 3023 2 4 := by decide +kernel
  have b6863 : edgeBlock 11 3023 3 0 := joinBlocks b6861 b6862
  have b6864 : edgeBlock 11 3023 3 8 := by decide +kernel
  have b6865 : edgeBlock 11 3023 4 0 := joinBlocks b6863 b6864
  have b6866 : edgeBlock 11 3023 4 16 := by decide +kernel
  have b6867 : edgeBlock 11 3023 5 0 := joinBlocks b6865 b6866
  have b6868 : edgeBlock 11 3023 5 32 := by decide +kernel
  have b6869 : edgeBlock 11 3023 6 0 := joinBlocks b6867 b6868
  have b6870 : edgeBlock 11 3023 6 64 := by decide +kernel
  have b6871 : edgeBlock 11 3023 7 0 := joinBlocks b6869 b6870
  have b6872 : edgeBlock 11 3023 7 128 := by decide +kernel
  have b6873 : edgeBlock 11 3023 8 0 := joinBlocks b6871 b6872
  have b6874 : passed 12 3023 := fromEdges (by decide +kernel) b6873
  have b6875 : edgeBlock 12 47 0 39 := fromChild (p := 3023) (by decide +kernel) b6874
  have b6876 : edgeBlock 12 47 1 38 := joinBlocks b6850 b6875
  have b6877 : edgeBlock 12 47 2 36 := joinBlocks b6849 b6876
  have b6878 : edgeBlock 12 47 3 32 := joinBlocks b6848 b6877
  have b6879 : edgeBlock 12 47 3 40 := by decide +kernel
  exact ⟨b6874, b6878, b6879⟩

set_option maxHeartbeats 0 in
private theorem grp215 : edgeBlock 12 47 11 0 ∧ edgeBlock 12 47 10 2048 ∧ edgeBlock 12 47 10 3072 := by
  have b6880 : edgeBlock 12 47 4 32 := joinBlocks grp214.2.1 grp214.2.2
  have b6881 : edgeBlock 12 47 4 48 := by decide +kernel
  have b6882 : edgeBlock 12 47 5 32 := joinBlocks b6880 b6881
  have b6883 : edgeBlock 12 47 6 0 := joinBlocks grp213.2 b6882
  have b6884 : edgeBlock 12 47 3 64 := by decide +kernel
  have b6885 : edgeBlock 12 47 3 72 := by decide +kernel
  have b6886 : edgeBlock 12 47 4 64 := joinBlocks b6884 b6885
  have b6887 : edgeBlock 12 47 4 80 := by decide +kernel
  have b6888 : edgeBlock 12 47 5 64 := joinBlocks b6886 b6887
  have b6889 : edgeBlock 12 47 5 96 := by decide +kernel
  have b6890 : edgeBlock 12 47 6 64 := joinBlocks b6888 b6889
  have b6891 : edgeBlock 12 47 7 0 := joinBlocks b6883 b6890
  have b6892 : edgeBlock 12 47 6 128 := by decide +kernel
  have b6893 : edgeBlock 12 47 6 192 := by decide +kernel
  have b6894 : edgeBlock 12 47 7 128 := joinBlocks b6892 b6893
  have b6895 : edgeBlock 12 47 8 0 := joinBlocks b6891 b6894
  have b6896 : edgeBlock 12 47 7 256 := by decide +kernel
  have b6897 : edgeBlock 12 47 7 384 := by decide +kernel
  have b6898 : edgeBlock 12 47 8 256 := joinBlocks b6896 b6897
  have b6899 : edgeBlock 12 47 9 0 := joinBlocks b6895 b6898
  have b6900 : edgeBlock 12 47 8 512 := by decide +kernel
  have b6901 : edgeBlock 12 47 8 768 := by decide +kernel
  have b6902 : edgeBlock 12 47 9 512 := joinBlocks b6900 b6901
  have b6903 : edgeBlock 12 47 10 0 := joinBlocks b6899 b6902
  have b6904 : edgeBlock 12 47 9 1024 := by decide +kernel
  have b6905 : edgeBlock 12 47 9 1536 := by decide +kernel
  have b6906 : edgeBlock 12 47 10 1024 := joinBlocks b6904 b6905
  have b6907 : edgeBlock 12 47 11 0 := joinBlocks b6903 b6906
  have b6908 : edgeBlock 12 47 9 2048 := by decide +kernel
  have b6909 : edgeBlock 12 47 9 2560 := by decide +kernel
  have b6910 : edgeBlock 12 47 10 2048 := joinBlocks b6908 b6909
  have b6911 : edgeBlock 12 47 10 3072 := by decide +kernel
  exact ⟨b6907, b6910, b6911⟩

set_option maxHeartbeats 0 in
private theorem grp216 : seedBlock 4 0 ∧ seedBlock 0 16 ∧ edgeBlock 12 53 2 0 ∧ edgeBlock 12 53 2 4 := by
  have b6912 : edgeBlock 12 47 11 2048 := joinBlocks grp215.2.1 grp215.2.2
  have b6913 : edgeBlock 12 47 12 0 := joinBlocks grp215.1 b6912
  have b6914 : passed 13 47 := fromEdges (by decide +kernel) b6913
  have b6915 : seedBlock 0 14 := seedFromChild b6914
  have b6916 : seedBlock 0 15 := by decide +kernel
  have b6917 : seedBlock 1 14 := joinBlocks b6915 b6916
  have b6918 : seedBlock 2 12 := joinBlocks grp209.1 b6917
  have b6919 : seedBlock 3 8 := joinBlocks grp202.1 b6918
  have b6920 : seedBlock 4 0 := joinBlocks grp151.1 b6919
  have b6921 : seedBlock 0 16 := by decide +kernel
  have b6922 : edgeBlock 12 53 2 0 := by decide +kernel
  have b6923 : edgeBlock 12 53 1 4 := by decide +kernel
  have b6924 : edgeBlock 11 647 3 0 := by decide +kernel
  have b6925 : edgeBlock 11 647 3 8 := by decide +kernel
  have b6926 : edgeBlock 11 647 4 0 := joinBlocks b6924 b6925
  have b6927 : edgeBlock 11 647 4 16 := by decide +kernel
  have b6928 : edgeBlock 11 647 5 0 := joinBlocks b6926 b6927
  have b6929 : edgeBlock 11 647 5 32 := by decide +kernel
  have b6930 : edgeBlock 11 647 6 0 := joinBlocks b6928 b6929
  have b6931 : edgeBlock 11 647 6 64 := by decide +kernel
  have b6932 : edgeBlock 11 647 7 0 := joinBlocks b6930 b6931
  have b6933 : edgeBlock 11 647 7 128 := by decide +kernel
  have b6934 : edgeBlock 11 647 8 0 := joinBlocks b6932 b6933
  have b6935 : edgeBlock 11 647 8 256 := by decide +kernel
  have b6936 : edgeBlock 11 647 9 0 := joinBlocks b6934 b6935
  have b6937 : edgeBlock 11 647 9 512 := by decide +kernel
  have b6938 : edgeBlock 11 647 10 0 := joinBlocks b6936 b6937
  have b6939 : passed 12 647 := fromEdges (by decide +kernel) b6938
  have b6940 : edgeBlock 12 53 0 6 := fromChild (p := 647) (by decide +kernel) b6939
  have b6941 : edgeBlock 12 53 0 7 := fromChild (p := 991) (by decide +kernel) grp47.1
  have b6942 : edgeBlock 12 53 1 6 := joinBlocks b6940 b6941
  have b6943 : edgeBlock 12 53 2 4 := joinBlocks b6923 b6942
  exact ⟨b6920, b6921, b6922, b6943⟩

set_option maxHeartbeats 0 in
private theorem grp217 : passed 12 2131 ∧ edgeBlock 12 53 6 0 ∧ edgeBlock 12 53 4 64 := by
  have b6944 : edgeBlock 12 53 3 0 := joinBlocks grp216.2.2.1 grp216.2.2.2
  have b6945 : edgeBlock 12 53 3 8 := by decide +kernel
  have b6946 : edgeBlock 12 53 4 0 := joinBlocks b6944 b6945
  have b6947 : edgeBlock 12 53 3 16 := by decide +kernel
  have b6948 : edgeBlock 12 53 0 24 := by decide +kernel
  have b6949 : edgeBlock 12 53 0 25 := by decide +kernel
  have b6950 : edgeBlock 12 53 1 24 := joinBlocks b6948 b6949
  have b6951 : edgeBlock 12 53 1 26 := by decide +kernel
  have b6952 : edgeBlock 12 53 2 24 := joinBlocks b6950 b6951
  have b6953 : edgeBlock 11 2131 6 0 := by decide +kernel
  have b6954 : edgeBlock 11 2131 6 64 := by decide +kernel
  have b6955 : edgeBlock 11 2131 7 0 := joinBlocks b6953 b6954
  have b6956 : edgeBlock 11 2131 7 128 := by decide +kernel
  have b6957 : edgeBlock 11 2131 8 0 := joinBlocks b6955 b6956
  have b6958 : passed 12 2131 := fromEdges (by decide +kernel) b6957
  have b6959 : edgeBlock 12 53 0 28 := fromChild (p := 2131) (by decide +kernel) b6958
  have b6960 : edgeBlock 12 53 0 29 := by decide +kernel
  have b6961 : edgeBlock 12 53 1 28 := joinBlocks b6959 b6960
  have b6962 : edgeBlock 12 53 1 30 := by decide +kernel
  have b6963 : edgeBlock 12 53 2 28 := joinBlocks b6961 b6962
  have b6964 : edgeBlock 12 53 3 24 := joinBlocks b6952 b6963
  have b6965 : edgeBlock 12 53 4 16 := joinBlocks b6947 b6964
  have b6966 : edgeBlock 12 53 5 0 := joinBlocks b6946 b6965
  have b6967 : edgeBlock 12 53 3 32 := by decide +kernel
  have b6968 : edgeBlock 12 53 3 40 := by decide +kernel
  have b6969 : edgeBlock 12 53 4 32 := joinBlocks b6967 b6968
  have b6970 : edgeBlock 12 53 3 48 := by decide +kernel
  have b6971 : edgeBlock 12 53 3 56 := by decide +kernel
  have b6972 : edgeBlock 12 53 4 48 := joinBlocks b6970 b6971
  have b6973 : edgeBlock 12 53 5 32 := joinBlocks b6969 b6972
  have b6974 : edgeBlock 12 53 6 0 := joinBlocks b6966 b6973
  have b6975 : edgeBlock 12 53 4 64 := by decide +kernel
  exact ⟨b6958, b6974, b6975⟩

set_option maxHeartbeats 0 in
private theorem grp218 : seedBlock 2 16 ∧ edgeBlock 11 457 2 0 ∧ edgeBlock 11 457 1 4 := by
  have b6976 : edgeBlock 12 53 4 80 := by decide +kernel
  have b6977 : edgeBlock 12 53 5 64 := joinBlocks grp217.2.2 b6976
  have b6978 : edgeBlock 12 53 5 96 := by decide +kernel
  have b6979 : edgeBlock 12 53 6 64 := joinBlocks b6977 b6978
  have b6980 : edgeBlock 12 53 7 0 := joinBlocks grp217.2.1 b6979
  have b6981 : edgeBlock 12 53 6 128 := by decide +kernel
  have b6982 : edgeBlock 12 53 6 192 := by decide +kernel
  have b6983 : edgeBlock 12 53 7 128 := joinBlocks b6981 b6982
  have b6984 : edgeBlock 12 53 8 0 := joinBlocks b6980 b6983
  have b6985 : edgeBlock 12 53 7 256 := by decide +kernel
  have b6986 : edgeBlock 12 53 7 384 := by decide +kernel
  have b6987 : edgeBlock 12 53 8 256 := joinBlocks b6985 b6986
  have b6988 : edgeBlock 12 53 9 0 := joinBlocks b6984 b6987
  have b6989 : edgeBlock 12 53 8 512 := by decide +kernel
  have b6990 : edgeBlock 12 53 8 768 := by decide +kernel
  have b6991 : edgeBlock 12 53 9 512 := joinBlocks b6989 b6990
  have b6992 : edgeBlock 12 53 10 0 := joinBlocks b6988 b6991
  have b6993 : edgeBlock 12 53 9 1024 := by decide +kernel
  have b6994 : edgeBlock 12 53 9 1536 := by decide +kernel
  have b6995 : edgeBlock 12 53 10 1024 := joinBlocks b6993 b6994
  have b6996 : edgeBlock 12 53 11 0 := joinBlocks b6992 b6995
  have b6997 : edgeBlock 12 53 10 2048 := by decide +kernel
  have b6998 : edgeBlock 12 53 10 3072 := by decide +kernel
  have b6999 : edgeBlock 12 53 11 2048 := joinBlocks b6997 b6998
  have b7000 : edgeBlock 12 53 12 0 := joinBlocks b6996 b6999
  have b7001 : passed 13 53 := fromEdges (by decide +kernel) b7000
  have b7002 : seedBlock 0 17 := seedFromChild b7001
  have b7003 : seedBlock 1 16 := joinBlocks grp216.2.1 b7002
  have b7004 : seedBlock 1 18 := by decide +kernel
  have b7005 : seedBlock 2 16 := joinBlocks b7003 b7004
  have b7006 : edgeBlock 11 457 2 0 := by decide +kernel
  have b7007 : edgeBlock 11 457 1 4 := by decide +kernel
  exact ⟨b7005, b7006, b7007⟩

set_option maxHeartbeats 0 in
private theorem grp219 : passed 12 457 := by
  have b7008 : edgeBlock 10 4943 6 0 := by decide +kernel
  have b7009 : edgeBlock 10 4943 6 64 := by decide +kernel
  have b7010 : edgeBlock 10 4943 7 0 := joinBlocks b7008 b7009
  have b7011 : edgeBlock 10 4943 7 128 := by decide +kernel
  have b7012 : edgeBlock 10 4943 8 0 := joinBlocks b7010 b7011
  have b7013 : edgeBlock 10 4943 8 256 := by decide +kernel
  have b7014 : edgeBlock 10 4943 9 0 := joinBlocks b7012 b7013
  have b7015 : passed 11 4943 := fromEdges (by decide +kernel) b7014
  have b7016 : edgeBlock 11 457 0 6 := fromChild (p := 4943) (by decide +kernel) b7015
  have b7017 : edgeBlock 11 457 0 7 := by decide +kernel
  have b7018 : edgeBlock 11 457 1 6 := joinBlocks b7016 b7017
  have b7019 : edgeBlock 11 457 2 4 := joinBlocks grp218.2.2 b7018
  have b7020 : edgeBlock 11 457 3 0 := joinBlocks grp218.2.1 b7019
  have b7021 : edgeBlock 11 457 3 8 := by decide +kernel
  have b7022 : edgeBlock 11 457 4 0 := joinBlocks b7020 b7021
  have b7023 : edgeBlock 11 457 3 16 := by decide +kernel
  have b7024 : edgeBlock 11 457 3 24 := by decide +kernel
  have b7025 : edgeBlock 11 457 4 16 := joinBlocks b7023 b7024
  have b7026 : edgeBlock 11 457 5 0 := joinBlocks b7022 b7025
  have b7027 : edgeBlock 11 457 5 32 := by decide +kernel
  have b7028 : edgeBlock 11 457 6 0 := joinBlocks b7026 b7027
  have b7029 : edgeBlock 11 457 6 64 := by decide +kernel
  have b7030 : edgeBlock 11 457 7 0 := joinBlocks b7028 b7029
  have b7031 : edgeBlock 11 457 7 128 := by decide +kernel
  have b7032 : edgeBlock 11 457 8 0 := joinBlocks b7030 b7031
  have b7033 : edgeBlock 11 457 8 256 := by decide +kernel
  have b7034 : edgeBlock 11 457 9 0 := joinBlocks b7032 b7033
  have b7035 : edgeBlock 11 457 9 512 := by decide +kernel
  have b7036 : edgeBlock 11 457 10 0 := joinBlocks b7034 b7035
  have b7037 : edgeBlock 11 457 10 1024 := by decide +kernel
  have b7038 : edgeBlock 11 457 11 0 := joinBlocks b7036 b7037
  have b7039 : passed 12 457 := fromEdges (by decide +kernel) b7038
  exact b7039

set_option maxHeartbeats 0 in
private theorem grp220 : edgeBlock 12 59 2 0 ∧ edgeBlock 11 1021 3 0 := by
  have b7040 : edgeBlock 12 59 0 0 := fromChild (p := 457) (by decide +kernel) grp219
  have b7041 : edgeBlock 12 59 0 1 := by decide +kernel
  have b7042 : edgeBlock 12 59 1 0 := joinBlocks b7040 b7041
  have b7043 : edgeBlock 12 59 1 2 := by decide +kernel
  have b7044 : edgeBlock 12 59 2 0 := joinBlocks b7042 b7043
  have b7045 : edgeBlock 11 1021 0 0 := by decide +kernel
  have b7046 : edgeBlock 10 6907 0 0 := by decide +kernel
  have b7047 : edgeBlock 10 6907 0 1 := by decide +kernel
  have b7048 : edgeBlock 10 6907 1 0 := joinBlocks b7046 b7047
  have b7049 : edgeBlock 10 6907 1 2 := by decide +kernel
  have b7050 : edgeBlock 10 6907 2 0 := joinBlocks b7048 b7049
  have b7051 : edgeBlock 10 6907 2 4 := by decide +kernel
  have b7052 : edgeBlock 10 6907 3 0 := joinBlocks b7050 b7051
  have b7053 : edgeBlock 10 6907 3 8 := by decide +kernel
  have b7054 : edgeBlock 10 6907 4 0 := joinBlocks b7052 b7053
  have b7055 : edgeBlock 10 6907 4 16 := by decide +kernel
  have b7056 : edgeBlock 10 6907 5 0 := joinBlocks b7054 b7055
  have b7057 : edgeBlock 10 6907 5 32 := by decide +kernel
  have b7058 : edgeBlock 10 6907 6 0 := joinBlocks b7056 b7057
  have b7059 : edgeBlock 10 6907 6 64 := by decide +kernel
  have b7060 : edgeBlock 10 6907 7 0 := joinBlocks b7058 b7059
  have b7061 : edgeBlock 10 6907 7 128 := by decide +kernel
  have b7062 : edgeBlock 10 6907 8 0 := joinBlocks b7060 b7061
  have b7063 : edgeBlock 10 6907 8 256 := by decide +kernel
  have b7064 : edgeBlock 10 6907 9 0 := joinBlocks b7062 b7063
  have b7065 : passed 11 6907 := fromEdges (by decide +kernel) b7064
  have b7066 : edgeBlock 11 1021 0 1 := fromChild (p := 6907) (by decide +kernel) b7065
  have b7067 : edgeBlock 11 1021 1 0 := joinBlocks b7045 b7066
  have b7068 : edgeBlock 11 1021 1 2 := by decide +kernel
  have b7069 : edgeBlock 11 1021 2 0 := joinBlocks b7067 b7068
  have b7070 : edgeBlock 11 1021 2 4 := by decide +kernel
  have b7071 : edgeBlock 11 1021 3 0 := joinBlocks b7069 b7070
  exact ⟨b7044, b7071⟩

set_option maxHeartbeats 0 in
private theorem grp221 : edgeBlock 12 59 1 4 ∧ passed 12 863 := by
  have b7072 : edgeBlock 11 1021 3 8 := by decide +kernel
  have b7073 : edgeBlock 11 1021 4 0 := joinBlocks grp220.2 b7072
  have b7074 : edgeBlock 11 1021 4 16 := by decide +kernel
  have b7075 : edgeBlock 11 1021 5 0 := joinBlocks b7073 b7074
  have b7076 : edgeBlock 11 1021 5 32 := by decide +kernel
  have b7077 : edgeBlock 11 1021 6 0 := joinBlocks b7075 b7076
  have b7078 : edgeBlock 11 1021 6 64 := by decide +kernel
  have b7079 : edgeBlock 11 1021 7 0 := joinBlocks b7077 b7078
  have b7080 : edgeBlock 11 1021 7 128 := by decide +kernel
  have b7081 : edgeBlock 11 1021 8 0 := joinBlocks b7079 b7080
  have b7082 : edgeBlock 11 1021 8 256 := by decide +kernel
  have b7083 : edgeBlock 11 1021 9 0 := joinBlocks b7081 b7082
  have b7084 : edgeBlock 11 1021 9 512 := by decide +kernel
  have b7085 : edgeBlock 11 1021 10 0 := joinBlocks b7083 b7084
  have b7086 : passed 12 1021 := fromEdges (by decide +kernel) b7085
  have b7087 : edgeBlock 12 59 0 4 := fromChild (p := 1021) (by decide +kernel) b7086
  have b7088 : edgeBlock 12 59 0 5 := by decide +kernel
  have b7089 : edgeBlock 12 59 1 4 := joinBlocks b7087 b7088
  have b7090 : edgeBlock 11 863 4 0 := by decide +kernel
  have b7091 : edgeBlock 11 863 4 16 := by decide +kernel
  have b7092 : edgeBlock 11 863 5 0 := joinBlocks b7090 b7091
  have b7093 : edgeBlock 11 863 5 32 := by decide +kernel
  have b7094 : edgeBlock 11 863 6 0 := joinBlocks b7092 b7093
  have b7095 : edgeBlock 11 863 6 64 := by decide +kernel
  have b7096 : edgeBlock 11 863 7 0 := joinBlocks b7094 b7095
  have b7097 : edgeBlock 11 863 7 128 := by decide +kernel
  have b7098 : edgeBlock 11 863 8 0 := joinBlocks b7096 b7097
  have b7099 : edgeBlock 11 863 8 256 := by decide +kernel
  have b7100 : edgeBlock 11 863 9 0 := joinBlocks b7098 b7099
  have b7101 : edgeBlock 11 863 9 512 := by decide +kernel
  have b7102 : edgeBlock 11 863 10 0 := joinBlocks b7100 b7101
  have b7103 : passed 12 863 := fromEdges (by decide +kernel) b7102
  exact ⟨b7089, b7103⟩

set_option maxHeartbeats 0 in
private theorem grp222 : edgeBlock 12 59 4 0 ∧ edgeBlock 12 59 3 16 ∧ edgeBlock 12 59 2 24 ∧ edgeBlock 12 59 1 28 ∧ edgeBlock 12 59 0 30 ∧ edgeBlock 11 2287 0 0 ∧ edgeBlock 10 9311 7 0 ∧ edgeBlock 10 9311 7 128 := by
  have b7104 : edgeBlock 12 59 0 6 := fromChild (p := 863) (by decide +kernel) grp221.2
  have b7105 : edgeBlock 12 59 0 7 := by decide +kernel
  have b7106 : edgeBlock 12 59 1 6 := joinBlocks b7104 b7105
  have b7107 : edgeBlock 12 59 2 4 := joinBlocks grp221.1 b7106
  have b7108 : edgeBlock 12 59 3 0 := joinBlocks grp220.1 b7107
  have b7109 : edgeBlock 12 59 0 8 := by decide +kernel
  have b7110 : edgeBlock 12 59 0 9 := fromChild (p := 1429) (by decide +kernel) grp105.2.2.1
  have b7111 : edgeBlock 12 59 1 8 := joinBlocks b7109 b7110
  have b7112 : edgeBlock 12 59 1 10 := by decide +kernel
  have b7113 : edgeBlock 12 59 2 8 := joinBlocks b7111 b7112
  have b7114 : edgeBlock 12 59 0 12 := by decide +kernel
  have b7115 : edgeBlock 12 59 0 13 := fromChild (p := 1319) (by decide +kernel) grp148.2.2.2.1
  have b7116 : edgeBlock 12 59 1 12 := joinBlocks b7114 b7115
  have b7117 : edgeBlock 12 59 1 14 := by decide +kernel
  have b7118 : edgeBlock 12 59 2 12 := joinBlocks b7116 b7117
  have b7119 : edgeBlock 12 59 3 8 := joinBlocks b7113 b7118
  have b7120 : edgeBlock 12 59 4 0 := joinBlocks b7108 b7119
  have b7121 : edgeBlock 12 59 2 16 := by decide +kernel
  have b7122 : edgeBlock 12 59 0 20 := by decide +kernel
  have b7123 : edgeBlock 12 59 0 21 := fromChild (p := 2741) (by decide +kernel) grp213.1
  have b7124 : edgeBlock 12 59 1 20 := joinBlocks b7122 b7123
  have b7125 : edgeBlock 12 59 1 22 := by decide +kernel
  have b7126 : edgeBlock 12 59 2 20 := joinBlocks b7124 b7125
  have b7127 : edgeBlock 12 59 3 16 := joinBlocks b7121 b7126
  have b7128 : edgeBlock 12 59 2 24 := by decide +kernel
  have b7129 : edgeBlock 12 59 1 28 := by decide +kernel
  have b7130 : edgeBlock 12 59 0 30 := by decide +kernel
  have b7131 : edgeBlock 11 2287 0 0 := by decide +kernel
  have b7132 : edgeBlock 10 9311 6 0 := by decide +kernel
  have b7133 : edgeBlock 10 9311 6 64 := by decide +kernel
  have b7134 : edgeBlock 10 9311 7 0 := joinBlocks b7132 b7133
  have b7135 : edgeBlock 10 9311 7 128 := by decide +kernel
  exact ⟨b7120, b7127, b7128, b7129, b7130, b7131, b7134, b7135⟩

set_option maxHeartbeats 0 in
private theorem grp223 : passed 12 2287 ∧ edgeBlock 12 59 8 0 ∧ edgeBlock 12 59 8 256 := by
  have b7136 : edgeBlock 10 9311 8 0 := joinBlocks grp222.2.2.2.2.2.2.1 grp222.2.2.2.2.2.2.2
  have b7137 : passed 11 9311 := fromEdges (by decide +kernel) b7136
  have b7138 : edgeBlock 11 2287 0 1 := fromChild (p := 9311) (by decide +kernel) b7137
  have b7139 : edgeBlock 11 2287 1 0 := joinBlocks grp222.2.2.2.2.2.1 b7138
  have b7140 : edgeBlock 11 2287 1 2 := by decide +kernel
  have b7141 : edgeBlock 11 2287 2 0 := joinBlocks b7139 b7140
  have b7142 : edgeBlock 11 2287 2 4 := by decide +kernel
  have b7143 : edgeBlock 11 2287 3 0 := joinBlocks b7141 b7142
  have b7144 : edgeBlock 11 2287 3 8 := by decide +kernel
  have b7145 : edgeBlock 11 2287 4 0 := joinBlocks b7143 b7144
  have b7146 : edgeBlock 11 2287 4 16 := by decide +kernel
  have b7147 : edgeBlock 11 2287 5 0 := joinBlocks b7145 b7146
  have b7148 : edgeBlock 11 2287 5 32 := by decide +kernel
  have b7149 : edgeBlock 11 2287 6 0 := joinBlocks b7147 b7148
  have b7150 : edgeBlock 11 2287 6 64 := by decide +kernel
  have b7151 : edgeBlock 11 2287 7 0 := joinBlocks b7149 b7150
  have b7152 : edgeBlock 11 2287 7 128 := by decide +kernel
  have b7153 : edgeBlock 11 2287 8 0 := joinBlocks b7151 b7152
  have b7154 : passed 12 2287 := fromEdges (by decide +kernel) b7153
  have b7155 : edgeBlock 12 59 0 31 := fromChild (p := 2287) (by decide +kernel) b7154
  have b7156 : edgeBlock 12 59 1 30 := joinBlocks grp222.2.2.2.2.1 b7155
  have b7157 : edgeBlock 12 59 2 28 := joinBlocks grp222.2.2.2.1 b7156
  have b7158 : edgeBlock 12 59 3 24 := joinBlocks grp222.2.2.1 b7157
  have b7159 : edgeBlock 12 59 4 16 := joinBlocks grp222.2.1 b7158
  have b7160 : edgeBlock 12 59 5 0 := joinBlocks grp222.1 b7159
  have b7161 : edgeBlock 12 59 5 32 := by decide +kernel
  have b7162 : edgeBlock 12 59 6 0 := joinBlocks b7160 b7161
  have b7163 : edgeBlock 12 59 6 64 := by decide +kernel
  have b7164 : edgeBlock 12 59 7 0 := joinBlocks b7162 b7163
  have b7165 : edgeBlock 12 59 7 128 := by decide +kernel
  have b7166 : edgeBlock 12 59 8 0 := joinBlocks b7164 b7165
  have b7167 : edgeBlock 12 59 8 256 := by decide +kernel
  exact ⟨b7154, b7166, b7167⟩

set_option maxHeartbeats 0 in
private theorem grp224 : seedBlock 0 20 ∧ edgeBlock 11 281 3 0 := by
  have b7168 : edgeBlock 12 59 9 0 := joinBlocks grp223.2.1 grp223.2.2
  have b7169 : edgeBlock 12 59 9 512 := by decide +kernel
  have b7170 : edgeBlock 12 59 10 0 := joinBlocks b7168 b7169
  have b7171 : edgeBlock 12 59 9 1024 := by decide +kernel
  have b7172 : edgeBlock 12 59 9 1536 := by decide +kernel
  have b7173 : edgeBlock 12 59 10 1024 := joinBlocks b7171 b7172
  have b7174 : edgeBlock 12 59 11 0 := joinBlocks b7170 b7173
  have b7175 : edgeBlock 12 59 10 2048 := by decide +kernel
  have b7176 : edgeBlock 12 59 10 3072 := by decide +kernel
  have b7177 : edgeBlock 12 59 11 2048 := joinBlocks b7175 b7176
  have b7178 : edgeBlock 12 59 12 0 := joinBlocks b7174 b7177
  have b7179 : passed 13 59 := fromEdges (by decide +kernel) b7178
  have b7180 : seedBlock 0 20 := seedFromChild b7179
  have b7181 : edgeBlock 11 281 1 0 := by decide +kernel
  have b7182 : edgeBlock 11 281 0 2 := by decide +kernel
  have b7183 : edgeBlock 10 3203 5 0 := by decide +kernel
  have b7184 : edgeBlock 10 3203 5 32 := by decide +kernel
  have b7185 : edgeBlock 10 3203 6 0 := joinBlocks b7183 b7184
  have b7186 : edgeBlock 10 3203 6 64 := by decide +kernel
  have b7187 : edgeBlock 10 3203 7 0 := joinBlocks b7185 b7186
  have b7188 : edgeBlock 10 3203 7 128 := by decide +kernel
  have b7189 : edgeBlock 10 3203 8 0 := joinBlocks b7187 b7188
  have b7190 : edgeBlock 10 3203 8 256 := by decide +kernel
  have b7191 : edgeBlock 10 3203 9 0 := joinBlocks b7189 b7190
  have b7192 : edgeBlock 10 3203 9 512 := by decide +kernel
  have b7193 : edgeBlock 10 3203 10 0 := joinBlocks b7191 b7192
  have b7194 : passed 11 3203 := fromEdges (by decide +kernel) b7193
  have b7195 : edgeBlock 11 281 0 3 := fromChild (p := 3203) (by decide +kernel) b7194
  have b7196 : edgeBlock 11 281 1 2 := joinBlocks b7182 b7195
  have b7197 : edgeBlock 11 281 2 0 := joinBlocks b7181 b7196
  have b7198 : edgeBlock 11 281 2 4 := by decide +kernel
  have b7199 : edgeBlock 11 281 3 0 := joinBlocks b7197 b7198
  exact ⟨b7180, b7199⟩

set_option maxHeartbeats 0 in
private theorem grp225 : edgeBlock 11 281 10 0 := by
  have b7200 : edgeBlock 11 281 2 8 := by decide +kernel
  have b7201 : edgeBlock 10 5503 8 0 := by decide +kernel
  have b7202 : edgeBlock 10 5503 8 256 := by decide +kernel
  have b7203 : edgeBlock 10 5503 9 0 := joinBlocks b7201 b7202
  have b7204 : passed 11 5503 := fromEdges (by decide +kernel) b7203
  have b7205 : edgeBlock 11 281 0 12 := fromChild (p := 5503) (by decide +kernel) b7204
  have b7206 : edgeBlock 11 281 0 13 := by decide +kernel
  have b7207 : edgeBlock 11 281 1 12 := joinBlocks b7205 b7206
  have b7208 : edgeBlock 11 281 1 14 := by decide +kernel
  have b7209 : edgeBlock 11 281 2 12 := joinBlocks b7207 b7208
  have b7210 : edgeBlock 11 281 3 8 := joinBlocks b7200 b7209
  have b7211 : edgeBlock 11 281 4 0 := joinBlocks grp224.2 b7210
  have b7212 : edgeBlock 11 281 3 16 := by decide +kernel
  have b7213 : edgeBlock 11 281 3 24 := by decide +kernel
  have b7214 : edgeBlock 11 281 4 16 := joinBlocks b7212 b7213
  have b7215 : edgeBlock 11 281 5 0 := joinBlocks b7211 b7214
  have b7216 : edgeBlock 11 281 3 32 := by decide +kernel
  have b7217 : edgeBlock 11 281 3 40 := by decide +kernel
  have b7218 : edgeBlock 11 281 4 32 := joinBlocks b7216 b7217
  have b7219 : edgeBlock 11 281 4 48 := by decide +kernel
  have b7220 : edgeBlock 11 281 5 32 := joinBlocks b7218 b7219
  have b7221 : edgeBlock 11 281 6 0 := joinBlocks b7215 b7220
  have b7222 : edgeBlock 11 281 5 64 := by decide +kernel
  have b7223 : edgeBlock 11 281 5 96 := by decide +kernel
  have b7224 : edgeBlock 11 281 6 64 := joinBlocks b7222 b7223
  have b7225 : edgeBlock 11 281 7 0 := joinBlocks b7221 b7224
  have b7226 : edgeBlock 11 281 7 128 := by decide +kernel
  have b7227 : edgeBlock 11 281 8 0 := joinBlocks b7225 b7226
  have b7228 : edgeBlock 11 281 8 256 := by decide +kernel
  have b7229 : edgeBlock 11 281 9 0 := joinBlocks b7227 b7228
  have b7230 : edgeBlock 11 281 9 512 := by decide +kernel
  have b7231 : edgeBlock 11 281 10 0 := joinBlocks b7229 b7230
  exact b7231

set_option maxHeartbeats 0 in
private theorem grp226 : edgeBlock 12 61 1 0 ∧ edgeBlock 12 61 0 2 ∧ edgeBlock 11 997 2 0 := by
  have b7232 : edgeBlock 11 281 9 1024 := by decide +kernel
  have b7233 : edgeBlock 11 281 9 1536 := by decide +kernel
  have b7234 : edgeBlock 11 281 10 1024 := joinBlocks b7232 b7233
  have b7235 : edgeBlock 11 281 11 0 := joinBlocks grp225 b7234
  have b7236 : passed 12 281 := fromEdges (by decide +kernel) b7235
  have b7237 : edgeBlock 12 61 0 0 := fromChild (p := 281) (by decide +kernel) b7236
  have b7238 : edgeBlock 12 61 0 1 := by decide +kernel
  have b7239 : edgeBlock 12 61 1 0 := joinBlocks b7237 b7238
  have b7240 : edgeBlock 12 61 0 2 := by decide +kernel
  have b7241 : edgeBlock 10 5081 1 0 := by decide +kernel
  have b7242 : edgeBlock 10 5081 1 2 := by decide +kernel
  have b7243 : edgeBlock 10 5081 2 0 := joinBlocks b7241 b7242
  have b7244 : edgeBlock 10 5081 2 4 := by decide +kernel
  have b7245 : edgeBlock 10 5081 3 0 := joinBlocks b7243 b7244
  have b7246 : edgeBlock 10 5081 3 8 := by decide +kernel
  have b7247 : edgeBlock 10 5081 4 0 := joinBlocks b7245 b7246
  have b7248 : edgeBlock 10 5081 4 16 := by decide +kernel
  have b7249 : edgeBlock 10 5081 5 0 := joinBlocks b7247 b7248
  have b7250 : edgeBlock 10 5081 5 32 := by decide +kernel
  have b7251 : edgeBlock 10 5081 6 0 := joinBlocks b7249 b7250
  have b7252 : edgeBlock 10 5081 6 64 := by decide +kernel
  have b7253 : edgeBlock 10 5081 7 0 := joinBlocks b7251 b7252
  have b7254 : edgeBlock 10 5081 7 128 := by decide +kernel
  have b7255 : edgeBlock 10 5081 8 0 := joinBlocks b7253 b7254
  have b7256 : edgeBlock 10 5081 8 256 := by decide +kernel
  have b7257 : edgeBlock 10 5081 9 0 := joinBlocks b7255 b7256
  have b7258 : passed 11 5081 := fromEdges (by decide +kernel) b7257
  have b7259 : edgeBlock 11 997 0 0 := fromChild (p := 5081) (by decide +kernel) b7258
  have b7260 : edgeBlock 11 997 0 1 := by decide +kernel
  have b7261 : edgeBlock 11 997 1 0 := joinBlocks b7259 b7260
  have b7262 : edgeBlock 11 997 1 2 := by decide +kernel
  have b7263 : edgeBlock 11 997 2 0 := joinBlocks b7261 b7262
  exact ⟨b7239, b7240, b7263⟩

set_option maxHeartbeats 0 in
private theorem grp227 : edgeBlock 12 61 2 0 ∧ edgeBlock 12 61 1 4 ∧ edgeBlock 10 5179 1 0 := by
  have b7264 : edgeBlock 11 997 2 4 := by decide +kernel
  have b7265 : edgeBlock 11 997 3 0 := joinBlocks grp226.2.2 b7264
  have b7266 : edgeBlock 11 997 2 8 := by decide +kernel
  have b7267 : edgeBlock 10 18311 6 0 := by decide +kernel
  have b7268 : edgeBlock 10 18311 6 64 := by decide +kernel
  have b7269 : edgeBlock 10 18311 7 0 := joinBlocks b7267 b7268
  have b7270 : passed 11 18311 := fromEdges (by decide +kernel) b7269
  have b7271 : edgeBlock 11 997 0 12 := fromChild (p := 18311) (by decide +kernel) b7270
  have b7272 : edgeBlock 11 997 0 13 := by decide +kernel
  have b7273 : edgeBlock 11 997 1 12 := joinBlocks b7271 b7272
  have b7274 : edgeBlock 11 997 1 14 := by decide +kernel
  have b7275 : edgeBlock 11 997 2 12 := joinBlocks b7273 b7274
  have b7276 : edgeBlock 11 997 3 8 := joinBlocks b7266 b7275
  have b7277 : edgeBlock 11 997 4 0 := joinBlocks b7265 b7276
  have b7278 : edgeBlock 11 997 4 16 := by decide +kernel
  have b7279 : edgeBlock 11 997 5 0 := joinBlocks b7277 b7278
  have b7280 : edgeBlock 11 997 5 32 := by decide +kernel
  have b7281 : edgeBlock 11 997 6 0 := joinBlocks b7279 b7280
  have b7282 : edgeBlock 11 997 6 64 := by decide +kernel
  have b7283 : edgeBlock 11 997 7 0 := joinBlocks b7281 b7282
  have b7284 : edgeBlock 11 997 7 128 := by decide +kernel
  have b7285 : edgeBlock 11 997 8 0 := joinBlocks b7283 b7284
  have b7286 : edgeBlock 11 997 8 256 := by decide +kernel
  have b7287 : edgeBlock 11 997 9 0 := joinBlocks b7285 b7286
  have b7288 : edgeBlock 11 997 9 512 := by decide +kernel
  have b7289 : edgeBlock 11 997 10 0 := joinBlocks b7287 b7288
  have b7290 : passed 12 997 := fromEdges (by decide +kernel) b7289
  have b7291 : edgeBlock 12 61 0 3 := fromChild (p := 997) (by decide +kernel) b7290
  have b7292 : edgeBlock 12 61 1 2 := joinBlocks grp226.2.1 b7291
  have b7293 : edgeBlock 12 61 2 0 := joinBlocks grp226.1 b7292
  have b7294 : edgeBlock 12 61 1 4 := by decide +kernel
  have b7295 : edgeBlock 10 5179 1 0 := by decide +kernel
  exact ⟨b7293, b7294, b7295⟩

set_option maxHeartbeats 0 in
private theorem grp228 : edgeBlock 11 1409 3 0 := by
  have b7296 : edgeBlock 10 5179 0 2 := by decide +kernel
  have b7297 : edgeBlock 9 37243 6 0 := by decide +kernel
  have b7298 : edgeBlock 9 37243 6 64 := by decide +kernel
  have b7299 : edgeBlock 9 37243 7 0 := joinBlocks b7297 b7298
  have b7300 : edgeBlock 9 37243 7 128 := by decide +kernel
  have b7301 : edgeBlock 9 37243 8 0 := joinBlocks b7299 b7300
  have b7302 : passed 10 37243 := fromEdges (by decide +kernel) b7301
  have b7303 : edgeBlock 10 5179 0 3 := fromChild (p := 37243) (by decide +kernel) b7302
  have b7304 : edgeBlock 10 5179 1 2 := joinBlocks b7296 b7303
  have b7305 : edgeBlock 10 5179 2 0 := joinBlocks grp227.2.2 b7304
  have b7306 : edgeBlock 10 5179 2 4 := by decide +kernel
  have b7307 : edgeBlock 10 5179 3 0 := joinBlocks b7305 b7306
  have b7308 : edgeBlock 10 5179 3 8 := by decide +kernel
  have b7309 : edgeBlock 10 5179 4 0 := joinBlocks b7307 b7308
  have b7310 : edgeBlock 10 5179 4 16 := by decide +kernel
  have b7311 : edgeBlock 10 5179 5 0 := joinBlocks b7309 b7310
  have b7312 : edgeBlock 10 5179 5 32 := by decide +kernel
  have b7313 : edgeBlock 10 5179 6 0 := joinBlocks b7311 b7312
  have b7314 : edgeBlock 10 5179 6 64 := by decide +kernel
  have b7315 : edgeBlock 10 5179 7 0 := joinBlocks b7313 b7314
  have b7316 : edgeBlock 10 5179 7 128 := by decide +kernel
  have b7317 : edgeBlock 10 5179 8 0 := joinBlocks b7315 b7316
  have b7318 : edgeBlock 10 5179 8 256 := by decide +kernel
  have b7319 : edgeBlock 10 5179 9 0 := joinBlocks b7317 b7318
  have b7320 : passed 11 5179 := fromEdges (by decide +kernel) b7319
  have b7321 : edgeBlock 11 1409 0 0 := fromChild (p := 5179) (by decide +kernel) b7320
  have b7322 : edgeBlock 11 1409 0 1 := by decide +kernel
  have b7323 : edgeBlock 11 1409 1 0 := joinBlocks b7321 b7322
  have b7324 : edgeBlock 11 1409 1 2 := by decide +kernel
  have b7325 : edgeBlock 11 1409 2 0 := joinBlocks b7323 b7324
  have b7326 : edgeBlock 11 1409 2 4 := by decide +kernel
  have b7327 : edgeBlock 11 1409 3 0 := joinBlocks b7325 b7326
  exact b7327

set_option maxHeartbeats 0 in
private theorem grp229 : edgeBlock 12 61 4 0 ∧ edgeBlock 12 61 3 16 ∧ edgeBlock 12 61 2 24 := by
  have b7328 : edgeBlock 11 1409 3 8 := by decide +kernel
  have b7329 : edgeBlock 11 1409 4 0 := joinBlocks grp228 b7328
  have b7330 : edgeBlock 11 1409 4 16 := by decide +kernel
  have b7331 : edgeBlock 11 1409 5 0 := joinBlocks b7329 b7330
  have b7332 : edgeBlock 11 1409 5 32 := by decide +kernel
  have b7333 : edgeBlock 11 1409 6 0 := joinBlocks b7331 b7332
  have b7334 : edgeBlock 11 1409 6 64 := by decide +kernel
  have b7335 : edgeBlock 11 1409 7 0 := joinBlocks b7333 b7334
  have b7336 : edgeBlock 11 1409 7 128 := by decide +kernel
  have b7337 : edgeBlock 11 1409 8 0 := joinBlocks b7335 b7336
  have b7338 : edgeBlock 11 1409 8 256 := by decide +kernel
  have b7339 : edgeBlock 11 1409 9 0 := joinBlocks b7337 b7338
  have b7340 : passed 12 1409 := fromEdges (by decide +kernel) b7339
  have b7341 : edgeBlock 12 61 0 6 := fromChild (p := 1409) (by decide +kernel) b7340
  have b7342 : edgeBlock 12 61 0 7 := fromChild (p := 1801) (by decide +kernel) grp47.2.2.1
  have b7343 : edgeBlock 12 61 1 6 := joinBlocks b7341 b7342
  have b7344 : edgeBlock 12 61 2 4 := joinBlocks grp227.2.1 b7343
  have b7345 : edgeBlock 12 61 3 0 := joinBlocks grp227.1 b7344
  have b7346 : edgeBlock 12 61 3 8 := by decide +kernel
  have b7347 : edgeBlock 12 61 4 0 := joinBlocks b7345 b7346
  have b7348 : edgeBlock 12 61 1 16 := by decide +kernel
  have b7349 : edgeBlock 12 61 0 18 := fromChild (p := 2617) (by decide +kernel) grp200.1
  have b7350 : edgeBlock 12 61 0 19 := by decide +kernel
  have b7351 : edgeBlock 12 61 1 18 := joinBlocks b7349 b7350
  have b7352 : edgeBlock 12 61 2 16 := joinBlocks b7348 b7351
  have b7353 : edgeBlock 12 61 2 20 := by decide +kernel
  have b7354 : edgeBlock 12 61 3 16 := joinBlocks b7352 b7353
  have b7355 : edgeBlock 12 61 0 24 := fromChild (p := 2131) (by decide +kernel) grp217.1
  have b7356 : edgeBlock 12 61 0 25 := by decide +kernel
  have b7357 : edgeBlock 12 61 1 24 := joinBlocks b7355 b7356
  have b7358 : edgeBlock 12 61 1 26 := by decide +kernel
  have b7359 : edgeBlock 12 61 2 24 := joinBlocks b7357 b7358
  exact ⟨b7347, b7354, b7359⟩

set_option maxHeartbeats 0 in
private theorem grp230 : edgeBlock 12 61 11 0 ∧ edgeBlock 12 61 10 2048 ∧ edgeBlock 12 61 10 3072 := by
  have b7360 : edgeBlock 12 61 2 28 := by decide +kernel
  have b7361 : edgeBlock 12 61 3 24 := joinBlocks grp229.2.2 b7360
  have b7362 : edgeBlock 12 61 4 16 := joinBlocks grp229.2.1 b7361
  have b7363 : edgeBlock 12 61 5 0 := joinBlocks grp229.1 b7362
  have b7364 : edgeBlock 12 61 4 32 := by decide +kernel
  have b7365 : edgeBlock 12 61 2 48 := by decide +kernel
  have b7366 : edgeBlock 12 61 2 52 := by decide +kernel
  have b7367 : edgeBlock 12 61 3 48 := joinBlocks b7365 b7366
  have b7368 : edgeBlock 12 61 2 56 := by decide +kernel
  have b7369 : edgeBlock 12 61 2 60 := by decide +kernel
  have b7370 : edgeBlock 12 61 3 56 := joinBlocks b7368 b7369
  have b7371 : edgeBlock 12 61 4 48 := joinBlocks b7367 b7370
  have b7372 : edgeBlock 12 61 5 32 := joinBlocks b7364 b7371
  have b7373 : edgeBlock 12 61 6 0 := joinBlocks b7363 b7372
  have b7374 : edgeBlock 12 61 5 64 := by decide +kernel
  have b7375 : edgeBlock 12 61 5 96 := by decide +kernel
  have b7376 : edgeBlock 12 61 6 64 := joinBlocks b7374 b7375
  have b7377 : edgeBlock 12 61 7 0 := joinBlocks b7373 b7376
  have b7378 : edgeBlock 12 61 7 128 := by decide +kernel
  have b7379 : edgeBlock 12 61 8 0 := joinBlocks b7377 b7378
  have b7380 : edgeBlock 12 61 8 256 := by decide +kernel
  have b7381 : edgeBlock 12 61 9 0 := joinBlocks b7379 b7380
  have b7382 : edgeBlock 12 61 8 512 := by decide +kernel
  have b7383 : edgeBlock 12 61 8 768 := by decide +kernel
  have b7384 : edgeBlock 12 61 9 512 := joinBlocks b7382 b7383
  have b7385 : edgeBlock 12 61 10 0 := joinBlocks b7381 b7384
  have b7386 : edgeBlock 12 61 9 1024 := by decide +kernel
  have b7387 : edgeBlock 12 61 9 1536 := by decide +kernel
  have b7388 : edgeBlock 12 61 10 1024 := joinBlocks b7386 b7387
  have b7389 : edgeBlock 12 61 11 0 := joinBlocks b7385 b7388
  have b7390 : edgeBlock 12 61 10 2048 := by decide +kernel
  have b7391 : edgeBlock 12 61 10 3072 := by decide +kernel
  exact ⟨b7389, b7390, b7391⟩

set_option maxHeartbeats 0 in
private theorem grp231 : seedBlock 3 16 ∧ edgeBlock 12 67 2 0 ∧ edgeBlock 12 67 2 4 := by
  have b7392 : edgeBlock 12 61 11 2048 := joinBlocks grp230.2.1 grp230.2.2
  have b7393 : edgeBlock 12 61 12 0 := joinBlocks grp230.1 b7392
  have b7394 : passed 13 61 := fromEdges (by decide +kernel) b7393
  have b7395 : seedBlock 0 21 := seedFromChild b7394
  have b7396 : seedBlock 1 20 := joinBlocks grp224.1 b7395
  have b7397 : seedBlock 1 22 := by decide +kernel
  have b7398 : seedBlock 2 20 := joinBlocks b7396 b7397
  have b7399 : seedBlock 3 16 := joinBlocks grp218.1 b7398
  have b7400 : edgeBlock 12 67 1 0 := by decide +kernel
  have b7401 : edgeBlock 12 67 0 2 := by decide +kernel
  have b7402 : edgeBlock 11 541 3 0 := by decide +kernel
  have b7403 : edgeBlock 11 541 3 8 := by decide +kernel
  have b7404 : edgeBlock 11 541 4 0 := joinBlocks b7402 b7403
  have b7405 : edgeBlock 11 541 4 16 := by decide +kernel
  have b7406 : edgeBlock 11 541 5 0 := joinBlocks b7404 b7405
  have b7407 : edgeBlock 11 541 4 32 := by decide +kernel
  have b7408 : edgeBlock 11 541 4 48 := by decide +kernel
  have b7409 : edgeBlock 11 541 5 32 := joinBlocks b7407 b7408
  have b7410 : edgeBlock 11 541 6 0 := joinBlocks b7406 b7409
  have b7411 : edgeBlock 11 541 6 64 := by decide +kernel
  have b7412 : edgeBlock 11 541 7 0 := joinBlocks b7410 b7411
  have b7413 : edgeBlock 11 541 7 128 := by decide +kernel
  have b7414 : edgeBlock 11 541 8 0 := joinBlocks b7412 b7413
  have b7415 : edgeBlock 11 541 8 256 := by decide +kernel
  have b7416 : edgeBlock 11 541 9 0 := joinBlocks b7414 b7415
  have b7417 : edgeBlock 11 541 9 512 := by decide +kernel
  have b7418 : edgeBlock 11 541 10 0 := joinBlocks b7416 b7417
  have b7419 : passed 12 541 := fromEdges (by decide +kernel) b7418
  have b7420 : edgeBlock 12 67 0 3 := fromChild (p := 541) (by decide +kernel) b7419
  have b7421 : edgeBlock 12 67 1 2 := joinBlocks b7401 b7420
  have b7422 : edgeBlock 12 67 2 0 := joinBlocks b7400 b7421
  have b7423 : edgeBlock 12 67 2 4 := by decide +kernel
  exact ⟨b7399, b7422, b7423⟩

set_option maxHeartbeats 0 in
private theorem grp232 : edgeBlock 12 67 4 0 ∧ edgeBlock 12 67 4 16 := by
  have b7424 : edgeBlock 12 67 3 0 := joinBlocks grp231.2.1 grp231.2.2
  have b7425 : edgeBlock 12 67 0 8 := by decide +kernel
  have b7426 : edgeBlock 12 67 0 9 := fromChild (p := 1283) (by decide +kernel) grp106.1
  have b7427 : edgeBlock 12 67 1 8 := joinBlocks b7425 b7426
  have b7428 : edgeBlock 12 67 1 10 := by decide +kernel
  have b7429 : edgeBlock 12 67 2 8 := joinBlocks b7427 b7428
  have b7430 : edgeBlock 12 67 1 12 := by decide +kernel
  have b7431 : edgeBlock 12 67 0 14 := by decide +kernel
  have b7432 : edgeBlock 11 2377 6 0 := by decide +kernel
  have b7433 : edgeBlock 11 2377 6 64 := by decide +kernel
  have b7434 : edgeBlock 11 2377 7 0 := joinBlocks b7432 b7433
  have b7435 : edgeBlock 11 2377 7 128 := by decide +kernel
  have b7436 : edgeBlock 11 2377 8 0 := joinBlocks b7434 b7435
  have b7437 : passed 12 2377 := fromEdges (by decide +kernel) b7436
  have b7438 : edgeBlock 12 67 0 15 := fromChild (p := 2377) (by decide +kernel) b7437
  have b7439 : edgeBlock 12 67 1 14 := joinBlocks b7431 b7438
  have b7440 : edgeBlock 12 67 2 12 := joinBlocks b7430 b7439
  have b7441 : edgeBlock 12 67 3 8 := joinBlocks b7429 b7440
  have b7442 : edgeBlock 12 67 4 0 := joinBlocks b7424 b7441
  have b7443 : edgeBlock 12 67 2 16 := by decide +kernel
  have b7444 : edgeBlock 12 67 1 20 := by decide +kernel
  have b7445 : edgeBlock 12 67 1 22 := by decide +kernel
  have b7446 : edgeBlock 12 67 2 20 := joinBlocks b7444 b7445
  have b7447 : edgeBlock 12 67 3 16 := joinBlocks b7443 b7446
  have b7448 : edgeBlock 12 67 1 24 := by decide +kernel
  have b7449 : edgeBlock 12 67 0 26 := by decide +kernel
  have b7450 : edgeBlock 12 67 0 27 := fromChild (p := 2287) (by decide +kernel) grp223.1
  have b7451 : edgeBlock 12 67 1 26 := joinBlocks b7449 b7450
  have b7452 : edgeBlock 12 67 2 24 := joinBlocks b7448 b7451
  have b7453 : edgeBlock 12 67 2 28 := by decide +kernel
  have b7454 : edgeBlock 12 67 3 24 := joinBlocks b7452 b7453
  have b7455 : edgeBlock 12 67 4 16 := joinBlocks b7447 b7454
  exact ⟨b7442, b7455⟩

set_option maxHeartbeats 0 in
private theorem grp233 : seedBlock 1 24 ∧ edgeBlock 11 397 2 0 ∧ edgeBlock 11 397 1 4 ∧ edgeBlock 11 397 0 6 ∧ edgeBlock 10 7639 7 0 ∧ edgeBlock 10 7639 7 128 := by
  have b7456 : edgeBlock 12 67 5 0 := joinBlocks grp232.1 grp232.2
  have b7457 : edgeBlock 12 67 4 32 := by decide +kernel
  have b7458 : edgeBlock 12 67 4 48 := by decide +kernel
  have b7459 : edgeBlock 12 67 5 32 := joinBlocks b7457 b7458
  have b7460 : edgeBlock 12 67 6 0 := joinBlocks b7456 b7459
  have b7461 : edgeBlock 12 67 6 64 := by decide +kernel
  have b7462 : edgeBlock 12 67 7 0 := joinBlocks b7460 b7461
  have b7463 : edgeBlock 12 67 7 128 := by decide +kernel
  have b7464 : edgeBlock 12 67 8 0 := joinBlocks b7462 b7463
  have b7465 : edgeBlock 12 67 8 256 := by decide +kernel
  have b7466 : edgeBlock 12 67 9 0 := joinBlocks b7464 b7465
  have b7467 : edgeBlock 12 67 9 512 := by decide +kernel
  have b7468 : edgeBlock 12 67 10 0 := joinBlocks b7466 b7467
  have b7469 : edgeBlock 12 67 9 1024 := by decide +kernel
  have b7470 : edgeBlock 12 67 9 1536 := by decide +kernel
  have b7471 : edgeBlock 12 67 10 1024 := joinBlocks b7469 b7470
  have b7472 : edgeBlock 12 67 11 0 := joinBlocks b7468 b7471
  have b7473 : passed 13 67 := fromEdges (by decide +kernel) b7472
  have b7474 : seedBlock 0 24 := seedFromChild b7473
  have b7475 : seedBlock 0 25 := by decide +kernel
  have b7476 : seedBlock 1 24 := joinBlocks b7474 b7475
  have b7477 : edgeBlock 11 397 2 0 := by decide +kernel
  have b7478 : edgeBlock 11 397 1 4 := by decide +kernel
  have b7479 : edgeBlock 11 397 0 6 := by decide +kernel
  have b7480 : edgeBlock 10 7639 4 0 := by decide +kernel
  have b7481 : edgeBlock 10 7639 4 16 := by decide +kernel
  have b7482 : edgeBlock 10 7639 5 0 := joinBlocks b7480 b7481
  have b7483 : edgeBlock 10 7639 5 32 := by decide +kernel
  have b7484 : edgeBlock 10 7639 6 0 := joinBlocks b7482 b7483
  have b7485 : edgeBlock 10 7639 6 64 := by decide +kernel
  have b7486 : edgeBlock 10 7639 7 0 := joinBlocks b7484 b7485
  have b7487 : edgeBlock 10 7639 7 128 := by decide +kernel
  exact ⟨b7476, b7477, b7478, b7479, b7486, b7487⟩

set_option maxHeartbeats 0 in
private theorem grp234 : edgeBlock 11 397 8 0 := by
  have b7488 : edgeBlock 10 7639 8 0 := joinBlocks grp233.2.2.2.2.1 grp233.2.2.2.2.2
  have b7489 : edgeBlock 10 7639 8 256 := by decide +kernel
  have b7490 : edgeBlock 10 7639 9 0 := joinBlocks b7488 b7489
  have b7491 : passed 11 7639 := fromEdges (by decide +kernel) b7490
  have b7492 : edgeBlock 11 397 0 7 := fromChild (p := 7639) (by decide +kernel) b7491
  have b7493 : edgeBlock 11 397 1 6 := joinBlocks grp233.2.2.2.1 b7492
  have b7494 : edgeBlock 11 397 2 4 := joinBlocks grp233.2.2.1 b7493
  have b7495 : edgeBlock 11 397 3 0 := joinBlocks grp233.2.1 b7494
  have b7496 : edgeBlock 11 397 1 8 := by decide +kernel
  have b7497 : edgeBlock 10 10457 6 0 := by decide +kernel
  have b7498 : edgeBlock 10 10457 6 64 := by decide +kernel
  have b7499 : edgeBlock 10 10457 7 0 := joinBlocks b7497 b7498
  have b7500 : edgeBlock 10 10457 7 128 := by decide +kernel
  have b7501 : edgeBlock 10 10457 8 0 := joinBlocks b7499 b7500
  have b7502 : passed 11 10457 := fromEdges (by decide +kernel) b7501
  have b7503 : edgeBlock 11 397 0 10 := fromChild (p := 10457) (by decide +kernel) b7502
  have b7504 : edgeBlock 11 397 0 11 := by decide +kernel
  have b7505 : edgeBlock 11 397 1 10 := joinBlocks b7503 b7504
  have b7506 : edgeBlock 11 397 2 8 := joinBlocks b7496 b7505
  have b7507 : edgeBlock 11 397 2 12 := by decide +kernel
  have b7508 : edgeBlock 11 397 3 8 := joinBlocks b7506 b7507
  have b7509 : edgeBlock 11 397 4 0 := joinBlocks b7495 b7508
  have b7510 : edgeBlock 11 397 3 16 := by decide +kernel
  have b7511 : edgeBlock 11 397 3 24 := by decide +kernel
  have b7512 : edgeBlock 11 397 4 16 := joinBlocks b7510 b7511
  have b7513 : edgeBlock 11 397 5 0 := joinBlocks b7509 b7512
  have b7514 : edgeBlock 11 397 5 32 := by decide +kernel
  have b7515 : edgeBlock 11 397 6 0 := joinBlocks b7513 b7514
  have b7516 : edgeBlock 11 397 6 64 := by decide +kernel
  have b7517 : edgeBlock 11 397 7 0 := joinBlocks b7515 b7516
  have b7518 : edgeBlock 11 397 7 128 := by decide +kernel
  have b7519 : edgeBlock 11 397 8 0 := joinBlocks b7517 b7518
  exact b7519

set_option maxHeartbeats 0 in
private theorem grp235 : edgeBlock 12 71 4 0 := by
  have b7520 : edgeBlock 11 397 8 256 := by decide +kernel
  have b7521 : edgeBlock 11 397 9 0 := joinBlocks grp234 b7520
  have b7522 : edgeBlock 11 397 9 512 := by decide +kernel
  have b7523 : edgeBlock 11 397 10 0 := joinBlocks b7521 b7522
  have b7524 : edgeBlock 11 397 10 1024 := by decide +kernel
  have b7525 : edgeBlock 11 397 11 0 := joinBlocks b7523 b7524
  have b7526 : passed 12 397 := fromEdges (by decide +kernel) b7525
  have b7527 : edgeBlock 12 71 0 0 := fromChild (p := 397) (by decide +kernel) b7526
  have b7528 : edgeBlock 12 71 0 1 := by decide +kernel
  have b7529 : edgeBlock 12 71 1 0 := joinBlocks b7527 b7528
  have b7530 : edgeBlock 12 71 1 2 := by decide +kernel
  have b7531 : edgeBlock 12 71 2 0 := joinBlocks b7529 b7530
  have b7532 : edgeBlock 12 71 1 4 := by decide +kernel
  have b7533 : edgeBlock 12 71 0 6 := by decide +kernel
  have b7534 : edgeBlock 12 71 0 7 := fromChild (p := 1301) (by decide +kernel) grp48.2.1
  have b7535 : edgeBlock 12 71 1 6 := joinBlocks b7533 b7534
  have b7536 : edgeBlock 12 71 2 4 := joinBlocks b7532 b7535
  have b7537 : edgeBlock 12 71 3 0 := joinBlocks b7531 b7536
  have b7538 : edgeBlock 12 71 1 8 := by decide +kernel
  have b7539 : edgeBlock 11 1979 7 0 := by decide +kernel
  have b7540 : edgeBlock 11 1979 7 128 := by decide +kernel
  have b7541 : edgeBlock 11 1979 8 0 := joinBlocks b7539 b7540
  have b7542 : edgeBlock 11 1979 8 256 := by decide +kernel
  have b7543 : edgeBlock 11 1979 9 0 := joinBlocks b7541 b7542
  have b7544 : passed 12 1979 := fromEdges (by decide +kernel) b7543
  have b7545 : edgeBlock 12 71 0 10 := fromChild (p := 1979) (by decide +kernel) b7544
  have b7546 : edgeBlock 12 71 0 11 := by decide +kernel
  have b7547 : edgeBlock 12 71 1 10 := joinBlocks b7545 b7546
  have b7548 : edgeBlock 12 71 2 8 := joinBlocks b7538 b7547
  have b7549 : edgeBlock 12 71 2 12 := by decide +kernel
  have b7550 : edgeBlock 12 71 3 8 := joinBlocks b7548 b7549
  have b7551 : edgeBlock 12 71 4 0 := joinBlocks b7537 b7550
  exact b7551

set_option maxHeartbeats 0 in
private theorem grp236 : seedBlock 0 26 ∧ edgeBlock 12 73 1 0 ∧ edgeBlock 12 73 0 2 ∧ edgeBlock 11 787 2 0 ∧ edgeBlock 11 787 1 4 ∧ edgeBlock 11 787 0 6 ∧ edgeBlock 10 9623 7 0 := by
  have b7552 : edgeBlock 12 71 1 16 := by decide +kernel
  have b7553 : edgeBlock 12 71 1 18 := by decide +kernel
  have b7554 : edgeBlock 12 71 2 16 := joinBlocks b7552 b7553
  have b7555 : edgeBlock 12 71 2 20 := by decide +kernel
  have b7556 : edgeBlock 12 71 3 16 := joinBlocks b7554 b7555
  have b7557 : edgeBlock 12 71 3 24 := by decide +kernel
  have b7558 : edgeBlock 12 71 4 16 := joinBlocks b7556 b7557
  have b7559 : edgeBlock 12 71 5 0 := joinBlocks grp235 b7558
  have b7560 : edgeBlock 12 71 5 32 := by decide +kernel
  have b7561 : edgeBlock 12 71 6 0 := joinBlocks b7559 b7560
  have b7562 : edgeBlock 12 71 5 64 := by decide +kernel
  have b7563 : edgeBlock 12 71 5 96 := by decide +kernel
  have b7564 : edgeBlock 12 71 6 64 := joinBlocks b7562 b7563
  have b7565 : edgeBlock 12 71 7 0 := joinBlocks b7561 b7564
  have b7566 : edgeBlock 12 71 7 128 := by decide +kernel
  have b7567 : edgeBlock 12 71 8 0 := joinBlocks b7565 b7566
  have b7568 : edgeBlock 12 71 8 256 := by decide +kernel
  have b7569 : edgeBlock 12 71 9 0 := joinBlocks b7567 b7568
  have b7570 : edgeBlock 12 71 9 512 := by decide +kernel
  have b7571 : edgeBlock 12 71 10 0 := joinBlocks b7569 b7570
  have b7572 : edgeBlock 12 71 9 1024 := by decide +kernel
  have b7573 : edgeBlock 12 71 9 1536 := by decide +kernel
  have b7574 : edgeBlock 12 71 10 1024 := joinBlocks b7572 b7573
  have b7575 : edgeBlock 12 71 11 0 := joinBlocks b7571 b7574
  have b7576 : passed 13 71 := fromEdges (by decide +kernel) b7575
  have b7577 : seedBlock 0 26 := seedFromChild b7576
  have b7578 : edgeBlock 12 73 1 0 := by decide +kernel
  have b7579 : edgeBlock 12 73 0 2 := by decide +kernel
  have b7580 : edgeBlock 11 787 2 0 := by decide +kernel
  have b7581 : edgeBlock 11 787 1 4 := by decide +kernel
  have b7582 : edgeBlock 11 787 0 6 := by decide +kernel
  have b7583 : edgeBlock 10 9623 7 0 := by decide +kernel
  exact ⟨b7577, b7578, b7579, b7580, b7581, b7582, b7583⟩

set_option maxHeartbeats 0 in
private theorem grp237 : edgeBlock 12 73 3 0 ∧ edgeBlock 12 73 1 8 ∧ edgeBlock 11 1063 4 0 ∧ edgeBlock 11 1063 4 16 := by
  have b7584 : edgeBlock 10 9623 7 128 := by decide +kernel
  have b7585 : edgeBlock 10 9623 8 0 := joinBlocks grp236.2.2.2.2.2.2 b7584
  have b7586 : passed 11 9623 := fromEdges (by decide +kernel) b7585
  have b7587 : edgeBlock 11 787 0 7 := fromChild (p := 9623) (by decide +kernel) b7586
  have b7588 : edgeBlock 11 787 1 6 := joinBlocks grp236.2.2.2.2.2.1 b7587
  have b7589 : edgeBlock 11 787 2 4 := joinBlocks grp236.2.2.2.2.1 b7588
  have b7590 : edgeBlock 11 787 3 0 := joinBlocks grp236.2.2.2.1 b7589
  have b7591 : edgeBlock 11 787 3 8 := by decide +kernel
  have b7592 : edgeBlock 11 787 4 0 := joinBlocks b7590 b7591
  have b7593 : edgeBlock 11 787 4 16 := by decide +kernel
  have b7594 : edgeBlock 11 787 5 0 := joinBlocks b7592 b7593
  have b7595 : edgeBlock 11 787 5 32 := by decide +kernel
  have b7596 : edgeBlock 11 787 6 0 := joinBlocks b7594 b7595
  have b7597 : edgeBlock 11 787 6 64 := by decide +kernel
  have b7598 : edgeBlock 11 787 7 0 := joinBlocks b7596 b7597
  have b7599 : edgeBlock 11 787 7 128 := by decide +kernel
  have b7600 : edgeBlock 11 787 8 0 := joinBlocks b7598 b7599
  have b7601 : edgeBlock 11 787 8 256 := by decide +kernel
  have b7602 : edgeBlock 11 787 9 0 := joinBlocks b7600 b7601
  have b7603 : edgeBlock 11 787 9 512 := by decide +kernel
  have b7604 : edgeBlock 11 787 10 0 := joinBlocks b7602 b7603
  have b7605 : passed 12 787 := fromEdges (by decide +kernel) b7604
  have b7606 : edgeBlock 12 73 0 3 := fromChild (p := 787) (by decide +kernel) b7605
  have b7607 : edgeBlock 12 73 1 2 := joinBlocks grp236.2.2.1 b7606
  have b7608 : edgeBlock 12 73 2 0 := joinBlocks grp236.2.1 b7607
  have b7609 : edgeBlock 12 73 2 4 := by decide +kernel
  have b7610 : edgeBlock 12 73 3 0 := joinBlocks b7608 b7609
  have b7611 : edgeBlock 12 73 0 8 := by decide +kernel
  have b7612 : edgeBlock 12 73 0 9 := fromChild (p := 1931) (by decide +kernel) grp107.2.1
  have b7613 : edgeBlock 12 73 1 8 := joinBlocks b7611 b7612
  have b7614 : edgeBlock 11 1063 4 0 := by decide +kernel
  have b7615 : edgeBlock 11 1063 4 16 := by decide +kernel
  exact ⟨b7610, b7613, b7614, b7615⟩

set_option maxHeartbeats 0 in
private theorem grp238 : edgeBlock 12 73 6 0 ∧ edgeBlock 12 73 5 64 := by
  have b7616 : edgeBlock 11 1063 5 0 := joinBlocks grp237.2.2.1 grp237.2.2.2
  have b7617 : edgeBlock 11 1063 5 32 := by decide +kernel
  have b7618 : edgeBlock 11 1063 6 0 := joinBlocks b7616 b7617
  have b7619 : edgeBlock 11 1063 6 64 := by decide +kernel
  have b7620 : edgeBlock 11 1063 7 0 := joinBlocks b7618 b7619
  have b7621 : edgeBlock 11 1063 7 128 := by decide +kernel
  have b7622 : edgeBlock 11 1063 8 0 := joinBlocks b7620 b7621
  have b7623 : edgeBlock 11 1063 8 256 := by decide +kernel
  have b7624 : edgeBlock 11 1063 9 0 := joinBlocks b7622 b7623
  have b7625 : passed 12 1063 := fromEdges (by decide +kernel) b7624
  have b7626 : edgeBlock 12 73 0 10 := fromChild (p := 1063) (by decide +kernel) b7625
  have b7627 : edgeBlock 12 73 0 11 := by decide +kernel
  have b7628 : edgeBlock 12 73 1 10 := joinBlocks b7626 b7627
  have b7629 : edgeBlock 12 73 2 8 := joinBlocks grp237.2.1 b7628
  have b7630 : edgeBlock 12 73 2 12 := by decide +kernel
  have b7631 : edgeBlock 12 73 3 8 := joinBlocks b7629 b7630
  have b7632 : edgeBlock 12 73 4 0 := joinBlocks grp237.1 b7631
  have b7633 : edgeBlock 12 73 1 16 := by decide +kernel
  have b7634 : edgeBlock 12 73 0 18 := fromChild (p := 2269) (by decide +kernel) grp201.1
  have b7635 : edgeBlock 12 73 0 19 := by decide +kernel
  have b7636 : edgeBlock 12 73 1 18 := joinBlocks b7634 b7635
  have b7637 : edgeBlock 12 73 2 16 := joinBlocks b7633 b7636
  have b7638 : edgeBlock 12 73 2 20 := by decide +kernel
  have b7639 : edgeBlock 12 73 3 16 := joinBlocks b7637 b7638
  have b7640 : edgeBlock 12 73 3 24 := by decide +kernel
  have b7641 : edgeBlock 12 73 4 16 := joinBlocks b7639 b7640
  have b7642 : edgeBlock 12 73 5 0 := joinBlocks b7632 b7641
  have b7643 : edgeBlock 12 73 4 32 := by decide +kernel
  have b7644 : edgeBlock 12 73 4 48 := by decide +kernel
  have b7645 : edgeBlock 12 73 5 32 := joinBlocks b7643 b7644
  have b7646 : edgeBlock 12 73 6 0 := joinBlocks b7642 b7645
  have b7647 : edgeBlock 12 73 5 64 := by decide +kernel
  exact ⟨b7646, b7647⟩

set_option maxHeartbeats 0 in
private theorem grp239 : seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 11 419 0 0 ∧ edgeBlock 9 8539 1 0 ∧ edgeBlock 9 8539 0 2 ∧ edgeBlock 8 77549 2 0 ∧ edgeBlock 8 77549 0 4 ∧ edgeBlock 8 77549 0 5 := by
  have b7648 : edgeBlock 12 73 5 96 := by decide +kernel
  have b7649 : edgeBlock 12 73 6 64 := joinBlocks grp238.2 b7648
  have b7650 : edgeBlock 12 73 7 0 := joinBlocks grp238.1 b7649
  have b7651 : edgeBlock 12 73 7 128 := by decide +kernel
  have b7652 : edgeBlock 12 73 8 0 := joinBlocks b7650 b7651
  have b7653 : edgeBlock 12 73 8 256 := by decide +kernel
  have b7654 : edgeBlock 12 73 9 0 := joinBlocks b7652 b7653
  have b7655 : edgeBlock 12 73 9 512 := by decide +kernel
  have b7656 : edgeBlock 12 73 10 0 := joinBlocks b7654 b7655
  have b7657 : edgeBlock 12 73 10 1024 := by decide +kernel
  have b7658 : edgeBlock 12 73 11 0 := joinBlocks b7656 b7657
  have b7659 : passed 13 73 := fromEdges (by decide +kernel) b7658
  have b7660 : seedBlock 0 27 := seedFromChild b7659
  have b7661 : seedBlock 1 26 := joinBlocks grp236.1 b7660
  have b7662 : seedBlock 2 24 := joinBlocks grp233.1 b7661
  have b7663 : seedBlock 1 28 := by decide +kernel
  have b7664 : edgeBlock 11 419 0 0 := by decide +kernel
  have b7665 : edgeBlock 9 8539 1 0 := by decide +kernel
  have b7666 : edgeBlock 9 8539 0 2 := by decide +kernel
  have b7667 : edgeBlock 8 77549 2 0 := by decide +kernel
  have b7668 : edgeBlock 7 590959 4 0 := by decide +kernel
  have b7669 : edgeBlock 7 590959 4 16 := by decide +kernel
  have b7670 : edgeBlock 7 590959 5 0 := joinBlocks b7668 b7669
  have b7671 : edgeBlock 7 590959 5 32 := by decide +kernel
  have b7672 : edgeBlock 7 590959 6 0 := joinBlocks b7670 b7671
  have b7673 : edgeBlock 7 590959 6 64 := by decide +kernel
  have b7674 : edgeBlock 7 590959 7 0 := joinBlocks b7672 b7673
  have b7675 : edgeBlock 7 590959 7 128 := by decide +kernel
  have b7676 : edgeBlock 7 590959 8 0 := joinBlocks b7674 b7675
  have b7677 : passed 8 590959 := fromEdges (by decide +kernel) b7676
  have b7678 : edgeBlock 8 77549 0 4 := fromChild (p := 590959) (by decide +kernel) b7677
  have b7679 : edgeBlock 8 77549 0 5 := by decide +kernel
  exact ⟨b7662, b7663, b7664, b7665, b7666, b7667, b7678, b7679⟩

set_option maxHeartbeats 0 in
private theorem grp240 : edgeBlock 9 8539 4 0 := by
  have b7680 : edgeBlock 8 77549 1 4 := joinBlocks grp239.2.2.2.2.2.2.1 grp239.2.2.2.2.2.2.2
  have b7681 : edgeBlock 8 77549 1 6 := by decide +kernel
  have b7682 : edgeBlock 8 77549 2 4 := joinBlocks b7680 b7681
  have b7683 : edgeBlock 8 77549 3 0 := joinBlocks grp239.2.2.2.2.2.1 b7682
  have b7684 : edgeBlock 8 77549 3 8 := by decide +kernel
  have b7685 : edgeBlock 8 77549 4 0 := joinBlocks b7683 b7684
  have b7686 : edgeBlock 8 77549 4 16 := by decide +kernel
  have b7687 : edgeBlock 8 77549 5 0 := joinBlocks b7685 b7686
  have b7688 : edgeBlock 8 77549 5 32 := by decide +kernel
  have b7689 : edgeBlock 8 77549 6 0 := joinBlocks b7687 b7688
  have b7690 : edgeBlock 8 77549 6 64 := by decide +kernel
  have b7691 : edgeBlock 8 77549 7 0 := joinBlocks b7689 b7690
  have b7692 : edgeBlock 8 77549 7 128 := by decide +kernel
  have b7693 : edgeBlock 8 77549 8 0 := joinBlocks b7691 b7692
  have b7694 : edgeBlock 8 77549 8 256 := by decide +kernel
  have b7695 : edgeBlock 8 77549 9 0 := joinBlocks b7693 b7694
  have b7696 : passed 9 77549 := fromEdges (by decide +kernel) b7695
  have b7697 : edgeBlock 9 8539 0 3 := fromChild (p := 77549) (by decide +kernel) b7696
  have b7698 : edgeBlock 9 8539 1 2 := joinBlocks grp239.2.2.2.2.1 b7697
  have b7699 : edgeBlock 9 8539 2 0 := joinBlocks grp239.2.2.2.1 b7698
  have b7700 : edgeBlock 9 8539 1 4 := by decide +kernel
  have b7701 : edgeBlock 9 8539 0 6 := by decide +kernel
  have b7702 : edgeBlock 8 134777 7 0 := by decide +kernel
  have b7703 : edgeBlock 8 134777 7 128 := by decide +kernel
  have b7704 : edgeBlock 8 134777 8 0 := joinBlocks b7702 b7703
  have b7705 : passed 9 134777 := fromEdges (by decide +kernel) b7704
  have b7706 : edgeBlock 9 8539 0 7 := fromChild (p := 134777) (by decide +kernel) b7705
  have b7707 : edgeBlock 9 8539 1 6 := joinBlocks b7701 b7706
  have b7708 : edgeBlock 9 8539 2 4 := joinBlocks b7700 b7707
  have b7709 : edgeBlock 9 8539 3 0 := joinBlocks b7699 b7708
  have b7710 : edgeBlock 9 8539 3 8 := by decide +kernel
  have b7711 : edgeBlock 9 8539 4 0 := joinBlocks b7709 b7710
  exact b7711

set_option maxHeartbeats 0 in
private theorem grp241 : edgeBlock 10 2797 1 0 ∧ edgeBlock 10 2797 0 2 ∧ edgeBlock 10 2797 0 3 := by
  have b7712 : edgeBlock 9 8539 4 16 := by decide +kernel
  have b7713 : edgeBlock 9 8539 5 0 := joinBlocks grp240 b7712
  have b7714 : edgeBlock 9 8539 5 32 := by decide +kernel
  have b7715 : edgeBlock 9 8539 6 0 := joinBlocks b7713 b7714
  have b7716 : edgeBlock 9 8539 6 64 := by decide +kernel
  have b7717 : edgeBlock 9 8539 7 0 := joinBlocks b7715 b7716
  have b7718 : edgeBlock 9 8539 7 128 := by decide +kernel
  have b7719 : edgeBlock 9 8539 8 0 := joinBlocks b7717 b7718
  have b7720 : edgeBlock 9 8539 8 256 := by decide +kernel
  have b7721 : edgeBlock 9 8539 9 0 := joinBlocks b7719 b7720
  have b7722 : edgeBlock 9 8539 9 512 := by decide +kernel
  have b7723 : edgeBlock 9 8539 10 0 := joinBlocks b7721 b7722
  have b7724 : passed 10 8539 := fromEdges (by decide +kernel) b7723
  have b7725 : edgeBlock 10 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b7724
  have b7726 : edgeBlock 10 2797 0 1 := by decide +kernel
  have b7727 : edgeBlock 10 2797 1 0 := joinBlocks b7725 b7726
  have b7728 : edgeBlock 10 2797 0 2 := by decide +kernel
  have b7729 : edgeBlock 9 31247 3 0 := by decide +kernel
  have b7730 : edgeBlock 9 31247 3 8 := by decide +kernel
  have b7731 : edgeBlock 9 31247 4 0 := joinBlocks b7729 b7730
  have b7732 : edgeBlock 9 31247 4 16 := by decide +kernel
  have b7733 : edgeBlock 9 31247 5 0 := joinBlocks b7731 b7732
  have b7734 : edgeBlock 9 31247 5 32 := by decide +kernel
  have b7735 : edgeBlock 9 31247 6 0 := joinBlocks b7733 b7734
  have b7736 : edgeBlock 9 31247 6 64 := by decide +kernel
  have b7737 : edgeBlock 9 31247 7 0 := joinBlocks b7735 b7736
  have b7738 : edgeBlock 9 31247 7 128 := by decide +kernel
  have b7739 : edgeBlock 9 31247 8 0 := joinBlocks b7737 b7738
  have b7740 : edgeBlock 9 31247 8 256 := by decide +kernel
  have b7741 : edgeBlock 9 31247 9 0 := joinBlocks b7739 b7740
  have b7742 : passed 10 31247 := fromEdges (by decide +kernel) b7741
  have b7743 : edgeBlock 10 2797 0 3 := fromChild (p := 31247) (by decide +kernel) b7742
  exact ⟨b7727, b7728, b7743⟩

set_option maxHeartbeats 0 in
private theorem grp242 : edgeBlock 11 419 2 0 ∧ edgeBlock 9 38321 7 0 := by
  have b7744 : edgeBlock 10 2797 1 2 := joinBlocks grp241.2.1 grp241.2.2
  have b7745 : edgeBlock 10 2797 2 0 := joinBlocks grp241.1 b7744
  have b7746 : edgeBlock 10 2797 2 4 := by decide +kernel
  have b7747 : edgeBlock 10 2797 3 0 := joinBlocks b7745 b7746
  have b7748 : edgeBlock 10 2797 3 8 := by decide +kernel
  have b7749 : edgeBlock 10 2797 4 0 := joinBlocks b7747 b7748
  have b7750 : edgeBlock 10 2797 1 16 := by decide +kernel
  have b7751 : edgeBlock 10 2797 1 18 := by decide +kernel
  have b7752 : edgeBlock 10 2797 2 16 := joinBlocks b7750 b7751
  have b7753 : edgeBlock 10 2797 2 20 := by decide +kernel
  have b7754 : edgeBlock 10 2797 3 16 := joinBlocks b7752 b7753
  have b7755 : edgeBlock 10 2797 3 24 := by decide +kernel
  have b7756 : edgeBlock 10 2797 4 16 := joinBlocks b7754 b7755
  have b7757 : edgeBlock 10 2797 5 0 := joinBlocks b7749 b7756
  have b7758 : edgeBlock 10 2797 5 32 := by decide +kernel
  have b7759 : edgeBlock 10 2797 6 0 := joinBlocks b7757 b7758
  have b7760 : edgeBlock 10 2797 6 64 := by decide +kernel
  have b7761 : edgeBlock 10 2797 7 0 := joinBlocks b7759 b7760
  have b7762 : edgeBlock 10 2797 7 128 := by decide +kernel
  have b7763 : edgeBlock 10 2797 8 0 := joinBlocks b7761 b7762
  have b7764 : edgeBlock 10 2797 8 256 := by decide +kernel
  have b7765 : edgeBlock 10 2797 9 0 := joinBlocks b7763 b7764
  have b7766 : edgeBlock 10 2797 9 512 := by decide +kernel
  have b7767 : edgeBlock 10 2797 10 0 := joinBlocks b7765 b7766
  have b7768 : passed 11 2797 := fromEdges (by decide +kernel) b7767
  have b7769 : edgeBlock 11 419 0 1 := fromChild (p := 2797) (by decide +kernel) b7768
  have b7770 : edgeBlock 11 419 1 0 := joinBlocks grp239.2.2.1 b7769
  have b7771 : edgeBlock 11 419 1 2 := by decide +kernel
  have b7772 : edgeBlock 11 419 2 0 := joinBlocks b7770 b7771
  have b7773 : edgeBlock 9 38321 6 0 := by decide +kernel
  have b7774 : edgeBlock 9 38321 6 64 := by decide +kernel
  have b7775 : edgeBlock 9 38321 7 0 := joinBlocks b7773 b7774
  exact ⟨b7772, b7775⟩

set_option maxHeartbeats 0 in
private theorem grp243 : edgeBlock 11 419 4 0 ∧ edgeBlock 11 419 4 16 := by
  have b7776 : edgeBlock 9 38321 7 128 := by decide +kernel
  have b7777 : edgeBlock 9 38321 8 0 := joinBlocks grp242.2 b7776
  have b7778 : passed 10 38321 := fromEdges (by decide +kernel) b7777
  have b7779 : edgeBlock 10 7253 0 0 := fromChild (p := 38321) (by decide +kernel) b7778
  have b7780 : edgeBlock 10 7253 0 1 := by decide +kernel
  have b7781 : edgeBlock 10 7253 1 0 := joinBlocks b7779 b7780
  have b7782 : edgeBlock 10 7253 1 2 := by decide +kernel
  have b7783 : edgeBlock 10 7253 2 0 := joinBlocks b7781 b7782
  have b7784 : edgeBlock 10 7253 2 4 := by decide +kernel
  have b7785 : edgeBlock 10 7253 3 0 := joinBlocks b7783 b7784
  have b7786 : edgeBlock 10 7253 3 8 := by decide +kernel
  have b7787 : edgeBlock 10 7253 4 0 := joinBlocks b7785 b7786
  have b7788 : edgeBlock 10 7253 4 16 := by decide +kernel
  have b7789 : edgeBlock 10 7253 5 0 := joinBlocks b7787 b7788
  have b7790 : edgeBlock 10 7253 5 32 := by decide +kernel
  have b7791 : edgeBlock 10 7253 6 0 := joinBlocks b7789 b7790
  have b7792 : edgeBlock 10 7253 6 64 := by decide +kernel
  have b7793 : edgeBlock 10 7253 7 0 := joinBlocks b7791 b7792
  have b7794 : edgeBlock 10 7253 7 128 := by decide +kernel
  have b7795 : edgeBlock 10 7253 8 0 := joinBlocks b7793 b7794
  have b7796 : edgeBlock 10 7253 8 256 := by decide +kernel
  have b7797 : edgeBlock 10 7253 9 0 := joinBlocks b7795 b7796
  have b7798 : passed 11 7253 := fromEdges (by decide +kernel) b7797
  have b7799 : edgeBlock 11 419 0 4 := fromChild (p := 7253) (by decide +kernel) b7798
  have b7800 : edgeBlock 11 419 0 5 := by decide +kernel
  have b7801 : edgeBlock 11 419 1 4 := joinBlocks b7799 b7800
  have b7802 : edgeBlock 11 419 1 6 := by decide +kernel
  have b7803 : edgeBlock 11 419 2 4 := joinBlocks b7801 b7802
  have b7804 : edgeBlock 11 419 3 0 := joinBlocks grp242.1 b7803
  have b7805 : edgeBlock 11 419 3 8 := by decide +kernel
  have b7806 : edgeBlock 11 419 4 0 := joinBlocks b7804 b7805
  have b7807 : edgeBlock 11 419 4 16 := by decide +kernel
  exact ⟨b7806, b7807⟩

set_option maxHeartbeats 0 in
private theorem grp244 : edgeBlock 12 79 0 0 ∧ edgeBlock 11 593 4 0 := by
  have b7808 : edgeBlock 11 419 5 0 := joinBlocks grp243.1 grp243.2
  have b7809 : edgeBlock 11 419 5 32 := by decide +kernel
  have b7810 : edgeBlock 11 419 6 0 := joinBlocks b7808 b7809
  have b7811 : edgeBlock 11 419 6 64 := by decide +kernel
  have b7812 : edgeBlock 11 419 7 0 := joinBlocks b7810 b7811
  have b7813 : edgeBlock 11 419 7 128 := by decide +kernel
  have b7814 : edgeBlock 11 419 8 0 := joinBlocks b7812 b7813
  have b7815 : edgeBlock 11 419 8 256 := by decide +kernel
  have b7816 : edgeBlock 11 419 9 0 := joinBlocks b7814 b7815
  have b7817 : edgeBlock 11 419 9 512 := by decide +kernel
  have b7818 : edgeBlock 11 419 10 0 := joinBlocks b7816 b7817
  have b7819 : edgeBlock 11 419 10 1024 := by decide +kernel
  have b7820 : edgeBlock 11 419 11 0 := joinBlocks b7818 b7819
  have b7821 : passed 12 419 := fromEdges (by decide +kernel) b7820
  have b7822 : edgeBlock 12 79 0 0 := fromChild (p := 419) (by decide +kernel) b7821
  have b7823 : edgeBlock 11 593 2 0 := by decide +kernel
  have b7824 : edgeBlock 10 5903 6 0 := by decide +kernel
  have b7825 : edgeBlock 10 5903 6 64 := by decide +kernel
  have b7826 : edgeBlock 10 5903 7 0 := joinBlocks b7824 b7825
  have b7827 : edgeBlock 10 5903 7 128 := by decide +kernel
  have b7828 : edgeBlock 10 5903 8 0 := joinBlocks b7826 b7827
  have b7829 : edgeBlock 10 5903 8 256 := by decide +kernel
  have b7830 : edgeBlock 10 5903 9 0 := joinBlocks b7828 b7829
  have b7831 : passed 11 5903 := fromEdges (by decide +kernel) b7830
  have b7832 : edgeBlock 11 593 0 4 := fromChild (p := 5903) (by decide +kernel) b7831
  have b7833 : edgeBlock 11 593 0 5 := by decide +kernel
  have b7834 : edgeBlock 11 593 1 4 := joinBlocks b7832 b7833
  have b7835 : edgeBlock 11 593 1 6 := by decide +kernel
  have b7836 : edgeBlock 11 593 2 4 := joinBlocks b7834 b7835
  have b7837 : edgeBlock 11 593 3 0 := joinBlocks b7823 b7836
  have b7838 : edgeBlock 11 593 3 8 := by decide +kernel
  have b7839 : edgeBlock 11 593 4 0 := joinBlocks b7837 b7838
  exact ⟨b7822, b7839⟩

set_option maxHeartbeats 0 in
private theorem grp245 : edgeBlock 12 79 5 0 ∧ edgeBlock 12 79 4 32 := by
  have b7840 : edgeBlock 11 593 4 16 := by decide +kernel
  have b7841 : edgeBlock 11 593 5 0 := joinBlocks grp244.2 b7840
  have b7842 : edgeBlock 11 593 5 32 := by decide +kernel
  have b7843 : edgeBlock 11 593 6 0 := joinBlocks b7841 b7842
  have b7844 : edgeBlock 11 593 6 64 := by decide +kernel
  have b7845 : edgeBlock 11 593 7 0 := joinBlocks b7843 b7844
  have b7846 : edgeBlock 11 593 7 128 := by decide +kernel
  have b7847 : edgeBlock 11 593 8 0 := joinBlocks b7845 b7846
  have b7848 : edgeBlock 11 593 8 256 := by decide +kernel
  have b7849 : edgeBlock 11 593 9 0 := joinBlocks b7847 b7848
  have b7850 : edgeBlock 11 593 9 512 := by decide +kernel
  have b7851 : edgeBlock 11 593 10 0 := joinBlocks b7849 b7850
  have b7852 : passed 12 593 := fromEdges (by decide +kernel) b7851
  have b7853 : edgeBlock 12 79 0 1 := fromChild (p := 593) (by decide +kernel) b7852
  have b7854 : edgeBlock 12 79 1 0 := joinBlocks grp244.1 b7853
  have b7855 : edgeBlock 12 79 1 2 := by decide +kernel
  have b7856 : edgeBlock 12 79 2 0 := joinBlocks b7854 b7855
  have b7857 : edgeBlock 12 79 2 4 := by decide +kernel
  have b7858 : edgeBlock 12 79 3 0 := joinBlocks b7856 b7857
  have b7859 : edgeBlock 12 79 0 8 := by decide +kernel
  have b7860 : edgeBlock 12 79 0 9 := fromChild (p := 1223) (by decide +kernel) grp108.1
  have b7861 : edgeBlock 12 79 1 8 := joinBlocks b7859 b7860
  have b7862 : edgeBlock 12 79 1 10 := by decide +kernel
  have b7863 : edgeBlock 12 79 2 8 := joinBlocks b7861 b7862
  have b7864 : edgeBlock 12 79 2 12 := by decide +kernel
  have b7865 : edgeBlock 12 79 3 8 := joinBlocks b7863 b7864
  have b7866 : edgeBlock 12 79 4 0 := joinBlocks b7858 b7865
  have b7867 : edgeBlock 12 79 4 16 := by decide +kernel
  have b7868 : edgeBlock 12 79 5 0 := joinBlocks b7866 b7867
  have b7869 : edgeBlock 12 79 3 32 := by decide +kernel
  have b7870 : edgeBlock 12 79 3 40 := by decide +kernel
  have b7871 : edgeBlock 12 79 4 32 := joinBlocks b7869 b7870
  exact ⟨b7868, b7871⟩

set_option maxHeartbeats 0 in
private theorem grp246 : seedBlock 5 0 ∧ edgeBlock 10 4057 7 0 := by
  have b7872 : edgeBlock 12 79 4 48 := by decide +kernel
  have b7873 : edgeBlock 12 79 5 32 := joinBlocks grp245.2 b7872
  have b7874 : edgeBlock 12 79 6 0 := joinBlocks grp245.1 b7873
  have b7875 : edgeBlock 12 79 5 64 := by decide +kernel
  have b7876 : edgeBlock 12 79 5 96 := by decide +kernel
  have b7877 : edgeBlock 12 79 6 64 := joinBlocks b7875 b7876
  have b7878 : edgeBlock 12 79 7 0 := joinBlocks b7874 b7877
  have b7879 : edgeBlock 12 79 7 128 := by decide +kernel
  have b7880 : edgeBlock 12 79 8 0 := joinBlocks b7878 b7879
  have b7881 : edgeBlock 12 79 8 256 := by decide +kernel
  have b7882 : edgeBlock 12 79 9 0 := joinBlocks b7880 b7881
  have b7883 : edgeBlock 12 79 9 512 := by decide +kernel
  have b7884 : edgeBlock 12 79 10 0 := joinBlocks b7882 b7883
  have b7885 : edgeBlock 12 79 10 1024 := by decide +kernel
  have b7886 : edgeBlock 12 79 11 0 := joinBlocks b7884 b7885
  have b7887 : passed 13 79 := fromEdges (by decide +kernel) b7886
  have b7888 : seedBlock 0 30 := seedFromChild b7887
  have b7889 : seedBlock 0 31 := by decide +kernel
  have b7890 : seedBlock 1 30 := joinBlocks b7888 b7889
  have b7891 : seedBlock 2 28 := joinBlocks grp239.2.1 b7890
  have b7892 : seedBlock 3 24 := joinBlocks grp239.1 b7891
  have b7893 : seedBlock 4 16 := joinBlocks grp231.1 b7892
  have b7894 : seedBlock 5 0 := joinBlocks grp216.1 b7893
  have b7895 : edgeBlock 10 4057 3 0 := by decide +kernel
  have b7896 : edgeBlock 10 4057 3 8 := by decide +kernel
  have b7897 : edgeBlock 10 4057 4 0 := joinBlocks b7895 b7896
  have b7898 : edgeBlock 10 4057 4 16 := by decide +kernel
  have b7899 : edgeBlock 10 4057 5 0 := joinBlocks b7897 b7898
  have b7900 : edgeBlock 10 4057 5 32 := by decide +kernel
  have b7901 : edgeBlock 10 4057 6 0 := joinBlocks b7899 b7900
  have b7902 : edgeBlock 10 4057 6 64 := by decide +kernel
  have b7903 : edgeBlock 10 4057 7 0 := joinBlocks b7901 b7902
  exact ⟨b7894, b7903⟩

set_option maxHeartbeats 0 in
private theorem grp247 : edgeBlock 11 499 8 0 := by
  have b7904 : edgeBlock 10 4057 7 128 := by decide +kernel
  have b7905 : edgeBlock 10 4057 8 0 := joinBlocks grp246.2 b7904
  have b7906 : edgeBlock 10 4057 8 256 := by decide +kernel
  have b7907 : edgeBlock 10 4057 9 0 := joinBlocks b7905 b7906
  have b7908 : edgeBlock 10 4057 9 512 := by decide +kernel
  have b7909 : edgeBlock 10 4057 10 0 := joinBlocks b7907 b7908
  have b7910 : passed 11 4057 := fromEdges (by decide +kernel) b7909
  have b7911 : edgeBlock 11 499 0 0 := fromChild (p := 4057) (by decide +kernel) b7910
  have b7912 : edgeBlock 11 499 0 1 := by decide +kernel
  have b7913 : edgeBlock 11 499 1 0 := joinBlocks b7911 b7912
  have b7914 : edgeBlock 11 499 1 2 := by decide +kernel
  have b7915 : edgeBlock 11 499 2 0 := joinBlocks b7913 b7914
  have b7916 : edgeBlock 11 499 1 4 := by decide +kernel
  have b7917 : edgeBlock 11 499 0 6 := by decide +kernel
  have b7918 : edgeBlock 10 9257 7 0 := by decide +kernel
  have b7919 : edgeBlock 10 9257 7 128 := by decide +kernel
  have b7920 : edgeBlock 10 9257 8 0 := joinBlocks b7918 b7919
  have b7921 : passed 11 9257 := fromEdges (by decide +kernel) b7920
  have b7922 : edgeBlock 11 499 0 7 := fromChild (p := 9257) (by decide +kernel) b7921
  have b7923 : edgeBlock 11 499 1 6 := joinBlocks b7917 b7922
  have b7924 : edgeBlock 11 499 2 4 := joinBlocks b7916 b7923
  have b7925 : edgeBlock 11 499 3 0 := joinBlocks b7915 b7924
  have b7926 : edgeBlock 11 499 3 8 := by decide +kernel
  have b7927 : edgeBlock 11 499 4 0 := joinBlocks b7925 b7926
  have b7928 : edgeBlock 11 499 4 16 := by decide +kernel
  have b7929 : edgeBlock 11 499 5 0 := joinBlocks b7927 b7928
  have b7930 : edgeBlock 11 499 5 32 := by decide +kernel
  have b7931 : edgeBlock 11 499 6 0 := joinBlocks b7929 b7930
  have b7932 : edgeBlock 11 499 6 64 := by decide +kernel
  have b7933 : edgeBlock 11 499 7 0 := joinBlocks b7931 b7932
  have b7934 : edgeBlock 11 499 7 128 := by decide +kernel
  have b7935 : edgeBlock 11 499 8 0 := joinBlocks b7933 b7934
  exact b7935

set_option maxHeartbeats 0 in
private theorem grp248 : edgeBlock 12 83 4 0 := by
  have b7936 : edgeBlock 11 499 8 256 := by decide +kernel
  have b7937 : edgeBlock 11 499 9 0 := joinBlocks grp247 b7936
  have b7938 : edgeBlock 11 499 9 512 := by decide +kernel
  have b7939 : edgeBlock 11 499 10 0 := joinBlocks b7937 b7938
  have b7940 : edgeBlock 11 499 10 1024 := by decide +kernel
  have b7941 : edgeBlock 11 499 11 0 := joinBlocks b7939 b7940
  have b7942 : passed 12 499 := fromEdges (by decide +kernel) b7941
  have b7943 : edgeBlock 12 83 0 0 := fromChild (p := 499) (by decide +kernel) b7942
  have b7944 : edgeBlock 12 83 0 1 := by decide +kernel
  have b7945 : edgeBlock 12 83 1 0 := joinBlocks b7943 b7944
  have b7946 : edgeBlock 12 83 1 2 := by decide +kernel
  have b7947 : edgeBlock 12 83 2 0 := joinBlocks b7945 b7946
  have b7948 : edgeBlock 12 83 1 4 := by decide +kernel
  have b7949 : edgeBlock 11 1549 7 0 := by decide +kernel
  have b7950 : edgeBlock 11 1549 7 128 := by decide +kernel
  have b7951 : edgeBlock 11 1549 8 0 := joinBlocks b7949 b7950
  have b7952 : edgeBlock 11 1549 8 256 := by decide +kernel
  have b7953 : edgeBlock 11 1549 9 0 := joinBlocks b7951 b7952
  have b7954 : passed 12 1549 := fromEdges (by decide +kernel) b7953
  have b7955 : edgeBlock 12 83 0 6 := fromChild (p := 1549) (by decide +kernel) b7954
  have b7956 : edgeBlock 12 83 0 7 := fromChild (p := 1187) (by decide +kernel) grp49.1
  have b7957 : edgeBlock 12 83 1 6 := joinBlocks b7955 b7956
  have b7958 : edgeBlock 12 83 2 4 := joinBlocks b7948 b7957
  have b7959 : edgeBlock 12 83 3 0 := joinBlocks b7947 b7958
  have b7960 : edgeBlock 12 83 0 8 := by decide +kernel
  have b7961 : edgeBlock 12 83 0 9 := fromChild (p := 1399) (by decide +kernel) grp110.1
  have b7962 : edgeBlock 12 83 1 8 := joinBlocks b7960 b7961
  have b7963 : edgeBlock 12 83 1 10 := by decide +kernel
  have b7964 : edgeBlock 12 83 2 8 := joinBlocks b7962 b7963
  have b7965 : edgeBlock 12 83 2 12 := by decide +kernel
  have b7966 : edgeBlock 12 83 3 8 := joinBlocks b7964 b7965
  have b7967 : edgeBlock 12 83 4 0 := joinBlocks b7959 b7966
  exact b7967

set_option maxHeartbeats 0 in
private theorem grp249 : seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 9 12809 2 0 ∧ edgeBlock 9 12809 1 4 ∧ edgeBlock 8 156971 5 0 := by
  have b7968 : edgeBlock 12 83 2 16 := by decide +kernel
  have b7969 : edgeBlock 12 83 0 20 := by decide +kernel
  have b7970 : edgeBlock 12 83 0 21 := fromChild (p := 3023) (by decide +kernel) grp214.1
  have b7971 : edgeBlock 12 83 1 20 := joinBlocks b7969 b7970
  have b7972 : edgeBlock 12 83 1 22 := by decide +kernel
  have b7973 : edgeBlock 12 83 2 20 := joinBlocks b7971 b7972
  have b7974 : edgeBlock 12 83 3 16 := joinBlocks b7968 b7973
  have b7975 : edgeBlock 12 83 3 24 := by decide +kernel
  have b7976 : edgeBlock 12 83 4 16 := joinBlocks b7974 b7975
  have b7977 : edgeBlock 12 83 5 0 := joinBlocks grp248 b7976
  have b7978 : edgeBlock 12 83 5 32 := by decide +kernel
  have b7979 : edgeBlock 12 83 6 0 := joinBlocks b7977 b7978
  have b7980 : edgeBlock 12 83 6 64 := by decide +kernel
  have b7981 : edgeBlock 12 83 7 0 := joinBlocks b7979 b7980
  have b7982 : edgeBlock 12 83 7 128 := by decide +kernel
  have b7983 : edgeBlock 12 83 8 0 := joinBlocks b7981 b7982
  have b7984 : edgeBlock 12 83 8 256 := by decide +kernel
  have b7985 : edgeBlock 12 83 9 0 := joinBlocks b7983 b7984
  have b7986 : edgeBlock 12 83 9 512 := by decide +kernel
  have b7987 : edgeBlock 12 83 10 0 := joinBlocks b7985 b7986
  have b7988 : edgeBlock 12 83 10 1024 := by decide +kernel
  have b7989 : edgeBlock 12 83 11 0 := joinBlocks b7987 b7988
  have b7990 : passed 13 83 := fromEdges (by decide +kernel) b7989
  have b7991 : seedBlock 0 32 := seedFromChild b7990
  have b7992 : seedBlock 0 33 := by decide +kernel
  have b7993 : seedBlock 1 32 := joinBlocks b7991 b7992
  have b7994 : seedBlock 0 34 := by decide +kernel
  have b7995 : edgeBlock 9 12809 2 0 := by decide +kernel
  have b7996 : edgeBlock 9 12809 1 4 := by decide +kernel
  have b7997 : edgeBlock 8 156971 4 0 := by decide +kernel
  have b7998 : edgeBlock 8 156971 4 16 := by decide +kernel
  have b7999 : edgeBlock 8 156971 5 0 := joinBlocks b7997 b7998
  exact ⟨b7993, b7994, b7995, b7996, b7999⟩

set_option maxHeartbeats 0 in
private theorem grp250 : edgeBlock 10 1847 1 0 ∧ edgeBlock 10 1847 0 2 ∧ edgeBlock 9 23929 6 0 := by
  have b8000 : edgeBlock 8 156971 5 32 := by decide +kernel
  have b8001 : edgeBlock 8 156971 6 0 := joinBlocks grp249.2.2.2.2 b8000
  have b8002 : edgeBlock 8 156971 6 64 := by decide +kernel
  have b8003 : edgeBlock 8 156971 7 0 := joinBlocks b8001 b8002
  have b8004 : edgeBlock 8 156971 7 128 := by decide +kernel
  have b8005 : edgeBlock 8 156971 8 0 := joinBlocks b8003 b8004
  have b8006 : passed 9 156971 := fromEdges (by decide +kernel) b8005
  have b8007 : edgeBlock 9 12809 0 6 := fromChild (p := 156971) (by decide +kernel) b8006
  have b8008 : edgeBlock 9 12809 0 7 := by decide +kernel
  have b8009 : edgeBlock 9 12809 1 6 := joinBlocks b8007 b8008
  have b8010 : edgeBlock 9 12809 2 4 := joinBlocks grp249.2.2.2.1 b8009
  have b8011 : edgeBlock 9 12809 3 0 := joinBlocks grp249.2.2.1 b8010
  have b8012 : edgeBlock 9 12809 3 8 := by decide +kernel
  have b8013 : edgeBlock 9 12809 4 0 := joinBlocks b8011 b8012
  have b8014 : edgeBlock 9 12809 4 16 := by decide +kernel
  have b8015 : edgeBlock 9 12809 5 0 := joinBlocks b8013 b8014
  have b8016 : edgeBlock 9 12809 5 32 := by decide +kernel
  have b8017 : edgeBlock 9 12809 6 0 := joinBlocks b8015 b8016
  have b8018 : edgeBlock 9 12809 6 64 := by decide +kernel
  have b8019 : edgeBlock 9 12809 7 0 := joinBlocks b8017 b8018
  have b8020 : edgeBlock 9 12809 7 128 := by decide +kernel
  have b8021 : edgeBlock 9 12809 8 0 := joinBlocks b8019 b8020
  have b8022 : edgeBlock 9 12809 8 256 := by decide +kernel
  have b8023 : edgeBlock 9 12809 9 0 := joinBlocks b8021 b8022
  have b8024 : edgeBlock 9 12809 9 512 := by decide +kernel
  have b8025 : edgeBlock 9 12809 10 0 := joinBlocks b8023 b8024
  have b8026 : passed 10 12809 := fromEdges (by decide +kernel) b8025
  have b8027 : edgeBlock 10 1847 0 0 := fromChild (p := 12809) (by decide +kernel) b8026
  have b8028 : edgeBlock 10 1847 0 1 := by decide +kernel
  have b8029 : edgeBlock 10 1847 1 0 := joinBlocks b8027 b8028
  have b8030 : edgeBlock 10 1847 0 2 := by decide +kernel
  have b8031 : edgeBlock 9 23929 6 0 := by decide +kernel
  exact ⟨b8029, b8030, b8031⟩

set_option maxHeartbeats 0 in
private theorem grp251 : edgeBlock 11 379 1 0 := by
  have b8032 : edgeBlock 9 23929 6 64 := by decide +kernel
  have b8033 : edgeBlock 9 23929 7 0 := joinBlocks grp250.2.2 b8032
  have b8034 : edgeBlock 9 23929 7 128 := by decide +kernel
  have b8035 : edgeBlock 9 23929 8 0 := joinBlocks b8033 b8034
  have b8036 : edgeBlock 9 23929 8 256 := by decide +kernel
  have b8037 : edgeBlock 9 23929 9 0 := joinBlocks b8035 b8036
  have b8038 : passed 10 23929 := fromEdges (by decide +kernel) b8037
  have b8039 : edgeBlock 10 1847 0 3 := fromChild (p := 23929) (by decide +kernel) b8038
  have b8040 : edgeBlock 10 1847 1 2 := joinBlocks grp250.2.1 b8039
  have b8041 : edgeBlock 10 1847 2 0 := joinBlocks grp250.1 b8040
  have b8042 : edgeBlock 10 1847 2 4 := by decide +kernel
  have b8043 : edgeBlock 10 1847 3 0 := joinBlocks b8041 b8042
  have b8044 : edgeBlock 10 1847 3 8 := by decide +kernel
  have b8045 : edgeBlock 10 1847 4 0 := joinBlocks b8043 b8044
  have b8046 : edgeBlock 10 1847 4 16 := by decide +kernel
  have b8047 : edgeBlock 10 1847 5 0 := joinBlocks b8045 b8046
  have b8048 : edgeBlock 10 1847 5 32 := by decide +kernel
  have b8049 : edgeBlock 10 1847 6 0 := joinBlocks b8047 b8048
  have b8050 : edgeBlock 10 1847 6 64 := by decide +kernel
  have b8051 : edgeBlock 10 1847 7 0 := joinBlocks b8049 b8050
  have b8052 : edgeBlock 10 1847 7 128 := by decide +kernel
  have b8053 : edgeBlock 10 1847 8 0 := joinBlocks b8051 b8052
  have b8054 : edgeBlock 10 1847 8 256 := by decide +kernel
  have b8055 : edgeBlock 10 1847 9 0 := joinBlocks b8053 b8054
  have b8056 : edgeBlock 10 1847 9 512 := by decide +kernel
  have b8057 : edgeBlock 10 1847 10 0 := joinBlocks b8055 b8056
  have b8058 : edgeBlock 10 1847 10 1024 := by decide +kernel
  have b8059 : edgeBlock 10 1847 11 0 := joinBlocks b8057 b8058
  have b8060 : passed 11 1847 := fromEdges (by decide +kernel) b8059
  have b8061 : edgeBlock 11 379 0 0 := fromChild (p := 1847) (by decide +kernel) b8060
  have b8062 : edgeBlock 11 379 0 1 := by decide +kernel
  have b8063 : edgeBlock 11 379 1 0 := joinBlocks b8061 b8062
  exact b8063

set_option maxHeartbeats 0 in
private theorem grp252 : edgeBlock 11 379 2 0 ∧ edgeBlock 11 379 1 4 ∧ edgeBlock 10 6803 8 0 := by
  have b8064 : edgeBlock 11 379 0 2 := by decide +kernel
  have b8065 : edgeBlock 10 4673 5 0 := by decide +kernel
  have b8066 : edgeBlock 10 4673 5 32 := by decide +kernel
  have b8067 : edgeBlock 10 4673 6 0 := joinBlocks b8065 b8066
  have b8068 : edgeBlock 10 4673 6 64 := by decide +kernel
  have b8069 : edgeBlock 10 4673 7 0 := joinBlocks b8067 b8068
  have b8070 : edgeBlock 10 4673 7 128 := by decide +kernel
  have b8071 : edgeBlock 10 4673 8 0 := joinBlocks b8069 b8070
  have b8072 : edgeBlock 10 4673 8 256 := by decide +kernel
  have b8073 : edgeBlock 10 4673 9 0 := joinBlocks b8071 b8072
  have b8074 : passed 11 4673 := fromEdges (by decide +kernel) b8073
  have b8075 : edgeBlock 11 379 0 3 := fromChild (p := 4673) (by decide +kernel) b8074
  have b8076 : edgeBlock 11 379 1 2 := joinBlocks b8064 b8075
  have b8077 : edgeBlock 11 379 2 0 := joinBlocks grp251 b8076
  have b8078 : edgeBlock 10 8089 4 0 := by decide +kernel
  have b8079 : edgeBlock 10 8089 4 16 := by decide +kernel
  have b8080 : edgeBlock 10 8089 5 0 := joinBlocks b8078 b8079
  have b8081 : edgeBlock 10 8089 5 32 := by decide +kernel
  have b8082 : edgeBlock 10 8089 6 0 := joinBlocks b8080 b8081
  have b8083 : edgeBlock 10 8089 6 64 := by decide +kernel
  have b8084 : edgeBlock 10 8089 7 0 := joinBlocks b8082 b8083
  have b8085 : edgeBlock 10 8089 7 128 := by decide +kernel
  have b8086 : edgeBlock 10 8089 8 0 := joinBlocks b8084 b8085
  have b8087 : edgeBlock 10 8089 8 256 := by decide +kernel
  have b8088 : edgeBlock 10 8089 9 0 := joinBlocks b8086 b8087
  have b8089 : passed 11 8089 := fromEdges (by decide +kernel) b8088
  have b8090 : edgeBlock 11 379 0 4 := fromChild (p := 8089) (by decide +kernel) b8089
  have b8091 : edgeBlock 11 379 0 5 := by decide +kernel
  have b8092 : edgeBlock 11 379 1 4 := joinBlocks b8090 b8091
  have b8093 : edgeBlock 10 6803 7 0 := by decide +kernel
  have b8094 : edgeBlock 10 6803 7 128 := by decide +kernel
  have b8095 : edgeBlock 10 6803 8 0 := joinBlocks b8093 b8094
  exact ⟨b8077, b8092, b8095⟩

set_option maxHeartbeats 0 in
private theorem grp253 : edgeBlock 11 379 0 6 ∧ edgeBlock 8 80239 4 0 ∧ edgeBlock 8 80239 4 16 := by
  have b8096 : edgeBlock 10 6803 8 256 := by decide +kernel
  have b8097 : edgeBlock 10 6803 9 0 := joinBlocks grp252.2.2 b8096
  have b8098 : passed 11 6803 := fromEdges (by decide +kernel) b8097
  have b8099 : edgeBlock 11 379 0 6 := fromChild (p := 6803) (by decide +kernel) b8098
  have b8100 : edgeBlock 8 80239 1 0 := by decide +kernel
  have b8101 : edgeBlock 8 80239 0 2 := by decide +kernel
  have b8102 : edgeBlock 7 671467 0 0 := by decide +kernel
  have b8103 : edgeBlock 7 671467 0 1 := by decide +kernel
  have b8104 : edgeBlock 7 671467 1 0 := joinBlocks b8102 b8103
  have b8105 : edgeBlock 7 671467 1 2 := by decide +kernel
  have b8106 : edgeBlock 7 671467 2 0 := joinBlocks b8104 b8105
  have b8107 : edgeBlock 7 671467 2 4 := by decide +kernel
  have b8108 : edgeBlock 7 671467 3 0 := joinBlocks b8106 b8107
  have b8109 : edgeBlock 7 671467 3 8 := by decide +kernel
  have b8110 : edgeBlock 7 671467 4 0 := joinBlocks b8108 b8109
  have b8111 : edgeBlock 7 671467 4 16 := by decide +kernel
  have b8112 : edgeBlock 7 671467 5 0 := joinBlocks b8110 b8111
  have b8113 : edgeBlock 7 671467 5 32 := by decide +kernel
  have b8114 : edgeBlock 7 671467 6 0 := joinBlocks b8112 b8113
  have b8115 : edgeBlock 7 671467 6 64 := by decide +kernel
  have b8116 : edgeBlock 7 671467 7 0 := joinBlocks b8114 b8115
  have b8117 : edgeBlock 7 671467 7 128 := by decide +kernel
  have b8118 : edgeBlock 7 671467 8 0 := joinBlocks b8116 b8117
  have b8119 : passed 8 671467 := fromEdges (by decide +kernel) b8118
  have b8120 : edgeBlock 8 80239 0 3 := fromChild (p := 671467) (by decide +kernel) b8119
  have b8121 : edgeBlock 8 80239 1 2 := joinBlocks b8101 b8120
  have b8122 : edgeBlock 8 80239 2 0 := joinBlocks b8100 b8121
  have b8123 : edgeBlock 8 80239 2 4 := by decide +kernel
  have b8124 : edgeBlock 8 80239 3 0 := joinBlocks b8122 b8123
  have b8125 : edgeBlock 8 80239 3 8 := by decide +kernel
  have b8126 : edgeBlock 8 80239 4 0 := joinBlocks b8124 b8125
  have b8127 : edgeBlock 8 80239 4 16 := by decide +kernel
  exact ⟨b8099, b8126, b8127⟩

set_option maxHeartbeats 0 in
private theorem grp254 : edgeBlock 10 4231 0 0 ∧ edgeBlock 10 4231 0 1 := by
  have b8128 : edgeBlock 8 80239 5 0 := joinBlocks grp253.2.1 grp253.2.2
  have b8129 : edgeBlock 8 80239 5 32 := by decide +kernel
  have b8130 : edgeBlock 8 80239 6 0 := joinBlocks b8128 b8129
  have b8131 : edgeBlock 8 80239 6 64 := by decide +kernel
  have b8132 : edgeBlock 8 80239 7 0 := joinBlocks b8130 b8131
  have b8133 : edgeBlock 8 80239 7 128 := by decide +kernel
  have b8134 : edgeBlock 8 80239 8 0 := joinBlocks b8132 b8133
  have b8135 : edgeBlock 8 80239 8 256 := by decide +kernel
  have b8136 : edgeBlock 8 80239 9 0 := joinBlocks b8134 b8135
  have b8137 : passed 9 80239 := fromEdges (by decide +kernel) b8136
  have b8138 : edgeBlock 9 25253 0 0 := fromChild (p := 80239) (by decide +kernel) b8137
  have b8139 : edgeBlock 9 25253 0 1 := by decide +kernel
  have b8140 : edgeBlock 9 25253 1 0 := joinBlocks b8138 b8139
  have b8141 : edgeBlock 9 25253 1 2 := by decide +kernel
  have b8142 : edgeBlock 9 25253 2 0 := joinBlocks b8140 b8141
  have b8143 : edgeBlock 9 25253 2 4 := by decide +kernel
  have b8144 : edgeBlock 9 25253 3 0 := joinBlocks b8142 b8143
  have b8145 : edgeBlock 9 25253 3 8 := by decide +kernel
  have b8146 : edgeBlock 9 25253 4 0 := joinBlocks b8144 b8145
  have b8147 : edgeBlock 9 25253 4 16 := by decide +kernel
  have b8148 : edgeBlock 9 25253 5 0 := joinBlocks b8146 b8147
  have b8149 : edgeBlock 9 25253 5 32 := by decide +kernel
  have b8150 : edgeBlock 9 25253 6 0 := joinBlocks b8148 b8149
  have b8151 : edgeBlock 9 25253 6 64 := by decide +kernel
  have b8152 : edgeBlock 9 25253 7 0 := joinBlocks b8150 b8151
  have b8153 : edgeBlock 9 25253 7 128 := by decide +kernel
  have b8154 : edgeBlock 9 25253 8 0 := joinBlocks b8152 b8153
  have b8155 : edgeBlock 9 25253 8 256 := by decide +kernel
  have b8156 : edgeBlock 9 25253 9 0 := joinBlocks b8154 b8155
  have b8157 : passed 10 25253 := fromEdges (by decide +kernel) b8156
  have b8158 : edgeBlock 10 4231 0 0 := fromChild (p := 25253) (by decide +kernel) b8157
  have b8159 : edgeBlock 10 4231 0 1 := by decide +kernel
  exact ⟨b8158, b8159⟩

set_option maxHeartbeats 0 in
private theorem grp255 : edgeBlock 11 379 6 0 := by
  have b8160 : edgeBlock 10 4231 1 0 := joinBlocks grp254.1 grp254.2
  have b8161 : edgeBlock 10 4231 1 2 := by decide +kernel
  have b8162 : edgeBlock 10 4231 2 0 := joinBlocks b8160 b8161
  have b8163 : edgeBlock 10 4231 2 4 := by decide +kernel
  have b8164 : edgeBlock 10 4231 3 0 := joinBlocks b8162 b8163
  have b8165 : edgeBlock 10 4231 2 8 := by decide +kernel
  have b8166 : edgeBlock 10 4231 2 12 := by decide +kernel
  have b8167 : edgeBlock 10 4231 3 8 := joinBlocks b8165 b8166
  have b8168 : edgeBlock 10 4231 4 0 := joinBlocks b8164 b8167
  have b8169 : edgeBlock 10 4231 4 16 := by decide +kernel
  have b8170 : edgeBlock 10 4231 5 0 := joinBlocks b8168 b8169
  have b8171 : edgeBlock 10 4231 5 32 := by decide +kernel
  have b8172 : edgeBlock 10 4231 6 0 := joinBlocks b8170 b8171
  have b8173 : edgeBlock 10 4231 6 64 := by decide +kernel
  have b8174 : edgeBlock 10 4231 7 0 := joinBlocks b8172 b8173
  have b8175 : edgeBlock 10 4231 7 128 := by decide +kernel
  have b8176 : edgeBlock 10 4231 8 0 := joinBlocks b8174 b8175
  have b8177 : edgeBlock 10 4231 8 256 := by decide +kernel
  have b8178 : edgeBlock 10 4231 9 0 := joinBlocks b8176 b8177
  have b8179 : passed 11 4231 := fromEdges (by decide +kernel) b8178
  have b8180 : edgeBlock 11 379 0 7 := fromChild (p := 4231) (by decide +kernel) b8179
  have b8181 : edgeBlock 11 379 1 6 := joinBlocks grp253.1 b8180
  have b8182 : edgeBlock 11 379 2 4 := joinBlocks grp252.2.1 b8181
  have b8183 : edgeBlock 11 379 3 0 := joinBlocks grp252.1 b8182
  have b8184 : edgeBlock 11 379 3 8 := by decide +kernel
  have b8185 : edgeBlock 11 379 4 0 := joinBlocks b8183 b8184
  have b8186 : edgeBlock 11 379 4 16 := by decide +kernel
  have b8187 : edgeBlock 11 379 5 0 := joinBlocks b8185 b8186
  have b8188 : edgeBlock 11 379 4 32 := by decide +kernel
  have b8189 : edgeBlock 11 379 4 48 := by decide +kernel
  have b8190 : edgeBlock 11 379 5 32 := joinBlocks b8188 b8189
  have b8191 : edgeBlock 11 379 6 0 := joinBlocks b8187 b8190
  exact b8191

set_option maxHeartbeats 0 in
private theorem grp256 : edgeBlock 12 89 2 0 ∧ edgeBlock 11 1289 1 0 ∧ edgeBlock 11 1289 1 2 := by
  have b8192 : edgeBlock 11 379 6 64 := by decide +kernel
  have b8193 : edgeBlock 11 379 7 0 := joinBlocks grp255 b8192
  have b8194 : edgeBlock 11 379 7 128 := by decide +kernel
  have b8195 : edgeBlock 11 379 8 0 := joinBlocks b8193 b8194
  have b8196 : edgeBlock 11 379 8 256 := by decide +kernel
  have b8197 : edgeBlock 11 379 9 0 := joinBlocks b8195 b8196
  have b8198 : edgeBlock 11 379 9 512 := by decide +kernel
  have b8199 : edgeBlock 11 379 10 0 := joinBlocks b8197 b8198
  have b8200 : edgeBlock 11 379 10 1024 := by decide +kernel
  have b8201 : edgeBlock 11 379 11 0 := joinBlocks b8199 b8200
  have b8202 : passed 12 379 := fromEdges (by decide +kernel) b8201
  have b8203 : edgeBlock 12 89 0 0 := fromChild (p := 379) (by decide +kernel) b8202
  have b8204 : edgeBlock 12 89 0 1 := by decide +kernel
  have b8205 : edgeBlock 12 89 1 0 := joinBlocks b8203 b8204
  have b8206 : edgeBlock 12 89 1 2 := by decide +kernel
  have b8207 : edgeBlock 12 89 2 0 := joinBlocks b8205 b8206
  have b8208 : edgeBlock 10 5779 4 0 := by decide +kernel
  have b8209 : edgeBlock 10 5779 4 16 := by decide +kernel
  have b8210 : edgeBlock 10 5779 5 0 := joinBlocks b8208 b8209
  have b8211 : edgeBlock 10 5779 5 32 := by decide +kernel
  have b8212 : edgeBlock 10 5779 6 0 := joinBlocks b8210 b8211
  have b8213 : edgeBlock 10 5779 6 64 := by decide +kernel
  have b8214 : edgeBlock 10 5779 7 0 := joinBlocks b8212 b8213
  have b8215 : edgeBlock 10 5779 7 128 := by decide +kernel
  have b8216 : edgeBlock 10 5779 8 0 := joinBlocks b8214 b8215
  have b8217 : edgeBlock 10 5779 8 256 := by decide +kernel
  have b8218 : edgeBlock 10 5779 9 0 := joinBlocks b8216 b8217
  have b8219 : passed 11 5779 := fromEdges (by decide +kernel) b8218
  have b8220 : edgeBlock 11 1289 0 0 := fromChild (p := 5779) (by decide +kernel) b8219
  have b8221 : edgeBlock 11 1289 0 1 := by decide +kernel
  have b8222 : edgeBlock 11 1289 1 0 := joinBlocks b8220 b8221
  have b8223 : edgeBlock 11 1289 1 2 := by decide +kernel
  exact ⟨b8207, b8222, b8223⟩

set_option maxHeartbeats 0 in
private theorem grp257 : edgeBlock 12 89 1 4 ∧ edgeBlock 11 1213 3 0 := by
  have b8224 : edgeBlock 11 1289 2 0 := joinBlocks grp256.2.1 grp256.2.2
  have b8225 : edgeBlock 11 1289 2 4 := by decide +kernel
  have b8226 : edgeBlock 11 1289 3 0 := joinBlocks b8224 b8225
  have b8227 : edgeBlock 11 1289 3 8 := by decide +kernel
  have b8228 : edgeBlock 11 1289 4 0 := joinBlocks b8226 b8227
  have b8229 : edgeBlock 11 1289 4 16 := by decide +kernel
  have b8230 : edgeBlock 11 1289 5 0 := joinBlocks b8228 b8229
  have b8231 : edgeBlock 11 1289 5 32 := by decide +kernel
  have b8232 : edgeBlock 11 1289 6 0 := joinBlocks b8230 b8231
  have b8233 : edgeBlock 11 1289 6 64 := by decide +kernel
  have b8234 : edgeBlock 11 1289 7 0 := joinBlocks b8232 b8233
  have b8235 : edgeBlock 11 1289 7 128 := by decide +kernel
  have b8236 : edgeBlock 11 1289 8 0 := joinBlocks b8234 b8235
  have b8237 : edgeBlock 11 1289 8 256 := by decide +kernel
  have b8238 : edgeBlock 11 1289 9 0 := joinBlocks b8236 b8237
  have b8239 : passed 12 1289 := fromEdges (by decide +kernel) b8238
  have b8240 : edgeBlock 12 89 0 4 := fromChild (p := 1289) (by decide +kernel) b8239
  have b8241 : edgeBlock 12 89 0 5 := by decide +kernel
  have b8242 : edgeBlock 12 89 1 4 := joinBlocks b8240 b8241
  have b8243 : edgeBlock 11 1213 2 0 := by decide +kernel
  have b8244 : edgeBlock 10 9839 6 0 := by decide +kernel
  have b8245 : edgeBlock 10 9839 6 64 := by decide +kernel
  have b8246 : edgeBlock 10 9839 7 0 := joinBlocks b8244 b8245
  have b8247 : edgeBlock 10 9839 7 128 := by decide +kernel
  have b8248 : edgeBlock 10 9839 8 0 := joinBlocks b8246 b8247
  have b8249 : passed 11 9839 := fromEdges (by decide +kernel) b8248
  have b8250 : edgeBlock 11 1213 0 4 := fromChild (p := 9839) (by decide +kernel) b8249
  have b8251 : edgeBlock 11 1213 0 5 := by decide +kernel
  have b8252 : edgeBlock 11 1213 1 4 := joinBlocks b8250 b8251
  have b8253 : edgeBlock 11 1213 1 6 := by decide +kernel
  have b8254 : edgeBlock 11 1213 2 4 := joinBlocks b8252 b8253
  have b8255 : edgeBlock 11 1213 3 0 := joinBlocks b8243 b8254
  exact ⟨b8242, b8255⟩

set_option maxHeartbeats 0 in
private theorem grp258 : edgeBlock 12 89 5 0 := by
  have b8256 : edgeBlock 11 1213 3 8 := by decide +kernel
  have b8257 : edgeBlock 11 1213 4 0 := joinBlocks grp257.2 b8256
  have b8258 : edgeBlock 11 1213 4 16 := by decide +kernel
  have b8259 : edgeBlock 11 1213 5 0 := joinBlocks b8257 b8258
  have b8260 : edgeBlock 11 1213 5 32 := by decide +kernel
  have b8261 : edgeBlock 11 1213 6 0 := joinBlocks b8259 b8260
  have b8262 : edgeBlock 11 1213 6 64 := by decide +kernel
  have b8263 : edgeBlock 11 1213 7 0 := joinBlocks b8261 b8262
  have b8264 : edgeBlock 11 1213 7 128 := by decide +kernel
  have b8265 : edgeBlock 11 1213 8 0 := joinBlocks b8263 b8264
  have b8266 : edgeBlock 11 1213 8 256 := by decide +kernel
  have b8267 : edgeBlock 11 1213 9 0 := joinBlocks b8265 b8266
  have b8268 : passed 12 1213 := fromEdges (by decide +kernel) b8267
  have b8269 : edgeBlock 12 89 0 6 := fromChild (p := 1213) (by decide +kernel) b8268
  have b8270 : edgeBlock 12 89 0 7 := by decide +kernel
  have b8271 : edgeBlock 12 89 1 6 := joinBlocks b8269 b8270
  have b8272 : edgeBlock 12 89 2 4 := joinBlocks grp257.1 b8271
  have b8273 : edgeBlock 12 89 3 0 := joinBlocks grp256.1 b8272
  have b8274 : edgeBlock 12 89 2 8 := by decide +kernel
  have b8275 : edgeBlock 12 89 0 12 := fromChild (p := 2693) (by decide +kernel) grp144.1
  have b8276 : edgeBlock 12 89 0 13 := by decide +kernel
  have b8277 : edgeBlock 12 89 1 12 := joinBlocks b8275 b8276
  have b8278 : edgeBlock 12 89 1 14 := by decide +kernel
  have b8279 : edgeBlock 12 89 2 12 := joinBlocks b8277 b8278
  have b8280 : edgeBlock 12 89 3 8 := joinBlocks b8274 b8279
  have b8281 : edgeBlock 12 89 4 0 := joinBlocks b8273 b8280
  have b8282 : edgeBlock 12 89 2 16 := by decide +kernel
  have b8283 : edgeBlock 12 89 2 20 := by decide +kernel
  have b8284 : edgeBlock 12 89 3 16 := joinBlocks b8282 b8283
  have b8285 : edgeBlock 12 89 3 24 := by decide +kernel
  have b8286 : edgeBlock 12 89 4 16 := joinBlocks b8284 b8285
  have b8287 : edgeBlock 12 89 5 0 := joinBlocks b8281 b8286
  exact b8287

set_option maxHeartbeats 0 in
private theorem grp259 : seedBlock 2 32 ∧ seedBlock 1 36 ∧ seedBlock 0 38 ∧ edgeBlock 12 97 1 0 ∧ edgeBlock 12 97 0 2 ∧ edgeBlock 11 1697 7 0 ∧ edgeBlock 11 1697 7 128 := by
  have b8288 : edgeBlock 12 89 4 32 := by decide +kernel
  have b8289 : edgeBlock 12 89 4 48 := by decide +kernel
  have b8290 : edgeBlock 12 89 5 32 := joinBlocks b8288 b8289
  have b8291 : edgeBlock 12 89 6 0 := joinBlocks grp258 b8290
  have b8292 : edgeBlock 12 89 6 64 := by decide +kernel
  have b8293 : edgeBlock 12 89 7 0 := joinBlocks b8291 b8292
  have b8294 : edgeBlock 12 89 7 128 := by decide +kernel
  have b8295 : edgeBlock 12 89 8 0 := joinBlocks b8293 b8294
  have b8296 : edgeBlock 12 89 8 256 := by decide +kernel
  have b8297 : edgeBlock 12 89 9 0 := joinBlocks b8295 b8296
  have b8298 : edgeBlock 12 89 9 512 := by decide +kernel
  have b8299 : edgeBlock 12 89 10 0 := joinBlocks b8297 b8298
  have b8300 : edgeBlock 12 89 10 1024 := by decide +kernel
  have b8301 : edgeBlock 12 89 11 0 := joinBlocks b8299 b8300
  have b8302 : passed 13 89 := fromEdges (by decide +kernel) b8301
  have b8303 : seedBlock 0 35 := seedFromChild b8302
  have b8304 : seedBlock 1 34 := joinBlocks grp249.2.1 b8303
  have b8305 : seedBlock 2 32 := joinBlocks grp249.1 b8304
  have b8306 : seedBlock 1 36 := by decide +kernel
  have b8307 : seedBlock 0 38 := by decide +kernel
  have b8308 : edgeBlock 12 97 1 0 := by decide +kernel
  have b8309 : edgeBlock 12 97 0 2 := by decide +kernel
  have b8310 : edgeBlock 11 1697 3 0 := by decide +kernel
  have b8311 : edgeBlock 11 1697 3 8 := by decide +kernel
  have b8312 : edgeBlock 11 1697 4 0 := joinBlocks b8310 b8311
  have b8313 : edgeBlock 11 1697 4 16 := by decide +kernel
  have b8314 : edgeBlock 11 1697 5 0 := joinBlocks b8312 b8313
  have b8315 : edgeBlock 11 1697 5 32 := by decide +kernel
  have b8316 : edgeBlock 11 1697 6 0 := joinBlocks b8314 b8315
  have b8317 : edgeBlock 11 1697 6 64 := by decide +kernel
  have b8318 : edgeBlock 11 1697 7 0 := joinBlocks b8316 b8317
  have b8319 : edgeBlock 11 1697 7 128 := by decide +kernel
  exact ⟨b8305, b8306, b8307, b8308, b8309, b8318, b8319⟩

set_option maxHeartbeats 0 in
private theorem grp260 : seedBlock 1 38 := by
  have b8320 : edgeBlock 11 1697 8 0 := joinBlocks grp259.2.2.2.2.2.1 grp259.2.2.2.2.2.2
  have b8321 : edgeBlock 11 1697 8 256 := by decide +kernel
  have b8322 : edgeBlock 11 1697 9 0 := joinBlocks b8320 b8321
  have b8323 : passed 12 1697 := fromEdges (by decide +kernel) b8322
  have b8324 : edgeBlock 12 97 0 3 := fromChild (p := 1697) (by decide +kernel) b8323
  have b8325 : edgeBlock 12 97 1 2 := joinBlocks grp259.2.2.2.2.1 b8324
  have b8326 : edgeBlock 12 97 2 0 := joinBlocks grp259.2.2.2.1 b8325
  have b8327 : edgeBlock 12 97 2 4 := by decide +kernel
  have b8328 : edgeBlock 12 97 3 0 := joinBlocks b8326 b8327
  have b8329 : edgeBlock 12 97 2 8 := by decide +kernel
  have b8330 : edgeBlock 12 97 2 12 := by decide +kernel
  have b8331 : edgeBlock 12 97 3 8 := joinBlocks b8329 b8330
  have b8332 : edgeBlock 12 97 4 0 := joinBlocks b8328 b8331
  have b8333 : edgeBlock 12 97 3 16 := by decide +kernel
  have b8334 : edgeBlock 12 97 3 24 := by decide +kernel
  have b8335 : edgeBlock 12 97 4 16 := joinBlocks b8333 b8334
  have b8336 : edgeBlock 12 97 5 0 := joinBlocks b8332 b8335
  have b8337 : edgeBlock 12 97 5 32 := by decide +kernel
  have b8338 : edgeBlock 12 97 6 0 := joinBlocks b8336 b8337
  have b8339 : edgeBlock 12 97 6 64 := by decide +kernel
  have b8340 : edgeBlock 12 97 7 0 := joinBlocks b8338 b8339
  have b8341 : edgeBlock 12 97 7 128 := by decide +kernel
  have b8342 : edgeBlock 12 97 8 0 := joinBlocks b8340 b8341
  have b8343 : edgeBlock 12 97 8 256 := by decide +kernel
  have b8344 : edgeBlock 12 97 9 0 := joinBlocks b8342 b8343
  have b8345 : edgeBlock 12 97 9 512 := by decide +kernel
  have b8346 : edgeBlock 12 97 10 0 := joinBlocks b8344 b8345
  have b8347 : edgeBlock 12 97 10 1024 := by decide +kernel
  have b8348 : edgeBlock 12 97 11 0 := joinBlocks b8346 b8347
  have b8349 : passed 13 97 := fromEdges (by decide +kernel) b8348
  have b8350 : seedBlock 0 39 := seedFromChild b8349
  have b8351 : seedBlock 1 38 := joinBlocks grp259.2.2.1 b8350
  exact b8351

set_option maxHeartbeats 0 in
private theorem grp261 : seedBlock 3 32 ∧ seedBlock 0 40 ∧ edgeBlock 12 101 3 0 ∧ edgeBlock 12 101 1 8 ∧ edgeBlock 10 11863 6 0 := by
  have b8352 : seedBlock 2 36 := joinBlocks grp259.2.1 grp260
  have b8353 : seedBlock 3 32 := joinBlocks grp259.1 b8352
  have b8354 : seedBlock 0 40 := by decide +kernel
  have b8355 : edgeBlock 12 101 1 0 := by decide +kernel
  have b8356 : edgeBlock 12 101 0 2 := by decide +kernel
  have b8357 : edgeBlock 11 1873 7 0 := by decide +kernel
  have b8358 : edgeBlock 11 1873 7 128 := by decide +kernel
  have b8359 : edgeBlock 11 1873 8 0 := joinBlocks b8357 b8358
  have b8360 : edgeBlock 11 1873 8 256 := by decide +kernel
  have b8361 : edgeBlock 11 1873 9 0 := joinBlocks b8359 b8360
  have b8362 : passed 12 1873 := fromEdges (by decide +kernel) b8361
  have b8363 : edgeBlock 12 101 0 3 := fromChild (p := 1873) (by decide +kernel) b8362
  have b8364 : edgeBlock 12 101 1 2 := joinBlocks b8356 b8363
  have b8365 : edgeBlock 12 101 2 0 := joinBlocks b8355 b8364
  have b8366 : edgeBlock 11 1061 6 0 := by decide +kernel
  have b8367 : edgeBlock 11 1061 6 64 := by decide +kernel
  have b8368 : edgeBlock 11 1061 7 0 := joinBlocks b8366 b8367
  have b8369 : edgeBlock 11 1061 7 128 := by decide +kernel
  have b8370 : edgeBlock 11 1061 8 0 := joinBlocks b8368 b8369
  have b8371 : edgeBlock 11 1061 8 256 := by decide +kernel
  have b8372 : edgeBlock 11 1061 9 0 := joinBlocks b8370 b8371
  have b8373 : passed 12 1061 := fromEdges (by decide +kernel) b8372
  have b8374 : edgeBlock 12 101 0 4 := fromChild (p := 1061) (by decide +kernel) b8373
  have b8375 : edgeBlock 12 101 0 5 := by decide +kernel
  have b8376 : edgeBlock 12 101 1 4 := joinBlocks b8374 b8375
  have b8377 : edgeBlock 12 101 0 6 := by decide +kernel
  have b8378 : edgeBlock 12 101 0 7 := fromChild (p := 2039) (by decide +kernel) grp50.1
  have b8379 : edgeBlock 12 101 1 6 := joinBlocks b8377 b8378
  have b8380 : edgeBlock 12 101 2 4 := joinBlocks b8376 b8379
  have b8381 : edgeBlock 12 101 3 0 := joinBlocks b8365 b8380
  have b8382 : edgeBlock 12 101 1 8 := by decide +kernel
  have b8383 : edgeBlock 10 11863 6 0 := by decide +kernel
  exact ⟨b8353, b8354, b8381, b8382, b8383⟩

set_option maxHeartbeats 0 in
private theorem grp262 : edgeBlock 12 101 5 0 := by
  have b8384 : edgeBlock 10 11863 6 64 := by decide +kernel
  have b8385 : edgeBlock 10 11863 7 0 := joinBlocks grp261.2.2.2.2 b8384
  have b8386 : edgeBlock 10 11863 7 128 := by decide +kernel
  have b8387 : edgeBlock 10 11863 8 0 := joinBlocks b8385 b8386
  have b8388 : passed 11 11863 := fromEdges (by decide +kernel) b8387
  have b8389 : edgeBlock 11 3001 0 0 := fromChild (p := 11863) (by decide +kernel) b8388
  have b8390 : edgeBlock 11 3001 0 1 := by decide +kernel
  have b8391 : edgeBlock 11 3001 1 0 := joinBlocks b8389 b8390
  have b8392 : edgeBlock 11 3001 1 2 := by decide +kernel
  have b8393 : edgeBlock 11 3001 2 0 := joinBlocks b8391 b8392
  have b8394 : edgeBlock 11 3001 2 4 := by decide +kernel
  have b8395 : edgeBlock 11 3001 3 0 := joinBlocks b8393 b8394
  have b8396 : edgeBlock 11 3001 3 8 := by decide +kernel
  have b8397 : edgeBlock 11 3001 4 0 := joinBlocks b8395 b8396
  have b8398 : edgeBlock 11 3001 4 16 := by decide +kernel
  have b8399 : edgeBlock 11 3001 5 0 := joinBlocks b8397 b8398
  have b8400 : edgeBlock 11 3001 5 32 := by decide +kernel
  have b8401 : edgeBlock 11 3001 6 0 := joinBlocks b8399 b8400
  have b8402 : edgeBlock 11 3001 6 64 := by decide +kernel
  have b8403 : edgeBlock 11 3001 7 0 := joinBlocks b8401 b8402
  have b8404 : edgeBlock 11 3001 7 128 := by decide +kernel
  have b8405 : edgeBlock 11 3001 8 0 := joinBlocks b8403 b8404
  have b8406 : passed 12 3001 := fromEdges (by decide +kernel) b8405
  have b8407 : edgeBlock 12 101 0 10 := fromChild (p := 3001) (by decide +kernel) b8406
  have b8408 : edgeBlock 12 101 0 11 := by decide +kernel
  have b8409 : edgeBlock 12 101 1 10 := joinBlocks b8407 b8408
  have b8410 : edgeBlock 12 101 2 8 := joinBlocks grp261.2.2.2.1 b8409
  have b8411 : edgeBlock 12 101 2 12 := by decide +kernel
  have b8412 : edgeBlock 12 101 3 8 := joinBlocks b8410 b8411
  have b8413 : edgeBlock 12 101 4 0 := joinBlocks grp261.2.2.1 b8412
  have b8414 : edgeBlock 12 101 4 16 := by decide +kernel
  have b8415 : edgeBlock 12 101 5 0 := joinBlocks b8413 b8414
  exact b8415

set_option maxHeartbeats 0 in
private theorem grp263 : seedBlock 1 40 ∧ edgeBlock 11 769 6 0 := by
  have b8416 : edgeBlock 12 101 5 32 := by decide +kernel
  have b8417 : edgeBlock 12 101 6 0 := joinBlocks grp262 b8416
  have b8418 : edgeBlock 12 101 6 64 := by decide +kernel
  have b8419 : edgeBlock 12 101 7 0 := joinBlocks b8417 b8418
  have b8420 : edgeBlock 12 101 7 128 := by decide +kernel
  have b8421 : edgeBlock 12 101 8 0 := joinBlocks b8419 b8420
  have b8422 : edgeBlock 12 101 8 256 := by decide +kernel
  have b8423 : edgeBlock 12 101 9 0 := joinBlocks b8421 b8422
  have b8424 : edgeBlock 12 101 9 512 := by decide +kernel
  have b8425 : edgeBlock 12 101 10 0 := joinBlocks b8423 b8424
  have b8426 : edgeBlock 12 101 10 1024 := by decide +kernel
  have b8427 : edgeBlock 12 101 11 0 := joinBlocks b8425 b8426
  have b8428 : passed 13 101 := fromEdges (by decide +kernel) b8427
  have b8429 : seedBlock 0 41 := seedFromChild b8428
  have b8430 : seedBlock 1 40 := joinBlocks grp261.2.1 b8429
  have b8431 : edgeBlock 11 769 2 0 := by decide +kernel
  have b8432 : edgeBlock 10 11321 7 0 := by decide +kernel
  have b8433 : edgeBlock 10 11321 7 128 := by decide +kernel
  have b8434 : edgeBlock 10 11321 8 0 := joinBlocks b8432 b8433
  have b8435 : passed 11 11321 := fromEdges (by decide +kernel) b8434
  have b8436 : edgeBlock 11 769 0 4 := fromChild (p := 11321) (by decide +kernel) b8435
  have b8437 : edgeBlock 11 769 0 5 := by decide +kernel
  have b8438 : edgeBlock 11 769 1 4 := joinBlocks b8436 b8437
  have b8439 : edgeBlock 11 769 1 6 := by decide +kernel
  have b8440 : edgeBlock 11 769 2 4 := joinBlocks b8438 b8439
  have b8441 : edgeBlock 11 769 3 0 := joinBlocks b8431 b8440
  have b8442 : edgeBlock 11 769 3 8 := by decide +kernel
  have b8443 : edgeBlock 11 769 4 0 := joinBlocks b8441 b8442
  have b8444 : edgeBlock 11 769 4 16 := by decide +kernel
  have b8445 : edgeBlock 11 769 5 0 := joinBlocks b8443 b8444
  have b8446 : edgeBlock 11 769 5 32 := by decide +kernel
  have b8447 : edgeBlock 11 769 6 0 := joinBlocks b8445 b8446
  exact ⟨b8430, b8447⟩

set_option maxHeartbeats 0 in
private theorem grp264 : edgeBlock 12 103 0 0 ∧ edgeBlock 11 557 1 0 ∧ edgeBlock 11 557 0 2 ∧ edgeBlock 9 36697 3 0 ∧ edgeBlock 9 36697 3 8 := by
  have b8448 : edgeBlock 11 769 6 64 := by decide +kernel
  have b8449 : edgeBlock 11 769 7 0 := joinBlocks grp263.2 b8448
  have b8450 : edgeBlock 11 769 7 128 := by decide +kernel
  have b8451 : edgeBlock 11 769 8 0 := joinBlocks b8449 b8450
  have b8452 : edgeBlock 11 769 8 256 := by decide +kernel
  have b8453 : edgeBlock 11 769 9 0 := joinBlocks b8451 b8452
  have b8454 : edgeBlock 11 769 9 512 := by decide +kernel
  have b8455 : edgeBlock 11 769 10 0 := joinBlocks b8453 b8454
  have b8456 : passed 12 769 := fromEdges (by decide +kernel) b8455
  have b8457 : edgeBlock 12 103 0 0 := fromChild (p := 769) (by decide +kernel) b8456
  have b8458 : edgeBlock 11 557 1 0 := by decide +kernel
  have b8459 : edgeBlock 11 557 0 2 := by decide +kernel
  have b8460 : edgeBlock 8 193741 3 0 := by decide +kernel
  have b8461 : edgeBlock 8 193741 3 8 := by decide +kernel
  have b8462 : edgeBlock 8 193741 4 0 := joinBlocks b8460 b8461
  have b8463 : edgeBlock 8 193741 4 16 := by decide +kernel
  have b8464 : edgeBlock 8 193741 5 0 := joinBlocks b8462 b8463
  have b8465 : edgeBlock 8 193741 5 32 := by decide +kernel
  have b8466 : edgeBlock 8 193741 6 0 := joinBlocks b8464 b8465
  have b8467 : edgeBlock 8 193741 6 64 := by decide +kernel
  have b8468 : edgeBlock 8 193741 7 0 := joinBlocks b8466 b8467
  have b8469 : edgeBlock 8 193741 7 128 := by decide +kernel
  have b8470 : edgeBlock 8 193741 8 0 := joinBlocks b8468 b8469
  have b8471 : passed 9 193741 := fromEdges (by decide +kernel) b8470
  have b8472 : edgeBlock 9 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b8471
  have b8473 : edgeBlock 9 36697 0 1 := by decide +kernel
  have b8474 : edgeBlock 9 36697 1 0 := joinBlocks b8472 b8473
  have b8475 : edgeBlock 9 36697 1 2 := by decide +kernel
  have b8476 : edgeBlock 9 36697 2 0 := joinBlocks b8474 b8475
  have b8477 : edgeBlock 9 36697 2 4 := by decide +kernel
  have b8478 : edgeBlock 9 36697 3 0 := joinBlocks b8476 b8477
  have b8479 : edgeBlock 9 36697 3 8 := by decide +kernel
  exact ⟨b8457, b8458, b8459, b8478, b8479⟩

set_option maxHeartbeats 0 in
private theorem grp265 : edgeBlock 11 557 1 2 := by
  have b8480 : edgeBlock 9 36697 4 0 := joinBlocks grp264.2.2.2.1 grp264.2.2.2.2
  have b8481 : edgeBlock 9 36697 4 16 := by decide +kernel
  have b8482 : edgeBlock 9 36697 5 0 := joinBlocks b8480 b8481
  have b8483 : edgeBlock 9 36697 5 32 := by decide +kernel
  have b8484 : edgeBlock 9 36697 6 0 := joinBlocks b8482 b8483
  have b8485 : edgeBlock 9 36697 6 64 := by decide +kernel
  have b8486 : edgeBlock 9 36697 7 0 := joinBlocks b8484 b8485
  have b8487 : edgeBlock 9 36697 7 128 := by decide +kernel
  have b8488 : edgeBlock 9 36697 8 0 := joinBlocks b8486 b8487
  have b8489 : passed 10 36697 := fromEdges (by decide +kernel) b8488
  have b8490 : edgeBlock 10 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b8489
  have b8491 : edgeBlock 10 7933 0 1 := by decide +kernel
  have b8492 : edgeBlock 10 7933 1 0 := joinBlocks b8490 b8491
  have b8493 : edgeBlock 10 7933 1 2 := by decide +kernel
  have b8494 : edgeBlock 10 7933 2 0 := joinBlocks b8492 b8493
  have b8495 : edgeBlock 10 7933 2 4 := by decide +kernel
  have b8496 : edgeBlock 10 7933 3 0 := joinBlocks b8494 b8495
  have b8497 : edgeBlock 10 7933 3 8 := by decide +kernel
  have b8498 : edgeBlock 10 7933 4 0 := joinBlocks b8496 b8497
  have b8499 : edgeBlock 10 7933 4 16 := by decide +kernel
  have b8500 : edgeBlock 10 7933 5 0 := joinBlocks b8498 b8499
  have b8501 : edgeBlock 10 7933 5 32 := by decide +kernel
  have b8502 : edgeBlock 10 7933 6 0 := joinBlocks b8500 b8501
  have b8503 : edgeBlock 10 7933 6 64 := by decide +kernel
  have b8504 : edgeBlock 10 7933 7 0 := joinBlocks b8502 b8503
  have b8505 : edgeBlock 10 7933 7 128 := by decide +kernel
  have b8506 : edgeBlock 10 7933 8 0 := joinBlocks b8504 b8505
  have b8507 : edgeBlock 10 7933 8 256 := by decide +kernel
  have b8508 : edgeBlock 10 7933 9 0 := joinBlocks b8506 b8507
  have b8509 : passed 11 7933 := fromEdges (by decide +kernel) b8508
  have b8510 : edgeBlock 11 557 0 3 := fromChild (p := 7933) (by decide +kernel) b8509
  have b8511 : edgeBlock 11 557 1 2 := joinBlocks grp264.2.2.1 b8510
  exact b8511

set_option maxHeartbeats 0 in
private theorem grp266 : edgeBlock 11 557 6 0 ∧ edgeBlock 11 557 6 64 := by
  have b8512 : edgeBlock 11 557 2 0 := joinBlocks grp264.2.1 grp265
  have b8513 : edgeBlock 10 4679 3 0 := by decide +kernel
  have b8514 : edgeBlock 10 4679 3 8 := by decide +kernel
  have b8515 : edgeBlock 10 4679 4 0 := joinBlocks b8513 b8514
  have b8516 : edgeBlock 10 4679 4 16 := by decide +kernel
  have b8517 : edgeBlock 10 4679 5 0 := joinBlocks b8515 b8516
  have b8518 : edgeBlock 10 4679 5 32 := by decide +kernel
  have b8519 : edgeBlock 10 4679 6 0 := joinBlocks b8517 b8518
  have b8520 : edgeBlock 10 4679 6 64 := by decide +kernel
  have b8521 : edgeBlock 10 4679 7 0 := joinBlocks b8519 b8520
  have b8522 : edgeBlock 10 4679 7 128 := by decide +kernel
  have b8523 : edgeBlock 10 4679 8 0 := joinBlocks b8521 b8522
  have b8524 : edgeBlock 10 4679 8 256 := by decide +kernel
  have b8525 : edgeBlock 10 4679 9 0 := joinBlocks b8523 b8524
  have b8526 : passed 11 4679 := fromEdges (by decide +kernel) b8525
  have b8527 : edgeBlock 11 557 0 4 := fromChild (p := 4679) (by decide +kernel) b8526
  have b8528 : edgeBlock 11 557 0 5 := by decide +kernel
  have b8529 : edgeBlock 11 557 1 4 := joinBlocks b8527 b8528
  have b8530 : edgeBlock 11 557 1 6 := by decide +kernel
  have b8531 : edgeBlock 11 557 2 4 := joinBlocks b8529 b8530
  have b8532 : edgeBlock 11 557 3 0 := joinBlocks b8512 b8531
  have b8533 : edgeBlock 11 557 2 8 := by decide +kernel
  have b8534 : edgeBlock 11 557 1 12 := by decide +kernel
  have b8535 : edgeBlock 11 557 1 14 := by decide +kernel
  have b8536 : edgeBlock 11 557 2 12 := joinBlocks b8534 b8535
  have b8537 : edgeBlock 11 557 3 8 := joinBlocks b8533 b8536
  have b8538 : edgeBlock 11 557 4 0 := joinBlocks b8532 b8537
  have b8539 : edgeBlock 11 557 4 16 := by decide +kernel
  have b8540 : edgeBlock 11 557 5 0 := joinBlocks b8538 b8539
  have b8541 : edgeBlock 11 557 5 32 := by decide +kernel
  have b8542 : edgeBlock 11 557 6 0 := joinBlocks b8540 b8541
  have b8543 : edgeBlock 11 557 6 64 := by decide +kernel
  exact ⟨b8542, b8543⟩

set_option maxHeartbeats 0 in
private theorem grp267 : edgeBlock 12 103 5 0 := by
  have b8544 : edgeBlock 11 557 7 0 := joinBlocks grp266.1 grp266.2
  have b8545 : edgeBlock 11 557 7 128 := by decide +kernel
  have b8546 : edgeBlock 11 557 8 0 := joinBlocks b8544 b8545
  have b8547 : edgeBlock 11 557 8 256 := by decide +kernel
  have b8548 : edgeBlock 11 557 9 0 := joinBlocks b8546 b8547
  have b8549 : edgeBlock 11 557 9 512 := by decide +kernel
  have b8550 : edgeBlock 11 557 10 0 := joinBlocks b8548 b8549
  have b8551 : passed 12 557 := fromEdges (by decide +kernel) b8550
  have b8552 : edgeBlock 12 103 0 1 := fromChild (p := 557) (by decide +kernel) b8551
  have b8553 : edgeBlock 12 103 1 0 := joinBlocks grp264.1 b8552
  have b8554 : edgeBlock 12 103 1 2 := by decide +kernel
  have b8555 : edgeBlock 12 103 2 0 := joinBlocks b8553 b8554
  have b8556 : edgeBlock 12 103 1 4 := by decide +kernel
  have b8557 : edgeBlock 12 103 0 6 := by decide +kernel
  have b8558 : edgeBlock 12 103 0 7 := fromChild (p := 1327) (by decide +kernel) grp51.1
  have b8559 : edgeBlock 12 103 1 6 := joinBlocks b8557 b8558
  have b8560 : edgeBlock 12 103 2 4 := joinBlocks b8556 b8559
  have b8561 : edgeBlock 12 103 3 0 := joinBlocks b8555 b8560
  have b8562 : edgeBlock 12 103 2 8 := by decide +kernel
  have b8563 : edgeBlock 12 103 2 12 := by decide +kernel
  have b8564 : edgeBlock 12 103 3 8 := joinBlocks b8562 b8563
  have b8565 : edgeBlock 12 103 4 0 := joinBlocks b8561 b8564
  have b8566 : edgeBlock 12 103 0 16 := fromChild (p := 3191) (by decide +kernel) grp181.1
  have b8567 : edgeBlock 12 103 0 17 := by decide +kernel
  have b8568 : edgeBlock 12 103 1 16 := joinBlocks b8566 b8567
  have b8569 : edgeBlock 12 103 1 18 := by decide +kernel
  have b8570 : edgeBlock 12 103 2 16 := joinBlocks b8568 b8569
  have b8571 : edgeBlock 12 103 2 20 := by decide +kernel
  have b8572 : edgeBlock 12 103 3 16 := joinBlocks b8570 b8571
  have b8573 : edgeBlock 12 103 3 24 := by decide +kernel
  have b8574 : edgeBlock 12 103 4 16 := joinBlocks b8572 b8573
  have b8575 : edgeBlock 12 103 5 0 := joinBlocks b8565 b8574
  exact b8575

set_option maxHeartbeats 0 in
private theorem grp268 : seedBlock 2 40 ∧ edgeBlock 12 107 0 0 ∧ edgeBlock 11 733 0 0 ∧ edgeBlock 10 6661 8 0 := by
  have b8576 : edgeBlock 12 103 5 32 := by decide +kernel
  have b8577 : edgeBlock 12 103 6 0 := joinBlocks grp267 b8576
  have b8578 : edgeBlock 12 103 6 64 := by decide +kernel
  have b8579 : edgeBlock 12 103 7 0 := joinBlocks b8577 b8578
  have b8580 : edgeBlock 12 103 7 128 := by decide +kernel
  have b8581 : edgeBlock 12 103 8 0 := joinBlocks b8579 b8580
  have b8582 : edgeBlock 12 103 8 256 := by decide +kernel
  have b8583 : edgeBlock 12 103 9 0 := joinBlocks b8581 b8582
  have b8584 : edgeBlock 12 103 9 512 := by decide +kernel
  have b8585 : edgeBlock 12 103 10 0 := joinBlocks b8583 b8584
  have b8586 : edgeBlock 12 103 10 1024 := by decide +kernel
  have b8587 : edgeBlock 12 103 11 0 := joinBlocks b8585 b8586
  have b8588 : passed 13 103 := fromEdges (by decide +kernel) b8587
  have b8589 : seedBlock 0 42 := seedFromChild b8588
  have b8590 : seedBlock 0 43 := by decide +kernel
  have b8591 : seedBlock 1 42 := joinBlocks b8589 b8590
  have b8592 : seedBlock 2 40 := joinBlocks grp263.1 b8591
  have b8593 : edgeBlock 11 929 8 0 := by decide +kernel
  have b8594 : edgeBlock 11 929 8 256 := by decide +kernel
  have b8595 : edgeBlock 11 929 9 0 := joinBlocks b8593 b8594
  have b8596 : edgeBlock 11 929 9 512 := by decide +kernel
  have b8597 : edgeBlock 11 929 10 0 := joinBlocks b8595 b8596
  have b8598 : passed 12 929 := fromEdges (by decide +kernel) b8597
  have b8599 : edgeBlock 12 107 0 0 := fromChild (p := 929) (by decide +kernel) b8598
  have b8600 : edgeBlock 11 733 0 0 := by decide +kernel
  have b8601 : edgeBlock 10 6661 5 0 := by decide +kernel
  have b8602 : edgeBlock 10 6661 5 32 := by decide +kernel
  have b8603 : edgeBlock 10 6661 6 0 := joinBlocks b8601 b8602
  have b8604 : edgeBlock 10 6661 6 64 := by decide +kernel
  have b8605 : edgeBlock 10 6661 7 0 := joinBlocks b8603 b8604
  have b8606 : edgeBlock 10 6661 7 128 := by decide +kernel
  have b8607 : edgeBlock 10 6661 8 0 := joinBlocks b8605 b8606
  exact ⟨b8592, b8599, b8600, b8607⟩

set_option maxHeartbeats 0 in
private theorem grp269 : edgeBlock 12 107 2 0 ∧ edgeBlock 11 1973 7 0 ∧ edgeBlock 11 1973 7 128 := by
  have b8608 : edgeBlock 10 6661 8 256 := by decide +kernel
  have b8609 : edgeBlock 10 6661 9 0 := joinBlocks grp268.2.2.2 b8608
  have b8610 : passed 11 6661 := fromEdges (by decide +kernel) b8609
  have b8611 : edgeBlock 11 733 0 1 := fromChild (p := 6661) (by decide +kernel) b8610
  have b8612 : edgeBlock 11 733 1 0 := joinBlocks grp268.2.2.1 b8611
  have b8613 : edgeBlock 11 733 1 2 := by decide +kernel
  have b8614 : edgeBlock 11 733 2 0 := joinBlocks b8612 b8613
  have b8615 : edgeBlock 11 733 2 4 := by decide +kernel
  have b8616 : edgeBlock 11 733 3 0 := joinBlocks b8614 b8615
  have b8617 : edgeBlock 11 733 3 8 := by decide +kernel
  have b8618 : edgeBlock 11 733 4 0 := joinBlocks b8616 b8617
  have b8619 : edgeBlock 11 733 3 16 := by decide +kernel
  have b8620 : edgeBlock 11 733 3 24 := by decide +kernel
  have b8621 : edgeBlock 11 733 4 16 := joinBlocks b8619 b8620
  have b8622 : edgeBlock 11 733 5 0 := joinBlocks b8618 b8621
  have b8623 : edgeBlock 11 733 5 32 := by decide +kernel
  have b8624 : edgeBlock 11 733 6 0 := joinBlocks b8622 b8623
  have b8625 : edgeBlock 11 733 6 64 := by decide +kernel
  have b8626 : edgeBlock 11 733 7 0 := joinBlocks b8624 b8625
  have b8627 : edgeBlock 11 733 7 128 := by decide +kernel
  have b8628 : edgeBlock 11 733 8 0 := joinBlocks b8626 b8627
  have b8629 : edgeBlock 11 733 8 256 := by decide +kernel
  have b8630 : edgeBlock 11 733 9 0 := joinBlocks b8628 b8629
  have b8631 : edgeBlock 11 733 9 512 := by decide +kernel
  have b8632 : edgeBlock 11 733 10 0 := joinBlocks b8630 b8631
  have b8633 : passed 12 733 := fromEdges (by decide +kernel) b8632
  have b8634 : edgeBlock 12 107 0 1 := fromChild (p := 733) (by decide +kernel) b8633
  have b8635 : edgeBlock 12 107 1 0 := joinBlocks grp268.2.1 b8634
  have b8636 : edgeBlock 12 107 1 2 := by decide +kernel
  have b8637 : edgeBlock 12 107 2 0 := joinBlocks b8635 b8636
  have b8638 : edgeBlock 11 1973 7 0 := by decide +kernel
  have b8639 : edgeBlock 11 1973 7 128 := by decide +kernel
  exact ⟨b8637, b8638, b8639⟩

set_option maxHeartbeats 0 in
private theorem grp270 : edgeBlock 12 107 11 0 := by
  have b8640 : edgeBlock 11 1973 8 0 := joinBlocks grp269.2.1 grp269.2.2
  have b8641 : edgeBlock 11 1973 8 256 := by decide +kernel
  have b8642 : edgeBlock 11 1973 9 0 := joinBlocks b8640 b8641
  have b8643 : passed 12 1973 := fromEdges (by decide +kernel) b8642
  have b8644 : edgeBlock 12 107 0 4 := fromChild (p := 1973) (by decide +kernel) b8643
  have b8645 : edgeBlock 12 107 0 5 := by decide +kernel
  have b8646 : edgeBlock 12 107 1 4 := joinBlocks b8644 b8645
  have b8647 : edgeBlock 12 107 0 6 := by decide +kernel
  have b8648 : edgeBlock 12 107 0 7 := fromChild (p := 1151) (by decide +kernel) grp52.1
  have b8649 : edgeBlock 12 107 1 6 := joinBlocks b8647 b8648
  have b8650 : edgeBlock 12 107 2 4 := joinBlocks b8646 b8649
  have b8651 : edgeBlock 12 107 3 0 := joinBlocks grp269.1 b8650
  have b8652 : edgeBlock 12 107 1 8 := by decide +kernel
  have b8653 : edgeBlock 12 107 1 10 := by decide +kernel
  have b8654 : edgeBlock 12 107 2 8 := joinBlocks b8652 b8653
  have b8655 : edgeBlock 12 107 2 12 := by decide +kernel
  have b8656 : edgeBlock 12 107 3 8 := joinBlocks b8654 b8655
  have b8657 : edgeBlock 12 107 4 0 := joinBlocks b8651 b8656
  have b8658 : edgeBlock 12 107 4 16 := by decide +kernel
  have b8659 : edgeBlock 12 107 5 0 := joinBlocks b8657 b8658
  have b8660 : edgeBlock 12 107 5 32 := by decide +kernel
  have b8661 : edgeBlock 12 107 6 0 := joinBlocks b8659 b8660
  have b8662 : edgeBlock 12 107 6 64 := by decide +kernel
  have b8663 : edgeBlock 12 107 7 0 := joinBlocks b8661 b8662
  have b8664 : edgeBlock 12 107 7 128 := by decide +kernel
  have b8665 : edgeBlock 12 107 8 0 := joinBlocks b8663 b8664
  have b8666 : edgeBlock 12 107 8 256 := by decide +kernel
  have b8667 : edgeBlock 12 107 9 0 := joinBlocks b8665 b8666
  have b8668 : edgeBlock 12 107 9 512 := by decide +kernel
  have b8669 : edgeBlock 12 107 10 0 := joinBlocks b8667 b8668
  have b8670 : edgeBlock 12 107 10 1024 := by decide +kernel
  have b8671 : edgeBlock 12 107 11 0 := joinBlocks b8669 b8670
  exact b8671

set_option maxHeartbeats 0 in
private theorem grp271 : seedBlock 0 44 ∧ edgeBlock 12 109 2 0 ∧ edgeBlock 12 109 1 4 ∧ edgeBlock 11 1511 4 0 ∧ edgeBlock 11 1511 4 16 := by
  have b8672 : passed 13 107 := fromEdges (by decide +kernel) grp270
  have b8673 : seedBlock 0 44 := seedFromChild b8672
  have b8674 : edgeBlock 12 109 2 0 := by decide +kernel
  have b8675 : edgeBlock 12 109 1 4 := by decide +kernel
  have b8676 : edgeBlock 10 6199 1 0 := by decide +kernel
  have b8677 : edgeBlock 10 6199 1 2 := by decide +kernel
  have b8678 : edgeBlock 10 6199 2 0 := joinBlocks b8676 b8677
  have b8679 : edgeBlock 10 6199 2 4 := by decide +kernel
  have b8680 : edgeBlock 10 6199 3 0 := joinBlocks b8678 b8679
  have b8681 : edgeBlock 10 6199 3 8 := by decide +kernel
  have b8682 : edgeBlock 10 6199 4 0 := joinBlocks b8680 b8681
  have b8683 : edgeBlock 10 6199 4 16 := by decide +kernel
  have b8684 : edgeBlock 10 6199 5 0 := joinBlocks b8682 b8683
  have b8685 : edgeBlock 10 6199 5 32 := by decide +kernel
  have b8686 : edgeBlock 10 6199 6 0 := joinBlocks b8684 b8685
  have b8687 : edgeBlock 10 6199 6 64 := by decide +kernel
  have b8688 : edgeBlock 10 6199 7 0 := joinBlocks b8686 b8687
  have b8689 : edgeBlock 10 6199 7 128 := by decide +kernel
  have b8690 : edgeBlock 10 6199 8 0 := joinBlocks b8688 b8689
  have b8691 : edgeBlock 10 6199 8 256 := by decide +kernel
  have b8692 : edgeBlock 10 6199 9 0 := joinBlocks b8690 b8691
  have b8693 : passed 11 6199 := fromEdges (by decide +kernel) b8692
  have b8694 : edgeBlock 11 1511 0 0 := fromChild (p := 6199) (by decide +kernel) b8693
  have b8695 : edgeBlock 11 1511 0 1 := by decide +kernel
  have b8696 : edgeBlock 11 1511 1 0 := joinBlocks b8694 b8695
  have b8697 : edgeBlock 11 1511 1 2 := by decide +kernel
  have b8698 : edgeBlock 11 1511 2 0 := joinBlocks b8696 b8697
  have b8699 : edgeBlock 11 1511 2 4 := by decide +kernel
  have b8700 : edgeBlock 11 1511 3 0 := joinBlocks b8698 b8699
  have b8701 : edgeBlock 11 1511 3 8 := by decide +kernel
  have b8702 : edgeBlock 11 1511 4 0 := joinBlocks b8700 b8701
  have b8703 : edgeBlock 11 1511 4 16 := by decide +kernel
  exact ⟨b8673, b8674, b8675, b8702, b8703⟩

set_option maxHeartbeats 0 in
private theorem grp272 : edgeBlock 12 109 4 0 ∧ edgeBlock 12 109 4 16 := by
  have b8704 : edgeBlock 11 1511 5 0 := joinBlocks grp271.2.2.2.1 grp271.2.2.2.2
  have b8705 : edgeBlock 11 1511 5 32 := by decide +kernel
  have b8706 : edgeBlock 11 1511 6 0 := joinBlocks b8704 b8705
  have b8707 : edgeBlock 11 1511 6 64 := by decide +kernel
  have b8708 : edgeBlock 11 1511 7 0 := joinBlocks b8706 b8707
  have b8709 : edgeBlock 11 1511 7 128 := by decide +kernel
  have b8710 : edgeBlock 11 1511 8 0 := joinBlocks b8708 b8709
  have b8711 : edgeBlock 11 1511 8 256 := by decide +kernel
  have b8712 : edgeBlock 11 1511 9 0 := joinBlocks b8710 b8711
  have b8713 : passed 12 1511 := fromEdges (by decide +kernel) b8712
  have b8714 : edgeBlock 12 109 0 6 := fromChild (p := 1511) (by decide +kernel) b8713
  have b8715 : edgeBlock 12 109 0 7 := by decide +kernel
  have b8716 : edgeBlock 12 109 1 6 := joinBlocks b8714 b8715
  have b8717 : edgeBlock 12 109 2 4 := joinBlocks grp271.2.2.1 b8716
  have b8718 : edgeBlock 12 109 3 0 := joinBlocks grp271.2.1 b8717
  have b8719 : edgeBlock 12 109 2 8 := by decide +kernel
  have b8720 : edgeBlock 12 109 0 12 := fromChild (p := 2467) (by decide +kernel) grp144.2.2.2.1
  have b8721 : edgeBlock 12 109 0 13 := by decide +kernel
  have b8722 : edgeBlock 12 109 1 12 := joinBlocks b8720 b8721
  have b8723 : edgeBlock 12 109 1 14 := by decide +kernel
  have b8724 : edgeBlock 12 109 2 12 := joinBlocks b8722 b8723
  have b8725 : edgeBlock 12 109 3 8 := joinBlocks b8719 b8724
  have b8726 : edgeBlock 12 109 4 0 := joinBlocks b8718 b8725
  have b8727 : edgeBlock 12 109 0 16 := fromChild (p := 2111) (by decide +kernel) grp181.2.1
  have b8728 : edgeBlock 12 109 0 17 := by decide +kernel
  have b8729 : edgeBlock 12 109 1 16 := joinBlocks b8727 b8728
  have b8730 : edgeBlock 12 109 1 18 := by decide +kernel
  have b8731 : edgeBlock 12 109 2 16 := joinBlocks b8729 b8730
  have b8732 : edgeBlock 12 109 2 20 := by decide +kernel
  have b8733 : edgeBlock 12 109 3 16 := joinBlocks b8731 b8732
  have b8734 : edgeBlock 12 109 3 24 := by decide +kernel
  have b8735 : edgeBlock 12 109 4 16 := joinBlocks b8733 b8734
  exact ⟨b8726, b8735⟩

set_option maxHeartbeats 0 in
private theorem grp273 : seedBlock 1 44 ∧ seedBlock 0 46 ∧ edgeBlock 12 113 2 0 := by
  have b8736 : edgeBlock 12 109 5 0 := joinBlocks grp272.1 grp272.2
  have b8737 : edgeBlock 12 109 4 32 := by decide +kernel
  have b8738 : edgeBlock 12 109 4 48 := by decide +kernel
  have b8739 : edgeBlock 12 109 5 32 := joinBlocks b8737 b8738
  have b8740 : edgeBlock 12 109 6 0 := joinBlocks b8736 b8739
  have b8741 : edgeBlock 12 109 6 64 := by decide +kernel
  have b8742 : edgeBlock 12 109 7 0 := joinBlocks b8740 b8741
  have b8743 : edgeBlock 12 109 7 128 := by decide +kernel
  have b8744 : edgeBlock 12 109 8 0 := joinBlocks b8742 b8743
  have b8745 : edgeBlock 12 109 8 256 := by decide +kernel
  have b8746 : edgeBlock 12 109 9 0 := joinBlocks b8744 b8745
  have b8747 : edgeBlock 12 109 9 512 := by decide +kernel
  have b8748 : edgeBlock 12 109 10 0 := joinBlocks b8746 b8747
  have b8749 : edgeBlock 12 109 10 1024 := by decide +kernel
  have b8750 : edgeBlock 12 109 11 0 := joinBlocks b8748 b8749
  have b8751 : passed 13 109 := fromEdges (by decide +kernel) b8750
  have b8752 : seedBlock 0 45 := seedFromChild b8751
  have b8753 : seedBlock 1 44 := joinBlocks grp271.1 b8752
  have b8754 : seedBlock 0 46 := by decide +kernel
  have b8755 : edgeBlock 12 113 1 0 := by decide +kernel
  have b8756 : edgeBlock 12 113 0 2 := by decide +kernel
  have b8757 : edgeBlock 11 1753 6 0 := by decide +kernel
  have b8758 : edgeBlock 11 1753 6 64 := by decide +kernel
  have b8759 : edgeBlock 11 1753 7 0 := joinBlocks b8757 b8758
  have b8760 : edgeBlock 11 1753 7 128 := by decide +kernel
  have b8761 : edgeBlock 11 1753 8 0 := joinBlocks b8759 b8760
  have b8762 : edgeBlock 11 1753 8 256 := by decide +kernel
  have b8763 : edgeBlock 11 1753 9 0 := joinBlocks b8761 b8762
  have b8764 : passed 12 1753 := fromEdges (by decide +kernel) b8763
  have b8765 : edgeBlock 12 113 0 3 := fromChild (p := 1753) (by decide +kernel) b8764
  have b8766 : edgeBlock 12 113 1 2 := joinBlocks b8756 b8765
  have b8767 : edgeBlock 12 113 2 0 := joinBlocks b8755 b8766
  exact ⟨b8753, b8754, b8767⟩

set_option maxHeartbeats 0 in
private theorem grp274 : edgeBlock 12 113 10 0 := by
  have b8768 : edgeBlock 12 113 1 4 := by decide +kernel
  have b8769 : edgeBlock 11 1039 5 0 := by decide +kernel
  have b8770 : edgeBlock 11 1039 5 32 := by decide +kernel
  have b8771 : edgeBlock 11 1039 6 0 := joinBlocks b8769 b8770
  have b8772 : edgeBlock 11 1039 6 64 := by decide +kernel
  have b8773 : edgeBlock 11 1039 7 0 := joinBlocks b8771 b8772
  have b8774 : edgeBlock 11 1039 7 128 := by decide +kernel
  have b8775 : edgeBlock 11 1039 8 0 := joinBlocks b8773 b8774
  have b8776 : edgeBlock 11 1039 8 256 := by decide +kernel
  have b8777 : edgeBlock 11 1039 9 0 := joinBlocks b8775 b8776
  have b8778 : passed 12 1039 := fromEdges (by decide +kernel) b8777
  have b8779 : edgeBlock 12 113 0 6 := fromChild (p := 1039) (by decide +kernel) b8778
  have b8780 : edgeBlock 12 113 0 7 := by decide +kernel
  have b8781 : edgeBlock 12 113 1 6 := joinBlocks b8779 b8780
  have b8782 : edgeBlock 12 113 2 4 := joinBlocks b8768 b8781
  have b8783 : edgeBlock 12 113 3 0 := joinBlocks grp273.2.2 b8782
  have b8784 : edgeBlock 12 113 3 8 := by decide +kernel
  have b8785 : edgeBlock 12 113 4 0 := joinBlocks b8783 b8784
  have b8786 : edgeBlock 12 113 3 16 := by decide +kernel
  have b8787 : edgeBlock 12 113 3 24 := by decide +kernel
  have b8788 : edgeBlock 12 113 4 16 := joinBlocks b8786 b8787
  have b8789 : edgeBlock 12 113 5 0 := joinBlocks b8785 b8788
  have b8790 : edgeBlock 12 113 5 32 := by decide +kernel
  have b8791 : edgeBlock 12 113 6 0 := joinBlocks b8789 b8790
  have b8792 : edgeBlock 12 113 6 64 := by decide +kernel
  have b8793 : edgeBlock 12 113 7 0 := joinBlocks b8791 b8792
  have b8794 : edgeBlock 12 113 7 128 := by decide +kernel
  have b8795 : edgeBlock 12 113 8 0 := joinBlocks b8793 b8794
  have b8796 : edgeBlock 12 113 8 256 := by decide +kernel
  have b8797 : edgeBlock 12 113 9 0 := joinBlocks b8795 b8796
  have b8798 : edgeBlock 12 113 9 512 := by decide +kernel
  have b8799 : edgeBlock 12 113 10 0 := joinBlocks b8797 b8798
  exact b8799

set_option maxHeartbeats 0 in
private theorem grp275 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ edgeBlock 12 131 1 0 ∧ edgeBlock 12 131 0 2 ∧ edgeBlock 11 1069 7 0 := by
  have b8800 : edgeBlock 12 113 10 1024 := by decide +kernel
  have b8801 : edgeBlock 12 113 11 0 := joinBlocks grp274 b8800
  have b8802 : passed 13 113 := fromEdges (by decide +kernel) b8801
  have b8803 : seedBlock 0 47 := seedFromChild b8802
  have b8804 : seedBlock 1 46 := joinBlocks grp273.2.1 b8803
  have b8805 : seedBlock 2 44 := joinBlocks grp273.1 b8804
  have b8806 : seedBlock 3 40 := joinBlocks grp268.1 b8805
  have b8807 : seedBlock 4 32 := joinBlocks grp261.1 b8806
  have b8808 : seedBlock 2 48 := by decide +kernel
  have b8809 : seedBlock 1 52 := by decide +kernel
  have b8810 : edgeBlock 12 127 8 0 := by decide +kernel
  have b8811 : edgeBlock 12 127 8 256 := by decide +kernel
  have b8812 : edgeBlock 12 127 9 0 := joinBlocks b8810 b8811
  have b8813 : edgeBlock 12 127 9 512 := by decide +kernel
  have b8814 : edgeBlock 12 127 10 0 := joinBlocks b8812 b8813
  have b8815 : edgeBlock 12 127 10 1024 := by decide +kernel
  have b8816 : edgeBlock 12 127 11 0 := joinBlocks b8814 b8815
  have b8817 : passed 13 127 := fromEdges (by decide +kernel) b8816
  have b8818 : seedBlock 0 54 := seedFromChild b8817
  have b8819 : seedBlock 0 55 := by decide +kernel
  have b8820 : seedBlock 1 54 := joinBlocks b8818 b8819
  have b8821 : seedBlock 2 52 := joinBlocks b8809 b8820
  have b8822 : seedBlock 3 48 := joinBlocks b8808 b8821
  have b8823 : edgeBlock 12 131 1 0 := by decide +kernel
  have b8824 : edgeBlock 12 131 0 2 := by decide +kernel
  have b8825 : edgeBlock 11 1069 4 0 := by decide +kernel
  have b8826 : edgeBlock 11 1069 4 16 := by decide +kernel
  have b8827 : edgeBlock 11 1069 5 0 := joinBlocks b8825 b8826
  have b8828 : edgeBlock 11 1069 5 32 := by decide +kernel
  have b8829 : edgeBlock 11 1069 6 0 := joinBlocks b8827 b8828
  have b8830 : edgeBlock 11 1069 6 64 := by decide +kernel
  have b8831 : edgeBlock 11 1069 7 0 := joinBlocks b8829 b8830
  exact ⟨b8807, b8822, b8823, b8824, b8831⟩

set_option maxHeartbeats 0 in
private theorem grp276 : edgeBlock 12 131 9 0 := by
  have b8832 : edgeBlock 11 1069 7 128 := by decide +kernel
  have b8833 : edgeBlock 11 1069 8 0 := joinBlocks grp275.2.2.2.2 b8832
  have b8834 : edgeBlock 11 1069 8 256 := by decide +kernel
  have b8835 : edgeBlock 11 1069 9 0 := joinBlocks b8833 b8834
  have b8836 : passed 12 1069 := fromEdges (by decide +kernel) b8835
  have b8837 : edgeBlock 12 131 0 3 := fromChild (p := 1069) (by decide +kernel) b8836
  have b8838 : edgeBlock 12 131 1 2 := joinBlocks grp275.2.2.2.1 b8837
  have b8839 : edgeBlock 12 131 2 0 := joinBlocks grp275.2.2.1 b8838
  have b8840 : edgeBlock 12 131 1 4 := by decide +kernel
  have b8841 : edgeBlock 12 131 0 6 := by decide +kernel
  have b8842 : edgeBlock 12 131 0 7 := fromChild (p := 2521) (by decide +kernel) grp52.2.1
  have b8843 : edgeBlock 12 131 1 6 := joinBlocks b8841 b8842
  have b8844 : edgeBlock 12 131 2 4 := joinBlocks b8840 b8843
  have b8845 : edgeBlock 12 131 3 0 := joinBlocks b8839 b8844
  have b8846 : edgeBlock 12 131 0 8 := by decide +kernel
  have b8847 : edgeBlock 12 131 0 9 := fromChild (p := 2621) (by decide +kernel) grp113.1
  have b8848 : edgeBlock 12 131 1 8 := joinBlocks b8846 b8847
  have b8849 : edgeBlock 12 131 1 10 := by decide +kernel
  have b8850 : edgeBlock 12 131 2 8 := joinBlocks b8848 b8849
  have b8851 : edgeBlock 12 131 2 12 := by decide +kernel
  have b8852 : edgeBlock 12 131 3 8 := joinBlocks b8850 b8851
  have b8853 : edgeBlock 12 131 4 0 := joinBlocks b8845 b8852
  have b8854 : edgeBlock 12 131 4 16 := by decide +kernel
  have b8855 : edgeBlock 12 131 5 0 := joinBlocks b8853 b8854
  have b8856 : edgeBlock 12 131 5 32 := by decide +kernel
  have b8857 : edgeBlock 12 131 6 0 := joinBlocks b8855 b8856
  have b8858 : edgeBlock 12 131 6 64 := by decide +kernel
  have b8859 : edgeBlock 12 131 7 0 := joinBlocks b8857 b8858
  have b8860 : edgeBlock 12 131 7 128 := by decide +kernel
  have b8861 : edgeBlock 12 131 8 0 := joinBlocks b8859 b8860
  have b8862 : edgeBlock 12 131 8 256 := by decide +kernel
  have b8863 : edgeBlock 12 131 9 0 := joinBlocks b8861 b8862
  exact b8863

set_option maxHeartbeats 0 in
private theorem grp277 : seedBlock 1 56 ∧ seedBlock 0 58 ∧ edgeBlock 12 137 4 0 ∧ edgeBlock 12 137 3 16 ∧ edgeBlock 12 137 3 24 := by
  have b8864 : edgeBlock 12 131 9 512 := by decide +kernel
  have b8865 : edgeBlock 12 131 10 0 := joinBlocks grp276 b8864
  have b8866 : passed 13 131 := fromEdges (by decide +kernel) b8865
  have b8867 : seedBlock 0 56 := seedFromChild b8866
  have b8868 : seedBlock 0 57 := by decide +kernel
  have b8869 : seedBlock 1 56 := joinBlocks b8867 b8868
  have b8870 : seedBlock 0 58 := by decide +kernel
  have b8871 : edgeBlock 12 137 1 0 := by decide +kernel
  have b8872 : edgeBlock 12 137 0 2 := by decide +kernel
  have b8873 : edgeBlock 11 1597 7 0 := by decide +kernel
  have b8874 : edgeBlock 11 1597 7 128 := by decide +kernel
  have b8875 : edgeBlock 11 1597 8 0 := joinBlocks b8873 b8874
  have b8876 : edgeBlock 11 1597 8 256 := by decide +kernel
  have b8877 : edgeBlock 11 1597 9 0 := joinBlocks b8875 b8876
  have b8878 : passed 12 1597 := fromEdges (by decide +kernel) b8877
  have b8879 : edgeBlock 12 137 0 3 := fromChild (p := 1597) (by decide +kernel) b8878
  have b8880 : edgeBlock 12 137 1 2 := joinBlocks b8872 b8879
  have b8881 : edgeBlock 12 137 2 0 := joinBlocks b8871 b8880
  have b8882 : edgeBlock 12 137 2 4 := by decide +kernel
  have b8883 : edgeBlock 12 137 3 0 := joinBlocks b8881 b8882
  have b8884 : edgeBlock 12 137 2 8 := by decide +kernel
  have b8885 : edgeBlock 12 137 0 12 := by decide +kernel
  have b8886 : edgeBlock 12 137 0 13 := by decide +kernel
  have b8887 : edgeBlock 12 137 1 12 := joinBlocks b8885 b8886
  have b8888 : edgeBlock 12 137 1 14 := by decide +kernel
  have b8889 : edgeBlock 12 137 2 12 := joinBlocks b8887 b8888
  have b8890 : edgeBlock 12 137 3 8 := joinBlocks b8884 b8889
  have b8891 : edgeBlock 12 137 4 0 := joinBlocks b8883 b8890
  have b8892 : edgeBlock 12 137 2 16 := by decide +kernel
  have b8893 : edgeBlock 12 137 2 20 := by decide +kernel
  have b8894 : edgeBlock 12 137 3 16 := joinBlocks b8892 b8893
  have b8895 : edgeBlock 12 137 3 24 := by decide +kernel
  exact ⟨b8869, b8870, b8891, b8894, b8895⟩

set_option maxHeartbeats 0 in
private theorem grp278 : seedBlock 2 56 ∧ edgeBlock 12 139 0 0 ∧ edgeBlock 11 719 0 0 ∧ edgeBlock 10 4793 7 0 ∧ edgeBlock 10 4793 7 128 := by
  have b8896 : edgeBlock 12 137 4 16 := joinBlocks grp277.2.2.2.1 grp277.2.2.2.2
  have b8897 : edgeBlock 12 137 5 0 := joinBlocks grp277.2.2.1 b8896
  have b8898 : edgeBlock 12 137 5 32 := by decide +kernel
  have b8899 : edgeBlock 12 137 6 0 := joinBlocks b8897 b8898
  have b8900 : edgeBlock 12 137 6 64 := by decide +kernel
  have b8901 : edgeBlock 12 137 7 0 := joinBlocks b8899 b8900
  have b8902 : edgeBlock 12 137 7 128 := by decide +kernel
  have b8903 : edgeBlock 12 137 8 0 := joinBlocks b8901 b8902
  have b8904 : edgeBlock 12 137 8 256 := by decide +kernel
  have b8905 : edgeBlock 12 137 9 0 := joinBlocks b8903 b8904
  have b8906 : edgeBlock 12 137 9 512 := by decide +kernel
  have b8907 : edgeBlock 12 137 10 0 := joinBlocks b8905 b8906
  have b8908 : passed 13 137 := fromEdges (by decide +kernel) b8907
  have b8909 : seedBlock 0 59 := seedFromChild b8908
  have b8910 : seedBlock 1 58 := joinBlocks grp277.2.1 b8909
  have b8911 : seedBlock 2 56 := joinBlocks grp277.1 b8910
  have b8912 : edgeBlock 12 139 0 0 := by decide +kernel
  have b8913 : edgeBlock 11 719 0 0 := by decide +kernel
  have b8914 : edgeBlock 10 4793 1 0 := by decide +kernel
  have b8915 : edgeBlock 10 4793 1 2 := by decide +kernel
  have b8916 : edgeBlock 10 4793 2 0 := joinBlocks b8914 b8915
  have b8917 : edgeBlock 10 4793 2 4 := by decide +kernel
  have b8918 : edgeBlock 10 4793 3 0 := joinBlocks b8916 b8917
  have b8919 : edgeBlock 10 4793 3 8 := by decide +kernel
  have b8920 : edgeBlock 10 4793 4 0 := joinBlocks b8918 b8919
  have b8921 : edgeBlock 10 4793 4 16 := by decide +kernel
  have b8922 : edgeBlock 10 4793 5 0 := joinBlocks b8920 b8921
  have b8923 : edgeBlock 10 4793 5 32 := by decide +kernel
  have b8924 : edgeBlock 10 4793 6 0 := joinBlocks b8922 b8923
  have b8925 : edgeBlock 10 4793 6 64 := by decide +kernel
  have b8926 : edgeBlock 10 4793 7 0 := joinBlocks b8924 b8925
  have b8927 : edgeBlock 10 4793 7 128 := by decide +kernel
  exact ⟨b8911, b8912, b8913, b8926, b8927⟩

set_option maxHeartbeats 0 in
private theorem grp279 : edgeBlock 12 139 1 0 ∧ edgeBlock 12 139 0 2 ∧ edgeBlock 11 1277 6 0 ∧ edgeBlock 11 1277 6 64 := by
  have b8928 : edgeBlock 10 4793 8 0 := joinBlocks grp278.2.2.2.1 grp278.2.2.2.2
  have b8929 : edgeBlock 10 4793 8 256 := by decide +kernel
  have b8930 : edgeBlock 10 4793 9 0 := joinBlocks b8928 b8929
  have b8931 : passed 11 4793 := fromEdges (by decide +kernel) b8930
  have b8932 : edgeBlock 11 719 0 1 := fromChild (p := 4793) (by decide +kernel) b8931
  have b8933 : edgeBlock 11 719 1 0 := joinBlocks grp278.2.2.1 b8932
  have b8934 : edgeBlock 11 719 1 2 := by decide +kernel
  have b8935 : edgeBlock 11 719 2 0 := joinBlocks b8933 b8934
  have b8936 : edgeBlock 11 719 2 4 := by decide +kernel
  have b8937 : edgeBlock 11 719 3 0 := joinBlocks b8935 b8936
  have b8938 : edgeBlock 11 719 3 8 := by decide +kernel
  have b8939 : edgeBlock 11 719 4 0 := joinBlocks b8937 b8938
  have b8940 : edgeBlock 11 719 4 16 := by decide +kernel
  have b8941 : edgeBlock 11 719 5 0 := joinBlocks b8939 b8940
  have b8942 : edgeBlock 11 719 5 32 := by decide +kernel
  have b8943 : edgeBlock 11 719 6 0 := joinBlocks b8941 b8942
  have b8944 : edgeBlock 11 719 6 64 := by decide +kernel
  have b8945 : edgeBlock 11 719 7 0 := joinBlocks b8943 b8944
  have b8946 : edgeBlock 11 719 7 128 := by decide +kernel
  have b8947 : edgeBlock 11 719 8 0 := joinBlocks b8945 b8946
  have b8948 : edgeBlock 11 719 8 256 := by decide +kernel
  have b8949 : edgeBlock 11 719 9 0 := joinBlocks b8947 b8948
  have b8950 : edgeBlock 11 719 9 512 := by decide +kernel
  have b8951 : edgeBlock 11 719 10 0 := joinBlocks b8949 b8950
  have b8952 : passed 12 719 := fromEdges (by decide +kernel) b8951
  have b8953 : edgeBlock 12 139 0 1 := fromChild (p := 719) (by decide +kernel) b8952
  have b8954 : edgeBlock 12 139 1 0 := joinBlocks grp278.2.1 b8953
  have b8955 : edgeBlock 12 139 0 2 := by decide +kernel
  have b8956 : edgeBlock 11 1277 5 0 := by decide +kernel
  have b8957 : edgeBlock 11 1277 5 32 := by decide +kernel
  have b8958 : edgeBlock 11 1277 6 0 := joinBlocks b8956 b8957
  have b8959 : edgeBlock 11 1277 6 64 := by decide +kernel
  exact ⟨b8954, b8955, b8958, b8959⟩

set_option maxHeartbeats 0 in
private theorem grp280 : passed 13 139 := by
  have b8960 : edgeBlock 11 1277 7 0 := joinBlocks grp279.2.2.1 grp279.2.2.2
  have b8961 : edgeBlock 11 1277 7 128 := by decide +kernel
  have b8962 : edgeBlock 11 1277 8 0 := joinBlocks b8960 b8961
  have b8963 : edgeBlock 11 1277 8 256 := by decide +kernel
  have b8964 : edgeBlock 11 1277 9 0 := joinBlocks b8962 b8963
  have b8965 : passed 12 1277 := fromEdges (by decide +kernel) b8964
  have b8966 : edgeBlock 12 139 0 3 := fromChild (p := 1277) (by decide +kernel) b8965
  have b8967 : edgeBlock 12 139 1 2 := joinBlocks grp279.2.1 b8966
  have b8968 : edgeBlock 12 139 2 0 := joinBlocks grp279.1 b8967
  have b8969 : edgeBlock 12 139 1 4 := by decide +kernel
  have b8970 : edgeBlock 12 139 0 6 := by decide +kernel
  have b8971 : edgeBlock 12 139 0 7 := fromChild (p := 2213) (by decide +kernel) grp53.1
  have b8972 : edgeBlock 12 139 1 6 := joinBlocks b8970 b8971
  have b8973 : edgeBlock 12 139 2 4 := joinBlocks b8969 b8972
  have b8974 : edgeBlock 12 139 3 0 := joinBlocks b8968 b8973
  have b8975 : edgeBlock 12 139 3 8 := by decide +kernel
  have b8976 : edgeBlock 12 139 4 0 := joinBlocks b8974 b8975
  have b8977 : edgeBlock 12 139 3 16 := by decide +kernel
  have b8978 : edgeBlock 12 139 3 24 := by decide +kernel
  have b8979 : edgeBlock 12 139 4 16 := joinBlocks b8977 b8978
  have b8980 : edgeBlock 12 139 5 0 := joinBlocks b8976 b8979
  have b8981 : edgeBlock 12 139 5 32 := by decide +kernel
  have b8982 : edgeBlock 12 139 6 0 := joinBlocks b8980 b8981
  have b8983 : edgeBlock 12 139 6 64 := by decide +kernel
  have b8984 : edgeBlock 12 139 7 0 := joinBlocks b8982 b8983
  have b8985 : edgeBlock 12 139 7 128 := by decide +kernel
  have b8986 : edgeBlock 12 139 8 0 := joinBlocks b8984 b8985
  have b8987 : edgeBlock 12 139 8 256 := by decide +kernel
  have b8988 : edgeBlock 12 139 9 0 := joinBlocks b8986 b8987
  have b8989 : edgeBlock 12 139 9 512 := by decide +kernel
  have b8990 : edgeBlock 12 139 10 0 := joinBlocks b8988 b8989
  have b8991 : passed 13 139 := fromEdges (by decide +kernel) b8990
  exact b8991

set_option maxHeartbeats 0 in
private theorem grp281 : seedBlock 6 0 ∧ seedBlock 0 64 ∧ edgeBlock 12 149 2 0 ∧ edgeBlock 10 6709 5 0 := by
  have b8992 : seedBlock 0 60 := seedFromChild grp280
  have b8993 : seedBlock 0 61 := by decide +kernel
  have b8994 : seedBlock 1 60 := joinBlocks b8992 b8993
  have b8995 : seedBlock 1 62 := by decide +kernel
  have b8996 : seedBlock 2 60 := joinBlocks b8994 b8995
  have b8997 : seedBlock 3 56 := joinBlocks grp278.1 b8996
  have b8998 : seedBlock 4 48 := joinBlocks grp275.2.1 b8997
  have b8999 : seedBlock 5 32 := joinBlocks grp275.1 b8998
  have b9000 : seedBlock 6 0 := joinBlocks grp246.1 b8999
  have b9001 : seedBlock 0 64 := by decide +kernel
  have b9002 : edgeBlock 12 149 0 0 := by decide +kernel
  have b9003 : edgeBlock 11 1601 8 0 := by decide +kernel
  have b9004 : edgeBlock 11 1601 8 256 := by decide +kernel
  have b9005 : edgeBlock 11 1601 9 0 := joinBlocks b9003 b9004
  have b9006 : passed 12 1601 := fromEdges (by decide +kernel) b9005
  have b9007 : edgeBlock 12 149 0 1 := fromChild (p := 1601) (by decide +kernel) b9006
  have b9008 : edgeBlock 12 149 1 0 := joinBlocks b9002 b9007
  have b9009 : edgeBlock 12 149 1 2 := by decide +kernel
  have b9010 : edgeBlock 12 149 2 0 := joinBlocks b9008 b9009
  have b9011 : edgeBlock 10 6709 0 0 := by decide +kernel
  have b9012 : edgeBlock 10 6709 0 1 := by decide +kernel
  have b9013 : edgeBlock 10 6709 1 0 := joinBlocks b9011 b9012
  have b9014 : edgeBlock 10 6709 1 2 := by decide +kernel
  have b9015 : edgeBlock 10 6709 2 0 := joinBlocks b9013 b9014
  have b9016 : edgeBlock 10 6709 1 4 := by decide +kernel
  have b9017 : edgeBlock 10 6709 1 6 := by decide +kernel
  have b9018 : edgeBlock 10 6709 2 4 := joinBlocks b9016 b9017
  have b9019 : edgeBlock 10 6709 3 0 := joinBlocks b9015 b9018
  have b9020 : edgeBlock 10 6709 3 8 := by decide +kernel
  have b9021 : edgeBlock 10 6709 4 0 := joinBlocks b9019 b9020
  have b9022 : edgeBlock 10 6709 4 16 := by decide +kernel
  have b9023 : edgeBlock 10 6709 5 0 := joinBlocks b9021 b9022
  exact ⟨b9000, b9001, b9010, b9023⟩

set_option maxHeartbeats 0 in
private theorem grp282 : edgeBlock 11 1103 4 0 := by
  have b9024 : edgeBlock 10 6709 5 32 := by decide +kernel
  have b9025 : edgeBlock 10 6709 6 0 := joinBlocks grp281.2.2.2 b9024
  have b9026 : edgeBlock 10 6709 6 64 := by decide +kernel
  have b9027 : edgeBlock 10 6709 7 0 := joinBlocks b9025 b9026
  have b9028 : edgeBlock 10 6709 7 128 := by decide +kernel
  have b9029 : edgeBlock 10 6709 8 0 := joinBlocks b9027 b9028
  have b9030 : edgeBlock 10 6709 8 256 := by decide +kernel
  have b9031 : edgeBlock 10 6709 9 0 := joinBlocks b9029 b9030
  have b9032 : passed 11 6709 := fromEdges (by decide +kernel) b9031
  have b9033 : edgeBlock 11 1103 0 0 := fromChild (p := 6709) (by decide +kernel) b9032
  have b9034 : edgeBlock 10 4751 3 0 := by decide +kernel
  have b9035 : edgeBlock 10 4751 3 8 := by decide +kernel
  have b9036 : edgeBlock 10 4751 4 0 := joinBlocks b9034 b9035
  have b9037 : edgeBlock 10 4751 4 16 := by decide +kernel
  have b9038 : edgeBlock 10 4751 5 0 := joinBlocks b9036 b9037
  have b9039 : edgeBlock 10 4751 5 32 := by decide +kernel
  have b9040 : edgeBlock 10 4751 6 0 := joinBlocks b9038 b9039
  have b9041 : edgeBlock 10 4751 6 64 := by decide +kernel
  have b9042 : edgeBlock 10 4751 7 0 := joinBlocks b9040 b9041
  have b9043 : edgeBlock 10 4751 7 128 := by decide +kernel
  have b9044 : edgeBlock 10 4751 8 0 := joinBlocks b9042 b9043
  have b9045 : edgeBlock 10 4751 8 256 := by decide +kernel
  have b9046 : edgeBlock 10 4751 9 0 := joinBlocks b9044 b9045
  have b9047 : passed 11 4751 := fromEdges (by decide +kernel) b9046
  have b9048 : edgeBlock 11 1103 0 1 := fromChild (p := 4751) (by decide +kernel) b9047
  have b9049 : edgeBlock 11 1103 1 0 := joinBlocks b9033 b9048
  have b9050 : edgeBlock 11 1103 1 2 := by decide +kernel
  have b9051 : edgeBlock 11 1103 2 0 := joinBlocks b9049 b9050
  have b9052 : edgeBlock 11 1103 2 4 := by decide +kernel
  have b9053 : edgeBlock 11 1103 3 0 := joinBlocks b9051 b9052
  have b9054 : edgeBlock 11 1103 3 8 := by decide +kernel
  have b9055 : edgeBlock 11 1103 4 0 := joinBlocks b9053 b9054
  exact b9055

set_option maxHeartbeats 0 in
private theorem grp283 : passed 13 149 := by
  have b9056 : edgeBlock 11 1103 4 16 := by decide +kernel
  have b9057 : edgeBlock 11 1103 5 0 := joinBlocks grp282 b9056
  have b9058 : edgeBlock 11 1103 5 32 := by decide +kernel
  have b9059 : edgeBlock 11 1103 6 0 := joinBlocks b9057 b9058
  have b9060 : edgeBlock 11 1103 6 64 := by decide +kernel
  have b9061 : edgeBlock 11 1103 7 0 := joinBlocks b9059 b9060
  have b9062 : edgeBlock 11 1103 7 128 := by decide +kernel
  have b9063 : edgeBlock 11 1103 8 0 := joinBlocks b9061 b9062
  have b9064 : edgeBlock 11 1103 8 256 := by decide +kernel
  have b9065 : edgeBlock 11 1103 9 0 := joinBlocks b9063 b9064
  have b9066 : passed 12 1103 := fromEdges (by decide +kernel) b9065
  have b9067 : edgeBlock 12 149 0 4 := fromChild (p := 1103) (by decide +kernel) b9066
  have b9068 : edgeBlock 12 149 0 5 := by decide +kernel
  have b9069 : edgeBlock 12 149 1 4 := joinBlocks b9067 b9068
  have b9070 : edgeBlock 12 149 1 6 := by decide +kernel
  have b9071 : edgeBlock 12 149 2 4 := joinBlocks b9069 b9070
  have b9072 : edgeBlock 12 149 3 0 := joinBlocks grp281.2.2.1 b9071
  have b9073 : edgeBlock 12 149 3 8 := by decide +kernel
  have b9074 : edgeBlock 12 149 4 0 := joinBlocks b9072 b9073
  have b9075 : edgeBlock 12 149 4 16 := by decide +kernel
  have b9076 : edgeBlock 12 149 5 0 := joinBlocks b9074 b9075
  have b9077 : edgeBlock 12 149 5 32 := by decide +kernel
  have b9078 : edgeBlock 12 149 6 0 := joinBlocks b9076 b9077
  have b9079 : edgeBlock 12 149 6 64 := by decide +kernel
  have b9080 : edgeBlock 12 149 7 0 := joinBlocks b9078 b9079
  have b9081 : edgeBlock 12 149 7 128 := by decide +kernel
  have b9082 : edgeBlock 12 149 8 0 := joinBlocks b9080 b9081
  have b9083 : edgeBlock 12 149 8 256 := by decide +kernel
  have b9084 : edgeBlock 12 149 9 0 := joinBlocks b9082 b9083
  have b9085 : edgeBlock 12 149 9 512 := by decide +kernel
  have b9086 : edgeBlock 12 149 10 0 := joinBlocks b9084 b9085
  have b9087 : passed 13 149 := fromEdges (by decide +kernel) b9086
  exact b9087

set_option maxHeartbeats 0 in
private theorem grp284 : seedBlock 1 64 ∧ passed 12 829 := by
  have b9088 : seedBlock 0 65 := seedFromChild grp283
  have b9089 : seedBlock 1 64 := joinBlocks grp281.2.1 b9088
  have b9090 : edgeBlock 10 4481 6 0 := by decide +kernel
  have b9091 : edgeBlock 10 4481 6 64 := by decide +kernel
  have b9092 : edgeBlock 10 4481 7 0 := joinBlocks b9090 b9091
  have b9093 : edgeBlock 10 4481 7 128 := by decide +kernel
  have b9094 : edgeBlock 10 4481 8 0 := joinBlocks b9092 b9093
  have b9095 : edgeBlock 10 4481 8 256 := by decide +kernel
  have b9096 : edgeBlock 10 4481 9 0 := joinBlocks b9094 b9095
  have b9097 : passed 11 4481 := fromEdges (by decide +kernel) b9096
  have b9098 : edgeBlock 11 829 0 0 := fromChild (p := 4481) (by decide +kernel) b9097
  have b9099 : edgeBlock 11 829 0 1 := by decide +kernel
  have b9100 : edgeBlock 11 829 1 0 := joinBlocks b9098 b9099
  have b9101 : edgeBlock 11 829 1 2 := by decide +kernel
  have b9102 : edgeBlock 11 829 2 0 := joinBlocks b9100 b9101
  have b9103 : edgeBlock 11 829 2 4 := by decide +kernel
  have b9104 : edgeBlock 11 829 3 0 := joinBlocks b9102 b9103
  have b9105 : edgeBlock 11 829 3 8 := by decide +kernel
  have b9106 : edgeBlock 11 829 4 0 := joinBlocks b9104 b9105
  have b9107 : edgeBlock 11 829 4 16 := by decide +kernel
  have b9108 : edgeBlock 11 829 5 0 := joinBlocks b9106 b9107
  have b9109 : edgeBlock 11 829 5 32 := by decide +kernel
  have b9110 : edgeBlock 11 829 6 0 := joinBlocks b9108 b9109
  have b9111 : edgeBlock 11 829 6 64 := by decide +kernel
  have b9112 : edgeBlock 11 829 7 0 := joinBlocks b9110 b9111
  have b9113 : edgeBlock 11 829 7 128 := by decide +kernel
  have b9114 : edgeBlock 11 829 8 0 := joinBlocks b9112 b9113
  have b9115 : edgeBlock 11 829 8 256 := by decide +kernel
  have b9116 : edgeBlock 11 829 9 0 := joinBlocks b9114 b9115
  have b9117 : edgeBlock 11 829 9 512 := by decide +kernel
  have b9118 : edgeBlock 11 829 10 0 := joinBlocks b9116 b9117
  have b9119 : passed 12 829 := fromEdges (by decide +kernel) b9118
  exact ⟨b9089, b9119⟩

set_option maxHeartbeats 0 in
private theorem grp285 : edgeBlock 12 151 1 0 ∧ edgeBlock 12 151 0 2 ∧ edgeBlock 11 1523 8 0 ∧ edgeBlock 11 1523 8 256 := by
  have b9120 : edgeBlock 12 151 0 0 := fromChild (p := 829) (by decide +kernel) grp284.2
  have b9121 : edgeBlock 12 151 0 1 := by decide +kernel
  have b9122 : edgeBlock 12 151 1 0 := joinBlocks b9120 b9121
  have b9123 : edgeBlock 12 151 0 2 := by decide +kernel
  have b9124 : edgeBlock 11 1523 0 0 := by decide +kernel
  have b9125 : edgeBlock 10 10597 4 0 := by decide +kernel
  have b9126 : edgeBlock 10 10597 4 16 := by decide +kernel
  have b9127 : edgeBlock 10 10597 5 0 := joinBlocks b9125 b9126
  have b9128 : edgeBlock 10 10597 5 32 := by decide +kernel
  have b9129 : edgeBlock 10 10597 6 0 := joinBlocks b9127 b9128
  have b9130 : edgeBlock 10 10597 6 64 := by decide +kernel
  have b9131 : edgeBlock 10 10597 7 0 := joinBlocks b9129 b9130
  have b9132 : edgeBlock 10 10597 7 128 := by decide +kernel
  have b9133 : edgeBlock 10 10597 8 0 := joinBlocks b9131 b9132
  have b9134 : passed 11 10597 := fromEdges (by decide +kernel) b9133
  have b9135 : edgeBlock 11 1523 0 1 := fromChild (p := 10597) (by decide +kernel) b9134
  have b9136 : edgeBlock 11 1523 1 0 := joinBlocks b9124 b9135
  have b9137 : edgeBlock 11 1523 1 2 := by decide +kernel
  have b9138 : edgeBlock 11 1523 2 0 := joinBlocks b9136 b9137
  have b9139 : edgeBlock 11 1523 2 4 := by decide +kernel
  have b9140 : edgeBlock 11 1523 3 0 := joinBlocks b9138 b9139
  have b9141 : edgeBlock 11 1523 3 8 := by decide +kernel
  have b9142 : edgeBlock 11 1523 4 0 := joinBlocks b9140 b9141
  have b9143 : edgeBlock 11 1523 4 16 := by decide +kernel
  have b9144 : edgeBlock 11 1523 5 0 := joinBlocks b9142 b9143
  have b9145 : edgeBlock 11 1523 5 32 := by decide +kernel
  have b9146 : edgeBlock 11 1523 6 0 := joinBlocks b9144 b9145
  have b9147 : edgeBlock 11 1523 6 64 := by decide +kernel
  have b9148 : edgeBlock 11 1523 7 0 := joinBlocks b9146 b9147
  have b9149 : edgeBlock 11 1523 7 128 := by decide +kernel
  have b9150 : edgeBlock 11 1523 8 0 := joinBlocks b9148 b9149
  have b9151 : edgeBlock 11 1523 8 256 := by decide +kernel
  exact ⟨b9122, b9123, b9150, b9151⟩

set_option maxHeartbeats 0 in
private theorem grp286 : seedBlock 2 64 := by
  have b9152 : edgeBlock 11 1523 9 0 := joinBlocks grp285.2.2.1 grp285.2.2.2
  have b9153 : passed 12 1523 := fromEdges (by decide +kernel) b9152
  have b9154 : edgeBlock 12 151 0 3 := fromChild (p := 1523) (by decide +kernel) b9153
  have b9155 : edgeBlock 12 151 1 2 := joinBlocks grp285.2.1 b9154
  have b9156 : edgeBlock 12 151 2 0 := joinBlocks grp285.1 b9155
  have b9157 : edgeBlock 12 151 2 4 := by decide +kernel
  have b9158 : edgeBlock 12 151 3 0 := joinBlocks b9156 b9157
  have b9159 : edgeBlock 12 151 0 8 := by decide +kernel
  have b9160 : edgeBlock 12 151 0 9 := fromChild (p := 2203) (by decide +kernel) grp113.2.2.2.1
  have b9161 : edgeBlock 12 151 1 8 := joinBlocks b9159 b9160
  have b9162 : edgeBlock 12 151 1 10 := by decide +kernel
  have b9163 : edgeBlock 12 151 2 8 := joinBlocks b9161 b9162
  have b9164 : edgeBlock 12 151 2 12 := by decide +kernel
  have b9165 : edgeBlock 12 151 3 8 := joinBlocks b9163 b9164
  have b9166 : edgeBlock 12 151 4 0 := joinBlocks b9158 b9165
  have b9167 : edgeBlock 12 151 4 16 := by decide +kernel
  have b9168 : edgeBlock 12 151 5 0 := joinBlocks b9166 b9167
  have b9169 : edgeBlock 12 151 5 32 := by decide +kernel
  have b9170 : edgeBlock 12 151 6 0 := joinBlocks b9168 b9169
  have b9171 : edgeBlock 12 151 6 64 := by decide +kernel
  have b9172 : edgeBlock 12 151 7 0 := joinBlocks b9170 b9171
  have b9173 : edgeBlock 12 151 7 128 := by decide +kernel
  have b9174 : edgeBlock 12 151 8 0 := joinBlocks b9172 b9173
  have b9175 : edgeBlock 12 151 8 256 := by decide +kernel
  have b9176 : edgeBlock 12 151 9 0 := joinBlocks b9174 b9175
  have b9177 : edgeBlock 12 151 9 512 := by decide +kernel
  have b9178 : edgeBlock 12 151 10 0 := joinBlocks b9176 b9177
  have b9179 : passed 13 151 := fromEdges (by decide +kernel) b9178
  have b9180 : seedBlock 0 66 := seedFromChild b9179
  have b9181 : seedBlock 0 67 := by decide +kernel
  have b9182 : seedBlock 1 66 := joinBlocks b9180 b9181
  have b9183 : seedBlock 2 64 := joinBlocks grp284.1 b9182
  exact b9183

set_option maxHeartbeats 0 in
private theorem grp287 : seedBlock 0 68 ∧ edgeBlock 11 547 1 0 ∧ edgeBlock 11 547 0 2 ∧ edgeBlock 9 17989 8 0 := by
  have b9184 : seedBlock 0 68 := by decide +kernel
  have b9185 : edgeBlock 11 547 1 0 := by decide +kernel
  have b9186 : edgeBlock 11 547 0 2 := by decide +kernel
  have b9187 : edgeBlock 8 79349 4 0 := by decide +kernel
  have b9188 : edgeBlock 8 79349 4 16 := by decide +kernel
  have b9189 : edgeBlock 8 79349 5 0 := joinBlocks b9187 b9188
  have b9190 : edgeBlock 8 79349 5 32 := by decide +kernel
  have b9191 : edgeBlock 8 79349 6 0 := joinBlocks b9189 b9190
  have b9192 : edgeBlock 8 79349 6 64 := by decide +kernel
  have b9193 : edgeBlock 8 79349 7 0 := joinBlocks b9191 b9192
  have b9194 : edgeBlock 8 79349 7 128 := by decide +kernel
  have b9195 : edgeBlock 8 79349 8 0 := joinBlocks b9193 b9194
  have b9196 : edgeBlock 8 79349 8 256 := by decide +kernel
  have b9197 : edgeBlock 8 79349 9 0 := joinBlocks b9195 b9196
  have b9198 : passed 9 79349 := fromEdges (by decide +kernel) b9197
  have b9199 : edgeBlock 9 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b9198
  have b9200 : edgeBlock 9 17989 0 1 := by decide +kernel
  have b9201 : edgeBlock 9 17989 1 0 := joinBlocks b9199 b9200
  have b9202 : edgeBlock 9 17989 1 2 := by decide +kernel
  have b9203 : edgeBlock 9 17989 2 0 := joinBlocks b9201 b9202
  have b9204 : edgeBlock 9 17989 2 4 := by decide +kernel
  have b9205 : edgeBlock 9 17989 3 0 := joinBlocks b9203 b9204
  have b9206 : edgeBlock 9 17989 3 8 := by decide +kernel
  have b9207 : edgeBlock 9 17989 4 0 := joinBlocks b9205 b9206
  have b9208 : edgeBlock 9 17989 4 16 := by decide +kernel
  have b9209 : edgeBlock 9 17989 5 0 := joinBlocks b9207 b9208
  have b9210 : edgeBlock 9 17989 5 32 := by decide +kernel
  have b9211 : edgeBlock 9 17989 6 0 := joinBlocks b9209 b9210
  have b9212 : edgeBlock 9 17989 6 64 := by decide +kernel
  have b9213 : edgeBlock 9 17989 7 0 := joinBlocks b9211 b9212
  have b9214 : edgeBlock 9 17989 7 128 := by decide +kernel
  have b9215 : edgeBlock 9 17989 8 0 := joinBlocks b9213 b9214
  exact ⟨b9184, b9185, b9186, b9215⟩

set_option maxHeartbeats 0 in
private theorem grp288 : edgeBlock 11 547 4 0 := by
  have b9216 : edgeBlock 9 17989 8 256 := by decide +kernel
  have b9217 : edgeBlock 9 17989 9 0 := joinBlocks grp287.2.2.2 b9216
  have b9218 : passed 10 17989 := fromEdges (by decide +kernel) b9217
  have b9219 : edgeBlock 10 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b9218
  have b9220 : edgeBlock 10 4157 0 1 := by decide +kernel
  have b9221 : edgeBlock 10 4157 1 0 := joinBlocks b9219 b9220
  have b9222 : edgeBlock 10 4157 1 2 := by decide +kernel
  have b9223 : edgeBlock 10 4157 2 0 := joinBlocks b9221 b9222
  have b9224 : edgeBlock 10 4157 2 4 := by decide +kernel
  have b9225 : edgeBlock 10 4157 3 0 := joinBlocks b9223 b9224
  have b9226 : edgeBlock 10 4157 2 8 := by decide +kernel
  have b9227 : edgeBlock 10 4157 2 12 := by decide +kernel
  have b9228 : edgeBlock 10 4157 3 8 := joinBlocks b9226 b9227
  have b9229 : edgeBlock 10 4157 4 0 := joinBlocks b9225 b9228
  have b9230 : edgeBlock 10 4157 4 16 := by decide +kernel
  have b9231 : edgeBlock 10 4157 5 0 := joinBlocks b9229 b9230
  have b9232 : edgeBlock 10 4157 5 32 := by decide +kernel
  have b9233 : edgeBlock 10 4157 6 0 := joinBlocks b9231 b9232
  have b9234 : edgeBlock 10 4157 6 64 := by decide +kernel
  have b9235 : edgeBlock 10 4157 7 0 := joinBlocks b9233 b9234
  have b9236 : edgeBlock 10 4157 7 128 := by decide +kernel
  have b9237 : edgeBlock 10 4157 8 0 := joinBlocks b9235 b9236
  have b9238 : edgeBlock 10 4157 8 256 := by decide +kernel
  have b9239 : edgeBlock 10 4157 9 0 := joinBlocks b9237 b9238
  have b9240 : passed 11 4157 := fromEdges (by decide +kernel) b9239
  have b9241 : edgeBlock 11 547 0 3 := fromChild (p := 4157) (by decide +kernel) b9240
  have b9242 : edgeBlock 11 547 1 2 := joinBlocks grp287.2.2.1 b9241
  have b9243 : edgeBlock 11 547 2 0 := joinBlocks grp287.2.1 b9242
  have b9244 : edgeBlock 11 547 2 4 := by decide +kernel
  have b9245 : edgeBlock 11 547 3 0 := joinBlocks b9243 b9244
  have b9246 : edgeBlock 11 547 3 8 := by decide +kernel
  have b9247 : edgeBlock 11 547 4 0 := joinBlocks b9245 b9246
  exact b9247

set_option maxHeartbeats 0 in
private theorem grp289 : edgeBlock 12 157 1 0 ∧ edgeBlock 12 157 0 2 ∧ edgeBlock 11 2027 7 0 := by
  have b9248 : edgeBlock 11 547 2 16 := by decide +kernel
  have b9249 : edgeBlock 11 547 2 20 := by decide +kernel
  have b9250 : edgeBlock 11 547 3 16 := joinBlocks b9248 b9249
  have b9251 : edgeBlock 11 547 3 24 := by decide +kernel
  have b9252 : edgeBlock 11 547 4 16 := joinBlocks b9250 b9251
  have b9253 : edgeBlock 11 547 5 0 := joinBlocks grp288 b9252
  have b9254 : edgeBlock 11 547 5 32 := by decide +kernel
  have b9255 : edgeBlock 11 547 6 0 := joinBlocks b9253 b9254
  have b9256 : edgeBlock 11 547 6 64 := by decide +kernel
  have b9257 : edgeBlock 11 547 7 0 := joinBlocks b9255 b9256
  have b9258 : edgeBlock 11 547 7 128 := by decide +kernel
  have b9259 : edgeBlock 11 547 8 0 := joinBlocks b9257 b9258
  have b9260 : edgeBlock 11 547 8 256 := by decide +kernel
  have b9261 : edgeBlock 11 547 9 0 := joinBlocks b9259 b9260
  have b9262 : edgeBlock 11 547 9 512 := by decide +kernel
  have b9263 : edgeBlock 11 547 10 0 := joinBlocks b9261 b9262
  have b9264 : passed 12 547 := fromEdges (by decide +kernel) b9263
  have b9265 : edgeBlock 12 157 0 0 := fromChild (p := 547) (by decide +kernel) b9264
  have b9266 : edgeBlock 12 157 0 1 := by decide +kernel
  have b9267 : edgeBlock 12 157 1 0 := joinBlocks b9265 b9266
  have b9268 : edgeBlock 12 157 0 2 := by decide +kernel
  have b9269 : edgeBlock 11 2027 2 0 := by decide +kernel
  have b9270 : edgeBlock 11 2027 2 4 := by decide +kernel
  have b9271 : edgeBlock 11 2027 3 0 := joinBlocks b9269 b9270
  have b9272 : edgeBlock 11 2027 3 8 := by decide +kernel
  have b9273 : edgeBlock 11 2027 4 0 := joinBlocks b9271 b9272
  have b9274 : edgeBlock 11 2027 4 16 := by decide +kernel
  have b9275 : edgeBlock 11 2027 5 0 := joinBlocks b9273 b9274
  have b9276 : edgeBlock 11 2027 5 32 := by decide +kernel
  have b9277 : edgeBlock 11 2027 6 0 := joinBlocks b9275 b9276
  have b9278 : edgeBlock 11 2027 6 64 := by decide +kernel
  have b9279 : edgeBlock 11 2027 7 0 := joinBlocks b9277 b9278
  exact ⟨b9267, b9268, b9279⟩

set_option maxHeartbeats 0 in
private theorem grp290 : edgeBlock 12 157 5 0 := by
  have b9280 : edgeBlock 11 2027 7 128 := by decide +kernel
  have b9281 : edgeBlock 11 2027 8 0 := joinBlocks grp289.2.2 b9280
  have b9282 : edgeBlock 11 2027 8 256 := by decide +kernel
  have b9283 : edgeBlock 11 2027 9 0 := joinBlocks b9281 b9282
  have b9284 : passed 12 2027 := fromEdges (by decide +kernel) b9283
  have b9285 : edgeBlock 12 157 0 3 := fromChild (p := 2027) (by decide +kernel) b9284
  have b9286 : edgeBlock 12 157 1 2 := joinBlocks grp289.2.1 b9285
  have b9287 : edgeBlock 12 157 2 0 := joinBlocks grp289.1 b9286
  have b9288 : edgeBlock 11 1279 3 0 := by decide +kernel
  have b9289 : edgeBlock 11 1279 3 8 := by decide +kernel
  have b9290 : edgeBlock 11 1279 4 0 := joinBlocks b9288 b9289
  have b9291 : edgeBlock 11 1279 4 16 := by decide +kernel
  have b9292 : edgeBlock 11 1279 5 0 := joinBlocks b9290 b9291
  have b9293 : edgeBlock 11 1279 5 32 := by decide +kernel
  have b9294 : edgeBlock 11 1279 6 0 := joinBlocks b9292 b9293
  have b9295 : edgeBlock 11 1279 6 64 := by decide +kernel
  have b9296 : edgeBlock 11 1279 7 0 := joinBlocks b9294 b9295
  have b9297 : edgeBlock 11 1279 7 128 := by decide +kernel
  have b9298 : edgeBlock 11 1279 8 0 := joinBlocks b9296 b9297
  have b9299 : edgeBlock 11 1279 8 256 := by decide +kernel
  have b9300 : edgeBlock 11 1279 9 0 := joinBlocks b9298 b9299
  have b9301 : passed 12 1279 := fromEdges (by decide +kernel) b9300
  have b9302 : edgeBlock 12 157 0 4 := fromChild (p := 1279) (by decide +kernel) b9301
  have b9303 : edgeBlock 12 157 0 5 := by decide +kernel
  have b9304 : edgeBlock 12 157 1 4 := joinBlocks b9302 b9303
  have b9305 : edgeBlock 12 157 1 6 := by decide +kernel
  have b9306 : edgeBlock 12 157 2 4 := joinBlocks b9304 b9305
  have b9307 : edgeBlock 12 157 3 0 := joinBlocks b9287 b9306
  have b9308 : edgeBlock 12 157 3 8 := by decide +kernel
  have b9309 : edgeBlock 12 157 4 0 := joinBlocks b9307 b9308
  have b9310 : edgeBlock 12 157 4 16 := by decide +kernel
  have b9311 : edgeBlock 12 157 5 0 := joinBlocks b9309 b9310
  exact b9311

set_option maxHeartbeats 0 in
private theorem grp291 : seedBlock 3 64 ∧ edgeBlock 12 163 1 0 ∧ edgeBlock 12 163 0 2 ∧ edgeBlock 11 1031 4 0 ∧ edgeBlock 11 1031 4 16 := by
  have b9312 : edgeBlock 12 157 5 32 := by decide +kernel
  have b9313 : edgeBlock 12 157 6 0 := joinBlocks grp290 b9312
  have b9314 : edgeBlock 12 157 6 64 := by decide +kernel
  have b9315 : edgeBlock 12 157 7 0 := joinBlocks b9313 b9314
  have b9316 : edgeBlock 12 157 7 128 := by decide +kernel
  have b9317 : edgeBlock 12 157 8 0 := joinBlocks b9315 b9316
  have b9318 : edgeBlock 12 157 8 256 := by decide +kernel
  have b9319 : edgeBlock 12 157 9 0 := joinBlocks b9317 b9318
  have b9320 : edgeBlock 12 157 9 512 := by decide +kernel
  have b9321 : edgeBlock 12 157 10 0 := joinBlocks b9319 b9320
  have b9322 : passed 13 157 := fromEdges (by decide +kernel) b9321
  have b9323 : seedBlock 0 69 := seedFromChild b9322
  have b9324 : seedBlock 1 68 := joinBlocks grp287.1 b9323
  have b9325 : seedBlock 1 70 := by decide +kernel
  have b9326 : seedBlock 2 68 := joinBlocks b9324 b9325
  have b9327 : seedBlock 3 64 := joinBlocks grp286 b9326
  have b9328 : edgeBlock 12 163 1 0 := by decide +kernel
  have b9329 : edgeBlock 12 163 0 2 := by decide +kernel
  have b9330 : edgeBlock 10 6277 8 0 := by decide +kernel
  have b9331 : edgeBlock 10 6277 8 256 := by decide +kernel
  have b9332 : edgeBlock 10 6277 9 0 := joinBlocks b9330 b9331
  have b9333 : passed 11 6277 := fromEdges (by decide +kernel) b9332
  have b9334 : edgeBlock 11 1031 0 0 := fromChild (p := 6277) (by decide +kernel) b9333
  have b9335 : edgeBlock 11 1031 0 1 := by decide +kernel
  have b9336 : edgeBlock 11 1031 1 0 := joinBlocks b9334 b9335
  have b9337 : edgeBlock 11 1031 1 2 := by decide +kernel
  have b9338 : edgeBlock 11 1031 2 0 := joinBlocks b9336 b9337
  have b9339 : edgeBlock 11 1031 2 4 := by decide +kernel
  have b9340 : edgeBlock 11 1031 3 0 := joinBlocks b9338 b9339
  have b9341 : edgeBlock 11 1031 3 8 := by decide +kernel
  have b9342 : edgeBlock 11 1031 4 0 := joinBlocks b9340 b9341
  have b9343 : edgeBlock 11 1031 4 16 := by decide +kernel
  exact ⟨b9327, b9328, b9329, b9342, b9343⟩

set_option maxHeartbeats 0 in
private theorem grp292 : edgeBlock 12 163 2 0 ∧ edgeBlock 12 163 1 4 ∧ edgeBlock 11 3253 6 0 ∧ edgeBlock 11 3253 6 64 := by
  have b9344 : edgeBlock 11 1031 5 0 := joinBlocks grp291.2.2.2.1 grp291.2.2.2.2
  have b9345 : edgeBlock 11 1031 5 32 := by decide +kernel
  have b9346 : edgeBlock 11 1031 6 0 := joinBlocks b9344 b9345
  have b9347 : edgeBlock 11 1031 6 64 := by decide +kernel
  have b9348 : edgeBlock 11 1031 7 0 := joinBlocks b9346 b9347
  have b9349 : edgeBlock 11 1031 7 128 := by decide +kernel
  have b9350 : edgeBlock 11 1031 8 0 := joinBlocks b9348 b9349
  have b9351 : edgeBlock 11 1031 8 256 := by decide +kernel
  have b9352 : edgeBlock 11 1031 9 0 := joinBlocks b9350 b9351
  have b9353 : passed 12 1031 := fromEdges (by decide +kernel) b9352
  have b9354 : edgeBlock 12 163 0 3 := fromChild (p := 1031) (by decide +kernel) b9353
  have b9355 : edgeBlock 12 163 1 2 := joinBlocks grp291.2.2.1 b9354
  have b9356 : edgeBlock 12 163 2 0 := joinBlocks grp291.2.1 b9355
  have b9357 : edgeBlock 12 163 1 4 := by decide +kernel
  have b9358 : edgeBlock 10 9343 7 0 := by decide +kernel
  have b9359 : edgeBlock 10 9343 7 128 := by decide +kernel
  have b9360 : edgeBlock 10 9343 8 0 := joinBlocks b9358 b9359
  have b9361 : passed 11 9343 := fromEdges (by decide +kernel) b9360
  have b9362 : edgeBlock 11 3253 0 0 := fromChild (p := 9343) (by decide +kernel) b9361
  have b9363 : edgeBlock 11 3253 0 1 := by decide +kernel
  have b9364 : edgeBlock 11 3253 1 0 := joinBlocks b9362 b9363
  have b9365 : edgeBlock 11 3253 1 2 := by decide +kernel
  have b9366 : edgeBlock 11 3253 2 0 := joinBlocks b9364 b9365
  have b9367 : edgeBlock 11 3253 2 4 := by decide +kernel
  have b9368 : edgeBlock 11 3253 3 0 := joinBlocks b9366 b9367
  have b9369 : edgeBlock 11 3253 3 8 := by decide +kernel
  have b9370 : edgeBlock 11 3253 4 0 := joinBlocks b9368 b9369
  have b9371 : edgeBlock 11 3253 4 16 := by decide +kernel
  have b9372 : edgeBlock 11 3253 5 0 := joinBlocks b9370 b9371
  have b9373 : edgeBlock 11 3253 5 32 := by decide +kernel
  have b9374 : edgeBlock 11 3253 6 0 := joinBlocks b9372 b9373
  have b9375 : edgeBlock 11 3253 6 64 := by decide +kernel
  exact ⟨b9356, b9357, b9374, b9375⟩

set_option maxHeartbeats 0 in
private theorem grp293 : seedBlock 0 72 ∧ seedBlock 0 73 := by
  have b9376 : edgeBlock 11 3253 7 0 := joinBlocks grp292.2.2.1 grp292.2.2.2
  have b9377 : edgeBlock 11 3253 7 128 := by decide +kernel
  have b9378 : edgeBlock 11 3253 8 0 := joinBlocks b9376 b9377
  have b9379 : passed 12 3253 := fromEdges (by decide +kernel) b9378
  have b9380 : edgeBlock 12 163 0 6 := fromChild (p := 3253) (by decide +kernel) b9379
  have b9381 : edgeBlock 12 163 0 7 := by decide +kernel
  have b9382 : edgeBlock 12 163 1 6 := joinBlocks b9380 b9381
  have b9383 : edgeBlock 12 163 2 4 := joinBlocks grp292.2.1 b9382
  have b9384 : edgeBlock 12 163 3 0 := joinBlocks grp292.1 b9383
  have b9385 : edgeBlock 12 163 0 8 := by decide +kernel
  have b9386 : edgeBlock 12 163 0 9 := fromChild (p := 2647) (by decide +kernel) grp114.1
  have b9387 : edgeBlock 12 163 1 8 := joinBlocks b9385 b9386
  have b9388 : edgeBlock 12 163 1 10 := by decide +kernel
  have b9389 : edgeBlock 12 163 2 8 := joinBlocks b9387 b9388
  have b9390 : edgeBlock 12 163 2 12 := by decide +kernel
  have b9391 : edgeBlock 12 163 3 8 := joinBlocks b9389 b9390
  have b9392 : edgeBlock 12 163 4 0 := joinBlocks b9384 b9391
  have b9393 : edgeBlock 12 163 4 16 := by decide +kernel
  have b9394 : edgeBlock 12 163 5 0 := joinBlocks b9392 b9393
  have b9395 : edgeBlock 12 163 5 32 := by decide +kernel
  have b9396 : edgeBlock 12 163 6 0 := joinBlocks b9394 b9395
  have b9397 : edgeBlock 12 163 6 64 := by decide +kernel
  have b9398 : edgeBlock 12 163 7 0 := joinBlocks b9396 b9397
  have b9399 : edgeBlock 12 163 7 128 := by decide +kernel
  have b9400 : edgeBlock 12 163 8 0 := joinBlocks b9398 b9399
  have b9401 : edgeBlock 12 163 8 256 := by decide +kernel
  have b9402 : edgeBlock 12 163 9 0 := joinBlocks b9400 b9401
  have b9403 : edgeBlock 12 163 9 512 := by decide +kernel
  have b9404 : edgeBlock 12 163 10 0 := joinBlocks b9402 b9403
  have b9405 : passed 13 163 := fromEdges (by decide +kernel) b9404
  have b9406 : seedBlock 0 72 := seedFromChild b9405
  have b9407 : seedBlock 0 73 := by decide +kernel
  exact ⟨b9406, b9407⟩

set_option maxHeartbeats 0 in
private theorem grp294 : seedBlock 1 72 ∧ edgeBlock 12 167 1 0 ∧ edgeBlock 12 167 0 2 ∧ edgeBlock 11 1447 4 0 := by
  have b9408 : seedBlock 1 72 := joinBlocks grp293.1 grp293.2
  have b9409 : edgeBlock 12 167 0 0 := by decide +kernel
  have b9410 : edgeBlock 11 1097 4 0 := by decide +kernel
  have b9411 : edgeBlock 11 1097 4 16 := by decide +kernel
  have b9412 : edgeBlock 11 1097 5 0 := joinBlocks b9410 b9411
  have b9413 : edgeBlock 11 1097 5 32 := by decide +kernel
  have b9414 : edgeBlock 11 1097 6 0 := joinBlocks b9412 b9413
  have b9415 : edgeBlock 11 1097 6 64 := by decide +kernel
  have b9416 : edgeBlock 11 1097 7 0 := joinBlocks b9414 b9415
  have b9417 : edgeBlock 11 1097 7 128 := by decide +kernel
  have b9418 : edgeBlock 11 1097 8 0 := joinBlocks b9416 b9417
  have b9419 : edgeBlock 11 1097 8 256 := by decide +kernel
  have b9420 : edgeBlock 11 1097 9 0 := joinBlocks b9418 b9419
  have b9421 : passed 12 1097 := fromEdges (by decide +kernel) b9420
  have b9422 : edgeBlock 12 167 0 1 := fromChild (p := 1097) (by decide +kernel) b9421
  have b9423 : edgeBlock 12 167 1 0 := joinBlocks b9409 b9422
  have b9424 : edgeBlock 12 167 0 2 := by decide +kernel
  have b9425 : edgeBlock 11 1447 1 0 := by decide +kernel
  have b9426 : edgeBlock 11 1447 0 2 := by decide +kernel
  have b9427 : edgeBlock 10 11551 6 0 := by decide +kernel
  have b9428 : edgeBlock 10 11551 6 64 := by decide +kernel
  have b9429 : edgeBlock 10 11551 7 0 := joinBlocks b9427 b9428
  have b9430 : edgeBlock 10 11551 7 128 := by decide +kernel
  have b9431 : edgeBlock 10 11551 8 0 := joinBlocks b9429 b9430
  have b9432 : passed 11 11551 := fromEdges (by decide +kernel) b9431
  have b9433 : edgeBlock 11 1447 0 3 := fromChild (p := 11551) (by decide +kernel) b9432
  have b9434 : edgeBlock 11 1447 1 2 := joinBlocks b9426 b9433
  have b9435 : edgeBlock 11 1447 2 0 := joinBlocks b9425 b9434
  have b9436 : edgeBlock 11 1447 2 4 := by decide +kernel
  have b9437 : edgeBlock 11 1447 3 0 := joinBlocks b9435 b9436
  have b9438 : edgeBlock 11 1447 3 8 := by decide +kernel
  have b9439 : edgeBlock 11 1447 4 0 := joinBlocks b9437 b9438
  exact ⟨b9408, b9423, b9424, b9439⟩

set_option maxHeartbeats 0 in
private theorem grp295 : seedBlock 0 74 := by
  have b9440 : edgeBlock 11 1447 4 16 := by decide +kernel
  have b9441 : edgeBlock 11 1447 5 0 := joinBlocks grp294.2.2.2 b9440
  have b9442 : edgeBlock 11 1447 5 32 := by decide +kernel
  have b9443 : edgeBlock 11 1447 6 0 := joinBlocks b9441 b9442
  have b9444 : edgeBlock 11 1447 6 64 := by decide +kernel
  have b9445 : edgeBlock 11 1447 7 0 := joinBlocks b9443 b9444
  have b9446 : edgeBlock 11 1447 7 128 := by decide +kernel
  have b9447 : edgeBlock 11 1447 8 0 := joinBlocks b9445 b9446
  have b9448 : edgeBlock 11 1447 8 256 := by decide +kernel
  have b9449 : edgeBlock 11 1447 9 0 := joinBlocks b9447 b9448
  have b9450 : passed 12 1447 := fromEdges (by decide +kernel) b9449
  have b9451 : edgeBlock 12 167 0 3 := fromChild (p := 1447) (by decide +kernel) b9450
  have b9452 : edgeBlock 12 167 1 2 := joinBlocks grp294.2.2.1 b9451
  have b9453 : edgeBlock 12 167 2 0 := joinBlocks grp294.2.1 b9452
  have b9454 : edgeBlock 12 167 2 4 := by decide +kernel
  have b9455 : edgeBlock 12 167 3 0 := joinBlocks b9453 b9454
  have b9456 : edgeBlock 12 167 3 8 := by decide +kernel
  have b9457 : edgeBlock 12 167 4 0 := joinBlocks b9455 b9456
  have b9458 : edgeBlock 12 167 4 16 := by decide +kernel
  have b9459 : edgeBlock 12 167 5 0 := joinBlocks b9457 b9458
  have b9460 : edgeBlock 12 167 5 32 := by decide +kernel
  have b9461 : edgeBlock 12 167 6 0 := joinBlocks b9459 b9460
  have b9462 : edgeBlock 12 167 6 64 := by decide +kernel
  have b9463 : edgeBlock 12 167 7 0 := joinBlocks b9461 b9462
  have b9464 : edgeBlock 12 167 7 128 := by decide +kernel
  have b9465 : edgeBlock 12 167 8 0 := joinBlocks b9463 b9464
  have b9466 : edgeBlock 12 167 8 256 := by decide +kernel
  have b9467 : edgeBlock 12 167 9 0 := joinBlocks b9465 b9466
  have b9468 : edgeBlock 12 167 9 512 := by decide +kernel
  have b9469 : edgeBlock 12 167 10 0 := joinBlocks b9467 b9468
  have b9470 : passed 13 167 := fromEdges (by decide +kernel) b9469
  have b9471 : seedBlock 0 74 := seedFromChild b9470
  exact b9471

set_option maxHeartbeats 0 in
private theorem grp296 : seedBlock 4 64 ∧ edgeBlock 11 1019 0 0 ∧ edgeBlock 9 29527 8 0 := by
  have b9472 : seedBlock 0 75 := by decide +kernel
  have b9473 : seedBlock 1 74 := joinBlocks grp295 b9472
  have b9474 : seedBlock 2 72 := joinBlocks grp294.1 b9473
  have b9475 : seedBlock 0 76 := by decide +kernel
  have b9476 : edgeBlock 12 173 4 0 := by decide +kernel
  have b9477 : edgeBlock 12 173 4 16 := by decide +kernel
  have b9478 : edgeBlock 12 173 5 0 := joinBlocks b9476 b9477
  have b9479 : edgeBlock 12 173 5 32 := by decide +kernel
  have b9480 : edgeBlock 12 173 6 0 := joinBlocks b9478 b9479
  have b9481 : edgeBlock 12 173 6 64 := by decide +kernel
  have b9482 : edgeBlock 12 173 7 0 := joinBlocks b9480 b9481
  have b9483 : edgeBlock 12 173 7 128 := by decide +kernel
  have b9484 : edgeBlock 12 173 8 0 := joinBlocks b9482 b9483
  have b9485 : edgeBlock 12 173 8 256 := by decide +kernel
  have b9486 : edgeBlock 12 173 9 0 := joinBlocks b9484 b9485
  have b9487 : edgeBlock 12 173 9 512 := by decide +kernel
  have b9488 : edgeBlock 12 173 10 0 := joinBlocks b9486 b9487
  have b9489 : passed 13 173 := fromEdges (by decide +kernel) b9488
  have b9490 : seedBlock 0 77 := seedFromChild b9489
  have b9491 : seedBlock 1 76 := joinBlocks b9475 b9490
  have b9492 : seedBlock 1 78 := by decide +kernel
  have b9493 : seedBlock 2 76 := joinBlocks b9491 b9492
  have b9494 : seedBlock 3 72 := joinBlocks b9474 b9493
  have b9495 : seedBlock 4 64 := joinBlocks grp291.1 b9494
  have b9496 : edgeBlock 11 1019 0 0 := by decide +kernel
  have b9497 : edgeBlock 9 29527 5 0 := by decide +kernel
  have b9498 : edgeBlock 9 29527 5 32 := by decide +kernel
  have b9499 : edgeBlock 9 29527 6 0 := joinBlocks b9497 b9498
  have b9500 : edgeBlock 9 29527 6 64 := by decide +kernel
  have b9501 : edgeBlock 9 29527 7 0 := joinBlocks b9499 b9500
  have b9502 : edgeBlock 9 29527 7 128 := by decide +kernel
  have b9503 : edgeBlock 9 29527 8 0 := joinBlocks b9501 b9502
  exact ⟨b9495, b9496, b9503⟩

set_option maxHeartbeats 0 in
private theorem grp297 : edgeBlock 10 6011 6 0 := by
  have b9504 : edgeBlock 9 29527 8 256 := by decide +kernel
  have b9505 : edgeBlock 9 29527 9 0 := joinBlocks grp296.2.2 b9504
  have b9506 : passed 10 29527 := fromEdges (by decide +kernel) b9505
  have b9507 : edgeBlock 10 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b9506
  have b9508 : edgeBlock 9 47653 1 0 := by decide +kernel
  have b9509 : edgeBlock 9 47653 1 2 := by decide +kernel
  have b9510 : edgeBlock 9 47653 2 0 := joinBlocks b9508 b9509
  have b9511 : edgeBlock 9 47653 2 4 := by decide +kernel
  have b9512 : edgeBlock 9 47653 3 0 := joinBlocks b9510 b9511
  have b9513 : edgeBlock 9 47653 3 8 := by decide +kernel
  have b9514 : edgeBlock 9 47653 4 0 := joinBlocks b9512 b9513
  have b9515 : edgeBlock 9 47653 4 16 := by decide +kernel
  have b9516 : edgeBlock 9 47653 5 0 := joinBlocks b9514 b9515
  have b9517 : edgeBlock 9 47653 5 32 := by decide +kernel
  have b9518 : edgeBlock 9 47653 6 0 := joinBlocks b9516 b9517
  have b9519 : edgeBlock 9 47653 6 64 := by decide +kernel
  have b9520 : edgeBlock 9 47653 7 0 := joinBlocks b9518 b9519
  have b9521 : edgeBlock 9 47653 7 128 := by decide +kernel
  have b9522 : edgeBlock 9 47653 8 0 := joinBlocks b9520 b9521
  have b9523 : passed 10 47653 := fromEdges (by decide +kernel) b9522
  have b9524 : edgeBlock 10 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b9523
  have b9525 : edgeBlock 10 6011 1 0 := joinBlocks b9507 b9524
  have b9526 : edgeBlock 10 6011 1 2 := by decide +kernel
  have b9527 : edgeBlock 10 6011 2 0 := joinBlocks b9525 b9526
  have b9528 : edgeBlock 10 6011 2 4 := by decide +kernel
  have b9529 : edgeBlock 10 6011 3 0 := joinBlocks b9527 b9528
  have b9530 : edgeBlock 10 6011 3 8 := by decide +kernel
  have b9531 : edgeBlock 10 6011 4 0 := joinBlocks b9529 b9530
  have b9532 : edgeBlock 10 6011 4 16 := by decide +kernel
  have b9533 : edgeBlock 10 6011 5 0 := joinBlocks b9531 b9532
  have b9534 : edgeBlock 10 6011 5 32 := by decide +kernel
  have b9535 : edgeBlock 10 6011 6 0 := joinBlocks b9533 b9534
  exact b9535

set_option maxHeartbeats 0 in
private theorem grp298 : edgeBlock 12 179 1 0 ∧ edgeBlock 12 179 1 2 := by
  have b9536 : edgeBlock 10 6011 6 64 := by decide +kernel
  have b9537 : edgeBlock 10 6011 7 0 := joinBlocks grp297 b9536
  have b9538 : edgeBlock 10 6011 7 128 := by decide +kernel
  have b9539 : edgeBlock 10 6011 8 0 := joinBlocks b9537 b9538
  have b9540 : edgeBlock 10 6011 8 256 := by decide +kernel
  have b9541 : edgeBlock 10 6011 9 0 := joinBlocks b9539 b9540
  have b9542 : passed 11 6011 := fromEdges (by decide +kernel) b9541
  have b9543 : edgeBlock 11 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b9542
  have b9544 : edgeBlock 11 1019 1 0 := joinBlocks grp296.2.1 b9543
  have b9545 : edgeBlock 11 1019 1 2 := by decide +kernel
  have b9546 : edgeBlock 11 1019 2 0 := joinBlocks b9544 b9545
  have b9547 : edgeBlock 11 1019 2 4 := by decide +kernel
  have b9548 : edgeBlock 11 1019 3 0 := joinBlocks b9546 b9547
  have b9549 : edgeBlock 11 1019 3 8 := by decide +kernel
  have b9550 : edgeBlock 11 1019 4 0 := joinBlocks b9548 b9549
  have b9551 : edgeBlock 11 1019 4 16 := by decide +kernel
  have b9552 : edgeBlock 11 1019 5 0 := joinBlocks b9550 b9551
  have b9553 : edgeBlock 11 1019 5 32 := by decide +kernel
  have b9554 : edgeBlock 11 1019 6 0 := joinBlocks b9552 b9553
  have b9555 : edgeBlock 11 1019 6 64 := by decide +kernel
  have b9556 : edgeBlock 11 1019 7 0 := joinBlocks b9554 b9555
  have b9557 : edgeBlock 11 1019 7 128 := by decide +kernel
  have b9558 : edgeBlock 11 1019 8 0 := joinBlocks b9556 b9557
  have b9559 : edgeBlock 11 1019 8 256 := by decide +kernel
  have b9560 : edgeBlock 11 1019 9 0 := joinBlocks b9558 b9559
  have b9561 : edgeBlock 11 1019 9 512 := by decide +kernel
  have b9562 : edgeBlock 11 1019 10 0 := joinBlocks b9560 b9561
  have b9563 : passed 12 1019 := fromEdges (by decide +kernel) b9562
  have b9564 : edgeBlock 12 179 0 0 := fromChild (p := 1019) (by decide +kernel) b9563
  have b9565 : edgeBlock 12 179 0 1 := by decide +kernel
  have b9566 : edgeBlock 12 179 1 0 := joinBlocks b9564 b9565
  have b9567 : edgeBlock 12 179 1 2 := by decide +kernel
  exact ⟨b9566, b9567⟩

set_option maxHeartbeats 0 in
private theorem grp299 : seedBlock 0 80 ∧ edgeBlock 12 181 1 0 ∧ edgeBlock 12 181 0 2 ∧ edgeBlock 11 1823 9 0 := by
  have b9568 : edgeBlock 12 179 2 0 := joinBlocks grp298.1 grp298.2
  have b9569 : edgeBlock 12 179 2 4 := by decide +kernel
  have b9570 : edgeBlock 12 179 3 0 := joinBlocks b9568 b9569
  have b9571 : edgeBlock 12 179 2 8 := by decide +kernel
  have b9572 : edgeBlock 12 179 1 12 := by decide +kernel
  have b9573 : edgeBlock 12 179 1 14 := by decide +kernel
  have b9574 : edgeBlock 12 179 2 12 := joinBlocks b9572 b9573
  have b9575 : edgeBlock 12 179 3 8 := joinBlocks b9571 b9574
  have b9576 : edgeBlock 12 179 4 0 := joinBlocks b9570 b9575
  have b9577 : edgeBlock 12 179 4 16 := by decide +kernel
  have b9578 : edgeBlock 12 179 5 0 := joinBlocks b9576 b9577
  have b9579 : edgeBlock 12 179 5 32 := by decide +kernel
  have b9580 : edgeBlock 12 179 6 0 := joinBlocks b9578 b9579
  have b9581 : edgeBlock 12 179 6 64 := by decide +kernel
  have b9582 : edgeBlock 12 179 7 0 := joinBlocks b9580 b9581
  have b9583 : edgeBlock 12 179 7 128 := by decide +kernel
  have b9584 : edgeBlock 12 179 8 0 := joinBlocks b9582 b9583
  have b9585 : edgeBlock 12 179 8 256 := by decide +kernel
  have b9586 : edgeBlock 12 179 9 0 := joinBlocks b9584 b9585
  have b9587 : edgeBlock 12 179 9 512 := by decide +kernel
  have b9588 : edgeBlock 12 179 10 0 := joinBlocks b9586 b9587
  have b9589 : passed 13 179 := fromEdges (by decide +kernel) b9588
  have b9590 : seedBlock 0 80 := seedFromChild b9589
  have b9591 : edgeBlock 12 181 1 0 := by decide +kernel
  have b9592 : edgeBlock 12 181 0 2 := by decide +kernel
  have b9593 : edgeBlock 11 1823 6 0 := by decide +kernel
  have b9594 : edgeBlock 11 1823 6 64 := by decide +kernel
  have b9595 : edgeBlock 11 1823 7 0 := joinBlocks b9593 b9594
  have b9596 : edgeBlock 11 1823 7 128 := by decide +kernel
  have b9597 : edgeBlock 11 1823 8 0 := joinBlocks b9595 b9596
  have b9598 : edgeBlock 11 1823 8 256 := by decide +kernel
  have b9599 : edgeBlock 11 1823 9 0 := joinBlocks b9597 b9598
  exact ⟨b9590, b9591, b9592, b9599⟩

set_option maxHeartbeats 0 in
private theorem grp300 : seedBlock 2 80 ∧ seedBlock 1 84 ∧ edgeBlock 11 887 5 0 ∧ edgeBlock 11 887 5 32 := by
  have b9600 : passed 12 1823 := fromEdges (by decide +kernel) grp299.2.2.2
  have b9601 : edgeBlock 12 181 0 3 := fromChild (p := 1823) (by decide +kernel) b9600
  have b9602 : edgeBlock 12 181 1 2 := joinBlocks grp299.2.2.1 b9601
  have b9603 : edgeBlock 12 181 2 0 := joinBlocks grp299.2.1 b9602
  have b9604 : edgeBlock 12 181 2 4 := by decide +kernel
  have b9605 : edgeBlock 12 181 3 0 := joinBlocks b9603 b9604
  have b9606 : edgeBlock 12 181 3 8 := by decide +kernel
  have b9607 : edgeBlock 12 181 4 0 := joinBlocks b9605 b9606
  have b9608 : edgeBlock 12 181 4 16 := by decide +kernel
  have b9609 : edgeBlock 12 181 5 0 := joinBlocks b9607 b9608
  have b9610 : edgeBlock 12 181 5 32 := by decide +kernel
  have b9611 : edgeBlock 12 181 6 0 := joinBlocks b9609 b9610
  have b9612 : edgeBlock 12 181 6 64 := by decide +kernel
  have b9613 : edgeBlock 12 181 7 0 := joinBlocks b9611 b9612
  have b9614 : edgeBlock 12 181 7 128 := by decide +kernel
  have b9615 : edgeBlock 12 181 8 0 := joinBlocks b9613 b9614
  have b9616 : edgeBlock 12 181 8 256 := by decide +kernel
  have b9617 : edgeBlock 12 181 9 0 := joinBlocks b9615 b9616
  have b9618 : edgeBlock 12 181 9 512 := by decide +kernel
  have b9619 : edgeBlock 12 181 10 0 := joinBlocks b9617 b9618
  have b9620 : passed 13 181 := fromEdges (by decide +kernel) b9619
  have b9621 : seedBlock 0 81 := seedFromChild b9620
  have b9622 : seedBlock 1 80 := joinBlocks grp299.1 b9621
  have b9623 : seedBlock 1 82 := by decide +kernel
  have b9624 : seedBlock 2 80 := joinBlocks b9622 b9623
  have b9625 : seedBlock 1 84 := by decide +kernel
  have b9626 : edgeBlock 11 887 3 0 := by decide +kernel
  have b9627 : edgeBlock 11 887 3 8 := by decide +kernel
  have b9628 : edgeBlock 11 887 4 0 := joinBlocks b9626 b9627
  have b9629 : edgeBlock 11 887 4 16 := by decide +kernel
  have b9630 : edgeBlock 11 887 5 0 := joinBlocks b9628 b9629
  have b9631 : edgeBlock 11 887 5 32 := by decide +kernel
  exact ⟨b9624, b9625, b9630, b9631⟩

set_option maxHeartbeats 0 in
private theorem grp301 : edgeBlock 12 191 7 0 ∧ edgeBlock 12 191 7 128 := by
  have b9632 : edgeBlock 11 887 6 0 := joinBlocks grp300.2.2.1 grp300.2.2.2
  have b9633 : edgeBlock 11 887 6 64 := by decide +kernel
  have b9634 : edgeBlock 11 887 7 0 := joinBlocks b9632 b9633
  have b9635 : edgeBlock 11 887 7 128 := by decide +kernel
  have b9636 : edgeBlock 11 887 8 0 := joinBlocks b9634 b9635
  have b9637 : edgeBlock 11 887 8 256 := by decide +kernel
  have b9638 : edgeBlock 11 887 9 0 := joinBlocks b9636 b9637
  have b9639 : edgeBlock 11 887 9 512 := by decide +kernel
  have b9640 : edgeBlock 11 887 10 0 := joinBlocks b9638 b9639
  have b9641 : passed 12 887 := fromEdges (by decide +kernel) b9640
  have b9642 : edgeBlock 12 191 0 0 := fromChild (p := 887) (by decide +kernel) b9641
  have b9643 : edgeBlock 12 191 0 1 := by decide +kernel
  have b9644 : edgeBlock 12 191 1 0 := joinBlocks b9642 b9643
  have b9645 : edgeBlock 12 191 1 2 := by decide +kernel
  have b9646 : edgeBlock 12 191 2 0 := joinBlocks b9644 b9645
  have b9647 : edgeBlock 12 191 2 4 := by decide +kernel
  have b9648 : edgeBlock 12 191 3 0 := joinBlocks b9646 b9647
  have b9649 : edgeBlock 12 191 2 8 := by decide +kernel
  have b9650 : edgeBlock 12 191 0 12 := by decide +kernel
  have b9651 : edgeBlock 12 191 0 13 := fromChild (p := 4253) (by decide +kernel) grp149.2.2.2.2.1
  have b9652 : edgeBlock 12 191 1 12 := joinBlocks b9650 b9651
  have b9653 : edgeBlock 12 191 1 14 := by decide +kernel
  have b9654 : edgeBlock 12 191 2 12 := joinBlocks b9652 b9653
  have b9655 : edgeBlock 12 191 3 8 := joinBlocks b9649 b9654
  have b9656 : edgeBlock 12 191 4 0 := joinBlocks b9648 b9655
  have b9657 : edgeBlock 12 191 4 16 := by decide +kernel
  have b9658 : edgeBlock 12 191 5 0 := joinBlocks b9656 b9657
  have b9659 : edgeBlock 12 191 5 32 := by decide +kernel
  have b9660 : edgeBlock 12 191 6 0 := joinBlocks b9658 b9659
  have b9661 : edgeBlock 12 191 6 64 := by decide +kernel
  have b9662 : edgeBlock 12 191 7 0 := joinBlocks b9660 b9661
  have b9663 : edgeBlock 12 191 7 128 := by decide +kernel
  exact ⟨b9662, b9663⟩

set_option maxHeartbeats 0 in
private theorem grp302 : seedBlock 3 80 ∧ seedBlock 0 88 ∧ edgeBlock 12 197 2 0 ∧ edgeBlock 11 2053 4 0 := by
  have b9664 : edgeBlock 12 191 8 0 := joinBlocks grp301.1 grp301.2
  have b9665 : edgeBlock 12 191 8 256 := by decide +kernel
  have b9666 : edgeBlock 12 191 9 0 := joinBlocks b9664 b9665
  have b9667 : edgeBlock 12 191 9 512 := by decide +kernel
  have b9668 : edgeBlock 12 191 10 0 := joinBlocks b9666 b9667
  have b9669 : passed 13 191 := fromEdges (by decide +kernel) b9668
  have b9670 : seedBlock 0 86 := seedFromChild b9669
  have b9671 : edgeBlock 12 193 4 0 := by decide +kernel
  have b9672 : edgeBlock 12 193 4 16 := by decide +kernel
  have b9673 : edgeBlock 12 193 5 0 := joinBlocks b9671 b9672
  have b9674 : edgeBlock 12 193 5 32 := by decide +kernel
  have b9675 : edgeBlock 12 193 6 0 := joinBlocks b9673 b9674
  have b9676 : edgeBlock 12 193 6 64 := by decide +kernel
  have b9677 : edgeBlock 12 193 7 0 := joinBlocks b9675 b9676
  have b9678 : edgeBlock 12 193 7 128 := by decide +kernel
  have b9679 : edgeBlock 12 193 8 0 := joinBlocks b9677 b9678
  have b9680 : edgeBlock 12 193 8 256 := by decide +kernel
  have b9681 : edgeBlock 12 193 9 0 := joinBlocks b9679 b9680
  have b9682 : edgeBlock 12 193 9 512 := by decide +kernel
  have b9683 : edgeBlock 12 193 10 0 := joinBlocks b9681 b9682
  have b9684 : passed 13 193 := fromEdges (by decide +kernel) b9683
  have b9685 : seedBlock 0 87 := seedFromChild b9684
  have b9686 : seedBlock 1 86 := joinBlocks b9670 b9685
  have b9687 : seedBlock 2 84 := joinBlocks grp300.2.1 b9686
  have b9688 : seedBlock 3 80 := joinBlocks grp300.1 b9687
  have b9689 : seedBlock 0 88 := by decide +kernel
  have b9690 : edgeBlock 12 197 2 0 := by decide +kernel
  have b9691 : edgeBlock 11 2053 2 0 := by decide +kernel
  have b9692 : edgeBlock 11 2053 2 4 := by decide +kernel
  have b9693 : edgeBlock 11 2053 3 0 := joinBlocks b9691 b9692
  have b9694 : edgeBlock 11 2053 3 8 := by decide +kernel
  have b9695 : edgeBlock 11 2053 4 0 := joinBlocks b9693 b9694
  exact ⟨b9688, b9689, b9690, b9695⟩

set_option maxHeartbeats 0 in
private theorem grp303 : seedBlock 1 88 := by
  have b9696 : edgeBlock 11 2053 4 16 := by decide +kernel
  have b9697 : edgeBlock 11 2053 5 0 := joinBlocks grp302.2.2.2 b9696
  have b9698 : edgeBlock 11 2053 5 32 := by decide +kernel
  have b9699 : edgeBlock 11 2053 6 0 := joinBlocks b9697 b9698
  have b9700 : edgeBlock 11 2053 6 64 := by decide +kernel
  have b9701 : edgeBlock 11 2053 7 0 := joinBlocks b9699 b9700
  have b9702 : edgeBlock 11 2053 7 128 := by decide +kernel
  have b9703 : edgeBlock 11 2053 8 0 := joinBlocks b9701 b9702
  have b9704 : passed 12 2053 := fromEdges (by decide +kernel) b9703
  have b9705 : edgeBlock 12 197 0 4 := fromChild (p := 2053) (by decide +kernel) b9704
  have b9706 : edgeBlock 12 197 0 5 := by decide +kernel
  have b9707 : edgeBlock 12 197 1 4 := joinBlocks b9705 b9706
  have b9708 : edgeBlock 12 197 1 6 := by decide +kernel
  have b9709 : edgeBlock 12 197 2 4 := joinBlocks b9707 b9708
  have b9710 : edgeBlock 12 197 3 0 := joinBlocks grp302.2.2.1 b9709
  have b9711 : edgeBlock 12 197 3 8 := by decide +kernel
  have b9712 : edgeBlock 12 197 4 0 := joinBlocks b9710 b9711
  have b9713 : edgeBlock 12 197 4 16 := by decide +kernel
  have b9714 : edgeBlock 12 197 5 0 := joinBlocks b9712 b9713
  have b9715 : edgeBlock 12 197 5 32 := by decide +kernel
  have b9716 : edgeBlock 12 197 6 0 := joinBlocks b9714 b9715
  have b9717 : edgeBlock 12 197 6 64 := by decide +kernel
  have b9718 : edgeBlock 12 197 7 0 := joinBlocks b9716 b9717
  have b9719 : edgeBlock 12 197 7 128 := by decide +kernel
  have b9720 : edgeBlock 12 197 8 0 := joinBlocks b9718 b9719
  have b9721 : edgeBlock 12 197 8 256 := by decide +kernel
  have b9722 : edgeBlock 12 197 9 0 := joinBlocks b9720 b9721
  have b9723 : edgeBlock 12 197 9 512 := by decide +kernel
  have b9724 : edgeBlock 12 197 10 0 := joinBlocks b9722 b9723
  have b9725 : passed 13 197 := fromEdges (by decide +kernel) b9724
  have b9726 : seedBlock 0 89 := seedFromChild b9725
  have b9727 : seedBlock 1 88 := joinBlocks grp302.2.1 b9726
  exact b9727

set_option maxHeartbeats 0 in
private theorem grp304 : edgeBlock 12 199 6 0 ∧ edgeBlock 12 199 6 64 := by
  have b9728 : edgeBlock 12 199 1 0 := by decide +kernel
  have b9729 : edgeBlock 12 199 0 2 := by decide +kernel
  have b9730 : edgeBlock 11 2833 0 0 := by decide +kernel
  have b9731 : edgeBlock 11 2833 0 1 := by decide +kernel
  have b9732 : edgeBlock 11 2833 1 0 := joinBlocks b9730 b9731
  have b9733 : edgeBlock 11 2833 1 2 := by decide +kernel
  have b9734 : edgeBlock 11 2833 2 0 := joinBlocks b9732 b9733
  have b9735 : edgeBlock 11 2833 2 4 := by decide +kernel
  have b9736 : edgeBlock 11 2833 3 0 := joinBlocks b9734 b9735
  have b9737 : edgeBlock 11 2833 3 8 := by decide +kernel
  have b9738 : edgeBlock 11 2833 4 0 := joinBlocks b9736 b9737
  have b9739 : edgeBlock 11 2833 4 16 := by decide +kernel
  have b9740 : edgeBlock 11 2833 5 0 := joinBlocks b9738 b9739
  have b9741 : edgeBlock 11 2833 5 32 := by decide +kernel
  have b9742 : edgeBlock 11 2833 6 0 := joinBlocks b9740 b9741
  have b9743 : edgeBlock 11 2833 6 64 := by decide +kernel
  have b9744 : edgeBlock 11 2833 7 0 := joinBlocks b9742 b9743
  have b9745 : edgeBlock 11 2833 7 128 := by decide +kernel
  have b9746 : edgeBlock 11 2833 8 0 := joinBlocks b9744 b9745
  have b9747 : passed 12 2833 := fromEdges (by decide +kernel) b9746
  have b9748 : edgeBlock 12 199 0 3 := fromChild (p := 2833) (by decide +kernel) b9747
  have b9749 : edgeBlock 12 199 1 2 := joinBlocks b9729 b9748
  have b9750 : edgeBlock 12 199 2 0 := joinBlocks b9728 b9749
  have b9751 : edgeBlock 12 199 2 4 := by decide +kernel
  have b9752 : edgeBlock 12 199 3 0 := joinBlocks b9750 b9751
  have b9753 : edgeBlock 12 199 3 8 := by decide +kernel
  have b9754 : edgeBlock 12 199 4 0 := joinBlocks b9752 b9753
  have b9755 : edgeBlock 12 199 4 16 := by decide +kernel
  have b9756 : edgeBlock 12 199 5 0 := joinBlocks b9754 b9755
  have b9757 : edgeBlock 12 199 5 32 := by decide +kernel
  have b9758 : edgeBlock 12 199 6 0 := joinBlocks b9756 b9757
  have b9759 : edgeBlock 12 199 6 64 := by decide +kernel
  exact ⟨b9758, b9759⟩

set_option maxHeartbeats 0 in
private theorem grp305 : seedBlock 5 64 ∧ edgeBlock 12 211 7 0 ∧ edgeBlock 12 211 7 128 := by
  have b9760 : edgeBlock 12 199 7 0 := joinBlocks grp304.1 grp304.2
  have b9761 : edgeBlock 12 199 7 128 := by decide +kernel
  have b9762 : edgeBlock 12 199 8 0 := joinBlocks b9760 b9761
  have b9763 : edgeBlock 12 199 8 256 := by decide +kernel
  have b9764 : edgeBlock 12 199 9 0 := joinBlocks b9762 b9763
  have b9765 : edgeBlock 12 199 9 512 := by decide +kernel
  have b9766 : edgeBlock 12 199 10 0 := joinBlocks b9764 b9765
  have b9767 : passed 13 199 := fromEdges (by decide +kernel) b9766
  have b9768 : seedBlock 0 90 := seedFromChild b9767
  have b9769 : seedBlock 0 91 := by decide +kernel
  have b9770 : seedBlock 1 90 := joinBlocks b9768 b9769
  have b9771 : seedBlock 2 88 := joinBlocks grp303 b9770
  have b9772 : seedBlock 2 92 := by decide +kernel
  have b9773 : seedBlock 3 88 := joinBlocks b9771 b9772
  have b9774 : seedBlock 4 80 := joinBlocks grp302.1 b9773
  have b9775 : seedBlock 5 64 := joinBlocks grp296.1 b9774
  have b9776 : edgeBlock 12 211 2 0 := by decide +kernel
  have b9777 : edgeBlock 12 211 1 4 := by decide +kernel
  have b9778 : edgeBlock 12 211 1 6 := by decide +kernel
  have b9779 : edgeBlock 12 211 2 4 := joinBlocks b9777 b9778
  have b9780 : edgeBlock 12 211 3 0 := joinBlocks b9776 b9779
  have b9781 : edgeBlock 12 211 2 8 := by decide +kernel
  have b9782 : edgeBlock 12 211 2 12 := by decide +kernel
  have b9783 : edgeBlock 12 211 3 8 := joinBlocks b9781 b9782
  have b9784 : edgeBlock 12 211 4 0 := joinBlocks b9780 b9783
  have b9785 : edgeBlock 12 211 4 16 := by decide +kernel
  have b9786 : edgeBlock 12 211 5 0 := joinBlocks b9784 b9785
  have b9787 : edgeBlock 12 211 5 32 := by decide +kernel
  have b9788 : edgeBlock 12 211 6 0 := joinBlocks b9786 b9787
  have b9789 : edgeBlock 12 211 6 64 := by decide +kernel
  have b9790 : edgeBlock 12 211 7 0 := joinBlocks b9788 b9789
  have b9791 : edgeBlock 12 211 7 128 := by decide +kernel
  exact ⟨b9775, b9790, b9791⟩

set_option maxHeartbeats 0 in
private theorem grp306 : seedBlock 3 96 ∧ edgeBlock 12 227 5 0 := by
  have b9792 : edgeBlock 12 211 8 0 := joinBlocks grp305.2.1 grp305.2.2
  have b9793 : edgeBlock 12 211 8 256 := by decide +kernel
  have b9794 : edgeBlock 12 211 9 0 := joinBlocks b9792 b9793
  have b9795 : edgeBlock 12 211 9 512 := by decide +kernel
  have b9796 : edgeBlock 12 211 10 0 := joinBlocks b9794 b9795
  have b9797 : passed 13 211 := fromEdges (by decide +kernel) b9796
  have b9798 : seedBlock 0 96 := seedFromChild b9797
  have b9799 : seedBlock 0 97 := by decide +kernel
  have b9800 : seedBlock 1 96 := joinBlocks b9798 b9799
  have b9801 : seedBlock 1 98 := by decide +kernel
  have b9802 : seedBlock 2 96 := joinBlocks b9800 b9801
  have b9803 : seedBlock 1 100 := by decide +kernel
  have b9804 : edgeBlock 12 223 5 0 := by decide +kernel
  have b9805 : edgeBlock 12 223 5 32 := by decide +kernel
  have b9806 : edgeBlock 12 223 6 0 := joinBlocks b9804 b9805
  have b9807 : edgeBlock 12 223 6 64 := by decide +kernel
  have b9808 : edgeBlock 12 223 7 0 := joinBlocks b9806 b9807
  have b9809 : edgeBlock 12 223 7 128 := by decide +kernel
  have b9810 : edgeBlock 12 223 8 0 := joinBlocks b9808 b9809
  have b9811 : edgeBlock 12 223 8 256 := by decide +kernel
  have b9812 : edgeBlock 12 223 9 0 := joinBlocks b9810 b9811
  have b9813 : edgeBlock 12 223 9 512 := by decide +kernel
  have b9814 : edgeBlock 12 223 10 0 := joinBlocks b9812 b9813
  have b9815 : passed 13 223 := fromEdges (by decide +kernel) b9814
  have b9816 : seedBlock 0 102 := seedFromChild b9815
  have b9817 : seedBlock 0 103 := by decide +kernel
  have b9818 : seedBlock 1 102 := joinBlocks b9816 b9817
  have b9819 : seedBlock 2 100 := joinBlocks b9803 b9818
  have b9820 : seedBlock 3 96 := joinBlocks b9802 b9819
  have b9821 : edgeBlock 12 227 4 0 := by decide +kernel
  have b9822 : edgeBlock 12 227 4 16 := by decide +kernel
  have b9823 : edgeBlock 12 227 5 0 := joinBlocks b9821 b9822
  exact ⟨b9820, b9823⟩

set_option maxHeartbeats 0 in
private theorem grp307 : seedBlock 0 104 ∧ edgeBlock 12 229 2 0 ∧ edgeBlock 12 229 0 4 := by
  have b9824 : edgeBlock 12 227 5 32 := by decide +kernel
  have b9825 : edgeBlock 12 227 6 0 := joinBlocks grp306.2 b9824
  have b9826 : edgeBlock 12 227 6 64 := by decide +kernel
  have b9827 : edgeBlock 12 227 7 0 := joinBlocks b9825 b9826
  have b9828 : edgeBlock 12 227 7 128 := by decide +kernel
  have b9829 : edgeBlock 12 227 8 0 := joinBlocks b9827 b9828
  have b9830 : edgeBlock 12 227 8 256 := by decide +kernel
  have b9831 : edgeBlock 12 227 9 0 := joinBlocks b9829 b9830
  have b9832 : edgeBlock 12 227 9 512 := by decide +kernel
  have b9833 : edgeBlock 12 227 10 0 := joinBlocks b9831 b9832
  have b9834 : passed 13 227 := fromEdges (by decide +kernel) b9833
  have b9835 : seedBlock 0 104 := seedFromChild b9834
  have b9836 : edgeBlock 12 229 2 0 := by decide +kernel
  have b9837 : edgeBlock 11 2141 0 0 := by decide +kernel
  have b9838 : edgeBlock 11 2141 0 1 := by decide +kernel
  have b9839 : edgeBlock 11 2141 1 0 := joinBlocks b9837 b9838
  have b9840 : edgeBlock 11 2141 1 2 := by decide +kernel
  have b9841 : edgeBlock 11 2141 2 0 := joinBlocks b9839 b9840
  have b9842 : edgeBlock 11 2141 2 4 := by decide +kernel
  have b9843 : edgeBlock 11 2141 3 0 := joinBlocks b9841 b9842
  have b9844 : edgeBlock 11 2141 3 8 := by decide +kernel
  have b9845 : edgeBlock 11 2141 4 0 := joinBlocks b9843 b9844
  have b9846 : edgeBlock 11 2141 4 16 := by decide +kernel
  have b9847 : edgeBlock 11 2141 5 0 := joinBlocks b9845 b9846
  have b9848 : edgeBlock 11 2141 5 32 := by decide +kernel
  have b9849 : edgeBlock 11 2141 6 0 := joinBlocks b9847 b9848
  have b9850 : edgeBlock 11 2141 6 64 := by decide +kernel
  have b9851 : edgeBlock 11 2141 7 0 := joinBlocks b9849 b9850
  have b9852 : edgeBlock 11 2141 7 128 := by decide +kernel
  have b9853 : edgeBlock 11 2141 8 0 := joinBlocks b9851 b9852
  have b9854 : passed 12 2141 := fromEdges (by decide +kernel) b9853
  have b9855 : edgeBlock 12 229 0 4 := fromChild (p := 2141) (by decide +kernel) b9854
  exact ⟨b9835, b9836, b9855⟩

set_option maxHeartbeats 0 in
private theorem grp308 : seedBlock 1 104 ∧ seedBlock 0 106 ∧ edgeBlock 12 233 1 0 := by
  have b9856 : edgeBlock 12 229 0 5 := by decide +kernel
  have b9857 : edgeBlock 12 229 1 4 := joinBlocks grp307.2.2 b9856
  have b9858 : edgeBlock 12 229 1 6 := by decide +kernel
  have b9859 : edgeBlock 12 229 2 4 := joinBlocks b9857 b9858
  have b9860 : edgeBlock 12 229 3 0 := joinBlocks grp307.2.1 b9859
  have b9861 : edgeBlock 12 229 3 8 := by decide +kernel
  have b9862 : edgeBlock 12 229 4 0 := joinBlocks b9860 b9861
  have b9863 : edgeBlock 12 229 4 16 := by decide +kernel
  have b9864 : edgeBlock 12 229 5 0 := joinBlocks b9862 b9863
  have b9865 : edgeBlock 12 229 5 32 := by decide +kernel
  have b9866 : edgeBlock 12 229 6 0 := joinBlocks b9864 b9865
  have b9867 : edgeBlock 12 229 6 64 := by decide +kernel
  have b9868 : edgeBlock 12 229 7 0 := joinBlocks b9866 b9867
  have b9869 : edgeBlock 12 229 7 128 := by decide +kernel
  have b9870 : edgeBlock 12 229 8 0 := joinBlocks b9868 b9869
  have b9871 : edgeBlock 12 229 8 256 := by decide +kernel
  have b9872 : edgeBlock 12 229 9 0 := joinBlocks b9870 b9871
  have b9873 : edgeBlock 12 229 9 512 := by decide +kernel
  have b9874 : edgeBlock 12 229 10 0 := joinBlocks b9872 b9873
  have b9875 : passed 13 229 := fromEdges (by decide +kernel) b9874
  have b9876 : seedBlock 0 105 := seedFromChild b9875
  have b9877 : seedBlock 1 104 := joinBlocks grp307.1 b9876
  have b9878 : seedBlock 0 106 := by decide +kernel
  have b9879 : edgeBlock 12 233 0 0 := by decide +kernel
  have b9880 : edgeBlock 11 2003 7 0 := by decide +kernel
  have b9881 : edgeBlock 11 2003 7 128 := by decide +kernel
  have b9882 : edgeBlock 11 2003 8 0 := joinBlocks b9880 b9881
  have b9883 : edgeBlock 11 2003 8 256 := by decide +kernel
  have b9884 : edgeBlock 11 2003 9 0 := joinBlocks b9882 b9883
  have b9885 : passed 12 2003 := fromEdges (by decide +kernel) b9884
  have b9886 : edgeBlock 12 233 0 1 := fromChild (p := 2003) (by decide +kernel) b9885
  have b9887 : edgeBlock 12 233 1 0 := joinBlocks b9879 b9886
  exact ⟨b9877, b9878, b9887⟩

set_option maxHeartbeats 0 in
private theorem grp309 : edgeBlock 12 233 2 0 ∧ edgeBlock 11 2749 2 0 ∧ edgeBlock 11 2749 2 4 := by
  have b9888 : edgeBlock 12 233 1 2 := by decide +kernel
  have b9889 : edgeBlock 12 233 2 0 := joinBlocks grp308.2.2 b9888
  have b9890 : edgeBlock 10 9067 0 0 := by decide +kernel
  have b9891 : edgeBlock 9 47087 6 0 := by decide +kernel
  have b9892 : edgeBlock 9 47087 6 64 := by decide +kernel
  have b9893 : edgeBlock 9 47087 7 0 := joinBlocks b9891 b9892
  have b9894 : edgeBlock 9 47087 7 128 := by decide +kernel
  have b9895 : edgeBlock 9 47087 8 0 := joinBlocks b9893 b9894
  have b9896 : passed 10 47087 := fromEdges (by decide +kernel) b9895
  have b9897 : edgeBlock 10 9067 0 1 := fromChild (p := 47087) (by decide +kernel) b9896
  have b9898 : edgeBlock 10 9067 1 0 := joinBlocks b9890 b9897
  have b9899 : edgeBlock 10 9067 1 2 := by decide +kernel
  have b9900 : edgeBlock 10 9067 2 0 := joinBlocks b9898 b9899
  have b9901 : edgeBlock 10 9067 2 4 := by decide +kernel
  have b9902 : edgeBlock 10 9067 3 0 := joinBlocks b9900 b9901
  have b9903 : edgeBlock 10 9067 3 8 := by decide +kernel
  have b9904 : edgeBlock 10 9067 4 0 := joinBlocks b9902 b9903
  have b9905 : edgeBlock 10 9067 4 16 := by decide +kernel
  have b9906 : edgeBlock 10 9067 5 0 := joinBlocks b9904 b9905
  have b9907 : edgeBlock 10 9067 5 32 := by decide +kernel
  have b9908 : edgeBlock 10 9067 6 0 := joinBlocks b9906 b9907
  have b9909 : edgeBlock 10 9067 6 64 := by decide +kernel
  have b9910 : edgeBlock 10 9067 7 0 := joinBlocks b9908 b9909
  have b9911 : edgeBlock 10 9067 7 128 := by decide +kernel
  have b9912 : edgeBlock 10 9067 8 0 := joinBlocks b9910 b9911
  have b9913 : passed 11 9067 := fromEdges (by decide +kernel) b9912
  have b9914 : edgeBlock 11 2749 0 0 := fromChild (p := 9067) (by decide +kernel) b9913
  have b9915 : edgeBlock 11 2749 0 1 := by decide +kernel
  have b9916 : edgeBlock 11 2749 1 0 := joinBlocks b9914 b9915
  have b9917 : edgeBlock 11 2749 1 2 := by decide +kernel
  have b9918 : edgeBlock 11 2749 2 0 := joinBlocks b9916 b9917
  have b9919 : edgeBlock 11 2749 2 4 := by decide +kernel
  exact ⟨b9889, b9918, b9919⟩

set_option maxHeartbeats 0 in
private theorem grp310 : edgeBlock 12 233 10 0 := by
  have b9920 : edgeBlock 11 2749 3 0 := joinBlocks grp309.2.1 grp309.2.2
  have b9921 : edgeBlock 11 2749 3 8 := by decide +kernel
  have b9922 : edgeBlock 11 2749 4 0 := joinBlocks b9920 b9921
  have b9923 : edgeBlock 11 2749 4 16 := by decide +kernel
  have b9924 : edgeBlock 11 2749 5 0 := joinBlocks b9922 b9923
  have b9925 : edgeBlock 11 2749 5 32 := by decide +kernel
  have b9926 : edgeBlock 11 2749 6 0 := joinBlocks b9924 b9925
  have b9927 : edgeBlock 11 2749 6 64 := by decide +kernel
  have b9928 : edgeBlock 11 2749 7 0 := joinBlocks b9926 b9927
  have b9929 : edgeBlock 11 2749 7 128 := by decide +kernel
  have b9930 : edgeBlock 11 2749 8 0 := joinBlocks b9928 b9929
  have b9931 : passed 12 2749 := fromEdges (by decide +kernel) b9930
  have b9932 : edgeBlock 12 233 0 4 := fromChild (p := 2749) (by decide +kernel) b9931
  have b9933 : edgeBlock 12 233 0 5 := by decide +kernel
  have b9934 : edgeBlock 12 233 1 4 := joinBlocks b9932 b9933
  have b9935 : edgeBlock 12 233 1 6 := by decide +kernel
  have b9936 : edgeBlock 12 233 2 4 := joinBlocks b9934 b9935
  have b9937 : edgeBlock 12 233 3 0 := joinBlocks grp309.1 b9936
  have b9938 : edgeBlock 12 233 3 8 := by decide +kernel
  have b9939 : edgeBlock 12 233 4 0 := joinBlocks b9937 b9938
  have b9940 : edgeBlock 12 233 4 16 := by decide +kernel
  have b9941 : edgeBlock 12 233 5 0 := joinBlocks b9939 b9940
  have b9942 : edgeBlock 12 233 5 32 := by decide +kernel
  have b9943 : edgeBlock 12 233 6 0 := joinBlocks b9941 b9942
  have b9944 : edgeBlock 12 233 6 64 := by decide +kernel
  have b9945 : edgeBlock 12 233 7 0 := joinBlocks b9943 b9944
  have b9946 : edgeBlock 12 233 7 128 := by decide +kernel
  have b9947 : edgeBlock 12 233 8 0 := joinBlocks b9945 b9946
  have b9948 : edgeBlock 12 233 8 256 := by decide +kernel
  have b9949 : edgeBlock 12 233 9 0 := joinBlocks b9947 b9948
  have b9950 : edgeBlock 12 233 9 512 := by decide +kernel
  have b9951 : edgeBlock 12 233 10 0 := joinBlocks b9949 b9950
  exact b9951

set_option maxHeartbeats 0 in
private theorem grp311 : seedBlock 2 104 ∧ seedBlock 1 108 ∧ edgeBlock 12 239 7 0 := by
  have b9952 : passed 13 233 := fromEdges (by decide +kernel) grp310
  have b9953 : seedBlock 0 107 := seedFromChild b9952
  have b9954 : seedBlock 1 106 := joinBlocks grp308.2.1 b9953
  have b9955 : seedBlock 2 104 := joinBlocks grp308.1 b9954
  have b9956 : seedBlock 1 108 := by decide +kernel
  have b9957 : edgeBlock 12 239 0 0 := by decide +kernel
  have b9958 : edgeBlock 11 1163 4 0 := by decide +kernel
  have b9959 : edgeBlock 11 1163 4 16 := by decide +kernel
  have b9960 : edgeBlock 11 1163 5 0 := joinBlocks b9958 b9959
  have b9961 : edgeBlock 11 1163 5 32 := by decide +kernel
  have b9962 : edgeBlock 11 1163 6 0 := joinBlocks b9960 b9961
  have b9963 : edgeBlock 11 1163 6 64 := by decide +kernel
  have b9964 : edgeBlock 11 1163 7 0 := joinBlocks b9962 b9963
  have b9965 : edgeBlock 11 1163 7 128 := by decide +kernel
  have b9966 : edgeBlock 11 1163 8 0 := joinBlocks b9964 b9965
  have b9967 : edgeBlock 11 1163 8 256 := by decide +kernel
  have b9968 : edgeBlock 11 1163 9 0 := joinBlocks b9966 b9967
  have b9969 : passed 12 1163 := fromEdges (by decide +kernel) b9968
  have b9970 : edgeBlock 12 239 0 1 := fromChild (p := 1163) (by decide +kernel) b9969
  have b9971 : edgeBlock 12 239 1 0 := joinBlocks b9957 b9970
  have b9972 : edgeBlock 12 239 1 2 := by decide +kernel
  have b9973 : edgeBlock 12 239 2 0 := joinBlocks b9971 b9972
  have b9974 : edgeBlock 12 239 2 4 := by decide +kernel
  have b9975 : edgeBlock 12 239 3 0 := joinBlocks b9973 b9974
  have b9976 : edgeBlock 12 239 3 8 := by decide +kernel
  have b9977 : edgeBlock 12 239 4 0 := joinBlocks b9975 b9976
  have b9978 : edgeBlock 12 239 4 16 := by decide +kernel
  have b9979 : edgeBlock 12 239 5 0 := joinBlocks b9977 b9978
  have b9980 : edgeBlock 12 239 5 32 := by decide +kernel
  have b9981 : edgeBlock 12 239 6 0 := joinBlocks b9979 b9980
  have b9982 : edgeBlock 12 239 6 64 := by decide +kernel
  have b9983 : edgeBlock 12 239 7 0 := joinBlocks b9981 b9982
  exact ⟨b9955, b9956, b9983⟩

set_option maxHeartbeats 0 in
private theorem grp312 : seedBlock 0 110 ∧ edgeBlock 12 241 7 0 ∧ edgeBlock 12 241 7 128 := by
  have b9984 : edgeBlock 12 239 7 128 := by decide +kernel
  have b9985 : edgeBlock 12 239 8 0 := joinBlocks grp311.2.2 b9984
  have b9986 : edgeBlock 12 239 8 256 := by decide +kernel
  have b9987 : edgeBlock 12 239 9 0 := joinBlocks b9985 b9986
  have b9988 : edgeBlock 12 239 9 512 := by decide +kernel
  have b9989 : edgeBlock 12 239 10 0 := joinBlocks b9987 b9988
  have b9990 : passed 13 239 := fromEdges (by decide +kernel) b9989
  have b9991 : seedBlock 0 110 := seedFromChild b9990
  have b9992 : edgeBlock 12 241 0 0 := by decide +kernel
  have b9993 : edgeBlock 11 1867 6 0 := by decide +kernel
  have b9994 : edgeBlock 11 1867 6 64 := by decide +kernel
  have b9995 : edgeBlock 11 1867 7 0 := joinBlocks b9993 b9994
  have b9996 : edgeBlock 11 1867 7 128 := by decide +kernel
  have b9997 : edgeBlock 11 1867 8 0 := joinBlocks b9995 b9996
  have b9998 : edgeBlock 11 1867 8 256 := by decide +kernel
  have b9999 : edgeBlock 11 1867 9 0 := joinBlocks b9997 b9998
  have b10000 : passed 12 1867 := fromEdges (by decide +kernel) b9999
  have b10001 : edgeBlock 12 241 0 1 := fromChild (p := 1867) (by decide +kernel) b10000
  have b10002 : edgeBlock 12 241 1 0 := joinBlocks b9992 b10001
  have b10003 : edgeBlock 12 241 1 2 := by decide +kernel
  have b10004 : edgeBlock 12 241 2 0 := joinBlocks b10002 b10003
  have b10005 : edgeBlock 12 241 2 4 := by decide +kernel
  have b10006 : edgeBlock 12 241 3 0 := joinBlocks b10004 b10005
  have b10007 : edgeBlock 12 241 3 8 := by decide +kernel
  have b10008 : edgeBlock 12 241 4 0 := joinBlocks b10006 b10007
  have b10009 : edgeBlock 12 241 4 16 := by decide +kernel
  have b10010 : edgeBlock 12 241 5 0 := joinBlocks b10008 b10009
  have b10011 : edgeBlock 12 241 5 32 := by decide +kernel
  have b10012 : edgeBlock 12 241 6 0 := joinBlocks b10010 b10011
  have b10013 : edgeBlock 12 241 6 64 := by decide +kernel
  have b10014 : edgeBlock 12 241 7 0 := joinBlocks b10012 b10013
  have b10015 : edgeBlock 12 241 7 128 := by decide +kernel
  exact ⟨b9991, b10014, b10015⟩

set_option maxHeartbeats 0 in
private theorem grp313 : seedBlock 4 96 ∧ seedBlock 2 112 ∧ edgeBlock 12 251 7 0 ∧ edgeBlock 12 251 7 128 := by
  have b10016 : edgeBlock 12 241 8 0 := joinBlocks grp312.2.1 grp312.2.2
  have b10017 : edgeBlock 12 241 8 256 := by decide +kernel
  have b10018 : edgeBlock 12 241 9 0 := joinBlocks b10016 b10017
  have b10019 : edgeBlock 12 241 9 512 := by decide +kernel
  have b10020 : edgeBlock 12 241 10 0 := joinBlocks b10018 b10019
  have b10021 : passed 13 241 := fromEdges (by decide +kernel) b10020
  have b10022 : seedBlock 0 111 := seedFromChild b10021
  have b10023 : seedBlock 1 110 := joinBlocks grp312.1 b10022
  have b10024 : seedBlock 2 108 := joinBlocks grp311.2.1 b10023
  have b10025 : seedBlock 3 104 := joinBlocks grp311.1 b10024
  have b10026 : seedBlock 4 96 := joinBlocks grp306.1 b10025
  have b10027 : seedBlock 2 112 := by decide +kernel
  have b10028 : edgeBlock 12 251 0 0 := by decide +kernel
  have b10029 : edgeBlock 11 1499 8 0 := by decide +kernel
  have b10030 : edgeBlock 11 1499 8 256 := by decide +kernel
  have b10031 : edgeBlock 11 1499 9 0 := joinBlocks b10029 b10030
  have b10032 : passed 12 1499 := fromEdges (by decide +kernel) b10031
  have b10033 : edgeBlock 12 251 0 1 := fromChild (p := 1499) (by decide +kernel) b10032
  have b10034 : edgeBlock 12 251 1 0 := joinBlocks b10028 b10033
  have b10035 : edgeBlock 12 251 1 2 := by decide +kernel
  have b10036 : edgeBlock 12 251 2 0 := joinBlocks b10034 b10035
  have b10037 : edgeBlock 12 251 2 4 := by decide +kernel
  have b10038 : edgeBlock 12 251 3 0 := joinBlocks b10036 b10037
  have b10039 : edgeBlock 12 251 3 8 := by decide +kernel
  have b10040 : edgeBlock 12 251 4 0 := joinBlocks b10038 b10039
  have b10041 : edgeBlock 12 251 4 16 := by decide +kernel
  have b10042 : edgeBlock 12 251 5 0 := joinBlocks b10040 b10041
  have b10043 : edgeBlock 12 251 5 32 := by decide +kernel
  have b10044 : edgeBlock 12 251 6 0 := joinBlocks b10042 b10043
  have b10045 : edgeBlock 12 251 6 64 := by decide +kernel
  have b10046 : edgeBlock 12 251 7 0 := joinBlocks b10044 b10045
  have b10047 : edgeBlock 12 251 7 128 := by decide +kernel
  exact ⟨b10026, b10027, b10046, b10047⟩

set_option maxHeartbeats 0 in
private theorem grp314 : seedBlock 3 112 ∧ seedBlock 1 120 ∧ seedBlock 1 122 := by
  have b10048 : edgeBlock 12 251 8 0 := joinBlocks grp313.2.2.1 grp313.2.2.2
  have b10049 : edgeBlock 12 251 8 256 := by decide +kernel
  have b10050 : edgeBlock 12 251 9 0 := joinBlocks b10048 b10049
  have b10051 : edgeBlock 12 251 9 512 := by decide +kernel
  have b10052 : edgeBlock 12 251 10 0 := joinBlocks b10050 b10051
  have b10053 : passed 13 251 := fromEdges (by decide +kernel) b10052
  have b10054 : seedBlock 0 116 := seedFromChild b10053
  have b10055 : seedBlock 0 117 := by decide +kernel
  have b10056 : seedBlock 1 116 := joinBlocks b10054 b10055
  have b10057 : seedBlock 1 118 := by decide +kernel
  have b10058 : seedBlock 2 116 := joinBlocks b10056 b10057
  have b10059 : seedBlock 3 112 := joinBlocks grp313.2.1 b10058
  have b10060 : seedBlock 1 120 := by decide +kernel
  have b10061 : edgeBlock 12 263 2 0 := by decide +kernel
  have b10062 : edgeBlock 12 263 2 4 := by decide +kernel
  have b10063 : edgeBlock 12 263 3 0 := joinBlocks b10061 b10062
  have b10064 : edgeBlock 12 263 3 8 := by decide +kernel
  have b10065 : edgeBlock 12 263 4 0 := joinBlocks b10063 b10064
  have b10066 : edgeBlock 12 263 4 16 := by decide +kernel
  have b10067 : edgeBlock 12 263 5 0 := joinBlocks b10065 b10066
  have b10068 : edgeBlock 12 263 5 32 := by decide +kernel
  have b10069 : edgeBlock 12 263 6 0 := joinBlocks b10067 b10068
  have b10070 : edgeBlock 12 263 6 64 := by decide +kernel
  have b10071 : edgeBlock 12 263 7 0 := joinBlocks b10069 b10070
  have b10072 : edgeBlock 12 263 7 128 := by decide +kernel
  have b10073 : edgeBlock 12 263 8 0 := joinBlocks b10071 b10072
  have b10074 : edgeBlock 12 263 8 256 := by decide +kernel
  have b10075 : edgeBlock 12 263 9 0 := joinBlocks b10073 b10074
  have b10076 : passed 13 263 := fromEdges (by decide +kernel) b10075
  have b10077 : seedBlock 0 122 := seedFromChild b10076
  have b10078 : seedBlock 0 123 := by decide +kernel
  have b10079 : seedBlock 1 122 := joinBlocks b10077 b10078
  exact ⟨b10059, b10060, b10079⟩

set_option maxHeartbeats 0 in
private theorem grp315 : seedBlock 7 0 ∧ seedBlock 0 128 ∧ edgeBlock 12 277 6 0 ∧ edgeBlock 12 277 6 64 := by
  have b10080 : seedBlock 2 120 := joinBlocks grp314.2.1 grp314.2.2
  have b10081 : seedBlock 0 124 := by decide +kernel
  have b10082 : edgeBlock 12 269 7 0 := by decide +kernel
  have b10083 : edgeBlock 12 269 7 128 := by decide +kernel
  have b10084 : edgeBlock 12 269 8 0 := joinBlocks b10082 b10083
  have b10085 : edgeBlock 12 269 8 256 := by decide +kernel
  have b10086 : edgeBlock 12 269 9 0 := joinBlocks b10084 b10085
  have b10087 : passed 13 269 := fromEdges (by decide +kernel) b10086
  have b10088 : seedBlock 0 125 := seedFromChild b10087
  have b10089 : seedBlock 1 124 := joinBlocks b10081 b10088
  have b10090 : edgeBlock 12 271 6 0 := by decide +kernel
  have b10091 : edgeBlock 12 271 6 64 := by decide +kernel
  have b10092 : edgeBlock 12 271 7 0 := joinBlocks b10090 b10091
  have b10093 : edgeBlock 12 271 7 128 := by decide +kernel
  have b10094 : edgeBlock 12 271 8 0 := joinBlocks b10092 b10093
  have b10095 : edgeBlock 12 271 8 256 := by decide +kernel
  have b10096 : edgeBlock 12 271 9 0 := joinBlocks b10094 b10095
  have b10097 : passed 13 271 := fromEdges (by decide +kernel) b10096
  have b10098 : seedBlock 0 126 := seedFromChild b10097
  have b10099 : seedBlock 0 127 := by decide +kernel
  have b10100 : seedBlock 1 126 := joinBlocks b10098 b10099
  have b10101 : seedBlock 2 124 := joinBlocks b10089 b10100
  have b10102 : seedBlock 3 120 := joinBlocks b10080 b10101
  have b10103 : seedBlock 4 112 := joinBlocks grp314.1 b10102
  have b10104 : seedBlock 5 96 := joinBlocks grp313.1 b10103
  have b10105 : seedBlock 6 64 := joinBlocks grp305.1 b10104
  have b10106 : seedBlock 7 0 := joinBlocks grp281.1 b10105
  have b10107 : seedBlock 0 128 := by decide +kernel
  have b10108 : edgeBlock 12 277 5 0 := by decide +kernel
  have b10109 : edgeBlock 12 277 5 32 := by decide +kernel
  have b10110 : edgeBlock 12 277 6 0 := joinBlocks b10108 b10109
  have b10111 : edgeBlock 12 277 6 64 := by decide +kernel
  exact ⟨b10106, b10107, b10110, b10111⟩

set_option maxHeartbeats 0 in
private theorem grp316 : seedBlock 2 128 ∧ edgeBlock 12 283 6 0 ∧ edgeBlock 12 283 6 64 := by
  have b10112 : edgeBlock 12 277 7 0 := joinBlocks grp315.2.2.1 grp315.2.2.2
  have b10113 : edgeBlock 12 277 7 128 := by decide +kernel
  have b10114 : edgeBlock 12 277 8 0 := joinBlocks b10112 b10113
  have b10115 : edgeBlock 12 277 8 256 := by decide +kernel
  have b10116 : edgeBlock 12 277 9 0 := joinBlocks b10114 b10115
  have b10117 : passed 13 277 := fromEdges (by decide +kernel) b10116
  have b10118 : seedBlock 0 129 := seedFromChild b10117
  have b10119 : seedBlock 1 128 := joinBlocks grp315.2.1 b10118
  have b10120 : seedBlock 0 130 := by decide +kernel
  have b10121 : edgeBlock 12 281 5 0 := by decide +kernel
  have b10122 : edgeBlock 12 281 5 32 := by decide +kernel
  have b10123 : edgeBlock 12 281 6 0 := joinBlocks b10121 b10122
  have b10124 : edgeBlock 12 281 6 64 := by decide +kernel
  have b10125 : edgeBlock 12 281 7 0 := joinBlocks b10123 b10124
  have b10126 : edgeBlock 12 281 7 128 := by decide +kernel
  have b10127 : edgeBlock 12 281 8 0 := joinBlocks b10125 b10126
  have b10128 : edgeBlock 12 281 8 256 := by decide +kernel
  have b10129 : edgeBlock 12 281 9 0 := joinBlocks b10127 b10128
  have b10130 : passed 13 281 := fromEdges (by decide +kernel) b10129
  have b10131 : seedBlock 0 131 := seedFromChild b10130
  have b10132 : seedBlock 1 130 := joinBlocks b10120 b10131
  have b10133 : seedBlock 2 128 := joinBlocks b10119 b10132
  have b10134 : edgeBlock 12 283 2 0 := by decide +kernel
  have b10135 : edgeBlock 12 283 2 4 := by decide +kernel
  have b10136 : edgeBlock 12 283 3 0 := joinBlocks b10134 b10135
  have b10137 : edgeBlock 12 283 3 8 := by decide +kernel
  have b10138 : edgeBlock 12 283 4 0 := joinBlocks b10136 b10137
  have b10139 : edgeBlock 12 283 4 16 := by decide +kernel
  have b10140 : edgeBlock 12 283 5 0 := joinBlocks b10138 b10139
  have b10141 : edgeBlock 12 283 5 32 := by decide +kernel
  have b10142 : edgeBlock 12 283 6 0 := joinBlocks b10140 b10141
  have b10143 : edgeBlock 12 283 6 64 := by decide +kernel
  exact ⟨b10133, b10142, b10143⟩

set_option maxHeartbeats 0 in
private theorem grp317 : seedBlock 4 128 ∧ edgeBlock 12 307 0 0 ∧ edgeBlock 10 10739 6 0 := by
  have b10144 : edgeBlock 12 283 7 0 := joinBlocks grp316.2.1 grp316.2.2
  have b10145 : edgeBlock 12 283 7 128 := by decide +kernel
  have b10146 : edgeBlock 12 283 8 0 := joinBlocks b10144 b10145
  have b10147 : edgeBlock 12 283 8 256 := by decide +kernel
  have b10148 : edgeBlock 12 283 9 0 := joinBlocks b10146 b10147
  have b10149 : passed 13 283 := fromEdges (by decide +kernel) b10148
  have b10150 : seedBlock 0 132 := seedFromChild b10149
  have b10151 : seedBlock 0 133 := by decide +kernel
  have b10152 : seedBlock 1 132 := joinBlocks b10150 b10151
  have b10153 : seedBlock 1 134 := by decide +kernel
  have b10154 : seedBlock 2 132 := joinBlocks b10152 b10153
  have b10155 : seedBlock 3 128 := joinBlocks grp316.1 b10154
  have b10156 : seedBlock 0 136 := by decide +kernel
  have b10157 : edgeBlock 12 293 7 0 := by decide +kernel
  have b10158 : edgeBlock 12 293 7 128 := by decide +kernel
  have b10159 : edgeBlock 12 293 8 0 := joinBlocks b10157 b10158
  have b10160 : edgeBlock 12 293 8 256 := by decide +kernel
  have b10161 : edgeBlock 12 293 9 0 := joinBlocks b10159 b10160
  have b10162 : passed 13 293 := fromEdges (by decide +kernel) b10161
  have b10163 : seedBlock 0 137 := seedFromChild b10162
  have b10164 : seedBlock 1 136 := joinBlocks b10156 b10163
  have b10165 : seedBlock 1 138 := by decide +kernel
  have b10166 : seedBlock 2 136 := joinBlocks b10164 b10165
  have b10167 : seedBlock 2 140 := by decide +kernel
  have b10168 : seedBlock 3 136 := joinBlocks b10166 b10167
  have b10169 : seedBlock 4 128 := joinBlocks b10155 b10168
  have b10170 : edgeBlock 12 307 0 0 := by decide +kernel
  have b10171 : edgeBlock 10 10739 4 0 := by decide +kernel
  have b10172 : edgeBlock 10 10739 4 16 := by decide +kernel
  have b10173 : edgeBlock 10 10739 5 0 := joinBlocks b10171 b10172
  have b10174 : edgeBlock 10 10739 5 32 := by decide +kernel
  have b10175 : edgeBlock 10 10739 6 0 := joinBlocks b10173 b10174
  exact ⟨b10169, b10170, b10175⟩

set_option maxHeartbeats 0 in
private theorem grp318 : edgeBlock 12 307 4 0 ∧ edgeBlock 12 307 4 16 := by
  have b10176 : edgeBlock 10 10739 6 64 := by decide +kernel
  have b10177 : edgeBlock 10 10739 7 0 := joinBlocks grp317.2.2 b10176
  have b10178 : edgeBlock 10 10739 7 128 := by decide +kernel
  have b10179 : edgeBlock 10 10739 8 0 := joinBlocks b10177 b10178
  have b10180 : passed 11 10739 := fromEdges (by decide +kernel) b10179
  have b10181 : edgeBlock 11 2657 0 0 := fromChild (p := 10739) (by decide +kernel) b10180
  have b10182 : edgeBlock 11 2657 0 1 := by decide +kernel
  have b10183 : edgeBlock 11 2657 1 0 := joinBlocks b10181 b10182
  have b10184 : edgeBlock 11 2657 1 2 := by decide +kernel
  have b10185 : edgeBlock 11 2657 2 0 := joinBlocks b10183 b10184
  have b10186 : edgeBlock 11 2657 2 4 := by decide +kernel
  have b10187 : edgeBlock 11 2657 3 0 := joinBlocks b10185 b10186
  have b10188 : edgeBlock 11 2657 3 8 := by decide +kernel
  have b10189 : edgeBlock 11 2657 4 0 := joinBlocks b10187 b10188
  have b10190 : edgeBlock 11 2657 4 16 := by decide +kernel
  have b10191 : edgeBlock 11 2657 5 0 := joinBlocks b10189 b10190
  have b10192 : edgeBlock 11 2657 5 32 := by decide +kernel
  have b10193 : edgeBlock 11 2657 6 0 := joinBlocks b10191 b10192
  have b10194 : edgeBlock 11 2657 6 64 := by decide +kernel
  have b10195 : edgeBlock 11 2657 7 0 := joinBlocks b10193 b10194
  have b10196 : edgeBlock 11 2657 7 128 := by decide +kernel
  have b10197 : edgeBlock 11 2657 8 0 := joinBlocks b10195 b10196
  have b10198 : passed 12 2657 := fromEdges (by decide +kernel) b10197
  have b10199 : edgeBlock 12 307 0 1 := fromChild (p := 2657) (by decide +kernel) b10198
  have b10200 : edgeBlock 12 307 1 0 := joinBlocks grp317.2.1 b10199
  have b10201 : edgeBlock 12 307 1 2 := by decide +kernel
  have b10202 : edgeBlock 12 307 2 0 := joinBlocks b10200 b10201
  have b10203 : edgeBlock 12 307 2 4 := by decide +kernel
  have b10204 : edgeBlock 12 307 3 0 := joinBlocks b10202 b10203
  have b10205 : edgeBlock 12 307 3 8 := by decide +kernel
  have b10206 : edgeBlock 12 307 4 0 := joinBlocks b10204 b10205
  have b10207 : edgeBlock 12 307 4 16 := by decide +kernel
  exact ⟨b10206, b10207⟩

set_option maxHeartbeats 0 in
private theorem grp319 : seedBlock 1 144 ∧ seedBlock 0 146 ∧ edgeBlock 12 313 3 0 ∧ edgeBlock 12 313 3 8 := by
  have b10208 : edgeBlock 12 307 5 0 := joinBlocks grp318.1 grp318.2
  have b10209 : edgeBlock 12 307 5 32 := by decide +kernel
  have b10210 : edgeBlock 12 307 6 0 := joinBlocks b10208 b10209
  have b10211 : edgeBlock 12 307 6 64 := by decide +kernel
  have b10212 : edgeBlock 12 307 7 0 := joinBlocks b10210 b10211
  have b10213 : edgeBlock 12 307 7 128 := by decide +kernel
  have b10214 : edgeBlock 12 307 8 0 := joinBlocks b10212 b10213
  have b10215 : edgeBlock 12 307 8 256 := by decide +kernel
  have b10216 : edgeBlock 12 307 9 0 := joinBlocks b10214 b10215
  have b10217 : passed 13 307 := fromEdges (by decide +kernel) b10216
  have b10218 : seedBlock 0 144 := seedFromChild b10217
  have b10219 : seedBlock 0 145 := by decide +kernel
  have b10220 : seedBlock 1 144 := joinBlocks b10218 b10219
  have b10221 : edgeBlock 12 311 4 0 := by decide +kernel
  have b10222 : edgeBlock 12 311 4 16 := by decide +kernel
  have b10223 : edgeBlock 12 311 5 0 := joinBlocks b10221 b10222
  have b10224 : edgeBlock 12 311 5 32 := by decide +kernel
  have b10225 : edgeBlock 12 311 6 0 := joinBlocks b10223 b10224
  have b10226 : edgeBlock 12 311 6 64 := by decide +kernel
  have b10227 : edgeBlock 12 311 7 0 := joinBlocks b10225 b10226
  have b10228 : edgeBlock 12 311 7 128 := by decide +kernel
  have b10229 : edgeBlock 12 311 8 0 := joinBlocks b10227 b10228
  have b10230 : edgeBlock 12 311 8 256 := by decide +kernel
  have b10231 : edgeBlock 12 311 9 0 := joinBlocks b10229 b10230
  have b10232 : passed 13 311 := fromEdges (by decide +kernel) b10231
  have b10233 : seedBlock 0 146 := seedFromChild b10232
  have b10234 : edgeBlock 12 313 2 0 := by decide +kernel
  have b10235 : edgeBlock 12 313 1 4 := by decide +kernel
  have b10236 : edgeBlock 12 313 1 6 := by decide +kernel
  have b10237 : edgeBlock 12 313 2 4 := joinBlocks b10235 b10236
  have b10238 : edgeBlock 12 313 3 0 := joinBlocks b10234 b10237
  have b10239 : edgeBlock 12 313 3 8 := by decide +kernel
  exact ⟨b10220, b10233, b10238, b10239⟩

set_option maxHeartbeats 0 in
private theorem grp320 : seedBlock 2 144 ∧ seedBlock 0 148 ∧ edgeBlock 12 317 3 0 ∧ edgeBlock 12 317 3 8 := by
  have b10240 : edgeBlock 12 313 4 0 := joinBlocks grp319.2.2.1 grp319.2.2.2
  have b10241 : edgeBlock 12 313 4 16 := by decide +kernel
  have b10242 : edgeBlock 12 313 5 0 := joinBlocks b10240 b10241
  have b10243 : edgeBlock 12 313 5 32 := by decide +kernel
  have b10244 : edgeBlock 12 313 6 0 := joinBlocks b10242 b10243
  have b10245 : edgeBlock 12 313 6 64 := by decide +kernel
  have b10246 : edgeBlock 12 313 7 0 := joinBlocks b10244 b10245
  have b10247 : edgeBlock 12 313 7 128 := by decide +kernel
  have b10248 : edgeBlock 12 313 8 0 := joinBlocks b10246 b10247
  have b10249 : edgeBlock 12 313 8 256 := by decide +kernel
  have b10250 : edgeBlock 12 313 9 0 := joinBlocks b10248 b10249
  have b10251 : passed 13 313 := fromEdges (by decide +kernel) b10250
  have b10252 : seedBlock 0 147 := seedFromChild b10251
  have b10253 : seedBlock 1 146 := joinBlocks grp319.2.1 b10252
  have b10254 : seedBlock 2 144 := joinBlocks grp319.1 b10253
  have b10255 : seedBlock 0 148 := by decide +kernel
  have b10256 : edgeBlock 11 1123 6 0 := by decide +kernel
  have b10257 : edgeBlock 11 1123 6 64 := by decide +kernel
  have b10258 : edgeBlock 11 1123 7 0 := joinBlocks b10256 b10257
  have b10259 : edgeBlock 11 1123 7 128 := by decide +kernel
  have b10260 : edgeBlock 11 1123 8 0 := joinBlocks b10258 b10259
  have b10261 : edgeBlock 11 1123 8 256 := by decide +kernel
  have b10262 : edgeBlock 11 1123 9 0 := joinBlocks b10260 b10261
  have b10263 : passed 12 1123 := fromEdges (by decide +kernel) b10262
  have b10264 : edgeBlock 12 317 0 0 := fromChild (p := 1123) (by decide +kernel) b10263
  have b10265 : edgeBlock 12 317 0 1 := by decide +kernel
  have b10266 : edgeBlock 12 317 1 0 := joinBlocks b10264 b10265
  have b10267 : edgeBlock 12 317 1 2 := by decide +kernel
  have b10268 : edgeBlock 12 317 2 0 := joinBlocks b10266 b10267
  have b10269 : edgeBlock 12 317 2 4 := by decide +kernel
  have b10270 : edgeBlock 12 317 3 0 := joinBlocks b10268 b10269
  have b10271 : edgeBlock 12 317 3 8 := by decide +kernel
  exact ⟨b10254, b10255, b10270, b10271⟩

set_option maxHeartbeats 0 in
private theorem grp321 : seedBlock 3 144 ∧ seedBlock 2 152 ∧ edgeBlock 12 331 7 0 ∧ edgeBlock 12 331 7 128 := by
  have b10272 : edgeBlock 12 317 4 0 := joinBlocks grp320.2.2.1 grp320.2.2.2
  have b10273 : edgeBlock 12 317 4 16 := by decide +kernel
  have b10274 : edgeBlock 12 317 5 0 := joinBlocks b10272 b10273
  have b10275 : edgeBlock 12 317 5 32 := by decide +kernel
  have b10276 : edgeBlock 12 317 6 0 := joinBlocks b10274 b10275
  have b10277 : edgeBlock 12 317 6 64 := by decide +kernel
  have b10278 : edgeBlock 12 317 7 0 := joinBlocks b10276 b10277
  have b10279 : edgeBlock 12 317 7 128 := by decide +kernel
  have b10280 : edgeBlock 12 317 8 0 := joinBlocks b10278 b10279
  have b10281 : edgeBlock 12 317 8 256 := by decide +kernel
  have b10282 : edgeBlock 12 317 9 0 := joinBlocks b10280 b10281
  have b10283 : passed 13 317 := fromEdges (by decide +kernel) b10282
  have b10284 : seedBlock 0 149 := seedFromChild b10283
  have b10285 : seedBlock 1 148 := joinBlocks grp320.2.1 b10284
  have b10286 : seedBlock 1 150 := by decide +kernel
  have b10287 : seedBlock 2 148 := joinBlocks b10285 b10286
  have b10288 : seedBlock 3 144 := joinBlocks grp320.1 b10287
  have b10289 : seedBlock 2 152 := by decide +kernel
  have b10290 : edgeBlock 12 331 1 0 := by decide +kernel
  have b10291 : edgeBlock 12 331 1 2 := by decide +kernel
  have b10292 : edgeBlock 12 331 2 0 := joinBlocks b10290 b10291
  have b10293 : edgeBlock 12 331 2 4 := by decide +kernel
  have b10294 : edgeBlock 12 331 3 0 := joinBlocks b10292 b10293
  have b10295 : edgeBlock 12 331 3 8 := by decide +kernel
  have b10296 : edgeBlock 12 331 4 0 := joinBlocks b10294 b10295
  have b10297 : edgeBlock 12 331 4 16 := by decide +kernel
  have b10298 : edgeBlock 12 331 5 0 := joinBlocks b10296 b10297
  have b10299 : edgeBlock 12 331 5 32 := by decide +kernel
  have b10300 : edgeBlock 12 331 6 0 := joinBlocks b10298 b10299
  have b10301 : edgeBlock 12 331 6 64 := by decide +kernel
  have b10302 : edgeBlock 12 331 7 0 := joinBlocks b10300 b10301
  have b10303 : edgeBlock 12 331 7 128 := by decide +kernel
  exact ⟨b10288, b10289, b10302, b10303⟩

set_option maxHeartbeats 0 in
private theorem grp322 : seedBlock 5 128 ∧ seedBlock 2 160 ∧ edgeBlock 12 347 0 0 ∧ edgeBlock 11 3049 4 0 ∧ edgeBlock 11 3049 4 16 := by
  have b10304 : edgeBlock 12 331 8 0 := joinBlocks grp321.2.2.1 grp321.2.2.2
  have b10305 : edgeBlock 12 331 8 256 := by decide +kernel
  have b10306 : edgeBlock 12 331 9 0 := joinBlocks b10304 b10305
  have b10307 : passed 13 331 := fromEdges (by decide +kernel) b10306
  have b10308 : seedBlock 0 156 := seedFromChild b10307
  have b10309 : seedBlock 0 157 := by decide +kernel
  have b10310 : seedBlock 1 156 := joinBlocks b10308 b10309
  have b10311 : seedBlock 0 158 := by decide +kernel
  have b10312 : edgeBlock 12 337 5 0 := by decide +kernel
  have b10313 : edgeBlock 12 337 5 32 := by decide +kernel
  have b10314 : edgeBlock 12 337 6 0 := joinBlocks b10312 b10313
  have b10315 : edgeBlock 12 337 6 64 := by decide +kernel
  have b10316 : edgeBlock 12 337 7 0 := joinBlocks b10314 b10315
  have b10317 : edgeBlock 12 337 7 128 := by decide +kernel
  have b10318 : edgeBlock 12 337 8 0 := joinBlocks b10316 b10317
  have b10319 : edgeBlock 12 337 8 256 := by decide +kernel
  have b10320 : edgeBlock 12 337 9 0 := joinBlocks b10318 b10319
  have b10321 : passed 13 337 := fromEdges (by decide +kernel) b10320
  have b10322 : seedBlock 0 159 := seedFromChild b10321
  have b10323 : seedBlock 1 158 := joinBlocks b10311 b10322
  have b10324 : seedBlock 2 156 := joinBlocks b10310 b10323
  have b10325 : seedBlock 3 152 := joinBlocks grp321.2.1 b10324
  have b10326 : seedBlock 4 144 := joinBlocks grp321.1 b10325
  have b10327 : seedBlock 5 128 := joinBlocks grp317.1 b10326
  have b10328 : seedBlock 2 160 := by decide +kernel
  have b10329 : edgeBlock 12 347 0 0 := by decide +kernel
  have b10330 : edgeBlock 11 3049 2 0 := by decide +kernel
  have b10331 : edgeBlock 11 3049 2 4 := by decide +kernel
  have b10332 : edgeBlock 11 3049 3 0 := joinBlocks b10330 b10331
  have b10333 : edgeBlock 11 3049 3 8 := by decide +kernel
  have b10334 : edgeBlock 11 3049 4 0 := joinBlocks b10332 b10333
  have b10335 : edgeBlock 11 3049 4 16 := by decide +kernel
  exact ⟨b10327, b10328, b10329, b10334, b10335⟩

set_option maxHeartbeats 0 in
private theorem grp323 : edgeBlock 12 347 8 0 := by
  have b10336 : edgeBlock 11 3049 5 0 := joinBlocks grp322.2.2.2.1 grp322.2.2.2.2
  have b10337 : edgeBlock 11 3049 5 32 := by decide +kernel
  have b10338 : edgeBlock 11 3049 6 0 := joinBlocks b10336 b10337
  have b10339 : edgeBlock 11 3049 6 64 := by decide +kernel
  have b10340 : edgeBlock 11 3049 7 0 := joinBlocks b10338 b10339
  have b10341 : edgeBlock 11 3049 7 128 := by decide +kernel
  have b10342 : edgeBlock 11 3049 8 0 := joinBlocks b10340 b10341
  have b10343 : passed 12 3049 := fromEdges (by decide +kernel) b10342
  have b10344 : edgeBlock 12 347 0 1 := fromChild (p := 3049) (by decide +kernel) b10343
  have b10345 : edgeBlock 12 347 1 0 := joinBlocks grp322.2.2.1 b10344
  have b10346 : edgeBlock 12 347 0 2 := by decide +kernel
  have b10347 : edgeBlock 11 2423 6 0 := by decide +kernel
  have b10348 : edgeBlock 11 2423 6 64 := by decide +kernel
  have b10349 : edgeBlock 11 2423 7 0 := joinBlocks b10347 b10348
  have b10350 : edgeBlock 11 2423 7 128 := by decide +kernel
  have b10351 : edgeBlock 11 2423 8 0 := joinBlocks b10349 b10350
  have b10352 : passed 12 2423 := fromEdges (by decide +kernel) b10351
  have b10353 : edgeBlock 12 347 0 3 := fromChild (p := 2423) (by decide +kernel) b10352
  have b10354 : edgeBlock 12 347 1 2 := joinBlocks b10346 b10353
  have b10355 : edgeBlock 12 347 2 0 := joinBlocks b10345 b10354
  have b10356 : edgeBlock 12 347 2 4 := by decide +kernel
  have b10357 : edgeBlock 12 347 3 0 := joinBlocks b10355 b10356
  have b10358 : edgeBlock 12 347 3 8 := by decide +kernel
  have b10359 : edgeBlock 12 347 4 0 := joinBlocks b10357 b10358
  have b10360 : edgeBlock 12 347 4 16 := by decide +kernel
  have b10361 : edgeBlock 12 347 5 0 := joinBlocks b10359 b10360
  have b10362 : edgeBlock 12 347 5 32 := by decide +kernel
  have b10363 : edgeBlock 12 347 6 0 := joinBlocks b10361 b10362
  have b10364 : edgeBlock 12 347 6 64 := by decide +kernel
  have b10365 : edgeBlock 12 347 7 0 := joinBlocks b10363 b10364
  have b10366 : edgeBlock 12 347 7 128 := by decide +kernel
  have b10367 : edgeBlock 12 347 8 0 := joinBlocks b10365 b10366
  exact b10367

set_option maxHeartbeats 0 in
private theorem grp324 : seedBlock 1 164 ∧ seedBlock 0 166 ∧ seedBlock 0 167 := by
  have b10368 : edgeBlock 12 347 8 256 := by decide +kernel
  have b10369 : edgeBlock 12 347 9 0 := joinBlocks grp323 b10368
  have b10370 : passed 13 347 := fromEdges (by decide +kernel) b10369
  have b10371 : seedBlock 0 164 := seedFromChild b10370
  have b10372 : edgeBlock 12 349 7 0 := by decide +kernel
  have b10373 : edgeBlock 12 349 7 128 := by decide +kernel
  have b10374 : edgeBlock 12 349 8 0 := joinBlocks b10372 b10373
  have b10375 : edgeBlock 12 349 8 256 := by decide +kernel
  have b10376 : edgeBlock 12 349 9 0 := joinBlocks b10374 b10375
  have b10377 : passed 13 349 := fromEdges (by decide +kernel) b10376
  have b10378 : seedBlock 0 165 := seedFromChild b10377
  have b10379 : seedBlock 1 164 := joinBlocks b10371 b10378
  have b10380 : seedBlock 0 166 := by decide +kernel
  have b10381 : edgeBlock 12 353 1 0 := by decide +kernel
  have b10382 : edgeBlock 12 353 1 2 := by decide +kernel
  have b10383 : edgeBlock 12 353 2 0 := joinBlocks b10381 b10382
  have b10384 : edgeBlock 12 353 2 4 := by decide +kernel
  have b10385 : edgeBlock 12 353 3 0 := joinBlocks b10383 b10384
  have b10386 : edgeBlock 12 353 3 8 := by decide +kernel
  have b10387 : edgeBlock 12 353 4 0 := joinBlocks b10385 b10386
  have b10388 : edgeBlock 12 353 4 16 := by decide +kernel
  have b10389 : edgeBlock 12 353 5 0 := joinBlocks b10387 b10388
  have b10390 : edgeBlock 12 353 5 32 := by decide +kernel
  have b10391 : edgeBlock 12 353 6 0 := joinBlocks b10389 b10390
  have b10392 : edgeBlock 12 353 6 64 := by decide +kernel
  have b10393 : edgeBlock 12 353 7 0 := joinBlocks b10391 b10392
  have b10394 : edgeBlock 12 353 7 128 := by decide +kernel
  have b10395 : edgeBlock 12 353 8 0 := joinBlocks b10393 b10394
  have b10396 : edgeBlock 12 353 8 256 := by decide +kernel
  have b10397 : edgeBlock 12 353 9 0 := joinBlocks b10395 b10396
  have b10398 : passed 13 353 := fromEdges (by decide +kernel) b10397
  have b10399 : seedBlock 0 167 := seedFromChild b10398
  exact ⟨b10379, b10380, b10399⟩

set_option maxHeartbeats 0 in
private theorem grp325 : seedBlock 3 160 ∧ seedBlock 1 168 ∧ edgeBlock 12 359 4 0 ∧ edgeBlock 12 359 4 16 := by
  have b10400 : seedBlock 1 166 := joinBlocks grp324.2.1 grp324.2.2
  have b10401 : seedBlock 2 164 := joinBlocks grp324.1 b10400
  have b10402 : seedBlock 3 160 := joinBlocks grp322.2.1 b10401
  have b10403 : seedBlock 1 168 := by decide +kernel
  have b10404 : edgeBlock 11 1543 1 0 := by decide +kernel
  have b10405 : edgeBlock 11 1543 1 2 := by decide +kernel
  have b10406 : edgeBlock 11 1543 2 0 := joinBlocks b10404 b10405
  have b10407 : edgeBlock 11 1543 2 4 := by decide +kernel
  have b10408 : edgeBlock 11 1543 3 0 := joinBlocks b10406 b10407
  have b10409 : edgeBlock 11 1543 3 8 := by decide +kernel
  have b10410 : edgeBlock 11 1543 4 0 := joinBlocks b10408 b10409
  have b10411 : edgeBlock 11 1543 4 16 := by decide +kernel
  have b10412 : edgeBlock 11 1543 5 0 := joinBlocks b10410 b10411
  have b10413 : edgeBlock 11 1543 5 32 := by decide +kernel
  have b10414 : edgeBlock 11 1543 6 0 := joinBlocks b10412 b10413
  have b10415 : edgeBlock 11 1543 6 64 := by decide +kernel
  have b10416 : edgeBlock 11 1543 7 0 := joinBlocks b10414 b10415
  have b10417 : edgeBlock 11 1543 7 128 := by decide +kernel
  have b10418 : edgeBlock 11 1543 8 0 := joinBlocks b10416 b10417
  have b10419 : edgeBlock 11 1543 8 256 := by decide +kernel
  have b10420 : edgeBlock 11 1543 9 0 := joinBlocks b10418 b10419
  have b10421 : passed 12 1543 := fromEdges (by decide +kernel) b10420
  have b10422 : edgeBlock 12 359 0 0 := fromChild (p := 1543) (by decide +kernel) b10421
  have b10423 : edgeBlock 12 359 0 1 := by decide +kernel
  have b10424 : edgeBlock 12 359 1 0 := joinBlocks b10422 b10423
  have b10425 : edgeBlock 12 359 1 2 := by decide +kernel
  have b10426 : edgeBlock 12 359 2 0 := joinBlocks b10424 b10425
  have b10427 : edgeBlock 12 359 2 4 := by decide +kernel
  have b10428 : edgeBlock 12 359 3 0 := joinBlocks b10426 b10427
  have b10429 : edgeBlock 12 359 3 8 := by decide +kernel
  have b10430 : edgeBlock 12 359 4 0 := joinBlocks b10428 b10429
  have b10431 : edgeBlock 12 359 4 16 := by decide +kernel
  exact ⟨b10402, b10403, b10430, b10431⟩

set_option maxHeartbeats 0 in
private theorem grp326 : seedBlock 3 168 := by
  have b10432 : edgeBlock 12 359 5 0 := joinBlocks grp325.2.2.1 grp325.2.2.2
  have b10433 : edgeBlock 12 359 5 32 := by decide +kernel
  have b10434 : edgeBlock 12 359 6 0 := joinBlocks b10432 b10433
  have b10435 : edgeBlock 12 359 6 64 := by decide +kernel
  have b10436 : edgeBlock 12 359 7 0 := joinBlocks b10434 b10435
  have b10437 : edgeBlock 12 359 7 128 := by decide +kernel
  have b10438 : edgeBlock 12 359 8 0 := joinBlocks b10436 b10437
  have b10439 : edgeBlock 12 359 8 256 := by decide +kernel
  have b10440 : edgeBlock 12 359 9 0 := joinBlocks b10438 b10439
  have b10441 : passed 13 359 := fromEdges (by decide +kernel) b10440
  have b10442 : seedBlock 0 170 := seedFromChild b10441
  have b10443 : seedBlock 0 171 := by decide +kernel
  have b10444 : seedBlock 1 170 := joinBlocks b10442 b10443
  have b10445 : seedBlock 2 168 := joinBlocks grp325.2.1 b10444
  have b10446 : seedBlock 1 172 := by decide +kernel
  have b10447 : edgeBlock 12 367 4 0 := by decide +kernel
  have b10448 : edgeBlock 12 367 4 16 := by decide +kernel
  have b10449 : edgeBlock 12 367 5 0 := joinBlocks b10447 b10448
  have b10450 : edgeBlock 12 367 5 32 := by decide +kernel
  have b10451 : edgeBlock 12 367 6 0 := joinBlocks b10449 b10450
  have b10452 : edgeBlock 12 367 6 64 := by decide +kernel
  have b10453 : edgeBlock 12 367 7 0 := joinBlocks b10451 b10452
  have b10454 : edgeBlock 12 367 7 128 := by decide +kernel
  have b10455 : edgeBlock 12 367 8 0 := joinBlocks b10453 b10454
  have b10456 : edgeBlock 12 367 8 256 := by decide +kernel
  have b10457 : edgeBlock 12 367 9 0 := joinBlocks b10455 b10456
  have b10458 : passed 13 367 := fromEdges (by decide +kernel) b10457
  have b10459 : seedBlock 0 174 := seedFromChild b10458
  have b10460 : seedBlock 0 175 := by decide +kernel
  have b10461 : seedBlock 1 174 := joinBlocks b10459 b10460
  have b10462 : seedBlock 2 172 := joinBlocks b10446 b10461
  have b10463 : seedBlock 3 168 := joinBlocks b10445 b10462
  exact b10463

set_option maxHeartbeats 0 in
private theorem grp327 : seedBlock 4 160 ∧ seedBlock 2 176 ∧ edgeBlock 12 379 3 0 ∧ edgeBlock 12 379 3 8 := by
  have b10464 : seedBlock 4 160 := joinBlocks grp325.1 grp326
  have b10465 : seedBlock 0 176 := by decide +kernel
  have b10466 : edgeBlock 12 373 7 0 := by decide +kernel
  have b10467 : edgeBlock 12 373 7 128 := by decide +kernel
  have b10468 : edgeBlock 12 373 8 0 := joinBlocks b10466 b10467
  have b10469 : edgeBlock 12 373 8 256 := by decide +kernel
  have b10470 : edgeBlock 12 373 9 0 := joinBlocks b10468 b10469
  have b10471 : passed 13 373 := fromEdges (by decide +kernel) b10470
  have b10472 : seedBlock 0 177 := seedFromChild b10471
  have b10473 : seedBlock 1 176 := joinBlocks b10465 b10472
  have b10474 : seedBlock 1 178 := by decide +kernel
  have b10475 : seedBlock 2 176 := joinBlocks b10473 b10474
  have b10476 : edgeBlock 11 1847 6 0 := by decide +kernel
  have b10477 : edgeBlock 11 1847 6 64 := by decide +kernel
  have b10478 : edgeBlock 11 1847 7 0 := joinBlocks b10476 b10477
  have b10479 : edgeBlock 11 1847 7 128 := by decide +kernel
  have b10480 : edgeBlock 11 1847 8 0 := joinBlocks b10478 b10479
  have b10481 : edgeBlock 11 1847 8 256 := by decide +kernel
  have b10482 : edgeBlock 11 1847 9 0 := joinBlocks b10480 b10481
  have b10483 : passed 12 1847 := fromEdges (by decide +kernel) b10482
  have b10484 : edgeBlock 12 379 0 0 := fromChild (p := 1847) (by decide +kernel) b10483
  have b10485 : edgeBlock 12 379 0 1 := by decide +kernel
  have b10486 : edgeBlock 12 379 1 0 := joinBlocks b10484 b10485
  have b10487 : edgeBlock 12 379 1 2 := by decide +kernel
  have b10488 : edgeBlock 12 379 2 0 := joinBlocks b10486 b10487
  have b10489 : edgeBlock 12 379 1 4 := by decide +kernel
  have b10490 : edgeBlock 12 379 0 6 := by decide +kernel
  have b10491 : edgeBlock 12 379 0 7 := by decide +kernel
  have b10492 : edgeBlock 12 379 1 6 := joinBlocks b10490 b10491
  have b10493 : edgeBlock 12 379 2 4 := joinBlocks b10489 b10492
  have b10494 : edgeBlock 12 379 3 0 := joinBlocks b10488 b10493
  have b10495 : edgeBlock 12 379 3 8 := by decide +kernel
  exact ⟨b10464, b10475, b10494, b10495⟩

set_option maxHeartbeats 0 in
private theorem grp328 : seedBlock 1 180 ∧ edgeBlock 11 1783 8 0 := by
  have b10496 : edgeBlock 12 379 4 0 := joinBlocks grp327.2.2.1 grp327.2.2.2
  have b10497 : edgeBlock 12 379 4 16 := by decide +kernel
  have b10498 : edgeBlock 12 379 5 0 := joinBlocks b10496 b10497
  have b10499 : edgeBlock 12 379 5 32 := by decide +kernel
  have b10500 : edgeBlock 12 379 6 0 := joinBlocks b10498 b10499
  have b10501 : edgeBlock 12 379 6 64 := by decide +kernel
  have b10502 : edgeBlock 12 379 7 0 := joinBlocks b10500 b10501
  have b10503 : edgeBlock 12 379 7 128 := by decide +kernel
  have b10504 : edgeBlock 12 379 8 0 := joinBlocks b10502 b10503
  have b10505 : edgeBlock 12 379 8 256 := by decide +kernel
  have b10506 : edgeBlock 12 379 9 0 := joinBlocks b10504 b10505
  have b10507 : passed 13 379 := fromEdges (by decide +kernel) b10506
  have b10508 : seedBlock 0 180 := seedFromChild b10507
  have b10509 : seedBlock 0 181 := by decide +kernel
  have b10510 : seedBlock 1 180 := joinBlocks b10508 b10509
  have b10511 : edgeBlock 11 1783 0 0 := by decide +kernel
  have b10512 : edgeBlock 11 1783 0 1 := by decide +kernel
  have b10513 : edgeBlock 11 1783 1 0 := joinBlocks b10511 b10512
  have b10514 : edgeBlock 11 1783 1 2 := by decide +kernel
  have b10515 : edgeBlock 11 1783 2 0 := joinBlocks b10513 b10514
  have b10516 : edgeBlock 11 1783 2 4 := by decide +kernel
  have b10517 : edgeBlock 11 1783 3 0 := joinBlocks b10515 b10516
  have b10518 : edgeBlock 11 1783 3 8 := by decide +kernel
  have b10519 : edgeBlock 11 1783 4 0 := joinBlocks b10517 b10518
  have b10520 : edgeBlock 11 1783 4 16 := by decide +kernel
  have b10521 : edgeBlock 11 1783 5 0 := joinBlocks b10519 b10520
  have b10522 : edgeBlock 11 1783 5 32 := by decide +kernel
  have b10523 : edgeBlock 11 1783 6 0 := joinBlocks b10521 b10522
  have b10524 : edgeBlock 11 1783 6 64 := by decide +kernel
  have b10525 : edgeBlock 11 1783 7 0 := joinBlocks b10523 b10524
  have b10526 : edgeBlock 11 1783 7 128 := by decide +kernel
  have b10527 : edgeBlock 11 1783 8 0 := joinBlocks b10525 b10526
  exact ⟨b10510, b10527⟩

set_option maxHeartbeats 0 in
private theorem grp329 : seedBlock 3 176 ∧ seedBlock 0 184 ∧ edgeBlock 10 6659 6 0 := by
  have b10528 : edgeBlock 11 1783 8 256 := by decide +kernel
  have b10529 : edgeBlock 11 1783 9 0 := joinBlocks grp328.2 b10528
  have b10530 : passed 12 1783 := fromEdges (by decide +kernel) b10529
  have b10531 : edgeBlock 12 383 0 0 := fromChild (p := 1783) (by decide +kernel) b10530
  have b10532 : edgeBlock 12 383 0 1 := by decide +kernel
  have b10533 : edgeBlock 12 383 1 0 := joinBlocks b10531 b10532
  have b10534 : edgeBlock 12 383 1 2 := by decide +kernel
  have b10535 : edgeBlock 12 383 2 0 := joinBlocks b10533 b10534
  have b10536 : edgeBlock 12 383 2 4 := by decide +kernel
  have b10537 : edgeBlock 12 383 3 0 := joinBlocks b10535 b10536
  have b10538 : edgeBlock 12 383 3 8 := by decide +kernel
  have b10539 : edgeBlock 12 383 4 0 := joinBlocks b10537 b10538
  have b10540 : edgeBlock 12 383 4 16 := by decide +kernel
  have b10541 : edgeBlock 12 383 5 0 := joinBlocks b10539 b10540
  have b10542 : edgeBlock 12 383 5 32 := by decide +kernel
  have b10543 : edgeBlock 12 383 6 0 := joinBlocks b10541 b10542
  have b10544 : edgeBlock 12 383 6 64 := by decide +kernel
  have b10545 : edgeBlock 12 383 7 0 := joinBlocks b10543 b10544
  have b10546 : edgeBlock 12 383 7 128 := by decide +kernel
  have b10547 : edgeBlock 12 383 8 0 := joinBlocks b10545 b10546
  have b10548 : edgeBlock 12 383 8 256 := by decide +kernel
  have b10549 : edgeBlock 12 383 9 0 := joinBlocks b10547 b10548
  have b10550 : passed 13 383 := fromEdges (by decide +kernel) b10549
  have b10551 : seedBlock 0 182 := seedFromChild b10550
  have b10552 : seedBlock 0 183 := by decide +kernel
  have b10553 : seedBlock 1 182 := joinBlocks b10551 b10552
  have b10554 : seedBlock 2 180 := joinBlocks grp328.1 b10553
  have b10555 : seedBlock 3 176 := joinBlocks grp327.2.1 b10554
  have b10556 : seedBlock 0 184 := by decide +kernel
  have b10557 : edgeBlock 10 6659 5 0 := by decide +kernel
  have b10558 : edgeBlock 10 6659 5 32 := by decide +kernel
  have b10559 : edgeBlock 10 6659 6 0 := joinBlocks b10557 b10558
  exact ⟨b10555, b10556, b10559⟩

set_option maxHeartbeats 0 in
private theorem grp330 : edgeBlock 12 389 2 0 := by
  have b10560 : edgeBlock 10 6659 6 64 := by decide +kernel
  have b10561 : edgeBlock 10 6659 7 0 := joinBlocks grp329.2.2 b10560
  have b10562 : edgeBlock 10 6659 7 128 := by decide +kernel
  have b10563 : edgeBlock 10 6659 8 0 := joinBlocks b10561 b10562
  have b10564 : edgeBlock 10 6659 8 256 := by decide +kernel
  have b10565 : edgeBlock 10 6659 9 0 := joinBlocks b10563 b10564
  have b10566 : passed 11 6659 := fromEdges (by decide +kernel) b10565
  have b10567 : edgeBlock 11 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b10566
  have b10568 : edgeBlock 11 1231 0 1 := by decide +kernel
  have b10569 : edgeBlock 11 1231 1 0 := joinBlocks b10567 b10568
  have b10570 : edgeBlock 11 1231 1 2 := by decide +kernel
  have b10571 : edgeBlock 11 1231 2 0 := joinBlocks b10569 b10570
  have b10572 : edgeBlock 11 1231 2 4 := by decide +kernel
  have b10573 : edgeBlock 11 1231 3 0 := joinBlocks b10571 b10572
  have b10574 : edgeBlock 11 1231 3 8 := by decide +kernel
  have b10575 : edgeBlock 11 1231 4 0 := joinBlocks b10573 b10574
  have b10576 : edgeBlock 11 1231 4 16 := by decide +kernel
  have b10577 : edgeBlock 11 1231 5 0 := joinBlocks b10575 b10576
  have b10578 : edgeBlock 11 1231 5 32 := by decide +kernel
  have b10579 : edgeBlock 11 1231 6 0 := joinBlocks b10577 b10578
  have b10580 : edgeBlock 11 1231 6 64 := by decide +kernel
  have b10581 : edgeBlock 11 1231 7 0 := joinBlocks b10579 b10580
  have b10582 : edgeBlock 11 1231 7 128 := by decide +kernel
  have b10583 : edgeBlock 11 1231 8 0 := joinBlocks b10581 b10582
  have b10584 : edgeBlock 11 1231 8 256 := by decide +kernel
  have b10585 : edgeBlock 11 1231 9 0 := joinBlocks b10583 b10584
  have b10586 : passed 12 1231 := fromEdges (by decide +kernel) b10585
  have b10587 : edgeBlock 12 389 0 0 := fromChild (p := 1231) (by decide +kernel) b10586
  have b10588 : edgeBlock 12 389 0 1 := by decide +kernel
  have b10589 : edgeBlock 12 389 1 0 := joinBlocks b10587 b10588
  have b10590 : edgeBlock 12 389 1 2 := by decide +kernel
  have b10591 : edgeBlock 12 389 2 0 := joinBlocks b10589 b10590
  exact b10591

set_option maxHeartbeats 0 in
private theorem grp331 : seedBlock 2 184 ∧ seedBlock 1 188 ∧ seedBlock 0 190 ∧ edgeBlock 12 401 8 0 := by
  have b10592 : edgeBlock 12 389 2 4 := by decide +kernel
  have b10593 : edgeBlock 12 389 3 0 := joinBlocks grp330 b10592
  have b10594 : edgeBlock 12 389 3 8 := by decide +kernel
  have b10595 : edgeBlock 12 389 4 0 := joinBlocks b10593 b10594
  have b10596 : edgeBlock 12 389 4 16 := by decide +kernel
  have b10597 : edgeBlock 12 389 5 0 := joinBlocks b10595 b10596
  have b10598 : edgeBlock 12 389 5 32 := by decide +kernel
  have b10599 : edgeBlock 12 389 6 0 := joinBlocks b10597 b10598
  have b10600 : edgeBlock 12 389 6 64 := by decide +kernel
  have b10601 : edgeBlock 12 389 7 0 := joinBlocks b10599 b10600
  have b10602 : edgeBlock 12 389 7 128 := by decide +kernel
  have b10603 : edgeBlock 12 389 8 0 := joinBlocks b10601 b10602
  have b10604 : edgeBlock 12 389 8 256 := by decide +kernel
  have b10605 : edgeBlock 12 389 9 0 := joinBlocks b10603 b10604
  have b10606 : passed 13 389 := fromEdges (by decide +kernel) b10605
  have b10607 : seedBlock 0 185 := seedFromChild b10606
  have b10608 : seedBlock 1 184 := joinBlocks grp329.2.1 b10607
  have b10609 : seedBlock 1 186 := by decide +kernel
  have b10610 : seedBlock 2 184 := joinBlocks b10608 b10609
  have b10611 : seedBlock 0 188 := by decide +kernel
  have b10612 : edgeBlock 12 397 7 0 := by decide +kernel
  have b10613 : edgeBlock 12 397 7 128 := by decide +kernel
  have b10614 : edgeBlock 12 397 8 0 := joinBlocks b10612 b10613
  have b10615 : edgeBlock 12 397 8 256 := by decide +kernel
  have b10616 : edgeBlock 12 397 9 0 := joinBlocks b10614 b10615
  have b10617 : passed 13 397 := fromEdges (by decide +kernel) b10616
  have b10618 : seedBlock 0 189 := seedFromChild b10617
  have b10619 : seedBlock 1 188 := joinBlocks b10611 b10618
  have b10620 : seedBlock 0 190 := by decide +kernel
  have b10621 : edgeBlock 12 401 7 0 := by decide +kernel
  have b10622 : edgeBlock 12 401 7 128 := by decide +kernel
  have b10623 : edgeBlock 12 401 8 0 := joinBlocks b10621 b10622
  exact ⟨b10610, b10619, b10620, b10623⟩

set_option maxHeartbeats 0 in
private theorem grp332 : seedBlock 6 128 ∧ seedBlock 3 192 ∧ edgeBlock 12 419 0 0 ∧ edgeBlock 10 8539 7 0 ∧ edgeBlock 10 8539 7 128 := by
  have b10624 : edgeBlock 12 401 8 256 := by decide +kernel
  have b10625 : edgeBlock 12 401 9 0 := joinBlocks grp331.2.2.2 b10624
  have b10626 : passed 13 401 := fromEdges (by decide +kernel) b10625
  have b10627 : seedBlock 0 191 := seedFromChild b10626
  have b10628 : seedBlock 1 190 := joinBlocks grp331.2.2.1 b10627
  have b10629 : seedBlock 2 188 := joinBlocks grp331.2.1 b10628
  have b10630 : seedBlock 3 184 := joinBlocks grp331.1 b10629
  have b10631 : seedBlock 4 176 := joinBlocks grp329.1 b10630
  have b10632 : seedBlock 5 160 := joinBlocks grp327.1 b10631
  have b10633 : seedBlock 6 128 := joinBlocks grp322.1 b10632
  have b10634 : seedBlock 1 192 := by decide +kernel
  have b10635 : seedBlock 0 194 := by decide +kernel
  have b10636 : edgeBlock 12 409 4 0 := by decide +kernel
  have b10637 : edgeBlock 12 409 4 16 := by decide +kernel
  have b10638 : edgeBlock 12 409 5 0 := joinBlocks b10636 b10637
  have b10639 : edgeBlock 12 409 5 32 := by decide +kernel
  have b10640 : edgeBlock 12 409 6 0 := joinBlocks b10638 b10639
  have b10641 : edgeBlock 12 409 6 64 := by decide +kernel
  have b10642 : edgeBlock 12 409 7 0 := joinBlocks b10640 b10641
  have b10643 : edgeBlock 12 409 7 128 := by decide +kernel
  have b10644 : edgeBlock 12 409 8 0 := joinBlocks b10642 b10643
  have b10645 : edgeBlock 12 409 8 256 := by decide +kernel
  have b10646 : edgeBlock 12 409 9 0 := joinBlocks b10644 b10645
  have b10647 : passed 13 409 := fromEdges (by decide +kernel) b10646
  have b10648 : seedBlock 0 195 := seedFromChild b10647
  have b10649 : seedBlock 1 194 := joinBlocks b10635 b10648
  have b10650 : seedBlock 2 192 := joinBlocks b10634 b10649
  have b10651 : seedBlock 2 196 := by decide +kernel
  have b10652 : seedBlock 3 192 := joinBlocks b10650 b10651
  have b10653 : edgeBlock 12 419 0 0 := by decide +kernel
  have b10654 : edgeBlock 10 8539 7 0 := by decide +kernel
  have b10655 : edgeBlock 10 8539 7 128 := by decide +kernel
  exact ⟨b10633, b10652, b10653, b10654, b10655⟩

set_option maxHeartbeats 0 in
private theorem grp333 : edgeBlock 12 419 6 0 := by
  have b10656 : edgeBlock 10 8539 8 0 := joinBlocks grp332.2.2.2.1 grp332.2.2.2.2
  have b10657 : passed 11 8539 := fromEdges (by decide +kernel) b10656
  have b10658 : edgeBlock 11 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b10657
  have b10659 : edgeBlock 11 2797 0 1 := by decide +kernel
  have b10660 : edgeBlock 11 2797 1 0 := joinBlocks b10658 b10659
  have b10661 : edgeBlock 11 2797 1 2 := by decide +kernel
  have b10662 : edgeBlock 11 2797 2 0 := joinBlocks b10660 b10661
  have b10663 : edgeBlock 11 2797 2 4 := by decide +kernel
  have b10664 : edgeBlock 11 2797 3 0 := joinBlocks b10662 b10663
  have b10665 : edgeBlock 11 2797 3 8 := by decide +kernel
  have b10666 : edgeBlock 11 2797 4 0 := joinBlocks b10664 b10665
  have b10667 : edgeBlock 11 2797 4 16 := by decide +kernel
  have b10668 : edgeBlock 11 2797 5 0 := joinBlocks b10666 b10667
  have b10669 : edgeBlock 11 2797 5 32 := by decide +kernel
  have b10670 : edgeBlock 11 2797 6 0 := joinBlocks b10668 b10669
  have b10671 : edgeBlock 11 2797 6 64 := by decide +kernel
  have b10672 : edgeBlock 11 2797 7 0 := joinBlocks b10670 b10671
  have b10673 : edgeBlock 11 2797 7 128 := by decide +kernel
  have b10674 : edgeBlock 11 2797 8 0 := joinBlocks b10672 b10673
  have b10675 : passed 12 2797 := fromEdges (by decide +kernel) b10674
  have b10676 : edgeBlock 12 419 0 1 := fromChild (p := 2797) (by decide +kernel) b10675
  have b10677 : edgeBlock 12 419 1 0 := joinBlocks grp332.2.2.1 b10676
  have b10678 : edgeBlock 12 419 1 2 := by decide +kernel
  have b10679 : edgeBlock 12 419 2 0 := joinBlocks b10677 b10678
  have b10680 : edgeBlock 12 419 2 4 := by decide +kernel
  have b10681 : edgeBlock 12 419 3 0 := joinBlocks b10679 b10680
  have b10682 : edgeBlock 12 419 3 8 := by decide +kernel
  have b10683 : edgeBlock 12 419 4 0 := joinBlocks b10681 b10682
  have b10684 : edgeBlock 12 419 4 16 := by decide +kernel
  have b10685 : edgeBlock 12 419 5 0 := joinBlocks b10683 b10684
  have b10686 : edgeBlock 12 419 5 32 := by decide +kernel
  have b10687 : edgeBlock 12 419 6 0 := joinBlocks b10685 b10686
  exact b10687

set_option maxHeartbeats 0 in
private theorem grp334 : seedBlock 3 200 := by
  have b10688 : edgeBlock 12 419 6 64 := by decide +kernel
  have b10689 : edgeBlock 12 419 7 0 := joinBlocks grp333 b10688
  have b10690 : edgeBlock 12 419 7 128 := by decide +kernel
  have b10691 : edgeBlock 12 419 8 0 := joinBlocks b10689 b10690
  have b10692 : edgeBlock 12 419 8 256 := by decide +kernel
  have b10693 : edgeBlock 12 419 9 0 := joinBlocks b10691 b10692
  have b10694 : passed 13 419 := fromEdges (by decide +kernel) b10693
  have b10695 : seedBlock 0 200 := seedFromChild b10694
  have b10696 : seedBlock 0 201 := by decide +kernel
  have b10697 : seedBlock 1 200 := joinBlocks b10695 b10696
  have b10698 : seedBlock 1 202 := by decide +kernel
  have b10699 : seedBlock 2 200 := joinBlocks b10697 b10698
  have b10700 : seedBlock 1 204 := by decide +kernel
  have b10701 : edgeBlock 12 431 6 0 := by decide +kernel
  have b10702 : edgeBlock 12 431 6 64 := by decide +kernel
  have b10703 : edgeBlock 12 431 7 0 := joinBlocks b10701 b10702
  have b10704 : edgeBlock 12 431 7 128 := by decide +kernel
  have b10705 : edgeBlock 12 431 8 0 := joinBlocks b10703 b10704
  have b10706 : edgeBlock 12 431 8 256 := by decide +kernel
  have b10707 : edgeBlock 12 431 9 0 := joinBlocks b10705 b10706
  have b10708 : passed 13 431 := fromEdges (by decide +kernel) b10707
  have b10709 : seedBlock 0 206 := seedFromChild b10708
  have b10710 : edgeBlock 12 433 7 0 := by decide +kernel
  have b10711 : edgeBlock 12 433 7 128 := by decide +kernel
  have b10712 : edgeBlock 12 433 8 0 := joinBlocks b10710 b10711
  have b10713 : edgeBlock 12 433 8 256 := by decide +kernel
  have b10714 : edgeBlock 12 433 9 0 := joinBlocks b10712 b10713
  have b10715 : passed 13 433 := fromEdges (by decide +kernel) b10714
  have b10716 : seedBlock 0 207 := seedFromChild b10715
  have b10717 : seedBlock 1 206 := joinBlocks b10709 b10716
  have b10718 : seedBlock 2 204 := joinBlocks b10700 b10717
  have b10719 : seedBlock 3 200 := joinBlocks b10699 b10718
  exact b10719

set_option maxHeartbeats 0 in
private theorem grp335 : seedBlock 4 192 ∧ seedBlock 3 208 := by
  have b10720 : seedBlock 4 192 := joinBlocks grp332.2.1 grp334
  have b10721 : seedBlock 2 208 := by decide +kernel
  have b10722 : edgeBlock 12 443 7 0 := by decide +kernel
  have b10723 : edgeBlock 12 443 7 128 := by decide +kernel
  have b10724 : edgeBlock 12 443 8 0 := joinBlocks b10722 b10723
  have b10725 : edgeBlock 12 443 8 256 := by decide +kernel
  have b10726 : edgeBlock 12 443 9 0 := joinBlocks b10724 b10725
  have b10727 : passed 13 443 := fromEdges (by decide +kernel) b10726
  have b10728 : seedBlock 0 212 := seedFromChild b10727
  have b10729 : seedBlock 0 213 := by decide +kernel
  have b10730 : seedBlock 1 212 := joinBlocks b10728 b10729
  have b10731 : seedBlock 0 214 := by decide +kernel
  have b10732 : edgeBlock 12 449 2 0 := by decide +kernel
  have b10733 : edgeBlock 12 449 2 4 := by decide +kernel
  have b10734 : edgeBlock 12 449 3 0 := joinBlocks b10732 b10733
  have b10735 : edgeBlock 12 449 3 8 := by decide +kernel
  have b10736 : edgeBlock 12 449 4 0 := joinBlocks b10734 b10735
  have b10737 : edgeBlock 12 449 4 16 := by decide +kernel
  have b10738 : edgeBlock 12 449 5 0 := joinBlocks b10736 b10737
  have b10739 : edgeBlock 12 449 5 32 := by decide +kernel
  have b10740 : edgeBlock 12 449 6 0 := joinBlocks b10738 b10739
  have b10741 : edgeBlock 12 449 6 64 := by decide +kernel
  have b10742 : edgeBlock 12 449 7 0 := joinBlocks b10740 b10741
  have b10743 : edgeBlock 12 449 7 128 := by decide +kernel
  have b10744 : edgeBlock 12 449 8 0 := joinBlocks b10742 b10743
  have b10745 : edgeBlock 12 449 8 256 := by decide +kernel
  have b10746 : edgeBlock 12 449 9 0 := joinBlocks b10744 b10745
  have b10747 : passed 13 449 := fromEdges (by decide +kernel) b10746
  have b10748 : seedBlock 0 215 := seedFromChild b10747
  have b10749 : seedBlock 1 214 := joinBlocks b10731 b10748
  have b10750 : seedBlock 2 212 := joinBlocks b10730 b10749
  have b10751 : seedBlock 3 208 := joinBlocks b10721 b10750
  exact ⟨b10720, b10751⟩

set_option maxHeartbeats 0 in
private theorem grp336 : seedBlock 5 192 ∧ seedBlock 4 224 ∧ edgeBlock 12 499 7 0 ∧ edgeBlock 12 499 7 128 := by
  have b10752 : seedBlock 2 216 := by decide +kernel
  have b10753 : seedBlock 1 220 := by decide +kernel
  have b10754 : seedBlock 1 222 := by decide +kernel
  have b10755 : seedBlock 2 220 := joinBlocks b10753 b10754
  have b10756 : seedBlock 3 216 := joinBlocks b10752 b10755
  have b10757 : seedBlock 4 208 := joinBlocks grp335.2 b10756
  have b10758 : seedBlock 5 192 := joinBlocks grp335.1 b10757
  have b10759 : edgeBlock 12 467 7 0 := by decide +kernel
  have b10760 : edgeBlock 12 467 7 128 := by decide +kernel
  have b10761 : edgeBlock 12 467 8 0 := joinBlocks b10759 b10760
  have b10762 : edgeBlock 12 467 8 256 := by decide +kernel
  have b10763 : edgeBlock 12 467 9 0 := joinBlocks b10761 b10762
  have b10764 : passed 13 467 := fromEdges (by decide +kernel) b10763
  have b10765 : seedBlock 0 224 := seedFromChild b10764
  have b10766 : seedBlock 0 225 := by decide +kernel
  have b10767 : seedBlock 1 224 := joinBlocks b10765 b10766
  have b10768 : seedBlock 1 226 := by decide +kernel
  have b10769 : seedBlock 2 224 := joinBlocks b10767 b10768
  have b10770 : seedBlock 2 228 := by decide +kernel
  have b10771 : seedBlock 3 224 := joinBlocks b10769 b10770
  have b10772 : seedBlock 2 232 := by decide +kernel
  have b10773 : seedBlock 2 236 := by decide +kernel
  have b10774 : seedBlock 3 232 := joinBlocks b10772 b10773
  have b10775 : seedBlock 4 224 := joinBlocks b10771 b10774
  have b10776 : edgeBlock 12 499 4 0 := by decide +kernel
  have b10777 : edgeBlock 12 499 4 16 := by decide +kernel
  have b10778 : edgeBlock 12 499 5 0 := joinBlocks b10776 b10777
  have b10779 : edgeBlock 12 499 5 32 := by decide +kernel
  have b10780 : edgeBlock 12 499 6 0 := joinBlocks b10778 b10779
  have b10781 : edgeBlock 12 499 6 64 := by decide +kernel
  have b10782 : edgeBlock 12 499 7 0 := joinBlocks b10780 b10781
  have b10783 : edgeBlock 12 499 7 128 := by decide +kernel
  exact ⟨b10758, b10775, b10782, b10783⟩

set_option maxHeartbeats 0 in
private theorem grp337 : seedBlock 1 240 ∧ edgeBlock 12 503 9 0 := by
  have b10784 : edgeBlock 12 499 8 0 := joinBlocks grp336.2.2.1 grp336.2.2.2
  have b10785 : edgeBlock 12 499 8 256 := by decide +kernel
  have b10786 : edgeBlock 12 499 9 0 := joinBlocks b10784 b10785
  have b10787 : passed 13 499 := fromEdges (by decide +kernel) b10786
  have b10788 : seedBlock 0 240 := seedFromChild b10787
  have b10789 : seedBlock 0 241 := by decide +kernel
  have b10790 : seedBlock 1 240 := joinBlocks b10788 b10789
  have b10791 : edgeBlock 11 3257 6 0 := by decide +kernel
  have b10792 : edgeBlock 11 3257 6 64 := by decide +kernel
  have b10793 : edgeBlock 11 3257 7 0 := joinBlocks b10791 b10792
  have b10794 : edgeBlock 11 3257 7 128 := by decide +kernel
  have b10795 : edgeBlock 11 3257 8 0 := joinBlocks b10793 b10794
  have b10796 : passed 12 3257 := fromEdges (by decide +kernel) b10795
  have b10797 : edgeBlock 12 503 0 0 := fromChild (p := 3257) (by decide +kernel) b10796
  have b10798 : edgeBlock 12 503 0 1 := by decide +kernel
  have b10799 : edgeBlock 12 503 1 0 := joinBlocks b10797 b10798
  have b10800 : edgeBlock 12 503 1 2 := by decide +kernel
  have b10801 : edgeBlock 12 503 2 0 := joinBlocks b10799 b10800
  have b10802 : edgeBlock 12 503 2 4 := by decide +kernel
  have b10803 : edgeBlock 12 503 3 0 := joinBlocks b10801 b10802
  have b10804 : edgeBlock 12 503 3 8 := by decide +kernel
  have b10805 : edgeBlock 12 503 4 0 := joinBlocks b10803 b10804
  have b10806 : edgeBlock 12 503 4 16 := by decide +kernel
  have b10807 : edgeBlock 12 503 5 0 := joinBlocks b10805 b10806
  have b10808 : edgeBlock 12 503 5 32 := by decide +kernel
  have b10809 : edgeBlock 12 503 6 0 := joinBlocks b10807 b10808
  have b10810 : edgeBlock 12 503 6 64 := by decide +kernel
  have b10811 : edgeBlock 12 503 7 0 := joinBlocks b10809 b10810
  have b10812 : edgeBlock 12 503 7 128 := by decide +kernel
  have b10813 : edgeBlock 12 503 8 0 := joinBlocks b10811 b10812
  have b10814 : edgeBlock 12 503 8 256 := by decide +kernel
  have b10815 : edgeBlock 12 503 9 0 := joinBlocks b10813 b10814
  exact ⟨b10790, b10815⟩

set_option maxHeartbeats 0 in
private theorem grp338 : seedBlock 2 240 ∧ seedBlock 0 244 ∧ edgeBlock 12 509 7 0 ∧ edgeBlock 12 509 7 128 := by
  have b10816 : passed 13 503 := fromEdges (by decide +kernel) grp337.2
  have b10817 : seedBlock 0 242 := seedFromChild b10816
  have b10818 : seedBlock 0 243 := by decide +kernel
  have b10819 : seedBlock 1 242 := joinBlocks b10817 b10818
  have b10820 : seedBlock 2 240 := joinBlocks grp337.1 b10819
  have b10821 : seedBlock 0 244 := by decide +kernel
  have b10822 : edgeBlock 11 2297 4 0 := by decide +kernel
  have b10823 : edgeBlock 11 2297 4 16 := by decide +kernel
  have b10824 : edgeBlock 11 2297 5 0 := joinBlocks b10822 b10823
  have b10825 : edgeBlock 11 2297 5 32 := by decide +kernel
  have b10826 : edgeBlock 11 2297 6 0 := joinBlocks b10824 b10825
  have b10827 : edgeBlock 11 2297 6 64 := by decide +kernel
  have b10828 : edgeBlock 11 2297 7 0 := joinBlocks b10826 b10827
  have b10829 : edgeBlock 11 2297 7 128 := by decide +kernel
  have b10830 : edgeBlock 11 2297 8 0 := joinBlocks b10828 b10829
  have b10831 : passed 12 2297 := fromEdges (by decide +kernel) b10830
  have b10832 : edgeBlock 12 509 0 0 := fromChild (p := 2297) (by decide +kernel) b10831
  have b10833 : edgeBlock 12 509 0 1 := by decide +kernel
  have b10834 : edgeBlock 12 509 1 0 := joinBlocks b10832 b10833
  have b10835 : edgeBlock 12 509 1 2 := by decide +kernel
  have b10836 : edgeBlock 12 509 2 0 := joinBlocks b10834 b10835
  have b10837 : edgeBlock 12 509 2 4 := by decide +kernel
  have b10838 : edgeBlock 12 509 3 0 := joinBlocks b10836 b10837
  have b10839 : edgeBlock 12 509 3 8 := by decide +kernel
  have b10840 : edgeBlock 12 509 4 0 := joinBlocks b10838 b10839
  have b10841 : edgeBlock 12 509 4 16 := by decide +kernel
  have b10842 : edgeBlock 12 509 5 0 := joinBlocks b10840 b10841
  have b10843 : edgeBlock 12 509 5 32 := by decide +kernel
  have b10844 : edgeBlock 12 509 6 0 := joinBlocks b10842 b10843
  have b10845 : edgeBlock 12 509 6 64 := by decide +kernel
  have b10846 : edgeBlock 12 509 7 0 := joinBlocks b10844 b10845
  have b10847 : edgeBlock 12 509 7 128 := by decide +kernel
  exact ⟨b10820, b10821, b10846, b10847⟩

set_option maxHeartbeats 0 in
private theorem grp339 : seedBlock 8 0 ∧ seedBlock 3 256 ∧ seedBlock 0 264 ∧ seedBlock 0 265 := by
  have b10848 : edgeBlock 12 509 8 0 := joinBlocks grp338.2.2.1 grp338.2.2.2
  have b10849 : edgeBlock 12 509 8 256 := by decide +kernel
  have b10850 : edgeBlock 12 509 9 0 := joinBlocks b10848 b10849
  have b10851 : passed 13 509 := fromEdges (by decide +kernel) b10850
  have b10852 : seedBlock 0 245 := seedFromChild b10851
  have b10853 : seedBlock 1 244 := joinBlocks grp338.2.1 b10852
  have b10854 : seedBlock 1 246 := by decide +kernel
  have b10855 : seedBlock 2 244 := joinBlocks b10853 b10854
  have b10856 : seedBlock 3 240 := joinBlocks grp338.1 b10855
  have b10857 : seedBlock 2 248 := by decide +kernel
  have b10858 : seedBlock 2 252 := by decide +kernel
  have b10859 : seedBlock 3 248 := joinBlocks b10857 b10858
  have b10860 : seedBlock 4 240 := joinBlocks b10856 b10859
  have b10861 : seedBlock 5 224 := joinBlocks grp336.2.1 b10860
  have b10862 : seedBlock 6 192 := joinBlocks grp336.1 b10861
  have b10863 : seedBlock 7 128 := joinBlocks grp332.1 b10862
  have b10864 : seedBlock 8 0 := joinBlocks grp315.1 b10863
  have b10865 : seedBlock 3 256 := by decide +kernel
  have b10866 : edgeBlock 12 547 3 0 := by decide +kernel
  have b10867 : edgeBlock 12 547 3 8 := by decide +kernel
  have b10868 : edgeBlock 12 547 4 0 := joinBlocks b10866 b10867
  have b10869 : edgeBlock 12 547 4 16 := by decide +kernel
  have b10870 : edgeBlock 12 547 5 0 := joinBlocks b10868 b10869
  have b10871 : edgeBlock 12 547 5 32 := by decide +kernel
  have b10872 : edgeBlock 12 547 6 0 := joinBlocks b10870 b10871
  have b10873 : edgeBlock 12 547 6 64 := by decide +kernel
  have b10874 : edgeBlock 12 547 7 0 := joinBlocks b10872 b10873
  have b10875 : edgeBlock 12 547 7 128 := by decide +kernel
  have b10876 : edgeBlock 12 547 8 0 := joinBlocks b10874 b10875
  have b10877 : passed 13 547 := fromEdges (by decide +kernel) b10876
  have b10878 : seedBlock 0 264 := seedFromChild b10877
  have b10879 : seedBlock 0 265 := by decide +kernel
  exact ⟨b10864, b10865, b10878, b10879⟩

set_option maxHeartbeats 0 in
private theorem grp340 : seedBlock 4 256 ∧ edgeBlock 12 563 7 0 ∧ edgeBlock 12 563 7 128 := by
  have b10880 : seedBlock 1 264 := joinBlocks grp339.2.2.1 grp339.2.2.2
  have b10881 : seedBlock 1 266 := by decide +kernel
  have b10882 : seedBlock 2 264 := joinBlocks b10880 b10881
  have b10883 : seedBlock 0 268 := by decide +kernel
  have b10884 : edgeBlock 12 557 2 0 := by decide +kernel
  have b10885 : edgeBlock 12 557 2 4 := by decide +kernel
  have b10886 : edgeBlock 12 557 3 0 := joinBlocks b10884 b10885
  have b10887 : edgeBlock 12 557 3 8 := by decide +kernel
  have b10888 : edgeBlock 12 557 4 0 := joinBlocks b10886 b10887
  have b10889 : edgeBlock 12 557 4 16 := by decide +kernel
  have b10890 : edgeBlock 12 557 5 0 := joinBlocks b10888 b10889
  have b10891 : edgeBlock 12 557 5 32 := by decide +kernel
  have b10892 : edgeBlock 12 557 6 0 := joinBlocks b10890 b10891
  have b10893 : edgeBlock 12 557 6 64 := by decide +kernel
  have b10894 : edgeBlock 12 557 7 0 := joinBlocks b10892 b10893
  have b10895 : edgeBlock 12 557 7 128 := by decide +kernel
  have b10896 : edgeBlock 12 557 8 0 := joinBlocks b10894 b10895
  have b10897 : passed 13 557 := fromEdges (by decide +kernel) b10896
  have b10898 : seedBlock 0 269 := seedFromChild b10897
  have b10899 : seedBlock 1 268 := joinBlocks b10883 b10898
  have b10900 : seedBlock 1 270 := by decide +kernel
  have b10901 : seedBlock 2 268 := joinBlocks b10899 b10900
  have b10902 : seedBlock 3 264 := joinBlocks b10882 b10901
  have b10903 : seedBlock 4 256 := joinBlocks grp339.2.1 b10902
  have b10904 : edgeBlock 12 563 4 0 := by decide +kernel
  have b10905 : edgeBlock 12 563 4 16 := by decide +kernel
  have b10906 : edgeBlock 12 563 5 0 := joinBlocks b10904 b10905
  have b10907 : edgeBlock 12 563 5 32 := by decide +kernel
  have b10908 : edgeBlock 12 563 6 0 := joinBlocks b10906 b10907
  have b10909 : edgeBlock 12 563 6 64 := by decide +kernel
  have b10910 : edgeBlock 12 563 7 0 := joinBlocks b10908 b10909
  have b10911 : edgeBlock 12 563 7 128 := by decide +kernel
  exact ⟨b10903, b10910, b10911⟩

set_option maxHeartbeats 0 in
private theorem grp341 : seedBlock 1 272 ∧ seedBlock 0 274 ∧ edgeBlock 12 569 0 0 ∧ edgeBlock 12 569 0 1 := by
  have b10912 : edgeBlock 12 563 8 0 := joinBlocks grp340.2.1 grp340.2.2
  have b10913 : passed 13 563 := fromEdges (by decide +kernel) b10912
  have b10914 : seedBlock 0 272 := seedFromChild b10913
  have b10915 : seedBlock 0 273 := by decide +kernel
  have b10916 : seedBlock 1 272 := joinBlocks b10914 b10915
  have b10917 : seedBlock 0 274 := by decide +kernel
  have b10918 : edgeBlock 10 8423 6 0 := by decide +kernel
  have b10919 : edgeBlock 10 8423 6 64 := by decide +kernel
  have b10920 : edgeBlock 10 8423 7 0 := joinBlocks b10918 b10919
  have b10921 : edgeBlock 10 8423 7 128 := by decide +kernel
  have b10922 : edgeBlock 10 8423 8 0 := joinBlocks b10920 b10921
  have b10923 : passed 11 8423 := fromEdges (by decide +kernel) b10922
  have b10924 : edgeBlock 11 2957 0 0 := fromChild (p := 8423) (by decide +kernel) b10923
  have b10925 : edgeBlock 11 2957 0 1 := by decide +kernel
  have b10926 : edgeBlock 11 2957 1 0 := joinBlocks b10924 b10925
  have b10927 : edgeBlock 11 2957 1 2 := by decide +kernel
  have b10928 : edgeBlock 11 2957 2 0 := joinBlocks b10926 b10927
  have b10929 : edgeBlock 11 2957 2 4 := by decide +kernel
  have b10930 : edgeBlock 11 2957 3 0 := joinBlocks b10928 b10929
  have b10931 : edgeBlock 11 2957 3 8 := by decide +kernel
  have b10932 : edgeBlock 11 2957 4 0 := joinBlocks b10930 b10931
  have b10933 : edgeBlock 11 2957 4 16 := by decide +kernel
  have b10934 : edgeBlock 11 2957 5 0 := joinBlocks b10932 b10933
  have b10935 : edgeBlock 11 2957 5 32 := by decide +kernel
  have b10936 : edgeBlock 11 2957 6 0 := joinBlocks b10934 b10935
  have b10937 : edgeBlock 11 2957 6 64 := by decide +kernel
  have b10938 : edgeBlock 11 2957 7 0 := joinBlocks b10936 b10937
  have b10939 : edgeBlock 11 2957 7 128 := by decide +kernel
  have b10940 : edgeBlock 11 2957 8 0 := joinBlocks b10938 b10939
  have b10941 : passed 12 2957 := fromEdges (by decide +kernel) b10940
  have b10942 : edgeBlock 12 569 0 0 := fromChild (p := 2957) (by decide +kernel) b10941
  have b10943 : edgeBlock 12 569 0 1 := by decide +kernel
  exact ⟨b10916, b10917, b10942, b10943⟩

set_option maxHeartbeats 0 in
private theorem grp342 : seedBlock 3 272 ∧ seedBlock 2 280 := by
  have b10944 : edgeBlock 12 569 1 0 := joinBlocks grp341.2.2.1 grp341.2.2.2
  have b10945 : edgeBlock 12 569 1 2 := by decide +kernel
  have b10946 : edgeBlock 12 569 2 0 := joinBlocks b10944 b10945
  have b10947 : edgeBlock 12 569 2 4 := by decide +kernel
  have b10948 : edgeBlock 12 569 3 0 := joinBlocks b10946 b10947
  have b10949 : edgeBlock 12 569 3 8 := by decide +kernel
  have b10950 : edgeBlock 12 569 4 0 := joinBlocks b10948 b10949
  have b10951 : edgeBlock 12 569 4 16 := by decide +kernel
  have b10952 : edgeBlock 12 569 5 0 := joinBlocks b10950 b10951
  have b10953 : edgeBlock 12 569 5 32 := by decide +kernel
  have b10954 : edgeBlock 12 569 6 0 := joinBlocks b10952 b10953
  have b10955 : edgeBlock 12 569 6 64 := by decide +kernel
  have b10956 : edgeBlock 12 569 7 0 := joinBlocks b10954 b10955
  have b10957 : edgeBlock 12 569 7 128 := by decide +kernel
  have b10958 : edgeBlock 12 569 8 0 := joinBlocks b10956 b10957
  have b10959 : passed 13 569 := fromEdges (by decide +kernel) b10958
  have b10960 : seedBlock 0 275 := seedFromChild b10959
  have b10961 : seedBlock 1 274 := joinBlocks grp341.2.1 b10960
  have b10962 : seedBlock 2 272 := joinBlocks grp341.1 b10961
  have b10963 : edgeBlock 12 571 6 0 := by decide +kernel
  have b10964 : edgeBlock 12 571 6 64 := by decide +kernel
  have b10965 : edgeBlock 12 571 7 0 := joinBlocks b10963 b10964
  have b10966 : edgeBlock 12 571 7 128 := by decide +kernel
  have b10967 : edgeBlock 12 571 8 0 := joinBlocks b10965 b10966
  have b10968 : passed 13 571 := fromEdges (by decide +kernel) b10967
  have b10969 : seedBlock 0 276 := seedFromChild b10968
  have b10970 : seedBlock 0 277 := by decide +kernel
  have b10971 : seedBlock 1 276 := joinBlocks b10969 b10970
  have b10972 : seedBlock 1 278 := by decide +kernel
  have b10973 : seedBlock 2 276 := joinBlocks b10971 b10972
  have b10974 : seedBlock 3 272 := joinBlocks b10962 b10973
  have b10975 : seedBlock 2 280 := by decide +kernel
  exact ⟨b10974, b10975⟩

set_option maxHeartbeats 0 in
private theorem grp343 : seedBlock 5 256 ∧ seedBlock 1 288 ∧ seedBlock 0 290 ∧ edgeBlock 11 3037 4 0 ∧ edgeBlock 11 3037 4 16 := by
  have b10976 : edgeBlock 12 587 5 0 := by decide +kernel
  have b10977 : edgeBlock 12 587 5 32 := by decide +kernel
  have b10978 : edgeBlock 12 587 6 0 := joinBlocks b10976 b10977
  have b10979 : edgeBlock 12 587 6 64 := by decide +kernel
  have b10980 : edgeBlock 12 587 7 0 := joinBlocks b10978 b10979
  have b10981 : edgeBlock 12 587 7 128 := by decide +kernel
  have b10982 : edgeBlock 12 587 8 0 := joinBlocks b10980 b10981
  have b10983 : passed 13 587 := fromEdges (by decide +kernel) b10982
  have b10984 : seedBlock 0 284 := seedFromChild b10983
  have b10985 : seedBlock 0 285 := by decide +kernel
  have b10986 : seedBlock 1 284 := joinBlocks b10984 b10985
  have b10987 : seedBlock 1 286 := by decide +kernel
  have b10988 : seedBlock 2 284 := joinBlocks b10986 b10987
  have b10989 : seedBlock 3 280 := joinBlocks grp342.2 b10988
  have b10990 : seedBlock 4 272 := joinBlocks grp342.1 b10989
  have b10991 : seedBlock 5 256 := joinBlocks grp340.1 b10990
  have b10992 : seedBlock 1 288 := by decide +kernel
  have b10993 : edgeBlock 12 599 6 0 := by decide +kernel
  have b10994 : edgeBlock 12 599 6 64 := by decide +kernel
  have b10995 : edgeBlock 12 599 7 0 := joinBlocks b10993 b10994
  have b10996 : edgeBlock 12 599 7 128 := by decide +kernel
  have b10997 : edgeBlock 12 599 8 0 := joinBlocks b10995 b10996
  have b10998 : passed 13 599 := fromEdges (by decide +kernel) b10997
  have b10999 : seedBlock 0 290 := seedFromChild b10998
  have b11000 : edgeBlock 11 3037 1 0 := by decide +kernel
  have b11001 : edgeBlock 11 3037 1 2 := by decide +kernel
  have b11002 : edgeBlock 11 3037 2 0 := joinBlocks b11000 b11001
  have b11003 : edgeBlock 11 3037 2 4 := by decide +kernel
  have b11004 : edgeBlock 11 3037 3 0 := joinBlocks b11002 b11003
  have b11005 : edgeBlock 11 3037 3 8 := by decide +kernel
  have b11006 : edgeBlock 11 3037 4 0 := joinBlocks b11004 b11005
  have b11007 : edgeBlock 11 3037 4 16 := by decide +kernel
  exact ⟨b10991, b10992, b10999, b11006, b11007⟩

set_option maxHeartbeats 0 in
private theorem grp344 : seedBlock 3 288 ∧ seedBlock 0 296 := by
  have b11008 : edgeBlock 11 3037 5 0 := joinBlocks grp343.2.2.2.1 grp343.2.2.2.2
  have b11009 : edgeBlock 11 3037 5 32 := by decide +kernel
  have b11010 : edgeBlock 11 3037 6 0 := joinBlocks b11008 b11009
  have b11011 : edgeBlock 11 3037 6 64 := by decide +kernel
  have b11012 : edgeBlock 11 3037 7 0 := joinBlocks b11010 b11011
  have b11013 : edgeBlock 11 3037 7 128 := by decide +kernel
  have b11014 : edgeBlock 11 3037 8 0 := joinBlocks b11012 b11013
  have b11015 : passed 12 3037 := fromEdges (by decide +kernel) b11014
  have b11016 : edgeBlock 12 601 0 0 := fromChild (p := 3037) (by decide +kernel) b11015
  have b11017 : edgeBlock 12 601 0 1 := by decide +kernel
  have b11018 : edgeBlock 12 601 1 0 := joinBlocks b11016 b11017
  have b11019 : edgeBlock 12 601 1 2 := by decide +kernel
  have b11020 : edgeBlock 12 601 2 0 := joinBlocks b11018 b11019
  have b11021 : edgeBlock 12 601 2 4 := by decide +kernel
  have b11022 : edgeBlock 12 601 3 0 := joinBlocks b11020 b11021
  have b11023 : edgeBlock 12 601 3 8 := by decide +kernel
  have b11024 : edgeBlock 12 601 4 0 := joinBlocks b11022 b11023
  have b11025 : edgeBlock 12 601 4 16 := by decide +kernel
  have b11026 : edgeBlock 12 601 5 0 := joinBlocks b11024 b11025
  have b11027 : edgeBlock 12 601 5 32 := by decide +kernel
  have b11028 : edgeBlock 12 601 6 0 := joinBlocks b11026 b11027
  have b11029 : edgeBlock 12 601 6 64 := by decide +kernel
  have b11030 : edgeBlock 12 601 7 0 := joinBlocks b11028 b11029
  have b11031 : edgeBlock 12 601 7 128 := by decide +kernel
  have b11032 : edgeBlock 12 601 8 0 := joinBlocks b11030 b11031
  have b11033 : passed 13 601 := fromEdges (by decide +kernel) b11032
  have b11034 : seedBlock 0 291 := seedFromChild b11033
  have b11035 : seedBlock 1 290 := joinBlocks grp343.2.2.1 b11034
  have b11036 : seedBlock 2 288 := joinBlocks grp343.2.1 b11035
  have b11037 : seedBlock 2 292 := by decide +kernel
  have b11038 : seedBlock 3 288 := joinBlocks b11036 b11037
  have b11039 : seedBlock 0 296 := by decide +kernel
  exact ⟨b11038, b11039⟩

set_option maxHeartbeats 0 in
private theorem grp345 : seedBlock 2 296 := by
  have b11040 : edgeBlock 12 613 1 0 := by decide +kernel
  have b11041 : edgeBlock 12 613 1 2 := by decide +kernel
  have b11042 : edgeBlock 12 613 2 0 := joinBlocks b11040 b11041
  have b11043 : edgeBlock 12 613 2 4 := by decide +kernel
  have b11044 : edgeBlock 12 613 3 0 := joinBlocks b11042 b11043
  have b11045 : edgeBlock 12 613 3 8 := by decide +kernel
  have b11046 : edgeBlock 12 613 4 0 := joinBlocks b11044 b11045
  have b11047 : edgeBlock 12 613 4 16 := by decide +kernel
  have b11048 : edgeBlock 12 613 5 0 := joinBlocks b11046 b11047
  have b11049 : edgeBlock 12 613 5 32 := by decide +kernel
  have b11050 : edgeBlock 12 613 6 0 := joinBlocks b11048 b11049
  have b11051 : edgeBlock 12 613 6 64 := by decide +kernel
  have b11052 : edgeBlock 12 613 7 0 := joinBlocks b11050 b11051
  have b11053 : edgeBlock 12 613 7 128 := by decide +kernel
  have b11054 : edgeBlock 12 613 8 0 := joinBlocks b11052 b11053
  have b11055 : passed 13 613 := fromEdges (by decide +kernel) b11054
  have b11056 : seedBlock 0 297 := seedFromChild b11055
  have b11057 : seedBlock 1 296 := joinBlocks grp344.2 b11056
  have b11058 : seedBlock 0 298 := by decide +kernel
  have b11059 : edgeBlock 12 617 4 0 := by decide +kernel
  have b11060 : edgeBlock 12 617 4 16 := by decide +kernel
  have b11061 : edgeBlock 12 617 5 0 := joinBlocks b11059 b11060
  have b11062 : edgeBlock 12 617 5 32 := by decide +kernel
  have b11063 : edgeBlock 12 617 6 0 := joinBlocks b11061 b11062
  have b11064 : edgeBlock 12 617 6 64 := by decide +kernel
  have b11065 : edgeBlock 12 617 7 0 := joinBlocks b11063 b11064
  have b11066 : edgeBlock 12 617 7 128 := by decide +kernel
  have b11067 : edgeBlock 12 617 8 0 := joinBlocks b11065 b11066
  have b11068 : passed 13 617 := fromEdges (by decide +kernel) b11067
  have b11069 : seedBlock 0 299 := seedFromChild b11068
  have b11070 : seedBlock 1 298 := joinBlocks b11058 b11069
  have b11071 : seedBlock 2 296 := joinBlocks b11057 b11070
  exact b11071

set_option maxHeartbeats 0 in
private theorem grp346 : seedBlock 4 288 ∧ seedBlock 2 304 ∧ seedBlock 1 308 ∧ seedBlock 0 310 ∧ edgeBlock 12 641 6 0 ∧ edgeBlock 12 641 6 64 := by
  have b11072 : seedBlock 2 300 := by decide +kernel
  have b11073 : seedBlock 3 296 := joinBlocks grp345 b11072
  have b11074 : seedBlock 4 288 := joinBlocks grp344.1 b11073
  have b11075 : seedBlock 1 304 := by decide +kernel
  have b11076 : edgeBlock 12 631 3 0 := by decide +kernel
  have b11077 : edgeBlock 12 631 3 8 := by decide +kernel
  have b11078 : edgeBlock 12 631 4 0 := joinBlocks b11076 b11077
  have b11079 : edgeBlock 12 631 4 16 := by decide +kernel
  have b11080 : edgeBlock 12 631 5 0 := joinBlocks b11078 b11079
  have b11081 : edgeBlock 12 631 5 32 := by decide +kernel
  have b11082 : edgeBlock 12 631 6 0 := joinBlocks b11080 b11081
  have b11083 : edgeBlock 12 631 6 64 := by decide +kernel
  have b11084 : edgeBlock 12 631 7 0 := joinBlocks b11082 b11083
  have b11085 : edgeBlock 12 631 7 128 := by decide +kernel
  have b11086 : edgeBlock 12 631 8 0 := joinBlocks b11084 b11085
  have b11087 : passed 13 631 := fromEdges (by decide +kernel) b11086
  have b11088 : seedBlock 0 306 := seedFromChild b11087
  have b11089 : seedBlock 0 307 := by decide +kernel
  have b11090 : seedBlock 1 306 := joinBlocks b11088 b11089
  have b11091 : seedBlock 2 304 := joinBlocks b11075 b11090
  have b11092 : seedBlock 1 308 := by decide +kernel
  have b11093 : seedBlock 0 310 := by decide +kernel
  have b11094 : edgeBlock 12 641 2 0 := by decide +kernel
  have b11095 : edgeBlock 12 641 2 4 := by decide +kernel
  have b11096 : edgeBlock 12 641 3 0 := joinBlocks b11094 b11095
  have b11097 : edgeBlock 12 641 3 8 := by decide +kernel
  have b11098 : edgeBlock 12 641 4 0 := joinBlocks b11096 b11097
  have b11099 : edgeBlock 12 641 4 16 := by decide +kernel
  have b11100 : edgeBlock 12 641 5 0 := joinBlocks b11098 b11099
  have b11101 : edgeBlock 12 641 5 32 := by decide +kernel
  have b11102 : edgeBlock 12 641 6 0 := joinBlocks b11100 b11101
  have b11103 : edgeBlock 12 641 6 64 := by decide +kernel
  exact ⟨b11074, b11091, b11092, b11093, b11102, b11103⟩

set_option maxHeartbeats 0 in
private theorem grp347 : seedBlock 3 304 ∧ seedBlock 2 312 ∧ seedBlock 0 316 ∧ edgeBlock 12 653 5 0 ∧ edgeBlock 12 653 5 32 := by
  have b11104 : edgeBlock 12 641 7 0 := joinBlocks grp346.2.2.2.2.1 grp346.2.2.2.2.2
  have b11105 : edgeBlock 12 641 7 128 := by decide +kernel
  have b11106 : edgeBlock 12 641 8 0 := joinBlocks b11104 b11105
  have b11107 : passed 13 641 := fromEdges (by decide +kernel) b11106
  have b11108 : seedBlock 0 311 := seedFromChild b11107
  have b11109 : seedBlock 1 310 := joinBlocks grp346.2.2.2.1 b11108
  have b11110 : seedBlock 2 308 := joinBlocks grp346.2.2.1 b11109
  have b11111 : seedBlock 3 304 := joinBlocks grp346.2.1 b11110
  have b11112 : seedBlock 1 312 := by decide +kernel
  have b11113 : seedBlock 1 314 := by decide +kernel
  have b11114 : seedBlock 2 312 := joinBlocks b11112 b11113
  have b11115 : seedBlock 0 316 := by decide +kernel
  have b11116 : edgeBlock 11 2099 5 0 := by decide +kernel
  have b11117 : edgeBlock 11 2099 5 32 := by decide +kernel
  have b11118 : edgeBlock 11 2099 6 0 := joinBlocks b11116 b11117
  have b11119 : edgeBlock 11 2099 6 64 := by decide +kernel
  have b11120 : edgeBlock 11 2099 7 0 := joinBlocks b11118 b11119
  have b11121 : edgeBlock 11 2099 7 128 := by decide +kernel
  have b11122 : edgeBlock 11 2099 8 0 := joinBlocks b11120 b11121
  have b11123 : passed 12 2099 := fromEdges (by decide +kernel) b11122
  have b11124 : edgeBlock 12 653 0 0 := fromChild (p := 2099) (by decide +kernel) b11123
  have b11125 : edgeBlock 12 653 0 1 := by decide +kernel
  have b11126 : edgeBlock 12 653 1 0 := joinBlocks b11124 b11125
  have b11127 : edgeBlock 12 653 1 2 := by decide +kernel
  have b11128 : edgeBlock 12 653 2 0 := joinBlocks b11126 b11127
  have b11129 : edgeBlock 12 653 2 4 := by decide +kernel
  have b11130 : edgeBlock 12 653 3 0 := joinBlocks b11128 b11129
  have b11131 : edgeBlock 12 653 3 8 := by decide +kernel
  have b11132 : edgeBlock 12 653 4 0 := joinBlocks b11130 b11131
  have b11133 : edgeBlock 12 653 4 16 := by decide +kernel
  have b11134 : edgeBlock 12 653 5 0 := joinBlocks b11132 b11133
  have b11135 : edgeBlock 12 653 5 32 := by decide +kernel
  exact ⟨b11111, b11114, b11115, b11134, b11135⟩

set_option maxHeartbeats 0 in
private theorem grp348 : seedBlock 6 256 ∧ edgeBlock 12 659 3 0 ∧ edgeBlock 12 659 3 8 := by
  have b11136 : edgeBlock 12 653 6 0 := joinBlocks grp347.2.2.2.1 grp347.2.2.2.2
  have b11137 : edgeBlock 12 653 6 64 := by decide +kernel
  have b11138 : edgeBlock 12 653 7 0 := joinBlocks b11136 b11137
  have b11139 : edgeBlock 12 653 7 128 := by decide +kernel
  have b11140 : edgeBlock 12 653 8 0 := joinBlocks b11138 b11139
  have b11141 : passed 13 653 := fromEdges (by decide +kernel) b11140
  have b11142 : seedBlock 0 317 := seedFromChild b11141
  have b11143 : seedBlock 1 316 := joinBlocks grp347.2.2.1 b11142
  have b11144 : seedBlock 1 318 := by decide +kernel
  have b11145 : seedBlock 2 316 := joinBlocks b11143 b11144
  have b11146 : seedBlock 3 312 := joinBlocks grp347.2.1 b11145
  have b11147 : seedBlock 4 304 := joinBlocks grp347.1 b11146
  have b11148 : seedBlock 5 288 := joinBlocks grp346.1 b11147
  have b11149 : seedBlock 6 256 := joinBlocks grp343.1 b11148
  have b11150 : edgeBlock 11 4019 4 0 := by decide +kernel
  have b11151 : edgeBlock 11 4019 4 16 := by decide +kernel
  have b11152 : edgeBlock 11 4019 5 0 := joinBlocks b11150 b11151
  have b11153 : edgeBlock 11 4019 5 32 := by decide +kernel
  have b11154 : edgeBlock 11 4019 6 0 := joinBlocks b11152 b11153
  have b11155 : edgeBlock 11 4019 6 64 := by decide +kernel
  have b11156 : edgeBlock 11 4019 7 0 := joinBlocks b11154 b11155
  have b11157 : edgeBlock 11 4019 7 128 := by decide +kernel
  have b11158 : edgeBlock 11 4019 8 0 := joinBlocks b11156 b11157
  have b11159 : passed 12 4019 := fromEdges (by decide +kernel) b11158
  have b11160 : edgeBlock 12 659 0 0 := fromChild (p := 4019) (by decide +kernel) b11159
  have b11161 : edgeBlock 12 659 0 1 := by decide +kernel
  have b11162 : edgeBlock 12 659 1 0 := joinBlocks b11160 b11161
  have b11163 : edgeBlock 12 659 1 2 := by decide +kernel
  have b11164 : edgeBlock 12 659 2 0 := joinBlocks b11162 b11163
  have b11165 : edgeBlock 12 659 2 4 := by decide +kernel
  have b11166 : edgeBlock 12 659 3 0 := joinBlocks b11164 b11165
  have b11167 : edgeBlock 12 659 3 8 := by decide +kernel
  exact ⟨b11149, b11166, b11167⟩

set_option maxHeartbeats 0 in
private theorem grp349 : seedBlock 4 320 ∧ seedBlock 2 336 ∧ seedBlock 0 340 ∧ edgeBlock 12 701 2 0 := by
  have b11168 : edgeBlock 12 659 4 0 := joinBlocks grp348.2.1 grp348.2.2
  have b11169 : edgeBlock 12 659 4 16 := by decide +kernel
  have b11170 : edgeBlock 12 659 5 0 := joinBlocks b11168 b11169
  have b11171 : edgeBlock 12 659 5 32 := by decide +kernel
  have b11172 : edgeBlock 12 659 6 0 := joinBlocks b11170 b11171
  have b11173 : edgeBlock 12 659 6 64 := by decide +kernel
  have b11174 : edgeBlock 12 659 7 0 := joinBlocks b11172 b11173
  have b11175 : edgeBlock 12 659 7 128 := by decide +kernel
  have b11176 : edgeBlock 12 659 8 0 := joinBlocks b11174 b11175
  have b11177 : passed 13 659 := fromEdges (by decide +kernel) b11176
  have b11178 : seedBlock 0 320 := seedFromChild b11177
  have b11179 : seedBlock 0 321 := by decide +kernel
  have b11180 : seedBlock 1 320 := joinBlocks b11178 b11179
  have b11181 : seedBlock 1 322 := by decide +kernel
  have b11182 : seedBlock 2 320 := joinBlocks b11180 b11181
  have b11183 : seedBlock 2 324 := by decide +kernel
  have b11184 : seedBlock 3 320 := joinBlocks b11182 b11183
  have b11185 : seedBlock 2 328 := by decide +kernel
  have b11186 : seedBlock 2 332 := by decide +kernel
  have b11187 : seedBlock 3 328 := joinBlocks b11185 b11186
  have b11188 : seedBlock 4 320 := joinBlocks b11184 b11187
  have b11189 : seedBlock 2 336 := by decide +kernel
  have b11190 : seedBlock 0 340 := by decide +kernel
  have b11191 : edgeBlock 11 2267 7 0 := by decide +kernel
  have b11192 : edgeBlock 11 2267 7 128 := by decide +kernel
  have b11193 : edgeBlock 11 2267 8 0 := joinBlocks b11191 b11192
  have b11194 : passed 12 2267 := fromEdges (by decide +kernel) b11193
  have b11195 : edgeBlock 12 701 0 0 := fromChild (p := 2267) (by decide +kernel) b11194
  have b11196 : edgeBlock 12 701 0 1 := by decide +kernel
  have b11197 : edgeBlock 12 701 1 0 := joinBlocks b11195 b11196
  have b11198 : edgeBlock 12 701 1 2 := by decide +kernel
  have b11199 : edgeBlock 12 701 2 0 := joinBlocks b11197 b11198
  exact ⟨b11188, b11189, b11190, b11199⟩

set_option maxHeartbeats 0 in
private theorem grp350 : seedBlock 5 320 ∧ seedBlock 1 352 ∧ edgeBlock 12 727 4 0 ∧ edgeBlock 12 727 4 16 := by
  have b11200 : edgeBlock 12 701 2 4 := by decide +kernel
  have b11201 : edgeBlock 12 701 3 0 := joinBlocks grp349.2.2.2 b11200
  have b11202 : edgeBlock 12 701 3 8 := by decide +kernel
  have b11203 : edgeBlock 12 701 4 0 := joinBlocks b11201 b11202
  have b11204 : edgeBlock 12 701 4 16 := by decide +kernel
  have b11205 : edgeBlock 12 701 5 0 := joinBlocks b11203 b11204
  have b11206 : edgeBlock 12 701 5 32 := by decide +kernel
  have b11207 : edgeBlock 12 701 6 0 := joinBlocks b11205 b11206
  have b11208 : edgeBlock 12 701 6 64 := by decide +kernel
  have b11209 : edgeBlock 12 701 7 0 := joinBlocks b11207 b11208
  have b11210 : edgeBlock 12 701 7 128 := by decide +kernel
  have b11211 : edgeBlock 12 701 8 0 := joinBlocks b11209 b11210
  have b11212 : passed 13 701 := fromEdges (by decide +kernel) b11211
  have b11213 : seedBlock 0 341 := seedFromChild b11212
  have b11214 : seedBlock 1 340 := joinBlocks grp349.2.2.1 b11213
  have b11215 : seedBlock 1 342 := by decide +kernel
  have b11216 : seedBlock 2 340 := joinBlocks b11214 b11215
  have b11217 : seedBlock 3 336 := joinBlocks grp349.2.1 b11216
  have b11218 : seedBlock 2 344 := by decide +kernel
  have b11219 : seedBlock 2 348 := by decide +kernel
  have b11220 : seedBlock 3 344 := joinBlocks b11218 b11219
  have b11221 : seedBlock 4 336 := joinBlocks b11217 b11220
  have b11222 : seedBlock 5 320 := joinBlocks grp349.1 b11221
  have b11223 : seedBlock 1 352 := by decide +kernel
  have b11224 : edgeBlock 12 727 1 0 := by decide +kernel
  have b11225 : edgeBlock 12 727 1 2 := by decide +kernel
  have b11226 : edgeBlock 12 727 2 0 := joinBlocks b11224 b11225
  have b11227 : edgeBlock 12 727 2 4 := by decide +kernel
  have b11228 : edgeBlock 12 727 3 0 := joinBlocks b11226 b11227
  have b11229 : edgeBlock 12 727 3 8 := by decide +kernel
  have b11230 : edgeBlock 12 727 4 0 := joinBlocks b11228 b11229
  have b11231 : edgeBlock 12 727 4 16 := by decide +kernel
  exact ⟨b11222, b11223, b11230, b11231⟩

set_option maxHeartbeats 0 in
private theorem grp351 : seedBlock 4 352 ∧ seedBlock 3 368 ∧ seedBlock 0 376 ∧ edgeBlock 12 773 6 0 ∧ edgeBlock 12 773 6 64 := by
  have b11232 : edgeBlock 12 727 5 0 := joinBlocks grp350.2.2.1 grp350.2.2.2
  have b11233 : edgeBlock 12 727 5 32 := by decide +kernel
  have b11234 : edgeBlock 12 727 6 0 := joinBlocks b11232 b11233
  have b11235 : edgeBlock 12 727 6 64 := by decide +kernel
  have b11236 : edgeBlock 12 727 7 0 := joinBlocks b11234 b11235
  have b11237 : edgeBlock 12 727 7 128 := by decide +kernel
  have b11238 : edgeBlock 12 727 8 0 := joinBlocks b11236 b11237
  have b11239 : passed 13 727 := fromEdges (by decide +kernel) b11238
  have b11240 : seedBlock 0 354 := seedFromChild b11239
  have b11241 : seedBlock 0 355 := by decide +kernel
  have b11242 : seedBlock 1 354 := joinBlocks b11240 b11241
  have b11243 : seedBlock 2 352 := joinBlocks grp350.2.1 b11242
  have b11244 : seedBlock 2 356 := by decide +kernel
  have b11245 : seedBlock 3 352 := joinBlocks b11243 b11244
  have b11246 : seedBlock 1 360 := by decide +kernel
  have b11247 : seedBlock 1 362 := by decide +kernel
  have b11248 : seedBlock 2 360 := joinBlocks b11246 b11247
  have b11249 : seedBlock 2 364 := by decide +kernel
  have b11250 : seedBlock 3 360 := joinBlocks b11248 b11249
  have b11251 : seedBlock 4 352 := joinBlocks b11245 b11250
  have b11252 : seedBlock 1 368 := by decide +kernel
  have b11253 : seedBlock 1 370 := by decide +kernel
  have b11254 : seedBlock 2 368 := joinBlocks b11252 b11253
  have b11255 : seedBlock 2 372 := by decide +kernel
  have b11256 : seedBlock 3 368 := joinBlocks b11254 b11255
  have b11257 : seedBlock 0 376 := by decide +kernel
  have b11258 : edgeBlock 12 773 4 0 := by decide +kernel
  have b11259 : edgeBlock 12 773 4 16 := by decide +kernel
  have b11260 : edgeBlock 12 773 5 0 := joinBlocks b11258 b11259
  have b11261 : edgeBlock 12 773 5 32 := by decide +kernel
  have b11262 : edgeBlock 12 773 6 0 := joinBlocks b11260 b11261
  have b11263 : edgeBlock 12 773 6 64 := by decide +kernel
  exact ⟨b11251, b11256, b11257, b11262, b11263⟩

set_option maxHeartbeats 0 in
private theorem grp352 : seedBlock 7 256 ∧ seedBlock 2 384 ∧ seedBlock 0 388 ∧ edgeBlock 11 2207 7 0 ∧ edgeBlock 11 2207 7 128 := by
  have b11264 : edgeBlock 12 773 7 0 := joinBlocks grp351.2.2.2.1 grp351.2.2.2.2
  have b11265 : edgeBlock 12 773 7 128 := by decide +kernel
  have b11266 : edgeBlock 12 773 8 0 := joinBlocks b11264 b11265
  have b11267 : passed 13 773 := fromEdges (by decide +kernel) b11266
  have b11268 : seedBlock 0 377 := seedFromChild b11267
  have b11269 : seedBlock 1 376 := joinBlocks grp351.2.2.1 b11268
  have b11270 : seedBlock 1 378 := by decide +kernel
  have b11271 : seedBlock 2 376 := joinBlocks b11269 b11270
  have b11272 : seedBlock 2 380 := by decide +kernel
  have b11273 : seedBlock 3 376 := joinBlocks b11271 b11272
  have b11274 : seedBlock 4 368 := joinBlocks grp351.2.1 b11273
  have b11275 : seedBlock 5 352 := joinBlocks grp351.1 b11274
  have b11276 : seedBlock 6 320 := joinBlocks grp350.1 b11275
  have b11277 : seedBlock 7 256 := joinBlocks grp348.1 b11276
  have b11278 : seedBlock 2 384 := by decide +kernel
  have b11279 : seedBlock 0 388 := by decide +kernel
  have b11280 : edgeBlock 11 2207 0 0 := by decide +kernel
  have b11281 : edgeBlock 11 2207 0 1 := by decide +kernel
  have b11282 : edgeBlock 11 2207 1 0 := joinBlocks b11280 b11281
  have b11283 : edgeBlock 11 2207 1 2 := by decide +kernel
  have b11284 : edgeBlock 11 2207 2 0 := joinBlocks b11282 b11283
  have b11285 : edgeBlock 11 2207 2 4 := by decide +kernel
  have b11286 : edgeBlock 11 2207 3 0 := joinBlocks b11284 b11285
  have b11287 : edgeBlock 11 2207 3 8 := by decide +kernel
  have b11288 : edgeBlock 11 2207 4 0 := joinBlocks b11286 b11287
  have b11289 : edgeBlock 11 2207 4 16 := by decide +kernel
  have b11290 : edgeBlock 11 2207 5 0 := joinBlocks b11288 b11289
  have b11291 : edgeBlock 11 2207 5 32 := by decide +kernel
  have b11292 : edgeBlock 11 2207 6 0 := joinBlocks b11290 b11291
  have b11293 : edgeBlock 11 2207 6 64 := by decide +kernel
  have b11294 : edgeBlock 11 2207 7 0 := joinBlocks b11292 b11293
  have b11295 : edgeBlock 11 2207 7 128 := by decide +kernel
  exact ⟨b11277, b11278, b11279, b11294, b11295⟩

set_option maxHeartbeats 0 in
private theorem grp353 : seedBlock 3 384 ∧ seedBlock 1 392 ∧ seedBlock 0 394 ∧ edgeBlock 12 809 4 0 := by
  have b11296 : edgeBlock 11 2207 8 0 := joinBlocks grp352.2.2.2.1 grp352.2.2.2.2
  have b11297 : passed 12 2207 := fromEdges (by decide +kernel) b11296
  have b11298 : edgeBlock 12 797 0 0 := fromChild (p := 2207) (by decide +kernel) b11297
  have b11299 : edgeBlock 12 797 0 1 := by decide +kernel
  have b11300 : edgeBlock 12 797 1 0 := joinBlocks b11298 b11299
  have b11301 : edgeBlock 12 797 1 2 := by decide +kernel
  have b11302 : edgeBlock 12 797 2 0 := joinBlocks b11300 b11301
  have b11303 : edgeBlock 12 797 2 4 := by decide +kernel
  have b11304 : edgeBlock 12 797 3 0 := joinBlocks b11302 b11303
  have b11305 : edgeBlock 12 797 3 8 := by decide +kernel
  have b11306 : edgeBlock 12 797 4 0 := joinBlocks b11304 b11305
  have b11307 : edgeBlock 12 797 4 16 := by decide +kernel
  have b11308 : edgeBlock 12 797 5 0 := joinBlocks b11306 b11307
  have b11309 : edgeBlock 12 797 5 32 := by decide +kernel
  have b11310 : edgeBlock 12 797 6 0 := joinBlocks b11308 b11309
  have b11311 : edgeBlock 12 797 6 64 := by decide +kernel
  have b11312 : edgeBlock 12 797 7 0 := joinBlocks b11310 b11311
  have b11313 : edgeBlock 12 797 7 128 := by decide +kernel
  have b11314 : edgeBlock 12 797 8 0 := joinBlocks b11312 b11313
  have b11315 : passed 13 797 := fromEdges (by decide +kernel) b11314
  have b11316 : seedBlock 0 389 := seedFromChild b11315
  have b11317 : seedBlock 1 388 := joinBlocks grp352.2.2.1 b11316
  have b11318 : seedBlock 1 390 := by decide +kernel
  have b11319 : seedBlock 2 388 := joinBlocks b11317 b11318
  have b11320 : seedBlock 3 384 := joinBlocks grp352.2.1 b11319
  have b11321 : seedBlock 1 392 := by decide +kernel
  have b11322 : seedBlock 0 394 := by decide +kernel
  have b11323 : edgeBlock 12 809 2 0 := by decide +kernel
  have b11324 : edgeBlock 12 809 2 4 := by decide +kernel
  have b11325 : edgeBlock 12 809 3 0 := joinBlocks b11323 b11324
  have b11326 : edgeBlock 12 809 3 8 := by decide +kernel
  have b11327 : edgeBlock 12 809 4 0 := joinBlocks b11325 b11326
  exact ⟨b11320, b11321, b11322, b11327⟩

set_option maxHeartbeats 0 in
private theorem grp354 : seedBlock 5 384 ∧ seedBlock 3 416 := by
  have b11328 : edgeBlock 12 809 4 16 := by decide +kernel
  have b11329 : edgeBlock 12 809 5 0 := joinBlocks grp353.2.2.2 b11328
  have b11330 : edgeBlock 12 809 5 32 := by decide +kernel
  have b11331 : edgeBlock 12 809 6 0 := joinBlocks b11329 b11330
  have b11332 : edgeBlock 12 809 6 64 := by decide +kernel
  have b11333 : edgeBlock 12 809 7 0 := joinBlocks b11331 b11332
  have b11334 : edgeBlock 12 809 7 128 := by decide +kernel
  have b11335 : edgeBlock 12 809 8 0 := joinBlocks b11333 b11334
  have b11336 : passed 13 809 := fromEdges (by decide +kernel) b11335
  have b11337 : seedBlock 0 395 := seedFromChild b11336
  have b11338 : seedBlock 1 394 := joinBlocks grp353.2.2.1 b11337
  have b11339 : seedBlock 2 392 := joinBlocks grp353.2.1 b11338
  have b11340 : seedBlock 2 396 := by decide +kernel
  have b11341 : seedBlock 3 392 := joinBlocks b11339 b11340
  have b11342 : seedBlock 4 384 := joinBlocks grp353.1 b11341
  have b11343 : seedBlock 1 400 := by decide +kernel
  have b11344 : seedBlock 1 402 := by decide +kernel
  have b11345 : seedBlock 2 400 := joinBlocks b11343 b11344
  have b11346 : seedBlock 0 404 := by decide +kernel
  have b11347 : seedBlock 0 405 := by decide +kernel
  have b11348 : seedBlock 1 404 := joinBlocks b11346 b11347
  have b11349 : seedBlock 1 406 := by decide +kernel
  have b11350 : seedBlock 2 404 := joinBlocks b11348 b11349
  have b11351 : seedBlock 3 400 := joinBlocks b11345 b11350
  have b11352 : seedBlock 3 408 := by decide +kernel
  have b11353 : seedBlock 4 400 := joinBlocks b11351 b11352
  have b11354 : seedBlock 5 384 := joinBlocks b11342 b11353
  have b11355 : seedBlock 1 416 := by decide +kernel
  have b11356 : seedBlock 1 418 := by decide +kernel
  have b11357 : seedBlock 2 416 := joinBlocks b11355 b11356
  have b11358 : seedBlock 2 420 := by decide +kernel
  have b11359 : seedBlock 3 416 := joinBlocks b11357 b11358
  exact ⟨b11354, b11359⟩

set_option maxHeartbeats 0 in
private theorem grp355 : seedBlock 6 384 ∧ seedBlock 5 448 ∧ seedBlock 4 480 ∧ seedBlock 2 496 ∧ passed 13 1019 := by
  have b11360 : seedBlock 2 424 := by decide +kernel
  have b11361 : seedBlock 1 428 := by decide +kernel
  have b11362 : seedBlock 1 430 := by decide +kernel
  have b11363 : seedBlock 2 428 := joinBlocks b11361 b11362
  have b11364 : seedBlock 3 424 := joinBlocks b11360 b11363
  have b11365 : seedBlock 4 416 := joinBlocks grp354.2 b11364
  have b11366 : seedBlock 3 432 := by decide +kernel
  have b11367 : seedBlock 3 440 := by decide +kernel
  have b11368 : seedBlock 4 432 := joinBlocks b11366 b11367
  have b11369 : seedBlock 5 416 := joinBlocks b11365 b11368
  have b11370 : seedBlock 6 384 := joinBlocks grp354.1 b11369
  have b11371 : seedBlock 3 448 := by decide +kernel
  have b11372 : seedBlock 2 456 := by decide +kernel
  have b11373 : seedBlock 2 460 := by decide +kernel
  have b11374 : seedBlock 3 456 := joinBlocks b11372 b11373
  have b11375 : seedBlock 4 448 := joinBlocks b11371 b11374
  have b11376 : seedBlock 3 464 := by decide +kernel
  have b11377 : seedBlock 2 472 := by decide +kernel
  have b11378 : seedBlock 2 476 := by decide +kernel
  have b11379 : seedBlock 3 472 := joinBlocks b11377 b11378
  have b11380 : seedBlock 4 464 := joinBlocks b11376 b11379
  have b11381 : seedBlock 5 448 := joinBlocks b11375 b11380
  have b11382 : seedBlock 3 480 := by decide +kernel
  have b11383 : seedBlock 2 488 := by decide +kernel
  have b11384 : seedBlock 2 492 := by decide +kernel
  have b11385 : seedBlock 3 488 := joinBlocks b11383 b11384
  have b11386 : seedBlock 4 480 := joinBlocks b11382 b11385
  have b11387 : seedBlock 2 496 := by decide +kernel
  have b11388 : edgeBlock 12 1019 6 0 := by decide +kernel
  have b11389 : edgeBlock 12 1019 6 64 := by decide +kernel
  have b11390 : edgeBlock 12 1019 7 0 := joinBlocks b11388 b11389
  have b11391 : passed 13 1019 := fromEdges (by decide +kernel) b11390
  exact ⟨b11370, b11381, b11386, b11387, b11391⟩

set_option maxHeartbeats 0 in
private theorem grp356 : seedBlock 9 0 ∧ seedBlock 5 512 ∧ seedBlock 4 544 ∧ seedBlock 4 560 := by
  have b11392 : seedBlock 0 500 := seedFromChild grp355.2.2.2.2
  have b11393 : seedBlock 0 501 := by decide +kernel
  have b11394 : seedBlock 1 500 := joinBlocks b11392 b11393
  have b11395 : seedBlock 1 502 := by decide +kernel
  have b11396 : seedBlock 2 500 := joinBlocks b11394 b11395
  have b11397 : seedBlock 3 496 := joinBlocks grp355.2.2.2.1 b11396
  have b11398 : seedBlock 2 504 := by decide +kernel
  have b11399 : seedBlock 2 508 := by decide +kernel
  have b11400 : seedBlock 3 504 := joinBlocks b11398 b11399
  have b11401 : seedBlock 4 496 := joinBlocks b11397 b11400
  have b11402 : seedBlock 5 480 := joinBlocks grp355.2.2.1 b11401
  have b11403 : seedBlock 6 448 := joinBlocks grp355.2.1 b11402
  have b11404 : seedBlock 7 384 := joinBlocks grp355.1 b11403
  have b11405 : seedBlock 8 256 := joinBlocks grp352.1 b11404
  have b11406 : seedBlock 9 0 := joinBlocks grp339.1 b11405
  have b11407 : seedBlock 3 512 := by decide +kernel
  have b11408 : seedBlock 3 520 := by decide +kernel
  have b11409 : seedBlock 4 512 := joinBlocks b11407 b11408
  have b11410 : seedBlock 3 528 := by decide +kernel
  have b11411 : seedBlock 2 536 := by decide +kernel
  have b11412 : seedBlock 2 540 := by decide +kernel
  have b11413 : seedBlock 3 536 := joinBlocks b11411 b11412
  have b11414 : seedBlock 4 528 := joinBlocks b11410 b11413
  have b11415 : seedBlock 5 512 := joinBlocks b11409 b11414
  have b11416 : seedBlock 2 544 := by decide +kernel
  have b11417 : seedBlock 2 548 := by decide +kernel
  have b11418 : seedBlock 3 544 := joinBlocks b11416 b11417
  have b11419 : seedBlock 3 552 := by decide +kernel
  have b11420 : seedBlock 4 544 := joinBlocks b11418 b11419
  have b11421 : seedBlock 3 560 := by decide +kernel
  have b11422 : seedBlock 3 568 := by decide +kernel
  have b11423 : seedBlock 4 560 := joinBlocks b11421 b11422
  exact ⟨b11406, b11415, b11420, b11423⟩

set_option maxHeartbeats 0 in
private theorem grp357 : seedBlock 7 512 ∧ seedBlock 5 640 ∧ seedBlock 3 672 := by
  have b11424 : seedBlock 5 544 := joinBlocks grp356.2.2.1 grp356.2.2.2
  have b11425 : seedBlock 6 512 := joinBlocks grp356.2.1 b11424
  have b11426 : seedBlock 3 576 := by decide +kernel
  have b11427 : seedBlock 2 584 := by decide +kernel
  have b11428 : seedBlock 2 588 := by decide +kernel
  have b11429 : seedBlock 3 584 := joinBlocks b11427 b11428
  have b11430 : seedBlock 4 576 := joinBlocks b11426 b11429
  have b11431 : seedBlock 3 592 := by decide +kernel
  have b11432 : seedBlock 2 600 := by decide +kernel
  have b11433 : seedBlock 1 604 := by decide +kernel
  have b11434 : seedBlock 1 606 := by decide +kernel
  have b11435 : seedBlock 2 604 := joinBlocks b11433 b11434
  have b11436 : seedBlock 3 600 := joinBlocks b11432 b11435
  have b11437 : seedBlock 4 592 := joinBlocks b11431 b11436
  have b11438 : seedBlock 5 576 := joinBlocks b11430 b11437
  have b11439 : seedBlock 4 608 := by decide +kernel
  have b11440 : seedBlock 3 624 := by decide +kernel
  have b11441 : seedBlock 2 632 := by decide +kernel
  have b11442 : seedBlock 2 636 := by decide +kernel
  have b11443 : seedBlock 3 632 := joinBlocks b11441 b11442
  have b11444 : seedBlock 4 624 := joinBlocks b11440 b11443
  have b11445 : seedBlock 5 608 := joinBlocks b11439 b11444
  have b11446 : seedBlock 6 576 := joinBlocks b11438 b11445
  have b11447 : seedBlock 7 512 := joinBlocks b11425 b11446
  have b11448 : seedBlock 2 640 := by decide +kernel
  have b11449 : seedBlock 2 644 := by decide +kernel
  have b11450 : seedBlock 3 640 := joinBlocks b11448 b11449
  have b11451 : seedBlock 3 648 := by decide +kernel
  have b11452 : seedBlock 4 640 := joinBlocks b11450 b11451
  have b11453 : seedBlock 4 656 := by decide +kernel
  have b11454 : seedBlock 5 640 := joinBlocks b11452 b11453
  have b11455 : seedBlock 3 672 := by decide +kernel
  exact ⟨b11447, b11454, b11455⟩

set_option maxHeartbeats 0 in
private theorem grp358 : seedBlock 8 512 := by
  have b11456 : seedBlock 3 680 := by decide +kernel
  have b11457 : seedBlock 4 672 := joinBlocks grp357.2.2 b11456
  have b11458 : seedBlock 2 688 := by decide +kernel
  have b11459 : seedBlock 2 692 := by decide +kernel
  have b11460 : seedBlock 3 688 := joinBlocks b11458 b11459
  have b11461 : seedBlock 3 696 := by decide +kernel
  have b11462 : seedBlock 4 688 := joinBlocks b11460 b11461
  have b11463 : seedBlock 5 672 := joinBlocks b11457 b11462
  have b11464 : seedBlock 6 640 := joinBlocks grp357.2.1 b11463
  have b11465 : seedBlock 2 704 := by decide +kernel
  have b11466 : seedBlock 2 708 := by decide +kernel
  have b11467 : seedBlock 3 704 := joinBlocks b11465 b11466
  have b11468 : seedBlock 3 712 := by decide +kernel
  have b11469 : seedBlock 4 704 := joinBlocks b11467 b11468
  have b11470 : seedBlock 3 720 := by decide +kernel
  have b11471 : seedBlock 2 728 := by decide +kernel
  have b11472 : seedBlock 1 732 := by decide +kernel
  have b11473 : seedBlock 1 734 := by decide +kernel
  have b11474 : seedBlock 2 732 := joinBlocks b11472 b11473
  have b11475 : seedBlock 3 728 := joinBlocks b11471 b11474
  have b11476 : seedBlock 4 720 := joinBlocks b11470 b11475
  have b11477 : seedBlock 5 704 := joinBlocks b11469 b11476
  have b11478 : seedBlock 3 736 := by decide +kernel
  have b11479 : seedBlock 3 744 := by decide +kernel
  have b11480 : seedBlock 4 736 := joinBlocks b11478 b11479
  have b11481 : seedBlock 3 752 := by decide +kernel
  have b11482 : seedBlock 3 760 := by decide +kernel
  have b11483 : seedBlock 4 752 := joinBlocks b11481 b11482
  have b11484 : seedBlock 5 736 := joinBlocks b11480 b11483
  have b11485 : seedBlock 6 704 := joinBlocks b11477 b11484
  have b11486 : seedBlock 7 640 := joinBlocks b11464 b11485
  have b11487 : seedBlock 8 512 := joinBlocks grp357.1 b11486
  exact b11487

set_option maxHeartbeats 0 in
private theorem grp359 : seedBlock 7 768 ∧ seedBlock 5 896 ∧ seedBlock 4 928 ∧ seedBlock 4 944 := by
  have b11488 : seedBlock 2 768 := by decide +kernel
  have b11489 : seedBlock 2 772 := by decide +kernel
  have b11490 : seedBlock 3 768 := joinBlocks b11488 b11489
  have b11491 : seedBlock 3 776 := by decide +kernel
  have b11492 : seedBlock 4 768 := joinBlocks b11490 b11491
  have b11493 : seedBlock 3 784 := by decide +kernel
  have b11494 : seedBlock 2 792 := by decide +kernel
  have b11495 : seedBlock 2 796 := by decide +kernel
  have b11496 : seedBlock 3 792 := joinBlocks b11494 b11495
  have b11497 : seedBlock 4 784 := joinBlocks b11493 b11496
  have b11498 : seedBlock 5 768 := joinBlocks b11492 b11497
  have b11499 : seedBlock 3 800 := by decide +kernel
  have b11500 : seedBlock 3 808 := by decide +kernel
  have b11501 : seedBlock 4 800 := joinBlocks b11499 b11500
  have b11502 : seedBlock 4 816 := by decide +kernel
  have b11503 : seedBlock 5 800 := joinBlocks b11501 b11502
  have b11504 : seedBlock 6 768 := joinBlocks b11498 b11503
  have b11505 : seedBlock 3 832 := by decide +kernel
  have b11506 : seedBlock 3 840 := by decide +kernel
  have b11507 : seedBlock 4 832 := joinBlocks b11505 b11506
  have b11508 : seedBlock 4 848 := by decide +kernel
  have b11509 : seedBlock 5 832 := joinBlocks b11507 b11508
  have b11510 : seedBlock 4 864 := by decide +kernel
  have b11511 : seedBlock 4 880 := by decide +kernel
  have b11512 : seedBlock 5 864 := joinBlocks b11510 b11511
  have b11513 : seedBlock 6 832 := joinBlocks b11509 b11512
  have b11514 : seedBlock 7 768 := joinBlocks b11504 b11513
  have b11515 : seedBlock 4 896 := by decide +kernel
  have b11516 : seedBlock 4 912 := by decide +kernel
  have b11517 : seedBlock 5 896 := joinBlocks b11515 b11516
  have b11518 : seedBlock 4 928 := by decide +kernel
  have b11519 : seedBlock 4 944 := by decide +kernel
  exact ⟨b11514, b11517, b11518, b11519⟩

set_option maxHeartbeats 0 in
private theorem grp360 : seedBlock 10 0 ∧ seedBlock 7 1024 ∧ seedBlock 4 1152 ∧ seedBlock 4 1168 := by
  have b11520 : seedBlock 5 928 := joinBlocks grp359.2.2.1 grp359.2.2.2
  have b11521 : seedBlock 6 896 := joinBlocks grp359.2.1 b11520
  have b11522 : seedBlock 5 960 := by decide +kernel
  have b11523 : seedBlock 4 992 := by decide +kernel
  have b11524 : seedBlock 4 1008 := by decide +kernel
  have b11525 : seedBlock 5 992 := joinBlocks b11523 b11524
  have b11526 : seedBlock 6 960 := joinBlocks b11522 b11525
  have b11527 : seedBlock 7 896 := joinBlocks b11521 b11526
  have b11528 : seedBlock 8 768 := joinBlocks grp359.1 b11527
  have b11529 : seedBlock 9 512 := joinBlocks grp358 b11528
  have b11530 : seedBlock 10 0 := joinBlocks grp356.1 b11529
  have b11531 : seedBlock 4 1024 := by decide +kernel
  have b11532 : seedBlock 4 1040 := by decide +kernel
  have b11533 : seedBlock 5 1024 := joinBlocks b11531 b11532
  have b11534 : seedBlock 3 1056 := by decide +kernel
  have b11535 : seedBlock 3 1064 := by decide +kernel
  have b11536 : seedBlock 4 1056 := joinBlocks b11534 b11535
  have b11537 : seedBlock 4 1072 := by decide +kernel
  have b11538 : seedBlock 5 1056 := joinBlocks b11536 b11537
  have b11539 : seedBlock 6 1024 := joinBlocks b11533 b11538
  have b11540 : seedBlock 3 1088 := by decide +kernel
  have b11541 : seedBlock 3 1096 := by decide +kernel
  have b11542 : seedBlock 4 1088 := joinBlocks b11540 b11541
  have b11543 : seedBlock 4 1104 := by decide +kernel
  have b11544 : seedBlock 5 1088 := joinBlocks b11542 b11543
  have b11545 : seedBlock 4 1120 := by decide +kernel
  have b11546 : seedBlock 4 1136 := by decide +kernel
  have b11547 : seedBlock 5 1120 := joinBlocks b11545 b11546
  have b11548 : seedBlock 6 1088 := joinBlocks b11544 b11547
  have b11549 : seedBlock 7 1024 := joinBlocks b11539 b11548
  have b11550 : seedBlock 4 1152 := by decide +kernel
  have b11551 : seedBlock 4 1168 := by decide +kernel
  exact ⟨b11530, b11549, b11550, b11551⟩

set_option maxHeartbeats 0 in
private theorem grp361 : seedBlock 8 1024 ∧ seedBlock 7 1280 ∧ seedBlock 6 1408 ∧ seedBlock 5 1472 ∧ seedBlock 5 1504 := by
  have b11552 : seedBlock 5 1152 := joinBlocks grp360.2.2.1 grp360.2.2.2
  have b11553 : seedBlock 4 1184 := by decide +kernel
  have b11554 : seedBlock 4 1200 := by decide +kernel
  have b11555 : seedBlock 5 1184 := joinBlocks b11553 b11554
  have b11556 : seedBlock 6 1152 := joinBlocks b11552 b11555
  have b11557 : seedBlock 5 1216 := by decide +kernel
  have b11558 : seedBlock 5 1248 := by decide +kernel
  have b11559 : seedBlock 6 1216 := joinBlocks b11557 b11558
  have b11560 : seedBlock 7 1152 := joinBlocks b11556 b11559
  have b11561 : seedBlock 8 1024 := joinBlocks grp360.2.1 b11560
  have b11562 : seedBlock 4 1280 := by decide +kernel
  have b11563 : seedBlock 4 1296 := by decide +kernel
  have b11564 : seedBlock 5 1280 := joinBlocks b11562 b11563
  have b11565 : seedBlock 4 1312 := by decide +kernel
  have b11566 : seedBlock 4 1328 := by decide +kernel
  have b11567 : seedBlock 5 1312 := joinBlocks b11565 b11566
  have b11568 : seedBlock 6 1280 := joinBlocks b11564 b11567
  have b11569 : seedBlock 4 1344 := by decide +kernel
  have b11570 : seedBlock 4 1360 := by decide +kernel
  have b11571 : seedBlock 5 1344 := joinBlocks b11569 b11570
  have b11572 : seedBlock 4 1376 := by decide +kernel
  have b11573 : seedBlock 4 1392 := by decide +kernel
  have b11574 : seedBlock 5 1376 := joinBlocks b11572 b11573
  have b11575 : seedBlock 6 1344 := joinBlocks b11571 b11574
  have b11576 : seedBlock 7 1280 := joinBlocks b11568 b11575
  have b11577 : seedBlock 5 1408 := by decide +kernel
  have b11578 : seedBlock 5 1440 := by decide +kernel
  have b11579 : seedBlock 6 1408 := joinBlocks b11577 b11578
  have b11580 : seedBlock 4 1472 := by decide +kernel
  have b11581 : seedBlock 4 1488 := by decide +kernel
  have b11582 : seedBlock 5 1472 := joinBlocks b11580 b11581
  have b11583 : seedBlock 5 1504 := by decide +kernel
  exact ⟨b11561, b11576, b11579, b11582, b11583⟩

set_option maxHeartbeats 0 in
private theorem grp362 : seedBlock 9 1024 ∧ seedBlock 8 1536 ∧ seedBlock 8 1792 := by
  have b11584 : seedBlock 6 1472 := joinBlocks grp361.2.2.2.1 grp361.2.2.2.2
  have b11585 : seedBlock 7 1408 := joinBlocks grp361.2.2.1 b11584
  have b11586 : seedBlock 8 1280 := joinBlocks grp361.2.1 b11585
  have b11587 : seedBlock 9 1024 := joinBlocks grp361.1 b11586
  have b11588 : seedBlock 5 1536 := by decide +kernel
  have b11589 : seedBlock 5 1568 := by decide +kernel
  have b11590 : seedBlock 6 1536 := joinBlocks b11588 b11589
  have b11591 : seedBlock 5 1600 := by decide +kernel
  have b11592 : seedBlock 5 1632 := by decide +kernel
  have b11593 : seedBlock 6 1600 := joinBlocks b11591 b11592
  have b11594 : seedBlock 7 1536 := joinBlocks b11590 b11593
  have b11595 : seedBlock 5 1664 := by decide +kernel
  have b11596 : seedBlock 5 1696 := by decide +kernel
  have b11597 : seedBlock 6 1664 := joinBlocks b11595 b11596
  have b11598 : seedBlock 5 1728 := by decide +kernel
  have b11599 : seedBlock 5 1760 := by decide +kernel
  have b11600 : seedBlock 6 1728 := joinBlocks b11598 b11599
  have b11601 : seedBlock 7 1664 := joinBlocks b11597 b11600
  have b11602 : seedBlock 8 1536 := joinBlocks b11594 b11601
  have b11603 : seedBlock 5 1792 := by decide +kernel
  have b11604 : seedBlock 5 1824 := by decide +kernel
  have b11605 : seedBlock 6 1792 := joinBlocks b11603 b11604
  have b11606 : seedBlock 6 1856 := by decide +kernel
  have b11607 : seedBlock 7 1792 := joinBlocks b11605 b11606
  have b11608 : seedBlock 5 1920 := by decide +kernel
  have b11609 : seedBlock 5 1952 := by decide +kernel
  have b11610 : seedBlock 6 1920 := joinBlocks b11608 b11609
  have b11611 : seedBlock 5 1984 := by decide +kernel
  have b11612 : seedBlock 5 2016 := by decide +kernel
  have b11613 : seedBlock 6 1984 := joinBlocks b11611 b11612
  have b11614 : seedBlock 7 1920 := joinBlocks b11610 b11613
  have b11615 : seedBlock 8 1792 := joinBlocks b11607 b11614
  exact ⟨b11587, b11602, b11615⟩

set_option maxHeartbeats 0 in
private theorem grp363 : seedBlock 11 0 ∧ seedBlock 9 2048 ∧ seedBlock 8 2560 ∧ seedBlock 7 2816 := by
  have b11616 : seedBlock 9 1536 := joinBlocks grp362.2.1 grp362.2.2
  have b11617 : seedBlock 10 1024 := joinBlocks grp362.1 b11616
  have b11618 : seedBlock 11 0 := joinBlocks grp360.1 b11617
  have b11619 : seedBlock 5 2048 := by decide +kernel
  have b11620 : seedBlock 5 2080 := by decide +kernel
  have b11621 : seedBlock 6 2048 := joinBlocks b11619 b11620
  have b11622 : seedBlock 5 2112 := by decide +kernel
  have b11623 : seedBlock 5 2144 := by decide +kernel
  have b11624 : seedBlock 6 2112 := joinBlocks b11622 b11623
  have b11625 : seedBlock 7 2048 := joinBlocks b11621 b11624
  have b11626 : seedBlock 6 2176 := by decide +kernel
  have b11627 : seedBlock 6 2240 := by decide +kernel
  have b11628 : seedBlock 7 2176 := joinBlocks b11626 b11627
  have b11629 : seedBlock 8 2048 := joinBlocks b11625 b11628
  have b11630 : seedBlock 6 2304 := by decide +kernel
  have b11631 : seedBlock 6 2368 := by decide +kernel
  have b11632 : seedBlock 7 2304 := joinBlocks b11630 b11631
  have b11633 : seedBlock 6 2432 := by decide +kernel
  have b11634 : seedBlock 6 2496 := by decide +kernel
  have b11635 : seedBlock 7 2432 := joinBlocks b11633 b11634
  have b11636 : seedBlock 8 2304 := joinBlocks b11632 b11635
  have b11637 : seedBlock 9 2048 := joinBlocks b11629 b11636
  have b11638 : seedBlock 6 2560 := by decide +kernel
  have b11639 : seedBlock 6 2624 := by decide +kernel
  have b11640 : seedBlock 7 2560 := joinBlocks b11638 b11639
  have b11641 : seedBlock 6 2688 := by decide +kernel
  have b11642 : seedBlock 6 2752 := by decide +kernel
  have b11643 : seedBlock 7 2688 := joinBlocks b11641 b11642
  have b11644 : seedBlock 8 2560 := joinBlocks b11640 b11643
  have b11645 : seedBlock 6 2816 := by decide +kernel
  have b11646 : seedBlock 6 2880 := by decide +kernel
  have b11647 : seedBlock 7 2816 := joinBlocks b11645 b11646
  exact ⟨b11618, b11637, b11644, b11647⟩

set_option maxHeartbeats 0 in
private theorem grp364 : seedBlock 12 0 ∧ seedBlock 8 4096 ∧ seedBlock 7 4352 ∧ seedBlock 7 4480 := by
  have b11648 : seedBlock 6 2944 := by decide +kernel
  have b11649 : seedBlock 6 3008 := by decide +kernel
  have b11650 : seedBlock 7 2944 := joinBlocks b11648 b11649
  have b11651 : seedBlock 8 2816 := joinBlocks grp363.2.2.2 b11650
  have b11652 : seedBlock 9 2560 := joinBlocks grp363.2.2.1 b11651
  have b11653 : seedBlock 10 2048 := joinBlocks grp363.2.1 b11652
  have b11654 : seedBlock 6 3072 := by decide +kernel
  have b11655 : seedBlock 6 3136 := by decide +kernel
  have b11656 : seedBlock 7 3072 := joinBlocks b11654 b11655
  have b11657 : seedBlock 7 3200 := by decide +kernel
  have b11658 : seedBlock 8 3072 := joinBlocks b11656 b11657
  have b11659 : seedBlock 6 3328 := by decide +kernel
  have b11660 : seedBlock 6 3392 := by decide +kernel
  have b11661 : seedBlock 7 3328 := joinBlocks b11659 b11660
  have b11662 : seedBlock 7 3456 := by decide +kernel
  have b11663 : seedBlock 8 3328 := joinBlocks b11661 b11662
  have b11664 : seedBlock 9 3072 := joinBlocks b11658 b11663
  have b11665 : seedBlock 7 3584 := by decide +kernel
  have b11666 : seedBlock 7 3712 := by decide +kernel
  have b11667 : seedBlock 8 3584 := joinBlocks b11665 b11666
  have b11668 : seedBlock 7 3840 := by decide +kernel
  have b11669 : seedBlock 7 3968 := by decide +kernel
  have b11670 : seedBlock 8 3840 := joinBlocks b11668 b11669
  have b11671 : seedBlock 9 3584 := joinBlocks b11667 b11670
  have b11672 : seedBlock 10 3072 := joinBlocks b11664 b11671
  have b11673 : seedBlock 11 2048 := joinBlocks b11653 b11672
  have b11674 : seedBlock 12 0 := joinBlocks grp363.1 b11673
  have b11675 : seedBlock 7 4096 := by decide +kernel
  have b11676 : seedBlock 7 4224 := by decide +kernel
  have b11677 : seedBlock 8 4096 := joinBlocks b11675 b11676
  have b11678 : seedBlock 7 4352 := by decide +kernel
  have b11679 : seedBlock 7 4480 := by decide +kernel
  exact ⟨b11674, b11677, b11678, b11679⟩

set_option maxHeartbeats 0 in
private theorem grp365 : seedBlock 11 4096 ∧ seedBlock 9 6144 ∧ seedBlock 8 6656 := by
  have b11680 : seedBlock 8 4352 := joinBlocks grp364.2.2.1 grp364.2.2.2
  have b11681 : seedBlock 9 4096 := joinBlocks grp364.2.1 b11680
  have b11682 : seedBlock 7 4608 := by decide +kernel
  have b11683 : seedBlock 7 4736 := by decide +kernel
  have b11684 : seedBlock 8 4608 := joinBlocks b11682 b11683
  have b11685 : seedBlock 7 4864 := by decide +kernel
  have b11686 : seedBlock 7 4992 := by decide +kernel
  have b11687 : seedBlock 8 4864 := joinBlocks b11685 b11686
  have b11688 : seedBlock 9 4608 := joinBlocks b11684 b11687
  have b11689 : seedBlock 10 4096 := joinBlocks b11681 b11688
  have b11690 : seedBlock 7 5120 := by decide +kernel
  have b11691 : seedBlock 7 5248 := by decide +kernel
  have b11692 : seedBlock 8 5120 := joinBlocks b11690 b11691
  have b11693 : seedBlock 7 5376 := by decide +kernel
  have b11694 : seedBlock 7 5504 := by decide +kernel
  have b11695 : seedBlock 8 5376 := joinBlocks b11693 b11694
  have b11696 : seedBlock 9 5120 := joinBlocks b11692 b11695
  have b11697 : seedBlock 7 5632 := by decide +kernel
  have b11698 : seedBlock 7 5760 := by decide +kernel
  have b11699 : seedBlock 8 5632 := joinBlocks b11697 b11698
  have b11700 : seedBlock 7 5888 := by decide +kernel
  have b11701 : seedBlock 7 6016 := by decide +kernel
  have b11702 : seedBlock 8 5888 := joinBlocks b11700 b11701
  have b11703 : seedBlock 9 5632 := joinBlocks b11699 b11702
  have b11704 : seedBlock 10 5120 := joinBlocks b11696 b11703
  have b11705 : seedBlock 11 4096 := joinBlocks b11689 b11704
  have b11706 : seedBlock 7 6144 := by decide +kernel
  have b11707 : seedBlock 7 6272 := by decide +kernel
  have b11708 : seedBlock 8 6144 := joinBlocks b11706 b11707
  have b11709 : seedBlock 8 6400 := by decide +kernel
  have b11710 : seedBlock 9 6144 := joinBlocks b11708 b11709
  have b11711 : seedBlock 8 6656 := by decide +kernel
  exact ⟨b11705, b11710, b11711⟩

set_option maxHeartbeats 0 in
private theorem grp366 : seedBlock 13 0 ∧ seedBlock 11 8192 ∧ seedBlock 9 10240 ∧ seedBlock 8 10752 := by
  have b11712 : seedBlock 8 6912 := by decide +kernel
  have b11713 : seedBlock 9 6656 := joinBlocks grp365.2.2 b11712
  have b11714 : seedBlock 10 6144 := joinBlocks grp365.2.1 b11713
  have b11715 : seedBlock 8 7168 := by decide +kernel
  have b11716 : seedBlock 8 7424 := by decide +kernel
  have b11717 : seedBlock 9 7168 := joinBlocks b11715 b11716
  have b11718 : seedBlock 8 7680 := by decide +kernel
  have b11719 : seedBlock 8 7936 := by decide +kernel
  have b11720 : seedBlock 9 7680 := joinBlocks b11718 b11719
  have b11721 : seedBlock 10 7168 := joinBlocks b11717 b11720
  have b11722 : seedBlock 11 6144 := joinBlocks b11714 b11721
  have b11723 : seedBlock 12 4096 := joinBlocks grp365.1 b11722
  have b11724 : seedBlock 13 0 := joinBlocks grp364.1 b11723
  have b11725 : seedBlock 8 8192 := by decide +kernel
  have b11726 : seedBlock 8 8448 := by decide +kernel
  have b11727 : seedBlock 9 8192 := joinBlocks b11725 b11726
  have b11728 : seedBlock 8 8704 := by decide +kernel
  have b11729 : seedBlock 8 8960 := by decide +kernel
  have b11730 : seedBlock 9 8704 := joinBlocks b11728 b11729
  have b11731 : seedBlock 10 8192 := joinBlocks b11727 b11730
  have b11732 : seedBlock 8 9216 := by decide +kernel
  have b11733 : seedBlock 8 9472 := by decide +kernel
  have b11734 : seedBlock 9 9216 := joinBlocks b11732 b11733
  have b11735 : seedBlock 8 9728 := by decide +kernel
  have b11736 : seedBlock 8 9984 := by decide +kernel
  have b11737 : seedBlock 9 9728 := joinBlocks b11735 b11736
  have b11738 : seedBlock 10 9216 := joinBlocks b11734 b11737
  have b11739 : seedBlock 11 8192 := joinBlocks b11731 b11738
  have b11740 : seedBlock 8 10240 := by decide +kernel
  have b11741 : seedBlock 8 10496 := by decide +kernel
  have b11742 : seedBlock 9 10240 := joinBlocks b11740 b11741
  have b11743 : seedBlock 8 10752 := by decide +kernel
  exact ⟨b11724, b11739, b11742, b11743⟩

set_option maxHeartbeats 0 in
private theorem grp367 : seedBlock 14 0 ∧ seedBlock 10 16384 ∧ seedBlock 9 17408 ∧ seedBlock 9 17920 := by
  have b11744 : seedBlock 8 11008 := by decide +kernel
  have b11745 : seedBlock 9 10752 := joinBlocks grp366.2.2.2 b11744
  have b11746 : seedBlock 10 10240 := joinBlocks grp366.2.2.1 b11745
  have b11747 : seedBlock 8 11264 := by decide +kernel
  have b11748 : seedBlock 8 11520 := by decide +kernel
  have b11749 : seedBlock 9 11264 := joinBlocks b11747 b11748
  have b11750 : seedBlock 9 11776 := by decide +kernel
  have b11751 : seedBlock 10 11264 := joinBlocks b11749 b11750
  have b11752 : seedBlock 11 10240 := joinBlocks b11746 b11751
  have b11753 : seedBlock 12 8192 := joinBlocks grp366.2.1 b11752
  have b11754 : seedBlock 9 12288 := by decide +kernel
  have b11755 : seedBlock 9 12800 := by decide +kernel
  have b11756 : seedBlock 10 12288 := joinBlocks b11754 b11755
  have b11757 : seedBlock 9 13312 := by decide +kernel
  have b11758 : seedBlock 9 13824 := by decide +kernel
  have b11759 : seedBlock 10 13312 := joinBlocks b11757 b11758
  have b11760 : seedBlock 11 12288 := joinBlocks b11756 b11759
  have b11761 : seedBlock 9 14336 := by decide +kernel
  have b11762 : seedBlock 9 14848 := by decide +kernel
  have b11763 : seedBlock 10 14336 := joinBlocks b11761 b11762
  have b11764 : seedBlock 9 15360 := by decide +kernel
  have b11765 : seedBlock 9 15872 := by decide +kernel
  have b11766 : seedBlock 10 15360 := joinBlocks b11764 b11765
  have b11767 : seedBlock 11 14336 := joinBlocks b11763 b11766
  have b11768 : seedBlock 12 12288 := joinBlocks b11760 b11767
  have b11769 : seedBlock 13 8192 := joinBlocks b11753 b11768
  have b11770 : seedBlock 14 0 := joinBlocks grp366.1 b11769
  have b11771 : seedBlock 9 16384 := by decide +kernel
  have b11772 : seedBlock 9 16896 := by decide +kernel
  have b11773 : seedBlock 10 16384 := joinBlocks b11771 b11772
  have b11774 : seedBlock 9 17408 := by decide +kernel
  have b11775 : seedBlock 9 17920 := by decide +kernel
  exact ⟨b11770, b11773, b11774, b11775⟩

set_option maxHeartbeats 0 in
private theorem grp368 : seedBlock 13 16384 ∧ seedBlock 10 24576 ∧ seedBlock 10 25600 := by
  have b11776 : seedBlock 10 17408 := joinBlocks grp367.2.2.1 grp367.2.2.2
  have b11777 : seedBlock 11 16384 := joinBlocks grp367.2.1 b11776
  have b11778 : seedBlock 9 18432 := by decide +kernel
  have b11779 : seedBlock 9 18944 := by decide +kernel
  have b11780 : seedBlock 10 18432 := joinBlocks b11778 b11779
  have b11781 : seedBlock 9 19456 := by decide +kernel
  have b11782 : seedBlock 9 19968 := by decide +kernel
  have b11783 : seedBlock 10 19456 := joinBlocks b11781 b11782
  have b11784 : seedBlock 11 18432 := joinBlocks b11780 b11783
  have b11785 : seedBlock 12 16384 := joinBlocks b11777 b11784
  have b11786 : seedBlock 9 20480 := by decide +kernel
  have b11787 : seedBlock 9 20992 := by decide +kernel
  have b11788 : seedBlock 10 20480 := joinBlocks b11786 b11787
  have b11789 : seedBlock 9 21504 := by decide +kernel
  have b11790 : seedBlock 9 22016 := by decide +kernel
  have b11791 : seedBlock 10 21504 := joinBlocks b11789 b11790
  have b11792 : seedBlock 11 20480 := joinBlocks b11788 b11791
  have b11793 : seedBlock 9 22528 := by decide +kernel
  have b11794 : seedBlock 9 23040 := by decide +kernel
  have b11795 : seedBlock 10 22528 := joinBlocks b11793 b11794
  have b11796 : seedBlock 9 23552 := by decide +kernel
  have b11797 : seedBlock 9 24064 := by decide +kernel
  have b11798 : seedBlock 10 23552 := joinBlocks b11796 b11797
  have b11799 : seedBlock 11 22528 := joinBlocks b11795 b11798
  have b11800 : seedBlock 12 20480 := joinBlocks b11792 b11799
  have b11801 : seedBlock 13 16384 := joinBlocks b11785 b11800
  have b11802 : seedBlock 9 24576 := by decide +kernel
  have b11803 : seedBlock 9 25088 := by decide +kernel
  have b11804 : seedBlock 10 24576 := joinBlocks b11802 b11803
  have b11805 : seedBlock 9 25600 := by decide +kernel
  have b11806 : seedBlock 9 26112 := by decide +kernel
  have b11807 : seedBlock 10 25600 := joinBlocks b11805 b11806
  exact ⟨b11801, b11804, b11807⟩

set_option maxHeartbeats 0 in
private theorem grp369 : seedBlock 15 0 := by
  have b11808 : seedBlock 11 24576 := joinBlocks grp368.2.1 grp368.2.2
  have b11809 : seedBlock 10 26624 := by decide +kernel
  have b11810 : seedBlock 10 27648 := by decide +kernel
  have b11811 : seedBlock 11 26624 := joinBlocks b11809 b11810
  have b11812 : seedBlock 12 24576 := joinBlocks b11808 b11811
  have b11813 : seedBlock 10 28672 := by decide +kernel
  have b11814 : seedBlock 10 29696 := by decide +kernel
  have b11815 : seedBlock 11 28672 := joinBlocks b11813 b11814
  have b11816 : seedBlock 10 30720 := by decide +kernel
  have b11817 : seedBlock 10 31744 := by decide +kernel
  have b11818 : seedBlock 11 30720 := joinBlocks b11816 b11817
  have b11819 : seedBlock 12 28672 := joinBlocks b11815 b11818
  have b11820 : seedBlock 13 24576 := joinBlocks b11812 b11819
  have b11821 : seedBlock 14 16384 := joinBlocks grp368.1 b11820
  have b11822 : seedBlock 15 0 := joinBlocks grp367.1 b11821
  exact b11822

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 13) : passed 13 q :=
  seed_of_blocks grp369 q hp ho lo hi

end A235146Index14

namespace A235146Index14
open A235146Bridge A235146Chain OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 3920224684927) : A235145 k ≤ 13 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 3920224684926
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse48 leaf
    (fun n h => A235146WideReverse.reverse48_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 42 ≤ 48))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index14Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 14} 3920224684927 := by
  refine ⟨A235146RecordOrbits.N3920224684927.preperiod, ?_⟩
  intro k hk
  change A235145 k = 14 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega

end A235146Index14

#print axioms A235146Index14.minimum
#print axioms A235146Index14.smaller_preperiod
