import OMAStatements.S_oeis_a235146

/-! The least input of preperiod seventeen in A235145 is 1419724003673429.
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

/-- Reverse a seven-byte word, including leading zero padding. -/
def word56 (n : ℕ) : ℕ := byte n * 281474976710656 + word48 (n / 256)

def reverse56 (n : ℕ) : ℕ := word56 n >>> (55 - n.log2)

private theorem word56_eq (n : ℕ) : word56 n = fixed 56 n := by
  rw [word56, byte_eq, word48_eq, show 56 = 8 + 48 by decide, fixed_add 8 48]
  rfl

theorem reverse56_eq {n : ℕ} (h : n < 2^56) : reverse56 n = revbits n := by
  by_cases h0 : n = 0
  · subst n; decide +kernel
  let L := (Nat.digits 2 n).length
  have hL : L ≤ 56 := (Nat.digits_length_le_iff (by decide : 1 < 2) n).2 h
  have he : fixed L n = revbits n := by
    have t := fixed_digits (Nat.digits 2 n) (fun _ ha => Nat.digits_lt_base (by decide) ha)
    simpa only [L, revbits, Nat.ofDigits_digits] using t
  have hp : n / 2^L = 0 := Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b := 2) (m := n) (by decide))
  have hshift : 56 - L = 55 - n.log2 := by
    dsimp [L]
    rw [Nat.length_digits 2 n (by decide) h0, Nat.log2_eq_log_two]
    omega
  unfold reverse56
  rw [word56_eq, show 56 = L + (56-L) by omega, fixed_add, hp, fixed_zero, add_zero,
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

/-! Exact preperiods of input integers under the OEIS A235027 map.
The separate inverse search computes candidate record minima. -/

namespace A235146RecordOrbits
open OMA.S_oeis_a235146 Function

namespace N1419724003673429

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

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p347317 : Nat.Prime 347317 :=
  lucas 347317 2 [2, 2, 3, 103, 281] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p103 (primeCons p281 primeNil)))))

private theorem p5861 : Nat.Prime 5861 := by norm_num

private theorem p46889 : Nat.Prime 46889 :=
  lucas 46889 3 [2, 2, 2, 5861] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5861 primeNil))))

private theorem p375113 : Nat.Prime 375113 :=
  lucas 375113 3 [2, 2, 2, 46889] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p46889 primeNil))))

private theorem p2250679 : Nat.Prime 2250679 :=
  lucas 2250679 3 [2, 3, 375113] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p375113 primeNil)))

private theorem p300172446045313 : Nat.Prime 300172446045313 :=
  lucas 300172446045313 5 [2, 2, 2, 2, 2, 2, 2, 3, 347317, 2250679] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p347317 (primeCons p2250679 primeNil))))))))))

private theorem p2251 : Nat.Prime 2251 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p58171 : Nat.Prime 58171 :=
  lucas 58171 2 [2, 3, 5, 7, 277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p277 primeNil)))))

private theorem p18680578995703 : Nat.Prime 18680578995703 :=
  lucas 18680578995703 3 [2, 3, 13, 31, 59, 2251, 58171] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p31 (primeCons p59 (primeCons p2251 (primeCons p58171 primeNil)))))))

private theorem p1419724003673429 : Nat.Prime 1419724003673429 :=
  lucas 1419724003673429 2 [2, 2, 19, 18680578995703] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p18680578995703 primeNil))))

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

private theorem mapped300172446045313 : A235027 300172446045313 = 284027264499985 := by
  rw [A235146Bridge.map_prime p300172446045313, if_neg (by decide)]
  decide

private theorem mapped1419724003673429 : A235027 1419724003673429 = 1500862230226565 := by
  rw [A235146Bridge.map_prime p1419724003673429, if_neg (by decide)]
  decide

private theorem step0 : A235027 1419724003673429 = 1500862230226565 := by
  exact mapped1419724003673429

private theorem step1 : A235027 1500862230226565 = 1420136322499925 := by
  change A235027 (5*300172446045313) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped300172446045313]

private theorem step2 : A235027 1420136322499925 = 1274073022601275 := by
  change A235027 (5*5*56805452899997) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped56805452899997]

private theorem step3 : A235027 1274073022601275 = 1203882045425125 := by
  change A235027 (5*5*13*3920224684927) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped13, mapped3920224684927]

private theorem step4 : A235027 1203882045425125 = 1541817496886875 := by
  change A235027 (5*5*5*11*875550578491) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped11, mapped875550578491]

private theorem step5 : A235027 1541817496886875 = 1770439188409375 := by
  change A235027 (5*5*5*5*13*189762153463) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped13, mapped189762153463]

private theorem step6 : A235027 1770439188409375 = 1646507324678125 := by
  change A235027 (5*5*5*5*5*11*51503685481) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped11, mapped51503685481]

private theorem step7 : A235027 1646507324678125 = 1771015843953125 := by
  change A235027 (5*5*5*5*5*7*13*5789915867) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped5789915867]

private theorem step8 : A235027 1771015843953125 = 2014227833515625 := by
  change A235027 (5*5*5*5*5*5*7*11*11*133819379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped133819379]

private theorem step9 : A235027 2014227833515625 = 1771015923359375 := by
  change A235027 (5*5*5*5*5*5*5*7*13*13*21793843) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped21793843]

private theorem step10 : A235027 1771015923359375 = 2172038369921875 := by
  change A235027 (5*5*5*5*5*5*5*7*7*11*11*3823411) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped3823411]

private theorem step11 : A235027 2172038369921875 = 2044182555078125 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*13*13*671467) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped671467]

private theorem step12 : A235027 2044182555078125 = 5309689861328125 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*11*11*80239) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped80239]

private theorem step13 : A235027 5309689861328125 = 2694742080078125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*7*7*13*13*13*25253) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped25253]

private theorem step14 : A235027 2694742080078125 = 7570402861328125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*7*7*11*11*11*4231) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped4231]

private theorem step15 : A235027 7570402861328125 = 7085560302734375 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*7*7*13*13*13*19*379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped19, mapped379]

private theorem step16 : A235027 7085560302734375 = 10118751220703125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*5*5*7*7*11*11*11*89) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped89]

private theorem step17 : A235027 10118751220703125 = 7244786376953125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*5*5*7*7*7*11*13*13*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

private theorem step18 : A235027 7244786376953125 = 10118751220703125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*5*5*5*7*7*7*11*11*11*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

theorem preperiod : A235145 1419724003673429 = 17 := by
  have h0 : A235027^[0] 1419724003673429 = 1419724003673429 := rfl
  have h1 : A235027^[1] 1419724003673429 = 1500862230226565 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 1419724003673429 = 1420136322499925 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 1419724003673429 = 1274073022601275 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 1419724003673429 = 1203882045425125 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 1419724003673429 = 1541817496886875 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 1419724003673429 = 1770439188409375 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 1419724003673429 = 1646507324678125 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 1419724003673429 = 1771015843953125 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 1419724003673429 = 2014227833515625 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 1419724003673429 = 1771015923359375 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 1419724003673429 = 2172038369921875 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 1419724003673429 = 2044182555078125 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  have h13 : A235027^[13] 1419724003673429 = 5309689861328125 := by
    rw [show 13 = 12+1 by rfl, iterate_succ_apply', h12, step12]
  have h14 : A235027^[14] 1419724003673429 = 2694742080078125 := by
    rw [show 14 = 13+1 by rfl, iterate_succ_apply', h13, step13]
  have h15 : A235027^[15] 1419724003673429 = 7570402861328125 := by
    rw [show 15 = 14+1 by rfl, iterate_succ_apply', h14, step14]
  have h16 : A235027^[16] 1419724003673429 = 7085560302734375 := by
    rw [show 16 = 15+1 by rfl, iterate_succ_apply', h15, step15]
  have h17 : A235027^[17] 1419724003673429 = 10118751220703125 := by
    rw [show 17 = 16+1 by rfl, iterate_succ_apply', h16, step16]
  have h18 : A235027^[18] 1419724003673429 = 7244786376953125 := by
    rw [show 18 = 17+1 by rfl, iterate_succ_apply', h17, step17]
  have h19 : A235027^[19] 1419724003673429 = 10118751220703125 := by
    rw [show 19 = 18+1 by rfl, iterate_succ_apply', h18, step18]
  apply A235146Orbit.exact_preperiod (d := 16)
  · exact h19.trans h17.symm
  · change A235027^[18] 1419724003673429 ≠ A235027^[16] 1419724003673429
    rw [h18, h16]
    decide

theorem transformed : A056539 1419724003673429 = 1500862230226565 := by decide

end N1419724003673429

end A235146RecordOrbits

namespace A235146Index17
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

/-- After removing r nonlinear prime-factor steps from a 51-bit input,
the next composite reversal has at most 51-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 1419724003673428 else (2^(53-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(51-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index17

namespace A235146Index17
open A235146WideReverse

def candidates : List ℕ := [
  541400257418429, 599920958971307, 612827866171879, 618601983826181, 718543434973201,
  862968946437943, 992999116003247, 1127852034070889, 1148293046012789, 1193544697375913,
  1269944878214261, 1344771058668299]

def leaf (p : ℕ) : Bool := candidates.contains p

def stable (p : ℕ) : Bool :=
  let x := reverse56 p
  decide (x ≤ 997^2) && A235146SeedPrime.passes x

theorem stable_false {p : ℕ} (bound : p < 2^56) (bad : ¬ (OMA.S_oeis_a235146.revbits p).Prime) :
    stable p = false := by
  cases ok : stable p with
  | false => rfl
  | true =>
    change (decide (reverse56 p ≤ 997^2) && A235146SeedPrime.passes (reverse56 p)) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨small, accepted⟩ := ok
    apply False.elim <| bad ?_
    rw [← reverse56_eq bound]
    exact A235146SeedPrime.prime_of_passes (of_decide_eq_true small) accepted

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 16 || !possible p || stable p || scan reverse56 leaf 16 p

end A235146Index17

namespace A235146Index17
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(51-2*r)-1)/q - 3)/2
  i ≥ count || (let p := reverse56 (q*(2*i+5))
                p > cap r || !possible p || scan reverse56 leaf r p)

abbrev seedBlock (h a : ℕ) := allBlock seed h a = true
abbrev edgeBlock (r q h a : ℕ) := allBlock (edge r q) h a = true
abbrev passed (r q : ℕ) := scan reverse56 leaf r q = true

theorem joinBlocks {f : ℕ → Bool} {h a : ℕ}
    (left : allBlock f h a = true) (right : allBlock f h (a+2^h) = true) :
    allBlock f (h+1) a = true := by
  simp only [allBlock, left, right, Bool.and_self]

theorem fromChild {r q i p : ℕ} (eq : reverse56 (q*(2*i+5)) = p)
    (child : passed r p) : edgeBlock r q 0 i := by
  change scan reverse56 leaf r p = true at child
  simp [edgeBlock, allBlock, edge, eq, child]

theorem seedFromChild {i : ℕ} (child : passed 16 (2*i+19)) : seedBlock 0 i := by
  change scan reverse56 leaf 16 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(51-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 18 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 16) (bad : ¬ (OMA.S_oeis_a235146.revbits q).Prime) : passed 16 q := by
  have small : q ≤ 419430 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 18) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  have stableTest := stable_false (by omega : q < 2^56) bad
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp, stableTest] using result

end A235146Index17

namespace A235146Index17
open A235146Enumeration (of_allBefore)

open A235146StableSeed A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 16) :
    cap r < 2^(51-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 16) :
    cap (r+1) = (2^(51-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^51, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 16 → ¬ (revbits q).Prime →
      scan rev leaf 16 q = true)
    {p : ℕ} (chain : UnstableChain 16 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UnstableChain d p) (hd : d ≤ 16) (hpbound : p ≤ cap (16-d)) :
      scan rev leaf (16-d) p = true := by
    induction ch with
    | @base p hp hlo bad =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound bad
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 16-(d+1)
      have hrlt : r < 16 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(51-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(51-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 16-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(51-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(51-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index17

/-!
The terminal reverse-search frontier contains 12 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 16`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index17Leaves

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

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p359 : Nat.Prime 359 := by norm_num

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p653 : Nat.Prime 653 := by norm_num

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p991 : Nat.Prime 991 := by norm_num

private theorem p1097 : Nat.Prime 1097 := by norm_num

private theorem p1259 : Nat.Prime 1259 := by norm_num

private theorem p1543 : Nat.Prime 1543 := by norm_num

private theorem p1583 : Nat.Prime 1583 := by norm_num

private theorem p1721 : Nat.Prime 1721 := by norm_num

private theorem p2657 : Nat.Prime 2657 := by norm_num

private theorem p5591 : Nat.Prime 5591 := by norm_num

private theorem p6287 : Nat.Prime 6287 := by norm_num

private theorem p7541 : Nat.Prime 7541 := by norm_num

private theorem p9883 : Nat.Prime 9883 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p10739 : Nat.Prime 10739 :=
  lucas 10739 6 [2, 7, 13, 59] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p13 (primeCons p59 primeNil))))

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p13913 : Nat.Prime 13913 :=
  lucas 13913 3 [2, 2, 2, 37, 47] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p37 (primeCons p47 primeNil)))))

private theorem p29303 : Nat.Prime 29303 :=
  lucas 29303 7 [2, 7, 7, 13, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p13 (primeCons p23 primeNil)))))

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p33617 : Nat.Prime 33617 :=
  lucas 33617 3 [2, 2, 2, 2, 11, 191] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p191 primeNil))))))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p35521 : Nat.Prime 35521 :=
  lucas 35521 7 [2, 2, 2, 2, 2, 2, 3, 5, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p37 primeNil)))))))))

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p73063 : Nat.Prime 73063 :=
  lucas 73063 3 [2, 3, 3, 3, 3, 11, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p41 primeNil)))))))

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p114757 : Nat.Prime 114757 :=
  lucas 114757 2 [2, 2, 3, 73, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p73 (primeCons p131 primeNil)))))

private theorem p2221 : Nat.Prime 2221 := by norm_num

private theorem p182123 : Nat.Prime 182123 :=
  lucas 182123 2 [2, 41, 2221] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p41 (primeCons p2221 primeNil)))

private theorem p340859 : Nat.Prime 340859 :=
  lucas 340859 2 [2, 7, 97, 251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p97 (primeCons p251 primeNil))))

private theorem p114073 : Nat.Prime 114073 :=
  lucas 114073 5 [2, 2, 2, 3, 7, 7, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p97 primeNil)))))))

private theorem p456293 : Nat.Prime 456293 :=
  lucas 456293 2 [2, 2, 114073] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p114073 primeNil)))

private theorem p4993 : Nat.Prime 4993 := by norm_num

private theorem p659077 : Nat.Prime 659077 :=
  lucas 659077 6 [2, 2, 3, 11, 4993] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p4993 primeNil)))))

private theorem p165313 : Nat.Prime 165313 :=
  lucas 165313 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p41 primeNil))))))))))

private theorem p661253 : Nat.Prime 661253 :=
  lucas 661253 2 [2, 2, 165313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p165313 primeNil)))

private theorem p643 : Nat.Prime 643 := by norm_num

private theorem p160751 : Nat.Prime 160751 :=
  lucas 160751 13 [2, 5, 5, 5, 643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p643 primeNil)))))

private theorem p964507 : Nat.Prime 964507 :=
  lucas 964507 2 [2, 3, 160751] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p160751 primeNil)))

private theorem p5087 : Nat.Prime 5087 := by norm_num

private theorem p1505753 : Nat.Prime 1505753 :=
  lucas 1505753 3 [2, 2, 2, 37, 5087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p37 (primeCons p5087 primeNil)))))

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p5752489 : Nat.Prime 5752489 :=
  lucas 5752489 11 [2, 2, 2, 3, 7, 97, 353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p97 (primeCons p353 primeNil)))))))

private theorem p7517 : Nat.Prime 7517 := by norm_num

private theorem p11410807 : Nat.Prime 11410807 :=
  lucas 11410807 3 [2, 3, 11, 23, 7517] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p23 (primeCons p7517 primeNil)))))

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p1489 : Nat.Prime 1489 := by norm_num

private theorem p23005051 : Nat.Prime 23005051 :=
  lucas 23005051 3 [2, 3, 5, 5, 103, 1489] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p103 (primeCons p1489 primeNil))))))

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p20681 : Nat.Prime 20681 :=
  lucas 20681 3 [2, 2, 2, 5, 11, 47] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p11 (primeCons p47 primeNil))))))

private theorem p37473973 : Nat.Prime 37473973 :=
  lucas 37473973 5 [2, 2, 3, 151, 20681] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p151 (primeCons p20681 primeNil)))))

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p5749 : Nat.Prime 5749 := by norm_num

private theorem p3989807 : Nat.Prime 3989807 :=
  lucas 3989807 5 [2, 347, 5749] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p347 (primeCons p5749 primeNil)))

private theorem p55857299 : Nat.Prime 55857299 :=
  lucas 55857299 2 [2, 7, 3989807] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p3989807 primeNil)))

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p2801 : Nat.Prime 2801 := by norm_num

private theorem p58238393 : Nat.Prime 58238393 :=
  lucas 58238393 3 [2, 2, 2, 23, 113, 2801] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p113 (primeCons p2801 primeNil))))))

private theorem p1307 : Nat.Prime 1307 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p580632137 : Nat.Prime 580632137 :=
  lucas 580632137 3 [2, 2, 2, 7, 1307, 7933] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p1307 (primeCons p7933 primeNil))))))

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p8293 : Nat.Prime 8293 := by norm_num

private theorem p2570831 : Nat.Prime 2570831 :=
  lucas 2570831 7 [2, 5, 31, 8293] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p8293 primeNil))))

private theorem p724974343 : Nat.Prime 724974343 :=
  lucas 724974343 5 [2, 3, 47, 2570831] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p47 (primeCons p2570831 primeNil))))

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p1289 : Nat.Prime 1289 := by norm_num

private theorem p47156777 : Nat.Prime 47156777 :=
  lucas 47156777 3 [2, 2, 2, 17, 269, 1289] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p269 (primeCons p1289 primeNil))))))

private theorem p943135541 : Nat.Prime 943135541 :=
  lucas 943135541 3 [2, 2, 5, 47156777] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p47156777 primeNil))))

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p7213 : Nat.Prime 7213 := by norm_num

private theorem p25159577229271 : Nat.Prime 25159577229271 :=
  lucas 25159577229271 11 [2, 3, 3, 5, 11, 79, 103, 433, 7213] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p79 (primeCons p103 (primeCons p433 (primeCons p7213 primeNil)))))))))

private theorem p397 : Nat.Prime 397 := by norm_num

private theorem p15881 : Nat.Prime 15881 :=
  lucas 15881 3 [2, 2, 2, 5, 397] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p397 primeNil)))))

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p41647 : Nat.Prime 41647 :=
  lucas 41647 3 [2, 3, 11, 631] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p631 primeNil))))

private theorem p5663993 : Nat.Prime 5663993 :=
  lucas 5663993 3 [2, 2, 2, 17, 41647] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p41647 primeNil)))))

private theorem p41376941503181 : Nat.Prime 41376941503181 :=
  lucas 41376941503181 3 [2, 2, 5, 23, 15881, 5663993] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p23 (primeCons p15881 (primeCons p5663993 primeNil))))))

private theorem p2083 : Nat.Prime 2083 := by norm_num

private theorem p8689 : Nat.Prime 8689 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p162611 : Nat.Prime 162611 :=
  lucas 162611 2 [2, 5, 7, 23, 101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p23 (primeCons p101 primeNil)))))

private theorem p16955123749 : Nat.Prime 16955123749 :=
  lucas 16955123749 2 [2, 2, 3, 8689, 162611] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p8689 (primeCons p162611 primeNil)))))

private theorem p141270091076669 : Nat.Prime 141270091076669 :=
  lucas 141270091076669 2 [2, 2, 2083, 16955123749] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2083 (primeCons p16955123749 primeNil))))

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p6133 : Nat.Prime 6133 := by norm_num

private theorem p4967 : Nat.Prime 4967 := by norm_num

private theorem p238417 : Nat.Prime 238417 :=
  lucas 238417 5 [2, 2, 2, 2, 3, 4967] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p4967 primeNil))))))

private theorem p145492964792423 : Nat.Prime 145492964792423 :=
  lucas 145492964792423 5 [2, 13, 43, 89, 6133, 238417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p43 (primeCons p89 (primeCons p6133 (primeCons p238417 primeNil))))))

private theorem p727 : Nat.Prime 727 := by norm_num

private theorem p11117 : Nat.Prime 11117 :=
  lucas 11117 3 [2, 2, 7, 397] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p397 primeNil))))

private theorem p88937 : Nat.Prime 88937 :=
  lucas 88937 3 [2, 2, 2, 11117] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p11117 primeNil))))

private theorem p109392511 : Nat.Prime 109392511 :=
  lucas 109392511 3 [2, 3, 5, 41, 88937] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p41 (primeCons p88937 primeNil)))))

private theorem p2863020797893 : Nat.Prime 2863020797893 :=
  lucas 2863020797893 5 [2, 2, 3, 3, 727, 109392511] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p727 (primeCons p109392511 primeNil))))))

private theorem p148877081490437 : Nat.Prime 148877081490437 :=
  lucas 148877081490437 2 [2, 2, 13, 2863020797893] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p2863020797893 primeNil))))

private theorem g9_5 : Good 9 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 9

private theorem g9_7 : Good 9 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 9

private theorem g9_307 : Good 9 307 :=
  goodBase (base_of_rev_prime p307 ((show revbits 307 = 409 from by decide +kernel).symm ▸ p409)) 9

private theorem g9_359 : Good 9 359 :=
  goodBase (base_of_rev_prime p359 ((show revbits 359 = 461 from by decide +kernel).symm ▸ p461)) 9

private theorem g10_5 : Good 10 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 10

private theorem g10_1543 : Good 10 1543 :=
  goodFactors [5, 359] (by decide +kernel) (goodCons p5 g9_5 (goodCons p359 g9_359 (goodNil 9)))

private theorem g10_2657 : Good 10 2657 :=
  goodFactors [7, 307] (by decide +kernel) (goodCons p7 g9_7 (goodCons p307 g9_307 (goodNil 9)))

private theorem g11_5 : Good 11 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 11

private theorem g11_7 : Good 11 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 11

private theorem g11_11 : Good 11 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 11

private theorem g11_19 : Good 11 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5 g10_5 (goodNil 10)))

private theorem g11_53 : Good 11 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 11

private theorem g11_6287 : Good 11 6287 :=
  goodFactors [5, 1543] (by decide +kernel) (goodCons p5 g10_5 (goodCons p1543 g10_1543 (goodNil 10)))

private theorem g11_10739 : Good 11 10739 :=
  goodFactors [5, 2657] (by decide +kernel) (goodCons p5 g10_5 (goodCons p2657 g10_2657 (goodNil 10)))

private theorem g12_5 : Good 12 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 12

private theorem g12_7 : Good 12 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 12

private theorem g12_11 : Good 12 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 12

private theorem g12_17 : Good 12 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 12

private theorem g12_47 : Good 12 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 12

private theorem g12_59 : Good 12 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g11_5 (goodCons p11 g11_11 (goodNil 11)))

private theorem g12_67 : Good 12 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 12

private theorem g12_167 : Good 12 167 :=
  goodBase (base_of_rev_prime p167 ((show revbits 167 = 229 from by decide +kernel).symm ▸ p229)) 12

private theorem g12_223 : Good 12 223 :=
  goodBase (base_of_rev_prime p223 ((show revbits 223 = 251 from by decide +kernel).symm ▸ p251)) 12

private theorem g12_991 : Good 12 991 :=
  goodFactors [19, 53] (by decide +kernel) (goodCons p19 g11_19 (goodCons p53 g11_53 (goodNil 11)))

private theorem g12_73063 : Good 12 73063 :=
  goodFactors [11, 10739] (by decide +kernel) (goodCons p11 g11_11 (goodCons p10739 g11_10739 (goodNil 11)))

private theorem g12_182123 : Good 12 182123 :=
  goodFactors [5, 7, 6287] (by decide +kernel) (goodCons p5 g11_5 (goodCons p7 g11_7 (goodCons p6287 g11_6287 (goodNil 11))))

private theorem g13_5 : Good 13 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 13

private theorem g13_7 : Good 13 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 13

private theorem g13_11 : Good 13 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 13

private theorem g13_13 : Good 13 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 13

private theorem g13_17 : Good 13 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 13

private theorem g13_19 : Good 13 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g12_5 (goodCons p5 g12_5 (goodNil 12)))

private theorem g13_23 : Good 13 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 13

private theorem g13_181 : Good 13 181 :=
  goodBase (base_of_rev_prime p181 ((show revbits 181 = 173 from by decide +kernel).symm ▸ p173)) 13

private theorem g13_229 : Good 13 229 :=
  goodBase (base_of_rev_prime p229 ((show revbits 229 = 167 from by decide +kernel).symm ▸ p167)) 13

private theorem g13_709 : Good 13 709 :=
  goodBase (base_of_rev_prime p709 ((show revbits 709 = 653 from by decide +kernel).symm ▸ p653)) 13

private theorem g13_1097 : Good 13 1097 :=
  goodFactors [7, 167] (by decide +kernel) (goodCons p7 g12_7 (goodCons p167 g12_167 (goodNil 12)))

private theorem g13_1259 : Good 13 1259 :=
  goodBase (base_of_rev_prime p1259 ((show revbits 1259 = 1721 from by decide +kernel).symm ▸ p1721)) 13

private theorem g13_29303 : Good 13 29303 :=
  goodFactors [11, 47, 59] (by decide +kernel) (goodCons p11 g12_11 (goodCons p47 g12_47 (goodCons p59 g12_59 (goodNil 12))))

private theorem g13_659077 : Good 13 659077 :=
  goodBase (base_of_rev_prime p659077 ((show revbits 659077 = 661253 from by decide +kernel).symm ▸ p661253)) 13

private theorem g13_1505753 : Good 13 1505753 :=
  goodFactors [7, 182123] (by decide +kernel) (goodCons p7 g12_7 (goodCons p182123 g12_182123 (goodNil 12)))

private theorem g13_5752489 : Good 13 5752489 :=
  goodFactors [67, 73063] (by decide +kernel) (goodCons p67 g12_67 (goodCons p73063 g12_73063 (goodNil 12)))

private theorem g13_58238393 : Good 13 58238393 :=
  goodFactors [11, 17, 223, 991] (by decide +kernel) (goodCons p11 g12_11 (goodCons p17 g12_17 (goodCons p223 g12_223 (goodCons p991 g12_991 (goodNil 12)))))

private theorem g14_5 : Good 14 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 14

private theorem g14_7 : Good 14 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 14

private theorem g14_11 : Good 14 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 14

private theorem g14_79 : Good 14 79 :=
  goodFactors [11, 11] (by decide +kernel) (goodCons p11 g13_11 (goodCons p11 g13_11 (goodNil 13)))

private theorem g14_1583 : Good 14 1583 :=
  goodFactors [5, 17, 23] (by decide +kernel) (goodCons p5 g13_5 (goodCons p17 g13_17 (goodCons p23 g13_23 (goodNil 13))))

private theorem g14_7541 : Good 14 7541 :=
  goodBase (base_of_rev_prime p7541 ((show revbits 7541 = 5591 from by decide +kernel).symm ▸ p5591)) 14

private theorem g14_9883 : Good 14 9883 :=
  goodBase (base_of_rev_prime p9883 ((show revbits 9883 = 13913 from by decide +kernel).symm ▸ p13913)) 14

private theorem g14_33617 : Good 14 33617 :=
  goodBase (base_of_rev_prime p33617 ((show revbits 33617 = 35521 from by decide +kernel).symm ▸ p35521)) 14

private theorem g14_964507 : Good 14 964507 :=
  goodFactors [709, 1259] (by decide +kernel) (goodCons p709 g13_709 (goodCons p1259 g13_1259 (goodNil 13)))

private theorem g14_37473973 : Good 14 37473973 :=
  goodFactors [181, 229, 1097] (by decide +kernel) (goodCons p181 g13_181 (goodCons p229 g13_229 (goodCons p1097 g13_1097 (goodNil 13))))

private theorem g14_55857299 : Good 14 55857299 :=
  goodFactors [5, 7, 1505753] (by decide +kernel) (goodCons p5 g13_5 (goodCons p7 g13_7 (goodCons p1505753 g13_1505753 (goodNil 13))))

private theorem g14_25159577229271 : Good 14 25159577229271 :=
  goodFactors [19, 29303, 58238393] (by decide +kernel) (goodCons p19 g13_19 (goodCons p29303 g13_29303 (goodCons p58238393 g13_58238393 (goodNil 13))))

private theorem g14_41376941503181 : Good 14 41376941503181 :=
  goodFactors [13, 659077, 5752489] (by decide +kernel) (goodCons p13 g13_13 (goodCons p659077 g13_659077 (goodCons p5752489 g13_5752489 (goodNil 13))))

private theorem g15_5 : Good 15 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 15

private theorem g15_7 : Good 15 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 15

private theorem g15_114757 : Good 15 114757 :=
  goodFactors [11, 7541] (by decide +kernel) (goodCons p11 g14_11 (goodCons p7541 g14_7541 (goodNil 14)))

private theorem g15_456293 : Good 15 456293 :=
  goodBase (base_of_rev_prime p456293 ((show revbits 456293 = 340859 from by decide +kernel).symm ▸ p340859)) 15

private theorem g15_11410807 : Good 15 11410807 :=
  goodFactors [1583, 9883] (by decide +kernel) (goodCons p1583 g14_1583 (goodCons p9883 g14_9883 (goodNil 14)))

private theorem g15_23005051 : Good 15 23005051 :=
  goodFactors [11, 79, 33617] (by decide +kernel) (goodCons p11 g14_11 (goodCons p79 g14_79 (goodCons p33617 g14_33617 (goodNil 14))))

private theorem g15_580632137 : Good 15 580632137 :=
  goodFactors [11, 55857299] (by decide +kernel) (goodCons p11 g14_11 (goodCons p55857299 g14_55857299 (goodNil 14)))

private theorem g15_724974343 : Good 15 724974343 :=
  goodBase (base_of_rev_prime p724974343 ((show revbits 724974343 = 943135541 from by decide +kernel).symm ▸ p943135541)) 15

private theorem g15_141270091076669 : Good 15 141270091076669 :=
  goodFactors [5, 41376941503181] (by decide +kernel) (goodCons p5 g14_5 (goodCons p41376941503181 g14_41376941503181 (goodNil 14)))

private theorem g15_145492964792423 : Good 15 145492964792423 :=
  goodFactors [7, 964507, 37473973] (by decide +kernel) (goodCons p7 g14_7 (goodCons p964507 g14_964507 (goodCons p37473973 g14_37473973 (goodNil 14))))

private theorem g15_148877081490437 : Good 15 148877081490437 :=
  goodFactors [7, 25159577229271] (by decide +kernel) (goodCons p7 g14_7 (goodCons p25159577229271 g14_25159577229271 (goodNil 14)))

private theorem g16_541400257418429 : Good 16 541400257418429 :=
  goodFactors [5, 114757, 724974343] (by decide +kernel) (goodCons p5 g15_5 (goodCons p114757 g15_114757 (goodCons p724974343 g15_724974343 (goodNil 15))))

private theorem g16_612827866171879 : Good 16 612827866171879 :=
  goodFactors [7, 145492964792423] (by decide +kernel) (goodCons p7 g15_7 (goodCons p145492964792423 g15_145492964792423 (goodNil 15)))

private theorem g16_618601983826181 : Good 16 618601983826181 :=
  goodFactors [5, 141270091076669] (by decide +kernel) (goodCons p5 g15_5 (goodCons p141270091076669 g15_141270091076669 (goodNil 15)))

private theorem g16_862968946437943 : Good 16 862968946437943 :=
  goodFactors [7, 148877081490437] (by decide +kernel) (goodCons p7 g15_7 (goodCons p148877081490437 g15_148877081490437 (goodNil 15)))

private theorem g16_1127852034070889 : Good 16 1127852034070889 :=
  goodFactors [5, 456293, 580632137] (by decide +kernel) (goodCons p5 g15_5 (goodCons p456293 g15_456293 (goodCons p580632137 g15_580632137 (goodNil 15))))

private theorem g16_1193544697375913 : Good 16 1193544697375913 :=
  goodFactors [5, 11410807, 23005051] (by decide +kernel) (goodCons p5 g15_5 (goodCons p11410807 g15_11410807 (goodCons p23005051 g15_23005051 (goodNil 15))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index17.leaf p = true) : Good 16 p := by
  have hmem : p ∈ A235146Index17.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index17.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g16_541400257418429
  · have h := (Nat.dvd_prime hp).mp (show 37537 ∣ 599920958971307 from ⟨15982123211, rfl⟩)
    omega
  · exact g16_612827866171879
  · exact g16_618601983826181
  · have h := (Nat.dvd_prime hp).mp (show 1733 ∣ 718543434973201 from ⟨414624024797, rfl⟩)
    omega
  · exact g16_862968946437943
  · have h := (Nat.dvd_prime hp).mp (show 2990083 ∣ 992999116003247 from ⟨332097509, rfl⟩)
    omega
  · exact g16_1127852034070889
  · have h := (Nat.dvd_prime hp).mp (show 13914437 ∣ 1148293046012789 from ⟨82525297, rfl⟩)
    omega
  · exact g16_1193544697375913
  · have h := (Nat.dvd_prime hp).mp (show 1380983 ∣ 1269944878214261 from ⟨919594867, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3449 ∣ 1344771058668299 from ⟨389901727651, rfl⟩)
    omega

end A235146Index17Leaves

namespace A235146Index17

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 15 19 1 0 ∧ edgeBlock 15 19 0 2 ∧ edgeBlock 14 139 0 0 ∧ edgeBlock 13 719 0 0 ∧ edgeBlock 11 23773 1 0 ∧ edgeBlock 11 23773 0 2 ∧ edgeBlock 10 260863 7 0 ∧ edgeBlock 10 260863 7 128 := by
  have b0 : edgeBlock 15 19 1 0 := by decide +kernel
  have b1 : edgeBlock 15 19 0 2 := by decide +kernel
  have b2 : edgeBlock 14 139 0 0 := by decide +kernel
  have b3 : edgeBlock 13 719 0 0 := by decide +kernel
  have b4 : edgeBlock 11 23773 1 0 := by decide +kernel
  have b5 : edgeBlock 11 23773 0 2 := by decide +kernel
  have b6 : edgeBlock 10 260863 3 0 := by decide +kernel
  have b7 : edgeBlock 10 260863 3 8 := by decide +kernel
  have b8 : edgeBlock 10 260863 4 0 := joinBlocks b6 b7
  have b9 : edgeBlock 10 260863 4 16 := by decide +kernel
  have b10 : edgeBlock 10 260863 5 0 := joinBlocks b8 b9
  have b11 : edgeBlock 10 260863 5 32 := by decide +kernel
  have b12 : edgeBlock 10 260863 6 0 := joinBlocks b10 b11
  have b13 : edgeBlock 10 260863 6 64 := by decide +kernel
  have b14 : edgeBlock 10 260863 7 0 := joinBlocks b12 b13
  have b15 : edgeBlock 10 260863 7 128 := by decide +kernel
  exact ⟨b0, b1, b2, b3, b4, b5, b14, b15⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 11 23773 2 0 ∧ edgeBlock 11 23773 2 4 := by
  have b16 : edgeBlock 10 260863 8 0 := joinBlocks grp0.2.2.2.2.2.2.1 grp0.2.2.2.2.2.2.2
  have b17 : edgeBlock 10 260863 8 256 := by decide +kernel
  have b18 : edgeBlock 10 260863 9 0 := joinBlocks b16 b17
  have b19 : edgeBlock 10 260863 9 512 := by decide +kernel
  have b20 : edgeBlock 10 260863 10 0 := joinBlocks b18 b19
  have b21 : edgeBlock 10 260863 10 1024 := by decide +kernel
  have b22 : edgeBlock 10 260863 11 0 := joinBlocks b20 b21
  have b23 : edgeBlock 10 260863 11 2048 := by decide +kernel
  have b24 : edgeBlock 10 260863 12 0 := joinBlocks b22 b23
  have b25 : edgeBlock 10 260863 12 4096 := by decide +kernel
  have b26 : edgeBlock 10 260863 13 0 := joinBlocks b24 b25
  have b27 : passed 11 260863 := fromEdges (by decide +kernel) b26
  have b28 : edgeBlock 11 23773 0 3 := fromChild (p := 260863) (by decide +kernel) b27
  have b29 : edgeBlock 11 23773 1 2 := joinBlocks grp0.2.2.2.2.2.1 b28
  have b30 : edgeBlock 11 23773 2 0 := joinBlocks grp0.2.2.2.2.1 b29
  have b31 : edgeBlock 11 23773 2 4 := by decide +kernel
  exact ⟨b30, b31⟩

set_option maxHeartbeats 0 in
private theorem grp2 : edgeBlock 11 23773 7 0 ∧ edgeBlock 11 23773 6 128 := by
  have b32 : edgeBlock 11 23773 3 0 := joinBlocks grp1.1 grp1.2
  have b33 : edgeBlock 11 23773 3 8 := by decide +kernel
  have b34 : edgeBlock 11 23773 4 0 := joinBlocks b32 b33
  have b35 : edgeBlock 11 23773 1 16 := by decide +kernel
  have b36 : edgeBlock 11 23773 1 18 := by decide +kernel
  have b37 : edgeBlock 11 23773 2 16 := joinBlocks b35 b36
  have b38 : edgeBlock 11 23773 2 20 := by decide +kernel
  have b39 : edgeBlock 11 23773 3 16 := joinBlocks b37 b38
  have b40 : edgeBlock 11 23773 3 24 := by decide +kernel
  have b41 : edgeBlock 11 23773 4 16 := joinBlocks b39 b40
  have b42 : edgeBlock 11 23773 5 0 := joinBlocks b34 b41
  have b43 : edgeBlock 11 23773 5 32 := by decide +kernel
  have b44 : edgeBlock 11 23773 6 0 := joinBlocks b42 b43
  have b45 : edgeBlock 11 23773 6 64 := by decide +kernel
  have b46 : edgeBlock 11 23773 7 0 := joinBlocks b44 b45
  have b47 : edgeBlock 11 23773 6 128 := by decide +kernel
  exact ⟨b46, b47⟩

set_option maxHeartbeats 0 in
private theorem grp3 : passed 12 23773 := by
  have b48 : edgeBlock 11 23773 6 192 := by decide +kernel
  have b49 : edgeBlock 11 23773 7 128 := joinBlocks grp2.2 b48
  have b50 : edgeBlock 11 23773 8 0 := joinBlocks grp2.1 b49
  have b51 : edgeBlock 11 23773 8 256 := by decide +kernel
  have b52 : edgeBlock 11 23773 9 0 := joinBlocks b50 b51
  have b53 : edgeBlock 11 23773 9 512 := by decide +kernel
  have b54 : edgeBlock 11 23773 10 0 := joinBlocks b52 b53
  have b55 : edgeBlock 11 23773 10 1024 := by decide +kernel
  have b56 : edgeBlock 11 23773 11 0 := joinBlocks b54 b55
  have b57 : edgeBlock 11 23773 11 2048 := by decide +kernel
  have b58 : edgeBlock 11 23773 12 0 := joinBlocks b56 b57
  have b59 : edgeBlock 11 23773 12 4096 := by decide +kernel
  have b60 : edgeBlock 11 23773 13 0 := joinBlocks b58 b59
  have b61 : edgeBlock 11 23773 13 8192 := by decide +kernel
  have b62 : edgeBlock 11 23773 14 0 := joinBlocks b60 b61
  have b63 : passed 12 23773 := fromEdges (by decide +kernel) b62
  exact b63

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 12 4793 1 0 ∧ edgeBlock 12 4793 0 2 ∧ edgeBlock 11 53171 2 0 ∧ edgeBlock 10 951061 5 0 := by
  have b64 : edgeBlock 12 4793 0 0 := fromChild (p := 23773) (by decide +kernel) grp3
  have b65 : edgeBlock 12 4793 0 1 := by decide +kernel
  have b66 : edgeBlock 12 4793 1 0 := joinBlocks b64 b65
  have b67 : edgeBlock 12 4793 0 2 := by decide +kernel
  have b68 : edgeBlock 11 53171 2 0 := by decide +kernel
  have b69 : edgeBlock 10 951061 0 0 := by decide +kernel
  have b70 : edgeBlock 10 951061 0 1 := by decide +kernel
  have b71 : edgeBlock 10 951061 1 0 := joinBlocks b69 b70
  have b72 : edgeBlock 10 951061 1 2 := by decide +kernel
  have b73 : edgeBlock 10 951061 2 0 := joinBlocks b71 b72
  have b74 : edgeBlock 10 951061 2 4 := by decide +kernel
  have b75 : edgeBlock 10 951061 3 0 := joinBlocks b73 b74
  have b76 : edgeBlock 10 951061 3 8 := by decide +kernel
  have b77 : edgeBlock 10 951061 4 0 := joinBlocks b75 b76
  have b78 : edgeBlock 10 951061 4 16 := by decide +kernel
  have b79 : edgeBlock 10 951061 5 0 := joinBlocks b77 b78
  exact ⟨b66, b67, b68, b79⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 11 53171 1 4 := by
  have b80 : edgeBlock 10 951061 5 32 := by decide +kernel
  have b81 : edgeBlock 10 951061 6 0 := joinBlocks grp4.2.2.2 b80
  have b82 : edgeBlock 10 951061 6 64 := by decide +kernel
  have b83 : edgeBlock 10 951061 7 0 := joinBlocks b81 b82
  have b84 : edgeBlock 10 951061 7 128 := by decide +kernel
  have b85 : edgeBlock 10 951061 8 0 := joinBlocks b83 b84
  have b86 : edgeBlock 10 951061 8 256 := by decide +kernel
  have b87 : edgeBlock 10 951061 9 0 := joinBlocks b85 b86
  have b88 : edgeBlock 10 951061 9 512 := by decide +kernel
  have b89 : edgeBlock 10 951061 10 0 := joinBlocks b87 b88
  have b90 : edgeBlock 10 951061 10 1024 := by decide +kernel
  have b91 : edgeBlock 10 951061 11 0 := joinBlocks b89 b90
  have b92 : passed 11 951061 := fromEdges (by decide +kernel) b91
  have b93 : edgeBlock 11 53171 0 4 := fromChild (p := 951061) (by decide +kernel) b92
  have b94 : edgeBlock 11 53171 0 5 := by decide +kernel
  have b95 : edgeBlock 11 53171 1 4 := joinBlocks b93 b94
  exact b95

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 11 53171 0 6 ∧ edgeBlock 9 3487597 7 0 := by
  have b96 : edgeBlock 10 816443 6 0 := by decide +kernel
  have b97 : edgeBlock 10 816443 6 64 := by decide +kernel
  have b98 : edgeBlock 10 816443 7 0 := joinBlocks b96 b97
  have b99 : edgeBlock 10 816443 7 128 := by decide +kernel
  have b100 : edgeBlock 10 816443 8 0 := joinBlocks b98 b99
  have b101 : edgeBlock 10 816443 8 256 := by decide +kernel
  have b102 : edgeBlock 10 816443 9 0 := joinBlocks b100 b101
  have b103 : edgeBlock 10 816443 9 512 := by decide +kernel
  have b104 : edgeBlock 10 816443 10 0 := joinBlocks b102 b103
  have b105 : edgeBlock 10 816443 10 1024 := by decide +kernel
  have b106 : edgeBlock 10 816443 11 0 := joinBlocks b104 b105
  have b107 : passed 11 816443 := fromEdges (by decide +kernel) b106
  have b108 : edgeBlock 11 53171 0 6 := fromChild (p := 816443) (by decide +kernel) b107
  have b109 : edgeBlock 9 3487597 6 0 := by decide +kernel
  have b110 : edgeBlock 9 3487597 6 64 := by decide +kernel
  have b111 : edgeBlock 9 3487597 7 0 := joinBlocks b109 b110
  exact ⟨b108, b111⟩

set_option maxHeartbeats 0 in
private theorem grp7 : edgeBlock 10 599407 3 0 := by
  have b112 : edgeBlock 9 3487597 7 128 := by decide +kernel
  have b113 : edgeBlock 9 3487597 8 0 := joinBlocks grp6.2 b112
  have b114 : edgeBlock 9 3487597 8 256 := by decide +kernel
  have b115 : edgeBlock 9 3487597 9 0 := joinBlocks b113 b114
  have b116 : edgeBlock 9 3487597 9 512 := by decide +kernel
  have b117 : edgeBlock 9 3487597 10 0 := joinBlocks b115 b116
  have b118 : edgeBlock 9 3487597 10 1024 := by decide +kernel
  have b119 : edgeBlock 9 3487597 11 0 := joinBlocks b117 b118
  have b120 : passed 10 3487597 := fromEdges (by decide +kernel) b119
  have b121 : edgeBlock 10 599407 0 0 := fromChild (p := 3487597) (by decide +kernel) b120
  have b122 : edgeBlock 10 599407 0 1 := by decide +kernel
  have b123 : edgeBlock 10 599407 1 0 := joinBlocks b121 b122
  have b124 : edgeBlock 10 599407 1 2 := by decide +kernel
  have b125 : edgeBlock 10 599407 2 0 := joinBlocks b123 b124
  have b126 : edgeBlock 10 599407 2 4 := by decide +kernel
  have b127 : edgeBlock 10 599407 3 0 := joinBlocks b125 b126
  exact b127

set_option maxHeartbeats 0 in
private theorem grp8 : edgeBlock 10 599407 11 0 := by
  have b128 : edgeBlock 10 599407 3 8 := by decide +kernel
  have b129 : edgeBlock 10 599407 4 0 := joinBlocks grp7 b128
  have b130 : edgeBlock 10 599407 4 16 := by decide +kernel
  have b131 : edgeBlock 10 599407 5 0 := joinBlocks b129 b130
  have b132 : edgeBlock 10 599407 5 32 := by decide +kernel
  have b133 : edgeBlock 10 599407 6 0 := joinBlocks b131 b132
  have b134 : edgeBlock 10 599407 6 64 := by decide +kernel
  have b135 : edgeBlock 10 599407 7 0 := joinBlocks b133 b134
  have b136 : edgeBlock 10 599407 7 128 := by decide +kernel
  have b137 : edgeBlock 10 599407 8 0 := joinBlocks b135 b136
  have b138 : edgeBlock 10 599407 8 256 := by decide +kernel
  have b139 : edgeBlock 10 599407 9 0 := joinBlocks b137 b138
  have b140 : edgeBlock 10 599407 9 512 := by decide +kernel
  have b141 : edgeBlock 10 599407 10 0 := joinBlocks b139 b140
  have b142 : edgeBlock 10 599407 10 1024 := by decide +kernel
  have b143 : edgeBlock 10 599407 11 0 := joinBlocks b141 b142
  exact b143

set_option maxHeartbeats 0 in
private theorem grp9 : edgeBlock 11 53171 8 0 ∧ edgeBlock 11 53171 8 256 := by
  have b144 : passed 11 599407 := fromEdges (by decide +kernel) grp8
  have b145 : edgeBlock 11 53171 0 7 := fromChild (p := 599407) (by decide +kernel) b144
  have b146 : edgeBlock 11 53171 1 6 := joinBlocks grp6.1 b145
  have b147 : edgeBlock 11 53171 2 4 := joinBlocks grp5 b146
  have b148 : edgeBlock 11 53171 3 0 := joinBlocks grp4.2.2.1 b147
  have b149 : edgeBlock 11 53171 3 8 := by decide +kernel
  have b150 : edgeBlock 11 53171 4 0 := joinBlocks b148 b149
  have b151 : edgeBlock 11 53171 4 16 := by decide +kernel
  have b152 : edgeBlock 11 53171 5 0 := joinBlocks b150 b151
  have b153 : edgeBlock 11 53171 5 32 := by decide +kernel
  have b154 : edgeBlock 11 53171 6 0 := joinBlocks b152 b153
  have b155 : edgeBlock 11 53171 6 64 := by decide +kernel
  have b156 : edgeBlock 11 53171 7 0 := joinBlocks b154 b155
  have b157 : edgeBlock 11 53171 7 128 := by decide +kernel
  have b158 : edgeBlock 11 53171 8 0 := joinBlocks b156 b157
  have b159 : edgeBlock 11 53171 8 256 := by decide +kernel
  exact ⟨b158, b159⟩

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 12 4793 2 0 ∧ edgeBlock 11 42703 2 0 ∧ edgeBlock 11 42703 1 4 ∧ edgeBlock 11 42703 0 6 := by
  have b160 : edgeBlock 11 53171 9 0 := joinBlocks grp9.1 grp9.2
  have b161 : edgeBlock 11 53171 9 512 := by decide +kernel
  have b162 : edgeBlock 11 53171 10 0 := joinBlocks b160 b161
  have b163 : edgeBlock 11 53171 10 1024 := by decide +kernel
  have b164 : edgeBlock 11 53171 11 0 := joinBlocks b162 b163
  have b165 : edgeBlock 11 53171 11 2048 := by decide +kernel
  have b166 : edgeBlock 11 53171 12 0 := joinBlocks b164 b165
  have b167 : edgeBlock 11 53171 12 4096 := by decide +kernel
  have b168 : edgeBlock 11 53171 13 0 := joinBlocks b166 b167
  have b169 : passed 12 53171 := fromEdges (by decide +kernel) b168
  have b170 : edgeBlock 12 4793 0 3 := fromChild (p := 53171) (by decide +kernel) b169
  have b171 : edgeBlock 12 4793 1 2 := joinBlocks grp4.2.1 b170
  have b172 : edgeBlock 12 4793 2 0 := joinBlocks grp4.1 b171
  have b173 : edgeBlock 11 42703 2 0 := by decide +kernel
  have b174 : edgeBlock 11 42703 1 4 := by decide +kernel
  have b175 : edgeBlock 11 42703 0 6 := by decide +kernel
  exact ⟨b172, b173, b174, b175⟩

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 11 42703 5 0 := by
  have b176 : edgeBlock 10 764003 8 0 := by decide +kernel
  have b177 : edgeBlock 10 764003 8 256 := by decide +kernel
  have b178 : edgeBlock 10 764003 9 0 := joinBlocks b176 b177
  have b179 : edgeBlock 10 764003 9 512 := by decide +kernel
  have b180 : edgeBlock 10 764003 10 0 := joinBlocks b178 b179
  have b181 : edgeBlock 10 764003 10 1024 := by decide +kernel
  have b182 : edgeBlock 10 764003 11 0 := joinBlocks b180 b181
  have b183 : passed 11 764003 := fromEdges (by decide +kernel) b182
  have b184 : edgeBlock 11 42703 0 7 := fromChild (p := 764003) (by decide +kernel) b183
  have b185 : edgeBlock 11 42703 1 6 := joinBlocks grp10.2.2.2 b184
  have b186 : edgeBlock 11 42703 2 4 := joinBlocks grp10.2.2.1 b185
  have b187 : edgeBlock 11 42703 3 0 := joinBlocks grp10.2.1 b186
  have b188 : edgeBlock 11 42703 3 8 := by decide +kernel
  have b189 : edgeBlock 11 42703 4 0 := joinBlocks b187 b188
  have b190 : edgeBlock 11 42703 4 16 := by decide +kernel
  have b191 : edgeBlock 11 42703 5 0 := joinBlocks b189 b190
  exact b191

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 11 42703 13 0 := by
  have b192 : edgeBlock 11 42703 5 32 := by decide +kernel
  have b193 : edgeBlock 11 42703 6 0 := joinBlocks grp11 b192
  have b194 : edgeBlock 11 42703 6 64 := by decide +kernel
  have b195 : edgeBlock 11 42703 7 0 := joinBlocks b193 b194
  have b196 : edgeBlock 11 42703 7 128 := by decide +kernel
  have b197 : edgeBlock 11 42703 8 0 := joinBlocks b195 b196
  have b198 : edgeBlock 11 42703 8 256 := by decide +kernel
  have b199 : edgeBlock 11 42703 9 0 := joinBlocks b197 b198
  have b200 : edgeBlock 11 42703 9 512 := by decide +kernel
  have b201 : edgeBlock 11 42703 10 0 := joinBlocks b199 b200
  have b202 : edgeBlock 11 42703 10 1024 := by decide +kernel
  have b203 : edgeBlock 11 42703 11 0 := joinBlocks b201 b202
  have b204 : edgeBlock 11 42703 11 2048 := by decide +kernel
  have b205 : edgeBlock 11 42703 12 0 := joinBlocks b203 b204
  have b206 : edgeBlock 11 42703 12 4096 := by decide +kernel
  have b207 : edgeBlock 11 42703 13 0 := joinBlocks b205 b206
  exact b207

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 12 4793 4 0 ∧ edgeBlock 12 4793 2 16 ∧ edgeBlock 12 4793 1 20 ∧ edgeBlock 11 154279 11 0 := by
  have b208 : passed 12 42703 := fromEdges (by decide +kernel) grp12
  have b209 : edgeBlock 12 4793 0 4 := fromChild (p := 42703) (by decide +kernel) b208
  have b210 : edgeBlock 12 4793 0 5 := by decide +kernel
  have b211 : edgeBlock 12 4793 1 4 := joinBlocks b209 b210
  have b212 : edgeBlock 12 4793 1 6 := by decide +kernel
  have b213 : edgeBlock 12 4793 2 4 := joinBlocks b211 b212
  have b214 : edgeBlock 12 4793 3 0 := joinBlocks grp10.1 b213
  have b215 : edgeBlock 12 4793 3 8 := by decide +kernel
  have b216 : edgeBlock 12 4793 4 0 := joinBlocks b214 b215
  have b217 : edgeBlock 12 4793 2 16 := by decide +kernel
  have b218 : edgeBlock 12 4793 1 20 := by decide +kernel
  have b219 : edgeBlock 11 154279 9 0 := by decide +kernel
  have b220 : edgeBlock 11 154279 9 512 := by decide +kernel
  have b221 : edgeBlock 11 154279 10 0 := joinBlocks b219 b220
  have b222 : edgeBlock 11 154279 10 1024 := by decide +kernel
  have b223 : edgeBlock 11 154279 11 0 := joinBlocks b221 b222
  exact ⟨b216, b217, b218, b223⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 12 4793 6 0 ∧ edgeBlock 12 4793 5 64 := by
  have b224 : passed 12 154279 := fromEdges (by decide +kernel) grp13.2.2.2
  have b225 : edgeBlock 12 4793 0 22 := fromChild (p := 154279) (by decide +kernel) b224
  have b226 : edgeBlock 12 4793 0 23 := by decide +kernel
  have b227 : edgeBlock 12 4793 1 22 := joinBlocks b225 b226
  have b228 : edgeBlock 12 4793 2 20 := joinBlocks grp13.2.2.1 b227
  have b229 : edgeBlock 12 4793 3 16 := joinBlocks grp13.2.1 b228
  have b230 : edgeBlock 12 4793 3 24 := by decide +kernel
  have b231 : edgeBlock 12 4793 4 16 := joinBlocks b229 b230
  have b232 : edgeBlock 12 4793 5 0 := joinBlocks grp13.1 b231
  have b233 : edgeBlock 12 4793 5 32 := by decide +kernel
  have b234 : edgeBlock 12 4793 6 0 := joinBlocks b232 b233
  have b235 : edgeBlock 12 4793 3 64 := by decide +kernel
  have b236 : edgeBlock 12 4793 3 72 := by decide +kernel
  have b237 : edgeBlock 12 4793 4 64 := joinBlocks b235 b236
  have b238 : edgeBlock 12 4793 4 80 := by decide +kernel
  have b239 : edgeBlock 12 4793 5 64 := joinBlocks b237 b238
  exact ⟨b234, b239⟩

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 12 4793 12 0 ∧ edgeBlock 12 4793 12 4096 := by
  have b240 : edgeBlock 12 4793 5 96 := by decide +kernel
  have b241 : edgeBlock 12 4793 6 64 := joinBlocks grp14.2 b240
  have b242 : edgeBlock 12 4793 7 0 := joinBlocks grp14.1 b241
  have b243 : edgeBlock 12 4793 6 128 := by decide +kernel
  have b244 : edgeBlock 12 4793 6 192 := by decide +kernel
  have b245 : edgeBlock 12 4793 7 128 := joinBlocks b243 b244
  have b246 : edgeBlock 12 4793 8 0 := joinBlocks b242 b245
  have b247 : edgeBlock 12 4793 8 256 := by decide +kernel
  have b248 : edgeBlock 12 4793 9 0 := joinBlocks b246 b247
  have b249 : edgeBlock 12 4793 9 512 := by decide +kernel
  have b250 : edgeBlock 12 4793 10 0 := joinBlocks b248 b249
  have b251 : edgeBlock 12 4793 10 1024 := by decide +kernel
  have b252 : edgeBlock 12 4793 11 0 := joinBlocks b250 b251
  have b253 : edgeBlock 12 4793 11 2048 := by decide +kernel
  have b254 : edgeBlock 12 4793 12 0 := joinBlocks b252 b253
  have b255 : edgeBlock 12 4793 12 4096 := by decide +kernel
  exact ⟨b254, b255⟩

set_option maxHeartbeats 0 in
private theorem grp16 : edgeBlock 13 719 2 0 ∧ edgeBlock 13 719 1 4 ∧ edgeBlock 12 16253 6 0 := by
  have b256 : edgeBlock 12 4793 13 0 := joinBlocks grp15.1 grp15.2
  have b257 : edgeBlock 12 4793 13 8192 := by decide +kernel
  have b258 : edgeBlock 12 4793 14 0 := joinBlocks b256 b257
  have b259 : passed 13 4793 := fromEdges (by decide +kernel) b258
  have b260 : edgeBlock 13 719 0 1 := fromChild (p := 4793) (by decide +kernel) b259
  have b261 : edgeBlock 13 719 1 0 := joinBlocks grp0.2.2.2.1 b260
  have b262 : edgeBlock 13 719 1 2 := by decide +kernel
  have b263 : edgeBlock 13 719 2 0 := joinBlocks b261 b262
  have b264 : edgeBlock 13 719 1 4 := by decide +kernel
  have b265 : edgeBlock 12 16253 3 0 := by decide +kernel
  have b266 : edgeBlock 12 16253 3 8 := by decide +kernel
  have b267 : edgeBlock 12 16253 4 0 := joinBlocks b265 b266
  have b268 : edgeBlock 12 16253 4 16 := by decide +kernel
  have b269 : edgeBlock 12 16253 5 0 := joinBlocks b267 b268
  have b270 : edgeBlock 12 16253 5 32 := by decide +kernel
  have b271 : edgeBlock 12 16253 6 0 := joinBlocks b269 b270
  exact ⟨b263, b264, b271⟩

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 13 719 0 6 := by
  have b272 : edgeBlock 12 16253 6 64 := by decide +kernel
  have b273 : edgeBlock 12 16253 7 0 := joinBlocks grp16.2.2 b272
  have b274 : edgeBlock 12 16253 7 128 := by decide +kernel
  have b275 : edgeBlock 12 16253 8 0 := joinBlocks b273 b274
  have b276 : edgeBlock 12 16253 8 256 := by decide +kernel
  have b277 : edgeBlock 12 16253 9 0 := joinBlocks b275 b276
  have b278 : edgeBlock 12 16253 9 512 := by decide +kernel
  have b279 : edgeBlock 12 16253 10 0 := joinBlocks b277 b278
  have b280 : edgeBlock 12 16253 10 1024 := by decide +kernel
  have b281 : edgeBlock 12 16253 11 0 := joinBlocks b279 b280
  have b282 : edgeBlock 12 16253 11 2048 := by decide +kernel
  have b283 : edgeBlock 12 16253 12 0 := joinBlocks b281 b282
  have b284 : edgeBlock 12 16253 12 4096 := by decide +kernel
  have b285 : edgeBlock 12 16253 13 0 := joinBlocks b283 b284
  have b286 : passed 13 16253 := fromEdges (by decide +kernel) b285
  have b287 : edgeBlock 13 719 0 6 := fromChild (p := 16253) (by decide +kernel) b286
  exact b287

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 13 719 4 0 ∧ edgeBlock 13 719 1 16 ∧ edgeBlock 12 29287 10 0 := by
  have b288 : edgeBlock 13 719 0 7 := by decide +kernel
  have b289 : edgeBlock 13 719 1 6 := joinBlocks grp17 b288
  have b290 : edgeBlock 13 719 2 4 := joinBlocks grp16.2.1 b289
  have b291 : edgeBlock 13 719 3 0 := joinBlocks grp16.1 b290
  have b292 : edgeBlock 13 719 3 8 := by decide +kernel
  have b293 : edgeBlock 13 719 4 0 := joinBlocks b291 b292
  have b294 : edgeBlock 13 719 1 16 := by decide +kernel
  have b295 : edgeBlock 12 29287 6 0 := by decide +kernel
  have b296 : edgeBlock 12 29287 6 64 := by decide +kernel
  have b297 : edgeBlock 12 29287 7 0 := joinBlocks b295 b296
  have b298 : edgeBlock 12 29287 7 128 := by decide +kernel
  have b299 : edgeBlock 12 29287 8 0 := joinBlocks b297 b298
  have b300 : edgeBlock 12 29287 8 256 := by decide +kernel
  have b301 : edgeBlock 12 29287 9 0 := joinBlocks b299 b300
  have b302 : edgeBlock 12 29287 9 512 := by decide +kernel
  have b303 : edgeBlock 12 29287 10 0 := joinBlocks b301 b302
  exact ⟨b293, b294, b303⟩

set_option maxHeartbeats 0 in
private theorem grp19 : edgeBlock 13 719 0 18 ∧ edgeBlock 12 20879 1 0 ∧ edgeBlock 12 20879 1 2 := by
  have b304 : edgeBlock 12 29287 10 1024 := by decide +kernel
  have b305 : edgeBlock 12 29287 11 0 := joinBlocks grp18.2.2 b304
  have b306 : edgeBlock 12 29287 11 2048 := by decide +kernel
  have b307 : edgeBlock 12 29287 12 0 := joinBlocks b305 b306
  have b308 : passed 13 29287 := fromEdges (by decide +kernel) b307
  have b309 : edgeBlock 13 719 0 18 := fromChild (p := 29287) (by decide +kernel) b308
  have b310 : edgeBlock 11 108499 10 0 := by decide +kernel
  have b311 : edgeBlock 11 108499 10 1024 := by decide +kernel
  have b312 : edgeBlock 11 108499 11 0 := joinBlocks b310 b311
  have b313 : edgeBlock 11 108499 11 2048 := by decide +kernel
  have b314 : edgeBlock 11 108499 12 0 := joinBlocks b312 b313
  have b315 : passed 12 108499 := fromEdges (by decide +kernel) b314
  have b316 : edgeBlock 12 20879 0 0 := fromChild (p := 108499) (by decide +kernel) b315
  have b317 : edgeBlock 12 20879 0 1 := by decide +kernel
  have b318 : edgeBlock 12 20879 1 0 := joinBlocks b316 b317
  have b319 : edgeBlock 12 20879 1 2 := by decide +kernel
  exact ⟨b309, b318, b319⟩

set_option maxHeartbeats 0 in
private theorem grp20 : edgeBlock 12 20879 9 0 ∧ edgeBlock 12 20879 9 512 := by
  have b320 : edgeBlock 12 20879 2 0 := joinBlocks grp19.2.1 grp19.2.2
  have b321 : edgeBlock 12 20879 2 4 := by decide +kernel
  have b322 : edgeBlock 12 20879 3 0 := joinBlocks b320 b321
  have b323 : edgeBlock 12 20879 3 8 := by decide +kernel
  have b324 : edgeBlock 12 20879 4 0 := joinBlocks b322 b323
  have b325 : edgeBlock 12 20879 4 16 := by decide +kernel
  have b326 : edgeBlock 12 20879 5 0 := joinBlocks b324 b325
  have b327 : edgeBlock 12 20879 5 32 := by decide +kernel
  have b328 : edgeBlock 12 20879 6 0 := joinBlocks b326 b327
  have b329 : edgeBlock 12 20879 6 64 := by decide +kernel
  have b330 : edgeBlock 12 20879 7 0 := joinBlocks b328 b329
  have b331 : edgeBlock 12 20879 7 128 := by decide +kernel
  have b332 : edgeBlock 12 20879 8 0 := joinBlocks b330 b331
  have b333 : edgeBlock 12 20879 8 256 := by decide +kernel
  have b334 : edgeBlock 12 20879 9 0 := joinBlocks b332 b333
  have b335 : edgeBlock 12 20879 9 512 := by decide +kernel
  exact ⟨b334, b335⟩

set_option maxHeartbeats 0 in
private theorem grp21 : edgeBlock 13 719 3 16 ∧ edgeBlock 13 719 1 24 ∧ edgeBlock 13 719 0 26 ∧ edgeBlock 11 159899 11 0 := by
  have b336 : edgeBlock 12 20879 10 0 := joinBlocks grp20.1 grp20.2
  have b337 : edgeBlock 12 20879 10 1024 := by decide +kernel
  have b338 : edgeBlock 12 20879 11 0 := joinBlocks b336 b337
  have b339 : edgeBlock 12 20879 11 2048 := by decide +kernel
  have b340 : edgeBlock 12 20879 12 0 := joinBlocks b338 b339
  have b341 : passed 13 20879 := fromEdges (by decide +kernel) b340
  have b342 : edgeBlock 13 719 0 19 := fromChild (p := 20879) (by decide +kernel) b341
  have b343 : edgeBlock 13 719 1 18 := joinBlocks grp19.1 b342
  have b344 : edgeBlock 13 719 2 16 := joinBlocks grp18.2.1 b343
  have b345 : edgeBlock 13 719 2 20 := by decide +kernel
  have b346 : edgeBlock 13 719 3 16 := joinBlocks b344 b345
  have b347 : edgeBlock 13 719 1 24 := by decide +kernel
  have b348 : edgeBlock 13 719 0 26 := by decide +kernel
  have b349 : edgeBlock 11 159899 10 0 := by decide +kernel
  have b350 : edgeBlock 11 159899 10 1024 := by decide +kernel
  have b351 : edgeBlock 11 159899 11 0 := joinBlocks b349 b350
  exact ⟨b346, b347, b348, b351⟩

set_option maxHeartbeats 0 in
private theorem grp22 : edgeBlock 12 44453 7 0 := by
  have b352 : passed 12 159899 := fromEdges (by decide +kernel) grp21.2.2.2
  have b353 : edgeBlock 12 44453 0 0 := fromChild (p := 159899) (by decide +kernel) b352
  have b354 : edgeBlock 12 44453 0 1 := by decide +kernel
  have b355 : edgeBlock 12 44453 1 0 := joinBlocks b353 b354
  have b356 : edgeBlock 12 44453 1 2 := by decide +kernel
  have b357 : edgeBlock 12 44453 2 0 := joinBlocks b355 b356
  have b358 : edgeBlock 12 44453 2 4 := by decide +kernel
  have b359 : edgeBlock 12 44453 3 0 := joinBlocks b357 b358
  have b360 : edgeBlock 12 44453 3 8 := by decide +kernel
  have b361 : edgeBlock 12 44453 4 0 := joinBlocks b359 b360
  have b362 : edgeBlock 12 44453 4 16 := by decide +kernel
  have b363 : edgeBlock 12 44453 5 0 := joinBlocks b361 b362
  have b364 : edgeBlock 12 44453 5 32 := by decide +kernel
  have b365 : edgeBlock 12 44453 6 0 := joinBlocks b363 b364
  have b366 : edgeBlock 12 44453 6 64 := by decide +kernel
  have b367 : edgeBlock 12 44453 7 0 := joinBlocks b365 b366
  exact b367

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 13 719 5 0 := by
  have b368 : edgeBlock 12 44453 7 128 := by decide +kernel
  have b369 : edgeBlock 12 44453 8 0 := joinBlocks grp22 b368
  have b370 : edgeBlock 12 44453 8 256 := by decide +kernel
  have b371 : edgeBlock 12 44453 9 0 := joinBlocks b369 b370
  have b372 : edgeBlock 12 44453 9 512 := by decide +kernel
  have b373 : edgeBlock 12 44453 10 0 := joinBlocks b371 b372
  have b374 : edgeBlock 12 44453 10 1024 := by decide +kernel
  have b375 : edgeBlock 12 44453 11 0 := joinBlocks b373 b374
  have b376 : passed 13 44453 := fromEdges (by decide +kernel) b375
  have b377 : edgeBlock 13 719 0 27 := fromChild (p := 44453) (by decide +kernel) b376
  have b378 : edgeBlock 13 719 1 26 := joinBlocks grp21.2.2.1 b377
  have b379 : edgeBlock 13 719 2 24 := joinBlocks grp21.2.1 b378
  have b380 : edgeBlock 13 719 2 28 := by decide +kernel
  have b381 : edgeBlock 13 719 3 24 := joinBlocks b379 b380
  have b382 : edgeBlock 13 719 4 16 := joinBlocks grp21.1 b381
  have b383 : edgeBlock 13 719 5 0 := joinBlocks grp18.1 b382
  exact b383

set_option maxHeartbeats 0 in
private theorem grp24 : edgeBlock 13 719 6 0 ∧ edgeBlock 13 719 2 64 ∧ edgeBlock 13 719 0 68 ∧ edgeBlock 12 68371 4 0 ∧ edgeBlock 12 68371 4 16 := by
  have b384 : edgeBlock 13 719 3 32 := by decide +kernel
  have b385 : edgeBlock 13 719 2 40 := by decide +kernel
  have b386 : edgeBlock 13 719 2 44 := by decide +kernel
  have b387 : edgeBlock 13 719 3 40 := joinBlocks b385 b386
  have b388 : edgeBlock 13 719 4 32 := joinBlocks b384 b387
  have b389 : edgeBlock 13 719 3 48 := by decide +kernel
  have b390 : edgeBlock 13 719 3 56 := by decide +kernel
  have b391 : edgeBlock 13 719 4 48 := joinBlocks b389 b390
  have b392 : edgeBlock 13 719 5 32 := joinBlocks b388 b391
  have b393 : edgeBlock 13 719 6 0 := joinBlocks grp23 b392
  have b394 : edgeBlock 13 719 2 64 := by decide +kernel
  have b395 : edgeBlock 13 719 0 68 := by decide +kernel
  have b396 : edgeBlock 12 68371 3 0 := by decide +kernel
  have b397 : edgeBlock 12 68371 3 8 := by decide +kernel
  have b398 : edgeBlock 12 68371 4 0 := joinBlocks b396 b397
  have b399 : edgeBlock 12 68371 4 16 := by decide +kernel
  exact ⟨b393, b394, b395, b398, b399⟩

set_option maxHeartbeats 0 in
private theorem grp25 : edgeBlock 13 719 2 68 := by
  have b400 : edgeBlock 12 68371 5 0 := joinBlocks grp24.2.2.2.1 grp24.2.2.2.2
  have b401 : edgeBlock 12 68371 5 32 := by decide +kernel
  have b402 : edgeBlock 12 68371 6 0 := joinBlocks b400 b401
  have b403 : edgeBlock 12 68371 6 64 := by decide +kernel
  have b404 : edgeBlock 12 68371 7 0 := joinBlocks b402 b403
  have b405 : edgeBlock 12 68371 7 128 := by decide +kernel
  have b406 : edgeBlock 12 68371 8 0 := joinBlocks b404 b405
  have b407 : edgeBlock 12 68371 8 256 := by decide +kernel
  have b408 : edgeBlock 12 68371 9 0 := joinBlocks b406 b407
  have b409 : edgeBlock 12 68371 9 512 := by decide +kernel
  have b410 : edgeBlock 12 68371 10 0 := joinBlocks b408 b409
  have b411 : passed 13 68371 := fromEdges (by decide +kernel) b410
  have b412 : edgeBlock 13 719 0 69 := fromChild (p := 68371) (by decide +kernel) b411
  have b413 : edgeBlock 13 719 1 68 := joinBlocks grp24.2.2.1 b412
  have b414 : edgeBlock 13 719 1 70 := by decide +kernel
  have b415 : edgeBlock 13 719 2 68 := joinBlocks b413 b414
  exact b415

set_option maxHeartbeats 0 in
private theorem grp26 : edgeBlock 13 719 7 0 ∧ edgeBlock 13 719 6 128 ∧ edgeBlock 13 719 6 192 := by
  have b416 : edgeBlock 13 719 3 64 := joinBlocks grp24.2.1 grp25
  have b417 : edgeBlock 13 719 2 72 := by decide +kernel
  have b418 : edgeBlock 13 719 2 76 := by decide +kernel
  have b419 : edgeBlock 13 719 3 72 := joinBlocks b417 b418
  have b420 : edgeBlock 13 719 4 64 := joinBlocks b416 b419
  have b421 : edgeBlock 13 719 4 80 := by decide +kernel
  have b422 : edgeBlock 13 719 5 64 := joinBlocks b420 b421
  have b423 : edgeBlock 13 719 5 96 := by decide +kernel
  have b424 : edgeBlock 13 719 6 64 := joinBlocks b422 b423
  have b425 : edgeBlock 13 719 7 0 := joinBlocks grp24.1 b424
  have b426 : edgeBlock 13 719 4 128 := by decide +kernel
  have b427 : edgeBlock 13 719 4 144 := by decide +kernel
  have b428 : edgeBlock 13 719 5 128 := joinBlocks b426 b427
  have b429 : edgeBlock 13 719 5 160 := by decide +kernel
  have b430 : edgeBlock 13 719 6 128 := joinBlocks b428 b429
  have b431 : edgeBlock 13 719 6 192 := by decide +kernel
  exact ⟨b425, b430, b431⟩

set_option maxHeartbeats 0 in
private theorem grp27 : edgeBlock 13 719 11 0 := by
  have b432 : edgeBlock 13 719 7 128 := joinBlocks grp26.2.1 grp26.2.2
  have b433 : edgeBlock 13 719 8 0 := joinBlocks grp26.1 b432
  have b434 : edgeBlock 13 719 6 256 := by decide +kernel
  have b435 : edgeBlock 13 719 6 320 := by decide +kernel
  have b436 : edgeBlock 13 719 7 256 := joinBlocks b434 b435
  have b437 : edgeBlock 13 719 7 384 := by decide +kernel
  have b438 : edgeBlock 13 719 8 256 := joinBlocks b436 b437
  have b439 : edgeBlock 13 719 9 0 := joinBlocks b433 b438
  have b440 : edgeBlock 13 719 8 512 := by decide +kernel
  have b441 : edgeBlock 13 719 8 768 := by decide +kernel
  have b442 : edgeBlock 13 719 9 512 := joinBlocks b440 b441
  have b443 : edgeBlock 13 719 10 0 := joinBlocks b439 b442
  have b444 : edgeBlock 13 719 9 1024 := by decide +kernel
  have b445 : edgeBlock 13 719 9 1536 := by decide +kernel
  have b446 : edgeBlock 13 719 10 1024 := joinBlocks b444 b445
  have b447 : edgeBlock 13 719 11 0 := joinBlocks b443 b446
  exact b447

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 13 719 15 0 := by
  have b448 : edgeBlock 13 719 10 2048 := by decide +kernel
  have b449 : edgeBlock 13 719 10 3072 := by decide +kernel
  have b450 : edgeBlock 13 719 11 2048 := joinBlocks b448 b449
  have b451 : edgeBlock 13 719 12 0 := joinBlocks grp27 b450
  have b452 : edgeBlock 13 719 11 4096 := by decide +kernel
  have b453 : edgeBlock 13 719 11 6144 := by decide +kernel
  have b454 : edgeBlock 13 719 12 4096 := joinBlocks b452 b453
  have b455 : edgeBlock 13 719 13 0 := joinBlocks b451 b454
  have b456 : edgeBlock 13 719 12 8192 := by decide +kernel
  have b457 : edgeBlock 13 719 12 12288 := by decide +kernel
  have b458 : edgeBlock 13 719 13 8192 := joinBlocks b456 b457
  have b459 : edgeBlock 13 719 14 0 := joinBlocks b455 b458
  have b460 : edgeBlock 13 719 13 16384 := by decide +kernel
  have b461 : edgeBlock 13 719 13 24576 := by decide +kernel
  have b462 : edgeBlock 13 719 14 16384 := joinBlocks b460 b461
  have b463 : edgeBlock 13 719 15 0 := joinBlocks b459 b462
  exact b463

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 14 139 1 0 ∧ edgeBlock 14 139 0 2 ∧ edgeBlock 13 1277 1 0 ∧ edgeBlock 13 1277 0 2 ∧ edgeBlock 12 16091 8 0 ∧ edgeBlock 12 16091 8 256 := by
  have b464 : passed 14 719 := fromEdges (by decide +kernel) grp28
  have b465 : edgeBlock 14 139 0 1 := fromChild (p := 719) (by decide +kernel) b464
  have b466 : edgeBlock 14 139 1 0 := joinBlocks grp0.2.2.1 b465
  have b467 : edgeBlock 14 139 0 2 := by decide +kernel
  have b468 : edgeBlock 13 1277 1 0 := by decide +kernel
  have b469 : edgeBlock 13 1277 0 2 := by decide +kernel
  have b470 : edgeBlock 12 16091 4 0 := by decide +kernel
  have b471 : edgeBlock 12 16091 4 16 := by decide +kernel
  have b472 : edgeBlock 12 16091 5 0 := joinBlocks b470 b471
  have b473 : edgeBlock 12 16091 5 32 := by decide +kernel
  have b474 : edgeBlock 12 16091 6 0 := joinBlocks b472 b473
  have b475 : edgeBlock 12 16091 6 64 := by decide +kernel
  have b476 : edgeBlock 12 16091 7 0 := joinBlocks b474 b475
  have b477 : edgeBlock 12 16091 7 128 := by decide +kernel
  have b478 : edgeBlock 12 16091 8 0 := joinBlocks b476 b477
  have b479 : edgeBlock 12 16091 8 256 := by decide +kernel
  exact ⟨b466, b467, b468, b469, b478, b479⟩

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 13 1277 2 0 ∧ edgeBlock 12 19841 2 0 ∧ edgeBlock 11 182239 6 0 ∧ edgeBlock 11 182239 6 64 := by
  have b480 : edgeBlock 12 16091 9 0 := joinBlocks grp29.2.2.2.2.1 grp29.2.2.2.2.2
  have b481 : edgeBlock 12 16091 9 512 := by decide +kernel
  have b482 : edgeBlock 12 16091 10 0 := joinBlocks b480 b481
  have b483 : edgeBlock 12 16091 10 1024 := by decide +kernel
  have b484 : edgeBlock 12 16091 11 0 := joinBlocks b482 b483
  have b485 : edgeBlock 12 16091 11 2048 := by decide +kernel
  have b486 : edgeBlock 12 16091 12 0 := joinBlocks b484 b485
  have b487 : edgeBlock 12 16091 12 4096 := by decide +kernel
  have b488 : edgeBlock 12 16091 13 0 := joinBlocks b486 b487
  have b489 : passed 13 16091 := fromEdges (by decide +kernel) b488
  have b490 : edgeBlock 13 1277 0 3 := fromChild (p := 16091) (by decide +kernel) b489
  have b491 : edgeBlock 13 1277 1 2 := joinBlocks grp29.2.2.2.1 b490
  have b492 : edgeBlock 13 1277 2 0 := joinBlocks grp29.2.2.1 b491
  have b493 : edgeBlock 12 19841 2 0 := by decide +kernel
  have b494 : edgeBlock 11 182239 6 0 := by decide +kernel
  have b495 : edgeBlock 11 182239 6 64 := by decide +kernel
  exact ⟨b492, b493, b494, b495⟩

set_option maxHeartbeats 0 in
private theorem grp31 : edgeBlock 12 19841 1 4 ∧ edgeBlock 10 1290293 6 0 := by
  have b496 : edgeBlock 11 182239 7 0 := joinBlocks grp30.2.2.1 grp30.2.2.2
  have b497 : edgeBlock 11 182239 7 128 := by decide +kernel
  have b498 : edgeBlock 11 182239 8 0 := joinBlocks b496 b497
  have b499 : edgeBlock 11 182239 8 256 := by decide +kernel
  have b500 : edgeBlock 11 182239 9 0 := joinBlocks b498 b499
  have b501 : edgeBlock 11 182239 9 512 := by decide +kernel
  have b502 : edgeBlock 11 182239 10 0 := joinBlocks b500 b501
  have b503 : edgeBlock 11 182239 10 1024 := by decide +kernel
  have b504 : edgeBlock 11 182239 11 0 := joinBlocks b502 b503
  have b505 : passed 12 182239 := fromEdges (by decide +kernel) b504
  have b506 : edgeBlock 12 19841 0 4 := fromChild (p := 182239) (by decide +kernel) b505
  have b507 : edgeBlock 12 19841 0 5 := by decide +kernel
  have b508 : edgeBlock 12 19841 1 4 := joinBlocks b506 b507
  have b509 : edgeBlock 10 1290293 5 0 := by decide +kernel
  have b510 : edgeBlock 10 1290293 5 32 := by decide +kernel
  have b511 : edgeBlock 10 1290293 6 0 := joinBlocks b509 b510
  exact ⟨b508, b511⟩

set_option maxHeartbeats 0 in
private theorem grp32 : edgeBlock 11 281893 3 0 := by
  have b512 : edgeBlock 10 1290293 6 64 := by decide +kernel
  have b513 : edgeBlock 10 1290293 7 0 := joinBlocks grp31.2 b512
  have b514 : edgeBlock 10 1290293 7 128 := by decide +kernel
  have b515 : edgeBlock 10 1290293 8 0 := joinBlocks b513 b514
  have b516 : edgeBlock 10 1290293 8 256 := by decide +kernel
  have b517 : edgeBlock 10 1290293 9 0 := joinBlocks b515 b516
  have b518 : edgeBlock 10 1290293 9 512 := by decide +kernel
  have b519 : edgeBlock 10 1290293 10 0 := joinBlocks b517 b518
  have b520 : passed 11 1290293 := fromEdges (by decide +kernel) b519
  have b521 : edgeBlock 11 281893 0 0 := fromChild (p := 1290293) (by decide +kernel) b520
  have b522 : edgeBlock 11 281893 0 1 := by decide +kernel
  have b523 : edgeBlock 11 281893 1 0 := joinBlocks b521 b522
  have b524 : edgeBlock 11 281893 1 2 := by decide +kernel
  have b525 : edgeBlock 11 281893 2 0 := joinBlocks b523 b524
  have b526 : edgeBlock 11 281893 2 4 := by decide +kernel
  have b527 : edgeBlock 11 281893 3 0 := joinBlocks b525 b526
  exact b527

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 12 19841 0 6 := by
  have b528 : edgeBlock 11 281893 3 8 := by decide +kernel
  have b529 : edgeBlock 11 281893 4 0 := joinBlocks grp32 b528
  have b530 : edgeBlock 11 281893 4 16 := by decide +kernel
  have b531 : edgeBlock 11 281893 5 0 := joinBlocks b529 b530
  have b532 : edgeBlock 11 281893 5 32 := by decide +kernel
  have b533 : edgeBlock 11 281893 6 0 := joinBlocks b531 b532
  have b534 : edgeBlock 11 281893 6 64 := by decide +kernel
  have b535 : edgeBlock 11 281893 7 0 := joinBlocks b533 b534
  have b536 : edgeBlock 11 281893 7 128 := by decide +kernel
  have b537 : edgeBlock 11 281893 8 0 := joinBlocks b535 b536
  have b538 : edgeBlock 11 281893 8 256 := by decide +kernel
  have b539 : edgeBlock 11 281893 9 0 := joinBlocks b537 b538
  have b540 : edgeBlock 11 281893 9 512 := by decide +kernel
  have b541 : edgeBlock 11 281893 10 0 := joinBlocks b539 b540
  have b542 : passed 12 281893 := fromEdges (by decide +kernel) b541
  have b543 : edgeBlock 12 19841 0 6 := fromChild (p := 281893) (by decide +kernel) b542
  exact b543

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 12 19841 9 0 := by
  have b544 : edgeBlock 12 19841 0 7 := by decide +kernel
  have b545 : edgeBlock 12 19841 1 6 := joinBlocks grp33 b544
  have b546 : edgeBlock 12 19841 2 4 := joinBlocks grp31.1 b545
  have b547 : edgeBlock 12 19841 3 0 := joinBlocks grp30.2.1 b546
  have b548 : edgeBlock 12 19841 3 8 := by decide +kernel
  have b549 : edgeBlock 12 19841 4 0 := joinBlocks b547 b548
  have b550 : edgeBlock 12 19841 4 16 := by decide +kernel
  have b551 : edgeBlock 12 19841 5 0 := joinBlocks b549 b550
  have b552 : edgeBlock 12 19841 5 32 := by decide +kernel
  have b553 : edgeBlock 12 19841 6 0 := joinBlocks b551 b552
  have b554 : edgeBlock 12 19841 6 64 := by decide +kernel
  have b555 : edgeBlock 12 19841 7 0 := joinBlocks b553 b554
  have b556 : edgeBlock 12 19841 7 128 := by decide +kernel
  have b557 : edgeBlock 12 19841 8 0 := joinBlocks b555 b556
  have b558 : edgeBlock 12 19841 8 256 := by decide +kernel
  have b559 : edgeBlock 12 19841 9 0 := joinBlocks b557 b558
  exact b559

set_option maxHeartbeats 0 in
private theorem grp35 : edgeBlock 13 1277 3 0 ∧ edgeBlock 13 1277 2 8 ∧ edgeBlock 12 38153 5 0 ∧ edgeBlock 12 38153 5 32 := by
  have b560 : edgeBlock 12 19841 9 512 := by decide +kernel
  have b561 : edgeBlock 12 19841 10 0 := joinBlocks grp34 b560
  have b562 : edgeBlock 12 19841 10 1024 := by decide +kernel
  have b563 : edgeBlock 12 19841 11 0 := joinBlocks b561 b562
  have b564 : edgeBlock 12 19841 11 2048 := by decide +kernel
  have b565 : edgeBlock 12 19841 12 0 := joinBlocks b563 b564
  have b566 : passed 13 19841 := fromEdges (by decide +kernel) b565
  have b567 : edgeBlock 13 1277 0 4 := fromChild (p := 19841) (by decide +kernel) b566
  have b568 : edgeBlock 13 1277 0 5 := by decide +kernel
  have b569 : edgeBlock 13 1277 1 4 := joinBlocks b567 b568
  have b570 : edgeBlock 13 1277 1 6 := by decide +kernel
  have b571 : edgeBlock 13 1277 2 4 := joinBlocks b569 b570
  have b572 : edgeBlock 13 1277 3 0 := joinBlocks grp30.1 b571
  have b573 : edgeBlock 13 1277 2 8 := by decide +kernel
  have b574 : edgeBlock 12 38153 5 0 := by decide +kernel
  have b575 : edgeBlock 12 38153 5 32 := by decide +kernel
  exact ⟨b572, b573, b574, b575⟩

set_option maxHeartbeats 0 in
private theorem grp36 : edgeBlock 13 1277 1 12 ∧ edgeBlock 13 1277 1 14 := by
  have b576 : edgeBlock 12 38153 6 0 := joinBlocks grp35.2.2.1 grp35.2.2.2
  have b577 : edgeBlock 12 38153 6 64 := by decide +kernel
  have b578 : edgeBlock 12 38153 7 0 := joinBlocks b576 b577
  have b579 : edgeBlock 12 38153 7 128 := by decide +kernel
  have b580 : edgeBlock 12 38153 8 0 := joinBlocks b578 b579
  have b581 : edgeBlock 12 38153 8 256 := by decide +kernel
  have b582 : edgeBlock 12 38153 9 0 := joinBlocks b580 b581
  have b583 : edgeBlock 12 38153 9 512 := by decide +kernel
  have b584 : edgeBlock 12 38153 10 0 := joinBlocks b582 b583
  have b585 : edgeBlock 12 38153 10 1024 := by decide +kernel
  have b586 : edgeBlock 12 38153 11 0 := joinBlocks b584 b585
  have b587 : passed 13 38153 := fromEdges (by decide +kernel) b586
  have b588 : edgeBlock 13 1277 0 12 := fromChild (p := 38153) (by decide +kernel) b587
  have b589 : edgeBlock 13 1277 0 13 := by decide +kernel
  have b590 : edgeBlock 13 1277 1 12 := joinBlocks b588 b589
  have b591 : edgeBlock 13 1277 1 14 := by decide +kernel
  exact ⟨b590, b591⟩

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 13 1277 7 0 ∧ edgeBlock 13 1277 7 128 := by
  have b592 : edgeBlock 13 1277 2 12 := joinBlocks grp36.1 grp36.2
  have b593 : edgeBlock 13 1277 3 8 := joinBlocks grp35.2.1 b592
  have b594 : edgeBlock 13 1277 4 0 := joinBlocks grp35.1 b593
  have b595 : edgeBlock 13 1277 4 16 := by decide +kernel
  have b596 : edgeBlock 13 1277 5 0 := joinBlocks b594 b595
  have b597 : edgeBlock 13 1277 3 32 := by decide +kernel
  have b598 : edgeBlock 13 1277 3 40 := by decide +kernel
  have b599 : edgeBlock 13 1277 4 32 := joinBlocks b597 b598
  have b600 : edgeBlock 13 1277 4 48 := by decide +kernel
  have b601 : edgeBlock 13 1277 5 32 := joinBlocks b599 b600
  have b602 : edgeBlock 13 1277 6 0 := joinBlocks b596 b601
  have b603 : edgeBlock 13 1277 5 64 := by decide +kernel
  have b604 : edgeBlock 13 1277 5 96 := by decide +kernel
  have b605 : edgeBlock 13 1277 6 64 := joinBlocks b603 b604
  have b606 : edgeBlock 13 1277 7 0 := joinBlocks b602 b605
  have b607 : edgeBlock 13 1277 7 128 := by decide +kernel
  exact ⟨b606, b607⟩

set_option maxHeartbeats 0 in
private theorem grp38 : edgeBlock 14 139 1 2 := by
  have b608 : edgeBlock 13 1277 8 0 := joinBlocks grp37.1 grp37.2
  have b609 : edgeBlock 13 1277 8 256 := by decide +kernel
  have b610 : edgeBlock 13 1277 9 0 := joinBlocks b608 b609
  have b611 : edgeBlock 13 1277 9 512 := by decide +kernel
  have b612 : edgeBlock 13 1277 10 0 := joinBlocks b610 b611
  have b613 : edgeBlock 13 1277 10 1024 := by decide +kernel
  have b614 : edgeBlock 13 1277 11 0 := joinBlocks b612 b613
  have b615 : edgeBlock 13 1277 11 2048 := by decide +kernel
  have b616 : edgeBlock 13 1277 12 0 := joinBlocks b614 b615
  have b617 : edgeBlock 13 1277 12 4096 := by decide +kernel
  have b618 : edgeBlock 13 1277 13 0 := joinBlocks b616 b617
  have b619 : edgeBlock 13 1277 13 8192 := by decide +kernel
  have b620 : edgeBlock 13 1277 14 0 := joinBlocks b618 b619
  have b621 : passed 14 1277 := fromEdges (by decide +kernel) b620
  have b622 : edgeBlock 14 139 0 3 := fromChild (p := 1277) (by decide +kernel) b621
  have b623 : edgeBlock 14 139 1 2 := joinBlocks grp29.2.1 b622
  exact b623

set_option maxHeartbeats 0 in
private theorem grp39 : edgeBlock 14 139 2 0 ∧ edgeBlock 14 139 1 4 ∧ edgeBlock 13 3529 9 0 ∧ edgeBlock 13 3529 9 512 := by
  have b624 : edgeBlock 14 139 2 0 := joinBlocks grp29.1 grp38
  have b625 : edgeBlock 14 139 1 4 := by decide +kernel
  have b626 : edgeBlock 13 3529 3 0 := by decide +kernel
  have b627 : edgeBlock 13 3529 3 8 := by decide +kernel
  have b628 : edgeBlock 13 3529 4 0 := joinBlocks b626 b627
  have b629 : edgeBlock 13 3529 4 16 := by decide +kernel
  have b630 : edgeBlock 13 3529 5 0 := joinBlocks b628 b629
  have b631 : edgeBlock 13 3529 5 32 := by decide +kernel
  have b632 : edgeBlock 13 3529 6 0 := joinBlocks b630 b631
  have b633 : edgeBlock 13 3529 6 64 := by decide +kernel
  have b634 : edgeBlock 13 3529 7 0 := joinBlocks b632 b633
  have b635 : edgeBlock 13 3529 7 128 := by decide +kernel
  have b636 : edgeBlock 13 3529 8 0 := joinBlocks b634 b635
  have b637 : edgeBlock 13 3529 8 256 := by decide +kernel
  have b638 : edgeBlock 13 3529 9 0 := joinBlocks b636 b637
  have b639 : edgeBlock 13 3529 9 512 := by decide +kernel
  exact ⟨b624, b625, b638, b639⟩

set_option maxHeartbeats 0 in
private theorem grp40 : edgeBlock 14 139 0 6 ∧ edgeBlock 11 36899 4 0 ∧ edgeBlock 11 36899 2 16 ∧ edgeBlock 11 36899 2 20 := by
  have b640 : edgeBlock 13 3529 10 0 := joinBlocks grp39.2.2.1 grp39.2.2.2
  have b641 : edgeBlock 13 3529 10 1024 := by decide +kernel
  have b642 : edgeBlock 13 3529 11 0 := joinBlocks b640 b641
  have b643 : edgeBlock 13 3529 11 2048 := by decide +kernel
  have b644 : edgeBlock 13 3529 12 0 := joinBlocks b642 b643
  have b645 : edgeBlock 13 3529 12 4096 := by decide +kernel
  have b646 : edgeBlock 13 3529 13 0 := joinBlocks b644 b645
  have b647 : passed 14 3529 := fromEdges (by decide +kernel) b646
  have b648 : edgeBlock 14 139 0 6 := fromChild (p := 3529) (by decide +kernel) b647
  have b649 : edgeBlock 11 36899 4 0 := by decide +kernel
  have b650 : edgeBlock 11 36899 1 16 := by decide +kernel
  have b651 : edgeBlock 11 36899 0 18 := by decide +kernel
  have b652 : edgeBlock 11 36899 0 19 := by decide +kernel
  have b653 : edgeBlock 11 36899 1 18 := joinBlocks b651 b652
  have b654 : edgeBlock 11 36899 2 16 := joinBlocks b650 b653
  have b655 : edgeBlock 11 36899 2 20 := by decide +kernel
  exact ⟨b648, b649, b654, b655⟩

set_option maxHeartbeats 0 in
private theorem grp41 : edgeBlock 11 36899 10 0 := by
  have b656 : edgeBlock 11 36899 3 16 := joinBlocks grp40.2.2.1 grp40.2.2.2
  have b657 : edgeBlock 11 36899 3 24 := by decide +kernel
  have b658 : edgeBlock 11 36899 4 16 := joinBlocks b656 b657
  have b659 : edgeBlock 11 36899 5 0 := joinBlocks grp40.2.1 b658
  have b660 : edgeBlock 11 36899 5 32 := by decide +kernel
  have b661 : edgeBlock 11 36899 6 0 := joinBlocks b659 b660
  have b662 : edgeBlock 11 36899 5 64 := by decide +kernel
  have b663 : edgeBlock 11 36899 5 96 := by decide +kernel
  have b664 : edgeBlock 11 36899 6 64 := joinBlocks b662 b663
  have b665 : edgeBlock 11 36899 7 0 := joinBlocks b661 b664
  have b666 : edgeBlock 11 36899 7 128 := by decide +kernel
  have b667 : edgeBlock 11 36899 8 0 := joinBlocks b665 b666
  have b668 : edgeBlock 11 36899 8 256 := by decide +kernel
  have b669 : edgeBlock 11 36899 9 0 := joinBlocks b667 b668
  have b670 : edgeBlock 11 36899 9 512 := by decide +kernel
  have b671 : edgeBlock 11 36899 10 0 := joinBlocks b669 b670
  exact b671

set_option maxHeartbeats 0 in
private theorem grp42 : edgeBlock 12 10037 4 0 := by
  have b672 : edgeBlock 11 36899 10 1024 := by decide +kernel
  have b673 : edgeBlock 11 36899 11 0 := joinBlocks grp41 b672
  have b674 : edgeBlock 11 36899 11 2048 := by decide +kernel
  have b675 : edgeBlock 11 36899 12 0 := joinBlocks b673 b674
  have b676 : edgeBlock 11 36899 12 4096 := by decide +kernel
  have b677 : edgeBlock 11 36899 13 0 := joinBlocks b675 b676
  have b678 : passed 12 36899 := fromEdges (by decide +kernel) b677
  have b679 : edgeBlock 12 10037 0 0 := fromChild (p := 36899) (by decide +kernel) b678
  have b680 : edgeBlock 12 10037 0 1 := by decide +kernel
  have b681 : edgeBlock 12 10037 1 0 := joinBlocks b679 b680
  have b682 : edgeBlock 12 10037 1 2 := by decide +kernel
  have b683 : edgeBlock 12 10037 2 0 := joinBlocks b681 b682
  have b684 : edgeBlock 12 10037 2 4 := by decide +kernel
  have b685 : edgeBlock 12 10037 3 0 := joinBlocks b683 b684
  have b686 : edgeBlock 12 10037 3 8 := by decide +kernel
  have b687 : edgeBlock 12 10037 4 0 := joinBlocks b685 b686
  exact b687

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 12 10037 10 0 := by
  have b688 : edgeBlock 12 10037 2 16 := by decide +kernel
  have b689 : edgeBlock 12 10037 2 20 := by decide +kernel
  have b690 : edgeBlock 12 10037 3 16 := joinBlocks b688 b689
  have b691 : edgeBlock 12 10037 3 24 := by decide +kernel
  have b692 : edgeBlock 12 10037 4 16 := joinBlocks b690 b691
  have b693 : edgeBlock 12 10037 5 0 := joinBlocks grp42 b692
  have b694 : edgeBlock 12 10037 5 32 := by decide +kernel
  have b695 : edgeBlock 12 10037 6 0 := joinBlocks b693 b694
  have b696 : edgeBlock 12 10037 6 64 := by decide +kernel
  have b697 : edgeBlock 12 10037 7 0 := joinBlocks b695 b696
  have b698 : edgeBlock 12 10037 7 128 := by decide +kernel
  have b699 : edgeBlock 12 10037 8 0 := joinBlocks b697 b698
  have b700 : edgeBlock 12 10037 8 256 := by decide +kernel
  have b701 : edgeBlock 12 10037 9 0 := joinBlocks b699 b700
  have b702 : edgeBlock 12 10037 9 512 := by decide +kernel
  have b703 : edgeBlock 12 10037 10 0 := joinBlocks b701 b702
  exact b703

set_option maxHeartbeats 0 in
private theorem grp44 : edgeBlock 13 2213 2 0 ∧ edgeBlock 12 17159 1 0 ∧ edgeBlock 12 17159 0 2 ∧ edgeBlock 10 562427 0 0 ∧ edgeBlock 9 3068431 9 0 := by
  have b704 : edgeBlock 12 10037 10 1024 := by decide +kernel
  have b705 : edgeBlock 12 10037 11 0 := joinBlocks grp43 b704
  have b706 : edgeBlock 12 10037 11 2048 := by decide +kernel
  have b707 : edgeBlock 12 10037 12 0 := joinBlocks b705 b706
  have b708 : edgeBlock 12 10037 12 4096 := by decide +kernel
  have b709 : edgeBlock 12 10037 13 0 := joinBlocks b707 b708
  have b710 : passed 13 10037 := fromEdges (by decide +kernel) b709
  have b711 : edgeBlock 13 2213 0 0 := fromChild (p := 10037) (by decide +kernel) b710
  have b712 : edgeBlock 13 2213 0 1 := by decide +kernel
  have b713 : edgeBlock 13 2213 1 0 := joinBlocks b711 b712
  have b714 : edgeBlock 13 2213 1 2 := by decide +kernel
  have b715 : edgeBlock 13 2213 2 0 := joinBlocks b713 b714
  have b716 : edgeBlock 12 17159 1 0 := by decide +kernel
  have b717 : edgeBlock 12 17159 0 2 := by decide +kernel
  have b718 : edgeBlock 10 562427 0 0 := by decide +kernel
  have b719 : edgeBlock 9 3068431 9 0 := by decide +kernel
  exact ⟨b715, b716, b717, b718, b719⟩

set_option maxHeartbeats 0 in
private theorem grp45 : edgeBlock 10 562427 5 0 ∧ edgeBlock 10 562427 5 32 := by
  have b720 : edgeBlock 9 3068431 9 512 := by decide +kernel
  have b721 : edgeBlock 9 3068431 10 0 := joinBlocks grp44.2.2.2.2 b720
  have b722 : edgeBlock 9 3068431 10 1024 := by decide +kernel
  have b723 : edgeBlock 9 3068431 11 0 := joinBlocks b721 b722
  have b724 : passed 10 3068431 := fromEdges (by decide +kernel) b723
  have b725 : edgeBlock 10 562427 0 1 := fromChild (p := 3068431) (by decide +kernel) b724
  have b726 : edgeBlock 10 562427 1 0 := joinBlocks grp44.2.2.2.1 b725
  have b727 : edgeBlock 10 562427 1 2 := by decide +kernel
  have b728 : edgeBlock 10 562427 2 0 := joinBlocks b726 b727
  have b729 : edgeBlock 10 562427 2 4 := by decide +kernel
  have b730 : edgeBlock 10 562427 3 0 := joinBlocks b728 b729
  have b731 : edgeBlock 10 562427 3 8 := by decide +kernel
  have b732 : edgeBlock 10 562427 4 0 := joinBlocks b730 b731
  have b733 : edgeBlock 10 562427 4 16 := by decide +kernel
  have b734 : edgeBlock 10 562427 5 0 := joinBlocks b732 b733
  have b735 : edgeBlock 10 562427 5 32 := by decide +kernel
  exact ⟨b734, b735⟩

set_option maxHeartbeats 0 in
private theorem grp46 : edgeBlock 11 182813 1 0 ∧ edgeBlock 11 182813 1 2 := by
  have b736 : edgeBlock 10 562427 6 0 := joinBlocks grp45.1 grp45.2
  have b737 : edgeBlock 10 562427 6 64 := by decide +kernel
  have b738 : edgeBlock 10 562427 7 0 := joinBlocks b736 b737
  have b739 : edgeBlock 10 562427 7 128 := by decide +kernel
  have b740 : edgeBlock 10 562427 8 0 := joinBlocks b738 b739
  have b741 : edgeBlock 10 562427 8 256 := by decide +kernel
  have b742 : edgeBlock 10 562427 9 0 := joinBlocks b740 b741
  have b743 : edgeBlock 10 562427 9 512 := by decide +kernel
  have b744 : edgeBlock 10 562427 10 0 := joinBlocks b742 b743
  have b745 : edgeBlock 10 562427 10 1024 := by decide +kernel
  have b746 : edgeBlock 10 562427 11 0 := joinBlocks b744 b745
  have b747 : passed 11 562427 := fromEdges (by decide +kernel) b746
  have b748 : edgeBlock 11 182813 0 0 := fromChild (p := 562427) (by decide +kernel) b747
  have b749 : edgeBlock 11 182813 0 1 := by decide +kernel
  have b750 : edgeBlock 11 182813 1 0 := joinBlocks b748 b749
  have b751 : edgeBlock 11 182813 1 2 := by decide +kernel
  exact ⟨b750, b751⟩

set_option maxHeartbeats 0 in
private theorem grp47 : edgeBlock 11 182813 9 0 ∧ edgeBlock 11 182813 9 512 := by
  have b752 : edgeBlock 11 182813 2 0 := joinBlocks grp46.1 grp46.2
  have b753 : edgeBlock 11 182813 2 4 := by decide +kernel
  have b754 : edgeBlock 11 182813 3 0 := joinBlocks b752 b753
  have b755 : edgeBlock 11 182813 3 8 := by decide +kernel
  have b756 : edgeBlock 11 182813 4 0 := joinBlocks b754 b755
  have b757 : edgeBlock 11 182813 4 16 := by decide +kernel
  have b758 : edgeBlock 11 182813 5 0 := joinBlocks b756 b757
  have b759 : edgeBlock 11 182813 5 32 := by decide +kernel
  have b760 : edgeBlock 11 182813 6 0 := joinBlocks b758 b759
  have b761 : edgeBlock 11 182813 6 64 := by decide +kernel
  have b762 : edgeBlock 11 182813 7 0 := joinBlocks b760 b761
  have b763 : edgeBlock 11 182813 7 128 := by decide +kernel
  have b764 : edgeBlock 11 182813 8 0 := joinBlocks b762 b763
  have b765 : edgeBlock 11 182813 8 256 := by decide +kernel
  have b766 : edgeBlock 11 182813 9 0 := joinBlocks b764 b765
  have b767 : edgeBlock 11 182813 9 512 := by decide +kernel
  exact ⟨b766, b767⟩

set_option maxHeartbeats 0 in
private theorem grp48 : edgeBlock 12 17159 6 0 ∧ edgeBlock 12 17159 6 64 := by
  have b768 : edgeBlock 11 182813 10 0 := joinBlocks grp47.1 grp47.2
  have b769 : edgeBlock 11 182813 10 1024 := by decide +kernel
  have b770 : edgeBlock 11 182813 11 0 := joinBlocks b768 b769
  have b771 : passed 12 182813 := fromEdges (by decide +kernel) b770
  have b772 : edgeBlock 12 17159 0 3 := fromChild (p := 182813) (by decide +kernel) b771
  have b773 : edgeBlock 12 17159 1 2 := joinBlocks grp44.2.2.1 b772
  have b774 : edgeBlock 12 17159 2 0 := joinBlocks grp44.2.1 b773
  have b775 : edgeBlock 12 17159 2 4 := by decide +kernel
  have b776 : edgeBlock 12 17159 3 0 := joinBlocks b774 b775
  have b777 : edgeBlock 12 17159 3 8 := by decide +kernel
  have b778 : edgeBlock 12 17159 4 0 := joinBlocks b776 b777
  have b779 : edgeBlock 12 17159 4 16 := by decide +kernel
  have b780 : edgeBlock 12 17159 5 0 := joinBlocks b778 b779
  have b781 : edgeBlock 12 17159 5 32 := by decide +kernel
  have b782 : edgeBlock 12 17159 6 0 := joinBlocks b780 b781
  have b783 : edgeBlock 12 17159 6 64 := by decide +kernel
  exact ⟨b782, b783⟩

set_option maxHeartbeats 0 in
private theorem grp49 : edgeBlock 13 2213 1 4 ∧ edgeBlock 13 2213 1 6 := by
  have b784 : edgeBlock 12 17159 7 0 := joinBlocks grp48.1 grp48.2
  have b785 : edgeBlock 12 17159 7 128 := by decide +kernel
  have b786 : edgeBlock 12 17159 8 0 := joinBlocks b784 b785
  have b787 : edgeBlock 12 17159 8 256 := by decide +kernel
  have b788 : edgeBlock 12 17159 9 0 := joinBlocks b786 b787
  have b789 : edgeBlock 12 17159 9 512 := by decide +kernel
  have b790 : edgeBlock 12 17159 10 0 := joinBlocks b788 b789
  have b791 : edgeBlock 12 17159 10 1024 := by decide +kernel
  have b792 : edgeBlock 12 17159 11 0 := joinBlocks b790 b791
  have b793 : edgeBlock 12 17159 11 2048 := by decide +kernel
  have b794 : edgeBlock 12 17159 12 0 := joinBlocks b792 b793
  have b795 : passed 13 17159 := fromEdges (by decide +kernel) b794
  have b796 : edgeBlock 13 2213 0 4 := fromChild (p := 17159) (by decide +kernel) b795
  have b797 : edgeBlock 13 2213 0 5 := by decide +kernel
  have b798 : edgeBlock 13 2213 1 4 := joinBlocks b796 b797
  have b799 : edgeBlock 13 2213 1 6 := by decide +kernel
  exact ⟨b798, b799⟩

set_option maxHeartbeats 0 in
private theorem grp50 : edgeBlock 13 2213 7 0 := by
  have b800 : edgeBlock 13 2213 2 4 := joinBlocks grp49.1 grp49.2
  have b801 : edgeBlock 13 2213 3 0 := joinBlocks grp44.1 b800
  have b802 : edgeBlock 13 2213 2 8 := by decide +kernel
  have b803 : edgeBlock 13 2213 0 12 := by decide +kernel
  have b804 : edgeBlock 13 2213 0 13 := by decide +kernel
  have b805 : edgeBlock 13 2213 1 12 := joinBlocks b803 b804
  have b806 : edgeBlock 13 2213 1 14 := by decide +kernel
  have b807 : edgeBlock 13 2213 2 12 := joinBlocks b805 b806
  have b808 : edgeBlock 13 2213 3 8 := joinBlocks b802 b807
  have b809 : edgeBlock 13 2213 4 0 := joinBlocks b801 b808
  have b810 : edgeBlock 13 2213 4 16 := by decide +kernel
  have b811 : edgeBlock 13 2213 5 0 := joinBlocks b809 b810
  have b812 : edgeBlock 13 2213 5 32 := by decide +kernel
  have b813 : edgeBlock 13 2213 6 0 := joinBlocks b811 b812
  have b814 : edgeBlock 13 2213 6 64 := by decide +kernel
  have b815 : edgeBlock 13 2213 7 0 := joinBlocks b813 b814
  exact b815

set_option maxHeartbeats 0 in
private theorem grp51 : edgeBlock 14 139 2 4 := by
  have b816 : edgeBlock 13 2213 7 128 := by decide +kernel
  have b817 : edgeBlock 13 2213 8 0 := joinBlocks grp50 b816
  have b818 : edgeBlock 13 2213 8 256 := by decide +kernel
  have b819 : edgeBlock 13 2213 9 0 := joinBlocks b817 b818
  have b820 : edgeBlock 13 2213 9 512 := by decide +kernel
  have b821 : edgeBlock 13 2213 10 0 := joinBlocks b819 b820
  have b822 : edgeBlock 13 2213 10 1024 := by decide +kernel
  have b823 : edgeBlock 13 2213 11 0 := joinBlocks b821 b822
  have b824 : edgeBlock 13 2213 11 2048 := by decide +kernel
  have b825 : edgeBlock 13 2213 12 0 := joinBlocks b823 b824
  have b826 : edgeBlock 13 2213 12 4096 := by decide +kernel
  have b827 : edgeBlock 13 2213 13 0 := joinBlocks b825 b826
  have b828 : passed 14 2213 := fromEdges (by decide +kernel) b827
  have b829 : edgeBlock 14 139 0 7 := fromChild (p := 2213) (by decide +kernel) b828
  have b830 : edgeBlock 14 139 1 6 := joinBlocks grp40.1 b829
  have b831 : edgeBlock 14 139 2 4 := joinBlocks grp39.2.1 b830
  exact b831

set_option maxHeartbeats 0 in
private theorem grp52 : edgeBlock 14 139 4 0 ∧ edgeBlock 14 139 1 16 ∧ edgeBlock 13 6221 0 0 ∧ edgeBlock 12 55381 8 0 := by
  have b832 : edgeBlock 14 139 3 0 := joinBlocks grp39.1 grp51
  have b833 : edgeBlock 14 139 3 8 := by decide +kernel
  have b834 : edgeBlock 14 139 4 0 := joinBlocks b832 b833
  have b835 : edgeBlock 14 139 1 16 := by decide +kernel
  have b836 : edgeBlock 13 6221 0 0 := by decide +kernel
  have b837 : edgeBlock 12 55381 3 0 := by decide +kernel
  have b838 : edgeBlock 12 55381 3 8 := by decide +kernel
  have b839 : edgeBlock 12 55381 4 0 := joinBlocks b837 b838
  have b840 : edgeBlock 12 55381 4 16 := by decide +kernel
  have b841 : edgeBlock 12 55381 5 0 := joinBlocks b839 b840
  have b842 : edgeBlock 12 55381 5 32 := by decide +kernel
  have b843 : edgeBlock 12 55381 6 0 := joinBlocks b841 b842
  have b844 : edgeBlock 12 55381 6 64 := by decide +kernel
  have b845 : edgeBlock 12 55381 7 0 := joinBlocks b843 b844
  have b846 : edgeBlock 12 55381 7 128 := by decide +kernel
  have b847 : edgeBlock 12 55381 8 0 := joinBlocks b845 b846
  exact ⟨b834, b835, b836, b847⟩

set_option maxHeartbeats 0 in
private theorem grp53 : edgeBlock 13 6221 4 0 ∧ edgeBlock 13 6221 4 16 := by
  have b848 : edgeBlock 12 55381 8 256 := by decide +kernel
  have b849 : edgeBlock 12 55381 9 0 := joinBlocks grp52.2.2.2 b848
  have b850 : edgeBlock 12 55381 9 512 := by decide +kernel
  have b851 : edgeBlock 12 55381 10 0 := joinBlocks b849 b850
  have b852 : edgeBlock 12 55381 10 1024 := by decide +kernel
  have b853 : edgeBlock 12 55381 11 0 := joinBlocks b851 b852
  have b854 : passed 13 55381 := fromEdges (by decide +kernel) b853
  have b855 : edgeBlock 13 6221 0 1 := fromChild (p := 55381) (by decide +kernel) b854
  have b856 : edgeBlock 13 6221 1 0 := joinBlocks grp52.2.2.1 b855
  have b857 : edgeBlock 13 6221 1 2 := by decide +kernel
  have b858 : edgeBlock 13 6221 2 0 := joinBlocks b856 b857
  have b859 : edgeBlock 13 6221 2 4 := by decide +kernel
  have b860 : edgeBlock 13 6221 3 0 := joinBlocks b858 b859
  have b861 : edgeBlock 13 6221 3 8 := by decide +kernel
  have b862 : edgeBlock 13 6221 4 0 := joinBlocks b860 b861
  have b863 : edgeBlock 13 6221 4 16 := by decide +kernel
  exact ⟨b862, b863⟩

set_option maxHeartbeats 0 in
private theorem grp54 : passed 14 6221 := by
  have b864 : edgeBlock 13 6221 5 0 := joinBlocks grp53.1 grp53.2
  have b865 : edgeBlock 13 6221 5 32 := by decide +kernel
  have b866 : edgeBlock 13 6221 6 0 := joinBlocks b864 b865
  have b867 : edgeBlock 13 6221 6 64 := by decide +kernel
  have b868 : edgeBlock 13 6221 7 0 := joinBlocks b866 b867
  have b869 : edgeBlock 13 6221 7 128 := by decide +kernel
  have b870 : edgeBlock 13 6221 8 0 := joinBlocks b868 b869
  have b871 : edgeBlock 13 6221 8 256 := by decide +kernel
  have b872 : edgeBlock 13 6221 9 0 := joinBlocks b870 b871
  have b873 : edgeBlock 13 6221 9 512 := by decide +kernel
  have b874 : edgeBlock 13 6221 10 0 := joinBlocks b872 b873
  have b875 : edgeBlock 13 6221 10 1024 := by decide +kernel
  have b876 : edgeBlock 13 6221 11 0 := joinBlocks b874 b875
  have b877 : edgeBlock 13 6221 11 2048 := by decide +kernel
  have b878 : edgeBlock 13 6221 12 0 := joinBlocks b876 b877
  have b879 : passed 14 6221 := fromEdges (by decide +kernel) b878
  exact b879

set_option maxHeartbeats 0 in
private theorem grp55 : edgeBlock 14 139 0 18 ∧ edgeBlock 13 4957 11 0 := by
  have b880 : edgeBlock 14 139 0 18 := fromChild (p := 6221) (by decide +kernel) grp54
  have b881 : edgeBlock 13 4957 4 0 := by decide +kernel
  have b882 : edgeBlock 13 4957 4 16 := by decide +kernel
  have b883 : edgeBlock 13 4957 5 0 := joinBlocks b881 b882
  have b884 : edgeBlock 13 4957 5 32 := by decide +kernel
  have b885 : edgeBlock 13 4957 6 0 := joinBlocks b883 b884
  have b886 : edgeBlock 13 4957 6 64 := by decide +kernel
  have b887 : edgeBlock 13 4957 7 0 := joinBlocks b885 b886
  have b888 : edgeBlock 13 4957 7 128 := by decide +kernel
  have b889 : edgeBlock 13 4957 8 0 := joinBlocks b887 b888
  have b890 : edgeBlock 13 4957 8 256 := by decide +kernel
  have b891 : edgeBlock 13 4957 9 0 := joinBlocks b889 b890
  have b892 : edgeBlock 13 4957 9 512 := by decide +kernel
  have b893 : edgeBlock 13 4957 10 0 := joinBlocks b891 b892
  have b894 : edgeBlock 13 4957 10 1024 := by decide +kernel
  have b895 : edgeBlock 13 4957 11 0 := joinBlocks b893 b894
  exact ⟨b880, b895⟩

set_option maxHeartbeats 0 in
private theorem grp56 : edgeBlock 14 139 2 16 ∧ edgeBlock 14 139 0 20 ∧ edgeBlock 13 5171 1 0 ∧ edgeBlock 13 5171 0 2 ∧ edgeBlock 11 236021 0 0 ∧ passed 11 1684883 := by
  have b896 : edgeBlock 13 4957 11 2048 := by decide +kernel
  have b897 : edgeBlock 13 4957 12 0 := joinBlocks grp55.2 b896
  have b898 : passed 14 4957 := fromEdges (by decide +kernel) b897
  have b899 : edgeBlock 14 139 0 19 := fromChild (p := 4957) (by decide +kernel) b898
  have b900 : edgeBlock 14 139 1 18 := joinBlocks grp55.1 b899
  have b901 : edgeBlock 14 139 2 16 := joinBlocks grp52.2.1 b900
  have b902 : edgeBlock 14 139 0 20 := by decide +kernel
  have b903 : edgeBlock 13 5171 1 0 := by decide +kernel
  have b904 : edgeBlock 13 5171 0 2 := by decide +kernel
  have b905 : edgeBlock 11 236021 0 0 := by decide +kernel
  have b906 : edgeBlock 10 1684883 8 0 := by decide +kernel
  have b907 : edgeBlock 10 1684883 8 256 := by decide +kernel
  have b908 : edgeBlock 10 1684883 9 0 := joinBlocks b906 b907
  have b909 : edgeBlock 10 1684883 9 512 := by decide +kernel
  have b910 : edgeBlock 10 1684883 10 0 := joinBlocks b908 b909
  have b911 : passed 11 1684883 := fromEdges (by decide +kernel) b910
  exact ⟨b901, b902, b903, b904, b905, b911⟩

set_option maxHeartbeats 0 in
private theorem grp57 : edgeBlock 11 236021 8 0 := by
  have b912 : edgeBlock 11 236021 0 1 := fromChild (p := 1684883) (by decide +kernel) grp56.2.2.2.2.2
  have b913 : edgeBlock 11 236021 1 0 := joinBlocks grp56.2.2.2.2.1 b912
  have b914 : edgeBlock 11 236021 1 2 := by decide +kernel
  have b915 : edgeBlock 11 236021 2 0 := joinBlocks b913 b914
  have b916 : edgeBlock 11 236021 2 4 := by decide +kernel
  have b917 : edgeBlock 11 236021 3 0 := joinBlocks b915 b916
  have b918 : edgeBlock 11 236021 3 8 := by decide +kernel
  have b919 : edgeBlock 11 236021 4 0 := joinBlocks b917 b918
  have b920 : edgeBlock 11 236021 4 16 := by decide +kernel
  have b921 : edgeBlock 11 236021 5 0 := joinBlocks b919 b920
  have b922 : edgeBlock 11 236021 5 32 := by decide +kernel
  have b923 : edgeBlock 11 236021 6 0 := joinBlocks b921 b922
  have b924 : edgeBlock 11 236021 6 64 := by decide +kernel
  have b925 : edgeBlock 11 236021 7 0 := joinBlocks b923 b924
  have b926 : edgeBlock 11 236021 7 128 := by decide +kernel
  have b927 : edgeBlock 11 236021 8 0 := joinBlocks b925 b926
  exact b927

set_option maxHeartbeats 0 in
private theorem grp58 : edgeBlock 12 35963 4 0 := by
  have b928 : edgeBlock 11 236021 8 256 := by decide +kernel
  have b929 : edgeBlock 11 236021 9 0 := joinBlocks grp57 b928
  have b930 : edgeBlock 11 236021 9 512 := by decide +kernel
  have b931 : edgeBlock 11 236021 10 0 := joinBlocks b929 b930
  have b932 : edgeBlock 11 236021 10 1024 := by decide +kernel
  have b933 : edgeBlock 11 236021 11 0 := joinBlocks b931 b932
  have b934 : passed 12 236021 := fromEdges (by decide +kernel) b933
  have b935 : edgeBlock 12 35963 0 0 := fromChild (p := 236021) (by decide +kernel) b934
  have b936 : edgeBlock 12 35963 0 1 := by decide +kernel
  have b937 : edgeBlock 12 35963 1 0 := joinBlocks b935 b936
  have b938 : edgeBlock 12 35963 1 2 := by decide +kernel
  have b939 : edgeBlock 12 35963 2 0 := joinBlocks b937 b938
  have b940 : edgeBlock 12 35963 2 4 := by decide +kernel
  have b941 : edgeBlock 12 35963 3 0 := joinBlocks b939 b940
  have b942 : edgeBlock 12 35963 3 8 := by decide +kernel
  have b943 : edgeBlock 12 35963 4 0 := joinBlocks b941 b942
  exact b943

set_option maxHeartbeats 0 in
private theorem grp59 : edgeBlock 13 5171 0 3 := by
  have b944 : edgeBlock 12 35963 4 16 := by decide +kernel
  have b945 : edgeBlock 12 35963 5 0 := joinBlocks grp58 b944
  have b946 : edgeBlock 12 35963 5 32 := by decide +kernel
  have b947 : edgeBlock 12 35963 6 0 := joinBlocks b945 b946
  have b948 : edgeBlock 12 35963 6 64 := by decide +kernel
  have b949 : edgeBlock 12 35963 7 0 := joinBlocks b947 b948
  have b950 : edgeBlock 12 35963 7 128 := by decide +kernel
  have b951 : edgeBlock 12 35963 8 0 := joinBlocks b949 b950
  have b952 : edgeBlock 12 35963 8 256 := by decide +kernel
  have b953 : edgeBlock 12 35963 9 0 := joinBlocks b951 b952
  have b954 : edgeBlock 12 35963 9 512 := by decide +kernel
  have b955 : edgeBlock 12 35963 10 0 := joinBlocks b953 b954
  have b956 : edgeBlock 12 35963 10 1024 := by decide +kernel
  have b957 : edgeBlock 12 35963 11 0 := joinBlocks b955 b956
  have b958 : passed 13 35963 := fromEdges (by decide +kernel) b957
  have b959 : edgeBlock 13 5171 0 3 := fromChild (p := 35963) (by decide +kernel) b958
  exact b959

set_option maxHeartbeats 0 in
private theorem grp60 : edgeBlock 13 5171 9 0 := by
  have b960 : edgeBlock 13 5171 1 2 := joinBlocks grp56.2.2.2.1 grp59
  have b961 : edgeBlock 13 5171 2 0 := joinBlocks grp56.2.2.1 b960
  have b962 : edgeBlock 13 5171 2 4 := by decide +kernel
  have b963 : edgeBlock 13 5171 3 0 := joinBlocks b961 b962
  have b964 : edgeBlock 13 5171 3 8 := by decide +kernel
  have b965 : edgeBlock 13 5171 4 0 := joinBlocks b963 b964
  have b966 : edgeBlock 13 5171 4 16 := by decide +kernel
  have b967 : edgeBlock 13 5171 5 0 := joinBlocks b965 b966
  have b968 : edgeBlock 13 5171 5 32 := by decide +kernel
  have b969 : edgeBlock 13 5171 6 0 := joinBlocks b967 b968
  have b970 : edgeBlock 13 5171 6 64 := by decide +kernel
  have b971 : edgeBlock 13 5171 7 0 := joinBlocks b969 b970
  have b972 : edgeBlock 13 5171 7 128 := by decide +kernel
  have b973 : edgeBlock 13 5171 8 0 := joinBlocks b971 b972
  have b974 : edgeBlock 13 5171 8 256 := by decide +kernel
  have b975 : edgeBlock 13 5171 9 0 := joinBlocks b973 b974
  exact b975

set_option maxHeartbeats 0 in
private theorem grp61 : edgeBlock 14 139 3 16 ∧ edgeBlock 14 139 0 24 ∧ edgeBlock 12 25943 0 0 ∧ edgeBlock 11 137869 9 0 ∧ edgeBlock 11 137869 9 512 := by
  have b976 : edgeBlock 13 5171 9 512 := by decide +kernel
  have b977 : edgeBlock 13 5171 10 0 := joinBlocks grp60 b976
  have b978 : edgeBlock 13 5171 10 1024 := by decide +kernel
  have b979 : edgeBlock 13 5171 11 0 := joinBlocks b977 b978
  have b980 : edgeBlock 13 5171 11 2048 := by decide +kernel
  have b981 : edgeBlock 13 5171 12 0 := joinBlocks b979 b980
  have b982 : passed 14 5171 := fromEdges (by decide +kernel) b981
  have b983 : edgeBlock 14 139 0 21 := fromChild (p := 5171) (by decide +kernel) b982
  have b984 : edgeBlock 14 139 1 20 := joinBlocks grp56.2.1 b983
  have b985 : edgeBlock 14 139 1 22 := by decide +kernel
  have b986 : edgeBlock 14 139 2 20 := joinBlocks b984 b985
  have b987 : edgeBlock 14 139 3 16 := joinBlocks grp56.1 b986
  have b988 : edgeBlock 14 139 0 24 := by decide +kernel
  have b989 : edgeBlock 12 25943 0 0 := by decide +kernel
  have b990 : edgeBlock 11 137869 9 0 := by decide +kernel
  have b991 : edgeBlock 11 137869 9 512 := by decide +kernel
  exact ⟨b987, b988, b989, b990, b991⟩

set_option maxHeartbeats 0 in
private theorem grp62 : edgeBlock 12 25943 6 0 := by
  have b992 : edgeBlock 11 137869 10 0 := joinBlocks grp61.2.2.2.1 grp61.2.2.2.2
  have b993 : edgeBlock 11 137869 10 1024 := by decide +kernel
  have b994 : edgeBlock 11 137869 11 0 := joinBlocks b992 b993
  have b995 : passed 12 137869 := fromEdges (by decide +kernel) b994
  have b996 : edgeBlock 12 25943 0 1 := fromChild (p := 137869) (by decide +kernel) b995
  have b997 : edgeBlock 12 25943 1 0 := joinBlocks grp61.2.2.1 b996
  have b998 : edgeBlock 12 25943 1 2 := by decide +kernel
  have b999 : edgeBlock 12 25943 2 0 := joinBlocks b997 b998
  have b1000 : edgeBlock 12 25943 2 4 := by decide +kernel
  have b1001 : edgeBlock 12 25943 3 0 := joinBlocks b999 b1000
  have b1002 : edgeBlock 12 25943 3 8 := by decide +kernel
  have b1003 : edgeBlock 12 25943 4 0 := joinBlocks b1001 b1002
  have b1004 : edgeBlock 12 25943 4 16 := by decide +kernel
  have b1005 : edgeBlock 12 25943 5 0 := joinBlocks b1003 b1004
  have b1006 : edgeBlock 12 25943 5 32 := by decide +kernel
  have b1007 : edgeBlock 12 25943 6 0 := joinBlocks b1005 b1006
  exact b1007

set_option maxHeartbeats 0 in
private theorem grp63 : edgeBlock 13 6007 0 0 ∧ edgeBlock 11 161093 2 0 ∧ edgeBlock 10 1058303 6 0 := by
  have b1008 : edgeBlock 12 25943 6 64 := by decide +kernel
  have b1009 : edgeBlock 12 25943 7 0 := joinBlocks grp62 b1008
  have b1010 : edgeBlock 12 25943 7 128 := by decide +kernel
  have b1011 : edgeBlock 12 25943 8 0 := joinBlocks b1009 b1010
  have b1012 : edgeBlock 12 25943 8 256 := by decide +kernel
  have b1013 : edgeBlock 12 25943 9 0 := joinBlocks b1011 b1012
  have b1014 : edgeBlock 12 25943 9 512 := by decide +kernel
  have b1015 : edgeBlock 12 25943 10 0 := joinBlocks b1013 b1014
  have b1016 : edgeBlock 12 25943 10 1024 := by decide +kernel
  have b1017 : edgeBlock 12 25943 11 0 := joinBlocks b1015 b1016
  have b1018 : edgeBlock 12 25943 11 2048 := by decide +kernel
  have b1019 : edgeBlock 12 25943 12 0 := joinBlocks b1017 b1018
  have b1020 : passed 13 25943 := fromEdges (by decide +kernel) b1019
  have b1021 : edgeBlock 13 6007 0 0 := fromChild (p := 25943) (by decide +kernel) b1020
  have b1022 : edgeBlock 11 161093 2 0 := by decide +kernel
  have b1023 : edgeBlock 10 1058303 6 0 := by decide +kernel
  exact ⟨b1021, b1022, b1023⟩

set_option maxHeartbeats 0 in
private theorem grp64 : edgeBlock 11 161093 3 0 ∧ edgeBlock 11 161093 3 8 := by
  have b1024 : edgeBlock 10 1058303 6 64 := by decide +kernel
  have b1025 : edgeBlock 10 1058303 7 0 := joinBlocks grp63.2.2 b1024
  have b1026 : edgeBlock 10 1058303 7 128 := by decide +kernel
  have b1027 : edgeBlock 10 1058303 8 0 := joinBlocks b1025 b1026
  have b1028 : edgeBlock 10 1058303 8 256 := by decide +kernel
  have b1029 : edgeBlock 10 1058303 9 0 := joinBlocks b1027 b1028
  have b1030 : edgeBlock 10 1058303 9 512 := by decide +kernel
  have b1031 : edgeBlock 10 1058303 10 0 := joinBlocks b1029 b1030
  have b1032 : passed 11 1058303 := fromEdges (by decide +kernel) b1031
  have b1033 : edgeBlock 11 161093 0 4 := fromChild (p := 1058303) (by decide +kernel) b1032
  have b1034 : edgeBlock 11 161093 0 5 := by decide +kernel
  have b1035 : edgeBlock 11 161093 1 4 := joinBlocks b1033 b1034
  have b1036 : edgeBlock 11 161093 1 6 := by decide +kernel
  have b1037 : edgeBlock 11 161093 2 4 := joinBlocks b1035 b1036
  have b1038 : edgeBlock 11 161093 3 0 := joinBlocks grp63.2.1 b1037
  have b1039 : edgeBlock 11 161093 3 8 := by decide +kernel
  exact ⟨b1038, b1039⟩

set_option maxHeartbeats 0 in
private theorem grp65 : passed 12 161093 := by
  have b1040 : edgeBlock 11 161093 4 0 := joinBlocks grp64.1 grp64.2
  have b1041 : edgeBlock 11 161093 4 16 := by decide +kernel
  have b1042 : edgeBlock 11 161093 5 0 := joinBlocks b1040 b1041
  have b1043 : edgeBlock 11 161093 5 32 := by decide +kernel
  have b1044 : edgeBlock 11 161093 6 0 := joinBlocks b1042 b1043
  have b1045 : edgeBlock 11 161093 6 64 := by decide +kernel
  have b1046 : edgeBlock 11 161093 7 0 := joinBlocks b1044 b1045
  have b1047 : edgeBlock 11 161093 7 128 := by decide +kernel
  have b1048 : edgeBlock 11 161093 8 0 := joinBlocks b1046 b1047
  have b1049 : edgeBlock 11 161093 8 256 := by decide +kernel
  have b1050 : edgeBlock 11 161093 9 0 := joinBlocks b1048 b1049
  have b1051 : edgeBlock 11 161093 9 512 := by decide +kernel
  have b1052 : edgeBlock 11 161093 10 0 := joinBlocks b1050 b1051
  have b1053 : edgeBlock 11 161093 10 1024 := by decide +kernel
  have b1054 : edgeBlock 11 161093 11 0 := joinBlocks b1052 b1053
  have b1055 : passed 12 161093 := fromEdges (by decide +kernel) b1054
  exact b1055

set_option maxHeartbeats 0 in
private theorem grp66 : edgeBlock 12 33317 7 0 ∧ edgeBlock 12 33317 7 128 := by
  have b1056 : edgeBlock 12 33317 0 0 := fromChild (p := 161093) (by decide +kernel) grp65
  have b1057 : edgeBlock 12 33317 0 1 := by decide +kernel
  have b1058 : edgeBlock 12 33317 1 0 := joinBlocks b1056 b1057
  have b1059 : edgeBlock 12 33317 1 2 := by decide +kernel
  have b1060 : edgeBlock 12 33317 2 0 := joinBlocks b1058 b1059
  have b1061 : edgeBlock 12 33317 2 4 := by decide +kernel
  have b1062 : edgeBlock 12 33317 3 0 := joinBlocks b1060 b1061
  have b1063 : edgeBlock 12 33317 3 8 := by decide +kernel
  have b1064 : edgeBlock 12 33317 4 0 := joinBlocks b1062 b1063
  have b1065 : edgeBlock 12 33317 4 16 := by decide +kernel
  have b1066 : edgeBlock 12 33317 5 0 := joinBlocks b1064 b1065
  have b1067 : edgeBlock 12 33317 5 32 := by decide +kernel
  have b1068 : edgeBlock 12 33317 6 0 := joinBlocks b1066 b1067
  have b1069 : edgeBlock 12 33317 6 64 := by decide +kernel
  have b1070 : edgeBlock 12 33317 7 0 := joinBlocks b1068 b1069
  have b1071 : edgeBlock 12 33317 7 128 := by decide +kernel
  exact ⟨b1070, b1071⟩

set_option maxHeartbeats 0 in
private theorem grp67 : edgeBlock 13 6007 4 0 := by
  have b1072 : edgeBlock 12 33317 8 0 := joinBlocks grp66.1 grp66.2
  have b1073 : edgeBlock 12 33317 8 256 := by decide +kernel
  have b1074 : edgeBlock 12 33317 9 0 := joinBlocks b1072 b1073
  have b1075 : edgeBlock 12 33317 9 512 := by decide +kernel
  have b1076 : edgeBlock 12 33317 10 0 := joinBlocks b1074 b1075
  have b1077 : edgeBlock 12 33317 10 1024 := by decide +kernel
  have b1078 : edgeBlock 12 33317 11 0 := joinBlocks b1076 b1077
  have b1079 : passed 13 33317 := fromEdges (by decide +kernel) b1078
  have b1080 : edgeBlock 13 6007 0 1 := fromChild (p := 33317) (by decide +kernel) b1079
  have b1081 : edgeBlock 13 6007 1 0 := joinBlocks grp63.1 b1080
  have b1082 : edgeBlock 13 6007 1 2 := by decide +kernel
  have b1083 : edgeBlock 13 6007 2 0 := joinBlocks b1081 b1082
  have b1084 : edgeBlock 13 6007 2 4 := by decide +kernel
  have b1085 : edgeBlock 13 6007 3 0 := joinBlocks b1083 b1084
  have b1086 : edgeBlock 13 6007 3 8 := by decide +kernel
  have b1087 : edgeBlock 13 6007 4 0 := joinBlocks b1085 b1086
  exact b1087

set_option maxHeartbeats 0 in
private theorem grp68 : edgeBlock 13 6007 12 0 := by
  have b1088 : edgeBlock 13 6007 4 16 := by decide +kernel
  have b1089 : edgeBlock 13 6007 5 0 := joinBlocks grp67 b1088
  have b1090 : edgeBlock 13 6007 5 32 := by decide +kernel
  have b1091 : edgeBlock 13 6007 6 0 := joinBlocks b1089 b1090
  have b1092 : edgeBlock 13 6007 6 64 := by decide +kernel
  have b1093 : edgeBlock 13 6007 7 0 := joinBlocks b1091 b1092
  have b1094 : edgeBlock 13 6007 7 128 := by decide +kernel
  have b1095 : edgeBlock 13 6007 8 0 := joinBlocks b1093 b1094
  have b1096 : edgeBlock 13 6007 8 256 := by decide +kernel
  have b1097 : edgeBlock 13 6007 9 0 := joinBlocks b1095 b1096
  have b1098 : edgeBlock 13 6007 9 512 := by decide +kernel
  have b1099 : edgeBlock 13 6007 10 0 := joinBlocks b1097 b1098
  have b1100 : edgeBlock 13 6007 10 1024 := by decide +kernel
  have b1101 : edgeBlock 13 6007 11 0 := joinBlocks b1099 b1100
  have b1102 : edgeBlock 13 6007 11 2048 := by decide +kernel
  have b1103 : edgeBlock 13 6007 12 0 := joinBlocks b1101 b1102
  exact b1103

set_option maxHeartbeats 0 in
private theorem grp69 : edgeBlock 14 139 5 0 ∧ edgeBlock 14 139 0 32 ∧ edgeBlock 12 48571 4 0 ∧ edgeBlock 12 48571 4 16 := by
  have b1104 : passed 14 6007 := fromEdges (by decide +kernel) grp68
  have b1105 : edgeBlock 14 139 0 25 := fromChild (p := 6007) (by decide +kernel) b1104
  have b1106 : edgeBlock 14 139 1 24 := joinBlocks grp61.2.1 b1105
  have b1107 : edgeBlock 14 139 1 26 := by decide +kernel
  have b1108 : edgeBlock 14 139 2 24 := joinBlocks b1106 b1107
  have b1109 : edgeBlock 14 139 2 28 := by decide +kernel
  have b1110 : edgeBlock 14 139 3 24 := joinBlocks b1108 b1109
  have b1111 : edgeBlock 14 139 4 16 := joinBlocks grp61.1 b1110
  have b1112 : edgeBlock 14 139 5 0 := joinBlocks grp52.1 b1111
  have b1113 : edgeBlock 14 139 0 32 := by decide +kernel
  have b1114 : edgeBlock 12 48571 2 0 := by decide +kernel
  have b1115 : edgeBlock 12 48571 2 4 := by decide +kernel
  have b1116 : edgeBlock 12 48571 3 0 := joinBlocks b1114 b1115
  have b1117 : edgeBlock 12 48571 3 8 := by decide +kernel
  have b1118 : edgeBlock 12 48571 4 0 := joinBlocks b1116 b1117
  have b1119 : edgeBlock 12 48571 4 16 := by decide +kernel
  exact ⟨b1112, b1113, b1118, b1119⟩

set_option maxHeartbeats 0 in
private theorem grp70 : edgeBlock 13 11353 0 0 ∧ edgeBlock 13 11353 0 1 := by
  have b1120 : edgeBlock 12 48571 5 0 := joinBlocks grp69.2.2.1 grp69.2.2.2
  have b1121 : edgeBlock 12 48571 5 32 := by decide +kernel
  have b1122 : edgeBlock 12 48571 6 0 := joinBlocks b1120 b1121
  have b1123 : edgeBlock 12 48571 6 64 := by decide +kernel
  have b1124 : edgeBlock 12 48571 7 0 := joinBlocks b1122 b1123
  have b1125 : edgeBlock 12 48571 7 128 := by decide +kernel
  have b1126 : edgeBlock 12 48571 8 0 := joinBlocks b1124 b1125
  have b1127 : edgeBlock 12 48571 8 256 := by decide +kernel
  have b1128 : edgeBlock 12 48571 9 0 := joinBlocks b1126 b1127
  have b1129 : edgeBlock 12 48571 9 512 := by decide +kernel
  have b1130 : edgeBlock 12 48571 10 0 := joinBlocks b1128 b1129
  have b1131 : edgeBlock 12 48571 10 1024 := by decide +kernel
  have b1132 : edgeBlock 12 48571 11 0 := joinBlocks b1130 b1131
  have b1133 : passed 13 48571 := fromEdges (by decide +kernel) b1132
  have b1134 : edgeBlock 13 11353 0 0 := fromChild (p := 48571) (by decide +kernel) b1133
  have b1135 : edgeBlock 13 11353 0 1 := by decide +kernel
  exact ⟨b1134, b1135⟩

set_option maxHeartbeats 0 in
private theorem grp71 : edgeBlock 13 11353 8 0 ∧ edgeBlock 13 11353 8 256 := by
  have b1136 : edgeBlock 13 11353 1 0 := joinBlocks grp70.1 grp70.2
  have b1137 : edgeBlock 13 11353 1 2 := by decide +kernel
  have b1138 : edgeBlock 13 11353 2 0 := joinBlocks b1136 b1137
  have b1139 : edgeBlock 13 11353 2 4 := by decide +kernel
  have b1140 : edgeBlock 13 11353 3 0 := joinBlocks b1138 b1139
  have b1141 : edgeBlock 13 11353 3 8 := by decide +kernel
  have b1142 : edgeBlock 13 11353 4 0 := joinBlocks b1140 b1141
  have b1143 : edgeBlock 13 11353 4 16 := by decide +kernel
  have b1144 : edgeBlock 13 11353 5 0 := joinBlocks b1142 b1143
  have b1145 : edgeBlock 13 11353 5 32 := by decide +kernel
  have b1146 : edgeBlock 13 11353 6 0 := joinBlocks b1144 b1145
  have b1147 : edgeBlock 13 11353 6 64 := by decide +kernel
  have b1148 : edgeBlock 13 11353 7 0 := joinBlocks b1146 b1147
  have b1149 : edgeBlock 13 11353 7 128 := by decide +kernel
  have b1150 : edgeBlock 13 11353 8 0 := joinBlocks b1148 b1149
  have b1151 : edgeBlock 13 11353 8 256 := by decide +kernel
  exact ⟨b1150, b1151⟩

set_option maxHeartbeats 0 in
private theorem grp72 : edgeBlock 14 139 2 32 ∧ edgeBlock 14 139 0 36 ∧ edgeBlock 13 10709 4 0 := by
  have b1152 : edgeBlock 13 11353 9 0 := joinBlocks grp71.1 grp71.2
  have b1153 : edgeBlock 13 11353 9 512 := by decide +kernel
  have b1154 : edgeBlock 13 11353 10 0 := joinBlocks b1152 b1153
  have b1155 : edgeBlock 13 11353 10 1024 := by decide +kernel
  have b1156 : edgeBlock 13 11353 11 0 := joinBlocks b1154 b1155
  have b1157 : passed 14 11353 := fromEdges (by decide +kernel) b1156
  have b1158 : edgeBlock 14 139 0 33 := fromChild (p := 11353) (by decide +kernel) b1157
  have b1159 : edgeBlock 14 139 1 32 := joinBlocks grp69.2.1 b1158
  have b1160 : edgeBlock 14 139 1 34 := by decide +kernel
  have b1161 : edgeBlock 14 139 2 32 := joinBlocks b1159 b1160
  have b1162 : edgeBlock 14 139 0 36 := by decide +kernel
  have b1163 : edgeBlock 13 10709 2 0 := by decide +kernel
  have b1164 : edgeBlock 13 10709 2 4 := by decide +kernel
  have b1165 : edgeBlock 13 10709 3 0 := joinBlocks b1163 b1164
  have b1166 : edgeBlock 13 10709 3 8 := by decide +kernel
  have b1167 : edgeBlock 13 10709 4 0 := joinBlocks b1165 b1166
  exact ⟨b1161, b1162, b1167⟩

set_option maxHeartbeats 0 in
private theorem grp73 : edgeBlock 14 139 0 37 := by
  have b1168 : edgeBlock 13 10709 4 16 := by decide +kernel
  have b1169 : edgeBlock 13 10709 5 0 := joinBlocks grp72.2.2 b1168
  have b1170 : edgeBlock 13 10709 5 32 := by decide +kernel
  have b1171 : edgeBlock 13 10709 6 0 := joinBlocks b1169 b1170
  have b1172 : edgeBlock 13 10709 6 64 := by decide +kernel
  have b1173 : edgeBlock 13 10709 7 0 := joinBlocks b1171 b1172
  have b1174 : edgeBlock 13 10709 7 128 := by decide +kernel
  have b1175 : edgeBlock 13 10709 8 0 := joinBlocks b1173 b1174
  have b1176 : edgeBlock 13 10709 8 256 := by decide +kernel
  have b1177 : edgeBlock 13 10709 9 0 := joinBlocks b1175 b1176
  have b1178 : edgeBlock 13 10709 9 512 := by decide +kernel
  have b1179 : edgeBlock 13 10709 10 0 := joinBlocks b1177 b1178
  have b1180 : edgeBlock 13 10709 10 1024 := by decide +kernel
  have b1181 : edgeBlock 13 10709 11 0 := joinBlocks b1179 b1180
  have b1182 : passed 14 10709 := fromEdges (by decide +kernel) b1181
  have b1183 : edgeBlock 14 139 0 37 := fromChild (p := 10709) (by decide +kernel) b1182
  exact b1183

set_option maxHeartbeats 0 in
private theorem grp74 : edgeBlock 14 139 5 32 := by
  have b1184 : edgeBlock 14 139 1 36 := joinBlocks grp72.2.1 grp73
  have b1185 : edgeBlock 14 139 1 38 := by decide +kernel
  have b1186 : edgeBlock 14 139 2 36 := joinBlocks b1184 b1185
  have b1187 : edgeBlock 14 139 3 32 := joinBlocks grp72.1 b1186
  have b1188 : edgeBlock 14 139 2 40 := by decide +kernel
  have b1189 : edgeBlock 14 139 2 44 := by decide +kernel
  have b1190 : edgeBlock 14 139 3 40 := joinBlocks b1188 b1189
  have b1191 : edgeBlock 14 139 4 32 := joinBlocks b1187 b1190
  have b1192 : edgeBlock 14 139 2 48 := by decide +kernel
  have b1193 : edgeBlock 14 139 1 52 := by decide +kernel
  have b1194 : edgeBlock 14 139 1 54 := by decide +kernel
  have b1195 : edgeBlock 14 139 2 52 := joinBlocks b1193 b1194
  have b1196 : edgeBlock 14 139 3 48 := joinBlocks b1192 b1195
  have b1197 : edgeBlock 14 139 3 56 := by decide +kernel
  have b1198 : edgeBlock 14 139 4 48 := joinBlocks b1196 b1197
  have b1199 : edgeBlock 14 139 5 32 := joinBlocks b1191 b1198
  exact b1199

set_option maxHeartbeats 0 in
private theorem grp75 : edgeBlock 14 139 7 0 ∧ edgeBlock 14 139 5 128 ∧ edgeBlock 14 139 4 160 ∧ edgeBlock 14 139 4 176 := by
  have b1200 : edgeBlock 14 139 6 0 := joinBlocks grp69.1 grp74
  have b1201 : edgeBlock 14 139 3 64 := by decide +kernel
  have b1202 : edgeBlock 14 139 2 72 := by decide +kernel
  have b1203 : edgeBlock 14 139 2 76 := by decide +kernel
  have b1204 : edgeBlock 14 139 3 72 := joinBlocks b1202 b1203
  have b1205 : edgeBlock 14 139 4 64 := joinBlocks b1201 b1204
  have b1206 : edgeBlock 14 139 3 80 := by decide +kernel
  have b1207 : edgeBlock 14 139 3 88 := by decide +kernel
  have b1208 : edgeBlock 14 139 4 80 := joinBlocks b1206 b1207
  have b1209 : edgeBlock 14 139 5 64 := joinBlocks b1205 b1208
  have b1210 : edgeBlock 14 139 5 96 := by decide +kernel
  have b1211 : edgeBlock 14 139 6 64 := joinBlocks b1209 b1210
  have b1212 : edgeBlock 14 139 7 0 := joinBlocks b1200 b1211
  have b1213 : edgeBlock 14 139 5 128 := by decide +kernel
  have b1214 : edgeBlock 14 139 4 160 := by decide +kernel
  have b1215 : edgeBlock 14 139 4 176 := by decide +kernel
  exact ⟨b1212, b1213, b1214, b1215⟩

set_option maxHeartbeats 0 in
private theorem grp76 : edgeBlock 14 139 8 0 ∧ edgeBlock 14 139 8 256 := by
  have b1216 : edgeBlock 14 139 5 160 := joinBlocks grp75.2.2.1 grp75.2.2.2
  have b1217 : edgeBlock 14 139 6 128 := joinBlocks grp75.2.1 b1216
  have b1218 : edgeBlock 14 139 4 192 := by decide +kernel
  have b1219 : edgeBlock 14 139 4 208 := by decide +kernel
  have b1220 : edgeBlock 14 139 5 192 := joinBlocks b1218 b1219
  have b1221 : edgeBlock 14 139 5 224 := by decide +kernel
  have b1222 : edgeBlock 14 139 6 192 := joinBlocks b1220 b1221
  have b1223 : edgeBlock 14 139 7 128 := joinBlocks b1217 b1222
  have b1224 : edgeBlock 14 139 8 0 := joinBlocks grp75.1 b1223
  have b1225 : edgeBlock 14 139 6 256 := by decide +kernel
  have b1226 : edgeBlock 14 139 6 320 := by decide +kernel
  have b1227 : edgeBlock 14 139 7 256 := joinBlocks b1225 b1226
  have b1228 : edgeBlock 14 139 6 384 := by decide +kernel
  have b1229 : edgeBlock 14 139 6 448 := by decide +kernel
  have b1230 : edgeBlock 14 139 7 384 := joinBlocks b1228 b1229
  have b1231 : edgeBlock 14 139 8 256 := joinBlocks b1227 b1230
  exact ⟨b1224, b1231⟩

set_option maxHeartbeats 0 in
private theorem grp77 : edgeBlock 14 139 11 0 ∧ edgeBlock 14 139 11 2048 := by
  have b1232 : edgeBlock 14 139 9 0 := joinBlocks grp76.1 grp76.2
  have b1233 : edgeBlock 14 139 7 512 := by decide +kernel
  have b1234 : edgeBlock 14 139 7 640 := by decide +kernel
  have b1235 : edgeBlock 14 139 8 512 := joinBlocks b1233 b1234
  have b1236 : edgeBlock 14 139 8 768 := by decide +kernel
  have b1237 : edgeBlock 14 139 9 512 := joinBlocks b1235 b1236
  have b1238 : edgeBlock 14 139 10 0 := joinBlocks b1232 b1237
  have b1239 : edgeBlock 14 139 8 1024 := by decide +kernel
  have b1240 : edgeBlock 14 139 8 1280 := by decide +kernel
  have b1241 : edgeBlock 14 139 9 1024 := joinBlocks b1239 b1240
  have b1242 : edgeBlock 14 139 9 1536 := by decide +kernel
  have b1243 : edgeBlock 14 139 10 1024 := joinBlocks b1241 b1242
  have b1244 : edgeBlock 14 139 11 0 := joinBlocks b1238 b1243
  have b1245 : edgeBlock 14 139 10 2048 := by decide +kernel
  have b1246 : edgeBlock 14 139 10 3072 := by decide +kernel
  have b1247 : edgeBlock 14 139 11 2048 := joinBlocks b1245 b1246
  exact ⟨b1244, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp78 : passed 15 139 := by
  have b1248 : edgeBlock 14 139 12 0 := joinBlocks grp77.1 grp77.2
  have b1249 : edgeBlock 14 139 11 4096 := by decide +kernel
  have b1250 : edgeBlock 14 139 11 6144 := by decide +kernel
  have b1251 : edgeBlock 14 139 12 4096 := joinBlocks b1249 b1250
  have b1252 : edgeBlock 14 139 13 0 := joinBlocks b1248 b1251
  have b1253 : edgeBlock 14 139 12 8192 := by decide +kernel
  have b1254 : edgeBlock 14 139 12 12288 := by decide +kernel
  have b1255 : edgeBlock 14 139 13 8192 := joinBlocks b1253 b1254
  have b1256 : edgeBlock 14 139 14 0 := joinBlocks b1252 b1255
  have b1257 : edgeBlock 14 139 12 16384 := by decide +kernel
  have b1258 : edgeBlock 14 139 12 20480 := by decide +kernel
  have b1259 : edgeBlock 14 139 13 16384 := joinBlocks b1257 b1258
  have b1260 : edgeBlock 14 139 13 24576 := by decide +kernel
  have b1261 : edgeBlock 14 139 14 16384 := joinBlocks b1259 b1260
  have b1262 : edgeBlock 14 139 15 0 := joinBlocks b1256 b1261
  have b1263 : passed 15 139 := fromEdges (by decide +kernel) b1262
  exact b1263

set_option maxHeartbeats 0 in
private theorem grp79 : edgeBlock 15 19 2 0 ∧ edgeBlock 14 239 0 0 ∧ edgeBlock 13 1163 1 0 ∧ edgeBlock 13 1163 0 2 ∧ edgeBlock 12 10211 2 0 ∧ edgeBlock 12 10211 1 4 ∧ edgeBlock 12 10211 0 6 ∧ edgeBlock 10 579907 9 0 := by
  have b1264 : edgeBlock 15 19 0 3 := fromChild (p := 139) (by decide +kernel) grp78
  have b1265 : edgeBlock 15 19 1 2 := joinBlocks grp0.2.1 b1264
  have b1266 : edgeBlock 15 19 2 0 := joinBlocks grp0.1 b1265
  have b1267 : edgeBlock 14 239 0 0 := by decide +kernel
  have b1268 : edgeBlock 13 1163 1 0 := by decide +kernel
  have b1269 : edgeBlock 13 1163 0 2 := by decide +kernel
  have b1270 : edgeBlock 12 10211 2 0 := by decide +kernel
  have b1271 : edgeBlock 12 10211 1 4 := by decide +kernel
  have b1272 : edgeBlock 12 10211 0 6 := by decide +kernel
  have b1273 : edgeBlock 10 579907 6 0 := by decide +kernel
  have b1274 : edgeBlock 10 579907 6 64 := by decide +kernel
  have b1275 : edgeBlock 10 579907 7 0 := joinBlocks b1273 b1274
  have b1276 : edgeBlock 10 579907 7 128 := by decide +kernel
  have b1277 : edgeBlock 10 579907 8 0 := joinBlocks b1275 b1276
  have b1278 : edgeBlock 10 579907 8 256 := by decide +kernel
  have b1279 : edgeBlock 10 579907 9 0 := joinBlocks b1277 b1278
  exact ⟨b1266, b1267, b1268, b1269, b1270, b1271, b1272, b1279⟩

set_option maxHeartbeats 0 in
private theorem grp80 : edgeBlock 11 159421 5 0 := by
  have b1280 : edgeBlock 10 579907 9 512 := by decide +kernel
  have b1281 : edgeBlock 10 579907 10 0 := joinBlocks grp79.2.2.2.2.2.2.2 b1280
  have b1282 : edgeBlock 10 579907 10 1024 := by decide +kernel
  have b1283 : edgeBlock 10 579907 11 0 := joinBlocks b1281 b1282
  have b1284 : passed 11 579907 := fromEdges (by decide +kernel) b1283
  have b1285 : edgeBlock 11 159421 0 0 := fromChild (p := 579907) (by decide +kernel) b1284
  have b1286 : edgeBlock 11 159421 0 1 := by decide +kernel
  have b1287 : edgeBlock 11 159421 1 0 := joinBlocks b1285 b1286
  have b1288 : edgeBlock 11 159421 1 2 := by decide +kernel
  have b1289 : edgeBlock 11 159421 2 0 := joinBlocks b1287 b1288
  have b1290 : edgeBlock 11 159421 2 4 := by decide +kernel
  have b1291 : edgeBlock 11 159421 3 0 := joinBlocks b1289 b1290
  have b1292 : edgeBlock 11 159421 3 8 := by decide +kernel
  have b1293 : edgeBlock 11 159421 4 0 := joinBlocks b1291 b1292
  have b1294 : edgeBlock 11 159421 4 16 := by decide +kernel
  have b1295 : edgeBlock 11 159421 5 0 := joinBlocks b1293 b1294
  exact b1295

set_option maxHeartbeats 0 in
private theorem grp81 : edgeBlock 12 10211 2 4 := by
  have b1296 : edgeBlock 11 159421 5 32 := by decide +kernel
  have b1297 : edgeBlock 11 159421 6 0 := joinBlocks grp80 b1296
  have b1298 : edgeBlock 11 159421 6 64 := by decide +kernel
  have b1299 : edgeBlock 11 159421 7 0 := joinBlocks b1297 b1298
  have b1300 : edgeBlock 11 159421 7 128 := by decide +kernel
  have b1301 : edgeBlock 11 159421 8 0 := joinBlocks b1299 b1300
  have b1302 : edgeBlock 11 159421 8 256 := by decide +kernel
  have b1303 : edgeBlock 11 159421 9 0 := joinBlocks b1301 b1302
  have b1304 : edgeBlock 11 159421 9 512 := by decide +kernel
  have b1305 : edgeBlock 11 159421 10 0 := joinBlocks b1303 b1304
  have b1306 : edgeBlock 11 159421 10 1024 := by decide +kernel
  have b1307 : edgeBlock 11 159421 11 0 := joinBlocks b1305 b1306
  have b1308 : passed 12 159421 := fromEdges (by decide +kernel) b1307
  have b1309 : edgeBlock 12 10211 0 7 := fromChild (p := 159421) (by decide +kernel) b1308
  have b1310 : edgeBlock 12 10211 1 6 := joinBlocks grp79.2.2.2.2.2.2.1 b1309
  have b1311 : edgeBlock 12 10211 2 4 := joinBlocks grp79.2.2.2.2.2.1 b1310
  exact b1311

set_option maxHeartbeats 0 in
private theorem grp82 : edgeBlock 12 10211 10 0 ∧ edgeBlock 12 10211 10 1024 := by
  have b1312 : edgeBlock 12 10211 3 0 := joinBlocks grp79.2.2.2.2.1 grp81
  have b1313 : edgeBlock 12 10211 3 8 := by decide +kernel
  have b1314 : edgeBlock 12 10211 4 0 := joinBlocks b1312 b1313
  have b1315 : edgeBlock 12 10211 4 16 := by decide +kernel
  have b1316 : edgeBlock 12 10211 5 0 := joinBlocks b1314 b1315
  have b1317 : edgeBlock 12 10211 5 32 := by decide +kernel
  have b1318 : edgeBlock 12 10211 6 0 := joinBlocks b1316 b1317
  have b1319 : edgeBlock 12 10211 6 64 := by decide +kernel
  have b1320 : edgeBlock 12 10211 7 0 := joinBlocks b1318 b1319
  have b1321 : edgeBlock 12 10211 7 128 := by decide +kernel
  have b1322 : edgeBlock 12 10211 8 0 := joinBlocks b1320 b1321
  have b1323 : edgeBlock 12 10211 8 256 := by decide +kernel
  have b1324 : edgeBlock 12 10211 9 0 := joinBlocks b1322 b1323
  have b1325 : edgeBlock 12 10211 9 512 := by decide +kernel
  have b1326 : edgeBlock 12 10211 10 0 := joinBlocks b1324 b1325
  have b1327 : edgeBlock 12 10211 10 1024 := by decide +kernel
  exact ⟨b1326, b1327⟩

set_option maxHeartbeats 0 in
private theorem grp83 : edgeBlock 13 1163 3 0 ∧ edgeBlock 13 1163 1 8 ∧ edgeBlock 11 102367 9 0 ∧ edgeBlock 11 102367 9 512 := by
  have b1328 : edgeBlock 12 10211 11 0 := joinBlocks grp82.1 grp82.2
  have b1329 : edgeBlock 12 10211 11 2048 := by decide +kernel
  have b1330 : edgeBlock 12 10211 12 0 := joinBlocks b1328 b1329
  have b1331 : edgeBlock 12 10211 12 4096 := by decide +kernel
  have b1332 : edgeBlock 12 10211 13 0 := joinBlocks b1330 b1331
  have b1333 : passed 13 10211 := fromEdges (by decide +kernel) b1332
  have b1334 : edgeBlock 13 1163 0 3 := fromChild (p := 10211) (by decide +kernel) b1333
  have b1335 : edgeBlock 13 1163 1 2 := joinBlocks grp79.2.2.2.1 b1334
  have b1336 : edgeBlock 13 1163 2 0 := joinBlocks grp79.2.2.1 b1335
  have b1337 : edgeBlock 13 1163 2 4 := by decide +kernel
  have b1338 : edgeBlock 13 1163 3 0 := joinBlocks b1336 b1337
  have b1339 : edgeBlock 13 1163 1 8 := by decide +kernel
  have b1340 : edgeBlock 11 102367 8 0 := by decide +kernel
  have b1341 : edgeBlock 11 102367 8 256 := by decide +kernel
  have b1342 : edgeBlock 11 102367 9 0 := joinBlocks b1340 b1341
  have b1343 : edgeBlock 11 102367 9 512 := by decide +kernel
  exact ⟨b1338, b1339, b1342, b1343⟩

set_option maxHeartbeats 0 in
private theorem grp84 : edgeBlock 12 25799 0 0 ∧ edgeBlock 10 533581 8 0 := by
  have b1344 : edgeBlock 11 102367 10 0 := joinBlocks grp83.2.2.1 grp83.2.2.2
  have b1345 : edgeBlock 11 102367 10 1024 := by decide +kernel
  have b1346 : edgeBlock 11 102367 11 0 := joinBlocks b1344 b1345
  have b1347 : edgeBlock 11 102367 11 2048 := by decide +kernel
  have b1348 : edgeBlock 11 102367 12 0 := joinBlocks b1346 b1347
  have b1349 : passed 12 102367 := fromEdges (by decide +kernel) b1348
  have b1350 : edgeBlock 12 25799 0 0 := fromChild (p := 102367) (by decide +kernel) b1349
  have b1351 : edgeBlock 10 533581 4 0 := by decide +kernel
  have b1352 : edgeBlock 10 533581 4 16 := by decide +kernel
  have b1353 : edgeBlock 10 533581 5 0 := joinBlocks b1351 b1352
  have b1354 : edgeBlock 10 533581 5 32 := by decide +kernel
  have b1355 : edgeBlock 10 533581 6 0 := joinBlocks b1353 b1354
  have b1356 : edgeBlock 10 533581 6 64 := by decide +kernel
  have b1357 : edgeBlock 10 533581 7 0 := joinBlocks b1355 b1356
  have b1358 : edgeBlock 10 533581 7 128 := by decide +kernel
  have b1359 : edgeBlock 10 533581 8 0 := joinBlocks b1357 b1358
  exact ⟨b1350, b1359⟩

set_option maxHeartbeats 0 in
private theorem grp85 : edgeBlock 11 145933 4 0 := by
  have b1360 : edgeBlock 10 533581 8 256 := by decide +kernel
  have b1361 : edgeBlock 10 533581 9 0 := joinBlocks grp84.2 b1360
  have b1362 : edgeBlock 10 533581 9 512 := by decide +kernel
  have b1363 : edgeBlock 10 533581 10 0 := joinBlocks b1361 b1362
  have b1364 : edgeBlock 10 533581 10 1024 := by decide +kernel
  have b1365 : edgeBlock 10 533581 11 0 := joinBlocks b1363 b1364
  have b1366 : passed 11 533581 := fromEdges (by decide +kernel) b1365
  have b1367 : edgeBlock 11 145933 0 0 := fromChild (p := 533581) (by decide +kernel) b1366
  have b1368 : edgeBlock 11 145933 0 1 := by decide +kernel
  have b1369 : edgeBlock 11 145933 1 0 := joinBlocks b1367 b1368
  have b1370 : edgeBlock 11 145933 1 2 := by decide +kernel
  have b1371 : edgeBlock 11 145933 2 0 := joinBlocks b1369 b1370
  have b1372 : edgeBlock 11 145933 2 4 := by decide +kernel
  have b1373 : edgeBlock 11 145933 3 0 := joinBlocks b1371 b1372
  have b1374 : edgeBlock 11 145933 3 8 := by decide +kernel
  have b1375 : edgeBlock 11 145933 4 0 := joinBlocks b1373 b1374
  exact b1375

set_option maxHeartbeats 0 in
private theorem grp86 : edgeBlock 12 25799 0 1 := by
  have b1376 : edgeBlock 11 145933 4 16 := by decide +kernel
  have b1377 : edgeBlock 11 145933 5 0 := joinBlocks grp85 b1376
  have b1378 : edgeBlock 11 145933 5 32 := by decide +kernel
  have b1379 : edgeBlock 11 145933 6 0 := joinBlocks b1377 b1378
  have b1380 : edgeBlock 11 145933 6 64 := by decide +kernel
  have b1381 : edgeBlock 11 145933 7 0 := joinBlocks b1379 b1380
  have b1382 : edgeBlock 11 145933 7 128 := by decide +kernel
  have b1383 : edgeBlock 11 145933 8 0 := joinBlocks b1381 b1382
  have b1384 : edgeBlock 11 145933 8 256 := by decide +kernel
  have b1385 : edgeBlock 11 145933 9 0 := joinBlocks b1383 b1384
  have b1386 : edgeBlock 11 145933 9 512 := by decide +kernel
  have b1387 : edgeBlock 11 145933 10 0 := joinBlocks b1385 b1386
  have b1388 : edgeBlock 11 145933 10 1024 := by decide +kernel
  have b1389 : edgeBlock 11 145933 11 0 := joinBlocks b1387 b1388
  have b1390 : passed 12 145933 := fromEdges (by decide +kernel) b1389
  have b1391 : edgeBlock 12 25799 0 1 := fromChild (p := 145933) (by decide +kernel) b1390
  exact b1391

set_option maxHeartbeats 0 in
private theorem grp87 : edgeBlock 12 25799 8 0 ∧ edgeBlock 12 25799 8 256 := by
  have b1392 : edgeBlock 12 25799 1 0 := joinBlocks grp84.1 grp86
  have b1393 : edgeBlock 12 25799 1 2 := by decide +kernel
  have b1394 : edgeBlock 12 25799 2 0 := joinBlocks b1392 b1393
  have b1395 : edgeBlock 12 25799 2 4 := by decide +kernel
  have b1396 : edgeBlock 12 25799 3 0 := joinBlocks b1394 b1395
  have b1397 : edgeBlock 12 25799 3 8 := by decide +kernel
  have b1398 : edgeBlock 12 25799 4 0 := joinBlocks b1396 b1397
  have b1399 : edgeBlock 12 25799 4 16 := by decide +kernel
  have b1400 : edgeBlock 12 25799 5 0 := joinBlocks b1398 b1399
  have b1401 : edgeBlock 12 25799 5 32 := by decide +kernel
  have b1402 : edgeBlock 12 25799 6 0 := joinBlocks b1400 b1401
  have b1403 : edgeBlock 12 25799 6 64 := by decide +kernel
  have b1404 : edgeBlock 12 25799 7 0 := joinBlocks b1402 b1403
  have b1405 : edgeBlock 12 25799 7 128 := by decide +kernel
  have b1406 : edgeBlock 12 25799 8 0 := joinBlocks b1404 b1405
  have b1407 : edgeBlock 12 25799 8 256 := by decide +kernel
  exact ⟨b1406, b1407⟩

set_option maxHeartbeats 0 in
private theorem grp88 : edgeBlock 13 1163 4 0 ∧ edgeBlock 13 1163 1 16 := by
  have b1408 : edgeBlock 12 25799 9 0 := joinBlocks grp87.1 grp87.2
  have b1409 : edgeBlock 12 25799 9 512 := by decide +kernel
  have b1410 : edgeBlock 12 25799 10 0 := joinBlocks b1408 b1409
  have b1411 : edgeBlock 12 25799 10 1024 := by decide +kernel
  have b1412 : edgeBlock 12 25799 11 0 := joinBlocks b1410 b1411
  have b1413 : edgeBlock 12 25799 11 2048 := by decide +kernel
  have b1414 : edgeBlock 12 25799 12 0 := joinBlocks b1412 b1413
  have b1415 : passed 13 25799 := fromEdges (by decide +kernel) b1414
  have b1416 : edgeBlock 13 1163 0 10 := fromChild (p := 25799) (by decide +kernel) b1415
  have b1417 : edgeBlock 13 1163 0 11 := by decide +kernel
  have b1418 : edgeBlock 13 1163 1 10 := joinBlocks b1416 b1417
  have b1419 : edgeBlock 13 1163 2 8 := joinBlocks grp83.2.1 b1418
  have b1420 : edgeBlock 13 1163 2 12 := by decide +kernel
  have b1421 : edgeBlock 13 1163 3 8 := joinBlocks b1419 b1420
  have b1422 : edgeBlock 13 1163 4 0 := joinBlocks grp83.1 b1421
  have b1423 : edgeBlock 13 1163 1 16 := by decide +kernel
  exact ⟨b1422, b1423⟩

set_option maxHeartbeats 0 in
private theorem grp89 : edgeBlock 13 1163 0 18 ∧ edgeBlock 12 39619 10 0 := by
  have b1424 : edgeBlock 12 49757 9 0 := by decide +kernel
  have b1425 : edgeBlock 12 49757 9 512 := by decide +kernel
  have b1426 : edgeBlock 12 49757 10 0 := joinBlocks b1424 b1425
  have b1427 : edgeBlock 12 49757 10 1024 := by decide +kernel
  have b1428 : edgeBlock 12 49757 11 0 := joinBlocks b1426 b1427
  have b1429 : passed 13 49757 := fromEdges (by decide +kernel) b1428
  have b1430 : edgeBlock 13 1163 0 18 := fromChild (p := 49757) (by decide +kernel) b1429
  have b1431 : edgeBlock 12 39619 6 0 := by decide +kernel
  have b1432 : edgeBlock 12 39619 6 64 := by decide +kernel
  have b1433 : edgeBlock 12 39619 7 0 := joinBlocks b1431 b1432
  have b1434 : edgeBlock 12 39619 7 128 := by decide +kernel
  have b1435 : edgeBlock 12 39619 8 0 := joinBlocks b1433 b1434
  have b1436 : edgeBlock 12 39619 8 256 := by decide +kernel
  have b1437 : edgeBlock 12 39619 9 0 := joinBlocks b1435 b1436
  have b1438 : edgeBlock 12 39619 9 512 := by decide +kernel
  have b1439 : edgeBlock 12 39619 10 0 := joinBlocks b1437 b1438
  exact ⟨b1430, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp90 : edgeBlock 13 1163 2 16 ∧ edgeBlock 13 1163 0 20 ∧ edgeBlock 11 239699 4 0 := by
  have b1440 : edgeBlock 12 39619 10 1024 := by decide +kernel
  have b1441 : edgeBlock 12 39619 11 0 := joinBlocks grp89.2 b1440
  have b1442 : passed 13 39619 := fromEdges (by decide +kernel) b1441
  have b1443 : edgeBlock 13 1163 0 19 := fromChild (p := 39619) (by decide +kernel) b1442
  have b1444 : edgeBlock 13 1163 1 18 := joinBlocks grp89.1 b1443
  have b1445 : edgeBlock 13 1163 2 16 := joinBlocks grp88.2 b1444
  have b1446 : edgeBlock 13 1163 0 20 := by decide +kernel
  have b1447 : edgeBlock 11 239699 0 0 := by decide +kernel
  have b1448 : edgeBlock 11 239699 0 1 := by decide +kernel
  have b1449 : edgeBlock 11 239699 1 0 := joinBlocks b1447 b1448
  have b1450 : edgeBlock 11 239699 1 2 := by decide +kernel
  have b1451 : edgeBlock 11 239699 2 0 := joinBlocks b1449 b1450
  have b1452 : edgeBlock 11 239699 2 4 := by decide +kernel
  have b1453 : edgeBlock 11 239699 3 0 := joinBlocks b1451 b1452
  have b1454 : edgeBlock 11 239699 3 8 := by decide +kernel
  have b1455 : edgeBlock 11 239699 4 0 := joinBlocks b1453 b1454
  exact ⟨b1445, b1446, b1455⟩

set_option maxHeartbeats 0 in
private theorem grp91 : edgeBlock 12 41387 0 0 := by
  have b1456 : edgeBlock 11 239699 4 16 := by decide +kernel
  have b1457 : edgeBlock 11 239699 5 0 := joinBlocks grp90.2.2 b1456
  have b1458 : edgeBlock 11 239699 5 32 := by decide +kernel
  have b1459 : edgeBlock 11 239699 6 0 := joinBlocks b1457 b1458
  have b1460 : edgeBlock 11 239699 6 64 := by decide +kernel
  have b1461 : edgeBlock 11 239699 7 0 := joinBlocks b1459 b1460
  have b1462 : edgeBlock 11 239699 7 128 := by decide +kernel
  have b1463 : edgeBlock 11 239699 8 0 := joinBlocks b1461 b1462
  have b1464 : edgeBlock 11 239699 8 256 := by decide +kernel
  have b1465 : edgeBlock 11 239699 9 0 := joinBlocks b1463 b1464
  have b1466 : edgeBlock 11 239699 9 512 := by decide +kernel
  have b1467 : edgeBlock 11 239699 10 0 := joinBlocks b1465 b1466
  have b1468 : edgeBlock 11 239699 10 1024 := by decide +kernel
  have b1469 : edgeBlock 11 239699 11 0 := joinBlocks b1467 b1468
  have b1470 : passed 12 239699 := fromEdges (by decide +kernel) b1469
  have b1471 : edgeBlock 12 41387 0 0 := fromChild (p := 239699) (by decide +kernel) b1470
  exact b1471

set_option maxHeartbeats 0 in
private theorem grp92 : edgeBlock 12 41387 8 0 := by
  have b1472 : edgeBlock 12 41387 0 1 := by decide +kernel
  have b1473 : edgeBlock 12 41387 1 0 := joinBlocks grp91 b1472
  have b1474 : edgeBlock 12 41387 1 2 := by decide +kernel
  have b1475 : edgeBlock 12 41387 2 0 := joinBlocks b1473 b1474
  have b1476 : edgeBlock 12 41387 2 4 := by decide +kernel
  have b1477 : edgeBlock 12 41387 3 0 := joinBlocks b1475 b1476
  have b1478 : edgeBlock 12 41387 3 8 := by decide +kernel
  have b1479 : edgeBlock 12 41387 4 0 := joinBlocks b1477 b1478
  have b1480 : edgeBlock 12 41387 4 16 := by decide +kernel
  have b1481 : edgeBlock 12 41387 5 0 := joinBlocks b1479 b1480
  have b1482 : edgeBlock 12 41387 5 32 := by decide +kernel
  have b1483 : edgeBlock 12 41387 6 0 := joinBlocks b1481 b1482
  have b1484 : edgeBlock 12 41387 6 64 := by decide +kernel
  have b1485 : edgeBlock 12 41387 7 0 := joinBlocks b1483 b1484
  have b1486 : edgeBlock 12 41387 7 128 := by decide +kernel
  have b1487 : edgeBlock 12 41387 8 0 := joinBlocks b1485 b1486
  exact b1487

set_option maxHeartbeats 0 in
private theorem grp93 : edgeBlock 13 1163 5 0 ∧ edgeBlock 13 1163 4 32 := by
  have b1488 : edgeBlock 12 41387 8 256 := by decide +kernel
  have b1489 : edgeBlock 12 41387 9 0 := joinBlocks grp92 b1488
  have b1490 : edgeBlock 12 41387 9 512 := by decide +kernel
  have b1491 : edgeBlock 12 41387 10 0 := joinBlocks b1489 b1490
  have b1492 : edgeBlock 12 41387 10 1024 := by decide +kernel
  have b1493 : edgeBlock 12 41387 11 0 := joinBlocks b1491 b1492
  have b1494 : passed 13 41387 := fromEdges (by decide +kernel) b1493
  have b1495 : edgeBlock 13 1163 0 21 := fromChild (p := 41387) (by decide +kernel) b1494
  have b1496 : edgeBlock 13 1163 1 20 := joinBlocks grp90.2.1 b1495
  have b1497 : edgeBlock 13 1163 1 22 := by decide +kernel
  have b1498 : edgeBlock 13 1163 2 20 := joinBlocks b1496 b1497
  have b1499 : edgeBlock 13 1163 3 16 := joinBlocks grp90.1 b1498
  have b1500 : edgeBlock 13 1163 3 24 := by decide +kernel
  have b1501 : edgeBlock 13 1163 4 16 := joinBlocks b1499 b1500
  have b1502 : edgeBlock 13 1163 5 0 := joinBlocks grp88.1 b1501
  have b1503 : edgeBlock 13 1163 4 32 := by decide +kernel
  exact ⟨b1502, b1503⟩

set_option maxHeartbeats 0 in
private theorem grp94 : edgeBlock 13 1163 9 0 ∧ edgeBlock 13 1163 9 512 := by
  have b1504 : edgeBlock 13 1163 2 48 := by decide +kernel
  have b1505 : edgeBlock 13 1163 2 52 := by decide +kernel
  have b1506 : edgeBlock 13 1163 3 48 := joinBlocks b1504 b1505
  have b1507 : edgeBlock 13 1163 3 56 := by decide +kernel
  have b1508 : edgeBlock 13 1163 4 48 := joinBlocks b1506 b1507
  have b1509 : edgeBlock 13 1163 5 32 := joinBlocks grp93.2 b1508
  have b1510 : edgeBlock 13 1163 6 0 := joinBlocks grp93.1 b1509
  have b1511 : edgeBlock 13 1163 6 64 := by decide +kernel
  have b1512 : edgeBlock 13 1163 7 0 := joinBlocks b1510 b1511
  have b1513 : edgeBlock 13 1163 6 128 := by decide +kernel
  have b1514 : edgeBlock 13 1163 6 192 := by decide +kernel
  have b1515 : edgeBlock 13 1163 7 128 := joinBlocks b1513 b1514
  have b1516 : edgeBlock 13 1163 8 0 := joinBlocks b1512 b1515
  have b1517 : edgeBlock 13 1163 8 256 := by decide +kernel
  have b1518 : edgeBlock 13 1163 9 0 := joinBlocks b1516 b1517
  have b1519 : edgeBlock 13 1163 9 512 := by decide +kernel
  exact ⟨b1518, b1519⟩

set_option maxHeartbeats 0 in
private theorem grp95 : edgeBlock 14 239 3 0 := by
  have b1520 : edgeBlock 13 1163 10 0 := joinBlocks grp94.1 grp94.2
  have b1521 : edgeBlock 13 1163 10 1024 := by decide +kernel
  have b1522 : edgeBlock 13 1163 11 0 := joinBlocks b1520 b1521
  have b1523 : edgeBlock 13 1163 11 2048 := by decide +kernel
  have b1524 : edgeBlock 13 1163 12 0 := joinBlocks b1522 b1523
  have b1525 : edgeBlock 13 1163 12 4096 := by decide +kernel
  have b1526 : edgeBlock 13 1163 13 0 := joinBlocks b1524 b1525
  have b1527 : edgeBlock 13 1163 13 8192 := by decide +kernel
  have b1528 : edgeBlock 13 1163 14 0 := joinBlocks b1526 b1527
  have b1529 : passed 14 1163 := fromEdges (by decide +kernel) b1528
  have b1530 : edgeBlock 14 239 0 1 := fromChild (p := 1163) (by decide +kernel) b1529
  have b1531 : edgeBlock 14 239 1 0 := joinBlocks grp79.2.1 b1530
  have b1532 : edgeBlock 14 239 1 2 := by decide +kernel
  have b1533 : edgeBlock 14 239 2 0 := joinBlocks b1531 b1532
  have b1534 : edgeBlock 14 239 2 4 := by decide +kernel
  have b1535 : edgeBlock 14 239 3 0 := joinBlocks b1533 b1534
  exact b1535

set_option maxHeartbeats 0 in
private theorem grp96 : edgeBlock 14 239 0 8 ∧ edgeBlock 13 5077 8 0 := by
  have b1536 : edgeBlock 14 239 0 8 := by decide +kernel
  have b1537 : edgeBlock 13 5077 3 0 := by decide +kernel
  have b1538 : edgeBlock 13 5077 1 8 := by decide +kernel
  have b1539 : edgeBlock 13 5077 1 10 := by decide +kernel
  have b1540 : edgeBlock 13 5077 2 8 := joinBlocks b1538 b1539
  have b1541 : edgeBlock 13 5077 2 12 := by decide +kernel
  have b1542 : edgeBlock 13 5077 3 8 := joinBlocks b1540 b1541
  have b1543 : edgeBlock 13 5077 4 0 := joinBlocks b1537 b1542
  have b1544 : edgeBlock 13 5077 4 16 := by decide +kernel
  have b1545 : edgeBlock 13 5077 5 0 := joinBlocks b1543 b1544
  have b1546 : edgeBlock 13 5077 5 32 := by decide +kernel
  have b1547 : edgeBlock 13 5077 6 0 := joinBlocks b1545 b1546
  have b1548 : edgeBlock 13 5077 6 64 := by decide +kernel
  have b1549 : edgeBlock 13 5077 7 0 := joinBlocks b1547 b1548
  have b1550 : edgeBlock 13 5077 7 128 := by decide +kernel
  have b1551 : edgeBlock 13 5077 8 0 := joinBlocks b1549 b1550
  exact ⟨b1536, b1551⟩

set_option maxHeartbeats 0 in
private theorem grp97 : edgeBlock 14 239 1 8 ∧ edgeBlock 13 7517 12 0 := by
  have b1552 : edgeBlock 13 5077 8 256 := by decide +kernel
  have b1553 : edgeBlock 13 5077 9 0 := joinBlocks grp96.2 b1552
  have b1554 : edgeBlock 13 5077 9 512 := by decide +kernel
  have b1555 : edgeBlock 13 5077 10 0 := joinBlocks b1553 b1554
  have b1556 : edgeBlock 13 5077 10 1024 := by decide +kernel
  have b1557 : edgeBlock 13 5077 11 0 := joinBlocks b1555 b1556
  have b1558 : edgeBlock 13 5077 11 2048 := by decide +kernel
  have b1559 : edgeBlock 13 5077 12 0 := joinBlocks b1557 b1558
  have b1560 : passed 14 5077 := fromEdges (by decide +kernel) b1559
  have b1561 : edgeBlock 14 239 0 9 := fromChild (p := 5077) (by decide +kernel) b1560
  have b1562 : edgeBlock 14 239 1 8 := joinBlocks grp96.1 b1561
  have b1563 : edgeBlock 13 7517 10 0 := by decide +kernel
  have b1564 : edgeBlock 13 7517 10 1024 := by decide +kernel
  have b1565 : edgeBlock 13 7517 11 0 := joinBlocks b1563 b1564
  have b1566 : edgeBlock 13 7517 11 2048 := by decide +kernel
  have b1567 : edgeBlock 13 7517 12 0 := joinBlocks b1565 b1566
  exact ⟨b1562, b1567⟩

set_option maxHeartbeats 0 in
private theorem grp98 : edgeBlock 14 239 2 8 ∧ edgeBlock 13 6427 9 0 := by
  have b1568 : passed 14 7517 := fromEdges (by decide +kernel) grp97.2
  have b1569 : edgeBlock 14 239 0 10 := fromChild (p := 7517) (by decide +kernel) b1568
  have b1570 : edgeBlock 14 239 0 11 := by decide +kernel
  have b1571 : edgeBlock 14 239 1 10 := joinBlocks b1569 b1570
  have b1572 : edgeBlock 14 239 2 8 := joinBlocks grp97.1 b1571
  have b1573 : edgeBlock 13 6427 4 0 := by decide +kernel
  have b1574 : edgeBlock 13 6427 4 16 := by decide +kernel
  have b1575 : edgeBlock 13 6427 5 0 := joinBlocks b1573 b1574
  have b1576 : edgeBlock 13 6427 5 32 := by decide +kernel
  have b1577 : edgeBlock 13 6427 6 0 := joinBlocks b1575 b1576
  have b1578 : edgeBlock 13 6427 6 64 := by decide +kernel
  have b1579 : edgeBlock 13 6427 7 0 := joinBlocks b1577 b1578
  have b1580 : edgeBlock 13 6427 7 128 := by decide +kernel
  have b1581 : edgeBlock 13 6427 8 0 := joinBlocks b1579 b1580
  have b1582 : edgeBlock 13 6427 8 256 := by decide +kernel
  have b1583 : edgeBlock 13 6427 9 0 := joinBlocks b1581 b1582
  exact ⟨b1572, b1583⟩

set_option maxHeartbeats 0 in
private theorem grp99 : edgeBlock 14 239 0 12 ∧ edgeBlock 13 4583 4 0 ∧ edgeBlock 13 4583 4 16 := by
  have b1584 : edgeBlock 13 6427 9 512 := by decide +kernel
  have b1585 : edgeBlock 13 6427 10 0 := joinBlocks grp98.2 b1584
  have b1586 : edgeBlock 13 6427 10 1024 := by decide +kernel
  have b1587 : edgeBlock 13 6427 11 0 := joinBlocks b1585 b1586
  have b1588 : edgeBlock 13 6427 11 2048 := by decide +kernel
  have b1589 : edgeBlock 13 6427 12 0 := joinBlocks b1587 b1588
  have b1590 : passed 14 6427 := fromEdges (by decide +kernel) b1589
  have b1591 : edgeBlock 14 239 0 12 := fromChild (p := 6427) (by decide +kernel) b1590
  have b1592 : edgeBlock 13 4583 2 0 := by decide +kernel
  have b1593 : edgeBlock 13 4583 2 4 := by decide +kernel
  have b1594 : edgeBlock 13 4583 3 0 := joinBlocks b1592 b1593
  have b1595 : edgeBlock 13 4583 3 8 := by decide +kernel
  have b1596 : edgeBlock 13 4583 4 0 := joinBlocks b1594 b1595
  have b1597 : edgeBlock 13 4583 3 16 := by decide +kernel
  have b1598 : edgeBlock 13 4583 3 24 := by decide +kernel
  have b1599 : edgeBlock 13 4583 4 16 := joinBlocks b1597 b1598
  exact ⟨b1591, b1596, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp100 : passed 14 4583 := by
  have b1600 : edgeBlock 13 4583 5 0 := joinBlocks grp99.2.1 grp99.2.2
  have b1601 : edgeBlock 13 4583 5 32 := by decide +kernel
  have b1602 : edgeBlock 13 4583 6 0 := joinBlocks b1600 b1601
  have b1603 : edgeBlock 13 4583 6 64 := by decide +kernel
  have b1604 : edgeBlock 13 4583 7 0 := joinBlocks b1602 b1603
  have b1605 : edgeBlock 13 4583 7 128 := by decide +kernel
  have b1606 : edgeBlock 13 4583 8 0 := joinBlocks b1604 b1605
  have b1607 : edgeBlock 13 4583 8 256 := by decide +kernel
  have b1608 : edgeBlock 13 4583 9 0 := joinBlocks b1606 b1607
  have b1609 : edgeBlock 13 4583 9 512 := by decide +kernel
  have b1610 : edgeBlock 13 4583 10 0 := joinBlocks b1608 b1609
  have b1611 : edgeBlock 13 4583 10 1024 := by decide +kernel
  have b1612 : edgeBlock 13 4583 11 0 := joinBlocks b1610 b1611
  have b1613 : edgeBlock 13 4583 11 2048 := by decide +kernel
  have b1614 : edgeBlock 13 4583 12 0 := joinBlocks b1612 b1613
  have b1615 : passed 14 4583 := fromEdges (by decide +kernel) b1614
  exact b1615

set_option maxHeartbeats 0 in
private theorem grp101 : edgeBlock 14 239 4 0 ∧ edgeBlock 14 239 2 16 ∧ edgeBlock 14 239 0 20 ∧ edgeBlock 13 8693 3 0 ∧ edgeBlock 13 8693 3 8 := by
  have b1616 : edgeBlock 14 239 0 13 := fromChild (p := 4583) (by decide +kernel) grp100
  have b1617 : edgeBlock 14 239 1 12 := joinBlocks grp99.1 b1616
  have b1618 : edgeBlock 14 239 1 14 := by decide +kernel
  have b1619 : edgeBlock 14 239 2 12 := joinBlocks b1617 b1618
  have b1620 : edgeBlock 14 239 3 8 := joinBlocks grp98.1 b1619
  have b1621 : edgeBlock 14 239 4 0 := joinBlocks grp95 b1620
  have b1622 : edgeBlock 14 239 1 16 := by decide +kernel
  have b1623 : edgeBlock 14 239 0 18 := by decide +kernel
  have b1624 : edgeBlock 14 239 0 19 := by decide +kernel
  have b1625 : edgeBlock 14 239 1 18 := joinBlocks b1623 b1624
  have b1626 : edgeBlock 14 239 2 16 := joinBlocks b1622 b1625
  have b1627 : edgeBlock 14 239 0 20 := by decide +kernel
  have b1628 : edgeBlock 13 8693 2 0 := by decide +kernel
  have b1629 : edgeBlock 13 8693 2 4 := by decide +kernel
  have b1630 : edgeBlock 13 8693 3 0 := joinBlocks b1628 b1629
  have b1631 : edgeBlock 13 8693 3 8 := by decide +kernel
  exact ⟨b1621, b1626, b1627, b1630, b1631⟩

set_option maxHeartbeats 0 in
private theorem grp102 : passed 14 8693 := by
  have b1632 : edgeBlock 13 8693 4 0 := joinBlocks grp101.2.2.2.1 grp101.2.2.2.2
  have b1633 : edgeBlock 13 8693 4 16 := by decide +kernel
  have b1634 : edgeBlock 13 8693 5 0 := joinBlocks b1632 b1633
  have b1635 : edgeBlock 13 8693 5 32 := by decide +kernel
  have b1636 : edgeBlock 13 8693 6 0 := joinBlocks b1634 b1635
  have b1637 : edgeBlock 13 8693 6 64 := by decide +kernel
  have b1638 : edgeBlock 13 8693 7 0 := joinBlocks b1636 b1637
  have b1639 : edgeBlock 13 8693 7 128 := by decide +kernel
  have b1640 : edgeBlock 13 8693 8 0 := joinBlocks b1638 b1639
  have b1641 : edgeBlock 13 8693 8 256 := by decide +kernel
  have b1642 : edgeBlock 13 8693 9 0 := joinBlocks b1640 b1641
  have b1643 : edgeBlock 13 8693 9 512 := by decide +kernel
  have b1644 : edgeBlock 13 8693 10 0 := joinBlocks b1642 b1643
  have b1645 : edgeBlock 13 8693 10 1024 := by decide +kernel
  have b1646 : edgeBlock 13 8693 11 0 := joinBlocks b1644 b1645
  have b1647 : passed 14 8693 := fromEdges (by decide +kernel) b1646
  exact b1647

set_option maxHeartbeats 0 in
private theorem grp103 : edgeBlock 14 239 5 0 ∧ edgeBlock 14 239 4 32 ∧ edgeBlock 14 239 3 48 := by
  have b1648 : edgeBlock 14 239 0 21 := fromChild (p := 8693) (by decide +kernel) grp102
  have b1649 : edgeBlock 14 239 1 20 := joinBlocks grp101.2.2.1 b1648
  have b1650 : edgeBlock 14 239 1 22 := by decide +kernel
  have b1651 : edgeBlock 14 239 2 20 := joinBlocks b1649 b1650
  have b1652 : edgeBlock 14 239 3 16 := joinBlocks grp101.2.1 b1651
  have b1653 : edgeBlock 14 239 0 24 := by decide +kernel
  have b1654 : edgeBlock 14 239 0 25 := by decide +kernel
  have b1655 : edgeBlock 14 239 1 24 := joinBlocks b1653 b1654
  have b1656 : edgeBlock 14 239 1 26 := by decide +kernel
  have b1657 : edgeBlock 14 239 2 24 := joinBlocks b1655 b1656
  have b1658 : edgeBlock 14 239 2 28 := by decide +kernel
  have b1659 : edgeBlock 14 239 3 24 := joinBlocks b1657 b1658
  have b1660 : edgeBlock 14 239 4 16 := joinBlocks b1652 b1659
  have b1661 : edgeBlock 14 239 5 0 := joinBlocks grp101.1 b1660
  have b1662 : edgeBlock 14 239 4 32 := by decide +kernel
  have b1663 : edgeBlock 14 239 3 48 := by decide +kernel
  exact ⟨b1661, b1662, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp104 : edgeBlock 14 239 7 0 ∧ edgeBlock 14 239 6 128 ∧ edgeBlock 14 239 6 192 := by
  have b1664 : edgeBlock 14 239 3 56 := by decide +kernel
  have b1665 : edgeBlock 14 239 4 48 := joinBlocks grp103.2.2 b1664
  have b1666 : edgeBlock 14 239 5 32 := joinBlocks grp103.2.1 b1665
  have b1667 : edgeBlock 14 239 6 0 := joinBlocks grp103.1 b1666
  have b1668 : edgeBlock 14 239 5 64 := by decide +kernel
  have b1669 : edgeBlock 14 239 5 96 := by decide +kernel
  have b1670 : edgeBlock 14 239 6 64 := joinBlocks b1668 b1669
  have b1671 : edgeBlock 14 239 7 0 := joinBlocks b1667 b1670
  have b1672 : edgeBlock 14 239 6 128 := by decide +kernel
  have b1673 : edgeBlock 14 239 3 192 := by decide +kernel
  have b1674 : edgeBlock 14 239 3 200 := by decide +kernel
  have b1675 : edgeBlock 14 239 4 192 := joinBlocks b1673 b1674
  have b1676 : edgeBlock 14 239 4 208 := by decide +kernel
  have b1677 : edgeBlock 14 239 5 192 := joinBlocks b1675 b1676
  have b1678 : edgeBlock 14 239 5 224 := by decide +kernel
  have b1679 : edgeBlock 14 239 6 192 := joinBlocks b1677 b1678
  exact ⟨b1671, b1672, b1679⟩

set_option maxHeartbeats 0 in
private theorem grp105 : edgeBlock 14 239 13 0 := by
  have b1680 : edgeBlock 14 239 7 128 := joinBlocks grp104.2.1 grp104.2.2
  have b1681 : edgeBlock 14 239 8 0 := joinBlocks grp104.1 b1680
  have b1682 : edgeBlock 14 239 7 256 := by decide +kernel
  have b1683 : edgeBlock 14 239 7 384 := by decide +kernel
  have b1684 : edgeBlock 14 239 8 256 := joinBlocks b1682 b1683
  have b1685 : edgeBlock 14 239 9 0 := joinBlocks b1681 b1684
  have b1686 : edgeBlock 14 239 8 512 := by decide +kernel
  have b1687 : edgeBlock 14 239 8 768 := by decide +kernel
  have b1688 : edgeBlock 14 239 9 512 := joinBlocks b1686 b1687
  have b1689 : edgeBlock 14 239 10 0 := joinBlocks b1685 b1688
  have b1690 : edgeBlock 14 239 10 1024 := by decide +kernel
  have b1691 : edgeBlock 14 239 11 0 := joinBlocks b1689 b1690
  have b1692 : edgeBlock 14 239 11 2048 := by decide +kernel
  have b1693 : edgeBlock 14 239 12 0 := joinBlocks b1691 b1692
  have b1694 : edgeBlock 14 239 12 4096 := by decide +kernel
  have b1695 : edgeBlock 14 239 13 0 := joinBlocks b1693 b1694
  exact b1695

set_option maxHeartbeats 0 in
private theorem grp106 : edgeBlock 15 19 1 4 ∧ edgeBlock 12 6659 0 0 ∧ edgeBlock 11 43117 1 0 ∧ edgeBlock 11 43117 0 2 ∧ edgeBlock 8 12531599 9 0 := by
  have b1696 : edgeBlock 14 239 12 8192 := by decide +kernel
  have b1697 : edgeBlock 14 239 12 12288 := by decide +kernel
  have b1698 : edgeBlock 14 239 13 8192 := joinBlocks b1696 b1697
  have b1699 : edgeBlock 14 239 14 0 := joinBlocks grp105 b1698
  have b1700 : edgeBlock 14 239 13 16384 := by decide +kernel
  have b1701 : edgeBlock 14 239 13 24576 := by decide +kernel
  have b1702 : edgeBlock 14 239 14 16384 := joinBlocks b1700 b1701
  have b1703 : edgeBlock 14 239 15 0 := joinBlocks b1699 b1702
  have b1704 : passed 15 239 := fromEdges (by decide +kernel) b1703
  have b1705 : edgeBlock 15 19 0 4 := fromChild (p := 239) (by decide +kernel) b1704
  have b1706 : edgeBlock 15 19 0 5 := by decide +kernel
  have b1707 : edgeBlock 15 19 1 4 := joinBlocks b1705 b1706
  have b1708 : edgeBlock 12 6659 0 0 := by decide +kernel
  have b1709 : edgeBlock 11 43117 1 0 := by decide +kernel
  have b1710 : edgeBlock 11 43117 0 2 := by decide +kernel
  have b1711 : edgeBlock 8 12531599 9 0 := by decide +kernel
  exact ⟨b1707, b1708, b1709, b1710, b1711⟩

set_option maxHeartbeats 0 in
private theorem grp107 : edgeBlock 9 3170969 5 0 := by
  have b1712 : edgeBlock 8 12531599 9 512 := by decide +kernel
  have b1713 : edgeBlock 8 12531599 10 0 := joinBlocks grp106.2.2.2.2 b1712
  have b1714 : edgeBlock 8 12531599 10 1024 := by decide +kernel
  have b1715 : edgeBlock 8 12531599 11 0 := joinBlocks b1713 b1714
  have b1716 : passed 9 12531599 := fromEdges (by decide +kernel) b1715
  have b1717 : edgeBlock 9 3170969 0 0 := fromChild (p := 12531599) (by decide +kernel) b1716
  have b1718 : edgeBlock 9 3170969 0 1 := by decide +kernel
  have b1719 : edgeBlock 9 3170969 1 0 := joinBlocks b1717 b1718
  have b1720 : edgeBlock 9 3170969 1 2 := by decide +kernel
  have b1721 : edgeBlock 9 3170969 2 0 := joinBlocks b1719 b1720
  have b1722 : edgeBlock 9 3170969 2 4 := by decide +kernel
  have b1723 : edgeBlock 9 3170969 3 0 := joinBlocks b1721 b1722
  have b1724 : edgeBlock 9 3170969 3 8 := by decide +kernel
  have b1725 : edgeBlock 9 3170969 4 0 := joinBlocks b1723 b1724
  have b1726 : edgeBlock 9 3170969 4 16 := by decide +kernel
  have b1727 : edgeBlock 9 3170969 5 0 := joinBlocks b1725 b1726
  exact b1727

set_option maxHeartbeats 0 in
private theorem grp108 : edgeBlock 10 502247 1 0 := by
  have b1728 : edgeBlock 9 3170969 5 32 := by decide +kernel
  have b1729 : edgeBlock 9 3170969 6 0 := joinBlocks grp107 b1728
  have b1730 : edgeBlock 9 3170969 6 64 := by decide +kernel
  have b1731 : edgeBlock 9 3170969 7 0 := joinBlocks b1729 b1730
  have b1732 : edgeBlock 9 3170969 7 128 := by decide +kernel
  have b1733 : edgeBlock 9 3170969 8 0 := joinBlocks b1731 b1732
  have b1734 : edgeBlock 9 3170969 8 256 := by decide +kernel
  have b1735 : edgeBlock 9 3170969 9 0 := joinBlocks b1733 b1734
  have b1736 : edgeBlock 9 3170969 9 512 := by decide +kernel
  have b1737 : edgeBlock 9 3170969 10 0 := joinBlocks b1735 b1736
  have b1738 : edgeBlock 9 3170969 10 1024 := by decide +kernel
  have b1739 : edgeBlock 9 3170969 11 0 := joinBlocks b1737 b1738
  have b1740 : passed 10 3170969 := fromEdges (by decide +kernel) b1739
  have b1741 : edgeBlock 10 502247 0 0 := fromChild (p := 3170969) (by decide +kernel) b1740
  have b1742 : edgeBlock 10 502247 0 1 := by decide +kernel
  have b1743 : edgeBlock 10 502247 1 0 := joinBlocks b1741 b1742
  exact b1743

set_option maxHeartbeats 0 in
private theorem grp109 : edgeBlock 10 502247 9 0 := by
  have b1744 : edgeBlock 10 502247 1 2 := by decide +kernel
  have b1745 : edgeBlock 10 502247 2 0 := joinBlocks grp108 b1744
  have b1746 : edgeBlock 10 502247 2 4 := by decide +kernel
  have b1747 : edgeBlock 10 502247 3 0 := joinBlocks b1745 b1746
  have b1748 : edgeBlock 10 502247 3 8 := by decide +kernel
  have b1749 : edgeBlock 10 502247 4 0 := joinBlocks b1747 b1748
  have b1750 : edgeBlock 10 502247 4 16 := by decide +kernel
  have b1751 : edgeBlock 10 502247 5 0 := joinBlocks b1749 b1750
  have b1752 : edgeBlock 10 502247 5 32 := by decide +kernel
  have b1753 : edgeBlock 10 502247 6 0 := joinBlocks b1751 b1752
  have b1754 : edgeBlock 10 502247 6 64 := by decide +kernel
  have b1755 : edgeBlock 10 502247 7 0 := joinBlocks b1753 b1754
  have b1756 : edgeBlock 10 502247 7 128 := by decide +kernel
  have b1757 : edgeBlock 10 502247 8 0 := joinBlocks b1755 b1756
  have b1758 : edgeBlock 10 502247 8 256 := by decide +kernel
  have b1759 : edgeBlock 10 502247 9 0 := joinBlocks b1757 b1758
  exact b1759

set_option maxHeartbeats 0 in
private theorem grp110 : edgeBlock 11 43117 5 0 := by
  have b1760 : edgeBlock 10 502247 9 512 := by decide +kernel
  have b1761 : edgeBlock 10 502247 10 0 := joinBlocks grp109 b1760
  have b1762 : edgeBlock 10 502247 10 1024 := by decide +kernel
  have b1763 : edgeBlock 10 502247 11 0 := joinBlocks b1761 b1762
  have b1764 : edgeBlock 10 502247 11 2048 := by decide +kernel
  have b1765 : edgeBlock 10 502247 12 0 := joinBlocks b1763 b1764
  have b1766 : passed 11 502247 := fromEdges (by decide +kernel) b1765
  have b1767 : edgeBlock 11 43117 0 3 := fromChild (p := 502247) (by decide +kernel) b1766
  have b1768 : edgeBlock 11 43117 1 2 := joinBlocks grp106.2.2.2.1 b1767
  have b1769 : edgeBlock 11 43117 2 0 := joinBlocks grp106.2.2.1 b1768
  have b1770 : edgeBlock 11 43117 2 4 := by decide +kernel
  have b1771 : edgeBlock 11 43117 3 0 := joinBlocks b1769 b1770
  have b1772 : edgeBlock 11 43117 3 8 := by decide +kernel
  have b1773 : edgeBlock 11 43117 4 0 := joinBlocks b1771 b1772
  have b1774 : edgeBlock 11 43117 4 16 := by decide +kernel
  have b1775 : edgeBlock 11 43117 5 0 := joinBlocks b1773 b1774
  exact b1775

set_option maxHeartbeats 0 in
private theorem grp111 : edgeBlock 11 43117 13 0 := by
  have b1776 : edgeBlock 11 43117 5 32 := by decide +kernel
  have b1777 : edgeBlock 11 43117 6 0 := joinBlocks grp110 b1776
  have b1778 : edgeBlock 11 43117 6 64 := by decide +kernel
  have b1779 : edgeBlock 11 43117 7 0 := joinBlocks b1777 b1778
  have b1780 : edgeBlock 11 43117 7 128 := by decide +kernel
  have b1781 : edgeBlock 11 43117 8 0 := joinBlocks b1779 b1780
  have b1782 : edgeBlock 11 43117 8 256 := by decide +kernel
  have b1783 : edgeBlock 11 43117 9 0 := joinBlocks b1781 b1782
  have b1784 : edgeBlock 11 43117 9 512 := by decide +kernel
  have b1785 : edgeBlock 11 43117 10 0 := joinBlocks b1783 b1784
  have b1786 : edgeBlock 11 43117 10 1024 := by decide +kernel
  have b1787 : edgeBlock 11 43117 11 0 := joinBlocks b1785 b1786
  have b1788 : edgeBlock 11 43117 11 2048 := by decide +kernel
  have b1789 : edgeBlock 11 43117 12 0 := joinBlocks b1787 b1788
  have b1790 : edgeBlock 11 43117 12 4096 := by decide +kernel
  have b1791 : edgeBlock 11 43117 13 0 := joinBlocks b1789 b1790
  exact b1791

set_option maxHeartbeats 0 in
private theorem grp112 : edgeBlock 12 6659 2 0 ∧ edgeBlock 12 6659 1 4 ∧ edgeBlock 12 6659 0 6 ∧ edgeBlock 11 80111 8 0 := by
  have b1792 : passed 12 43117 := fromEdges (by decide +kernel) grp111
  have b1793 : edgeBlock 12 6659 0 1 := fromChild (p := 43117) (by decide +kernel) b1792
  have b1794 : edgeBlock 12 6659 1 0 := joinBlocks grp106.2.1 b1793
  have b1795 : edgeBlock 12 6659 1 2 := by decide +kernel
  have b1796 : edgeBlock 12 6659 2 0 := joinBlocks b1794 b1795
  have b1797 : edgeBlock 12 6659 1 4 := by decide +kernel
  have b1798 : edgeBlock 12 6659 0 6 := by decide +kernel
  have b1799 : edgeBlock 11 80111 4 0 := by decide +kernel
  have b1800 : edgeBlock 11 80111 4 16 := by decide +kernel
  have b1801 : edgeBlock 11 80111 5 0 := joinBlocks b1799 b1800
  have b1802 : edgeBlock 11 80111 5 32 := by decide +kernel
  have b1803 : edgeBlock 11 80111 6 0 := joinBlocks b1801 b1802
  have b1804 : edgeBlock 11 80111 6 64 := by decide +kernel
  have b1805 : edgeBlock 11 80111 7 0 := joinBlocks b1803 b1804
  have b1806 : edgeBlock 11 80111 7 128 := by decide +kernel
  have b1807 : edgeBlock 11 80111 8 0 := joinBlocks b1805 b1806
  exact ⟨b1796, b1797, b1798, b1807⟩

set_option maxHeartbeats 0 in
private theorem grp113 : edgeBlock 12 6659 3 0 ∧ edgeBlock 12 6659 2 8 ∧ edgeBlock 11 239933 2 0 ∧ edgeBlock 11 239933 2 4 := by
  have b1808 : edgeBlock 11 80111 8 256 := by decide +kernel
  have b1809 : edgeBlock 11 80111 9 0 := joinBlocks grp112.2.2.2 b1808
  have b1810 : edgeBlock 11 80111 9 512 := by decide +kernel
  have b1811 : edgeBlock 11 80111 10 0 := joinBlocks b1809 b1810
  have b1812 : edgeBlock 11 80111 10 1024 := by decide +kernel
  have b1813 : edgeBlock 11 80111 11 0 := joinBlocks b1811 b1812
  have b1814 : edgeBlock 11 80111 11 2048 := by decide +kernel
  have b1815 : edgeBlock 11 80111 12 0 := joinBlocks b1813 b1814
  have b1816 : passed 12 80111 := fromEdges (by decide +kernel) b1815
  have b1817 : edgeBlock 12 6659 0 7 := fromChild (p := 80111) (by decide +kernel) b1816
  have b1818 : edgeBlock 12 6659 1 6 := joinBlocks grp112.2.2.1 b1817
  have b1819 : edgeBlock 12 6659 2 4 := joinBlocks grp112.2.1 b1818
  have b1820 : edgeBlock 12 6659 3 0 := joinBlocks grp112.1 b1819
  have b1821 : edgeBlock 12 6659 2 8 := by decide +kernel
  have b1822 : edgeBlock 11 239933 2 0 := by decide +kernel
  have b1823 : edgeBlock 11 239933 2 4 := by decide +kernel
  exact ⟨b1820, b1821, b1822, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp114 : edgeBlock 11 239933 10 0 ∧ edgeBlock 11 239933 10 1024 := by
  have b1824 : edgeBlock 11 239933 3 0 := joinBlocks grp113.2.2.1 grp113.2.2.2
  have b1825 : edgeBlock 11 239933 3 8 := by decide +kernel
  have b1826 : edgeBlock 11 239933 4 0 := joinBlocks b1824 b1825
  have b1827 : edgeBlock 11 239933 4 16 := by decide +kernel
  have b1828 : edgeBlock 11 239933 5 0 := joinBlocks b1826 b1827
  have b1829 : edgeBlock 11 239933 5 32 := by decide +kernel
  have b1830 : edgeBlock 11 239933 6 0 := joinBlocks b1828 b1829
  have b1831 : edgeBlock 11 239933 6 64 := by decide +kernel
  have b1832 : edgeBlock 11 239933 7 0 := joinBlocks b1830 b1831
  have b1833 : edgeBlock 11 239933 7 128 := by decide +kernel
  have b1834 : edgeBlock 11 239933 8 0 := joinBlocks b1832 b1833
  have b1835 : edgeBlock 11 239933 8 256 := by decide +kernel
  have b1836 : edgeBlock 11 239933 9 0 := joinBlocks b1834 b1835
  have b1837 : edgeBlock 11 239933 9 512 := by decide +kernel
  have b1838 : edgeBlock 11 239933 10 0 := joinBlocks b1836 b1837
  have b1839 : edgeBlock 11 239933 10 1024 := by decide +kernel
  exact ⟨b1838, b1839⟩

set_option maxHeartbeats 0 in
private theorem grp115 : edgeBlock 12 6659 4 0 ∧ edgeBlock 12 6659 1 16 ∧ edgeBlock 12 6659 0 18 ∧ edgeBlock 12 6659 0 19 := by
  have b1840 : edgeBlock 11 239933 11 0 := joinBlocks grp114.1 grp114.2
  have b1841 : passed 12 239933 := fromEdges (by decide +kernel) b1840
  have b1842 : edgeBlock 12 6659 0 12 := fromChild (p := 239933) (by decide +kernel) b1841
  have b1843 : edgeBlock 12 6659 0 13 := by decide +kernel
  have b1844 : edgeBlock 12 6659 1 12 := joinBlocks b1842 b1843
  have b1845 : edgeBlock 12 6659 1 14 := by decide +kernel
  have b1846 : edgeBlock 12 6659 2 12 := joinBlocks b1844 b1845
  have b1847 : edgeBlock 12 6659 3 8 := joinBlocks grp113.2.1 b1846
  have b1848 : edgeBlock 12 6659 4 0 := joinBlocks grp113.1 b1847
  have b1849 : edgeBlock 12 6659 1 16 := by decide +kernel
  have b1850 : edgeBlock 12 6659 0 18 := by decide +kernel
  have b1851 : edgeBlock 11 265169 9 0 := by decide +kernel
  have b1852 : edgeBlock 11 265169 9 512 := by decide +kernel
  have b1853 : edgeBlock 11 265169 10 0 := joinBlocks b1851 b1852
  have b1854 : passed 12 265169 := fromEdges (by decide +kernel) b1853
  have b1855 : edgeBlock 12 6659 0 19 := fromChild (p := 265169) (by decide +kernel) b1854
  exact ⟨b1848, b1849, b1850, b1855⟩

set_option maxHeartbeats 0 in
private theorem grp116 : edgeBlock 12 6659 6 0 ∧ edgeBlock 12 6659 6 64 := by
  have b1856 : edgeBlock 12 6659 1 18 := joinBlocks grp115.2.2.1 grp115.2.2.2
  have b1857 : edgeBlock 12 6659 2 16 := joinBlocks grp115.2.1 b1856
  have b1858 : edgeBlock 12 6659 2 20 := by decide +kernel
  have b1859 : edgeBlock 12 6659 3 16 := joinBlocks b1857 b1858
  have b1860 : edgeBlock 12 6659 2 24 := by decide +kernel
  have b1861 : edgeBlock 12 6659 2 28 := by decide +kernel
  have b1862 : edgeBlock 12 6659 3 24 := joinBlocks b1860 b1861
  have b1863 : edgeBlock 12 6659 4 16 := joinBlocks b1859 b1862
  have b1864 : edgeBlock 12 6659 5 0 := joinBlocks grp115.1 b1863
  have b1865 : edgeBlock 12 6659 3 32 := by decide +kernel
  have b1866 : edgeBlock 12 6659 3 40 := by decide +kernel
  have b1867 : edgeBlock 12 6659 4 32 := joinBlocks b1865 b1866
  have b1868 : edgeBlock 12 6659 4 48 := by decide +kernel
  have b1869 : edgeBlock 12 6659 5 32 := joinBlocks b1867 b1868
  have b1870 : edgeBlock 12 6659 6 0 := joinBlocks b1864 b1869
  have b1871 : edgeBlock 12 6659 6 64 := by decide +kernel
  exact ⟨b1870, b1871⟩

set_option maxHeartbeats 0 in
private theorem grp117 : passed 13 6659 := by
  have b1872 : edgeBlock 12 6659 7 0 := joinBlocks grp116.1 grp116.2
  have b1873 : edgeBlock 12 6659 7 128 := by decide +kernel
  have b1874 : edgeBlock 12 6659 8 0 := joinBlocks b1872 b1873
  have b1875 : edgeBlock 12 6659 8 256 := by decide +kernel
  have b1876 : edgeBlock 12 6659 9 0 := joinBlocks b1874 b1875
  have b1877 : edgeBlock 12 6659 9 512 := by decide +kernel
  have b1878 : edgeBlock 12 6659 10 0 := joinBlocks b1876 b1877
  have b1879 : edgeBlock 12 6659 10 1024 := by decide +kernel
  have b1880 : edgeBlock 12 6659 11 0 := joinBlocks b1878 b1879
  have b1881 : edgeBlock 12 6659 11 2048 := by decide +kernel
  have b1882 : edgeBlock 12 6659 12 0 := joinBlocks b1880 b1881
  have b1883 : edgeBlock 12 6659 12 4096 := by decide +kernel
  have b1884 : edgeBlock 12 6659 13 0 := joinBlocks b1882 b1883
  have b1885 : edgeBlock 12 6659 13 8192 := by decide +kernel
  have b1886 : edgeBlock 12 6659 14 0 := joinBlocks b1884 b1885
  have b1887 : passed 13 6659 := fromEdges (by decide +kernel) b1886
  exact b1887

set_option maxHeartbeats 0 in
private theorem grp118 : edgeBlock 13 1231 2 0 ∧ edgeBlock 13 1231 1 4 ∧ edgeBlock 13 1231 0 6 ∧ edgeBlock 12 23917 6 0 := by
  have b1888 : edgeBlock 13 1231 0 0 := fromChild (p := 6659) (by decide +kernel) grp117
  have b1889 : edgeBlock 13 1231 0 1 := by decide +kernel
  have b1890 : edgeBlock 13 1231 1 0 := joinBlocks b1888 b1889
  have b1891 : edgeBlock 13 1231 1 2 := by decide +kernel
  have b1892 : edgeBlock 13 1231 2 0 := joinBlocks b1890 b1891
  have b1893 : edgeBlock 13 1231 1 4 := by decide +kernel
  have b1894 : edgeBlock 13 1231 0 6 := by decide +kernel
  have b1895 : edgeBlock 12 23917 2 0 := by decide +kernel
  have b1896 : edgeBlock 12 23917 2 4 := by decide +kernel
  have b1897 : edgeBlock 12 23917 3 0 := joinBlocks b1895 b1896
  have b1898 : edgeBlock 12 23917 3 8 := by decide +kernel
  have b1899 : edgeBlock 12 23917 4 0 := joinBlocks b1897 b1898
  have b1900 : edgeBlock 12 23917 4 16 := by decide +kernel
  have b1901 : edgeBlock 12 23917 5 0 := joinBlocks b1899 b1900
  have b1902 : edgeBlock 12 23917 5 32 := by decide +kernel
  have b1903 : edgeBlock 12 23917 6 0 := joinBlocks b1901 b1902
  exact ⟨b1892, b1893, b1894, b1903⟩

set_option maxHeartbeats 0 in
private theorem grp119 : edgeBlock 13 1231 2 4 := by
  have b1904 : edgeBlock 12 23917 6 64 := by decide +kernel
  have b1905 : edgeBlock 12 23917 7 0 := joinBlocks grp118.2.2.2 b1904
  have b1906 : edgeBlock 12 23917 7 128 := by decide +kernel
  have b1907 : edgeBlock 12 23917 8 0 := joinBlocks b1905 b1906
  have b1908 : edgeBlock 12 23917 8 256 := by decide +kernel
  have b1909 : edgeBlock 12 23917 9 0 := joinBlocks b1907 b1908
  have b1910 : edgeBlock 12 23917 9 512 := by decide +kernel
  have b1911 : edgeBlock 12 23917 10 0 := joinBlocks b1909 b1910
  have b1912 : edgeBlock 12 23917 10 1024 := by decide +kernel
  have b1913 : edgeBlock 12 23917 11 0 := joinBlocks b1911 b1912
  have b1914 : edgeBlock 12 23917 11 2048 := by decide +kernel
  have b1915 : edgeBlock 12 23917 12 0 := joinBlocks b1913 b1914
  have b1916 : passed 13 23917 := fromEdges (by decide +kernel) b1915
  have b1917 : edgeBlock 13 1231 0 7 := fromChild (p := 23917) (by decide +kernel) b1916
  have b1918 : edgeBlock 13 1231 1 6 := joinBlocks grp118.2.2.1 b1917
  have b1919 : edgeBlock 13 1231 2 4 := joinBlocks grp118.2.1 b1918
  exact b1919

set_option maxHeartbeats 0 in
private theorem grp120 : edgeBlock 13 1231 3 0 ∧ edgeBlock 13 1231 1 8 ∧ edgeBlock 12 30223 3 0 ∧ edgeBlock 12 30223 3 8 := by
  have b1920 : edgeBlock 13 1231 3 0 := joinBlocks grp118.1 grp119
  have b1921 : edgeBlock 13 1231 1 8 := by decide +kernel
  have b1922 : edgeBlock 11 215497 9 0 := by decide +kernel
  have b1923 : edgeBlock 11 215497 9 512 := by decide +kernel
  have b1924 : edgeBlock 11 215497 10 0 := joinBlocks b1922 b1923
  have b1925 : edgeBlock 11 215497 10 1024 := by decide +kernel
  have b1926 : edgeBlock 11 215497 11 0 := joinBlocks b1924 b1925
  have b1927 : passed 12 215497 := fromEdges (by decide +kernel) b1926
  have b1928 : edgeBlock 12 30223 0 0 := fromChild (p := 215497) (by decide +kernel) b1927
  have b1929 : edgeBlock 12 30223 0 1 := by decide +kernel
  have b1930 : edgeBlock 12 30223 1 0 := joinBlocks b1928 b1929
  have b1931 : edgeBlock 12 30223 1 2 := by decide +kernel
  have b1932 : edgeBlock 12 30223 2 0 := joinBlocks b1930 b1931
  have b1933 : edgeBlock 12 30223 2 4 := by decide +kernel
  have b1934 : edgeBlock 12 30223 3 0 := joinBlocks b1932 b1933
  have b1935 : edgeBlock 12 30223 3 8 := by decide +kernel
  exact ⟨b1920, b1921, b1934, b1935⟩

set_option maxHeartbeats 0 in
private theorem grp121 : edgeBlock 12 30223 11 0 ∧ edgeBlock 12 30223 11 2048 := by
  have b1936 : edgeBlock 12 30223 4 0 := joinBlocks grp120.2.2.1 grp120.2.2.2
  have b1937 : edgeBlock 12 30223 4 16 := by decide +kernel
  have b1938 : edgeBlock 12 30223 5 0 := joinBlocks b1936 b1937
  have b1939 : edgeBlock 12 30223 5 32 := by decide +kernel
  have b1940 : edgeBlock 12 30223 6 0 := joinBlocks b1938 b1939
  have b1941 : edgeBlock 12 30223 6 64 := by decide +kernel
  have b1942 : edgeBlock 12 30223 7 0 := joinBlocks b1940 b1941
  have b1943 : edgeBlock 12 30223 7 128 := by decide +kernel
  have b1944 : edgeBlock 12 30223 8 0 := joinBlocks b1942 b1943
  have b1945 : edgeBlock 12 30223 8 256 := by decide +kernel
  have b1946 : edgeBlock 12 30223 9 0 := joinBlocks b1944 b1945
  have b1947 : edgeBlock 12 30223 9 512 := by decide +kernel
  have b1948 : edgeBlock 12 30223 10 0 := joinBlocks b1946 b1947
  have b1949 : edgeBlock 12 30223 10 1024 := by decide +kernel
  have b1950 : edgeBlock 12 30223 11 0 := joinBlocks b1948 b1949
  have b1951 : edgeBlock 12 30223 11 2048 := by decide +kernel
  exact ⟨b1950, b1951⟩

set_option maxHeartbeats 0 in
private theorem grp122 : edgeBlock 13 1231 3 8 := by
  have b1952 : edgeBlock 12 30223 12 0 := joinBlocks grp121.1 grp121.2
  have b1953 : passed 13 30223 := fromEdges (by decide +kernel) b1952
  have b1954 : edgeBlock 13 1231 0 10 := fromChild (p := 30223) (by decide +kernel) b1953
  have b1955 : edgeBlock 13 1231 0 11 := by decide +kernel
  have b1956 : edgeBlock 13 1231 1 10 := joinBlocks b1954 b1955
  have b1957 : edgeBlock 13 1231 2 8 := joinBlocks grp120.2.1 b1956
  have b1958 : edgeBlock 13 1231 1 12 := by decide +kernel
  have b1959 : edgeBlock 13 1231 0 14 := by decide +kernel
  have b1960 : edgeBlock 12 45589 10 0 := by decide +kernel
  have b1961 : edgeBlock 12 45589 10 1024 := by decide +kernel
  have b1962 : edgeBlock 12 45589 11 0 := joinBlocks b1960 b1961
  have b1963 : passed 13 45589 := fromEdges (by decide +kernel) b1962
  have b1964 : edgeBlock 13 1231 0 15 := fromChild (p := 45589) (by decide +kernel) b1963
  have b1965 : edgeBlock 13 1231 1 14 := joinBlocks b1959 b1964
  have b1966 : edgeBlock 13 1231 2 12 := joinBlocks b1958 b1965
  have b1967 : edgeBlock 13 1231 3 8 := joinBlocks b1957 b1966
  exact b1967

set_option maxHeartbeats 0 in
private theorem grp123 : edgeBlock 13 1231 4 0 ∧ edgeBlock 13 1231 1 16 ∧ edgeBlock 13 1231 0 18 ∧ edgeBlock 12 41843 11 0 := by
  have b1968 : edgeBlock 13 1231 4 0 := joinBlocks grp120.1 grp122
  have b1969 : edgeBlock 13 1231 1 16 := by decide +kernel
  have b1970 : edgeBlock 13 1231 0 18 := by decide +kernel
  have b1971 : edgeBlock 12 41843 5 0 := by decide +kernel
  have b1972 : edgeBlock 12 41843 5 32 := by decide +kernel
  have b1973 : edgeBlock 12 41843 6 0 := joinBlocks b1971 b1972
  have b1974 : edgeBlock 12 41843 6 64 := by decide +kernel
  have b1975 : edgeBlock 12 41843 7 0 := joinBlocks b1973 b1974
  have b1976 : edgeBlock 12 41843 7 128 := by decide +kernel
  have b1977 : edgeBlock 12 41843 8 0 := joinBlocks b1975 b1976
  have b1978 : edgeBlock 12 41843 8 256 := by decide +kernel
  have b1979 : edgeBlock 12 41843 9 0 := joinBlocks b1977 b1978
  have b1980 : edgeBlock 12 41843 9 512 := by decide +kernel
  have b1981 : edgeBlock 12 41843 10 0 := joinBlocks b1979 b1980
  have b1982 : edgeBlock 12 41843 10 1024 := by decide +kernel
  have b1983 : edgeBlock 12 41843 11 0 := joinBlocks b1981 b1982
  exact ⟨b1968, b1969, b1970, b1983⟩

set_option maxHeartbeats 0 in
private theorem grp124 : edgeBlock 13 1231 3 16 ∧ edgeBlock 13 1231 0 24 ∧ edgeBlock 12 80929 2 0 := by
  have b1984 : passed 13 41843 := fromEdges (by decide +kernel) grp123.2.2.2
  have b1985 : edgeBlock 13 1231 0 19 := fromChild (p := 41843) (by decide +kernel) b1984
  have b1986 : edgeBlock 13 1231 1 18 := joinBlocks grp123.2.2.1 b1985
  have b1987 : edgeBlock 13 1231 2 16 := joinBlocks grp123.2.1 b1986
  have b1988 : edgeBlock 13 1231 0 20 := by decide +kernel
  have b1989 : edgeBlock 12 32839 10 0 := by decide +kernel
  have b1990 : edgeBlock 12 32839 10 1024 := by decide +kernel
  have b1991 : edgeBlock 12 32839 11 0 := joinBlocks b1989 b1990
  have b1992 : passed 13 32839 := fromEdges (by decide +kernel) b1991
  have b1993 : edgeBlock 13 1231 0 21 := fromChild (p := 32839) (by decide +kernel) b1992
  have b1994 : edgeBlock 13 1231 1 20 := joinBlocks b1988 b1993
  have b1995 : edgeBlock 13 1231 1 22 := by decide +kernel
  have b1996 : edgeBlock 13 1231 2 20 := joinBlocks b1994 b1995
  have b1997 : edgeBlock 13 1231 3 16 := joinBlocks b1987 b1996
  have b1998 : edgeBlock 13 1231 0 24 := by decide +kernel
  have b1999 : edgeBlock 12 80929 2 0 := by decide +kernel
  exact ⟨b1997, b1998, b1999⟩

set_option maxHeartbeats 0 in
private theorem grp125 : edgeBlock 12 80929 10 0 := by
  have b2000 : edgeBlock 12 80929 2 4 := by decide +kernel
  have b2001 : edgeBlock 12 80929 3 0 := joinBlocks grp124.2.2 b2000
  have b2002 : edgeBlock 12 80929 3 8 := by decide +kernel
  have b2003 : edgeBlock 12 80929 4 0 := joinBlocks b2001 b2002
  have b2004 : edgeBlock 12 80929 4 16 := by decide +kernel
  have b2005 : edgeBlock 12 80929 5 0 := joinBlocks b2003 b2004
  have b2006 : edgeBlock 12 80929 5 32 := by decide +kernel
  have b2007 : edgeBlock 12 80929 6 0 := joinBlocks b2005 b2006
  have b2008 : edgeBlock 12 80929 6 64 := by decide +kernel
  have b2009 : edgeBlock 12 80929 7 0 := joinBlocks b2007 b2008
  have b2010 : edgeBlock 12 80929 7 128 := by decide +kernel
  have b2011 : edgeBlock 12 80929 8 0 := joinBlocks b2009 b2010
  have b2012 : edgeBlock 12 80929 8 256 := by decide +kernel
  have b2013 : edgeBlock 12 80929 9 0 := joinBlocks b2011 b2012
  have b2014 : edgeBlock 12 80929 9 512 := by decide +kernel
  have b2015 : edgeBlock 12 80929 10 0 := joinBlocks b2013 b2014
  exact b2015

set_option maxHeartbeats 0 in
private theorem grp126 : edgeBlock 13 1231 6 0 ∧ edgeBlock 13 1231 6 64 := by
  have b2016 : passed 13 80929 := fromEdges (by decide +kernel) grp125
  have b2017 : edgeBlock 13 1231 0 25 := fromChild (p := 80929) (by decide +kernel) b2016
  have b2018 : edgeBlock 13 1231 1 24 := joinBlocks grp124.2.1 b2017
  have b2019 : edgeBlock 13 1231 1 26 := by decide +kernel
  have b2020 : edgeBlock 13 1231 2 24 := joinBlocks b2018 b2019
  have b2021 : edgeBlock 13 1231 2 28 := by decide +kernel
  have b2022 : edgeBlock 13 1231 3 24 := joinBlocks b2020 b2021
  have b2023 : edgeBlock 13 1231 4 16 := joinBlocks grp124.1 b2022
  have b2024 : edgeBlock 13 1231 5 0 := joinBlocks grp123.1 b2023
  have b2025 : edgeBlock 13 1231 5 32 := by decide +kernel
  have b2026 : edgeBlock 13 1231 6 0 := joinBlocks b2024 b2025
  have b2027 : edgeBlock 13 1231 4 64 := by decide +kernel
  have b2028 : edgeBlock 13 1231 4 80 := by decide +kernel
  have b2029 : edgeBlock 13 1231 5 64 := joinBlocks b2027 b2028
  have b2030 : edgeBlock 13 1231 5 96 := by decide +kernel
  have b2031 : edgeBlock 13 1231 6 64 := joinBlocks b2029 b2030
  exact ⟨b2026, b2031⟩

set_option maxHeartbeats 0 in
private theorem grp127 : edgeBlock 13 1231 12 0 ∧ edgeBlock 13 1231 12 4096 := by
  have b2032 : edgeBlock 13 1231 7 0 := joinBlocks grp126.1 grp126.2
  have b2033 : edgeBlock 13 1231 5 128 := by decide +kernel
  have b2034 : edgeBlock 13 1231 5 160 := by decide +kernel
  have b2035 : edgeBlock 13 1231 6 128 := joinBlocks b2033 b2034
  have b2036 : edgeBlock 13 1231 6 192 := by decide +kernel
  have b2037 : edgeBlock 13 1231 7 128 := joinBlocks b2035 b2036
  have b2038 : edgeBlock 13 1231 8 0 := joinBlocks b2032 b2037
  have b2039 : edgeBlock 13 1231 8 256 := by decide +kernel
  have b2040 : edgeBlock 13 1231 9 0 := joinBlocks b2038 b2039
  have b2041 : edgeBlock 13 1231 9 512 := by decide +kernel
  have b2042 : edgeBlock 13 1231 10 0 := joinBlocks b2040 b2041
  have b2043 : edgeBlock 13 1231 10 1024 := by decide +kernel
  have b2044 : edgeBlock 13 1231 11 0 := joinBlocks b2042 b2043
  have b2045 : edgeBlock 13 1231 11 2048 := by decide +kernel
  have b2046 : edgeBlock 13 1231 12 0 := joinBlocks b2044 b2045
  have b2047 : edgeBlock 13 1231 12 4096 := by decide +kernel
  exact ⟨b2046, b2047⟩

set_option maxHeartbeats 0 in
private theorem grp128 : edgeBlock 14 389 2 0 ∧ edgeBlock 13 4217 0 0 ∧ edgeBlock 11 197609 2 0 ∧ edgeBlock 11 197609 2 4 := by
  have b2048 : edgeBlock 13 1231 13 0 := joinBlocks grp127.1 grp127.2
  have b2049 : edgeBlock 13 1231 13 8192 := by decide +kernel
  have b2050 : edgeBlock 13 1231 14 0 := joinBlocks b2048 b2049
  have b2051 : passed 14 1231 := fromEdges (by decide +kernel) b2050
  have b2052 : edgeBlock 14 389 0 0 := fromChild (p := 1231) (by decide +kernel) b2051
  have b2053 : edgeBlock 14 389 0 1 := by decide +kernel
  have b2054 : edgeBlock 14 389 1 0 := joinBlocks b2052 b2053
  have b2055 : edgeBlock 14 389 1 2 := by decide +kernel
  have b2056 : edgeBlock 14 389 2 0 := joinBlocks b2054 b2055
  have b2057 : edgeBlock 13 4217 0 0 := by decide +kernel
  have b2058 : edgeBlock 11 197609 0 0 := by decide +kernel
  have b2059 : edgeBlock 11 197609 0 1 := by decide +kernel
  have b2060 : edgeBlock 11 197609 1 0 := joinBlocks b2058 b2059
  have b2061 : edgeBlock 11 197609 1 2 := by decide +kernel
  have b2062 : edgeBlock 11 197609 2 0 := joinBlocks b2060 b2061
  have b2063 : edgeBlock 11 197609 2 4 := by decide +kernel
  exact ⟨b2056, b2057, b2062, b2063⟩

set_option maxHeartbeats 0 in
private theorem grp129 : edgeBlock 11 197609 10 0 ∧ edgeBlock 11 197609 10 1024 := by
  have b2064 : edgeBlock 11 197609 3 0 := joinBlocks grp128.2.2.1 grp128.2.2.2
  have b2065 : edgeBlock 11 197609 3 8 := by decide +kernel
  have b2066 : edgeBlock 11 197609 4 0 := joinBlocks b2064 b2065
  have b2067 : edgeBlock 11 197609 4 16 := by decide +kernel
  have b2068 : edgeBlock 11 197609 5 0 := joinBlocks b2066 b2067
  have b2069 : edgeBlock 11 197609 5 32 := by decide +kernel
  have b2070 : edgeBlock 11 197609 6 0 := joinBlocks b2068 b2069
  have b2071 : edgeBlock 11 197609 6 64 := by decide +kernel
  have b2072 : edgeBlock 11 197609 7 0 := joinBlocks b2070 b2071
  have b2073 : edgeBlock 11 197609 7 128 := by decide +kernel
  have b2074 : edgeBlock 11 197609 8 0 := joinBlocks b2072 b2073
  have b2075 : edgeBlock 11 197609 8 256 := by decide +kernel
  have b2076 : edgeBlock 11 197609 9 0 := joinBlocks b2074 b2075
  have b2077 : edgeBlock 11 197609 9 512 := by decide +kernel
  have b2078 : edgeBlock 11 197609 10 0 := joinBlocks b2076 b2077
  have b2079 : edgeBlock 11 197609 10 1024 := by decide +kernel
  exact ⟨b2078, b2079⟩

set_option maxHeartbeats 0 in
private theorem grp130 : edgeBlock 12 31079 6 0 ∧ edgeBlock 12 31079 6 64 := by
  have b2080 : edgeBlock 11 197609 11 0 := joinBlocks grp129.1 grp129.2
  have b2081 : passed 12 197609 := fromEdges (by decide +kernel) b2080
  have b2082 : edgeBlock 12 31079 0 0 := fromChild (p := 197609) (by decide +kernel) b2081
  have b2083 : edgeBlock 12 31079 0 1 := by decide +kernel
  have b2084 : edgeBlock 12 31079 1 0 := joinBlocks b2082 b2083
  have b2085 : edgeBlock 12 31079 1 2 := by decide +kernel
  have b2086 : edgeBlock 12 31079 2 0 := joinBlocks b2084 b2085
  have b2087 : edgeBlock 12 31079 2 4 := by decide +kernel
  have b2088 : edgeBlock 12 31079 3 0 := joinBlocks b2086 b2087
  have b2089 : edgeBlock 12 31079 3 8 := by decide +kernel
  have b2090 : edgeBlock 12 31079 4 0 := joinBlocks b2088 b2089
  have b2091 : edgeBlock 12 31079 4 16 := by decide +kernel
  have b2092 : edgeBlock 12 31079 5 0 := joinBlocks b2090 b2091
  have b2093 : edgeBlock 12 31079 5 32 := by decide +kernel
  have b2094 : edgeBlock 12 31079 6 0 := joinBlocks b2092 b2093
  have b2095 : edgeBlock 12 31079 6 64 := by decide +kernel
  exact ⟨b2094, b2095⟩

set_option maxHeartbeats 0 in
private theorem grp131 : edgeBlock 13 4217 2 0 := by
  have b2096 : edgeBlock 12 31079 7 0 := joinBlocks grp130.1 grp130.2
  have b2097 : edgeBlock 12 31079 7 128 := by decide +kernel
  have b2098 : edgeBlock 12 31079 8 0 := joinBlocks b2096 b2097
  have b2099 : edgeBlock 12 31079 8 256 := by decide +kernel
  have b2100 : edgeBlock 12 31079 9 0 := joinBlocks b2098 b2099
  have b2101 : edgeBlock 12 31079 9 512 := by decide +kernel
  have b2102 : edgeBlock 12 31079 10 0 := joinBlocks b2100 b2101
  have b2103 : edgeBlock 12 31079 10 1024 := by decide +kernel
  have b2104 : edgeBlock 12 31079 11 0 := joinBlocks b2102 b2103
  have b2105 : edgeBlock 12 31079 11 2048 := by decide +kernel
  have b2106 : edgeBlock 12 31079 12 0 := joinBlocks b2104 b2105
  have b2107 : passed 13 31079 := fromEdges (by decide +kernel) b2106
  have b2108 : edgeBlock 13 4217 0 1 := fromChild (p := 31079) (by decide +kernel) b2107
  have b2109 : edgeBlock 13 4217 1 0 := joinBlocks grp128.2.1 b2108
  have b2110 : edgeBlock 13 4217 1 2 := by decide +kernel
  have b2111 : edgeBlock 13 4217 2 0 := joinBlocks b2109 b2110
  exact b2111

set_option maxHeartbeats 0 in
private theorem grp132 : edgeBlock 13 4217 10 0 := by
  have b2112 : edgeBlock 13 4217 2 4 := by decide +kernel
  have b2113 : edgeBlock 13 4217 3 0 := joinBlocks grp131 b2112
  have b2114 : edgeBlock 13 4217 3 8 := by decide +kernel
  have b2115 : edgeBlock 13 4217 4 0 := joinBlocks b2113 b2114
  have b2116 : edgeBlock 13 4217 4 16 := by decide +kernel
  have b2117 : edgeBlock 13 4217 5 0 := joinBlocks b2115 b2116
  have b2118 : edgeBlock 13 4217 5 32 := by decide +kernel
  have b2119 : edgeBlock 13 4217 6 0 := joinBlocks b2117 b2118
  have b2120 : edgeBlock 13 4217 6 64 := by decide +kernel
  have b2121 : edgeBlock 13 4217 7 0 := joinBlocks b2119 b2120
  have b2122 : edgeBlock 13 4217 7 128 := by decide +kernel
  have b2123 : edgeBlock 13 4217 8 0 := joinBlocks b2121 b2122
  have b2124 : edgeBlock 13 4217 8 256 := by decide +kernel
  have b2125 : edgeBlock 13 4217 9 0 := joinBlocks b2123 b2124
  have b2126 : edgeBlock 13 4217 9 512 := by decide +kernel
  have b2127 : edgeBlock 13 4217 10 0 := joinBlocks b2125 b2126
  exact b2127

set_option maxHeartbeats 0 in
private theorem grp133 : edgeBlock 14 389 1 4 ∧ edgeBlock 14 389 0 6 ∧ edgeBlock 13 8039 0 0 ∧ edgeBlock 12 35803 0 0 ∧ edgeBlock 11 195887 8 0 := by
  have b2128 : edgeBlock 13 4217 10 1024 := by decide +kernel
  have b2129 : edgeBlock 13 4217 11 0 := joinBlocks grp132 b2128
  have b2130 : edgeBlock 13 4217 11 2048 := by decide +kernel
  have b2131 : edgeBlock 13 4217 12 0 := joinBlocks b2129 b2130
  have b2132 : passed 14 4217 := fromEdges (by decide +kernel) b2131
  have b2133 : edgeBlock 14 389 0 4 := fromChild (p := 4217) (by decide +kernel) b2132
  have b2134 : edgeBlock 14 389 0 5 := by decide +kernel
  have b2135 : edgeBlock 14 389 1 4 := joinBlocks b2133 b2134
  have b2136 : edgeBlock 14 389 0 6 := by decide +kernel
  have b2137 : edgeBlock 13 8039 0 0 := by decide +kernel
  have b2138 : edgeBlock 12 35803 0 0 := by decide +kernel
  have b2139 : edgeBlock 11 195887 6 0 := by decide +kernel
  have b2140 : edgeBlock 11 195887 6 64 := by decide +kernel
  have b2141 : edgeBlock 11 195887 7 0 := joinBlocks b2139 b2140
  have b2142 : edgeBlock 11 195887 7 128 := by decide +kernel
  have b2143 : edgeBlock 11 195887 8 0 := joinBlocks b2141 b2142
  exact ⟨b2135, b2136, b2137, b2138, b2143⟩

set_option maxHeartbeats 0 in
private theorem grp134 : edgeBlock 12 35803 4 0 ∧ edgeBlock 12 35803 4 16 := by
  have b2144 : edgeBlock 11 195887 8 256 := by decide +kernel
  have b2145 : edgeBlock 11 195887 9 0 := joinBlocks grp133.2.2.2.2 b2144
  have b2146 : edgeBlock 11 195887 9 512 := by decide +kernel
  have b2147 : edgeBlock 11 195887 10 0 := joinBlocks b2145 b2146
  have b2148 : edgeBlock 11 195887 10 1024 := by decide +kernel
  have b2149 : edgeBlock 11 195887 11 0 := joinBlocks b2147 b2148
  have b2150 : passed 12 195887 := fromEdges (by decide +kernel) b2149
  have b2151 : edgeBlock 12 35803 0 1 := fromChild (p := 195887) (by decide +kernel) b2150
  have b2152 : edgeBlock 12 35803 1 0 := joinBlocks grp133.2.2.2.1 b2151
  have b2153 : edgeBlock 12 35803 1 2 := by decide +kernel
  have b2154 : edgeBlock 12 35803 2 0 := joinBlocks b2152 b2153
  have b2155 : edgeBlock 12 35803 2 4 := by decide +kernel
  have b2156 : edgeBlock 12 35803 3 0 := joinBlocks b2154 b2155
  have b2157 : edgeBlock 12 35803 3 8 := by decide +kernel
  have b2158 : edgeBlock 12 35803 4 0 := joinBlocks b2156 b2157
  have b2159 : edgeBlock 12 35803 4 16 := by decide +kernel
  exact ⟨b2158, b2159⟩

set_option maxHeartbeats 0 in
private theorem grp135 : edgeBlock 13 8039 1 0 := by
  have b2160 : edgeBlock 12 35803 5 0 := joinBlocks grp134.1 grp134.2
  have b2161 : edgeBlock 12 35803 5 32 := by decide +kernel
  have b2162 : edgeBlock 12 35803 6 0 := joinBlocks b2160 b2161
  have b2163 : edgeBlock 12 35803 6 64 := by decide +kernel
  have b2164 : edgeBlock 12 35803 7 0 := joinBlocks b2162 b2163
  have b2165 : edgeBlock 12 35803 7 128 := by decide +kernel
  have b2166 : edgeBlock 12 35803 8 0 := joinBlocks b2164 b2165
  have b2167 : edgeBlock 12 35803 8 256 := by decide +kernel
  have b2168 : edgeBlock 12 35803 9 0 := joinBlocks b2166 b2167
  have b2169 : edgeBlock 12 35803 9 512 := by decide +kernel
  have b2170 : edgeBlock 12 35803 10 0 := joinBlocks b2168 b2169
  have b2171 : edgeBlock 12 35803 10 1024 := by decide +kernel
  have b2172 : edgeBlock 12 35803 11 0 := joinBlocks b2170 b2171
  have b2173 : passed 13 35803 := fromEdges (by decide +kernel) b2172
  have b2174 : edgeBlock 13 8039 0 1 := fromChild (p := 35803) (by decide +kernel) b2173
  have b2175 : edgeBlock 13 8039 1 0 := joinBlocks grp133.2.2.1 b2174
  exact b2175

set_option maxHeartbeats 0 in
private theorem grp136 : edgeBlock 13 8039 9 0 := by
  have b2176 : edgeBlock 13 8039 1 2 := by decide +kernel
  have b2177 : edgeBlock 13 8039 2 0 := joinBlocks grp135 b2176
  have b2178 : edgeBlock 13 8039 2 4 := by decide +kernel
  have b2179 : edgeBlock 13 8039 3 0 := joinBlocks b2177 b2178
  have b2180 : edgeBlock 13 8039 3 8 := by decide +kernel
  have b2181 : edgeBlock 13 8039 4 0 := joinBlocks b2179 b2180
  have b2182 : edgeBlock 13 8039 4 16 := by decide +kernel
  have b2183 : edgeBlock 13 8039 5 0 := joinBlocks b2181 b2182
  have b2184 : edgeBlock 13 8039 5 32 := by decide +kernel
  have b2185 : edgeBlock 13 8039 6 0 := joinBlocks b2183 b2184
  have b2186 : edgeBlock 13 8039 6 64 := by decide +kernel
  have b2187 : edgeBlock 13 8039 7 0 := joinBlocks b2185 b2186
  have b2188 : edgeBlock 13 8039 7 128 := by decide +kernel
  have b2189 : edgeBlock 13 8039 8 0 := joinBlocks b2187 b2188
  have b2190 : edgeBlock 13 8039 8 256 := by decide +kernel
  have b2191 : edgeBlock 13 8039 9 0 := joinBlocks b2189 b2190
  exact b2191

set_option maxHeartbeats 0 in
private theorem grp137 : edgeBlock 14 389 4 0 ∧ edgeBlock 14 389 1 16 ∧ edgeBlock 13 11423 8 0 ∧ edgeBlock 13 11423 8 256 := by
  have b2192 : edgeBlock 13 8039 9 512 := by decide +kernel
  have b2193 : edgeBlock 13 8039 10 0 := joinBlocks grp136 b2192
  have b2194 : edgeBlock 13 8039 10 1024 := by decide +kernel
  have b2195 : edgeBlock 13 8039 11 0 := joinBlocks b2193 b2194
  have b2196 : edgeBlock 13 8039 11 2048 := by decide +kernel
  have b2197 : edgeBlock 13 8039 12 0 := joinBlocks b2195 b2196
  have b2198 : passed 14 8039 := fromEdges (by decide +kernel) b2197
  have b2199 : edgeBlock 14 389 0 7 := fromChild (p := 8039) (by decide +kernel) b2198
  have b2200 : edgeBlock 14 389 1 6 := joinBlocks grp133.2.1 b2199
  have b2201 : edgeBlock 14 389 2 4 := joinBlocks grp133.1 b2200
  have b2202 : edgeBlock 14 389 3 0 := joinBlocks grp128.1 b2201
  have b2203 : edgeBlock 14 389 3 8 := by decide +kernel
  have b2204 : edgeBlock 14 389 4 0 := joinBlocks b2202 b2203
  have b2205 : edgeBlock 14 389 1 16 := by decide +kernel
  have b2206 : edgeBlock 13 11423 8 0 := by decide +kernel
  have b2207 : edgeBlock 13 11423 8 256 := by decide +kernel
  exact ⟨b2204, b2205, b2206, b2207⟩

set_option maxHeartbeats 0 in
private theorem grp138 : edgeBlock 14 389 3 16 ∧ edgeBlock 14 389 2 24 ∧ edgeBlock 14 389 1 28 ∧ edgeBlock 13 20899 6 0 ∧ edgeBlock 13 20899 6 64 := by
  have b2208 : edgeBlock 13 11423 9 0 := joinBlocks grp137.2.2.1 grp137.2.2.2
  have b2209 : edgeBlock 13 11423 9 512 := by decide +kernel
  have b2210 : edgeBlock 13 11423 10 0 := joinBlocks b2208 b2209
  have b2211 : edgeBlock 13 11423 10 1024 := by decide +kernel
  have b2212 : edgeBlock 13 11423 11 0 := joinBlocks b2210 b2211
  have b2213 : passed 14 11423 := fromEdges (by decide +kernel) b2212
  have b2214 : edgeBlock 14 389 0 18 := fromChild (p := 11423) (by decide +kernel) b2213
  have b2215 : edgeBlock 14 389 0 19 := by decide +kernel
  have b2216 : edgeBlock 14 389 1 18 := joinBlocks b2214 b2215
  have b2217 : edgeBlock 14 389 2 16 := joinBlocks grp137.2.1 b2216
  have b2218 : edgeBlock 14 389 2 20 := by decide +kernel
  have b2219 : edgeBlock 14 389 3 16 := joinBlocks b2217 b2218
  have b2220 : edgeBlock 14 389 2 24 := by decide +kernel
  have b2221 : edgeBlock 14 389 1 28 := by decide +kernel
  have b2222 : edgeBlock 13 20899 6 0 := by decide +kernel
  have b2223 : edgeBlock 13 20899 6 64 := by decide +kernel
  exact ⟨b2219, b2220, b2221, b2222, b2223⟩

set_option maxHeartbeats 0 in
private theorem grp139 : edgeBlock 14 389 5 0 ∧ edgeBlock 14 389 4 32 := by
  have b2224 : edgeBlock 13 20899 7 0 := joinBlocks grp138.2.2.2.1 grp138.2.2.2.2
  have b2225 : edgeBlock 13 20899 7 128 := by decide +kernel
  have b2226 : edgeBlock 13 20899 8 0 := joinBlocks b2224 b2225
  have b2227 : edgeBlock 13 20899 8 256 := by decide +kernel
  have b2228 : edgeBlock 13 20899 9 0 := joinBlocks b2226 b2227
  have b2229 : edgeBlock 13 20899 9 512 := by decide +kernel
  have b2230 : edgeBlock 13 20899 10 0 := joinBlocks b2228 b2229
  have b2231 : passed 14 20899 := fromEdges (by decide +kernel) b2230
  have b2232 : edgeBlock 14 389 0 30 := fromChild (p := 20899) (by decide +kernel) b2231
  have b2233 : edgeBlock 14 389 0 31 := by decide +kernel
  have b2234 : edgeBlock 14 389 1 30 := joinBlocks b2232 b2233
  have b2235 : edgeBlock 14 389 2 28 := joinBlocks grp138.2.2.1 b2234
  have b2236 : edgeBlock 14 389 3 24 := joinBlocks grp138.2.1 b2235
  have b2237 : edgeBlock 14 389 4 16 := joinBlocks grp138.1 b2236
  have b2238 : edgeBlock 14 389 5 0 := joinBlocks grp137.1 b2237
  have b2239 : edgeBlock 14 389 4 32 := by decide +kernel
  exact ⟨b2238, b2239⟩

set_option maxHeartbeats 0 in
private theorem grp140 : edgeBlock 14 389 10 0 ∧ edgeBlock 14 389 10 1024 := by
  have b2240 : edgeBlock 14 389 3 48 := by decide +kernel
  have b2241 : edgeBlock 14 389 3 56 := by decide +kernel
  have b2242 : edgeBlock 14 389 4 48 := joinBlocks b2240 b2241
  have b2243 : edgeBlock 14 389 5 32 := joinBlocks grp139.2 b2242
  have b2244 : edgeBlock 14 389 6 0 := joinBlocks grp139.1 b2243
  have b2245 : edgeBlock 14 389 5 64 := by decide +kernel
  have b2246 : edgeBlock 14 389 5 96 := by decide +kernel
  have b2247 : edgeBlock 14 389 6 64 := joinBlocks b2245 b2246
  have b2248 : edgeBlock 14 389 7 0 := joinBlocks b2244 b2247
  have b2249 : edgeBlock 14 389 7 128 := by decide +kernel
  have b2250 : edgeBlock 14 389 8 0 := joinBlocks b2248 b2249
  have b2251 : edgeBlock 14 389 8 256 := by decide +kernel
  have b2252 : edgeBlock 14 389 9 0 := joinBlocks b2250 b2251
  have b2253 : edgeBlock 14 389 9 512 := by decide +kernel
  have b2254 : edgeBlock 14 389 10 0 := joinBlocks b2252 b2253
  have b2255 : edgeBlock 14 389 10 1024 := by decide +kernel
  exact ⟨b2254, b2255⟩

set_option maxHeartbeats 0 in
private theorem grp141 : edgeBlock 15 19 3 0 ∧ edgeBlock 15 19 0 8 ∧ edgeBlock 14 347 0 0 ∧ edgeBlock 12 11383 0 0 := by
  have b2256 : edgeBlock 14 389 11 0 := joinBlocks grp140.1 grp140.2
  have b2257 : edgeBlock 14 389 11 2048 := by decide +kernel
  have b2258 : edgeBlock 14 389 12 0 := joinBlocks b2256 b2257
  have b2259 : edgeBlock 14 389 12 4096 := by decide +kernel
  have b2260 : edgeBlock 14 389 13 0 := joinBlocks b2258 b2259
  have b2261 : edgeBlock 14 389 13 8192 := by decide +kernel
  have b2262 : edgeBlock 14 389 14 0 := joinBlocks b2260 b2261
  have b2263 : passed 15 389 := fromEdges (by decide +kernel) b2262
  have b2264 : edgeBlock 15 19 0 6 := fromChild (p := 389) (by decide +kernel) b2263
  have b2265 : edgeBlock 15 19 0 7 := by decide +kernel
  have b2266 : edgeBlock 15 19 1 6 := joinBlocks b2264 b2265
  have b2267 : edgeBlock 15 19 2 4 := joinBlocks grp106.1 b2266
  have b2268 : edgeBlock 15 19 3 0 := joinBlocks grp79.1 b2267
  have b2269 : edgeBlock 15 19 0 8 := by decide +kernel
  have b2270 : edgeBlock 14 347 0 0 := by decide +kernel
  have b2271 : edgeBlock 12 11383 0 0 := by decide +kernel
  exact ⟨b2268, b2269, b2270, b2271⟩

set_option maxHeartbeats 0 in
private theorem grp142 : edgeBlock 10 386501 11 0 ∧ edgeBlock 10 386501 11 2048 := by
  have b2272 : edgeBlock 10 386501 4 0 := by decide +kernel
  have b2273 : edgeBlock 10 386501 4 16 := by decide +kernel
  have b2274 : edgeBlock 10 386501 5 0 := joinBlocks b2272 b2273
  have b2275 : edgeBlock 10 386501 5 32 := by decide +kernel
  have b2276 : edgeBlock 10 386501 6 0 := joinBlocks b2274 b2275
  have b2277 : edgeBlock 10 386501 6 64 := by decide +kernel
  have b2278 : edgeBlock 10 386501 7 0 := joinBlocks b2276 b2277
  have b2279 : edgeBlock 10 386501 7 128 := by decide +kernel
  have b2280 : edgeBlock 10 386501 8 0 := joinBlocks b2278 b2279
  have b2281 : edgeBlock 10 386501 8 256 := by decide +kernel
  have b2282 : edgeBlock 10 386501 9 0 := joinBlocks b2280 b2281
  have b2283 : edgeBlock 10 386501 9 512 := by decide +kernel
  have b2284 : edgeBlock 10 386501 10 0 := joinBlocks b2282 b2283
  have b2285 : edgeBlock 10 386501 10 1024 := by decide +kernel
  have b2286 : edgeBlock 10 386501 11 0 := joinBlocks b2284 b2285
  have b2287 : edgeBlock 10 386501 11 2048 := by decide +kernel
  exact ⟨b2286, b2287⟩

set_option maxHeartbeats 0 in
private theorem grp143 : edgeBlock 11 67033 6 0 ∧ edgeBlock 11 67033 6 64 := by
  have b2288 : edgeBlock 10 386501 12 0 := joinBlocks grp142.1 grp142.2
  have b2289 : passed 11 386501 := fromEdges (by decide +kernel) b2288
  have b2290 : edgeBlock 11 67033 0 0 := fromChild (p := 386501) (by decide +kernel) b2289
  have b2291 : edgeBlock 11 67033 0 1 := by decide +kernel
  have b2292 : edgeBlock 11 67033 1 0 := joinBlocks b2290 b2291
  have b2293 : edgeBlock 11 67033 1 2 := by decide +kernel
  have b2294 : edgeBlock 11 67033 2 0 := joinBlocks b2292 b2293
  have b2295 : edgeBlock 11 67033 2 4 := by decide +kernel
  have b2296 : edgeBlock 11 67033 3 0 := joinBlocks b2294 b2295
  have b2297 : edgeBlock 11 67033 3 8 := by decide +kernel
  have b2298 : edgeBlock 11 67033 4 0 := joinBlocks b2296 b2297
  have b2299 : edgeBlock 11 67033 4 16 := by decide +kernel
  have b2300 : edgeBlock 11 67033 5 0 := joinBlocks b2298 b2299
  have b2301 : edgeBlock 11 67033 5 32 := by decide +kernel
  have b2302 : edgeBlock 11 67033 6 0 := joinBlocks b2300 b2301
  have b2303 : edgeBlock 11 67033 6 64 := by decide +kernel
  exact ⟨b2302, b2303⟩

set_option maxHeartbeats 0 in
private theorem grp144 : edgeBlock 12 11383 2 0 := by
  have b2304 : edgeBlock 11 67033 7 0 := joinBlocks grp143.1 grp143.2
  have b2305 : edgeBlock 11 67033 7 128 := by decide +kernel
  have b2306 : edgeBlock 11 67033 8 0 := joinBlocks b2304 b2305
  have b2307 : edgeBlock 11 67033 8 256 := by decide +kernel
  have b2308 : edgeBlock 11 67033 9 0 := joinBlocks b2306 b2307
  have b2309 : edgeBlock 11 67033 9 512 := by decide +kernel
  have b2310 : edgeBlock 11 67033 10 0 := joinBlocks b2308 b2309
  have b2311 : edgeBlock 11 67033 10 1024 := by decide +kernel
  have b2312 : edgeBlock 11 67033 11 0 := joinBlocks b2310 b2311
  have b2313 : edgeBlock 11 67033 11 2048 := by decide +kernel
  have b2314 : edgeBlock 11 67033 12 0 := joinBlocks b2312 b2313
  have b2315 : passed 12 67033 := fromEdges (by decide +kernel) b2314
  have b2316 : edgeBlock 12 11383 0 1 := fromChild (p := 67033) (by decide +kernel) b2315
  have b2317 : edgeBlock 12 11383 1 0 := joinBlocks grp141.2.2.2 b2316
  have b2318 : edgeBlock 12 11383 1 2 := by decide +kernel
  have b2319 : edgeBlock 12 11383 2 0 := joinBlocks b2317 b2318
  exact b2319

set_option maxHeartbeats 0 in
private theorem grp145 : edgeBlock 12 11383 8 0 := by
  have b2320 : edgeBlock 12 11383 2 4 := by decide +kernel
  have b2321 : edgeBlock 12 11383 3 0 := joinBlocks grp144 b2320
  have b2322 : edgeBlock 12 11383 3 8 := by decide +kernel
  have b2323 : edgeBlock 12 11383 4 0 := joinBlocks b2321 b2322
  have b2324 : edgeBlock 12 11383 4 16 := by decide +kernel
  have b2325 : edgeBlock 12 11383 5 0 := joinBlocks b2323 b2324
  have b2326 : edgeBlock 12 11383 3 32 := by decide +kernel
  have b2327 : edgeBlock 12 11383 3 40 := by decide +kernel
  have b2328 : edgeBlock 12 11383 4 32 := joinBlocks b2326 b2327
  have b2329 : edgeBlock 12 11383 4 48 := by decide +kernel
  have b2330 : edgeBlock 12 11383 5 32 := joinBlocks b2328 b2329
  have b2331 : edgeBlock 12 11383 6 0 := joinBlocks b2325 b2330
  have b2332 : edgeBlock 12 11383 6 64 := by decide +kernel
  have b2333 : edgeBlock 12 11383 7 0 := joinBlocks b2331 b2332
  have b2334 : edgeBlock 12 11383 7 128 := by decide +kernel
  have b2335 : edgeBlock 12 11383 8 0 := joinBlocks b2333 b2334
  exact b2335

set_option maxHeartbeats 0 in
private theorem grp146 : edgeBlock 13 3049 2 0 := by
  have b2336 : edgeBlock 12 11383 8 256 := by decide +kernel
  have b2337 : edgeBlock 12 11383 9 0 := joinBlocks grp145 b2336
  have b2338 : edgeBlock 12 11383 9 512 := by decide +kernel
  have b2339 : edgeBlock 12 11383 10 0 := joinBlocks b2337 b2338
  have b2340 : edgeBlock 12 11383 10 1024 := by decide +kernel
  have b2341 : edgeBlock 12 11383 11 0 := joinBlocks b2339 b2340
  have b2342 : edgeBlock 12 11383 11 2048 := by decide +kernel
  have b2343 : edgeBlock 12 11383 12 0 := joinBlocks b2341 b2342
  have b2344 : edgeBlock 12 11383 12 4096 := by decide +kernel
  have b2345 : edgeBlock 12 11383 13 0 := joinBlocks b2343 b2344
  have b2346 : passed 13 11383 := fromEdges (by decide +kernel) b2345
  have b2347 : edgeBlock 13 3049 0 0 := fromChild (p := 11383) (by decide +kernel) b2346
  have b2348 : edgeBlock 13 3049 0 1 := by decide +kernel
  have b2349 : edgeBlock 13 3049 1 0 := joinBlocks b2347 b2348
  have b2350 : edgeBlock 13 3049 1 2 := by decide +kernel
  have b2351 : edgeBlock 13 3049 2 0 := joinBlocks b2349 b2350
  exact b2351

set_option maxHeartbeats 0 in
private theorem grp147 : edgeBlock 13 3049 1 4 ∧ edgeBlock 11 255907 11 0 := by
  have b2352 : edgeBlock 13 3049 1 4 := by decide +kernel
  have b2353 : edgeBlock 11 255907 4 0 := by decide +kernel
  have b2354 : edgeBlock 11 255907 4 16 := by decide +kernel
  have b2355 : edgeBlock 11 255907 5 0 := joinBlocks b2353 b2354
  have b2356 : edgeBlock 11 255907 5 32 := by decide +kernel
  have b2357 : edgeBlock 11 255907 6 0 := joinBlocks b2355 b2356
  have b2358 : edgeBlock 11 255907 6 64 := by decide +kernel
  have b2359 : edgeBlock 11 255907 7 0 := joinBlocks b2357 b2358
  have b2360 : edgeBlock 11 255907 7 128 := by decide +kernel
  have b2361 : edgeBlock 11 255907 8 0 := joinBlocks b2359 b2360
  have b2362 : edgeBlock 11 255907 8 256 := by decide +kernel
  have b2363 : edgeBlock 11 255907 9 0 := joinBlocks b2361 b2362
  have b2364 : edgeBlock 11 255907 9 512 := by decide +kernel
  have b2365 : edgeBlock 11 255907 10 0 := joinBlocks b2363 b2364
  have b2366 : edgeBlock 11 255907 10 1024 := by decide +kernel
  have b2367 : edgeBlock 11 255907 11 0 := joinBlocks b2365 b2366
  exact ⟨b2352, b2367⟩

set_option maxHeartbeats 0 in
private theorem grp148 : edgeBlock 12 40531 7 0 := by
  have b2368 : passed 12 255907 := fromEdges (by decide +kernel) grp147.2
  have b2369 : edgeBlock 12 40531 0 0 := fromChild (p := 255907) (by decide +kernel) b2368
  have b2370 : edgeBlock 12 40531 0 1 := by decide +kernel
  have b2371 : edgeBlock 12 40531 1 0 := joinBlocks b2369 b2370
  have b2372 : edgeBlock 12 40531 1 2 := by decide +kernel
  have b2373 : edgeBlock 12 40531 2 0 := joinBlocks b2371 b2372
  have b2374 : edgeBlock 12 40531 2 4 := by decide +kernel
  have b2375 : edgeBlock 12 40531 3 0 := joinBlocks b2373 b2374
  have b2376 : edgeBlock 12 40531 3 8 := by decide +kernel
  have b2377 : edgeBlock 12 40531 4 0 := joinBlocks b2375 b2376
  have b2378 : edgeBlock 12 40531 4 16 := by decide +kernel
  have b2379 : edgeBlock 12 40531 5 0 := joinBlocks b2377 b2378
  have b2380 : edgeBlock 12 40531 5 32 := by decide +kernel
  have b2381 : edgeBlock 12 40531 6 0 := joinBlocks b2379 b2380
  have b2382 : edgeBlock 12 40531 6 64 := by decide +kernel
  have b2383 : edgeBlock 12 40531 7 0 := joinBlocks b2381 b2382
  exact b2383

set_option maxHeartbeats 0 in
private theorem grp149 : edgeBlock 13 3049 0 6 ∧ edgeBlock 12 53831 3 0 ∧ edgeBlock 12 53831 3 8 := by
  have b2384 : edgeBlock 12 40531 7 128 := by decide +kernel
  have b2385 : edgeBlock 12 40531 8 0 := joinBlocks grp148 b2384
  have b2386 : edgeBlock 12 40531 8 256 := by decide +kernel
  have b2387 : edgeBlock 12 40531 9 0 := joinBlocks b2385 b2386
  have b2388 : edgeBlock 12 40531 9 512 := by decide +kernel
  have b2389 : edgeBlock 12 40531 10 0 := joinBlocks b2387 b2388
  have b2390 : edgeBlock 12 40531 10 1024 := by decide +kernel
  have b2391 : edgeBlock 12 40531 11 0 := joinBlocks b2389 b2390
  have b2392 : passed 13 40531 := fromEdges (by decide +kernel) b2391
  have b2393 : edgeBlock 13 3049 0 6 := fromChild (p := 40531) (by decide +kernel) b2392
  have b2394 : edgeBlock 12 53831 1 0 := by decide +kernel
  have b2395 : edgeBlock 12 53831 1 2 := by decide +kernel
  have b2396 : edgeBlock 12 53831 2 0 := joinBlocks b2394 b2395
  have b2397 : edgeBlock 12 53831 2 4 := by decide +kernel
  have b2398 : edgeBlock 12 53831 3 0 := joinBlocks b2396 b2397
  have b2399 : edgeBlock 12 53831 3 8 := by decide +kernel
  exact ⟨b2393, b2398, b2399⟩

set_option maxHeartbeats 0 in
private theorem grp150 : passed 13 53831 := by
  have b2400 : edgeBlock 12 53831 4 0 := joinBlocks grp149.2.1 grp149.2.2
  have b2401 : edgeBlock 12 53831 4 16 := by decide +kernel
  have b2402 : edgeBlock 12 53831 5 0 := joinBlocks b2400 b2401
  have b2403 : edgeBlock 12 53831 5 32 := by decide +kernel
  have b2404 : edgeBlock 12 53831 6 0 := joinBlocks b2402 b2403
  have b2405 : edgeBlock 12 53831 6 64 := by decide +kernel
  have b2406 : edgeBlock 12 53831 7 0 := joinBlocks b2404 b2405
  have b2407 : edgeBlock 12 53831 7 128 := by decide +kernel
  have b2408 : edgeBlock 12 53831 8 0 := joinBlocks b2406 b2407
  have b2409 : edgeBlock 12 53831 8 256 := by decide +kernel
  have b2410 : edgeBlock 12 53831 9 0 := joinBlocks b2408 b2409
  have b2411 : edgeBlock 12 53831 9 512 := by decide +kernel
  have b2412 : edgeBlock 12 53831 10 0 := joinBlocks b2410 b2411
  have b2413 : edgeBlock 12 53831 10 1024 := by decide +kernel
  have b2414 : edgeBlock 12 53831 11 0 := joinBlocks b2412 b2413
  have b2415 : passed 13 53831 := fromEdges (by decide +kernel) b2414
  exact b2415

set_option maxHeartbeats 0 in
private theorem grp151 : edgeBlock 13 3049 8 0 := by
  have b2416 : edgeBlock 13 3049 0 7 := fromChild (p := 53831) (by decide +kernel) grp150
  have b2417 : edgeBlock 13 3049 1 6 := joinBlocks grp149.1 b2416
  have b2418 : edgeBlock 13 3049 2 4 := joinBlocks grp147.1 b2417
  have b2419 : edgeBlock 13 3049 3 0 := joinBlocks grp146 b2418
  have b2420 : edgeBlock 13 3049 2 8 := by decide +kernel
  have b2421 : edgeBlock 13 3049 2 12 := by decide +kernel
  have b2422 : edgeBlock 13 3049 3 8 := joinBlocks b2420 b2421
  have b2423 : edgeBlock 13 3049 4 0 := joinBlocks b2419 b2422
  have b2424 : edgeBlock 13 3049 4 16 := by decide +kernel
  have b2425 : edgeBlock 13 3049 5 0 := joinBlocks b2423 b2424
  have b2426 : edgeBlock 13 3049 5 32 := by decide +kernel
  have b2427 : edgeBlock 13 3049 6 0 := joinBlocks b2425 b2426
  have b2428 : edgeBlock 13 3049 6 64 := by decide +kernel
  have b2429 : edgeBlock 13 3049 7 0 := joinBlocks b2427 b2428
  have b2430 : edgeBlock 13 3049 7 128 := by decide +kernel
  have b2431 : edgeBlock 13 3049 8 0 := joinBlocks b2429 b2430
  exact b2431

set_option maxHeartbeats 0 in
private theorem grp152 : edgeBlock 14 347 1 0 ∧ edgeBlock 14 347 0 2 ∧ edgeBlock 13 2423 0 0 ∧ edgeBlock 12 16673 4 0 := by
  have b2432 : edgeBlock 13 3049 8 256 := by decide +kernel
  have b2433 : edgeBlock 13 3049 9 0 := joinBlocks grp151 b2432
  have b2434 : edgeBlock 13 3049 9 512 := by decide +kernel
  have b2435 : edgeBlock 13 3049 10 0 := joinBlocks b2433 b2434
  have b2436 : edgeBlock 13 3049 10 1024 := by decide +kernel
  have b2437 : edgeBlock 13 3049 11 0 := joinBlocks b2435 b2436
  have b2438 : edgeBlock 13 3049 11 2048 := by decide +kernel
  have b2439 : edgeBlock 13 3049 12 0 := joinBlocks b2437 b2438
  have b2440 : edgeBlock 13 3049 12 4096 := by decide +kernel
  have b2441 : edgeBlock 13 3049 13 0 := joinBlocks b2439 b2440
  have b2442 : passed 14 3049 := fromEdges (by decide +kernel) b2441
  have b2443 : edgeBlock 14 347 0 1 := fromChild (p := 3049) (by decide +kernel) b2442
  have b2444 : edgeBlock 14 347 1 0 := joinBlocks grp141.2.2.1 b2443
  have b2445 : edgeBlock 14 347 0 2 := by decide +kernel
  have b2446 : edgeBlock 13 2423 0 0 := by decide +kernel
  have b2447 : edgeBlock 12 16673 4 0 := by decide +kernel
  exact ⟨b2444, b2445, b2446, b2447⟩

set_option maxHeartbeats 0 in
private theorem grp153 : edgeBlock 12 16673 12 0 := by
  have b2448 : edgeBlock 12 16673 4 16 := by decide +kernel
  have b2449 : edgeBlock 12 16673 5 0 := joinBlocks grp152.2.2.2 b2448
  have b2450 : edgeBlock 12 16673 5 32 := by decide +kernel
  have b2451 : edgeBlock 12 16673 6 0 := joinBlocks b2449 b2450
  have b2452 : edgeBlock 12 16673 6 64 := by decide +kernel
  have b2453 : edgeBlock 12 16673 7 0 := joinBlocks b2451 b2452
  have b2454 : edgeBlock 12 16673 7 128 := by decide +kernel
  have b2455 : edgeBlock 12 16673 8 0 := joinBlocks b2453 b2454
  have b2456 : edgeBlock 12 16673 8 256 := by decide +kernel
  have b2457 : edgeBlock 12 16673 9 0 := joinBlocks b2455 b2456
  have b2458 : edgeBlock 12 16673 9 512 := by decide +kernel
  have b2459 : edgeBlock 12 16673 10 0 := joinBlocks b2457 b2458
  have b2460 : edgeBlock 12 16673 10 1024 := by decide +kernel
  have b2461 : edgeBlock 12 16673 11 0 := joinBlocks b2459 b2460
  have b2462 : edgeBlock 12 16673 11 2048 := by decide +kernel
  have b2463 : edgeBlock 12 16673 12 0 := joinBlocks b2461 b2462
  exact b2463

set_option maxHeartbeats 0 in
private theorem grp154 : edgeBlock 13 2423 1 0 ∧ edgeBlock 13 2423 0 2 ∧ edgeBlock 12 23563 7 0 ∧ edgeBlock 12 23563 7 128 := by
  have b2464 : passed 13 16673 := fromEdges (by decide +kernel) grp153
  have b2465 : edgeBlock 13 2423 0 1 := fromChild (p := 16673) (by decide +kernel) b2464
  have b2466 : edgeBlock 13 2423 1 0 := joinBlocks grp152.2.2.1 b2465
  have b2467 : edgeBlock 13 2423 0 2 := by decide +kernel
  have b2468 : edgeBlock 12 23563 2 0 := by decide +kernel
  have b2469 : edgeBlock 12 23563 2 4 := by decide +kernel
  have b2470 : edgeBlock 12 23563 3 0 := joinBlocks b2468 b2469
  have b2471 : edgeBlock 12 23563 3 8 := by decide +kernel
  have b2472 : edgeBlock 12 23563 4 0 := joinBlocks b2470 b2471
  have b2473 : edgeBlock 12 23563 4 16 := by decide +kernel
  have b2474 : edgeBlock 12 23563 5 0 := joinBlocks b2472 b2473
  have b2475 : edgeBlock 12 23563 5 32 := by decide +kernel
  have b2476 : edgeBlock 12 23563 6 0 := joinBlocks b2474 b2475
  have b2477 : edgeBlock 12 23563 6 64 := by decide +kernel
  have b2478 : edgeBlock 12 23563 7 0 := joinBlocks b2476 b2477
  have b2479 : edgeBlock 12 23563 7 128 := by decide +kernel
  exact ⟨b2466, b2467, b2478, b2479⟩

set_option maxHeartbeats 0 in
private theorem grp155 : edgeBlock 13 2423 2 0 ∧ edgeBlock 13 2423 1 4 ∧ edgeBlock 12 59141 4 0 ∧ edgeBlock 12 59141 4 16 := by
  have b2480 : edgeBlock 12 23563 8 0 := joinBlocks grp154.2.2.1 grp154.2.2.2
  have b2481 : edgeBlock 12 23563 8 256 := by decide +kernel
  have b2482 : edgeBlock 12 23563 9 0 := joinBlocks b2480 b2481
  have b2483 : edgeBlock 12 23563 9 512 := by decide +kernel
  have b2484 : edgeBlock 12 23563 10 0 := joinBlocks b2482 b2483
  have b2485 : edgeBlock 12 23563 10 1024 := by decide +kernel
  have b2486 : edgeBlock 12 23563 11 0 := joinBlocks b2484 b2485
  have b2487 : edgeBlock 12 23563 11 2048 := by decide +kernel
  have b2488 : edgeBlock 12 23563 12 0 := joinBlocks b2486 b2487
  have b2489 : passed 13 23563 := fromEdges (by decide +kernel) b2488
  have b2490 : edgeBlock 13 2423 0 3 := fromChild (p := 23563) (by decide +kernel) b2489
  have b2491 : edgeBlock 13 2423 1 2 := joinBlocks grp154.2.1 b2490
  have b2492 : edgeBlock 13 2423 2 0 := joinBlocks grp154.1 b2491
  have b2493 : edgeBlock 13 2423 1 4 := by decide +kernel
  have b2494 : edgeBlock 12 59141 4 0 := by decide +kernel
  have b2495 : edgeBlock 12 59141 4 16 := by decide +kernel
  exact ⟨b2492, b2493, b2494, b2495⟩

set_option maxHeartbeats 0 in
private theorem grp156 : edgeBlock 13 2423 0 6 ∧ edgeBlock 13 2423 0 7 := by
  have b2496 : edgeBlock 12 59141 5 0 := joinBlocks grp155.2.2.1 grp155.2.2.2
  have b2497 : edgeBlock 12 59141 5 32 := by decide +kernel
  have b2498 : edgeBlock 12 59141 6 0 := joinBlocks b2496 b2497
  have b2499 : edgeBlock 12 59141 6 64 := by decide +kernel
  have b2500 : edgeBlock 12 59141 7 0 := joinBlocks b2498 b2499
  have b2501 : edgeBlock 12 59141 7 128 := by decide +kernel
  have b2502 : edgeBlock 12 59141 8 0 := joinBlocks b2500 b2501
  have b2503 : edgeBlock 12 59141 8 256 := by decide +kernel
  have b2504 : edgeBlock 12 59141 9 0 := joinBlocks b2502 b2503
  have b2505 : edgeBlock 12 59141 9 512 := by decide +kernel
  have b2506 : edgeBlock 12 59141 10 0 := joinBlocks b2504 b2505
  have b2507 : edgeBlock 12 59141 10 1024 := by decide +kernel
  have b2508 : edgeBlock 12 59141 11 0 := joinBlocks b2506 b2507
  have b2509 : passed 13 59141 := fromEdges (by decide +kernel) b2508
  have b2510 : edgeBlock 13 2423 0 6 := fromChild (p := 59141) (by decide +kernel) b2509
  have b2511 : edgeBlock 13 2423 0 7 := by decide +kernel
  exact ⟨b2510, b2511⟩

set_option maxHeartbeats 0 in
private theorem grp157 : edgeBlock 13 2423 3 0 ∧ edgeBlock 13 2423 1 8 ∧ edgeBlock 12 63799 0 0 ∧ edgeBlock 11 264283 4 0 := by
  have b2512 : edgeBlock 13 2423 1 6 := joinBlocks grp156.1 grp156.2
  have b2513 : edgeBlock 13 2423 2 4 := joinBlocks grp155.2.1 b2512
  have b2514 : edgeBlock 13 2423 3 0 := joinBlocks grp155.1 b2513
  have b2515 : edgeBlock 13 2423 0 8 := by decide +kernel
  have b2516 : edgeBlock 12 36251 10 0 := by decide +kernel
  have b2517 : edgeBlock 12 36251 10 1024 := by decide +kernel
  have b2518 : edgeBlock 12 36251 11 0 := joinBlocks b2516 b2517
  have b2519 : passed 13 36251 := fromEdges (by decide +kernel) b2518
  have b2520 : edgeBlock 13 2423 0 9 := fromChild (p := 36251) (by decide +kernel) b2519
  have b2521 : edgeBlock 13 2423 1 8 := joinBlocks b2515 b2520
  have b2522 : edgeBlock 12 63799 0 0 := by decide +kernel
  have b2523 : edgeBlock 11 264283 2 0 := by decide +kernel
  have b2524 : edgeBlock 11 264283 2 4 := by decide +kernel
  have b2525 : edgeBlock 11 264283 3 0 := joinBlocks b2523 b2524
  have b2526 : edgeBlock 11 264283 3 8 := by decide +kernel
  have b2527 : edgeBlock 11 264283 4 0 := joinBlocks b2525 b2526
  exact ⟨b2514, b2521, b2522, b2527⟩

set_option maxHeartbeats 0 in
private theorem grp158 : edgeBlock 12 63799 1 0 ∧ edgeBlock 12 63799 1 2 := by
  have b2528 : edgeBlock 11 264283 4 16 := by decide +kernel
  have b2529 : edgeBlock 11 264283 5 0 := joinBlocks grp157.2.2.2 b2528
  have b2530 : edgeBlock 11 264283 5 32 := by decide +kernel
  have b2531 : edgeBlock 11 264283 6 0 := joinBlocks b2529 b2530
  have b2532 : edgeBlock 11 264283 6 64 := by decide +kernel
  have b2533 : edgeBlock 11 264283 7 0 := joinBlocks b2531 b2532
  have b2534 : edgeBlock 11 264283 7 128 := by decide +kernel
  have b2535 : edgeBlock 11 264283 8 0 := joinBlocks b2533 b2534
  have b2536 : edgeBlock 11 264283 8 256 := by decide +kernel
  have b2537 : edgeBlock 11 264283 9 0 := joinBlocks b2535 b2536
  have b2538 : edgeBlock 11 264283 9 512 := by decide +kernel
  have b2539 : edgeBlock 11 264283 10 0 := joinBlocks b2537 b2538
  have b2540 : passed 12 264283 := fromEdges (by decide +kernel) b2539
  have b2541 : edgeBlock 12 63799 0 1 := fromChild (p := 264283) (by decide +kernel) b2540
  have b2542 : edgeBlock 12 63799 1 0 := joinBlocks grp157.2.2.1 b2541
  have b2543 : edgeBlock 12 63799 1 2 := by decide +kernel
  exact ⟨b2542, b2543⟩

set_option maxHeartbeats 0 in
private theorem grp159 : edgeBlock 12 63799 9 0 ∧ edgeBlock 12 63799 9 512 := by
  have b2544 : edgeBlock 12 63799 2 0 := joinBlocks grp158.1 grp158.2
  have b2545 : edgeBlock 12 63799 2 4 := by decide +kernel
  have b2546 : edgeBlock 12 63799 3 0 := joinBlocks b2544 b2545
  have b2547 : edgeBlock 12 63799 3 8 := by decide +kernel
  have b2548 : edgeBlock 12 63799 4 0 := joinBlocks b2546 b2547
  have b2549 : edgeBlock 12 63799 4 16 := by decide +kernel
  have b2550 : edgeBlock 12 63799 5 0 := joinBlocks b2548 b2549
  have b2551 : edgeBlock 12 63799 5 32 := by decide +kernel
  have b2552 : edgeBlock 12 63799 6 0 := joinBlocks b2550 b2551
  have b2553 : edgeBlock 12 63799 6 64 := by decide +kernel
  have b2554 : edgeBlock 12 63799 7 0 := joinBlocks b2552 b2553
  have b2555 : edgeBlock 12 63799 7 128 := by decide +kernel
  have b2556 : edgeBlock 12 63799 8 0 := joinBlocks b2554 b2555
  have b2557 : edgeBlock 12 63799 8 256 := by decide +kernel
  have b2558 : edgeBlock 12 63799 9 0 := joinBlocks b2556 b2557
  have b2559 : edgeBlock 12 63799 9 512 := by decide +kernel
  exact ⟨b2558, b2559⟩

set_option maxHeartbeats 0 in
private theorem grp160 : edgeBlock 13 2423 6 0 ∧ edgeBlock 13 2423 6 64 := by
  have b2560 : edgeBlock 12 63799 10 0 := joinBlocks grp159.1 grp159.2
  have b2561 : edgeBlock 12 63799 10 1024 := by decide +kernel
  have b2562 : edgeBlock 12 63799 11 0 := joinBlocks b2560 b2561
  have b2563 : passed 13 63799 := fromEdges (by decide +kernel) b2562
  have b2564 : edgeBlock 13 2423 0 10 := fromChild (p := 63799) (by decide +kernel) b2563
  have b2565 : edgeBlock 13 2423 0 11 := by decide +kernel
  have b2566 : edgeBlock 13 2423 1 10 := joinBlocks b2564 b2565
  have b2567 : edgeBlock 13 2423 2 8 := joinBlocks grp157.2.1 b2566
  have b2568 : edgeBlock 13 2423 2 12 := by decide +kernel
  have b2569 : edgeBlock 13 2423 3 8 := joinBlocks b2567 b2568
  have b2570 : edgeBlock 13 2423 4 0 := joinBlocks grp157.1 b2569
  have b2571 : edgeBlock 13 2423 4 16 := by decide +kernel
  have b2572 : edgeBlock 13 2423 5 0 := joinBlocks b2570 b2571
  have b2573 : edgeBlock 13 2423 5 32 := by decide +kernel
  have b2574 : edgeBlock 13 2423 6 0 := joinBlocks b2572 b2573
  have b2575 : edgeBlock 13 2423 6 64 := by decide +kernel
  exact ⟨b2574, b2575⟩

set_option maxHeartbeats 0 in
private theorem grp161 : edgeBlock 14 347 1 2 := by
  have b2576 : edgeBlock 13 2423 7 0 := joinBlocks grp160.1 grp160.2
  have b2577 : edgeBlock 13 2423 7 128 := by decide +kernel
  have b2578 : edgeBlock 13 2423 8 0 := joinBlocks b2576 b2577
  have b2579 : edgeBlock 13 2423 8 256 := by decide +kernel
  have b2580 : edgeBlock 13 2423 9 0 := joinBlocks b2578 b2579
  have b2581 : edgeBlock 13 2423 9 512 := by decide +kernel
  have b2582 : edgeBlock 13 2423 10 0 := joinBlocks b2580 b2581
  have b2583 : edgeBlock 13 2423 10 1024 := by decide +kernel
  have b2584 : edgeBlock 13 2423 11 0 := joinBlocks b2582 b2583
  have b2585 : edgeBlock 13 2423 11 2048 := by decide +kernel
  have b2586 : edgeBlock 13 2423 12 0 := joinBlocks b2584 b2585
  have b2587 : edgeBlock 13 2423 12 4096 := by decide +kernel
  have b2588 : edgeBlock 13 2423 13 0 := joinBlocks b2586 b2587
  have b2589 : passed 14 2423 := fromEdges (by decide +kernel) b2588
  have b2590 : edgeBlock 14 347 0 3 := fromChild (p := 2423) (by decide +kernel) b2589
  have b2591 : edgeBlock 14 347 1 2 := joinBlocks grp152.2.1 b2590
  exact b2591

set_option maxHeartbeats 0 in
private theorem grp162 : edgeBlock 14 347 2 0 ∧ edgeBlock 14 347 1 4 ∧ edgeBlock 14 347 0 6 ∧ edgeBlock 13 4211 1 0 ∧ edgeBlock 13 4211 0 2 ∧ edgeBlock 12 36653 10 0 := by
  have b2592 : edgeBlock 14 347 2 0 := joinBlocks grp152.1 grp161
  have b2593 : edgeBlock 14 347 1 4 := by decide +kernel
  have b2594 : edgeBlock 14 347 0 6 := by decide +kernel
  have b2595 : edgeBlock 13 4211 1 0 := by decide +kernel
  have b2596 : edgeBlock 13 4211 0 2 := by decide +kernel
  have b2597 : edgeBlock 12 36653 5 0 := by decide +kernel
  have b2598 : edgeBlock 12 36653 5 32 := by decide +kernel
  have b2599 : edgeBlock 12 36653 6 0 := joinBlocks b2597 b2598
  have b2600 : edgeBlock 12 36653 6 64 := by decide +kernel
  have b2601 : edgeBlock 12 36653 7 0 := joinBlocks b2599 b2600
  have b2602 : edgeBlock 12 36653 7 128 := by decide +kernel
  have b2603 : edgeBlock 12 36653 8 0 := joinBlocks b2601 b2602
  have b2604 : edgeBlock 12 36653 8 256 := by decide +kernel
  have b2605 : edgeBlock 12 36653 9 0 := joinBlocks b2603 b2604
  have b2606 : edgeBlock 12 36653 9 512 := by decide +kernel
  have b2607 : edgeBlock 12 36653 10 0 := joinBlocks b2605 b2606
  exact ⟨b2592, b2593, b2594, b2595, b2596, b2607⟩

set_option maxHeartbeats 0 in
private theorem grp163 : edgeBlock 13 4211 7 0 := by
  have b2608 : edgeBlock 12 36653 10 1024 := by decide +kernel
  have b2609 : edgeBlock 12 36653 11 0 := joinBlocks grp162.2.2.2.2.2 b2608
  have b2610 : passed 13 36653 := fromEdges (by decide +kernel) b2609
  have b2611 : edgeBlock 13 4211 0 3 := fromChild (p := 36653) (by decide +kernel) b2610
  have b2612 : edgeBlock 13 4211 1 2 := joinBlocks grp162.2.2.2.2.1 b2611
  have b2613 : edgeBlock 13 4211 2 0 := joinBlocks grp162.2.2.2.1 b2612
  have b2614 : edgeBlock 13 4211 2 4 := by decide +kernel
  have b2615 : edgeBlock 13 4211 3 0 := joinBlocks b2613 b2614
  have b2616 : edgeBlock 13 4211 3 8 := by decide +kernel
  have b2617 : edgeBlock 13 4211 4 0 := joinBlocks b2615 b2616
  have b2618 : edgeBlock 13 4211 4 16 := by decide +kernel
  have b2619 : edgeBlock 13 4211 5 0 := joinBlocks b2617 b2618
  have b2620 : edgeBlock 13 4211 5 32 := by decide +kernel
  have b2621 : edgeBlock 13 4211 6 0 := joinBlocks b2619 b2620
  have b2622 : edgeBlock 13 4211 6 64 := by decide +kernel
  have b2623 : edgeBlock 13 4211 7 0 := joinBlocks b2621 b2622
  exact b2623

set_option maxHeartbeats 0 in
private theorem grp164 : edgeBlock 14 347 3 0 ∧ edgeBlock 14 347 0 8 := by
  have b2624 : edgeBlock 13 4211 7 128 := by decide +kernel
  have b2625 : edgeBlock 13 4211 8 0 := joinBlocks grp163 b2624
  have b2626 : edgeBlock 13 4211 8 256 := by decide +kernel
  have b2627 : edgeBlock 13 4211 9 0 := joinBlocks b2625 b2626
  have b2628 : edgeBlock 13 4211 9 512 := by decide +kernel
  have b2629 : edgeBlock 13 4211 10 0 := joinBlocks b2627 b2628
  have b2630 : edgeBlock 13 4211 10 1024 := by decide +kernel
  have b2631 : edgeBlock 13 4211 11 0 := joinBlocks b2629 b2630
  have b2632 : edgeBlock 13 4211 11 2048 := by decide +kernel
  have b2633 : edgeBlock 13 4211 12 0 := joinBlocks b2631 b2632
  have b2634 : passed 14 4211 := fromEdges (by decide +kernel) b2633
  have b2635 : edgeBlock 14 347 0 7 := fromChild (p := 4211) (by decide +kernel) b2634
  have b2636 : edgeBlock 14 347 1 6 := joinBlocks grp162.2.2.1 b2635
  have b2637 : edgeBlock 14 347 2 4 := joinBlocks grp162.2.1 b2636
  have b2638 : edgeBlock 14 347 3 0 := joinBlocks grp162.1 b2637
  have b2639 : edgeBlock 14 347 0 8 := by decide +kernel
  exact ⟨b2638, b2639⟩

set_option maxHeartbeats 0 in
private theorem grp165 : edgeBlock 14 347 3 8 := by
  have b2640 : edgeBlock 13 5791 8 0 := by decide +kernel
  have b2641 : edgeBlock 13 5791 8 256 := by decide +kernel
  have b2642 : edgeBlock 13 5791 9 0 := joinBlocks b2640 b2641
  have b2643 : edgeBlock 13 5791 9 512 := by decide +kernel
  have b2644 : edgeBlock 13 5791 10 0 := joinBlocks b2642 b2643
  have b2645 : edgeBlock 13 5791 10 1024 := by decide +kernel
  have b2646 : edgeBlock 13 5791 11 0 := joinBlocks b2644 b2645
  have b2647 : edgeBlock 13 5791 11 2048 := by decide +kernel
  have b2648 : edgeBlock 13 5791 12 0 := joinBlocks b2646 b2647
  have b2649 : passed 14 5791 := fromEdges (by decide +kernel) b2648
  have b2650 : edgeBlock 14 347 0 9 := fromChild (p := 5791) (by decide +kernel) b2649
  have b2651 : edgeBlock 14 347 1 8 := joinBlocks grp164.2 b2650
  have b2652 : edgeBlock 14 347 1 10 := by decide +kernel
  have b2653 : edgeBlock 14 347 2 8 := joinBlocks b2651 b2652
  have b2654 : edgeBlock 14 347 2 12 := by decide +kernel
  have b2655 : edgeBlock 14 347 3 8 := joinBlocks b2653 b2654
  exact b2655

set_option maxHeartbeats 0 in
private theorem grp166 : edgeBlock 14 347 4 0 ∧ edgeBlock 14 347 2 16 := by
  have b2656 : edgeBlock 14 347 4 0 := joinBlocks grp164.1 grp165
  have b2657 : edgeBlock 14 347 1 16 := by decide +kernel
  have b2658 : edgeBlock 13 12923 7 0 := by decide +kernel
  have b2659 : edgeBlock 13 12923 7 128 := by decide +kernel
  have b2660 : edgeBlock 13 12923 8 0 := joinBlocks b2658 b2659
  have b2661 : edgeBlock 13 12923 8 256 := by decide +kernel
  have b2662 : edgeBlock 13 12923 9 0 := joinBlocks b2660 b2661
  have b2663 : edgeBlock 13 12923 9 512 := by decide +kernel
  have b2664 : edgeBlock 13 12923 10 0 := joinBlocks b2662 b2663
  have b2665 : edgeBlock 13 12923 10 1024 := by decide +kernel
  have b2666 : edgeBlock 13 12923 11 0 := joinBlocks b2664 b2665
  have b2667 : passed 14 12923 := fromEdges (by decide +kernel) b2666
  have b2668 : edgeBlock 14 347 0 18 := fromChild (p := 12923) (by decide +kernel) b2667
  have b2669 : edgeBlock 14 347 0 19 := by decide +kernel
  have b2670 : edgeBlock 14 347 1 18 := joinBlocks b2668 b2669
  have b2671 : edgeBlock 14 347 2 16 := joinBlocks b2657 b2670
  exact ⟨b2656, b2671⟩

set_option maxHeartbeats 0 in
private theorem grp167 : edgeBlock 14 347 6 0 ∧ edgeBlock 14 347 4 64 := by
  have b2672 : edgeBlock 14 347 2 20 := by decide +kernel
  have b2673 : edgeBlock 14 347 3 16 := joinBlocks grp166.2 b2672
  have b2674 : edgeBlock 14 347 3 24 := by decide +kernel
  have b2675 : edgeBlock 14 347 4 16 := joinBlocks b2673 b2674
  have b2676 : edgeBlock 14 347 5 0 := joinBlocks grp166.1 b2675
  have b2677 : edgeBlock 14 347 2 32 := by decide +kernel
  have b2678 : edgeBlock 14 347 1 36 := by decide +kernel
  have b2679 : edgeBlock 14 347 1 38 := by decide +kernel
  have b2680 : edgeBlock 14 347 2 36 := joinBlocks b2678 b2679
  have b2681 : edgeBlock 14 347 3 32 := joinBlocks b2677 b2680
  have b2682 : edgeBlock 14 347 3 40 := by decide +kernel
  have b2683 : edgeBlock 14 347 4 32 := joinBlocks b2681 b2682
  have b2684 : edgeBlock 14 347 4 48 := by decide +kernel
  have b2685 : edgeBlock 14 347 5 32 := joinBlocks b2683 b2684
  have b2686 : edgeBlock 14 347 6 0 := joinBlocks b2676 b2685
  have b2687 : edgeBlock 14 347 4 64 := by decide +kernel
  exact ⟨b2686, b2687⟩

set_option maxHeartbeats 0 in
private theorem grp168 : edgeBlock 14 347 12 0 ∧ edgeBlock 14 347 12 4096 := by
  have b2688 : edgeBlock 14 347 4 80 := by decide +kernel
  have b2689 : edgeBlock 14 347 5 64 := joinBlocks grp167.2 b2688
  have b2690 : edgeBlock 14 347 5 96 := by decide +kernel
  have b2691 : edgeBlock 14 347 6 64 := joinBlocks b2689 b2690
  have b2692 : edgeBlock 14 347 7 0 := joinBlocks grp167.1 b2691
  have b2693 : edgeBlock 14 347 7 128 := by decide +kernel
  have b2694 : edgeBlock 14 347 8 0 := joinBlocks b2692 b2693
  have b2695 : edgeBlock 14 347 8 256 := by decide +kernel
  have b2696 : edgeBlock 14 347 9 0 := joinBlocks b2694 b2695
  have b2697 : edgeBlock 14 347 9 512 := by decide +kernel
  have b2698 : edgeBlock 14 347 10 0 := joinBlocks b2696 b2697
  have b2699 : edgeBlock 14 347 10 1024 := by decide +kernel
  have b2700 : edgeBlock 14 347 11 0 := joinBlocks b2698 b2699
  have b2701 : edgeBlock 14 347 11 2048 := by decide +kernel
  have b2702 : edgeBlock 14 347 12 0 := joinBlocks b2700 b2701
  have b2703 : edgeBlock 14 347 12 4096 := by decide +kernel
  exact ⟨b2702, b2703⟩

set_option maxHeartbeats 0 in
private theorem grp169 : edgeBlock 15 19 1 8 ∧ edgeBlock 13 3217 9 0 ∧ edgeBlock 13 3217 9 512 := by
  have b2704 : edgeBlock 14 347 13 0 := joinBlocks grp168.1 grp168.2
  have b2705 : edgeBlock 14 347 13 8192 := by decide +kernel
  have b2706 : edgeBlock 14 347 14 0 := joinBlocks b2704 b2705
  have b2707 : passed 15 347 := fromEdges (by decide +kernel) b2706
  have b2708 : edgeBlock 15 19 0 9 := fromChild (p := 347) (by decide +kernel) b2707
  have b2709 : edgeBlock 15 19 1 8 := joinBlocks grp141.2.1 b2708
  have b2710 : edgeBlock 13 3217 5 0 := by decide +kernel
  have b2711 : edgeBlock 13 3217 5 32 := by decide +kernel
  have b2712 : edgeBlock 13 3217 6 0 := joinBlocks b2710 b2711
  have b2713 : edgeBlock 13 3217 6 64 := by decide +kernel
  have b2714 : edgeBlock 13 3217 7 0 := joinBlocks b2712 b2713
  have b2715 : edgeBlock 13 3217 7 128 := by decide +kernel
  have b2716 : edgeBlock 13 3217 8 0 := joinBlocks b2714 b2715
  have b2717 : edgeBlock 13 3217 8 256 := by decide +kernel
  have b2718 : edgeBlock 13 3217 9 0 := joinBlocks b2716 b2717
  have b2719 : edgeBlock 13 3217 9 512 := by decide +kernel
  exact ⟨b2709, b2718, b2719⟩

set_option maxHeartbeats 0 in
private theorem grp170 : edgeBlock 14 439 2 0 ∧ edgeBlock 13 6733 11 0 := by
  have b2720 : edgeBlock 13 3217 10 0 := joinBlocks grp169.2.1 grp169.2.2
  have b2721 : edgeBlock 13 3217 10 1024 := by decide +kernel
  have b2722 : edgeBlock 13 3217 11 0 := joinBlocks b2720 b2721
  have b2723 : edgeBlock 13 3217 11 2048 := by decide +kernel
  have b2724 : edgeBlock 13 3217 12 0 := joinBlocks b2722 b2723
  have b2725 : edgeBlock 13 3217 12 4096 := by decide +kernel
  have b2726 : edgeBlock 13 3217 13 0 := joinBlocks b2724 b2725
  have b2727 : passed 14 3217 := fromEdges (by decide +kernel) b2726
  have b2728 : edgeBlock 14 439 0 0 := fromChild (p := 3217) (by decide +kernel) b2727
  have b2729 : edgeBlock 14 439 0 1 := by decide +kernel
  have b2730 : edgeBlock 14 439 1 0 := joinBlocks b2728 b2729
  have b2731 : edgeBlock 14 439 1 2 := by decide +kernel
  have b2732 : edgeBlock 14 439 2 0 := joinBlocks b2730 b2731
  have b2733 : edgeBlock 13 6733 10 0 := by decide +kernel
  have b2734 : edgeBlock 13 6733 10 1024 := by decide +kernel
  have b2735 : edgeBlock 13 6733 11 0 := joinBlocks b2733 b2734
  exact ⟨b2732, b2735⟩

set_option maxHeartbeats 0 in
private theorem grp171 : edgeBlock 14 439 5 0 ∧ edgeBlock 14 439 5 32 := by
  have b2736 : edgeBlock 13 6733 11 2048 := by decide +kernel
  have b2737 : edgeBlock 13 6733 12 0 := joinBlocks grp170.2 b2736
  have b2738 : passed 14 6733 := fromEdges (by decide +kernel) b2737
  have b2739 : edgeBlock 14 439 0 4 := fromChild (p := 6733) (by decide +kernel) b2738
  have b2740 : edgeBlock 14 439 0 5 := by decide +kernel
  have b2741 : edgeBlock 14 439 1 4 := joinBlocks b2739 b2740
  have b2742 : edgeBlock 14 439 1 6 := by decide +kernel
  have b2743 : edgeBlock 14 439 2 4 := joinBlocks b2741 b2742
  have b2744 : edgeBlock 14 439 3 0 := joinBlocks grp170.1 b2743
  have b2745 : edgeBlock 14 439 3 8 := by decide +kernel
  have b2746 : edgeBlock 14 439 4 0 := joinBlocks b2744 b2745
  have b2747 : edgeBlock 14 439 4 16 := by decide +kernel
  have b2748 : edgeBlock 14 439 5 0 := joinBlocks b2746 b2747
  have b2749 : edgeBlock 14 439 4 32 := by decide +kernel
  have b2750 : edgeBlock 14 439 4 48 := by decide +kernel
  have b2751 : edgeBlock 14 439 5 32 := joinBlocks b2749 b2750
  exact ⟨b2748, b2751⟩

set_option maxHeartbeats 0 in
private theorem grp172 : edgeBlock 14 439 12 0 ∧ edgeBlock 14 439 12 4096 := by
  have b2752 : edgeBlock 14 439 6 0 := joinBlocks grp171.1 grp171.2
  have b2753 : edgeBlock 14 439 5 64 := by decide +kernel
  have b2754 : edgeBlock 14 439 5 96 := by decide +kernel
  have b2755 : edgeBlock 14 439 6 64 := joinBlocks b2753 b2754
  have b2756 : edgeBlock 14 439 7 0 := joinBlocks b2752 b2755
  have b2757 : edgeBlock 14 439 7 128 := by decide +kernel
  have b2758 : edgeBlock 14 439 8 0 := joinBlocks b2756 b2757
  have b2759 : edgeBlock 14 439 8 256 := by decide +kernel
  have b2760 : edgeBlock 14 439 9 0 := joinBlocks b2758 b2759
  have b2761 : edgeBlock 14 439 9 512 := by decide +kernel
  have b2762 : edgeBlock 14 439 10 0 := joinBlocks b2760 b2761
  have b2763 : edgeBlock 14 439 10 1024 := by decide +kernel
  have b2764 : edgeBlock 14 439 11 0 := joinBlocks b2762 b2763
  have b2765 : edgeBlock 14 439 11 2048 := by decide +kernel
  have b2766 : edgeBlock 14 439 12 0 := joinBlocks b2764 b2765
  have b2767 : edgeBlock 14 439 12 4096 := by decide +kernel
  exact ⟨b2766, b2767⟩

set_option maxHeartbeats 0 in
private theorem grp173 : edgeBlock 15 19 2 8 ∧ edgeBlock 15 19 1 12 ∧ edgeBlock 15 19 0 14 ∧ edgeBlock 12 9187 5 0 ∧ edgeBlock 12 9187 5 32 := by
  have b2768 : edgeBlock 14 439 13 0 := joinBlocks grp172.1 grp172.2
  have b2769 : edgeBlock 14 439 13 8192 := by decide +kernel
  have b2770 : edgeBlock 14 439 14 0 := joinBlocks b2768 b2769
  have b2771 : passed 15 439 := fromEdges (by decide +kernel) b2770
  have b2772 : edgeBlock 15 19 0 10 := fromChild (p := 439) (by decide +kernel) b2771
  have b2773 : edgeBlock 15 19 0 11 := by decide +kernel
  have b2774 : edgeBlock 15 19 1 10 := joinBlocks b2772 b2773
  have b2775 : edgeBlock 15 19 2 8 := joinBlocks grp169.1 b2774
  have b2776 : edgeBlock 15 19 1 12 := by decide +kernel
  have b2777 : edgeBlock 15 19 0 14 := by decide +kernel
  have b2778 : edgeBlock 12 9187 4 0 := by decide +kernel
  have b2779 : edgeBlock 12 9187 3 16 := by decide +kernel
  have b2780 : edgeBlock 12 9187 3 24 := by decide +kernel
  have b2781 : edgeBlock 12 9187 4 16 := joinBlocks b2779 b2780
  have b2782 : edgeBlock 12 9187 5 0 := joinBlocks b2778 b2781
  have b2783 : edgeBlock 12 9187 5 32 := by decide +kernel
  exact ⟨b2775, b2776, b2777, b2782, b2783⟩

set_option maxHeartbeats 0 in
private theorem grp174 : passed 13 9187 := by
  have b2784 : edgeBlock 12 9187 6 0 := joinBlocks grp173.2.2.2.1 grp173.2.2.2.2
  have b2785 : edgeBlock 12 9187 6 64 := by decide +kernel
  have b2786 : edgeBlock 12 9187 7 0 := joinBlocks b2784 b2785
  have b2787 : edgeBlock 12 9187 7 128 := by decide +kernel
  have b2788 : edgeBlock 12 9187 8 0 := joinBlocks b2786 b2787
  have b2789 : edgeBlock 12 9187 8 256 := by decide +kernel
  have b2790 : edgeBlock 12 9187 9 0 := joinBlocks b2788 b2789
  have b2791 : edgeBlock 12 9187 9 512 := by decide +kernel
  have b2792 : edgeBlock 12 9187 10 0 := joinBlocks b2790 b2791
  have b2793 : edgeBlock 12 9187 10 1024 := by decide +kernel
  have b2794 : edgeBlock 12 9187 11 0 := joinBlocks b2792 b2793
  have b2795 : edgeBlock 12 9187 11 2048 := by decide +kernel
  have b2796 : edgeBlock 12 9187 12 0 := joinBlocks b2794 b2795
  have b2797 : edgeBlock 12 9187 12 4096 := by decide +kernel
  have b2798 : edgeBlock 12 9187 13 0 := joinBlocks b2796 b2797
  have b2799 : passed 13 9187 := fromEdges (by decide +kernel) b2798
  exact b2799

set_option maxHeartbeats 0 in
private theorem grp175 : edgeBlock 13 2557 5 0 ∧ edgeBlock 13 2557 5 32 := by
  have b2800 : edgeBlock 13 2557 0 0 := fromChild (p := 9187) (by decide +kernel) grp174
  have b2801 : edgeBlock 13 2557 0 1 := by decide +kernel
  have b2802 : edgeBlock 13 2557 1 0 := joinBlocks b2800 b2801
  have b2803 : edgeBlock 13 2557 1 2 := by decide +kernel
  have b2804 : edgeBlock 13 2557 2 0 := joinBlocks b2802 b2803
  have b2805 : edgeBlock 13 2557 2 4 := by decide +kernel
  have b2806 : edgeBlock 13 2557 3 0 := joinBlocks b2804 b2805
  have b2807 : edgeBlock 13 2557 3 8 := by decide +kernel
  have b2808 : edgeBlock 13 2557 4 0 := joinBlocks b2806 b2807
  have b2809 : edgeBlock 13 2557 2 16 := by decide +kernel
  have b2810 : edgeBlock 13 2557 2 20 := by decide +kernel
  have b2811 : edgeBlock 13 2557 3 16 := joinBlocks b2809 b2810
  have b2812 : edgeBlock 13 2557 3 24 := by decide +kernel
  have b2813 : edgeBlock 13 2557 4 16 := joinBlocks b2811 b2812
  have b2814 : edgeBlock 13 2557 5 0 := joinBlocks b2808 b2813
  have b2815 : edgeBlock 13 2557 5 32 := by decide +kernel
  exact ⟨b2814, b2815⟩

set_option maxHeartbeats 0 in
private theorem grp176 : passed 14 2557 := by
  have b2816 : edgeBlock 13 2557 6 0 := joinBlocks grp175.1 grp175.2
  have b2817 : edgeBlock 13 2557 6 64 := by decide +kernel
  have b2818 : edgeBlock 13 2557 7 0 := joinBlocks b2816 b2817
  have b2819 : edgeBlock 13 2557 7 128 := by decide +kernel
  have b2820 : edgeBlock 13 2557 8 0 := joinBlocks b2818 b2819
  have b2821 : edgeBlock 13 2557 8 256 := by decide +kernel
  have b2822 : edgeBlock 13 2557 9 0 := joinBlocks b2820 b2821
  have b2823 : edgeBlock 13 2557 9 512 := by decide +kernel
  have b2824 : edgeBlock 13 2557 10 0 := joinBlocks b2822 b2823
  have b2825 : edgeBlock 13 2557 10 1024 := by decide +kernel
  have b2826 : edgeBlock 13 2557 11 0 := joinBlocks b2824 b2825
  have b2827 : edgeBlock 13 2557 11 2048 := by decide +kernel
  have b2828 : edgeBlock 13 2557 12 0 := joinBlocks b2826 b2827
  have b2829 : edgeBlock 13 2557 12 4096 := by decide +kernel
  have b2830 : edgeBlock 13 2557 13 0 := joinBlocks b2828 b2829
  have b2831 : passed 14 2557 := fromEdges (by decide +kernel) b2830
  exact b2831

set_option maxHeartbeats 0 in
private theorem grp177 : edgeBlock 14 613 1 0 ∧ edgeBlock 14 613 0 2 ∧ edgeBlock 13 7499 7 0 ∧ edgeBlock 13 7499 7 128 := by
  have b2832 : edgeBlock 14 613 0 0 := fromChild (p := 2557) (by decide +kernel) grp176
  have b2833 : edgeBlock 14 613 0 1 := by decide +kernel
  have b2834 : edgeBlock 14 613 1 0 := joinBlocks b2832 b2833
  have b2835 : edgeBlock 14 613 0 2 := by decide +kernel
  have b2836 : edgeBlock 13 7499 2 0 := by decide +kernel
  have b2837 : edgeBlock 13 7499 2 4 := by decide +kernel
  have b2838 : edgeBlock 13 7499 3 0 := joinBlocks b2836 b2837
  have b2839 : edgeBlock 13 7499 3 8 := by decide +kernel
  have b2840 : edgeBlock 13 7499 4 0 := joinBlocks b2838 b2839
  have b2841 : edgeBlock 13 7499 4 16 := by decide +kernel
  have b2842 : edgeBlock 13 7499 5 0 := joinBlocks b2840 b2841
  have b2843 : edgeBlock 13 7499 5 32 := by decide +kernel
  have b2844 : edgeBlock 13 7499 6 0 := joinBlocks b2842 b2843
  have b2845 : edgeBlock 13 7499 6 64 := by decide +kernel
  have b2846 : edgeBlock 13 7499 7 0 := joinBlocks b2844 b2845
  have b2847 : edgeBlock 13 7499 7 128 := by decide +kernel
  exact ⟨b2834, b2835, b2846, b2847⟩

set_option maxHeartbeats 0 in
private theorem grp178 : edgeBlock 14 613 3 0 ∧ edgeBlock 14 613 3 8 := by
  have b2848 : edgeBlock 13 7499 8 0 := joinBlocks grp177.2.2.1 grp177.2.2.2
  have b2849 : edgeBlock 13 7499 8 256 := by decide +kernel
  have b2850 : edgeBlock 13 7499 9 0 := joinBlocks b2848 b2849
  have b2851 : edgeBlock 13 7499 9 512 := by decide +kernel
  have b2852 : edgeBlock 13 7499 10 0 := joinBlocks b2850 b2851
  have b2853 : edgeBlock 13 7499 10 1024 := by decide +kernel
  have b2854 : edgeBlock 13 7499 11 0 := joinBlocks b2852 b2853
  have b2855 : edgeBlock 13 7499 11 2048 := by decide +kernel
  have b2856 : edgeBlock 13 7499 12 0 := joinBlocks b2854 b2855
  have b2857 : passed 14 7499 := fromEdges (by decide +kernel) b2856
  have b2858 : edgeBlock 14 613 0 3 := fromChild (p := 7499) (by decide +kernel) b2857
  have b2859 : edgeBlock 14 613 1 2 := joinBlocks grp177.2.1 b2858
  have b2860 : edgeBlock 14 613 2 0 := joinBlocks grp177.1 b2859
  have b2861 : edgeBlock 14 613 2 4 := by decide +kernel
  have b2862 : edgeBlock 14 613 3 0 := joinBlocks b2860 b2861
  have b2863 : edgeBlock 14 613 3 8 := by decide +kernel
  exact ⟨b2862, b2863⟩

set_option maxHeartbeats 0 in
private theorem grp179 : edgeBlock 14 613 6 0 ∧ edgeBlock 14 613 6 64 := by
  have b2864 : edgeBlock 14 613 4 0 := joinBlocks grp178.1 grp178.2
  have b2865 : edgeBlock 14 613 2 16 := by decide +kernel
  have b2866 : edgeBlock 14 613 2 20 := by decide +kernel
  have b2867 : edgeBlock 14 613 3 16 := joinBlocks b2865 b2866
  have b2868 : edgeBlock 14 613 0 24 := by decide +kernel
  have b2869 : edgeBlock 14 613 0 25 := by decide +kernel
  have b2870 : edgeBlock 14 613 1 24 := joinBlocks b2868 b2869
  have b2871 : edgeBlock 14 613 1 26 := by decide +kernel
  have b2872 : edgeBlock 14 613 2 24 := joinBlocks b2870 b2871
  have b2873 : edgeBlock 14 613 2 28 := by decide +kernel
  have b2874 : edgeBlock 14 613 3 24 := joinBlocks b2872 b2873
  have b2875 : edgeBlock 14 613 4 16 := joinBlocks b2867 b2874
  have b2876 : edgeBlock 14 613 5 0 := joinBlocks b2864 b2875
  have b2877 : edgeBlock 14 613 5 32 := by decide +kernel
  have b2878 : edgeBlock 14 613 6 0 := joinBlocks b2876 b2877
  have b2879 : edgeBlock 14 613 6 64 := by decide +kernel
  exact ⟨b2878, b2879⟩

set_option maxHeartbeats 0 in
private theorem grp180 : edgeBlock 15 19 1 14 := by
  have b2880 : edgeBlock 14 613 7 0 := joinBlocks grp179.1 grp179.2
  have b2881 : edgeBlock 14 613 7 128 := by decide +kernel
  have b2882 : edgeBlock 14 613 8 0 := joinBlocks b2880 b2881
  have b2883 : edgeBlock 14 613 8 256 := by decide +kernel
  have b2884 : edgeBlock 14 613 9 0 := joinBlocks b2882 b2883
  have b2885 : edgeBlock 14 613 9 512 := by decide +kernel
  have b2886 : edgeBlock 14 613 10 0 := joinBlocks b2884 b2885
  have b2887 : edgeBlock 14 613 10 1024 := by decide +kernel
  have b2888 : edgeBlock 14 613 11 0 := joinBlocks b2886 b2887
  have b2889 : edgeBlock 14 613 11 2048 := by decide +kernel
  have b2890 : edgeBlock 14 613 12 0 := joinBlocks b2888 b2889
  have b2891 : edgeBlock 14 613 12 4096 := by decide +kernel
  have b2892 : edgeBlock 14 613 13 0 := joinBlocks b2890 b2891
  have b2893 : passed 15 613 := fromEdges (by decide +kernel) b2892
  have b2894 : edgeBlock 15 19 0 15 := fromChild (p := 613) (by decide +kernel) b2893
  have b2895 : edgeBlock 15 19 1 14 := joinBlocks grp173.2.2.1 b2894
  exact b2895

set_option maxHeartbeats 0 in
private theorem grp181 : edgeBlock 15 19 4 0 ∧ edgeBlock 13 4729 3 0 := by
  have b2896 : edgeBlock 15 19 2 12 := joinBlocks grp173.2.1 grp180
  have b2897 : edgeBlock 15 19 3 8 := joinBlocks grp173.1 b2896
  have b2898 : edgeBlock 15 19 4 0 := joinBlocks grp141.1 b2897
  have b2899 : edgeBlock 13 4729 0 0 := by decide +kernel
  have b2900 : edgeBlock 12 62081 9 0 := by decide +kernel
  have b2901 : edgeBlock 12 62081 9 512 := by decide +kernel
  have b2902 : edgeBlock 12 62081 10 0 := joinBlocks b2900 b2901
  have b2903 : edgeBlock 12 62081 10 1024 := by decide +kernel
  have b2904 : edgeBlock 12 62081 11 0 := joinBlocks b2902 b2903
  have b2905 : passed 13 62081 := fromEdges (by decide +kernel) b2904
  have b2906 : edgeBlock 13 4729 0 1 := fromChild (p := 62081) (by decide +kernel) b2905
  have b2907 : edgeBlock 13 4729 1 0 := joinBlocks b2899 b2906
  have b2908 : edgeBlock 13 4729 1 2 := by decide +kernel
  have b2909 : edgeBlock 13 4729 2 0 := joinBlocks b2907 b2908
  have b2910 : edgeBlock 13 4729 2 4 := by decide +kernel
  have b2911 : edgeBlock 13 4729 3 0 := joinBlocks b2909 b2910
  exact ⟨b2898, b2911⟩

set_option maxHeartbeats 0 in
private theorem grp182 : edgeBlock 13 4729 11 0 := by
  have b2912 : edgeBlock 13 4729 3 8 := by decide +kernel
  have b2913 : edgeBlock 13 4729 4 0 := joinBlocks grp181.2 b2912
  have b2914 : edgeBlock 13 4729 4 16 := by decide +kernel
  have b2915 : edgeBlock 13 4729 5 0 := joinBlocks b2913 b2914
  have b2916 : edgeBlock 13 4729 5 32 := by decide +kernel
  have b2917 : edgeBlock 13 4729 6 0 := joinBlocks b2915 b2916
  have b2918 : edgeBlock 13 4729 6 64 := by decide +kernel
  have b2919 : edgeBlock 13 4729 7 0 := joinBlocks b2917 b2918
  have b2920 : edgeBlock 13 4729 7 128 := by decide +kernel
  have b2921 : edgeBlock 13 4729 8 0 := joinBlocks b2919 b2920
  have b2922 : edgeBlock 13 4729 8 256 := by decide +kernel
  have b2923 : edgeBlock 13 4729 9 0 := joinBlocks b2921 b2922
  have b2924 : edgeBlock 13 4729 9 512 := by decide +kernel
  have b2925 : edgeBlock 13 4729 10 0 := joinBlocks b2923 b2924
  have b2926 : edgeBlock 13 4729 10 1024 := by decide +kernel
  have b2927 : edgeBlock 13 4729 11 0 := joinBlocks b2925 b2926
  exact b2927

set_option maxHeartbeats 0 in
private theorem grp183 : edgeBlock 14 1013 6 0 := by
  have b2928 : edgeBlock 13 4729 11 2048 := by decide +kernel
  have b2929 : edgeBlock 13 4729 12 0 := joinBlocks grp182 b2928
  have b2930 : passed 14 4729 := fromEdges (by decide +kernel) b2929
  have b2931 : edgeBlock 14 1013 0 0 := fromChild (p := 4729) (by decide +kernel) b2930
  have b2932 : edgeBlock 14 1013 0 1 := by decide +kernel
  have b2933 : edgeBlock 14 1013 1 0 := joinBlocks b2931 b2932
  have b2934 : edgeBlock 14 1013 1 2 := by decide +kernel
  have b2935 : edgeBlock 14 1013 2 0 := joinBlocks b2933 b2934
  have b2936 : edgeBlock 14 1013 2 4 := by decide +kernel
  have b2937 : edgeBlock 14 1013 3 0 := joinBlocks b2935 b2936
  have b2938 : edgeBlock 14 1013 3 8 := by decide +kernel
  have b2939 : edgeBlock 14 1013 4 0 := joinBlocks b2937 b2938
  have b2940 : edgeBlock 14 1013 4 16 := by decide +kernel
  have b2941 : edgeBlock 14 1013 5 0 := joinBlocks b2939 b2940
  have b2942 : edgeBlock 14 1013 5 32 := by decide +kernel
  have b2943 : edgeBlock 14 1013 6 0 := joinBlocks b2941 b2942
  exact b2943

set_option maxHeartbeats 0 in
private theorem grp184 : edgeBlock 15 19 0 16 := by
  have b2944 : edgeBlock 14 1013 6 64 := by decide +kernel
  have b2945 : edgeBlock 14 1013 7 0 := joinBlocks grp183 b2944
  have b2946 : edgeBlock 14 1013 7 128 := by decide +kernel
  have b2947 : edgeBlock 14 1013 8 0 := joinBlocks b2945 b2946
  have b2948 : edgeBlock 14 1013 8 256 := by decide +kernel
  have b2949 : edgeBlock 14 1013 9 0 := joinBlocks b2947 b2948
  have b2950 : edgeBlock 14 1013 9 512 := by decide +kernel
  have b2951 : edgeBlock 14 1013 10 0 := joinBlocks b2949 b2950
  have b2952 : edgeBlock 14 1013 10 1024 := by decide +kernel
  have b2953 : edgeBlock 14 1013 11 0 := joinBlocks b2951 b2952
  have b2954 : edgeBlock 14 1013 11 2048 := by decide +kernel
  have b2955 : edgeBlock 14 1013 12 0 := joinBlocks b2953 b2954
  have b2956 : edgeBlock 14 1013 12 4096 := by decide +kernel
  have b2957 : edgeBlock 14 1013 13 0 := joinBlocks b2955 b2956
  have b2958 : passed 15 1013 := fromEdges (by decide +kernel) b2957
  have b2959 : edgeBlock 15 19 0 16 := fromChild (p := 1013) (by decide +kernel) b2958
  exact b2959

set_option maxHeartbeats 0 in
private theorem grp185 : edgeBlock 15 19 1 16 ∧ edgeBlock 15 19 0 18 ∧ edgeBlock 14 563 0 0 ∧ edgeBlock 13 2671 1 0 ∧ edgeBlock 13 2671 0 2 ∧ edgeBlock 12 20903 10 0 ∧ edgeBlock 12 20903 10 1024 := by
  have b2960 : edgeBlock 15 19 0 17 := by decide +kernel
  have b2961 : edgeBlock 15 19 1 16 := joinBlocks grp184 b2960
  have b2962 : edgeBlock 15 19 0 18 := by decide +kernel
  have b2963 : edgeBlock 14 563 0 0 := by decide +kernel
  have b2964 : edgeBlock 13 2671 1 0 := by decide +kernel
  have b2965 : edgeBlock 13 2671 0 2 := by decide +kernel
  have b2966 : edgeBlock 12 20903 6 0 := by decide +kernel
  have b2967 : edgeBlock 12 20903 6 64 := by decide +kernel
  have b2968 : edgeBlock 12 20903 7 0 := joinBlocks b2966 b2967
  have b2969 : edgeBlock 12 20903 7 128 := by decide +kernel
  have b2970 : edgeBlock 12 20903 8 0 := joinBlocks b2968 b2969
  have b2971 : edgeBlock 12 20903 8 256 := by decide +kernel
  have b2972 : edgeBlock 12 20903 9 0 := joinBlocks b2970 b2971
  have b2973 : edgeBlock 12 20903 9 512 := by decide +kernel
  have b2974 : edgeBlock 12 20903 10 0 := joinBlocks b2972 b2973
  have b2975 : edgeBlock 12 20903 10 1024 := by decide +kernel
  exact ⟨b2961, b2962, b2963, b2964, b2965, b2974, b2975⟩

set_option maxHeartbeats 0 in
private theorem grp186 : edgeBlock 13 2671 6 0 ∧ edgeBlock 13 2671 6 64 := by
  have b2976 : edgeBlock 12 20903 11 0 := joinBlocks grp185.2.2.2.2.2.1 grp185.2.2.2.2.2.2
  have b2977 : edgeBlock 12 20903 11 2048 := by decide +kernel
  have b2978 : edgeBlock 12 20903 12 0 := joinBlocks b2976 b2977
  have b2979 : passed 13 20903 := fromEdges (by decide +kernel) b2978
  have b2980 : edgeBlock 13 2671 0 3 := fromChild (p := 20903) (by decide +kernel) b2979
  have b2981 : edgeBlock 13 2671 1 2 := joinBlocks grp185.2.2.2.2.1 b2980
  have b2982 : edgeBlock 13 2671 2 0 := joinBlocks grp185.2.2.2.1 b2981
  have b2983 : edgeBlock 13 2671 2 4 := by decide +kernel
  have b2984 : edgeBlock 13 2671 3 0 := joinBlocks b2982 b2983
  have b2985 : edgeBlock 13 2671 3 8 := by decide +kernel
  have b2986 : edgeBlock 13 2671 4 0 := joinBlocks b2984 b2985
  have b2987 : edgeBlock 13 2671 4 16 := by decide +kernel
  have b2988 : edgeBlock 13 2671 5 0 := joinBlocks b2986 b2987
  have b2989 : edgeBlock 13 2671 5 32 := by decide +kernel
  have b2990 : edgeBlock 13 2671 6 0 := joinBlocks b2988 b2989
  have b2991 : edgeBlock 13 2671 6 64 := by decide +kernel
  exact ⟨b2990, b2991⟩

set_option maxHeartbeats 0 in
private theorem grp187 : edgeBlock 14 563 1 0 := by
  have b2992 : edgeBlock 13 2671 7 0 := joinBlocks grp186.1 grp186.2
  have b2993 : edgeBlock 13 2671 7 128 := by decide +kernel
  have b2994 : edgeBlock 13 2671 8 0 := joinBlocks b2992 b2993
  have b2995 : edgeBlock 13 2671 8 256 := by decide +kernel
  have b2996 : edgeBlock 13 2671 9 0 := joinBlocks b2994 b2995
  have b2997 : edgeBlock 13 2671 9 512 := by decide +kernel
  have b2998 : edgeBlock 13 2671 10 0 := joinBlocks b2996 b2997
  have b2999 : edgeBlock 13 2671 10 1024 := by decide +kernel
  have b3000 : edgeBlock 13 2671 11 0 := joinBlocks b2998 b2999
  have b3001 : edgeBlock 13 2671 11 2048 := by decide +kernel
  have b3002 : edgeBlock 13 2671 12 0 := joinBlocks b3000 b3001
  have b3003 : edgeBlock 13 2671 12 4096 := by decide +kernel
  have b3004 : edgeBlock 13 2671 13 0 := joinBlocks b3002 b3003
  have b3005 : passed 14 2671 := fromEdges (by decide +kernel) b3004
  have b3006 : edgeBlock 14 563 0 1 := fromChild (p := 2671) (by decide +kernel) b3005
  have b3007 : edgeBlock 14 563 1 0 := joinBlocks grp185.2.2.1 b3006
  exact b3007

set_option maxHeartbeats 0 in
private theorem grp188 : edgeBlock 14 563 0 2 ∧ edgeBlock 13 4483 11 0 := by
  have b3008 : edgeBlock 14 563 0 2 := by decide +kernel
  have b3009 : edgeBlock 13 4483 4 0 := by decide +kernel
  have b3010 : edgeBlock 13 4483 4 16 := by decide +kernel
  have b3011 : edgeBlock 13 4483 5 0 := joinBlocks b3009 b3010
  have b3012 : edgeBlock 13 4483 5 32 := by decide +kernel
  have b3013 : edgeBlock 13 4483 6 0 := joinBlocks b3011 b3012
  have b3014 : edgeBlock 13 4483 6 64 := by decide +kernel
  have b3015 : edgeBlock 13 4483 7 0 := joinBlocks b3013 b3014
  have b3016 : edgeBlock 13 4483 7 128 := by decide +kernel
  have b3017 : edgeBlock 13 4483 8 0 := joinBlocks b3015 b3016
  have b3018 : edgeBlock 13 4483 8 256 := by decide +kernel
  have b3019 : edgeBlock 13 4483 9 0 := joinBlocks b3017 b3018
  have b3020 : edgeBlock 13 4483 9 512 := by decide +kernel
  have b3021 : edgeBlock 13 4483 10 0 := joinBlocks b3019 b3020
  have b3022 : edgeBlock 13 4483 10 1024 := by decide +kernel
  have b3023 : edgeBlock 13 4483 11 0 := joinBlocks b3021 b3022
  exact ⟨b3008, b3023⟩

set_option maxHeartbeats 0 in
private theorem grp189 : edgeBlock 14 563 2 0 ∧ edgeBlock 14 563 1 4 ∧ edgeBlock 11 222587 6 0 := by
  have b3024 : edgeBlock 13 4483 11 2048 := by decide +kernel
  have b3025 : edgeBlock 13 4483 12 0 := joinBlocks grp188.2 b3024
  have b3026 : passed 14 4483 := fromEdges (by decide +kernel) b3025
  have b3027 : edgeBlock 14 563 0 3 := fromChild (p := 4483) (by decide +kernel) b3026
  have b3028 : edgeBlock 14 563 1 2 := joinBlocks grp188.1 b3027
  have b3029 : edgeBlock 14 563 2 0 := joinBlocks grp187 b3028
  have b3030 : edgeBlock 14 563 1 4 := by decide +kernel
  have b3031 : edgeBlock 11 222587 2 0 := by decide +kernel
  have b3032 : edgeBlock 11 222587 2 4 := by decide +kernel
  have b3033 : edgeBlock 11 222587 3 0 := joinBlocks b3031 b3032
  have b3034 : edgeBlock 11 222587 3 8 := by decide +kernel
  have b3035 : edgeBlock 11 222587 4 0 := joinBlocks b3033 b3034
  have b3036 : edgeBlock 11 222587 4 16 := by decide +kernel
  have b3037 : edgeBlock 11 222587 5 0 := joinBlocks b3035 b3036
  have b3038 : edgeBlock 11 222587 5 32 := by decide +kernel
  have b3039 : edgeBlock 11 222587 6 0 := joinBlocks b3037 b3038
  exact ⟨b3029, b3030, b3039⟩

set_option maxHeartbeats 0 in
private theorem grp190 : edgeBlock 12 45599 2 0 := by
  have b3040 : edgeBlock 11 222587 6 64 := by decide +kernel
  have b3041 : edgeBlock 11 222587 7 0 := joinBlocks grp189.2.2 b3040
  have b3042 : edgeBlock 11 222587 7 128 := by decide +kernel
  have b3043 : edgeBlock 11 222587 8 0 := joinBlocks b3041 b3042
  have b3044 : edgeBlock 11 222587 8 256 := by decide +kernel
  have b3045 : edgeBlock 11 222587 9 0 := joinBlocks b3043 b3044
  have b3046 : edgeBlock 11 222587 9 512 := by decide +kernel
  have b3047 : edgeBlock 11 222587 10 0 := joinBlocks b3045 b3046
  have b3048 : edgeBlock 11 222587 10 1024 := by decide +kernel
  have b3049 : edgeBlock 11 222587 11 0 := joinBlocks b3047 b3048
  have b3050 : passed 12 222587 := fromEdges (by decide +kernel) b3049
  have b3051 : edgeBlock 12 45599 0 0 := fromChild (p := 222587) (by decide +kernel) b3050
  have b3052 : edgeBlock 12 45599 0 1 := by decide +kernel
  have b3053 : edgeBlock 12 45599 1 0 := joinBlocks b3051 b3052
  have b3054 : edgeBlock 12 45599 1 2 := by decide +kernel
  have b3055 : edgeBlock 12 45599 2 0 := joinBlocks b3053 b3054
  exact b3055

set_option maxHeartbeats 0 in
private theorem grp191 : edgeBlock 12 45599 10 0 := by
  have b3056 : edgeBlock 12 45599 2 4 := by decide +kernel
  have b3057 : edgeBlock 12 45599 3 0 := joinBlocks grp190 b3056
  have b3058 : edgeBlock 12 45599 3 8 := by decide +kernel
  have b3059 : edgeBlock 12 45599 4 0 := joinBlocks b3057 b3058
  have b3060 : edgeBlock 12 45599 4 16 := by decide +kernel
  have b3061 : edgeBlock 12 45599 5 0 := joinBlocks b3059 b3060
  have b3062 : edgeBlock 12 45599 5 32 := by decide +kernel
  have b3063 : edgeBlock 12 45599 6 0 := joinBlocks b3061 b3062
  have b3064 : edgeBlock 12 45599 6 64 := by decide +kernel
  have b3065 : edgeBlock 12 45599 7 0 := joinBlocks b3063 b3064
  have b3066 : edgeBlock 12 45599 7 128 := by decide +kernel
  have b3067 : edgeBlock 12 45599 8 0 := joinBlocks b3065 b3066
  have b3068 : edgeBlock 12 45599 8 256 := by decide +kernel
  have b3069 : edgeBlock 12 45599 9 0 := joinBlocks b3067 b3068
  have b3070 : edgeBlock 12 45599 9 512 := by decide +kernel
  have b3071 : edgeBlock 12 45599 10 0 := joinBlocks b3069 b3070
  exact b3071

set_option maxHeartbeats 0 in
private theorem grp192 : edgeBlock 13 12713 6 0 := by
  have b3072 : edgeBlock 12 45599 10 1024 := by decide +kernel
  have b3073 : edgeBlock 12 45599 11 0 := joinBlocks grp191 b3072
  have b3074 : passed 13 45599 := fromEdges (by decide +kernel) b3073
  have b3075 : edgeBlock 13 12713 0 0 := fromChild (p := 45599) (by decide +kernel) b3074
  have b3076 : edgeBlock 13 12713 0 1 := by decide +kernel
  have b3077 : edgeBlock 13 12713 1 0 := joinBlocks b3075 b3076
  have b3078 : edgeBlock 13 12713 1 2 := by decide +kernel
  have b3079 : edgeBlock 13 12713 2 0 := joinBlocks b3077 b3078
  have b3080 : edgeBlock 13 12713 2 4 := by decide +kernel
  have b3081 : edgeBlock 13 12713 3 0 := joinBlocks b3079 b3080
  have b3082 : edgeBlock 13 12713 3 8 := by decide +kernel
  have b3083 : edgeBlock 13 12713 4 0 := joinBlocks b3081 b3082
  have b3084 : edgeBlock 13 12713 4 16 := by decide +kernel
  have b3085 : edgeBlock 13 12713 5 0 := joinBlocks b3083 b3084
  have b3086 : edgeBlock 13 12713 5 32 := by decide +kernel
  have b3087 : edgeBlock 13 12713 6 0 := joinBlocks b3085 b3086
  exact b3087

set_option maxHeartbeats 0 in
private theorem grp193 : edgeBlock 14 563 3 0 := by
  have b3088 : edgeBlock 13 12713 6 64 := by decide +kernel
  have b3089 : edgeBlock 13 12713 7 0 := joinBlocks grp192 b3088
  have b3090 : edgeBlock 13 12713 7 128 := by decide +kernel
  have b3091 : edgeBlock 13 12713 8 0 := joinBlocks b3089 b3090
  have b3092 : edgeBlock 13 12713 8 256 := by decide +kernel
  have b3093 : edgeBlock 13 12713 9 0 := joinBlocks b3091 b3092
  have b3094 : edgeBlock 13 12713 9 512 := by decide +kernel
  have b3095 : edgeBlock 13 12713 10 0 := joinBlocks b3093 b3094
  have b3096 : edgeBlock 13 12713 10 1024 := by decide +kernel
  have b3097 : edgeBlock 13 12713 11 0 := joinBlocks b3095 b3096
  have b3098 : passed 14 12713 := fromEdges (by decide +kernel) b3097
  have b3099 : edgeBlock 14 563 0 6 := fromChild (p := 12713) (by decide +kernel) b3098
  have b3100 : edgeBlock 14 563 0 7 := by decide +kernel
  have b3101 : edgeBlock 14 563 1 6 := joinBlocks b3099 b3100
  have b3102 : edgeBlock 14 563 2 4 := joinBlocks grp189.2.1 b3101
  have b3103 : edgeBlock 14 563 3 0 := joinBlocks grp189.1 b3102
  exact b3103

set_option maxHeartbeats 0 in
private theorem grp194 : edgeBlock 14 563 4 0 ∧ edgeBlock 14 563 1 16 ∧ edgeBlock 14 563 0 18 ∧ edgeBlock 12 72661 8 0 ∧ edgeBlock 12 72661 8 256 := by
  have b3104 : edgeBlock 14 563 3 8 := by decide +kernel
  have b3105 : edgeBlock 14 563 4 0 := joinBlocks grp193 b3104
  have b3106 : edgeBlock 14 563 1 16 := by decide +kernel
  have b3107 : edgeBlock 14 563 0 18 := by decide +kernel
  have b3108 : edgeBlock 12 72661 3 0 := by decide +kernel
  have b3109 : edgeBlock 12 72661 3 8 := by decide +kernel
  have b3110 : edgeBlock 12 72661 4 0 := joinBlocks b3108 b3109
  have b3111 : edgeBlock 12 72661 4 16 := by decide +kernel
  have b3112 : edgeBlock 12 72661 5 0 := joinBlocks b3110 b3111
  have b3113 : edgeBlock 12 72661 5 32 := by decide +kernel
  have b3114 : edgeBlock 12 72661 6 0 := joinBlocks b3112 b3113
  have b3115 : edgeBlock 12 72661 6 64 := by decide +kernel
  have b3116 : edgeBlock 12 72661 7 0 := joinBlocks b3114 b3115
  have b3117 : edgeBlock 12 72661 7 128 := by decide +kernel
  have b3118 : edgeBlock 12 72661 8 0 := joinBlocks b3116 b3117
  have b3119 : edgeBlock 12 72661 8 256 := by decide +kernel
  exact ⟨b3105, b3106, b3107, b3118, b3119⟩

set_option maxHeartbeats 0 in
private theorem grp195 : edgeBlock 13 17597 5 0 ∧ edgeBlock 13 17597 5 32 := by
  have b3120 : edgeBlock 12 72661 9 0 := joinBlocks grp194.2.2.2.1 grp194.2.2.2.2
  have b3121 : edgeBlock 12 72661 9 512 := by decide +kernel
  have b3122 : edgeBlock 12 72661 10 0 := joinBlocks b3120 b3121
  have b3123 : passed 13 72661 := fromEdges (by decide +kernel) b3122
  have b3124 : edgeBlock 13 17597 0 0 := fromChild (p := 72661) (by decide +kernel) b3123
  have b3125 : edgeBlock 13 17597 0 1 := by decide +kernel
  have b3126 : edgeBlock 13 17597 1 0 := joinBlocks b3124 b3125
  have b3127 : edgeBlock 13 17597 1 2 := by decide +kernel
  have b3128 : edgeBlock 13 17597 2 0 := joinBlocks b3126 b3127
  have b3129 : edgeBlock 13 17597 2 4 := by decide +kernel
  have b3130 : edgeBlock 13 17597 3 0 := joinBlocks b3128 b3129
  have b3131 : edgeBlock 13 17597 3 8 := by decide +kernel
  have b3132 : edgeBlock 13 17597 4 0 := joinBlocks b3130 b3131
  have b3133 : edgeBlock 13 17597 4 16 := by decide +kernel
  have b3134 : edgeBlock 13 17597 5 0 := joinBlocks b3132 b3133
  have b3135 : edgeBlock 13 17597 5 32 := by decide +kernel
  exact ⟨b3134, b3135⟩

set_option maxHeartbeats 0 in
private theorem grp196 : edgeBlock 14 563 3 16 ∧ edgeBlock 14 563 3 24 := by
  have b3136 : edgeBlock 13 17597 6 0 := joinBlocks grp195.1 grp195.2
  have b3137 : edgeBlock 13 17597 6 64 := by decide +kernel
  have b3138 : edgeBlock 13 17597 7 0 := joinBlocks b3136 b3137
  have b3139 : edgeBlock 13 17597 7 128 := by decide +kernel
  have b3140 : edgeBlock 13 17597 8 0 := joinBlocks b3138 b3139
  have b3141 : edgeBlock 13 17597 8 256 := by decide +kernel
  have b3142 : edgeBlock 13 17597 9 0 := joinBlocks b3140 b3141
  have b3143 : edgeBlock 13 17597 9 512 := by decide +kernel
  have b3144 : edgeBlock 13 17597 10 0 := joinBlocks b3142 b3143
  have b3145 : passed 14 17597 := fromEdges (by decide +kernel) b3144
  have b3146 : edgeBlock 14 563 0 19 := fromChild (p := 17597) (by decide +kernel) b3145
  have b3147 : edgeBlock 14 563 1 18 := joinBlocks grp194.2.2.1 b3146
  have b3148 : edgeBlock 14 563 2 16 := joinBlocks grp194.2.1 b3147
  have b3149 : edgeBlock 14 563 2 20 := by decide +kernel
  have b3150 : edgeBlock 14 563 3 16 := joinBlocks b3148 b3149
  have b3151 : edgeBlock 14 563 3 24 := by decide +kernel
  exact ⟨b3150, b3151⟩

set_option maxHeartbeats 0 in
private theorem grp197 : edgeBlock 14 563 12 0 := by
  have b3152 : edgeBlock 14 563 4 16 := joinBlocks grp196.1 grp196.2
  have b3153 : edgeBlock 14 563 5 0 := joinBlocks grp194.1 b3152
  have b3154 : edgeBlock 14 563 5 32 := by decide +kernel
  have b3155 : edgeBlock 14 563 6 0 := joinBlocks b3153 b3154
  have b3156 : edgeBlock 14 563 6 64 := by decide +kernel
  have b3157 : edgeBlock 14 563 7 0 := joinBlocks b3155 b3156
  have b3158 : edgeBlock 14 563 7 128 := by decide +kernel
  have b3159 : edgeBlock 14 563 8 0 := joinBlocks b3157 b3158
  have b3160 : edgeBlock 14 563 8 256 := by decide +kernel
  have b3161 : edgeBlock 14 563 9 0 := joinBlocks b3159 b3160
  have b3162 : edgeBlock 14 563 9 512 := by decide +kernel
  have b3163 : edgeBlock 14 563 10 0 := joinBlocks b3161 b3162
  have b3164 : edgeBlock 14 563 10 1024 := by decide +kernel
  have b3165 : edgeBlock 14 563 11 0 := joinBlocks b3163 b3164
  have b3166 : edgeBlock 14 563 11 2048 := by decide +kernel
  have b3167 : edgeBlock 14 563 12 0 := joinBlocks b3165 b3166
  exact b3167

set_option maxHeartbeats 0 in
private theorem grp198 : edgeBlock 15 19 3 16 ∧ edgeBlock 13 7001 10 0 ∧ edgeBlock 13 7001 10 1024 := by
  have b3168 : edgeBlock 14 563 12 4096 := by decide +kernel
  have b3169 : edgeBlock 14 563 13 0 := joinBlocks grp197 b3168
  have b3170 : passed 15 563 := fromEdges (by decide +kernel) b3169
  have b3171 : edgeBlock 15 19 0 19 := fromChild (p := 563) (by decide +kernel) b3170
  have b3172 : edgeBlock 15 19 1 18 := joinBlocks grp185.2.1 b3171
  have b3173 : edgeBlock 15 19 2 16 := joinBlocks grp185.1 b3172
  have b3174 : edgeBlock 15 19 2 20 := by decide +kernel
  have b3175 : edgeBlock 15 19 3 16 := joinBlocks b3173 b3174
  have b3176 : edgeBlock 13 7001 7 0 := by decide +kernel
  have b3177 : edgeBlock 13 7001 7 128 := by decide +kernel
  have b3178 : edgeBlock 13 7001 8 0 := joinBlocks b3176 b3177
  have b3179 : edgeBlock 13 7001 8 256 := by decide +kernel
  have b3180 : edgeBlock 13 7001 9 0 := joinBlocks b3178 b3179
  have b3181 : edgeBlock 13 7001 9 512 := by decide +kernel
  have b3182 : edgeBlock 13 7001 10 0 := joinBlocks b3180 b3181
  have b3183 : edgeBlock 13 7001 10 1024 := by decide +kernel
  exact ⟨b3175, b3182, b3183⟩

set_option maxHeartbeats 0 in
private theorem grp199 : edgeBlock 14 991 5 0 ∧ edgeBlock 14 991 5 32 := by
  have b3184 : edgeBlock 13 7001 11 0 := joinBlocks grp198.2.1 grp198.2.2
  have b3185 : edgeBlock 13 7001 11 2048 := by decide +kernel
  have b3186 : edgeBlock 13 7001 12 0 := joinBlocks b3184 b3185
  have b3187 : passed 14 7001 := fromEdges (by decide +kernel) b3186
  have b3188 : edgeBlock 14 991 0 0 := fromChild (p := 7001) (by decide +kernel) b3187
  have b3189 : edgeBlock 14 991 0 1 := by decide +kernel
  have b3190 : edgeBlock 14 991 1 0 := joinBlocks b3188 b3189
  have b3191 : edgeBlock 14 991 1 2 := by decide +kernel
  have b3192 : edgeBlock 14 991 2 0 := joinBlocks b3190 b3191
  have b3193 : edgeBlock 14 991 2 4 := by decide +kernel
  have b3194 : edgeBlock 14 991 3 0 := joinBlocks b3192 b3193
  have b3195 : edgeBlock 14 991 3 8 := by decide +kernel
  have b3196 : edgeBlock 14 991 4 0 := joinBlocks b3194 b3195
  have b3197 : edgeBlock 14 991 4 16 := by decide +kernel
  have b3198 : edgeBlock 14 991 5 0 := joinBlocks b3196 b3197
  have b3199 : edgeBlock 14 991 5 32 := by decide +kernel
  exact ⟨b3198, b3199⟩

set_option maxHeartbeats 0 in
private theorem grp200 : passed 15 991 := by
  have b3200 : edgeBlock 14 991 6 0 := joinBlocks grp199.1 grp199.2
  have b3201 : edgeBlock 14 991 6 64 := by decide +kernel
  have b3202 : edgeBlock 14 991 7 0 := joinBlocks b3200 b3201
  have b3203 : edgeBlock 14 991 7 128 := by decide +kernel
  have b3204 : edgeBlock 14 991 8 0 := joinBlocks b3202 b3203
  have b3205 : edgeBlock 14 991 8 256 := by decide +kernel
  have b3206 : edgeBlock 14 991 9 0 := joinBlocks b3204 b3205
  have b3207 : edgeBlock 14 991 9 512 := by decide +kernel
  have b3208 : edgeBlock 14 991 10 0 := joinBlocks b3206 b3207
  have b3209 : edgeBlock 14 991 10 1024 := by decide +kernel
  have b3210 : edgeBlock 14 991 11 0 := joinBlocks b3208 b3209
  have b3211 : edgeBlock 14 991 11 2048 := by decide +kernel
  have b3212 : edgeBlock 14 991 12 0 := joinBlocks b3210 b3211
  have b3213 : edgeBlock 14 991 12 4096 := by decide +kernel
  have b3214 : edgeBlock 14 991 13 0 := joinBlocks b3212 b3213
  have b3215 : passed 15 991 := fromEdges (by decide +kernel) b3214
  exact b3215

set_option maxHeartbeats 0 in
private theorem grp201 : edgeBlock 15 19 2 24 ∧ edgeBlock 14 1801 8 0 := by
  have b3216 : edgeBlock 15 19 0 24 := fromChild (p := 991) (by decide +kernel) grp200
  have b3217 : edgeBlock 15 19 0 25 := by decide +kernel
  have b3218 : edgeBlock 15 19 1 24 := joinBlocks b3216 b3217
  have b3219 : edgeBlock 15 19 1 26 := by decide +kernel
  have b3220 : edgeBlock 15 19 2 24 := joinBlocks b3218 b3219
  have b3221 : edgeBlock 14 1801 3 0 := by decide +kernel
  have b3222 : edgeBlock 14 1801 3 8 := by decide +kernel
  have b3223 : edgeBlock 14 1801 4 0 := joinBlocks b3221 b3222
  have b3224 : edgeBlock 14 1801 4 16 := by decide +kernel
  have b3225 : edgeBlock 14 1801 5 0 := joinBlocks b3223 b3224
  have b3226 : edgeBlock 14 1801 5 32 := by decide +kernel
  have b3227 : edgeBlock 14 1801 6 0 := joinBlocks b3225 b3226
  have b3228 : edgeBlock 14 1801 6 64 := by decide +kernel
  have b3229 : edgeBlock 14 1801 7 0 := joinBlocks b3227 b3228
  have b3230 : edgeBlock 14 1801 7 128 := by decide +kernel
  have b3231 : edgeBlock 14 1801 8 0 := joinBlocks b3229 b3230
  exact ⟨b3220, b3231⟩

set_option maxHeartbeats 0 in
private theorem grp202 : edgeBlock 15 19 4 16 := by
  have b3232 : edgeBlock 14 1801 8 256 := by decide +kernel
  have b3233 : edgeBlock 14 1801 9 0 := joinBlocks grp201.2 b3232
  have b3234 : edgeBlock 14 1801 9 512 := by decide +kernel
  have b3235 : edgeBlock 14 1801 10 0 := joinBlocks b3233 b3234
  have b3236 : edgeBlock 14 1801 10 1024 := by decide +kernel
  have b3237 : edgeBlock 14 1801 11 0 := joinBlocks b3235 b3236
  have b3238 : edgeBlock 14 1801 11 2048 := by decide +kernel
  have b3239 : edgeBlock 14 1801 12 0 := joinBlocks b3237 b3238
  have b3240 : passed 15 1801 := fromEdges (by decide +kernel) b3239
  have b3241 : edgeBlock 15 19 0 28 := fromChild (p := 1801) (by decide +kernel) b3240
  have b3242 : edgeBlock 15 19 0 29 := by decide +kernel
  have b3243 : edgeBlock 15 19 1 28 := joinBlocks b3241 b3242
  have b3244 : edgeBlock 15 19 1 30 := by decide +kernel
  have b3245 : edgeBlock 15 19 2 28 := joinBlocks b3243 b3244
  have b3246 : edgeBlock 15 19 3 24 := joinBlocks grp201.1 b3245
  have b3247 : edgeBlock 15 19 4 16 := joinBlocks grp198.1 b3246
  exact b3247

set_option maxHeartbeats 0 in
private theorem grp203 : edgeBlock 15 19 5 0 ∧ edgeBlock 15 19 0 32 ∧ edgeBlock 14 1301 10 0 ∧ edgeBlock 14 1301 10 1024 := by
  have b3248 : edgeBlock 15 19 5 0 := joinBlocks grp181.1 grp202
  have b3249 : edgeBlock 15 19 0 32 := by decide +kernel
  have b3250 : edgeBlock 14 1301 4 0 := by decide +kernel
  have b3251 : edgeBlock 14 1301 4 16 := by decide +kernel
  have b3252 : edgeBlock 14 1301 5 0 := joinBlocks b3250 b3251
  have b3253 : edgeBlock 14 1301 5 32 := by decide +kernel
  have b3254 : edgeBlock 14 1301 6 0 := joinBlocks b3252 b3253
  have b3255 : edgeBlock 14 1301 6 64 := by decide +kernel
  have b3256 : edgeBlock 14 1301 7 0 := joinBlocks b3254 b3255
  have b3257 : edgeBlock 14 1301 7 128 := by decide +kernel
  have b3258 : edgeBlock 14 1301 8 0 := joinBlocks b3256 b3257
  have b3259 : edgeBlock 14 1301 8 256 := by decide +kernel
  have b3260 : edgeBlock 14 1301 9 0 := joinBlocks b3258 b3259
  have b3261 : edgeBlock 14 1301 9 512 := by decide +kernel
  have b3262 : edgeBlock 14 1301 10 0 := joinBlocks b3260 b3261
  have b3263 : edgeBlock 14 1301 10 1024 := by decide +kernel
  exact ⟨b3248, b3249, b3262, b3263⟩

set_option maxHeartbeats 0 in
private theorem grp204 : edgeBlock 15 19 2 32 ∧ edgeBlock 14 1901 6 0 ∧ edgeBlock 14 1901 6 64 := by
  have b3264 : edgeBlock 14 1301 11 0 := joinBlocks grp203.2.2.1 grp203.2.2.2
  have b3265 : edgeBlock 14 1301 11 2048 := by decide +kernel
  have b3266 : edgeBlock 14 1301 12 0 := joinBlocks b3264 b3265
  have b3267 : passed 15 1301 := fromEdges (by decide +kernel) b3266
  have b3268 : edgeBlock 15 19 0 33 := fromChild (p := 1301) (by decide +kernel) b3267
  have b3269 : edgeBlock 15 19 1 32 := joinBlocks grp203.2.1 b3268
  have b3270 : edgeBlock 15 19 1 34 := by decide +kernel
  have b3271 : edgeBlock 15 19 2 32 := joinBlocks b3269 b3270
  have b3272 : edgeBlock 14 1901 3 0 := by decide +kernel
  have b3273 : edgeBlock 14 1901 3 8 := by decide +kernel
  have b3274 : edgeBlock 14 1901 4 0 := joinBlocks b3272 b3273
  have b3275 : edgeBlock 14 1901 4 16 := by decide +kernel
  have b3276 : edgeBlock 14 1901 5 0 := joinBlocks b3274 b3275
  have b3277 : edgeBlock 14 1901 5 32 := by decide +kernel
  have b3278 : edgeBlock 14 1901 6 0 := joinBlocks b3276 b3277
  have b3279 : edgeBlock 14 1901 6 64 := by decide +kernel
  exact ⟨b3271, b3278, b3279⟩

set_option maxHeartbeats 0 in
private theorem grp205 : edgeBlock 15 19 1 36 ∧ edgeBlock 15 19 0 38 := by
  have b3280 : edgeBlock 14 1901 7 0 := joinBlocks grp204.2.1 grp204.2.2
  have b3281 : edgeBlock 14 1901 7 128 := by decide +kernel
  have b3282 : edgeBlock 14 1901 8 0 := joinBlocks b3280 b3281
  have b3283 : edgeBlock 14 1901 8 256 := by decide +kernel
  have b3284 : edgeBlock 14 1901 9 0 := joinBlocks b3282 b3283
  have b3285 : edgeBlock 14 1901 9 512 := by decide +kernel
  have b3286 : edgeBlock 14 1901 10 0 := joinBlocks b3284 b3285
  have b3287 : edgeBlock 14 1901 10 1024 := by decide +kernel
  have b3288 : edgeBlock 14 1901 11 0 := joinBlocks b3286 b3287
  have b3289 : edgeBlock 14 1901 11 2048 := by decide +kernel
  have b3290 : edgeBlock 14 1901 12 0 := joinBlocks b3288 b3289
  have b3291 : passed 15 1901 := fromEdges (by decide +kernel) b3290
  have b3292 : edgeBlock 15 19 0 36 := fromChild (p := 1901) (by decide +kernel) b3291
  have b3293 : edgeBlock 15 19 0 37 := by decide +kernel
  have b3294 : edgeBlock 15 19 1 36 := joinBlocks b3292 b3293
  have b3295 : edgeBlock 15 19 0 38 := by decide +kernel
  exact ⟨b3294, b3295⟩

set_option maxHeartbeats 0 in
private theorem grp206 : edgeBlock 14 1187 1 0 ∧ edgeBlock 14 1187 0 2 ∧ edgeBlock 13 8243 3 0 ∧ edgeBlock 13 8243 3 8 := by
  have b3296 : edgeBlock 14 1187 1 0 := by decide +kernel
  have b3297 : edgeBlock 14 1187 0 2 := by decide +kernel
  have b3298 : edgeBlock 13 8243 1 0 := by decide +kernel
  have b3299 : edgeBlock 13 8243 0 2 := by decide +kernel
  have b3300 : edgeBlock 12 71821 8 0 := by decide +kernel
  have b3301 : edgeBlock 12 71821 8 256 := by decide +kernel
  have b3302 : edgeBlock 12 71821 9 0 := joinBlocks b3300 b3301
  have b3303 : edgeBlock 12 71821 9 512 := by decide +kernel
  have b3304 : edgeBlock 12 71821 10 0 := joinBlocks b3302 b3303
  have b3305 : passed 13 71821 := fromEdges (by decide +kernel) b3304
  have b3306 : edgeBlock 13 8243 0 3 := fromChild (p := 71821) (by decide +kernel) b3305
  have b3307 : edgeBlock 13 8243 1 2 := joinBlocks b3299 b3306
  have b3308 : edgeBlock 13 8243 2 0 := joinBlocks b3298 b3307
  have b3309 : edgeBlock 13 8243 2 4 := by decide +kernel
  have b3310 : edgeBlock 13 8243 3 0 := joinBlocks b3308 b3309
  have b3311 : edgeBlock 13 8243 3 8 := by decide +kernel
  exact ⟨b3296, b3297, b3310, b3311⟩

set_option maxHeartbeats 0 in
private theorem grp207 : passed 14 8243 := by
  have b3312 : edgeBlock 13 8243 4 0 := joinBlocks grp206.2.2.1 grp206.2.2.2
  have b3313 : edgeBlock 13 8243 4 16 := by decide +kernel
  have b3314 : edgeBlock 13 8243 5 0 := joinBlocks b3312 b3313
  have b3315 : edgeBlock 13 8243 5 32 := by decide +kernel
  have b3316 : edgeBlock 13 8243 6 0 := joinBlocks b3314 b3315
  have b3317 : edgeBlock 13 8243 6 64 := by decide +kernel
  have b3318 : edgeBlock 13 8243 7 0 := joinBlocks b3316 b3317
  have b3319 : edgeBlock 13 8243 7 128 := by decide +kernel
  have b3320 : edgeBlock 13 8243 8 0 := joinBlocks b3318 b3319
  have b3321 : edgeBlock 13 8243 8 256 := by decide +kernel
  have b3322 : edgeBlock 13 8243 9 0 := joinBlocks b3320 b3321
  have b3323 : edgeBlock 13 8243 9 512 := by decide +kernel
  have b3324 : edgeBlock 13 8243 10 0 := joinBlocks b3322 b3323
  have b3325 : edgeBlock 13 8243 10 1024 := by decide +kernel
  have b3326 : edgeBlock 13 8243 11 0 := joinBlocks b3324 b3325
  have b3327 : passed 14 8243 := fromEdges (by decide +kernel) b3326
  exact b3327

set_option maxHeartbeats 0 in
private theorem grp208 : edgeBlock 14 1187 2 0 ∧ edgeBlock 14 1187 2 4 := by
  have b3328 : edgeBlock 14 1187 0 3 := fromChild (p := 8243) (by decide +kernel) grp207
  have b3329 : edgeBlock 14 1187 1 2 := joinBlocks grp206.2.1 b3328
  have b3330 : edgeBlock 14 1187 2 0 := joinBlocks grp206.1 b3329
  have b3331 : edgeBlock 13 14479 9 0 := by decide +kernel
  have b3332 : edgeBlock 13 14479 9 512 := by decide +kernel
  have b3333 : edgeBlock 13 14479 10 0 := joinBlocks b3331 b3332
  have b3334 : edgeBlock 13 14479 10 1024 := by decide +kernel
  have b3335 : edgeBlock 13 14479 11 0 := joinBlocks b3333 b3334
  have b3336 : passed 14 14479 := fromEdges (by decide +kernel) b3335
  have b3337 : edgeBlock 14 1187 0 4 := fromChild (p := 14479) (by decide +kernel) b3336
  have b3338 : edgeBlock 14 1187 0 5 := by decide +kernel
  have b3339 : edgeBlock 14 1187 1 4 := joinBlocks b3337 b3338
  have b3340 : edgeBlock 14 1187 0 6 := by decide +kernel
  have b3341 : edgeBlock 14 1187 0 7 := by decide +kernel
  have b3342 : edgeBlock 14 1187 1 6 := joinBlocks b3340 b3341
  have b3343 : edgeBlock 14 1187 2 4 := joinBlocks b3339 b3342
  exact ⟨b3330, b3343⟩

set_option maxHeartbeats 0 in
private theorem grp209 : edgeBlock 14 1187 10 0 ∧ edgeBlock 14 1187 10 1024 := by
  have b3344 : edgeBlock 14 1187 3 0 := joinBlocks grp208.1 grp208.2
  have b3345 : edgeBlock 14 1187 3 8 := by decide +kernel
  have b3346 : edgeBlock 14 1187 4 0 := joinBlocks b3344 b3345
  have b3347 : edgeBlock 14 1187 4 16 := by decide +kernel
  have b3348 : edgeBlock 14 1187 5 0 := joinBlocks b3346 b3347
  have b3349 : edgeBlock 14 1187 5 32 := by decide +kernel
  have b3350 : edgeBlock 14 1187 6 0 := joinBlocks b3348 b3349
  have b3351 : edgeBlock 14 1187 6 64 := by decide +kernel
  have b3352 : edgeBlock 14 1187 7 0 := joinBlocks b3350 b3351
  have b3353 : edgeBlock 14 1187 7 128 := by decide +kernel
  have b3354 : edgeBlock 14 1187 8 0 := joinBlocks b3352 b3353
  have b3355 : edgeBlock 14 1187 8 256 := by decide +kernel
  have b3356 : edgeBlock 14 1187 9 0 := joinBlocks b3354 b3355
  have b3357 : edgeBlock 14 1187 9 512 := by decide +kernel
  have b3358 : edgeBlock 14 1187 10 0 := joinBlocks b3356 b3357
  have b3359 : edgeBlock 14 1187 10 1024 := by decide +kernel
  exact ⟨b3358, b3359⟩

set_option maxHeartbeats 0 in
private theorem grp210 : edgeBlock 15 19 3 32 ∧ edgeBlock 15 19 1 40 ∧ edgeBlock 15 19 0 42 ∧ edgeBlock 14 1051 4 0 ∧ edgeBlock 14 1051 4 16 := by
  have b3360 : edgeBlock 14 1187 11 0 := joinBlocks grp209.1 grp209.2
  have b3361 : edgeBlock 14 1187 11 2048 := by decide +kernel
  have b3362 : edgeBlock 14 1187 12 0 := joinBlocks b3360 b3361
  have b3363 : passed 15 1187 := fromEdges (by decide +kernel) b3362
  have b3364 : edgeBlock 15 19 0 39 := fromChild (p := 1187) (by decide +kernel) b3363
  have b3365 : edgeBlock 15 19 1 38 := joinBlocks grp205.2 b3364
  have b3366 : edgeBlock 15 19 2 36 := joinBlocks grp205.1 b3365
  have b3367 : edgeBlock 15 19 3 32 := joinBlocks grp204.1 b3366
  have b3368 : edgeBlock 15 19 1 40 := by decide +kernel
  have b3369 : edgeBlock 15 19 0 42 := by decide +kernel
  have b3370 : edgeBlock 14 1051 3 0 := by decide +kernel
  have b3371 : edgeBlock 14 1051 2 8 := by decide +kernel
  have b3372 : edgeBlock 14 1051 2 12 := by decide +kernel
  have b3373 : edgeBlock 14 1051 3 8 := joinBlocks b3371 b3372
  have b3374 : edgeBlock 14 1051 4 0 := joinBlocks b3370 b3373
  have b3375 : edgeBlock 14 1051 4 16 := by decide +kernel
  exact ⟨b3367, b3368, b3369, b3374, b3375⟩

set_option maxHeartbeats 0 in
private theorem grp211 : passed 15 1051 := by
  have b3376 : edgeBlock 14 1051 5 0 := joinBlocks grp210.2.2.2.1 grp210.2.2.2.2
  have b3377 : edgeBlock 14 1051 5 32 := by decide +kernel
  have b3378 : edgeBlock 14 1051 6 0 := joinBlocks b3376 b3377
  have b3379 : edgeBlock 14 1051 6 64 := by decide +kernel
  have b3380 : edgeBlock 14 1051 7 0 := joinBlocks b3378 b3379
  have b3381 : edgeBlock 14 1051 7 128 := by decide +kernel
  have b3382 : edgeBlock 14 1051 8 0 := joinBlocks b3380 b3381
  have b3383 : edgeBlock 14 1051 8 256 := by decide +kernel
  have b3384 : edgeBlock 14 1051 9 0 := joinBlocks b3382 b3383
  have b3385 : edgeBlock 14 1051 9 512 := by decide +kernel
  have b3386 : edgeBlock 14 1051 10 0 := joinBlocks b3384 b3385
  have b3387 : edgeBlock 14 1051 10 1024 := by decide +kernel
  have b3388 : edgeBlock 14 1051 11 0 := joinBlocks b3386 b3387
  have b3389 : edgeBlock 14 1051 11 2048 := by decide +kernel
  have b3390 : edgeBlock 14 1051 12 0 := joinBlocks b3388 b3389
  have b3391 : passed 15 1051 := fromEdges (by decide +kernel) b3390
  exact b3391

set_option maxHeartbeats 0 in
private theorem grp212 : edgeBlock 15 19 4 32 ∧ edgeBlock 14 2039 0 0 ∧ edgeBlock 13 8443 5 0 := by
  have b3392 : edgeBlock 15 19 0 43 := fromChild (p := 1051) (by decide +kernel) grp211
  have b3393 : edgeBlock 15 19 1 42 := joinBlocks grp210.2.2.1 b3392
  have b3394 : edgeBlock 15 19 2 40 := joinBlocks grp210.2.1 b3393
  have b3395 : edgeBlock 15 19 2 44 := by decide +kernel
  have b3396 : edgeBlock 15 19 3 40 := joinBlocks b3394 b3395
  have b3397 : edgeBlock 15 19 4 32 := joinBlocks grp210.1 b3396
  have b3398 : edgeBlock 13 13049 9 0 := by decide +kernel
  have b3399 : edgeBlock 13 13049 9 512 := by decide +kernel
  have b3400 : edgeBlock 13 13049 10 0 := joinBlocks b3398 b3399
  have b3401 : edgeBlock 13 13049 10 1024 := by decide +kernel
  have b3402 : edgeBlock 13 13049 11 0 := joinBlocks b3400 b3401
  have b3403 : passed 14 13049 := fromEdges (by decide +kernel) b3402
  have b3404 : edgeBlock 14 2039 0 0 := fromChild (p := 13049) (by decide +kernel) b3403
  have b3405 : edgeBlock 13 8443 4 0 := by decide +kernel
  have b3406 : edgeBlock 13 8443 4 16 := by decide +kernel
  have b3407 : edgeBlock 13 8443 5 0 := joinBlocks b3405 b3406
  exact ⟨b3397, b3404, b3407⟩

set_option maxHeartbeats 0 in
private theorem grp213 : edgeBlock 14 2039 1 0 ∧ edgeBlock 14 2039 1 2 := by
  have b3408 : edgeBlock 13 8443 5 32 := by decide +kernel
  have b3409 : edgeBlock 13 8443 6 0 := joinBlocks grp212.2.2 b3408
  have b3410 : edgeBlock 13 8443 6 64 := by decide +kernel
  have b3411 : edgeBlock 13 8443 7 0 := joinBlocks b3409 b3410
  have b3412 : edgeBlock 13 8443 7 128 := by decide +kernel
  have b3413 : edgeBlock 13 8443 8 0 := joinBlocks b3411 b3412
  have b3414 : edgeBlock 13 8443 8 256 := by decide +kernel
  have b3415 : edgeBlock 13 8443 9 0 := joinBlocks b3413 b3414
  have b3416 : edgeBlock 13 8443 9 512 := by decide +kernel
  have b3417 : edgeBlock 13 8443 10 0 := joinBlocks b3415 b3416
  have b3418 : edgeBlock 13 8443 10 1024 := by decide +kernel
  have b3419 : edgeBlock 13 8443 11 0 := joinBlocks b3417 b3418
  have b3420 : passed 14 8443 := fromEdges (by decide +kernel) b3419
  have b3421 : edgeBlock 14 2039 0 1 := fromChild (p := 8443) (by decide +kernel) b3420
  have b3422 : edgeBlock 14 2039 1 0 := joinBlocks grp212.2.1 b3421
  have b3423 : edgeBlock 14 2039 1 2 := by decide +kernel
  exact ⟨b3422, b3423⟩

set_option maxHeartbeats 0 in
private theorem grp214 : edgeBlock 14 2039 9 0 ∧ edgeBlock 14 2039 9 512 := by
  have b3424 : edgeBlock 14 2039 2 0 := joinBlocks grp213.1 grp213.2
  have b3425 : edgeBlock 14 2039 2 4 := by decide +kernel
  have b3426 : edgeBlock 14 2039 3 0 := joinBlocks b3424 b3425
  have b3427 : edgeBlock 14 2039 3 8 := by decide +kernel
  have b3428 : edgeBlock 14 2039 4 0 := joinBlocks b3426 b3427
  have b3429 : edgeBlock 14 2039 4 16 := by decide +kernel
  have b3430 : edgeBlock 14 2039 5 0 := joinBlocks b3428 b3429
  have b3431 : edgeBlock 14 2039 5 32 := by decide +kernel
  have b3432 : edgeBlock 14 2039 6 0 := joinBlocks b3430 b3431
  have b3433 : edgeBlock 14 2039 6 64 := by decide +kernel
  have b3434 : edgeBlock 14 2039 7 0 := joinBlocks b3432 b3433
  have b3435 : edgeBlock 14 2039 7 128 := by decide +kernel
  have b3436 : edgeBlock 14 2039 8 0 := joinBlocks b3434 b3435
  have b3437 : edgeBlock 14 2039 8 256 := by decide +kernel
  have b3438 : edgeBlock 14 2039 9 0 := joinBlocks b3436 b3437
  have b3439 : edgeBlock 14 2039 9 512 := by decide +kernel
  exact ⟨b3438, b3439⟩

set_option maxHeartbeats 0 in
private theorem grp215 : edgeBlock 15 19 0 48 ∧ edgeBlock 13 6899 7 0 := by
  have b3440 : edgeBlock 14 2039 10 0 := joinBlocks grp214.1 grp214.2
  have b3441 : edgeBlock 14 2039 10 1024 := by decide +kernel
  have b3442 : edgeBlock 14 2039 11 0 := joinBlocks b3440 b3441
  have b3443 : edgeBlock 14 2039 11 2048 := by decide +kernel
  have b3444 : edgeBlock 14 2039 12 0 := joinBlocks b3442 b3443
  have b3445 : passed 15 2039 := fromEdges (by decide +kernel) b3444
  have b3446 : edgeBlock 15 19 0 48 := fromChild (p := 2039) (by decide +kernel) b3445
  have b3447 : edgeBlock 13 6899 3 0 := by decide +kernel
  have b3448 : edgeBlock 13 6899 3 8 := by decide +kernel
  have b3449 : edgeBlock 13 6899 4 0 := joinBlocks b3447 b3448
  have b3450 : edgeBlock 13 6899 4 16 := by decide +kernel
  have b3451 : edgeBlock 13 6899 5 0 := joinBlocks b3449 b3450
  have b3452 : edgeBlock 13 6899 5 32 := by decide +kernel
  have b3453 : edgeBlock 13 6899 6 0 := joinBlocks b3451 b3452
  have b3454 : edgeBlock 13 6899 6 64 := by decide +kernel
  have b3455 : edgeBlock 13 6899 7 0 := joinBlocks b3453 b3454
  exact ⟨b3446, b3455⟩

set_option maxHeartbeats 0 in
private theorem grp216 : edgeBlock 14 1327 2 0 := by
  have b3456 : edgeBlock 13 6899 7 128 := by decide +kernel
  have b3457 : edgeBlock 13 6899 8 0 := joinBlocks grp215.2 b3456
  have b3458 : edgeBlock 13 6899 8 256 := by decide +kernel
  have b3459 : edgeBlock 13 6899 9 0 := joinBlocks b3457 b3458
  have b3460 : edgeBlock 13 6899 9 512 := by decide +kernel
  have b3461 : edgeBlock 13 6899 10 0 := joinBlocks b3459 b3460
  have b3462 : edgeBlock 13 6899 10 1024 := by decide +kernel
  have b3463 : edgeBlock 13 6899 11 0 := joinBlocks b3461 b3462
  have b3464 : edgeBlock 13 6899 11 2048 := by decide +kernel
  have b3465 : edgeBlock 13 6899 12 0 := joinBlocks b3463 b3464
  have b3466 : passed 14 6899 := fromEdges (by decide +kernel) b3465
  have b3467 : edgeBlock 14 1327 0 0 := fromChild (p := 6899) (by decide +kernel) b3466
  have b3468 : edgeBlock 14 1327 0 1 := by decide +kernel
  have b3469 : edgeBlock 14 1327 1 0 := joinBlocks b3467 b3468
  have b3470 : edgeBlock 14 1327 1 2 := by decide +kernel
  have b3471 : edgeBlock 14 1327 2 0 := joinBlocks b3469 b3470
  exact b3471

set_option maxHeartbeats 0 in
private theorem grp217 : edgeBlock 14 1327 10 0 := by
  have b3472 : edgeBlock 14 1327 2 4 := by decide +kernel
  have b3473 : edgeBlock 14 1327 3 0 := joinBlocks grp216 b3472
  have b3474 : edgeBlock 14 1327 3 8 := by decide +kernel
  have b3475 : edgeBlock 14 1327 4 0 := joinBlocks b3473 b3474
  have b3476 : edgeBlock 14 1327 4 16 := by decide +kernel
  have b3477 : edgeBlock 14 1327 5 0 := joinBlocks b3475 b3476
  have b3478 : edgeBlock 14 1327 5 32 := by decide +kernel
  have b3479 : edgeBlock 14 1327 6 0 := joinBlocks b3477 b3478
  have b3480 : edgeBlock 14 1327 6 64 := by decide +kernel
  have b3481 : edgeBlock 14 1327 7 0 := joinBlocks b3479 b3480
  have b3482 : edgeBlock 14 1327 7 128 := by decide +kernel
  have b3483 : edgeBlock 14 1327 8 0 := joinBlocks b3481 b3482
  have b3484 : edgeBlock 14 1327 8 256 := by decide +kernel
  have b3485 : edgeBlock 14 1327 9 0 := joinBlocks b3483 b3484
  have b3486 : edgeBlock 14 1327 9 512 := by decide +kernel
  have b3487 : edgeBlock 14 1327 10 0 := joinBlocks b3485 b3486
  exact b3487

set_option maxHeartbeats 0 in
private theorem grp218 : passed 15 1327 ∧ edgeBlock 15 19 1 48 ∧ edgeBlock 15 19 0 50 ∧ edgeBlock 14 1151 0 0 ∧ edgeBlock 13 5087 8 0 := by
  have b3488 : edgeBlock 14 1327 10 1024 := by decide +kernel
  have b3489 : edgeBlock 14 1327 11 0 := joinBlocks grp217 b3488
  have b3490 : edgeBlock 14 1327 11 2048 := by decide +kernel
  have b3491 : edgeBlock 14 1327 12 0 := joinBlocks b3489 b3490
  have b3492 : passed 15 1327 := fromEdges (by decide +kernel) b3491
  have b3493 : edgeBlock 15 19 0 49 := fromChild (p := 1327) (by decide +kernel) b3492
  have b3494 : edgeBlock 15 19 1 48 := joinBlocks grp215.1 b3493
  have b3495 : edgeBlock 15 19 0 50 := by decide +kernel
  have b3496 : edgeBlock 14 1151 0 0 := by decide +kernel
  have b3497 : edgeBlock 13 5087 5 0 := by decide +kernel
  have b3498 : edgeBlock 13 5087 5 32 := by decide +kernel
  have b3499 : edgeBlock 13 5087 6 0 := joinBlocks b3497 b3498
  have b3500 : edgeBlock 13 5087 6 64 := by decide +kernel
  have b3501 : edgeBlock 13 5087 7 0 := joinBlocks b3499 b3500
  have b3502 : edgeBlock 13 5087 7 128 := by decide +kernel
  have b3503 : edgeBlock 13 5087 8 0 := joinBlocks b3501 b3502
  exact ⟨b3492, b3494, b3495, b3496, b3503⟩

set_option maxHeartbeats 0 in
private theorem grp219 : edgeBlock 14 1151 1 0 ∧ edgeBlock 14 1151 0 2 ∧ edgeBlock 13 11171 6 0 ∧ edgeBlock 13 11171 6 64 := by
  have b3504 : edgeBlock 13 5087 8 256 := by decide +kernel
  have b3505 : edgeBlock 13 5087 9 0 := joinBlocks grp218.2.2.2.2 b3504
  have b3506 : edgeBlock 13 5087 9 512 := by decide +kernel
  have b3507 : edgeBlock 13 5087 10 0 := joinBlocks b3505 b3506
  have b3508 : edgeBlock 13 5087 10 1024 := by decide +kernel
  have b3509 : edgeBlock 13 5087 11 0 := joinBlocks b3507 b3508
  have b3510 : edgeBlock 13 5087 11 2048 := by decide +kernel
  have b3511 : edgeBlock 13 5087 12 0 := joinBlocks b3509 b3510
  have b3512 : passed 14 5087 := fromEdges (by decide +kernel) b3511
  have b3513 : edgeBlock 14 1151 0 1 := fromChild (p := 5087) (by decide +kernel) b3512
  have b3514 : edgeBlock 14 1151 1 0 := joinBlocks grp218.2.2.2.1 b3513
  have b3515 : edgeBlock 14 1151 0 2 := by decide +kernel
  have b3516 : edgeBlock 13 11171 5 0 := by decide +kernel
  have b3517 : edgeBlock 13 11171 5 32 := by decide +kernel
  have b3518 : edgeBlock 13 11171 6 0 := joinBlocks b3516 b3517
  have b3519 : edgeBlock 13 11171 6 64 := by decide +kernel
  exact ⟨b3514, b3515, b3518, b3519⟩

set_option maxHeartbeats 0 in
private theorem grp220 : edgeBlock 14 1151 3 0 ∧ edgeBlock 14 1151 3 8 := by
  have b3520 : edgeBlock 13 11171 7 0 := joinBlocks grp219.2.2.1 grp219.2.2.2
  have b3521 : edgeBlock 13 11171 7 128 := by decide +kernel
  have b3522 : edgeBlock 13 11171 8 0 := joinBlocks b3520 b3521
  have b3523 : edgeBlock 13 11171 8 256 := by decide +kernel
  have b3524 : edgeBlock 13 11171 9 0 := joinBlocks b3522 b3523
  have b3525 : edgeBlock 13 11171 9 512 := by decide +kernel
  have b3526 : edgeBlock 13 11171 10 0 := joinBlocks b3524 b3525
  have b3527 : edgeBlock 13 11171 10 1024 := by decide +kernel
  have b3528 : edgeBlock 13 11171 11 0 := joinBlocks b3526 b3527
  have b3529 : passed 14 11171 := fromEdges (by decide +kernel) b3528
  have b3530 : edgeBlock 14 1151 0 3 := fromChild (p := 11171) (by decide +kernel) b3529
  have b3531 : edgeBlock 14 1151 1 2 := joinBlocks grp219.2.1 b3530
  have b3532 : edgeBlock 14 1151 2 0 := joinBlocks grp219.1 b3531
  have b3533 : edgeBlock 14 1151 2 4 := by decide +kernel
  have b3534 : edgeBlock 14 1151 3 0 := joinBlocks b3532 b3533
  have b3535 : edgeBlock 14 1151 3 8 := by decide +kernel
  exact ⟨b3534, b3535⟩

set_option maxHeartbeats 0 in
private theorem grp221 : edgeBlock 14 1151 11 0 ∧ edgeBlock 14 1151 11 2048 := by
  have b3536 : edgeBlock 14 1151 4 0 := joinBlocks grp220.1 grp220.2
  have b3537 : edgeBlock 14 1151 4 16 := by decide +kernel
  have b3538 : edgeBlock 14 1151 5 0 := joinBlocks b3536 b3537
  have b3539 : edgeBlock 14 1151 5 32 := by decide +kernel
  have b3540 : edgeBlock 14 1151 6 0 := joinBlocks b3538 b3539
  have b3541 : edgeBlock 14 1151 6 64 := by decide +kernel
  have b3542 : edgeBlock 14 1151 7 0 := joinBlocks b3540 b3541
  have b3543 : edgeBlock 14 1151 7 128 := by decide +kernel
  have b3544 : edgeBlock 14 1151 8 0 := joinBlocks b3542 b3543
  have b3545 : edgeBlock 14 1151 8 256 := by decide +kernel
  have b3546 : edgeBlock 14 1151 9 0 := joinBlocks b3544 b3545
  have b3547 : edgeBlock 14 1151 9 512 := by decide +kernel
  have b3548 : edgeBlock 14 1151 10 0 := joinBlocks b3546 b3547
  have b3549 : edgeBlock 14 1151 10 1024 := by decide +kernel
  have b3550 : edgeBlock 14 1151 11 0 := joinBlocks b3548 b3549
  have b3551 : edgeBlock 14 1151 11 2048 := by decide +kernel
  exact ⟨b3550, b3551⟩

set_option maxHeartbeats 0 in
private theorem grp222 : edgeBlock 15 19 3 48 ∧ edgeBlock 15 19 2 56 ∧ edgeBlock 15 19 1 60 ∧ edgeBlock 15 19 0 62 ∧ edgeBlock 14 2521 5 0 ∧ edgeBlock 14 2521 5 32 := by
  have b3552 : edgeBlock 14 1151 12 0 := joinBlocks grp221.1 grp221.2
  have b3553 : passed 15 1151 := fromEdges (by decide +kernel) b3552
  have b3554 : edgeBlock 15 19 0 51 := fromChild (p := 1151) (by decide +kernel) b3553
  have b3555 : edgeBlock 15 19 1 50 := joinBlocks grp218.2.2.1 b3554
  have b3556 : edgeBlock 15 19 2 48 := joinBlocks grp218.2.1 b3555
  have b3557 : edgeBlock 15 19 2 52 := by decide +kernel
  have b3558 : edgeBlock 15 19 3 48 := joinBlocks b3556 b3557
  have b3559 : edgeBlock 15 19 2 56 := by decide +kernel
  have b3560 : edgeBlock 15 19 1 60 := by decide +kernel
  have b3561 : edgeBlock 15 19 0 62 := by decide +kernel
  have b3562 : edgeBlock 14 2521 3 0 := by decide +kernel
  have b3563 : edgeBlock 14 2521 3 8 := by decide +kernel
  have b3564 : edgeBlock 14 2521 4 0 := joinBlocks b3562 b3563
  have b3565 : edgeBlock 14 2521 4 16 := by decide +kernel
  have b3566 : edgeBlock 14 2521 5 0 := joinBlocks b3564 b3565
  have b3567 : edgeBlock 14 2521 5 32 := by decide +kernel
  exact ⟨b3558, b3559, b3560, b3561, b3566, b3567⟩

set_option maxHeartbeats 0 in
private theorem grp223 : edgeBlock 15 19 3 56 := by
  have b3568 : edgeBlock 14 2521 6 0 := joinBlocks grp222.2.2.2.2.1 grp222.2.2.2.2.2
  have b3569 : edgeBlock 14 2521 6 64 := by decide +kernel
  have b3570 : edgeBlock 14 2521 7 0 := joinBlocks b3568 b3569
  have b3571 : edgeBlock 14 2521 7 128 := by decide +kernel
  have b3572 : edgeBlock 14 2521 8 0 := joinBlocks b3570 b3571
  have b3573 : edgeBlock 14 2521 8 256 := by decide +kernel
  have b3574 : edgeBlock 14 2521 9 0 := joinBlocks b3572 b3573
  have b3575 : edgeBlock 14 2521 9 512 := by decide +kernel
  have b3576 : edgeBlock 14 2521 10 0 := joinBlocks b3574 b3575
  have b3577 : edgeBlock 14 2521 10 1024 := by decide +kernel
  have b3578 : edgeBlock 14 2521 11 0 := joinBlocks b3576 b3577
  have b3579 : passed 15 2521 := fromEdges (by decide +kernel) b3578
  have b3580 : edgeBlock 15 19 0 63 := fromChild (p := 2521) (by decide +kernel) b3579
  have b3581 : edgeBlock 15 19 1 62 := joinBlocks grp222.2.2.2.1 b3580
  have b3582 : edgeBlock 15 19 2 60 := joinBlocks grp222.2.2.1 b3581
  have b3583 : edgeBlock 15 19 3 56 := joinBlocks grp222.2.1 b3582
  exact b3583

set_option maxHeartbeats 0 in
private theorem grp224 : edgeBlock 15 19 6 0 ∧ edgeBlock 15 19 1 64 ∧ edgeBlock 15 19 0 66 ∧ edgeBlock 13 10037 9 0 := by
  have b3584 : edgeBlock 15 19 4 48 := joinBlocks grp222.1 grp223
  have b3585 : edgeBlock 15 19 5 32 := joinBlocks grp212.1 b3584
  have b3586 : edgeBlock 15 19 6 0 := joinBlocks grp203.1 b3585
  have b3587 : edgeBlock 15 19 1 64 := by decide +kernel
  have b3588 : edgeBlock 15 19 0 66 := by decide +kernel
  have b3589 : edgeBlock 13 10037 4 0 := by decide +kernel
  have b3590 : edgeBlock 13 10037 4 16 := by decide +kernel
  have b3591 : edgeBlock 13 10037 5 0 := joinBlocks b3589 b3590
  have b3592 : edgeBlock 13 10037 5 32 := by decide +kernel
  have b3593 : edgeBlock 13 10037 6 0 := joinBlocks b3591 b3592
  have b3594 : edgeBlock 13 10037 6 64 := by decide +kernel
  have b3595 : edgeBlock 13 10037 7 0 := joinBlocks b3593 b3594
  have b3596 : edgeBlock 13 10037 7 128 := by decide +kernel
  have b3597 : edgeBlock 13 10037 8 0 := joinBlocks b3595 b3596
  have b3598 : edgeBlock 13 10037 8 256 := by decide +kernel
  have b3599 : edgeBlock 13 10037 9 0 := joinBlocks b3597 b3598
  exact ⟨b3586, b3587, b3588, b3599⟩

set_option maxHeartbeats 0 in
private theorem grp225 : edgeBlock 14 2213 5 0 := by
  have b3600 : edgeBlock 13 10037 9 512 := by decide +kernel
  have b3601 : edgeBlock 13 10037 10 0 := joinBlocks grp224.2.2.2 b3600
  have b3602 : edgeBlock 13 10037 10 1024 := by decide +kernel
  have b3603 : edgeBlock 13 10037 11 0 := joinBlocks b3601 b3602
  have b3604 : passed 14 10037 := fromEdges (by decide +kernel) b3603
  have b3605 : edgeBlock 14 2213 0 0 := fromChild (p := 10037) (by decide +kernel) b3604
  have b3606 : edgeBlock 14 2213 0 1 := by decide +kernel
  have b3607 : edgeBlock 14 2213 1 0 := joinBlocks b3605 b3606
  have b3608 : edgeBlock 14 2213 1 2 := by decide +kernel
  have b3609 : edgeBlock 14 2213 2 0 := joinBlocks b3607 b3608
  have b3610 : edgeBlock 14 2213 2 4 := by decide +kernel
  have b3611 : edgeBlock 14 2213 3 0 := joinBlocks b3609 b3610
  have b3612 : edgeBlock 14 2213 3 8 := by decide +kernel
  have b3613 : edgeBlock 14 2213 4 0 := joinBlocks b3611 b3612
  have b3614 : edgeBlock 14 2213 4 16 := by decide +kernel
  have b3615 : edgeBlock 14 2213 5 0 := joinBlocks b3613 b3614
  exact b3615

set_option maxHeartbeats 0 in
private theorem grp226 : passed 15 2213 ∧ edgeBlock 15 19 2 64 := by
  have b3616 : edgeBlock 14 2213 5 32 := by decide +kernel
  have b3617 : edgeBlock 14 2213 6 0 := joinBlocks grp225 b3616
  have b3618 : edgeBlock 14 2213 6 64 := by decide +kernel
  have b3619 : edgeBlock 14 2213 7 0 := joinBlocks b3617 b3618
  have b3620 : edgeBlock 14 2213 7 128 := by decide +kernel
  have b3621 : edgeBlock 14 2213 8 0 := joinBlocks b3619 b3620
  have b3622 : edgeBlock 14 2213 8 256 := by decide +kernel
  have b3623 : edgeBlock 14 2213 9 0 := joinBlocks b3621 b3622
  have b3624 : edgeBlock 14 2213 9 512 := by decide +kernel
  have b3625 : edgeBlock 14 2213 10 0 := joinBlocks b3623 b3624
  have b3626 : edgeBlock 14 2213 10 1024 := by decide +kernel
  have b3627 : edgeBlock 14 2213 11 0 := joinBlocks b3625 b3626
  have b3628 : passed 15 2213 := fromEdges (by decide +kernel) b3627
  have b3629 : edgeBlock 15 19 0 67 := fromChild (p := 2213) (by decide +kernel) b3628
  have b3630 : edgeBlock 15 19 1 66 := joinBlocks grp224.2.2.1 b3629
  have b3631 : edgeBlock 15 19 2 64 := joinBlocks grp224.2.1 b3630
  exact ⟨b3628, b3631⟩

set_option maxHeartbeats 0 in
private theorem grp227 : edgeBlock 15 19 4 64 ∧ edgeBlock 15 19 0 80 ∧ edgeBlock 14 2659 4 0 := by
  have b3632 : edgeBlock 15 19 2 68 := by decide +kernel
  have b3633 : edgeBlock 15 19 3 64 := joinBlocks grp226.2 b3632
  have b3634 : edgeBlock 15 19 2 72 := by decide +kernel
  have b3635 : edgeBlock 15 19 2 76 := by decide +kernel
  have b3636 : edgeBlock 15 19 3 72 := joinBlocks b3634 b3635
  have b3637 : edgeBlock 15 19 4 64 := joinBlocks b3633 b3636
  have b3638 : edgeBlock 15 19 0 80 := by decide +kernel
  have b3639 : edgeBlock 14 2659 0 0 := by decide +kernel
  have b3640 : edgeBlock 14 2659 0 1 := by decide +kernel
  have b3641 : edgeBlock 14 2659 1 0 := joinBlocks b3639 b3640
  have b3642 : edgeBlock 14 2659 1 2 := by decide +kernel
  have b3643 : edgeBlock 14 2659 2 0 := joinBlocks b3641 b3642
  have b3644 : edgeBlock 14 2659 2 4 := by decide +kernel
  have b3645 : edgeBlock 14 2659 3 0 := joinBlocks b3643 b3644
  have b3646 : edgeBlock 14 2659 3 8 := by decide +kernel
  have b3647 : edgeBlock 14 2659 4 0 := joinBlocks b3645 b3646
  exact ⟨b3637, b3638, b3647⟩

set_option maxHeartbeats 0 in
private theorem grp228 : edgeBlock 15 19 0 81 := by
  have b3648 : edgeBlock 14 2659 4 16 := by decide +kernel
  have b3649 : edgeBlock 14 2659 5 0 := joinBlocks grp227.2.2 b3648
  have b3650 : edgeBlock 14 2659 5 32 := by decide +kernel
  have b3651 : edgeBlock 14 2659 6 0 := joinBlocks b3649 b3650
  have b3652 : edgeBlock 14 2659 6 64 := by decide +kernel
  have b3653 : edgeBlock 14 2659 7 0 := joinBlocks b3651 b3652
  have b3654 : edgeBlock 14 2659 7 128 := by decide +kernel
  have b3655 : edgeBlock 14 2659 8 0 := joinBlocks b3653 b3654
  have b3656 : edgeBlock 14 2659 8 256 := by decide +kernel
  have b3657 : edgeBlock 14 2659 9 0 := joinBlocks b3655 b3656
  have b3658 : edgeBlock 14 2659 9 512 := by decide +kernel
  have b3659 : edgeBlock 14 2659 10 0 := joinBlocks b3657 b3658
  have b3660 : edgeBlock 14 2659 10 1024 := by decide +kernel
  have b3661 : edgeBlock 14 2659 11 0 := joinBlocks b3659 b3660
  have b3662 : passed 15 2659 := fromEdges (by decide +kernel) b3661
  have b3663 : edgeBlock 15 19 0 81 := fromChild (p := 2659) (by decide +kernel) b3662
  exact b3663

set_option maxHeartbeats 0 in
private theorem grp229 : edgeBlock 15 19 2 80 ∧ edgeBlock 15 19 1 84 ∧ edgeBlock 15 19 0 86 ∧ edgeBlock 14 2347 5 0 := by
  have b3664 : edgeBlock 15 19 1 80 := joinBlocks grp227.2.1 grp228
  have b3665 : edgeBlock 14 3347 9 0 := by decide +kernel
  have b3666 : edgeBlock 14 3347 9 512 := by decide +kernel
  have b3667 : edgeBlock 14 3347 10 0 := joinBlocks b3665 b3666
  have b3668 : edgeBlock 14 3347 10 1024 := by decide +kernel
  have b3669 : edgeBlock 14 3347 11 0 := joinBlocks b3667 b3668
  have b3670 : passed 15 3347 := fromEdges (by decide +kernel) b3669
  have b3671 : edgeBlock 15 19 0 82 := fromChild (p := 3347) (by decide +kernel) b3670
  have b3672 : edgeBlock 15 19 0 83 := by decide +kernel
  have b3673 : edgeBlock 15 19 1 82 := joinBlocks b3671 b3672
  have b3674 : edgeBlock 15 19 2 80 := joinBlocks b3664 b3673
  have b3675 : edgeBlock 15 19 1 84 := by decide +kernel
  have b3676 : edgeBlock 15 19 0 86 := by decide +kernel
  have b3677 : edgeBlock 14 2347 4 0 := by decide +kernel
  have b3678 : edgeBlock 14 2347 4 16 := by decide +kernel
  have b3679 : edgeBlock 14 2347 5 0 := joinBlocks b3677 b3678
  exact ⟨b3674, b3675, b3676, b3679⟩

set_option maxHeartbeats 0 in
private theorem grp230 : passed 15 2347 ∧ edgeBlock 15 19 2 84 := by
  have b3680 : edgeBlock 14 2347 5 32 := by decide +kernel
  have b3681 : edgeBlock 14 2347 6 0 := joinBlocks grp229.2.2.2 b3680
  have b3682 : edgeBlock 14 2347 6 64 := by decide +kernel
  have b3683 : edgeBlock 14 2347 7 0 := joinBlocks b3681 b3682
  have b3684 : edgeBlock 14 2347 7 128 := by decide +kernel
  have b3685 : edgeBlock 14 2347 8 0 := joinBlocks b3683 b3684
  have b3686 : edgeBlock 14 2347 8 256 := by decide +kernel
  have b3687 : edgeBlock 14 2347 9 0 := joinBlocks b3685 b3686
  have b3688 : edgeBlock 14 2347 9 512 := by decide +kernel
  have b3689 : edgeBlock 14 2347 10 0 := joinBlocks b3687 b3688
  have b3690 : edgeBlock 14 2347 10 1024 := by decide +kernel
  have b3691 : edgeBlock 14 2347 11 0 := joinBlocks b3689 b3690
  have b3692 : passed 15 2347 := fromEdges (by decide +kernel) b3691
  have b3693 : edgeBlock 15 19 0 87 := fromChild (p := 2347) (by decide +kernel) b3692
  have b3694 : edgeBlock 15 19 1 86 := joinBlocks grp229.2.2.1 b3693
  have b3695 : edgeBlock 15 19 2 84 := joinBlocks grp229.2.1 b3694
  exact ⟨b3692, b3695⟩

set_option maxHeartbeats 0 in
private theorem grp231 : edgeBlock 15 19 5 64 ∧ edgeBlock 15 19 4 96 ∧ edgeBlock 15 19 3 112 := by
  have b3696 : edgeBlock 15 19 3 80 := joinBlocks grp229.1 grp230.2
  have b3697 : edgeBlock 15 19 1 88 := by decide +kernel
  have b3698 : edgeBlock 15 19 1 90 := by decide +kernel
  have b3699 : edgeBlock 15 19 2 88 := joinBlocks b3697 b3698
  have b3700 : edgeBlock 15 19 2 92 := by decide +kernel
  have b3701 : edgeBlock 15 19 3 88 := joinBlocks b3699 b3700
  have b3702 : edgeBlock 15 19 4 80 := joinBlocks b3696 b3701
  have b3703 : edgeBlock 15 19 5 64 := joinBlocks grp227.1 b3702
  have b3704 : edgeBlock 15 19 4 96 := by decide +kernel
  have b3705 : edgeBlock 15 19 1 112 := by decide +kernel
  have b3706 : edgeBlock 15 19 0 114 := by decide +kernel
  have b3707 : edgeBlock 15 19 0 115 := by decide +kernel
  have b3708 : edgeBlock 15 19 1 114 := joinBlocks b3706 b3707
  have b3709 : edgeBlock 15 19 2 112 := joinBlocks b3705 b3708
  have b3710 : edgeBlock 15 19 2 116 := by decide +kernel
  have b3711 : edgeBlock 15 19 3 112 := joinBlocks b3709 b3710
  exact ⟨b3703, b3704, b3711⟩

set_option maxHeartbeats 0 in
private theorem grp232 : edgeBlock 15 19 7 0 ∧ edgeBlock 15 19 4 128 ∧ edgeBlock 15 19 3 144 ∧ edgeBlock 15 19 3 152 := by
  have b3712 : edgeBlock 15 19 3 120 := by decide +kernel
  have b3713 : edgeBlock 15 19 4 112 := joinBlocks grp231.2.2 b3712
  have b3714 : edgeBlock 15 19 5 96 := joinBlocks grp231.2.1 b3713
  have b3715 : edgeBlock 15 19 6 64 := joinBlocks grp231.1 b3714
  have b3716 : edgeBlock 15 19 7 0 := joinBlocks grp224.1 b3715
  have b3717 : edgeBlock 15 19 3 128 := by decide +kernel
  have b3718 : edgeBlock 15 19 3 136 := by decide +kernel
  have b3719 : edgeBlock 15 19 4 128 := joinBlocks b3717 b3718
  have b3720 : edgeBlock 15 19 3 144 := by decide +kernel
  have b3721 : edgeBlock 15 19 2 152 := by decide +kernel
  have b3722 : edgeBlock 15 19 0 156 := by decide +kernel
  have b3723 : edgeBlock 15 19 0 157 := by decide +kernel
  have b3724 : edgeBlock 15 19 1 156 := joinBlocks b3722 b3723
  have b3725 : edgeBlock 15 19 1 158 := by decide +kernel
  have b3726 : edgeBlock 15 19 2 156 := joinBlocks b3724 b3725
  have b3727 : edgeBlock 15 19 3 152 := joinBlocks b3721 b3726
  exact ⟨b3716, b3719, b3720, b3727⟩

set_option maxHeartbeats 0 in
private theorem grp233 : edgeBlock 15 19 5 128 ∧ edgeBlock 15 19 4 160 ∧ edgeBlock 15 19 3 176 ∧ edgeBlock 15 19 1 184 ∧ edgeBlock 15 19 0 186 ∧ edgeBlock 13 25253 9 0 ∧ edgeBlock 13 25253 9 512 := by
  have b3728 : edgeBlock 15 19 4 144 := joinBlocks grp232.2.2.1 grp232.2.2.2
  have b3729 : edgeBlock 15 19 5 128 := joinBlocks grp232.2.1 b3728
  have b3730 : edgeBlock 15 19 3 160 := by decide +kernel
  have b3731 : edgeBlock 15 19 2 168 := by decide +kernel
  have b3732 : edgeBlock 15 19 2 172 := by decide +kernel
  have b3733 : edgeBlock 15 19 3 168 := joinBlocks b3731 b3732
  have b3734 : edgeBlock 15 19 4 160 := joinBlocks b3730 b3733
  have b3735 : edgeBlock 15 19 2 176 := by decide +kernel
  have b3736 : edgeBlock 15 19 2 180 := by decide +kernel
  have b3737 : edgeBlock 15 19 3 176 := joinBlocks b3735 b3736
  have b3738 : edgeBlock 15 19 1 184 := by decide +kernel
  have b3739 : edgeBlock 15 19 0 186 := by decide +kernel
  have b3740 : edgeBlock 13 25253 8 0 := by decide +kernel
  have b3741 : edgeBlock 13 25253 8 256 := by decide +kernel
  have b3742 : edgeBlock 13 25253 9 0 := joinBlocks b3740 b3741
  have b3743 : edgeBlock 13 25253 9 512 := by decide +kernel
  exact ⟨b3729, b3734, b3737, b3738, b3739, b3742, b3743⟩

set_option maxHeartbeats 0 in
private theorem grp234 : edgeBlock 14 4231 6 0 ∧ edgeBlock 14 4231 6 64 := by
  have b3744 : edgeBlock 13 25253 10 0 := joinBlocks grp233.2.2.2.2.2.1 grp233.2.2.2.2.2.2
  have b3745 : passed 14 25253 := fromEdges (by decide +kernel) b3744
  have b3746 : edgeBlock 14 4231 0 0 := fromChild (p := 25253) (by decide +kernel) b3745
  have b3747 : edgeBlock 14 4231 0 1 := by decide +kernel
  have b3748 : edgeBlock 14 4231 1 0 := joinBlocks b3746 b3747
  have b3749 : edgeBlock 14 4231 1 2 := by decide +kernel
  have b3750 : edgeBlock 14 4231 2 0 := joinBlocks b3748 b3749
  have b3751 : edgeBlock 14 4231 2 4 := by decide +kernel
  have b3752 : edgeBlock 14 4231 3 0 := joinBlocks b3750 b3751
  have b3753 : edgeBlock 14 4231 3 8 := by decide +kernel
  have b3754 : edgeBlock 14 4231 4 0 := joinBlocks b3752 b3753
  have b3755 : edgeBlock 14 4231 4 16 := by decide +kernel
  have b3756 : edgeBlock 14 4231 5 0 := joinBlocks b3754 b3755
  have b3757 : edgeBlock 14 4231 5 32 := by decide +kernel
  have b3758 : edgeBlock 14 4231 6 0 := joinBlocks b3756 b3757
  have b3759 : edgeBlock 14 4231 6 64 := by decide +kernel
  exact ⟨b3758, b3759⟩

set_option maxHeartbeats 0 in
private theorem grp235 : passed 15 4231 ∧ edgeBlock 15 19 6 128 := by
  have b3760 : edgeBlock 14 4231 7 0 := joinBlocks grp234.1 grp234.2
  have b3761 : edgeBlock 14 4231 7 128 := by decide +kernel
  have b3762 : edgeBlock 14 4231 8 0 := joinBlocks b3760 b3761
  have b3763 : edgeBlock 14 4231 8 256 := by decide +kernel
  have b3764 : edgeBlock 14 4231 9 0 := joinBlocks b3762 b3763
  have b3765 : edgeBlock 14 4231 9 512 := by decide +kernel
  have b3766 : edgeBlock 14 4231 10 0 := joinBlocks b3764 b3765
  have b3767 : passed 15 4231 := fromEdges (by decide +kernel) b3766
  have b3768 : edgeBlock 15 19 0 187 := fromChild (p := 4231) (by decide +kernel) b3767
  have b3769 : edgeBlock 15 19 1 186 := joinBlocks grp233.2.2.2.2.1 b3768
  have b3770 : edgeBlock 15 19 2 184 := joinBlocks grp233.2.2.2.1 b3769
  have b3771 : edgeBlock 15 19 2 188 := by decide +kernel
  have b3772 : edgeBlock 15 19 3 184 := joinBlocks b3770 b3771
  have b3773 : edgeBlock 15 19 4 176 := joinBlocks grp233.2.2.1 b3772
  have b3774 : edgeBlock 15 19 5 160 := joinBlocks grp233.2.1 b3773
  have b3775 : edgeBlock 15 19 6 128 := joinBlocks grp233.1 b3774
  exact ⟨b3767, b3775⟩

set_option maxHeartbeats 0 in
private theorem grp236 : edgeBlock 15 19 5 192 ∧ edgeBlock 15 19 4 224 := by
  have b3776 : edgeBlock 15 19 2 192 := by decide +kernel
  have b3777 : edgeBlock 15 19 1 196 := by decide +kernel
  have b3778 : edgeBlock 15 19 1 198 := by decide +kernel
  have b3779 : edgeBlock 15 19 2 196 := joinBlocks b3777 b3778
  have b3780 : edgeBlock 15 19 3 192 := joinBlocks b3776 b3779
  have b3781 : edgeBlock 15 19 2 200 := by decide +kernel
  have b3782 : edgeBlock 15 19 2 204 := by decide +kernel
  have b3783 : edgeBlock 15 19 3 200 := joinBlocks b3781 b3782
  have b3784 : edgeBlock 15 19 4 192 := joinBlocks b3780 b3783
  have b3785 : edgeBlock 15 19 2 208 := by decide +kernel
  have b3786 : edgeBlock 15 19 2 212 := by decide +kernel
  have b3787 : edgeBlock 15 19 3 208 := joinBlocks b3785 b3786
  have b3788 : edgeBlock 15 19 3 216 := by decide +kernel
  have b3789 : edgeBlock 15 19 4 208 := joinBlocks b3787 b3788
  have b3790 : edgeBlock 15 19 5 192 := joinBlocks b3784 b3789
  have b3791 : edgeBlock 15 19 4 224 := by decide +kernel
  exact ⟨b3790, b3791⟩

set_option maxHeartbeats 0 in
private theorem grp237 : edgeBlock 15 19 8 0 ∧ edgeBlock 15 19 6 256 ∧ edgeBlock 15 19 5 320 ∧ edgeBlock 15 19 5 352 := by
  have b3792 : edgeBlock 15 19 4 240 := by decide +kernel
  have b3793 : edgeBlock 15 19 5 224 := joinBlocks grp236.2 b3792
  have b3794 : edgeBlock 15 19 6 192 := joinBlocks grp236.1 b3793
  have b3795 : edgeBlock 15 19 7 128 := joinBlocks grp235.2 b3794
  have b3796 : edgeBlock 15 19 8 0 := joinBlocks grp232.1 b3795
  have b3797 : edgeBlock 15 19 5 256 := by decide +kernel
  have b3798 : edgeBlock 15 19 3 288 := by decide +kernel
  have b3799 : edgeBlock 15 19 3 296 := by decide +kernel
  have b3800 : edgeBlock 15 19 4 288 := joinBlocks b3798 b3799
  have b3801 : edgeBlock 15 19 4 304 := by decide +kernel
  have b3802 : edgeBlock 15 19 5 288 := joinBlocks b3800 b3801
  have b3803 : edgeBlock 15 19 6 256 := joinBlocks b3797 b3802
  have b3804 : edgeBlock 15 19 5 320 := by decide +kernel
  have b3805 : edgeBlock 15 19 4 352 := by decide +kernel
  have b3806 : edgeBlock 15 19 4 368 := by decide +kernel
  have b3807 : edgeBlock 15 19 5 352 := joinBlocks b3805 b3806
  exact ⟨b3796, b3803, b3804, b3807⟩

set_option maxHeartbeats 0 in
private theorem grp238 : edgeBlock 15 19 8 256 := by
  have b3808 : edgeBlock 15 19 6 320 := joinBlocks grp237.2.2.1 grp237.2.2.2
  have b3809 : edgeBlock 15 19 7 256 := joinBlocks grp237.2.1 b3808
  have b3810 : edgeBlock 15 19 4 384 := by decide +kernel
  have b3811 : edgeBlock 15 19 3 400 := by decide +kernel
  have b3812 : edgeBlock 15 19 3 408 := by decide +kernel
  have b3813 : edgeBlock 15 19 4 400 := joinBlocks b3811 b3812
  have b3814 : edgeBlock 15 19 5 384 := joinBlocks b3810 b3813
  have b3815 : edgeBlock 15 19 4 416 := by decide +kernel
  have b3816 : edgeBlock 15 19 4 432 := by decide +kernel
  have b3817 : edgeBlock 15 19 5 416 := joinBlocks b3815 b3816
  have b3818 : edgeBlock 15 19 6 384 := joinBlocks b3814 b3817
  have b3819 : edgeBlock 15 19 5 448 := by decide +kernel
  have b3820 : edgeBlock 15 19 5 480 := by decide +kernel
  have b3821 : edgeBlock 15 19 6 448 := joinBlocks b3819 b3820
  have b3822 : edgeBlock 15 19 7 384 := joinBlocks b3818 b3821
  have b3823 : edgeBlock 15 19 8 256 := joinBlocks b3809 b3822
  exact b3823

set_option maxHeartbeats 0 in
private theorem grp239 : edgeBlock 15 19 9 0 ∧ edgeBlock 15 19 8 512 ∧ edgeBlock 15 19 6 768 ∧ edgeBlock 15 19 6 832 := by
  have b3824 : edgeBlock 15 19 9 0 := joinBlocks grp237.1 grp238
  have b3825 : edgeBlock 15 19 6 512 := by decide +kernel
  have b3826 : edgeBlock 15 19 4 576 := by decide +kernel
  have b3827 : edgeBlock 15 19 4 592 := by decide +kernel
  have b3828 : edgeBlock 15 19 5 576 := joinBlocks b3826 b3827
  have b3829 : edgeBlock 15 19 5 608 := by decide +kernel
  have b3830 : edgeBlock 15 19 6 576 := joinBlocks b3828 b3829
  have b3831 : edgeBlock 15 19 7 512 := joinBlocks b3825 b3830
  have b3832 : edgeBlock 15 19 6 640 := by decide +kernel
  have b3833 : edgeBlock 15 19 5 704 := by decide +kernel
  have b3834 : edgeBlock 15 19 5 736 := by decide +kernel
  have b3835 : edgeBlock 15 19 6 704 := joinBlocks b3833 b3834
  have b3836 : edgeBlock 15 19 7 640 := joinBlocks b3832 b3835
  have b3837 : edgeBlock 15 19 8 512 := joinBlocks b3831 b3836
  have b3838 : edgeBlock 15 19 6 768 := by decide +kernel
  have b3839 : edgeBlock 15 19 6 832 := by decide +kernel
  exact ⟨b3824, b3837, b3838, b3839⟩

set_option maxHeartbeats 0 in
private theorem grp240 : edgeBlock 15 19 10 0 ∧ edgeBlock 15 19 9 1024 ∧ edgeBlock 15 19 8 1536 ∧ edgeBlock 15 19 8 1792 := by
  have b3840 : edgeBlock 15 19 7 768 := joinBlocks grp239.2.2.1 grp239.2.2.2
  have b3841 : edgeBlock 15 19 7 896 := by decide +kernel
  have b3842 : edgeBlock 15 19 8 768 := joinBlocks b3840 b3841
  have b3843 : edgeBlock 15 19 9 512 := joinBlocks grp239.2.1 b3842
  have b3844 : edgeBlock 15 19 10 0 := joinBlocks grp239.1 b3843
  have b3845 : edgeBlock 15 19 7 1024 := by decide +kernel
  have b3846 : edgeBlock 15 19 7 1152 := by decide +kernel
  have b3847 : edgeBlock 15 19 8 1024 := joinBlocks b3845 b3846
  have b3848 : edgeBlock 15 19 7 1280 := by decide +kernel
  have b3849 : edgeBlock 15 19 7 1408 := by decide +kernel
  have b3850 : edgeBlock 15 19 8 1280 := joinBlocks b3848 b3849
  have b3851 : edgeBlock 15 19 9 1024 := joinBlocks b3847 b3850
  have b3852 : edgeBlock 15 19 7 1536 := by decide +kernel
  have b3853 : edgeBlock 15 19 7 1664 := by decide +kernel
  have b3854 : edgeBlock 15 19 8 1536 := joinBlocks b3852 b3853
  have b3855 : edgeBlock 15 19 8 1792 := by decide +kernel
  exact ⟨b3844, b3851, b3854, b3855⟩

set_option maxHeartbeats 0 in
private theorem grp241 : edgeBlock 15 19 12 0 ∧ edgeBlock 15 19 10 4096 := by
  have b3856 : edgeBlock 15 19 9 1536 := joinBlocks grp240.2.2.1 grp240.2.2.2
  have b3857 : edgeBlock 15 19 10 1024 := joinBlocks grp240.2.1 b3856
  have b3858 : edgeBlock 15 19 11 0 := joinBlocks grp240.1 b3857
  have b3859 : edgeBlock 15 19 8 2048 := by decide +kernel
  have b3860 : edgeBlock 15 19 8 2304 := by decide +kernel
  have b3861 : edgeBlock 15 19 9 2048 := joinBlocks b3859 b3860
  have b3862 : edgeBlock 15 19 8 2560 := by decide +kernel
  have b3863 : edgeBlock 15 19 8 2816 := by decide +kernel
  have b3864 : edgeBlock 15 19 9 2560 := joinBlocks b3862 b3863
  have b3865 : edgeBlock 15 19 10 2048 := joinBlocks b3861 b3864
  have b3866 : edgeBlock 15 19 9 3072 := by decide +kernel
  have b3867 : edgeBlock 15 19 9 3584 := by decide +kernel
  have b3868 : edgeBlock 15 19 10 3072 := joinBlocks b3866 b3867
  have b3869 : edgeBlock 15 19 11 2048 := joinBlocks b3865 b3868
  have b3870 : edgeBlock 15 19 12 0 := joinBlocks b3858 b3869
  have b3871 : edgeBlock 15 19 10 4096 := by decide +kernel
  exact ⟨b3870, b3871⟩

set_option maxHeartbeats 0 in
private theorem grp242 : edgeBlock 15 19 14 0 ∧ edgeBlock 15 19 12 16384 := by
  have b3872 : edgeBlock 15 19 10 5120 := by decide +kernel
  have b3873 : edgeBlock 15 19 11 4096 := joinBlocks grp241.2 b3872
  have b3874 : edgeBlock 15 19 10 6144 := by decide +kernel
  have b3875 : edgeBlock 15 19 10 7168 := by decide +kernel
  have b3876 : edgeBlock 15 19 11 6144 := joinBlocks b3874 b3875
  have b3877 : edgeBlock 15 19 12 4096 := joinBlocks b3873 b3876
  have b3878 : edgeBlock 15 19 13 0 := joinBlocks grp241.1 b3877
  have b3879 : edgeBlock 15 19 11 8192 := by decide +kernel
  have b3880 : edgeBlock 15 19 11 10240 := by decide +kernel
  have b3881 : edgeBlock 15 19 12 8192 := joinBlocks b3879 b3880
  have b3882 : edgeBlock 15 19 11 12288 := by decide +kernel
  have b3883 : edgeBlock 15 19 11 14336 := by decide +kernel
  have b3884 : edgeBlock 15 19 12 12288 := joinBlocks b3882 b3883
  have b3885 : edgeBlock 15 19 13 8192 := joinBlocks b3881 b3884
  have b3886 : edgeBlock 15 19 14 0 := joinBlocks b3878 b3885
  have b3887 : edgeBlock 15 19 12 16384 := by decide +kernel
  exact ⟨b3886, b3887⟩

set_option maxHeartbeats 0 in
private theorem grp243 : edgeBlock 15 19 15 0 ∧ edgeBlock 15 19 14 32768 ∧ edgeBlock 15 19 13 49152 ∧ edgeBlock 15 19 13 57344 := by
  have b3888 : edgeBlock 15 19 12 20480 := by decide +kernel
  have b3889 : edgeBlock 15 19 13 16384 := joinBlocks grp242.2 b3888
  have b3890 : edgeBlock 15 19 12 24576 := by decide +kernel
  have b3891 : edgeBlock 15 19 12 28672 := by decide +kernel
  have b3892 : edgeBlock 15 19 13 24576 := joinBlocks b3890 b3891
  have b3893 : edgeBlock 15 19 14 16384 := joinBlocks b3889 b3892
  have b3894 : edgeBlock 15 19 15 0 := joinBlocks grp242.1 b3893
  have b3895 : edgeBlock 15 19 12 32768 := by decide +kernel
  have b3896 : edgeBlock 15 19 12 36864 := by decide +kernel
  have b3897 : edgeBlock 15 19 13 32768 := joinBlocks b3895 b3896
  have b3898 : edgeBlock 15 19 12 40960 := by decide +kernel
  have b3899 : edgeBlock 15 19 12 45056 := by decide +kernel
  have b3900 : edgeBlock 15 19 13 40960 := joinBlocks b3898 b3899
  have b3901 : edgeBlock 15 19 14 32768 := joinBlocks b3897 b3900
  have b3902 : edgeBlock 15 19 13 49152 := by decide +kernel
  have b3903 : edgeBlock 15 19 13 57344 := by decide +kernel
  exact ⟨b3894, b3901, b3902, b3903⟩

set_option maxHeartbeats 0 in
private theorem grp244 : seedBlock 4 0 ∧ seedBlock 2 16 ∧ edgeBlock 14 457 1 0 ∧ edgeBlock 14 457 0 2 := by
  have b3904 : edgeBlock 15 19 14 49152 := joinBlocks grp243.2.2.1 grp243.2.2.2
  have b3905 : edgeBlock 15 19 15 32768 := joinBlocks grp243.2.1 b3904
  have b3906 : edgeBlock 15 19 16 0 := joinBlocks grp243.1 b3905
  have b3907 : passed 16 19 := fromEdges (by decide +kernel) b3906
  have b3908 : seedBlock 0 0 := seedFromChild b3907
  have b3909 : seedBlock 0 1 := by decide +kernel
  have b3910 : seedBlock 1 0 := joinBlocks b3908 b3909
  have b3911 : seedBlock 1 2 := by decide +kernel
  have b3912 : seedBlock 2 0 := joinBlocks b3910 b3911
  have b3913 : seedBlock 2 4 := by decide +kernel
  have b3914 : seedBlock 3 0 := joinBlocks b3912 b3913
  have b3915 : seedBlock 3 8 := by decide +kernel
  have b3916 : seedBlock 4 0 := joinBlocks b3914 b3915
  have b3917 : seedBlock 2 16 := by decide +kernel
  have b3918 : edgeBlock 14 457 1 0 := by decide +kernel
  have b3919 : edgeBlock 14 457 0 2 := by decide +kernel
  exact ⟨b3916, b3917, b3918, b3919⟩

set_option maxHeartbeats 0 in
private theorem grp245 : edgeBlock 14 457 1 2 := by
  have b3920 : edgeBlock 13 6329 6 0 := by decide +kernel
  have b3921 : edgeBlock 13 6329 6 64 := by decide +kernel
  have b3922 : edgeBlock 13 6329 7 0 := joinBlocks b3920 b3921
  have b3923 : edgeBlock 13 6329 7 128 := by decide +kernel
  have b3924 : edgeBlock 13 6329 8 0 := joinBlocks b3922 b3923
  have b3925 : edgeBlock 13 6329 8 256 := by decide +kernel
  have b3926 : edgeBlock 13 6329 9 0 := joinBlocks b3924 b3925
  have b3927 : edgeBlock 13 6329 9 512 := by decide +kernel
  have b3928 : edgeBlock 13 6329 10 0 := joinBlocks b3926 b3927
  have b3929 : edgeBlock 13 6329 10 1024 := by decide +kernel
  have b3930 : edgeBlock 13 6329 11 0 := joinBlocks b3928 b3929
  have b3931 : edgeBlock 13 6329 11 2048 := by decide +kernel
  have b3932 : edgeBlock 13 6329 12 0 := joinBlocks b3930 b3931
  have b3933 : passed 14 6329 := fromEdges (by decide +kernel) b3932
  have b3934 : edgeBlock 14 457 0 3 := fromChild (p := 6329) (by decide +kernel) b3933
  have b3935 : edgeBlock 14 457 1 2 := joinBlocks grp244.2.2.2 b3934
  exact b3935

set_option maxHeartbeats 0 in
private theorem grp246 : edgeBlock 14 457 2 0 ∧ edgeBlock 14 457 1 4 ∧ edgeBlock 13 4943 9 0 ∧ edgeBlock 13 4943 9 512 := by
  have b3936 : edgeBlock 14 457 2 0 := joinBlocks grp244.2.2.1 grp245
  have b3937 : edgeBlock 14 457 1 4 := by decide +kernel
  have b3938 : edgeBlock 13 4943 3 0 := by decide +kernel
  have b3939 : edgeBlock 13 4943 3 8 := by decide +kernel
  have b3940 : edgeBlock 13 4943 4 0 := joinBlocks b3938 b3939
  have b3941 : edgeBlock 13 4943 4 16 := by decide +kernel
  have b3942 : edgeBlock 13 4943 5 0 := joinBlocks b3940 b3941
  have b3943 : edgeBlock 13 4943 5 32 := by decide +kernel
  have b3944 : edgeBlock 13 4943 6 0 := joinBlocks b3942 b3943
  have b3945 : edgeBlock 13 4943 6 64 := by decide +kernel
  have b3946 : edgeBlock 13 4943 7 0 := joinBlocks b3944 b3945
  have b3947 : edgeBlock 13 4943 7 128 := by decide +kernel
  have b3948 : edgeBlock 13 4943 8 0 := joinBlocks b3946 b3947
  have b3949 : edgeBlock 13 4943 8 256 := by decide +kernel
  have b3950 : edgeBlock 13 4943 9 0 := joinBlocks b3948 b3949
  have b3951 : edgeBlock 13 4943 9 512 := by decide +kernel
  exact ⟨b3936, b3937, b3950, b3951⟩

set_option maxHeartbeats 0 in
private theorem grp247 : edgeBlock 14 457 4 0 ∧ edgeBlock 14 457 3 16 ∧ edgeBlock 13 23741 6 0 ∧ edgeBlock 13 23741 6 64 := by
  have b3952 : edgeBlock 13 4943 10 0 := joinBlocks grp246.2.2.1 grp246.2.2.2
  have b3953 : edgeBlock 13 4943 10 1024 := by decide +kernel
  have b3954 : edgeBlock 13 4943 11 0 := joinBlocks b3952 b3953
  have b3955 : edgeBlock 13 4943 11 2048 := by decide +kernel
  have b3956 : edgeBlock 13 4943 12 0 := joinBlocks b3954 b3955
  have b3957 : passed 14 4943 := fromEdges (by decide +kernel) b3956
  have b3958 : edgeBlock 14 457 0 6 := fromChild (p := 4943) (by decide +kernel) b3957
  have b3959 : edgeBlock 14 457 0 7 := by decide +kernel
  have b3960 : edgeBlock 14 457 1 6 := joinBlocks b3958 b3959
  have b3961 : edgeBlock 14 457 2 4 := joinBlocks grp246.2.1 b3960
  have b3962 : edgeBlock 14 457 3 0 := joinBlocks grp246.1 b3961
  have b3963 : edgeBlock 14 457 3 8 := by decide +kernel
  have b3964 : edgeBlock 14 457 4 0 := joinBlocks b3962 b3963
  have b3965 : edgeBlock 14 457 3 16 := by decide +kernel
  have b3966 : edgeBlock 13 23741 6 0 := by decide +kernel
  have b3967 : edgeBlock 13 23741 6 64 := by decide +kernel
  exact ⟨b3964, b3965, b3966, b3967⟩

set_option maxHeartbeats 0 in
private theorem grp248 : edgeBlock 14 457 4 16 := by
  have b3968 : edgeBlock 13 23741 7 0 := joinBlocks grp247.2.2.1 grp247.2.2.2
  have b3969 : edgeBlock 13 23741 7 128 := by decide +kernel
  have b3970 : edgeBlock 13 23741 8 0 := joinBlocks b3968 b3969
  have b3971 : edgeBlock 13 23741 8 256 := by decide +kernel
  have b3972 : edgeBlock 13 23741 9 0 := joinBlocks b3970 b3971
  have b3973 : edgeBlock 13 23741 9 512 := by decide +kernel
  have b3974 : edgeBlock 13 23741 10 0 := joinBlocks b3972 b3973
  have b3975 : passed 14 23741 := fromEdges (by decide +kernel) b3974
  have b3976 : edgeBlock 14 457 0 24 := fromChild (p := 23741) (by decide +kernel) b3975
  have b3977 : edgeBlock 14 457 0 25 := by decide +kernel
  have b3978 : edgeBlock 14 457 1 24 := joinBlocks b3976 b3977
  have b3979 : edgeBlock 14 457 1 26 := by decide +kernel
  have b3980 : edgeBlock 14 457 2 24 := joinBlocks b3978 b3979
  have b3981 : edgeBlock 14 457 2 28 := by decide +kernel
  have b3982 : edgeBlock 14 457 3 24 := joinBlocks b3980 b3981
  have b3983 : edgeBlock 14 457 4 16 := joinBlocks grp247.2.1 b3982
  exact b3983

set_option maxHeartbeats 0 in
private theorem grp249 : edgeBlock 14 457 12 0 ∧ edgeBlock 14 457 12 4096 := by
  have b3984 : edgeBlock 14 457 5 0 := joinBlocks grp247.1 grp248
  have b3985 : edgeBlock 14 457 5 32 := by decide +kernel
  have b3986 : edgeBlock 14 457 6 0 := joinBlocks b3984 b3985
  have b3987 : edgeBlock 14 457 6 64 := by decide +kernel
  have b3988 : edgeBlock 14 457 7 0 := joinBlocks b3986 b3987
  have b3989 : edgeBlock 14 457 7 128 := by decide +kernel
  have b3990 : edgeBlock 14 457 8 0 := joinBlocks b3988 b3989
  have b3991 : edgeBlock 14 457 8 256 := by decide +kernel
  have b3992 : edgeBlock 14 457 9 0 := joinBlocks b3990 b3991
  have b3993 : edgeBlock 14 457 9 512 := by decide +kernel
  have b3994 : edgeBlock 14 457 10 0 := joinBlocks b3992 b3993
  have b3995 : edgeBlock 14 457 10 1024 := by decide +kernel
  have b3996 : edgeBlock 14 457 11 0 := joinBlocks b3994 b3995
  have b3997 : edgeBlock 14 457 11 2048 := by decide +kernel
  have b3998 : edgeBlock 14 457 12 0 := joinBlocks b3996 b3997
  have b3999 : edgeBlock 14 457 12 4096 := by decide +kernel
  exact ⟨b3998, b3999⟩

set_option maxHeartbeats 0 in
private theorem grp250 : edgeBlock 15 59 2 0 ∧ edgeBlock 14 1021 0 0 ∧ edgeBlock 12 59233 6 0 ∧ edgeBlock 12 59233 6 64 := by
  have b4000 : edgeBlock 14 457 13 0 := joinBlocks grp249.1 grp249.2
  have b4001 : edgeBlock 14 457 13 8192 := by decide +kernel
  have b4002 : edgeBlock 14 457 14 0 := joinBlocks b4000 b4001
  have b4003 : passed 15 457 := fromEdges (by decide +kernel) b4002
  have b4004 : edgeBlock 15 59 0 0 := fromChild (p := 457) (by decide +kernel) b4003
  have b4005 : edgeBlock 15 59 0 1 := by decide +kernel
  have b4006 : edgeBlock 15 59 1 0 := joinBlocks b4004 b4005
  have b4007 : edgeBlock 15 59 1 2 := by decide +kernel
  have b4008 : edgeBlock 15 59 2 0 := joinBlocks b4006 b4007
  have b4009 : edgeBlock 14 1021 0 0 := by decide +kernel
  have b4010 : edgeBlock 12 59233 4 0 := by decide +kernel
  have b4011 : edgeBlock 12 59233 4 16 := by decide +kernel
  have b4012 : edgeBlock 12 59233 5 0 := joinBlocks b4010 b4011
  have b4013 : edgeBlock 12 59233 5 32 := by decide +kernel
  have b4014 : edgeBlock 12 59233 6 0 := joinBlocks b4012 b4013
  have b4015 : edgeBlock 12 59233 6 64 := by decide +kernel
  exact ⟨b4008, b4009, b4014, b4015⟩

set_option maxHeartbeats 0 in
private theorem grp251 : edgeBlock 13 6907 2 0 ∧ edgeBlock 13 6907 2 4 := by
  have b4016 : edgeBlock 12 59233 7 0 := joinBlocks grp250.2.2.1 grp250.2.2.2
  have b4017 : edgeBlock 12 59233 7 128 := by decide +kernel
  have b4018 : edgeBlock 12 59233 8 0 := joinBlocks b4016 b4017
  have b4019 : edgeBlock 12 59233 8 256 := by decide +kernel
  have b4020 : edgeBlock 12 59233 9 0 := joinBlocks b4018 b4019
  have b4021 : edgeBlock 12 59233 9 512 := by decide +kernel
  have b4022 : edgeBlock 12 59233 10 0 := joinBlocks b4020 b4021
  have b4023 : edgeBlock 12 59233 10 1024 := by decide +kernel
  have b4024 : edgeBlock 12 59233 11 0 := joinBlocks b4022 b4023
  have b4025 : passed 13 59233 := fromEdges (by decide +kernel) b4024
  have b4026 : edgeBlock 13 6907 0 0 := fromChild (p := 59233) (by decide +kernel) b4025
  have b4027 : edgeBlock 13 6907 0 1 := by decide +kernel
  have b4028 : edgeBlock 13 6907 1 0 := joinBlocks b4026 b4027
  have b4029 : edgeBlock 13 6907 1 2 := by decide +kernel
  have b4030 : edgeBlock 13 6907 2 0 := joinBlocks b4028 b4029
  have b4031 : edgeBlock 13 6907 2 4 := by decide +kernel
  exact ⟨b4030, b4031⟩

set_option maxHeartbeats 0 in
private theorem grp252 : edgeBlock 13 6907 10 0 ∧ edgeBlock 13 6907 10 1024 := by
  have b4032 : edgeBlock 13 6907 3 0 := joinBlocks grp251.1 grp251.2
  have b4033 : edgeBlock 13 6907 3 8 := by decide +kernel
  have b4034 : edgeBlock 13 6907 4 0 := joinBlocks b4032 b4033
  have b4035 : edgeBlock 13 6907 4 16 := by decide +kernel
  have b4036 : edgeBlock 13 6907 5 0 := joinBlocks b4034 b4035
  have b4037 : edgeBlock 13 6907 5 32 := by decide +kernel
  have b4038 : edgeBlock 13 6907 6 0 := joinBlocks b4036 b4037
  have b4039 : edgeBlock 13 6907 6 64 := by decide +kernel
  have b4040 : edgeBlock 13 6907 7 0 := joinBlocks b4038 b4039
  have b4041 : edgeBlock 13 6907 7 128 := by decide +kernel
  have b4042 : edgeBlock 13 6907 8 0 := joinBlocks b4040 b4041
  have b4043 : edgeBlock 13 6907 8 256 := by decide +kernel
  have b4044 : edgeBlock 13 6907 9 0 := joinBlocks b4042 b4043
  have b4045 : edgeBlock 13 6907 9 512 := by decide +kernel
  have b4046 : edgeBlock 13 6907 10 0 := joinBlocks b4044 b4045
  have b4047 : edgeBlock 13 6907 10 1024 := by decide +kernel
  exact ⟨b4046, b4047⟩

set_option maxHeartbeats 0 in
private theorem grp253 : edgeBlock 14 1021 6 0 := by
  have b4048 : edgeBlock 13 6907 11 0 := joinBlocks grp252.1 grp252.2
  have b4049 : edgeBlock 13 6907 11 2048 := by decide +kernel
  have b4050 : edgeBlock 13 6907 12 0 := joinBlocks b4048 b4049
  have b4051 : passed 14 6907 := fromEdges (by decide +kernel) b4050
  have b4052 : edgeBlock 14 1021 0 1 := fromChild (p := 6907) (by decide +kernel) b4051
  have b4053 : edgeBlock 14 1021 1 0 := joinBlocks grp250.2.1 b4052
  have b4054 : edgeBlock 14 1021 1 2 := by decide +kernel
  have b4055 : edgeBlock 14 1021 2 0 := joinBlocks b4053 b4054
  have b4056 : edgeBlock 14 1021 2 4 := by decide +kernel
  have b4057 : edgeBlock 14 1021 3 0 := joinBlocks b4055 b4056
  have b4058 : edgeBlock 14 1021 3 8 := by decide +kernel
  have b4059 : edgeBlock 14 1021 4 0 := joinBlocks b4057 b4058
  have b4060 : edgeBlock 14 1021 4 16 := by decide +kernel
  have b4061 : edgeBlock 14 1021 5 0 := joinBlocks b4059 b4060
  have b4062 : edgeBlock 14 1021 5 32 := by decide +kernel
  have b4063 : edgeBlock 14 1021 6 0 := joinBlocks b4061 b4062
  exact b4063

set_option maxHeartbeats 0 in
private theorem grp254 : edgeBlock 15 59 0 4 := by
  have b4064 : edgeBlock 14 1021 6 64 := by decide +kernel
  have b4065 : edgeBlock 14 1021 7 0 := joinBlocks grp253 b4064
  have b4066 : edgeBlock 14 1021 7 128 := by decide +kernel
  have b4067 : edgeBlock 14 1021 8 0 := joinBlocks b4065 b4066
  have b4068 : edgeBlock 14 1021 8 256 := by decide +kernel
  have b4069 : edgeBlock 14 1021 9 0 := joinBlocks b4067 b4068
  have b4070 : edgeBlock 14 1021 9 512 := by decide +kernel
  have b4071 : edgeBlock 14 1021 10 0 := joinBlocks b4069 b4070
  have b4072 : edgeBlock 14 1021 10 1024 := by decide +kernel
  have b4073 : edgeBlock 14 1021 11 0 := joinBlocks b4071 b4072
  have b4074 : edgeBlock 14 1021 11 2048 := by decide +kernel
  have b4075 : edgeBlock 14 1021 12 0 := joinBlocks b4073 b4074
  have b4076 : edgeBlock 14 1021 12 4096 := by decide +kernel
  have b4077 : edgeBlock 14 1021 13 0 := joinBlocks b4075 b4076
  have b4078 : passed 15 1021 := fromEdges (by decide +kernel) b4077
  have b4079 : edgeBlock 15 59 0 4 := fromChild (p := 1021) (by decide +kernel) b4078
  exact b4079

set_option maxHeartbeats 0 in
private theorem grp255 : edgeBlock 15 59 1 4 ∧ edgeBlock 14 863 8 0 ∧ edgeBlock 14 863 8 256 := by
  have b4080 : edgeBlock 15 59 0 5 := by decide +kernel
  have b4081 : edgeBlock 15 59 1 4 := joinBlocks grp254 b4080
  have b4082 : edgeBlock 14 863 3 0 := by decide +kernel
  have b4083 : edgeBlock 14 863 3 8 := by decide +kernel
  have b4084 : edgeBlock 14 863 4 0 := joinBlocks b4082 b4083
  have b4085 : edgeBlock 14 863 3 16 := by decide +kernel
  have b4086 : edgeBlock 14 863 3 24 := by decide +kernel
  have b4087 : edgeBlock 14 863 4 16 := joinBlocks b4085 b4086
  have b4088 : edgeBlock 14 863 5 0 := joinBlocks b4084 b4087
  have b4089 : edgeBlock 14 863 5 32 := by decide +kernel
  have b4090 : edgeBlock 14 863 6 0 := joinBlocks b4088 b4089
  have b4091 : edgeBlock 14 863 6 64 := by decide +kernel
  have b4092 : edgeBlock 14 863 7 0 := joinBlocks b4090 b4091
  have b4093 : edgeBlock 14 863 7 128 := by decide +kernel
  have b4094 : edgeBlock 14 863 8 0 := joinBlocks b4092 b4093
  have b4095 : edgeBlock 14 863 8 256 := by decide +kernel
  exact ⟨b4081, b4094, b4095⟩

set_option maxHeartbeats 0 in
private theorem grp256 : edgeBlock 15 59 3 0 ∧ edgeBlock 15 59 0 8 := by
  have b4096 : edgeBlock 14 863 9 0 := joinBlocks grp255.2.1 grp255.2.2
  have b4097 : edgeBlock 14 863 9 512 := by decide +kernel
  have b4098 : edgeBlock 14 863 10 0 := joinBlocks b4096 b4097
  have b4099 : edgeBlock 14 863 10 1024 := by decide +kernel
  have b4100 : edgeBlock 14 863 11 0 := joinBlocks b4098 b4099
  have b4101 : edgeBlock 14 863 11 2048 := by decide +kernel
  have b4102 : edgeBlock 14 863 12 0 := joinBlocks b4100 b4101
  have b4103 : edgeBlock 14 863 12 4096 := by decide +kernel
  have b4104 : edgeBlock 14 863 13 0 := joinBlocks b4102 b4103
  have b4105 : passed 15 863 := fromEdges (by decide +kernel) b4104
  have b4106 : edgeBlock 15 59 0 6 := fromChild (p := 863) (by decide +kernel) b4105
  have b4107 : edgeBlock 15 59 0 7 := by decide +kernel
  have b4108 : edgeBlock 15 59 1 6 := joinBlocks b4106 b4107
  have b4109 : edgeBlock 15 59 2 4 := joinBlocks grp255.1 b4108
  have b4110 : edgeBlock 15 59 3 0 := joinBlocks grp250.1 b4109
  have b4111 : edgeBlock 15 59 0 8 := by decide +kernel
  exact ⟨b4110, b4111⟩

set_option maxHeartbeats 0 in
private theorem grp257 : edgeBlock 14 1429 9 0 ∧ edgeBlock 14 1429 9 512 := by
  have b4112 : edgeBlock 14 1429 2 0 := by decide +kernel
  have b4113 : edgeBlock 14 1429 2 4 := by decide +kernel
  have b4114 : edgeBlock 14 1429 3 0 := joinBlocks b4112 b4113
  have b4115 : edgeBlock 14 1429 3 8 := by decide +kernel
  have b4116 : edgeBlock 14 1429 4 0 := joinBlocks b4114 b4115
  have b4117 : edgeBlock 14 1429 4 16 := by decide +kernel
  have b4118 : edgeBlock 14 1429 5 0 := joinBlocks b4116 b4117
  have b4119 : edgeBlock 14 1429 5 32 := by decide +kernel
  have b4120 : edgeBlock 14 1429 6 0 := joinBlocks b4118 b4119
  have b4121 : edgeBlock 14 1429 6 64 := by decide +kernel
  have b4122 : edgeBlock 14 1429 7 0 := joinBlocks b4120 b4121
  have b4123 : edgeBlock 14 1429 7 128 := by decide +kernel
  have b4124 : edgeBlock 14 1429 8 0 := joinBlocks b4122 b4123
  have b4125 : edgeBlock 14 1429 8 256 := by decide +kernel
  have b4126 : edgeBlock 14 1429 9 0 := joinBlocks b4124 b4125
  have b4127 : edgeBlock 14 1429 9 512 := by decide +kernel
  exact ⟨b4126, b4127⟩

set_option maxHeartbeats 0 in
private theorem grp258 : edgeBlock 15 59 2 8 ∧ edgeBlock 15 59 0 12 ∧ edgeBlock 14 1319 5 0 := by
  have b4128 : edgeBlock 14 1429 10 0 := joinBlocks grp257.1 grp257.2
  have b4129 : edgeBlock 14 1429 10 1024 := by decide +kernel
  have b4130 : edgeBlock 14 1429 11 0 := joinBlocks b4128 b4129
  have b4131 : edgeBlock 14 1429 11 2048 := by decide +kernel
  have b4132 : edgeBlock 14 1429 12 0 := joinBlocks b4130 b4131
  have b4133 : passed 15 1429 := fromEdges (by decide +kernel) b4132
  have b4134 : edgeBlock 15 59 0 9 := fromChild (p := 1429) (by decide +kernel) b4133
  have b4135 : edgeBlock 15 59 1 8 := joinBlocks grp256.2 b4134
  have b4136 : edgeBlock 15 59 1 10 := by decide +kernel
  have b4137 : edgeBlock 15 59 2 8 := joinBlocks b4135 b4136
  have b4138 : edgeBlock 15 59 0 12 := by decide +kernel
  have b4139 : edgeBlock 14 1319 3 0 := by decide +kernel
  have b4140 : edgeBlock 14 1319 3 8 := by decide +kernel
  have b4141 : edgeBlock 14 1319 4 0 := joinBlocks b4139 b4140
  have b4142 : edgeBlock 14 1319 4 16 := by decide +kernel
  have b4143 : edgeBlock 14 1319 5 0 := joinBlocks b4141 b4142
  exact ⟨b4137, b4138, b4143⟩

set_option maxHeartbeats 0 in
private theorem grp259 : edgeBlock 15 59 0 13 := by
  have b4144 : edgeBlock 14 1319 5 32 := by decide +kernel
  have b4145 : edgeBlock 14 1319 6 0 := joinBlocks grp258.2.2 b4144
  have b4146 : edgeBlock 14 1319 6 64 := by decide +kernel
  have b4147 : edgeBlock 14 1319 7 0 := joinBlocks b4145 b4146
  have b4148 : edgeBlock 14 1319 7 128 := by decide +kernel
  have b4149 : edgeBlock 14 1319 8 0 := joinBlocks b4147 b4148
  have b4150 : edgeBlock 14 1319 8 256 := by decide +kernel
  have b4151 : edgeBlock 14 1319 9 0 := joinBlocks b4149 b4150
  have b4152 : edgeBlock 14 1319 9 512 := by decide +kernel
  have b4153 : edgeBlock 14 1319 10 0 := joinBlocks b4151 b4152
  have b4154 : edgeBlock 14 1319 10 1024 := by decide +kernel
  have b4155 : edgeBlock 14 1319 11 0 := joinBlocks b4153 b4154
  have b4156 : edgeBlock 14 1319 11 2048 := by decide +kernel
  have b4157 : edgeBlock 14 1319 12 0 := joinBlocks b4155 b4156
  have b4158 : passed 15 1319 := fromEdges (by decide +kernel) b4157
  have b4159 : edgeBlock 15 59 0 13 := fromChild (p := 1319) (by decide +kernel) b4158
  exact b4159

set_option maxHeartbeats 0 in
private theorem grp260 : edgeBlock 15 59 4 0 ∧ edgeBlock 15 59 2 16 ∧ edgeBlock 15 59 0 20 ∧ edgeBlock 13 9323 9 0 := by
  have b4160 : edgeBlock 15 59 1 12 := joinBlocks grp258.2.1 grp259
  have b4161 : edgeBlock 15 59 1 14 := by decide +kernel
  have b4162 : edgeBlock 15 59 2 12 := joinBlocks b4160 b4161
  have b4163 : edgeBlock 15 59 3 8 := joinBlocks grp258.1 b4162
  have b4164 : edgeBlock 15 59 4 0 := joinBlocks grp256.1 b4163
  have b4165 : edgeBlock 15 59 2 16 := by decide +kernel
  have b4166 : edgeBlock 15 59 0 20 := by decide +kernel
  have b4167 : edgeBlock 13 9323 5 0 := by decide +kernel
  have b4168 : edgeBlock 13 9323 5 32 := by decide +kernel
  have b4169 : edgeBlock 13 9323 6 0 := joinBlocks b4167 b4168
  have b4170 : edgeBlock 13 9323 6 64 := by decide +kernel
  have b4171 : edgeBlock 13 9323 7 0 := joinBlocks b4169 b4170
  have b4172 : edgeBlock 13 9323 7 128 := by decide +kernel
  have b4173 : edgeBlock 13 9323 8 0 := joinBlocks b4171 b4172
  have b4174 : edgeBlock 13 9323 8 256 := by decide +kernel
  have b4175 : edgeBlock 13 9323 9 0 := joinBlocks b4173 b4174
  exact ⟨b4164, b4165, b4166, b4175⟩

set_option maxHeartbeats 0 in
private theorem grp261 : edgeBlock 14 2741 5 0 := by
  have b4176 : edgeBlock 13 9323 9 512 := by decide +kernel
  have b4177 : edgeBlock 13 9323 10 0 := joinBlocks grp260.2.2.2 b4176
  have b4178 : edgeBlock 13 9323 10 1024 := by decide +kernel
  have b4179 : edgeBlock 13 9323 11 0 := joinBlocks b4177 b4178
  have b4180 : passed 14 9323 := fromEdges (by decide +kernel) b4179
  have b4181 : edgeBlock 14 2741 0 0 := fromChild (p := 9323) (by decide +kernel) b4180
  have b4182 : edgeBlock 14 2741 0 1 := by decide +kernel
  have b4183 : edgeBlock 14 2741 1 0 := joinBlocks b4181 b4182
  have b4184 : edgeBlock 14 2741 1 2 := by decide +kernel
  have b4185 : edgeBlock 14 2741 2 0 := joinBlocks b4183 b4184
  have b4186 : edgeBlock 14 2741 2 4 := by decide +kernel
  have b4187 : edgeBlock 14 2741 3 0 := joinBlocks b4185 b4186
  have b4188 : edgeBlock 14 2741 3 8 := by decide +kernel
  have b4189 : edgeBlock 14 2741 4 0 := joinBlocks b4187 b4188
  have b4190 : edgeBlock 14 2741 4 16 := by decide +kernel
  have b4191 : edgeBlock 14 2741 5 0 := joinBlocks b4189 b4190
  exact b4191

set_option maxHeartbeats 0 in
private theorem grp262 : edgeBlock 15 59 1 20 ∧ edgeBlock 15 59 1 22 := by
  have b4192 : edgeBlock 14 2741 5 32 := by decide +kernel
  have b4193 : edgeBlock 14 2741 6 0 := joinBlocks grp261 b4192
  have b4194 : edgeBlock 14 2741 6 64 := by decide +kernel
  have b4195 : edgeBlock 14 2741 7 0 := joinBlocks b4193 b4194
  have b4196 : edgeBlock 14 2741 7 128 := by decide +kernel
  have b4197 : edgeBlock 14 2741 8 0 := joinBlocks b4195 b4196
  have b4198 : edgeBlock 14 2741 8 256 := by decide +kernel
  have b4199 : edgeBlock 14 2741 9 0 := joinBlocks b4197 b4198
  have b4200 : edgeBlock 14 2741 9 512 := by decide +kernel
  have b4201 : edgeBlock 14 2741 10 0 := joinBlocks b4199 b4200
  have b4202 : edgeBlock 14 2741 10 1024 := by decide +kernel
  have b4203 : edgeBlock 14 2741 11 0 := joinBlocks b4201 b4202
  have b4204 : passed 15 2741 := fromEdges (by decide +kernel) b4203
  have b4205 : edgeBlock 15 59 0 21 := fromChild (p := 2741) (by decide +kernel) b4204
  have b4206 : edgeBlock 15 59 1 20 := joinBlocks grp260.2.2.1 b4205
  have b4207 : edgeBlock 15 59 1 22 := by decide +kernel
  exact ⟨b4206, b4207⟩

set_option maxHeartbeats 0 in
private theorem grp263 : edgeBlock 15 59 3 16 ∧ edgeBlock 15 59 2 24 ∧ edgeBlock 15 59 1 28 ∧ edgeBlock 15 59 0 30 ∧ edgeBlock 14 2287 0 0 := by
  have b4208 : edgeBlock 15 59 2 20 := joinBlocks grp262.1 grp262.2
  have b4209 : edgeBlock 15 59 3 16 := joinBlocks grp260.2.1 b4208
  have b4210 : edgeBlock 14 3779 9 0 := by decide +kernel
  have b4211 : edgeBlock 14 3779 9 512 := by decide +kernel
  have b4212 : edgeBlock 14 3779 10 0 := joinBlocks b4210 b4211
  have b4213 : edgeBlock 14 3779 10 1024 := by decide +kernel
  have b4214 : edgeBlock 14 3779 11 0 := joinBlocks b4212 b4213
  have b4215 : passed 15 3779 := fromEdges (by decide +kernel) b4214
  have b4216 : edgeBlock 15 59 0 24 := fromChild (p := 3779) (by decide +kernel) b4215
  have b4217 : edgeBlock 15 59 0 25 := by decide +kernel
  have b4218 : edgeBlock 15 59 1 24 := joinBlocks b4216 b4217
  have b4219 : edgeBlock 15 59 1 26 := by decide +kernel
  have b4220 : edgeBlock 15 59 2 24 := joinBlocks b4218 b4219
  have b4221 : edgeBlock 15 59 1 28 := by decide +kernel
  have b4222 : edgeBlock 15 59 0 30 := by decide +kernel
  have b4223 : edgeBlock 14 2287 0 0 := by decide +kernel
  exact ⟨b4209, b4220, b4221, b4222, b4223⟩

set_option maxHeartbeats 0 in
private theorem grp264 : edgeBlock 13 9311 9 0 ∧ edgeBlock 13 9311 9 512 := by
  have b4224 : edgeBlock 13 9311 2 0 := by decide +kernel
  have b4225 : edgeBlock 13 9311 2 4 := by decide +kernel
  have b4226 : edgeBlock 13 9311 3 0 := joinBlocks b4224 b4225
  have b4227 : edgeBlock 13 9311 3 8 := by decide +kernel
  have b4228 : edgeBlock 13 9311 4 0 := joinBlocks b4226 b4227
  have b4229 : edgeBlock 13 9311 4 16 := by decide +kernel
  have b4230 : edgeBlock 13 9311 5 0 := joinBlocks b4228 b4229
  have b4231 : edgeBlock 13 9311 5 32 := by decide +kernel
  have b4232 : edgeBlock 13 9311 6 0 := joinBlocks b4230 b4231
  have b4233 : edgeBlock 13 9311 6 64 := by decide +kernel
  have b4234 : edgeBlock 13 9311 7 0 := joinBlocks b4232 b4233
  have b4235 : edgeBlock 13 9311 7 128 := by decide +kernel
  have b4236 : edgeBlock 13 9311 8 0 := joinBlocks b4234 b4235
  have b4237 : edgeBlock 13 9311 8 256 := by decide +kernel
  have b4238 : edgeBlock 13 9311 9 0 := joinBlocks b4236 b4237
  have b4239 : edgeBlock 13 9311 9 512 := by decide +kernel
  exact ⟨b4238, b4239⟩

set_option maxHeartbeats 0 in
private theorem grp265 : edgeBlock 14 2287 6 0 := by
  have b4240 : edgeBlock 13 9311 10 0 := joinBlocks grp264.1 grp264.2
  have b4241 : edgeBlock 13 9311 10 1024 := by decide +kernel
  have b4242 : edgeBlock 13 9311 11 0 := joinBlocks b4240 b4241
  have b4243 : passed 14 9311 := fromEdges (by decide +kernel) b4242
  have b4244 : edgeBlock 14 2287 0 1 := fromChild (p := 9311) (by decide +kernel) b4243
  have b4245 : edgeBlock 14 2287 1 0 := joinBlocks grp263.2.2.2.2 b4244
  have b4246 : edgeBlock 14 2287 1 2 := by decide +kernel
  have b4247 : edgeBlock 14 2287 2 0 := joinBlocks b4245 b4246
  have b4248 : edgeBlock 14 2287 2 4 := by decide +kernel
  have b4249 : edgeBlock 14 2287 3 0 := joinBlocks b4247 b4248
  have b4250 : edgeBlock 14 2287 3 8 := by decide +kernel
  have b4251 : edgeBlock 14 2287 4 0 := joinBlocks b4249 b4250
  have b4252 : edgeBlock 14 2287 4 16 := by decide +kernel
  have b4253 : edgeBlock 14 2287 5 0 := joinBlocks b4251 b4252
  have b4254 : edgeBlock 14 2287 5 32 := by decide +kernel
  have b4255 : edgeBlock 14 2287 6 0 := joinBlocks b4253 b4254
  exact b4255

set_option maxHeartbeats 0 in
private theorem grp266 : edgeBlock 15 59 4 16 := by
  have b4256 : edgeBlock 14 2287 6 64 := by decide +kernel
  have b4257 : edgeBlock 14 2287 7 0 := joinBlocks grp265 b4256
  have b4258 : edgeBlock 14 2287 7 128 := by decide +kernel
  have b4259 : edgeBlock 14 2287 8 0 := joinBlocks b4257 b4258
  have b4260 : edgeBlock 14 2287 8 256 := by decide +kernel
  have b4261 : edgeBlock 14 2287 9 0 := joinBlocks b4259 b4260
  have b4262 : edgeBlock 14 2287 9 512 := by decide +kernel
  have b4263 : edgeBlock 14 2287 10 0 := joinBlocks b4261 b4262
  have b4264 : edgeBlock 14 2287 10 1024 := by decide +kernel
  have b4265 : edgeBlock 14 2287 11 0 := joinBlocks b4263 b4264
  have b4266 : passed 15 2287 := fromEdges (by decide +kernel) b4265
  have b4267 : edgeBlock 15 59 0 31 := fromChild (p := 2287) (by decide +kernel) b4266
  have b4268 : edgeBlock 15 59 1 30 := joinBlocks grp263.2.2.2.1 b4267
  have b4269 : edgeBlock 15 59 2 28 := joinBlocks grp263.2.2.1 b4268
  have b4270 : edgeBlock 15 59 3 24 := joinBlocks grp263.2.1 b4269
  have b4271 : edgeBlock 15 59 4 16 := joinBlocks grp263.1 b4270
  exact b4271

set_option maxHeartbeats 0 in
private theorem grp267 : edgeBlock 15 59 8 0 ∧ edgeBlock 15 59 7 256 := by
  have b4272 : edgeBlock 15 59 5 0 := joinBlocks grp260.1 grp266
  have b4273 : edgeBlock 15 59 4 32 := by decide +kernel
  have b4274 : edgeBlock 15 59 4 48 := by decide +kernel
  have b4275 : edgeBlock 15 59 5 32 := joinBlocks b4273 b4274
  have b4276 : edgeBlock 15 59 6 0 := joinBlocks b4272 b4275
  have b4277 : edgeBlock 15 59 5 64 := by decide +kernel
  have b4278 : edgeBlock 15 59 5 96 := by decide +kernel
  have b4279 : edgeBlock 15 59 6 64 := joinBlocks b4277 b4278
  have b4280 : edgeBlock 15 59 7 0 := joinBlocks b4276 b4279
  have b4281 : edgeBlock 15 59 6 128 := by decide +kernel
  have b4282 : edgeBlock 15 59 5 192 := by decide +kernel
  have b4283 : edgeBlock 15 59 5 224 := by decide +kernel
  have b4284 : edgeBlock 15 59 6 192 := joinBlocks b4282 b4283
  have b4285 : edgeBlock 15 59 7 128 := joinBlocks b4281 b4284
  have b4286 : edgeBlock 15 59 8 0 := joinBlocks b4280 b4285
  have b4287 : edgeBlock 15 59 7 256 := by decide +kernel
  exact ⟨b4286, b4287⟩

set_option maxHeartbeats 0 in
private theorem grp268 : edgeBlock 15 59 13 0 ∧ edgeBlock 15 59 13 8192 := by
  have b4288 : edgeBlock 15 59 7 384 := by decide +kernel
  have b4289 : edgeBlock 15 59 8 256 := joinBlocks grp267.2 b4288
  have b4290 : edgeBlock 15 59 9 0 := joinBlocks grp267.1 b4289
  have b4291 : edgeBlock 15 59 8 512 := by decide +kernel
  have b4292 : edgeBlock 15 59 8 768 := by decide +kernel
  have b4293 : edgeBlock 15 59 9 512 := joinBlocks b4291 b4292
  have b4294 : edgeBlock 15 59 10 0 := joinBlocks b4290 b4293
  have b4295 : edgeBlock 15 59 10 1024 := by decide +kernel
  have b4296 : edgeBlock 15 59 11 0 := joinBlocks b4294 b4295
  have b4297 : edgeBlock 15 59 11 2048 := by decide +kernel
  have b4298 : edgeBlock 15 59 12 0 := joinBlocks b4296 b4297
  have b4299 : edgeBlock 15 59 12 4096 := by decide +kernel
  have b4300 : edgeBlock 15 59 13 0 := joinBlocks b4298 b4299
  have b4301 : edgeBlock 15 59 12 8192 := by decide +kernel
  have b4302 : edgeBlock 15 59 12 12288 := by decide +kernel
  have b4303 : edgeBlock 15 59 13 8192 := joinBlocks b4301 b4302
  exact ⟨b4300, b4303⟩

set_option maxHeartbeats 0 in
private theorem grp269 : seedBlock 3 16 ∧ seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 14 419 0 0 ∧ edgeBlock 12 8539 1 0 := by
  have b4304 : edgeBlock 15 59 14 0 := joinBlocks grp268.1 grp268.2
  have b4305 : edgeBlock 15 59 13 16384 := by decide +kernel
  have b4306 : edgeBlock 15 59 13 24576 := by decide +kernel
  have b4307 : edgeBlock 15 59 14 16384 := joinBlocks b4305 b4306
  have b4308 : edgeBlock 15 59 15 0 := joinBlocks b4304 b4307
  have b4309 : passed 16 59 := fromEdges (by decide +kernel) b4308
  have b4310 : seedBlock 0 20 := seedFromChild b4309
  have b4311 : seedBlock 0 21 := by decide +kernel
  have b4312 : seedBlock 1 20 := joinBlocks b4310 b4311
  have b4313 : seedBlock 1 22 := by decide +kernel
  have b4314 : seedBlock 2 20 := joinBlocks b4312 b4313
  have b4315 : seedBlock 3 16 := joinBlocks grp244.2.1 b4314
  have b4316 : seedBlock 2 24 := by decide +kernel
  have b4317 : seedBlock 1 28 := by decide +kernel
  have b4318 : edgeBlock 14 419 0 0 := by decide +kernel
  have b4319 : edgeBlock 12 8539 1 0 := by decide +kernel
  exact ⟨b4315, b4316, b4317, b4318, b4319⟩

set_option maxHeartbeats 0 in
private theorem grp270 : edgeBlock 12 8539 0 2 ∧ edgeBlock 11 77549 2 0 ∧ edgeBlock 10 590959 0 0 ∧ edgeBlock 10 590959 0 1 := by
  have b4320 : edgeBlock 12 8539 0 2 := by decide +kernel
  have b4321 : edgeBlock 11 77549 2 0 := by decide +kernel
  have b4322 : edgeBlock 10 590959 0 0 := by decide +kernel
  have b4323 : edgeBlock 9 2375231 6 0 := by decide +kernel
  have b4324 : edgeBlock 9 2375231 6 64 := by decide +kernel
  have b4325 : edgeBlock 9 2375231 7 0 := joinBlocks b4323 b4324
  have b4326 : edgeBlock 9 2375231 7 128 := by decide +kernel
  have b4327 : edgeBlock 9 2375231 8 0 := joinBlocks b4325 b4326
  have b4328 : edgeBlock 9 2375231 8 256 := by decide +kernel
  have b4329 : edgeBlock 9 2375231 9 0 := joinBlocks b4327 b4328
  have b4330 : edgeBlock 9 2375231 9 512 := by decide +kernel
  have b4331 : edgeBlock 9 2375231 10 0 := joinBlocks b4329 b4330
  have b4332 : edgeBlock 9 2375231 10 1024 := by decide +kernel
  have b4333 : edgeBlock 9 2375231 11 0 := joinBlocks b4331 b4332
  have b4334 : passed 10 2375231 := fromEdges (by decide +kernel) b4333
  have b4335 : edgeBlock 10 590959 0 1 := fromChild (p := 2375231) (by decide +kernel) b4334
  exact ⟨b4320, b4321, b4322, b4335⟩

set_option maxHeartbeats 0 in
private theorem grp271 : edgeBlock 10 590959 8 0 ∧ edgeBlock 10 590959 8 256 := by
  have b4336 : edgeBlock 10 590959 1 0 := joinBlocks grp270.2.2.1 grp270.2.2.2
  have b4337 : edgeBlock 10 590959 1 2 := by decide +kernel
  have b4338 : edgeBlock 10 590959 2 0 := joinBlocks b4336 b4337
  have b4339 : edgeBlock 10 590959 2 4 := by decide +kernel
  have b4340 : edgeBlock 10 590959 3 0 := joinBlocks b4338 b4339
  have b4341 : edgeBlock 10 590959 3 8 := by decide +kernel
  have b4342 : edgeBlock 10 590959 4 0 := joinBlocks b4340 b4341
  have b4343 : edgeBlock 10 590959 4 16 := by decide +kernel
  have b4344 : edgeBlock 10 590959 5 0 := joinBlocks b4342 b4343
  have b4345 : edgeBlock 10 590959 5 32 := by decide +kernel
  have b4346 : edgeBlock 10 590959 6 0 := joinBlocks b4344 b4345
  have b4347 : edgeBlock 10 590959 6 64 := by decide +kernel
  have b4348 : edgeBlock 10 590959 7 0 := joinBlocks b4346 b4347
  have b4349 : edgeBlock 10 590959 7 128 := by decide +kernel
  have b4350 : edgeBlock 10 590959 8 0 := joinBlocks b4348 b4349
  have b4351 : edgeBlock 10 590959 8 256 := by decide +kernel
  exact ⟨b4350, b4351⟩

set_option maxHeartbeats 0 in
private theorem grp272 : edgeBlock 11 77549 5 0 := by
  have b4352 : edgeBlock 10 590959 9 0 := joinBlocks grp271.1 grp271.2
  have b4353 : edgeBlock 10 590959 9 512 := by decide +kernel
  have b4354 : edgeBlock 10 590959 10 0 := joinBlocks b4352 b4353
  have b4355 : edgeBlock 10 590959 10 1024 := by decide +kernel
  have b4356 : edgeBlock 10 590959 11 0 := joinBlocks b4354 b4355
  have b4357 : passed 11 590959 := fromEdges (by decide +kernel) b4356
  have b4358 : edgeBlock 11 77549 0 4 := fromChild (p := 590959) (by decide +kernel) b4357
  have b4359 : edgeBlock 11 77549 0 5 := by decide +kernel
  have b4360 : edgeBlock 11 77549 1 4 := joinBlocks b4358 b4359
  have b4361 : edgeBlock 11 77549 1 6 := by decide +kernel
  have b4362 : edgeBlock 11 77549 2 4 := joinBlocks b4360 b4361
  have b4363 : edgeBlock 11 77549 3 0 := joinBlocks grp270.2.1 b4362
  have b4364 : edgeBlock 11 77549 3 8 := by decide +kernel
  have b4365 : edgeBlock 11 77549 4 0 := joinBlocks b4363 b4364
  have b4366 : edgeBlock 11 77549 4 16 := by decide +kernel
  have b4367 : edgeBlock 11 77549 5 0 := joinBlocks b4365 b4366
  exact b4367

set_option maxHeartbeats 0 in
private theorem grp273 : edgeBlock 12 8539 0 3 := by
  have b4368 : edgeBlock 11 77549 5 32 := by decide +kernel
  have b4369 : edgeBlock 11 77549 6 0 := joinBlocks grp272 b4368
  have b4370 : edgeBlock 11 77549 6 64 := by decide +kernel
  have b4371 : edgeBlock 11 77549 7 0 := joinBlocks b4369 b4370
  have b4372 : edgeBlock 11 77549 7 128 := by decide +kernel
  have b4373 : edgeBlock 11 77549 8 0 := joinBlocks b4371 b4372
  have b4374 : edgeBlock 11 77549 8 256 := by decide +kernel
  have b4375 : edgeBlock 11 77549 9 0 := joinBlocks b4373 b4374
  have b4376 : edgeBlock 11 77549 9 512 := by decide +kernel
  have b4377 : edgeBlock 11 77549 10 0 := joinBlocks b4375 b4376
  have b4378 : edgeBlock 11 77549 10 1024 := by decide +kernel
  have b4379 : edgeBlock 11 77549 11 0 := joinBlocks b4377 b4378
  have b4380 : edgeBlock 11 77549 11 2048 := by decide +kernel
  have b4381 : edgeBlock 11 77549 12 0 := joinBlocks b4379 b4380
  have b4382 : passed 12 77549 := fromEdges (by decide +kernel) b4381
  have b4383 : edgeBlock 12 8539 0 3 := fromChild (p := 77549) (by decide +kernel) b4382
  exact b4383

set_option maxHeartbeats 0 in
private theorem grp274 : edgeBlock 12 8539 2 0 ∧ edgeBlock 12 8539 1 4 ∧ edgeBlock 12 8539 0 6 ∧ edgeBlock 11 134777 6 0 ∧ edgeBlock 11 134777 6 64 := by
  have b4384 : edgeBlock 12 8539 1 2 := joinBlocks grp270.1 grp273
  have b4385 : edgeBlock 12 8539 2 0 := joinBlocks grp269.2.2.2.2 b4384
  have b4386 : edgeBlock 12 8539 1 4 := by decide +kernel
  have b4387 : edgeBlock 12 8539 0 6 := by decide +kernel
  have b4388 : edgeBlock 11 134777 2 0 := by decide +kernel
  have b4389 : edgeBlock 11 134777 1 4 := by decide +kernel
  have b4390 : edgeBlock 11 134777 1 6 := by decide +kernel
  have b4391 : edgeBlock 11 134777 2 4 := joinBlocks b4389 b4390
  have b4392 : edgeBlock 11 134777 3 0 := joinBlocks b4388 b4391
  have b4393 : edgeBlock 11 134777 3 8 := by decide +kernel
  have b4394 : edgeBlock 11 134777 4 0 := joinBlocks b4392 b4393
  have b4395 : edgeBlock 11 134777 4 16 := by decide +kernel
  have b4396 : edgeBlock 11 134777 5 0 := joinBlocks b4394 b4395
  have b4397 : edgeBlock 11 134777 5 32 := by decide +kernel
  have b4398 : edgeBlock 11 134777 6 0 := joinBlocks b4396 b4397
  have b4399 : edgeBlock 11 134777 6 64 := by decide +kernel
  exact ⟨b4385, b4386, b4387, b4398, b4399⟩

set_option maxHeartbeats 0 in
private theorem grp275 : edgeBlock 12 8539 3 0 ∧ edgeBlock 12 8539 2 8 ∧ edgeBlock 12 8539 2 12 := by
  have b4400 : edgeBlock 11 134777 7 0 := joinBlocks grp274.2.2.2.1 grp274.2.2.2.2
  have b4401 : edgeBlock 11 134777 7 128 := by decide +kernel
  have b4402 : edgeBlock 11 134777 8 0 := joinBlocks b4400 b4401
  have b4403 : edgeBlock 11 134777 8 256 := by decide +kernel
  have b4404 : edgeBlock 11 134777 9 0 := joinBlocks b4402 b4403
  have b4405 : edgeBlock 11 134777 9 512 := by decide +kernel
  have b4406 : edgeBlock 11 134777 10 0 := joinBlocks b4404 b4405
  have b4407 : edgeBlock 11 134777 10 1024 := by decide +kernel
  have b4408 : edgeBlock 11 134777 11 0 := joinBlocks b4406 b4407
  have b4409 : passed 12 134777 := fromEdges (by decide +kernel) b4408
  have b4410 : edgeBlock 12 8539 0 7 := fromChild (p := 134777) (by decide +kernel) b4409
  have b4411 : edgeBlock 12 8539 1 6 := joinBlocks grp274.2.2.1 b4410
  have b4412 : edgeBlock 12 8539 2 4 := joinBlocks grp274.2.1 b4411
  have b4413 : edgeBlock 12 8539 3 0 := joinBlocks grp274.1 b4412
  have b4414 : edgeBlock 12 8539 2 8 := by decide +kernel
  have b4415 : edgeBlock 12 8539 2 12 := by decide +kernel
  exact ⟨b4413, b4414, b4415⟩

set_option maxHeartbeats 0 in
private theorem grp276 : edgeBlock 12 8539 10 0 := by
  have b4416 : edgeBlock 12 8539 3 8 := joinBlocks grp275.2.1 grp275.2.2
  have b4417 : edgeBlock 12 8539 4 0 := joinBlocks grp275.1 b4416
  have b4418 : edgeBlock 12 8539 4 16 := by decide +kernel
  have b4419 : edgeBlock 12 8539 5 0 := joinBlocks b4417 b4418
  have b4420 : edgeBlock 12 8539 4 32 := by decide +kernel
  have b4421 : edgeBlock 12 8539 4 48 := by decide +kernel
  have b4422 : edgeBlock 12 8539 5 32 := joinBlocks b4420 b4421
  have b4423 : edgeBlock 12 8539 6 0 := joinBlocks b4419 b4422
  have b4424 : edgeBlock 12 8539 6 64 := by decide +kernel
  have b4425 : edgeBlock 12 8539 7 0 := joinBlocks b4423 b4424
  have b4426 : edgeBlock 12 8539 7 128 := by decide +kernel
  have b4427 : edgeBlock 12 8539 8 0 := joinBlocks b4425 b4426
  have b4428 : edgeBlock 12 8539 8 256 := by decide +kernel
  have b4429 : edgeBlock 12 8539 9 0 := joinBlocks b4427 b4428
  have b4430 : edgeBlock 12 8539 9 512 := by decide +kernel
  have b4431 : edgeBlock 12 8539 10 0 := joinBlocks b4429 b4430
  exact b4431

set_option maxHeartbeats 0 in
private theorem grp277 : edgeBlock 13 2797 1 0 ∧ edgeBlock 13 2797 0 2 ∧ edgeBlock 12 31247 0 0 ∧ edgeBlock 11 154027 5 0 ∧ edgeBlock 11 154027 5 32 := by
  have b4432 : edgeBlock 12 8539 10 1024 := by decide +kernel
  have b4433 : edgeBlock 12 8539 11 0 := joinBlocks grp276 b4432
  have b4434 : edgeBlock 12 8539 11 2048 := by decide +kernel
  have b4435 : edgeBlock 12 8539 12 0 := joinBlocks b4433 b4434
  have b4436 : edgeBlock 12 8539 12 4096 := by decide +kernel
  have b4437 : edgeBlock 12 8539 13 0 := joinBlocks b4435 b4436
  have b4438 : passed 13 8539 := fromEdges (by decide +kernel) b4437
  have b4439 : edgeBlock 13 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b4438
  have b4440 : edgeBlock 13 2797 0 1 := by decide +kernel
  have b4441 : edgeBlock 13 2797 1 0 := joinBlocks b4439 b4440
  have b4442 : edgeBlock 13 2797 0 2 := by decide +kernel
  have b4443 : edgeBlock 12 31247 0 0 := by decide +kernel
  have b4444 : edgeBlock 11 154027 4 0 := by decide +kernel
  have b4445 : edgeBlock 11 154027 4 16 := by decide +kernel
  have b4446 : edgeBlock 11 154027 5 0 := joinBlocks b4444 b4445
  have b4447 : edgeBlock 11 154027 5 32 := by decide +kernel
  exact ⟨b4441, b4442, b4443, b4446, b4447⟩

set_option maxHeartbeats 0 in
private theorem grp278 : edgeBlock 12 31247 2 0 := by
  have b4448 : edgeBlock 11 154027 6 0 := joinBlocks grp277.2.2.2.1 grp277.2.2.2.2
  have b4449 : edgeBlock 11 154027 6 64 := by decide +kernel
  have b4450 : edgeBlock 11 154027 7 0 := joinBlocks b4448 b4449
  have b4451 : edgeBlock 11 154027 7 128 := by decide +kernel
  have b4452 : edgeBlock 11 154027 8 0 := joinBlocks b4450 b4451
  have b4453 : edgeBlock 11 154027 8 256 := by decide +kernel
  have b4454 : edgeBlock 11 154027 9 0 := joinBlocks b4452 b4453
  have b4455 : edgeBlock 11 154027 9 512 := by decide +kernel
  have b4456 : edgeBlock 11 154027 10 0 := joinBlocks b4454 b4455
  have b4457 : edgeBlock 11 154027 10 1024 := by decide +kernel
  have b4458 : edgeBlock 11 154027 11 0 := joinBlocks b4456 b4457
  have b4459 : passed 12 154027 := fromEdges (by decide +kernel) b4458
  have b4460 : edgeBlock 12 31247 0 1 := fromChild (p := 154027) (by decide +kernel) b4459
  have b4461 : edgeBlock 12 31247 1 0 := joinBlocks grp277.2.2.1 b4460
  have b4462 : edgeBlock 12 31247 1 2 := by decide +kernel
  have b4463 : edgeBlock 12 31247 2 0 := joinBlocks b4461 b4462
  exact b4463

set_option maxHeartbeats 0 in
private theorem grp279 : edgeBlock 12 31247 10 0 := by
  have b4464 : edgeBlock 12 31247 2 4 := by decide +kernel
  have b4465 : edgeBlock 12 31247 3 0 := joinBlocks grp278 b4464
  have b4466 : edgeBlock 12 31247 3 8 := by decide +kernel
  have b4467 : edgeBlock 12 31247 4 0 := joinBlocks b4465 b4466
  have b4468 : edgeBlock 12 31247 4 16 := by decide +kernel
  have b4469 : edgeBlock 12 31247 5 0 := joinBlocks b4467 b4468
  have b4470 : edgeBlock 12 31247 5 32 := by decide +kernel
  have b4471 : edgeBlock 12 31247 6 0 := joinBlocks b4469 b4470
  have b4472 : edgeBlock 12 31247 6 64 := by decide +kernel
  have b4473 : edgeBlock 12 31247 7 0 := joinBlocks b4471 b4472
  have b4474 : edgeBlock 12 31247 7 128 := by decide +kernel
  have b4475 : edgeBlock 12 31247 8 0 := joinBlocks b4473 b4474
  have b4476 : edgeBlock 12 31247 8 256 := by decide +kernel
  have b4477 : edgeBlock 12 31247 9 0 := joinBlocks b4475 b4476
  have b4478 : edgeBlock 12 31247 9 512 := by decide +kernel
  have b4479 : edgeBlock 12 31247 10 0 := joinBlocks b4477 b4478
  exact b4479

set_option maxHeartbeats 0 in
private theorem grp280 : edgeBlock 13 2797 2 0 ∧ edgeBlock 13 2797 1 4 ∧ edgeBlock 12 48541 11 0 := by
  have b4480 : edgeBlock 12 31247 10 1024 := by decide +kernel
  have b4481 : edgeBlock 12 31247 11 0 := joinBlocks grp279 b4480
  have b4482 : edgeBlock 12 31247 11 2048 := by decide +kernel
  have b4483 : edgeBlock 12 31247 12 0 := joinBlocks b4481 b4482
  have b4484 : passed 13 31247 := fromEdges (by decide +kernel) b4483
  have b4485 : edgeBlock 13 2797 0 3 := fromChild (p := 31247) (by decide +kernel) b4484
  have b4486 : edgeBlock 13 2797 1 2 := joinBlocks grp277.2.1 b4485
  have b4487 : edgeBlock 13 2797 2 0 := joinBlocks grp277.1 b4486
  have b4488 : edgeBlock 13 2797 1 4 := by decide +kernel
  have b4489 : edgeBlock 12 48541 8 0 := by decide +kernel
  have b4490 : edgeBlock 12 48541 8 256 := by decide +kernel
  have b4491 : edgeBlock 12 48541 9 0 := joinBlocks b4489 b4490
  have b4492 : edgeBlock 12 48541 9 512 := by decide +kernel
  have b4493 : edgeBlock 12 48541 10 0 := joinBlocks b4491 b4492
  have b4494 : edgeBlock 12 48541 10 1024 := by decide +kernel
  have b4495 : edgeBlock 12 48541 11 0 := joinBlocks b4493 b4494
  exact ⟨b4487, b4488, b4495⟩

set_option maxHeartbeats 0 in
private theorem grp281 : edgeBlock 13 2797 4 0 ∧ edgeBlock 12 66643 7 0 ∧ edgeBlock 12 66643 7 128 := by
  have b4496 : passed 13 48541 := fromEdges (by decide +kernel) grp280.2.2
  have b4497 : edgeBlock 13 2797 0 6 := fromChild (p := 48541) (by decide +kernel) b4496
  have b4498 : edgeBlock 13 2797 0 7 := by decide +kernel
  have b4499 : edgeBlock 13 2797 1 6 := joinBlocks b4497 b4498
  have b4500 : edgeBlock 13 2797 2 4 := joinBlocks grp280.2.1 b4499
  have b4501 : edgeBlock 13 2797 3 0 := joinBlocks grp280.1 b4500
  have b4502 : edgeBlock 13 2797 3 8 := by decide +kernel
  have b4503 : edgeBlock 13 2797 4 0 := joinBlocks b4501 b4502
  have b4504 : edgeBlock 12 66643 4 0 := by decide +kernel
  have b4505 : edgeBlock 12 66643 4 16 := by decide +kernel
  have b4506 : edgeBlock 12 66643 5 0 := joinBlocks b4504 b4505
  have b4507 : edgeBlock 12 66643 5 32 := by decide +kernel
  have b4508 : edgeBlock 12 66643 6 0 := joinBlocks b4506 b4507
  have b4509 : edgeBlock 12 66643 6 64 := by decide +kernel
  have b4510 : edgeBlock 12 66643 7 0 := joinBlocks b4508 b4509
  have b4511 : edgeBlock 12 66643 7 128 := by decide +kernel
  exact ⟨b4503, b4510, b4511⟩

set_option maxHeartbeats 0 in
private theorem grp282 : edgeBlock 13 2797 5 0 := by
  have b4512 : edgeBlock 12 66643 8 0 := joinBlocks grp281.2.1 grp281.2.2
  have b4513 : edgeBlock 12 66643 8 256 := by decide +kernel
  have b4514 : edgeBlock 12 66643 9 0 := joinBlocks b4512 b4513
  have b4515 : edgeBlock 12 66643 9 512 := by decide +kernel
  have b4516 : edgeBlock 12 66643 10 0 := joinBlocks b4514 b4515
  have b4517 : passed 13 66643 := fromEdges (by decide +kernel) b4516
  have b4518 : edgeBlock 13 2797 0 16 := fromChild (p := 66643) (by decide +kernel) b4517
  have b4519 : edgeBlock 13 2797 0 17 := by decide +kernel
  have b4520 : edgeBlock 13 2797 1 16 := joinBlocks b4518 b4519
  have b4521 : edgeBlock 13 2797 1 18 := by decide +kernel
  have b4522 : edgeBlock 13 2797 2 16 := joinBlocks b4520 b4521
  have b4523 : edgeBlock 13 2797 2 20 := by decide +kernel
  have b4524 : edgeBlock 13 2797 3 16 := joinBlocks b4522 b4523
  have b4525 : edgeBlock 13 2797 3 24 := by decide +kernel
  have b4526 : edgeBlock 13 2797 4 16 := joinBlocks b4524 b4525
  have b4527 : edgeBlock 13 2797 5 0 := joinBlocks grp281.1 b4526
  exact b4527

set_option maxHeartbeats 0 in
private theorem grp283 : edgeBlock 13 2797 12 0 := by
  have b4528 : edgeBlock 13 2797 4 32 := by decide +kernel
  have b4529 : edgeBlock 13 2797 4 48 := by decide +kernel
  have b4530 : edgeBlock 13 2797 5 32 := joinBlocks b4528 b4529
  have b4531 : edgeBlock 13 2797 6 0 := joinBlocks grp282 b4530
  have b4532 : edgeBlock 13 2797 6 64 := by decide +kernel
  have b4533 : edgeBlock 13 2797 7 0 := joinBlocks b4531 b4532
  have b4534 : edgeBlock 13 2797 7 128 := by decide +kernel
  have b4535 : edgeBlock 13 2797 8 0 := joinBlocks b4533 b4534
  have b4536 : edgeBlock 13 2797 8 256 := by decide +kernel
  have b4537 : edgeBlock 13 2797 9 0 := joinBlocks b4535 b4536
  have b4538 : edgeBlock 13 2797 9 512 := by decide +kernel
  have b4539 : edgeBlock 13 2797 10 0 := joinBlocks b4537 b4538
  have b4540 : edgeBlock 13 2797 10 1024 := by decide +kernel
  have b4541 : edgeBlock 13 2797 11 0 := joinBlocks b4539 b4540
  have b4542 : edgeBlock 13 2797 11 2048 := by decide +kernel
  have b4543 : edgeBlock 13 2797 12 0 := joinBlocks b4541 b4542
  exact b4543

set_option maxHeartbeats 0 in
private theorem grp284 : edgeBlock 14 419 2 0 ∧ edgeBlock 12 38321 5 0 := by
  have b4544 : edgeBlock 13 2797 12 4096 := by decide +kernel
  have b4545 : edgeBlock 13 2797 13 0 := joinBlocks grp283 b4544
  have b4546 : passed 14 2797 := fromEdges (by decide +kernel) b4545
  have b4547 : edgeBlock 14 419 0 1 := fromChild (p := 2797) (by decide +kernel) b4546
  have b4548 : edgeBlock 14 419 1 0 := joinBlocks grp269.2.2.2.1 b4547
  have b4549 : edgeBlock 14 419 1 2 := by decide +kernel
  have b4550 : edgeBlock 14 419 2 0 := joinBlocks b4548 b4549
  have b4551 : edgeBlock 12 38321 1 0 := by decide +kernel
  have b4552 : edgeBlock 12 38321 1 2 := by decide +kernel
  have b4553 : edgeBlock 12 38321 2 0 := joinBlocks b4551 b4552
  have b4554 : edgeBlock 12 38321 2 4 := by decide +kernel
  have b4555 : edgeBlock 12 38321 3 0 := joinBlocks b4553 b4554
  have b4556 : edgeBlock 12 38321 3 8 := by decide +kernel
  have b4557 : edgeBlock 12 38321 4 0 := joinBlocks b4555 b4556
  have b4558 : edgeBlock 12 38321 4 16 := by decide +kernel
  have b4559 : edgeBlock 12 38321 5 0 := joinBlocks b4557 b4558
  exact ⟨b4550, b4559⟩

set_option maxHeartbeats 0 in
private theorem grp285 : edgeBlock 13 7253 1 0 := by
  have b4560 : edgeBlock 12 38321 5 32 := by decide +kernel
  have b4561 : edgeBlock 12 38321 6 0 := joinBlocks grp284.2 b4560
  have b4562 : edgeBlock 12 38321 6 64 := by decide +kernel
  have b4563 : edgeBlock 12 38321 7 0 := joinBlocks b4561 b4562
  have b4564 : edgeBlock 12 38321 7 128 := by decide +kernel
  have b4565 : edgeBlock 12 38321 8 0 := joinBlocks b4563 b4564
  have b4566 : edgeBlock 12 38321 8 256 := by decide +kernel
  have b4567 : edgeBlock 12 38321 9 0 := joinBlocks b4565 b4566
  have b4568 : edgeBlock 12 38321 9 512 := by decide +kernel
  have b4569 : edgeBlock 12 38321 10 0 := joinBlocks b4567 b4568
  have b4570 : edgeBlock 12 38321 10 1024 := by decide +kernel
  have b4571 : edgeBlock 12 38321 11 0 := joinBlocks b4569 b4570
  have b4572 : passed 13 38321 := fromEdges (by decide +kernel) b4571
  have b4573 : edgeBlock 13 7253 0 0 := fromChild (p := 38321) (by decide +kernel) b4572
  have b4574 : edgeBlock 13 7253 0 1 := by decide +kernel
  have b4575 : edgeBlock 13 7253 1 0 := joinBlocks b4573 b4574
  exact b4575

set_option maxHeartbeats 0 in
private theorem grp286 : edgeBlock 13 7253 9 0 := by
  have b4576 : edgeBlock 13 7253 1 2 := by decide +kernel
  have b4577 : edgeBlock 13 7253 2 0 := joinBlocks grp285 b4576
  have b4578 : edgeBlock 13 7253 2 4 := by decide +kernel
  have b4579 : edgeBlock 13 7253 3 0 := joinBlocks b4577 b4578
  have b4580 : edgeBlock 13 7253 3 8 := by decide +kernel
  have b4581 : edgeBlock 13 7253 4 0 := joinBlocks b4579 b4580
  have b4582 : edgeBlock 13 7253 4 16 := by decide +kernel
  have b4583 : edgeBlock 13 7253 5 0 := joinBlocks b4581 b4582
  have b4584 : edgeBlock 13 7253 5 32 := by decide +kernel
  have b4585 : edgeBlock 13 7253 6 0 := joinBlocks b4583 b4584
  have b4586 : edgeBlock 13 7253 6 64 := by decide +kernel
  have b4587 : edgeBlock 13 7253 7 0 := joinBlocks b4585 b4586
  have b4588 : edgeBlock 13 7253 7 128 := by decide +kernel
  have b4589 : edgeBlock 13 7253 8 0 := joinBlocks b4587 b4588
  have b4590 : edgeBlock 13 7253 8 256 := by decide +kernel
  have b4591 : edgeBlock 13 7253 9 0 := joinBlocks b4589 b4590
  exact b4591

set_option maxHeartbeats 0 in
private theorem grp287 : edgeBlock 14 419 4 0 ∧ edgeBlock 14 419 0 16 := by
  have b4592 : edgeBlock 13 7253 9 512 := by decide +kernel
  have b4593 : edgeBlock 13 7253 10 0 := joinBlocks grp286 b4592
  have b4594 : edgeBlock 13 7253 10 1024 := by decide +kernel
  have b4595 : edgeBlock 13 7253 11 0 := joinBlocks b4593 b4594
  have b4596 : edgeBlock 13 7253 11 2048 := by decide +kernel
  have b4597 : edgeBlock 13 7253 12 0 := joinBlocks b4595 b4596
  have b4598 : passed 14 7253 := fromEdges (by decide +kernel) b4597
  have b4599 : edgeBlock 14 419 0 4 := fromChild (p := 7253) (by decide +kernel) b4598
  have b4600 : edgeBlock 14 419 0 5 := by decide +kernel
  have b4601 : edgeBlock 14 419 1 4 := joinBlocks b4599 b4600
  have b4602 : edgeBlock 14 419 1 6 := by decide +kernel
  have b4603 : edgeBlock 14 419 2 4 := joinBlocks b4601 b4602
  have b4604 : edgeBlock 14 419 3 0 := joinBlocks grp284.1 b4603
  have b4605 : edgeBlock 14 419 3 8 := by decide +kernel
  have b4606 : edgeBlock 14 419 4 0 := joinBlocks b4604 b4605
  have b4607 : edgeBlock 14 419 0 16 := by decide +kernel
  exact ⟨b4606, b4607⟩

set_option maxHeartbeats 0 in
private theorem grp288 : edgeBlock 14 419 6 0 ∧ edgeBlock 14 419 6 64 := by
  have b4608 : edgeBlock 14 419 0 17 := by decide +kernel
  have b4609 : edgeBlock 14 419 1 16 := joinBlocks grp287.2 b4608
  have b4610 : edgeBlock 14 419 1 18 := by decide +kernel
  have b4611 : edgeBlock 14 419 2 16 := joinBlocks b4609 b4610
  have b4612 : edgeBlock 14 419 2 20 := by decide +kernel
  have b4613 : edgeBlock 14 419 3 16 := joinBlocks b4611 b4612
  have b4614 : edgeBlock 14 419 3 24 := by decide +kernel
  have b4615 : edgeBlock 14 419 4 16 := joinBlocks b4613 b4614
  have b4616 : edgeBlock 14 419 5 0 := joinBlocks grp287.1 b4615
  have b4617 : edgeBlock 14 419 4 32 := by decide +kernel
  have b4618 : edgeBlock 14 419 4 48 := by decide +kernel
  have b4619 : edgeBlock 14 419 5 32 := joinBlocks b4617 b4618
  have b4620 : edgeBlock 14 419 6 0 := joinBlocks b4616 b4619
  have b4621 : edgeBlock 14 419 5 64 := by decide +kernel
  have b4622 : edgeBlock 14 419 5 96 := by decide +kernel
  have b4623 : edgeBlock 14 419 6 64 := joinBlocks b4621 b4622
  exact ⟨b4620, b4623⟩

set_option maxHeartbeats 0 in
private theorem grp289 : passed 15 419 := by
  have b4624 : edgeBlock 14 419 7 0 := joinBlocks grp288.1 grp288.2
  have b4625 : edgeBlock 14 419 7 128 := by decide +kernel
  have b4626 : edgeBlock 14 419 8 0 := joinBlocks b4624 b4625
  have b4627 : edgeBlock 14 419 8 256 := by decide +kernel
  have b4628 : edgeBlock 14 419 9 0 := joinBlocks b4626 b4627
  have b4629 : edgeBlock 14 419 9 512 := by decide +kernel
  have b4630 : edgeBlock 14 419 10 0 := joinBlocks b4628 b4629
  have b4631 : edgeBlock 14 419 10 1024 := by decide +kernel
  have b4632 : edgeBlock 14 419 11 0 := joinBlocks b4630 b4631
  have b4633 : edgeBlock 14 419 11 2048 := by decide +kernel
  have b4634 : edgeBlock 14 419 12 0 := joinBlocks b4632 b4633
  have b4635 : edgeBlock 14 419 12 4096 := by decide +kernel
  have b4636 : edgeBlock 14 419 13 0 := joinBlocks b4634 b4635
  have b4637 : edgeBlock 14 419 13 8192 := by decide +kernel
  have b4638 : edgeBlock 14 419 14 0 := joinBlocks b4636 b4637
  have b4639 : passed 15 419 := fromEdges (by decide +kernel) b4638
  exact b4639

set_option maxHeartbeats 0 in
private theorem grp290 : edgeBlock 15 79 0 0 ∧ edgeBlock 14 593 2 0 ∧ edgeBlock 13 5903 6 0 ∧ edgeBlock 13 5903 6 64 := by
  have b4640 : edgeBlock 15 79 0 0 := fromChild (p := 419) (by decide +kernel) grp289
  have b4641 : edgeBlock 14 593 2 0 := by decide +kernel
  have b4642 : edgeBlock 13 5903 2 0 := by decide +kernel
  have b4643 : edgeBlock 13 5903 1 4 := by decide +kernel
  have b4644 : edgeBlock 13 5903 0 6 := by decide +kernel
  have b4645 : edgeBlock 13 5903 0 7 := by decide +kernel
  have b4646 : edgeBlock 13 5903 1 6 := joinBlocks b4644 b4645
  have b4647 : edgeBlock 13 5903 2 4 := joinBlocks b4643 b4646
  have b4648 : edgeBlock 13 5903 3 0 := joinBlocks b4642 b4647
  have b4649 : edgeBlock 13 5903 3 8 := by decide +kernel
  have b4650 : edgeBlock 13 5903 4 0 := joinBlocks b4648 b4649
  have b4651 : edgeBlock 13 5903 4 16 := by decide +kernel
  have b4652 : edgeBlock 13 5903 5 0 := joinBlocks b4650 b4651
  have b4653 : edgeBlock 13 5903 5 32 := by decide +kernel
  have b4654 : edgeBlock 13 5903 6 0 := joinBlocks b4652 b4653
  have b4655 : edgeBlock 13 5903 6 64 := by decide +kernel
  exact ⟨b4640, b4641, b4654, b4655⟩

set_option maxHeartbeats 0 in
private theorem grp291 : edgeBlock 14 593 1 4 ∧ edgeBlock 14 593 1 6 := by
  have b4656 : edgeBlock 13 5903 7 0 := joinBlocks grp290.2.2.1 grp290.2.2.2
  have b4657 : edgeBlock 13 5903 7 128 := by decide +kernel
  have b4658 : edgeBlock 13 5903 8 0 := joinBlocks b4656 b4657
  have b4659 : edgeBlock 13 5903 8 256 := by decide +kernel
  have b4660 : edgeBlock 13 5903 9 0 := joinBlocks b4658 b4659
  have b4661 : edgeBlock 13 5903 9 512 := by decide +kernel
  have b4662 : edgeBlock 13 5903 10 0 := joinBlocks b4660 b4661
  have b4663 : edgeBlock 13 5903 10 1024 := by decide +kernel
  have b4664 : edgeBlock 13 5903 11 0 := joinBlocks b4662 b4663
  have b4665 : edgeBlock 13 5903 11 2048 := by decide +kernel
  have b4666 : edgeBlock 13 5903 12 0 := joinBlocks b4664 b4665
  have b4667 : passed 14 5903 := fromEdges (by decide +kernel) b4666
  have b4668 : edgeBlock 14 593 0 4 := fromChild (p := 5903) (by decide +kernel) b4667
  have b4669 : edgeBlock 14 593 0 5 := by decide +kernel
  have b4670 : edgeBlock 14 593 1 4 := joinBlocks b4668 b4669
  have b4671 : edgeBlock 14 593 1 6 := by decide +kernel
  exact ⟨b4670, b4671⟩

set_option maxHeartbeats 0 in
private theorem grp292 : edgeBlock 14 593 4 0 ∧ edgeBlock 14 593 1 16 ∧ edgeBlock 14 593 1 18 := by
  have b4672 : edgeBlock 14 593 2 4 := joinBlocks grp291.1 grp291.2
  have b4673 : edgeBlock 14 593 3 0 := joinBlocks grp290.2.1 b4672
  have b4674 : edgeBlock 14 593 3 8 := by decide +kernel
  have b4675 : edgeBlock 14 593 4 0 := joinBlocks b4673 b4674
  have b4676 : edgeBlock 13 22229 7 0 := by decide +kernel
  have b4677 : edgeBlock 13 22229 7 128 := by decide +kernel
  have b4678 : edgeBlock 13 22229 8 0 := joinBlocks b4676 b4677
  have b4679 : edgeBlock 13 22229 8 256 := by decide +kernel
  have b4680 : edgeBlock 13 22229 9 0 := joinBlocks b4678 b4679
  have b4681 : edgeBlock 13 22229 9 512 := by decide +kernel
  have b4682 : edgeBlock 13 22229 10 0 := joinBlocks b4680 b4681
  have b4683 : passed 14 22229 := fromEdges (by decide +kernel) b4682
  have b4684 : edgeBlock 14 593 0 16 := fromChild (p := 22229) (by decide +kernel) b4683
  have b4685 : edgeBlock 14 593 0 17 := by decide +kernel
  have b4686 : edgeBlock 14 593 1 16 := joinBlocks b4684 b4685
  have b4687 : edgeBlock 14 593 1 18 := by decide +kernel
  exact ⟨b4675, b4686, b4687⟩

set_option maxHeartbeats 0 in
private theorem grp293 : edgeBlock 14 593 9 0 := by
  have b4688 : edgeBlock 14 593 2 16 := joinBlocks grp292.2.1 grp292.2.2
  have b4689 : edgeBlock 14 593 2 20 := by decide +kernel
  have b4690 : edgeBlock 14 593 3 16 := joinBlocks b4688 b4689
  have b4691 : edgeBlock 14 593 3 24 := by decide +kernel
  have b4692 : edgeBlock 14 593 4 16 := joinBlocks b4690 b4691
  have b4693 : edgeBlock 14 593 5 0 := joinBlocks grp292.1 b4692
  have b4694 : edgeBlock 14 593 5 32 := by decide +kernel
  have b4695 : edgeBlock 14 593 6 0 := joinBlocks b4693 b4694
  have b4696 : edgeBlock 14 593 5 64 := by decide +kernel
  have b4697 : edgeBlock 14 593 5 96 := by decide +kernel
  have b4698 : edgeBlock 14 593 6 64 := joinBlocks b4696 b4697
  have b4699 : edgeBlock 14 593 7 0 := joinBlocks b4695 b4698
  have b4700 : edgeBlock 14 593 7 128 := by decide +kernel
  have b4701 : edgeBlock 14 593 8 0 := joinBlocks b4699 b4700
  have b4702 : edgeBlock 14 593 8 256 := by decide +kernel
  have b4703 : edgeBlock 14 593 9 0 := joinBlocks b4701 b4702
  exact b4703

set_option maxHeartbeats 0 in
private theorem grp294 : edgeBlock 15 79 3 0 ∧ edgeBlock 15 79 0 8 := by
  have b4704 : edgeBlock 14 593 9 512 := by decide +kernel
  have b4705 : edgeBlock 14 593 10 0 := joinBlocks grp293 b4704
  have b4706 : edgeBlock 14 593 10 1024 := by decide +kernel
  have b4707 : edgeBlock 14 593 11 0 := joinBlocks b4705 b4706
  have b4708 : edgeBlock 14 593 11 2048 := by decide +kernel
  have b4709 : edgeBlock 14 593 12 0 := joinBlocks b4707 b4708
  have b4710 : edgeBlock 14 593 12 4096 := by decide +kernel
  have b4711 : edgeBlock 14 593 13 0 := joinBlocks b4709 b4710
  have b4712 : passed 15 593 := fromEdges (by decide +kernel) b4711
  have b4713 : edgeBlock 15 79 0 1 := fromChild (p := 593) (by decide +kernel) b4712
  have b4714 : edgeBlock 15 79 1 0 := joinBlocks grp290.1 b4713
  have b4715 : edgeBlock 15 79 1 2 := by decide +kernel
  have b4716 : edgeBlock 15 79 2 0 := joinBlocks b4714 b4715
  have b4717 : edgeBlock 15 79 2 4 := by decide +kernel
  have b4718 : edgeBlock 15 79 3 0 := joinBlocks b4716 b4717
  have b4719 : edgeBlock 15 79 0 8 := by decide +kernel
  exact ⟨b4718, b4719⟩

set_option maxHeartbeats 0 in
private theorem grp295 : edgeBlock 13 6397 10 0 ∧ edgeBlock 13 6397 10 1024 := by
  have b4720 : edgeBlock 13 6397 3 0 := by decide +kernel
  have b4721 : edgeBlock 13 6397 3 8 := by decide +kernel
  have b4722 : edgeBlock 13 6397 4 0 := joinBlocks b4720 b4721
  have b4723 : edgeBlock 13 6397 4 16 := by decide +kernel
  have b4724 : edgeBlock 13 6397 5 0 := joinBlocks b4722 b4723
  have b4725 : edgeBlock 13 6397 5 32 := by decide +kernel
  have b4726 : edgeBlock 13 6397 6 0 := joinBlocks b4724 b4725
  have b4727 : edgeBlock 13 6397 6 64 := by decide +kernel
  have b4728 : edgeBlock 13 6397 7 0 := joinBlocks b4726 b4727
  have b4729 : edgeBlock 13 6397 7 128 := by decide +kernel
  have b4730 : edgeBlock 13 6397 8 0 := joinBlocks b4728 b4729
  have b4731 : edgeBlock 13 6397 8 256 := by decide +kernel
  have b4732 : edgeBlock 13 6397 9 0 := joinBlocks b4730 b4731
  have b4733 : edgeBlock 13 6397 9 512 := by decide +kernel
  have b4734 : edgeBlock 13 6397 10 0 := joinBlocks b4732 b4733
  have b4735 : edgeBlock 13 6397 10 1024 := by decide +kernel
  exact ⟨b4734, b4735⟩

set_option maxHeartbeats 0 in
private theorem grp296 : edgeBlock 14 1223 5 0 ∧ edgeBlock 14 1223 5 32 := by
  have b4736 : edgeBlock 13 6397 11 0 := joinBlocks grp295.1 grp295.2
  have b4737 : edgeBlock 13 6397 11 2048 := by decide +kernel
  have b4738 : edgeBlock 13 6397 12 0 := joinBlocks b4736 b4737
  have b4739 : passed 14 6397 := fromEdges (by decide +kernel) b4738
  have b4740 : edgeBlock 14 1223 0 0 := fromChild (p := 6397) (by decide +kernel) b4739
  have b4741 : edgeBlock 14 1223 0 1 := by decide +kernel
  have b4742 : edgeBlock 14 1223 1 0 := joinBlocks b4740 b4741
  have b4743 : edgeBlock 14 1223 1 2 := by decide +kernel
  have b4744 : edgeBlock 14 1223 2 0 := joinBlocks b4742 b4743
  have b4745 : edgeBlock 14 1223 2 4 := by decide +kernel
  have b4746 : edgeBlock 14 1223 3 0 := joinBlocks b4744 b4745
  have b4747 : edgeBlock 14 1223 3 8 := by decide +kernel
  have b4748 : edgeBlock 14 1223 4 0 := joinBlocks b4746 b4747
  have b4749 : edgeBlock 14 1223 4 16 := by decide +kernel
  have b4750 : edgeBlock 14 1223 5 0 := joinBlocks b4748 b4749
  have b4751 : edgeBlock 14 1223 5 32 := by decide +kernel
  exact ⟨b4750, b4751⟩

set_option maxHeartbeats 0 in
private theorem grp297 : edgeBlock 15 79 1 8 := by
  have b4752 : edgeBlock 14 1223 6 0 := joinBlocks grp296.1 grp296.2
  have b4753 : edgeBlock 14 1223 6 64 := by decide +kernel
  have b4754 : edgeBlock 14 1223 7 0 := joinBlocks b4752 b4753
  have b4755 : edgeBlock 14 1223 7 128 := by decide +kernel
  have b4756 : edgeBlock 14 1223 8 0 := joinBlocks b4754 b4755
  have b4757 : edgeBlock 14 1223 8 256 := by decide +kernel
  have b4758 : edgeBlock 14 1223 9 0 := joinBlocks b4756 b4757
  have b4759 : edgeBlock 14 1223 9 512 := by decide +kernel
  have b4760 : edgeBlock 14 1223 10 0 := joinBlocks b4758 b4759
  have b4761 : edgeBlock 14 1223 10 1024 := by decide +kernel
  have b4762 : edgeBlock 14 1223 11 0 := joinBlocks b4760 b4761
  have b4763 : edgeBlock 14 1223 11 2048 := by decide +kernel
  have b4764 : edgeBlock 14 1223 12 0 := joinBlocks b4762 b4763
  have b4765 : passed 15 1223 := fromEdges (by decide +kernel) b4764
  have b4766 : edgeBlock 15 79 0 9 := fromChild (p := 1223) (by decide +kernel) b4765
  have b4767 : edgeBlock 15 79 1 8 := joinBlocks grp294.2 b4766
  exact b4767

set_option maxHeartbeats 0 in
private theorem grp298 : edgeBlock 15 79 5 0 ∧ edgeBlock 15 79 4 32 := by
  have b4768 : edgeBlock 15 79 1 10 := by decide +kernel
  have b4769 : edgeBlock 15 79 2 8 := joinBlocks grp297 b4768
  have b4770 : edgeBlock 15 79 2 12 := by decide +kernel
  have b4771 : edgeBlock 15 79 3 8 := joinBlocks b4769 b4770
  have b4772 : edgeBlock 15 79 4 0 := joinBlocks grp294.1 b4771
  have b4773 : edgeBlock 15 79 4 16 := by decide +kernel
  have b4774 : edgeBlock 15 79 5 0 := joinBlocks b4772 b4773
  have b4775 : edgeBlock 15 79 2 32 := by decide +kernel
  have b4776 : edgeBlock 15 79 1 36 := by decide +kernel
  have b4777 : edgeBlock 15 79 1 38 := by decide +kernel
  have b4778 : edgeBlock 15 79 2 36 := joinBlocks b4776 b4777
  have b4779 : edgeBlock 15 79 3 32 := joinBlocks b4775 b4778
  have b4780 : edgeBlock 15 79 2 40 := by decide +kernel
  have b4781 : edgeBlock 15 79 2 44 := by decide +kernel
  have b4782 : edgeBlock 15 79 3 40 := joinBlocks b4780 b4781
  have b4783 : edgeBlock 15 79 4 32 := joinBlocks b4779 b4782
  exact ⟨b4774, b4783⟩

set_option maxHeartbeats 0 in
private theorem grp299 : edgeBlock 15 79 7 0 ∧ edgeBlock 15 79 7 128 := by
  have b4784 : edgeBlock 15 79 4 48 := by decide +kernel
  have b4785 : edgeBlock 15 79 5 32 := joinBlocks grp298.2 b4784
  have b4786 : edgeBlock 15 79 6 0 := joinBlocks grp298.1 b4785
  have b4787 : edgeBlock 15 79 3 64 := by decide +kernel
  have b4788 : edgeBlock 15 79 3 72 := by decide +kernel
  have b4789 : edgeBlock 15 79 4 64 := joinBlocks b4787 b4788
  have b4790 : edgeBlock 15 79 4 80 := by decide +kernel
  have b4791 : edgeBlock 15 79 5 64 := joinBlocks b4789 b4790
  have b4792 : edgeBlock 15 79 5 96 := by decide +kernel
  have b4793 : edgeBlock 15 79 6 64 := joinBlocks b4791 b4792
  have b4794 : edgeBlock 15 79 7 0 := joinBlocks b4786 b4793
  have b4795 : edgeBlock 15 79 5 128 := by decide +kernel
  have b4796 : edgeBlock 15 79 5 160 := by decide +kernel
  have b4797 : edgeBlock 15 79 6 128 := joinBlocks b4795 b4796
  have b4798 : edgeBlock 15 79 6 192 := by decide +kernel
  have b4799 : edgeBlock 15 79 7 128 := joinBlocks b4797 b4798
  exact ⟨b4794, b4799⟩

set_option maxHeartbeats 0 in
private theorem grp300 : passed 16 79 := by
  have b4800 : edgeBlock 15 79 8 0 := joinBlocks grp299.1 grp299.2
  have b4801 : edgeBlock 15 79 7 256 := by decide +kernel
  have b4802 : edgeBlock 15 79 7 384 := by decide +kernel
  have b4803 : edgeBlock 15 79 8 256 := joinBlocks b4801 b4802
  have b4804 : edgeBlock 15 79 9 0 := joinBlocks b4800 b4803
  have b4805 : edgeBlock 15 79 9 512 := by decide +kernel
  have b4806 : edgeBlock 15 79 10 0 := joinBlocks b4804 b4805
  have b4807 : edgeBlock 15 79 10 1024 := by decide +kernel
  have b4808 : edgeBlock 15 79 11 0 := joinBlocks b4806 b4807
  have b4809 : edgeBlock 15 79 11 2048 := by decide +kernel
  have b4810 : edgeBlock 15 79 12 0 := joinBlocks b4808 b4809
  have b4811 : edgeBlock 15 79 12 4096 := by decide +kernel
  have b4812 : edgeBlock 15 79 13 0 := joinBlocks b4810 b4811
  have b4813 : edgeBlock 15 79 13 8192 := by decide +kernel
  have b4814 : edgeBlock 15 79 14 0 := joinBlocks b4812 b4813
  have b4815 : passed 16 79 := fromEdges (by decide +kernel) b4814
  exact b4815

set_option maxHeartbeats 0 in
private theorem grp301 : seedBlock 5 0 ∧ seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 12 12809 2 0 ∧ edgeBlock 12 12809 1 4 ∧ edgeBlock 10 965117 4 0 := by
  have b4816 : seedBlock 0 30 := seedFromChild grp300
  have b4817 : seedBlock 0 31 := by decide +kernel
  have b4818 : seedBlock 1 30 := joinBlocks b4816 b4817
  have b4819 : seedBlock 2 28 := joinBlocks grp269.2.2.1 b4818
  have b4820 : seedBlock 3 24 := joinBlocks grp269.2.1 b4819
  have b4821 : seedBlock 4 16 := joinBlocks grp269.1 b4820
  have b4822 : seedBlock 5 0 := joinBlocks grp244.1 b4821
  have b4823 : seedBlock 1 32 := by decide +kernel
  have b4824 : seedBlock 0 34 := by decide +kernel
  have b4825 : edgeBlock 12 12809 2 0 := by decide +kernel
  have b4826 : edgeBlock 12 12809 1 4 := by decide +kernel
  have b4827 : edgeBlock 10 965117 2 0 := by decide +kernel
  have b4828 : edgeBlock 10 965117 2 4 := by decide +kernel
  have b4829 : edgeBlock 10 965117 3 0 := joinBlocks b4827 b4828
  have b4830 : edgeBlock 10 965117 3 8 := by decide +kernel
  have b4831 : edgeBlock 10 965117 4 0 := joinBlocks b4829 b4830
  exact ⟨b4822, b4823, b4824, b4825, b4826, b4831⟩

set_option maxHeartbeats 0 in
private theorem grp302 : edgeBlock 11 156971 0 0 := by
  have b4832 : edgeBlock 10 965117 4 16 := by decide +kernel
  have b4833 : edgeBlock 10 965117 5 0 := joinBlocks grp301.2.2.2.2.2 b4832
  have b4834 : edgeBlock 10 965117 5 32 := by decide +kernel
  have b4835 : edgeBlock 10 965117 6 0 := joinBlocks b4833 b4834
  have b4836 : edgeBlock 10 965117 6 64 := by decide +kernel
  have b4837 : edgeBlock 10 965117 7 0 := joinBlocks b4835 b4836
  have b4838 : edgeBlock 10 965117 7 128 := by decide +kernel
  have b4839 : edgeBlock 10 965117 8 0 := joinBlocks b4837 b4838
  have b4840 : edgeBlock 10 965117 8 256 := by decide +kernel
  have b4841 : edgeBlock 10 965117 9 0 := joinBlocks b4839 b4840
  have b4842 : edgeBlock 10 965117 9 512 := by decide +kernel
  have b4843 : edgeBlock 10 965117 10 0 := joinBlocks b4841 b4842
  have b4844 : edgeBlock 10 965117 10 1024 := by decide +kernel
  have b4845 : edgeBlock 10 965117 11 0 := joinBlocks b4843 b4844
  have b4846 : passed 11 965117 := fromEdges (by decide +kernel) b4845
  have b4847 : edgeBlock 11 156971 0 0 := fromChild (p := 965117) (by decide +kernel) b4846
  exact b4847

set_option maxHeartbeats 0 in
private theorem grp303 : edgeBlock 11 156971 8 0 := by
  have b4848 : edgeBlock 11 156971 0 1 := by decide +kernel
  have b4849 : edgeBlock 11 156971 1 0 := joinBlocks grp302 b4848
  have b4850 : edgeBlock 11 156971 1 2 := by decide +kernel
  have b4851 : edgeBlock 11 156971 2 0 := joinBlocks b4849 b4850
  have b4852 : edgeBlock 11 156971 2 4 := by decide +kernel
  have b4853 : edgeBlock 11 156971 3 0 := joinBlocks b4851 b4852
  have b4854 : edgeBlock 11 156971 3 8 := by decide +kernel
  have b4855 : edgeBlock 11 156971 4 0 := joinBlocks b4853 b4854
  have b4856 : edgeBlock 11 156971 4 16 := by decide +kernel
  have b4857 : edgeBlock 11 156971 5 0 := joinBlocks b4855 b4856
  have b4858 : edgeBlock 11 156971 5 32 := by decide +kernel
  have b4859 : edgeBlock 11 156971 6 0 := joinBlocks b4857 b4858
  have b4860 : edgeBlock 11 156971 6 64 := by decide +kernel
  have b4861 : edgeBlock 11 156971 7 0 := joinBlocks b4859 b4860
  have b4862 : edgeBlock 11 156971 7 128 := by decide +kernel
  have b4863 : edgeBlock 11 156971 8 0 := joinBlocks b4861 b4862
  exact b4863

set_option maxHeartbeats 0 in
private theorem grp304 : edgeBlock 12 12809 0 6 ∧ edgeBlock 11 218551 3 0 ∧ edgeBlock 11 218551 3 8 := by
  have b4864 : edgeBlock 11 156971 8 256 := by decide +kernel
  have b4865 : edgeBlock 11 156971 9 0 := joinBlocks grp303 b4864
  have b4866 : edgeBlock 11 156971 9 512 := by decide +kernel
  have b4867 : edgeBlock 11 156971 10 0 := joinBlocks b4865 b4866
  have b4868 : edgeBlock 11 156971 10 1024 := by decide +kernel
  have b4869 : edgeBlock 11 156971 11 0 := joinBlocks b4867 b4868
  have b4870 : passed 12 156971 := fromEdges (by decide +kernel) b4869
  have b4871 : edgeBlock 12 12809 0 6 := fromChild (p := 156971) (by decide +kernel) b4870
  have b4872 : edgeBlock 11 218551 0 0 := by decide +kernel
  have b4873 : edgeBlock 11 218551 0 1 := by decide +kernel
  have b4874 : edgeBlock 11 218551 1 0 := joinBlocks b4872 b4873
  have b4875 : edgeBlock 11 218551 1 2 := by decide +kernel
  have b4876 : edgeBlock 11 218551 2 0 := joinBlocks b4874 b4875
  have b4877 : edgeBlock 11 218551 2 4 := by decide +kernel
  have b4878 : edgeBlock 11 218551 3 0 := joinBlocks b4876 b4877
  have b4879 : edgeBlock 11 218551 3 8 := by decide +kernel
  exact ⟨b4871, b4878, b4879⟩

set_option maxHeartbeats 0 in
private theorem grp305 : passed 12 218551 := by
  have b4880 : edgeBlock 11 218551 4 0 := joinBlocks grp304.2.1 grp304.2.2
  have b4881 : edgeBlock 11 218551 4 16 := by decide +kernel
  have b4882 : edgeBlock 11 218551 5 0 := joinBlocks b4880 b4881
  have b4883 : edgeBlock 11 218551 5 32 := by decide +kernel
  have b4884 : edgeBlock 11 218551 6 0 := joinBlocks b4882 b4883
  have b4885 : edgeBlock 11 218551 6 64 := by decide +kernel
  have b4886 : edgeBlock 11 218551 7 0 := joinBlocks b4884 b4885
  have b4887 : edgeBlock 11 218551 7 128 := by decide +kernel
  have b4888 : edgeBlock 11 218551 8 0 := joinBlocks b4886 b4887
  have b4889 : edgeBlock 11 218551 8 256 := by decide +kernel
  have b4890 : edgeBlock 11 218551 9 0 := joinBlocks b4888 b4889
  have b4891 : edgeBlock 11 218551 9 512 := by decide +kernel
  have b4892 : edgeBlock 11 218551 10 0 := joinBlocks b4890 b4891
  have b4893 : edgeBlock 11 218551 10 1024 := by decide +kernel
  have b4894 : edgeBlock 11 218551 11 0 := joinBlocks b4892 b4893
  have b4895 : passed 12 218551 := fromEdges (by decide +kernel) b4894
  exact b4895

set_option maxHeartbeats 0 in
private theorem grp306 : edgeBlock 12 12809 9 0 := by
  have b4896 : edgeBlock 12 12809 0 7 := fromChild (p := 218551) (by decide +kernel) grp305
  have b4897 : edgeBlock 12 12809 1 6 := joinBlocks grp304.1 b4896
  have b4898 : edgeBlock 12 12809 2 4 := joinBlocks grp301.2.2.2.2.1 b4897
  have b4899 : edgeBlock 12 12809 3 0 := joinBlocks grp301.2.2.2.1 b4898
  have b4900 : edgeBlock 12 12809 3 8 := by decide +kernel
  have b4901 : edgeBlock 12 12809 4 0 := joinBlocks b4899 b4900
  have b4902 : edgeBlock 12 12809 4 16 := by decide +kernel
  have b4903 : edgeBlock 12 12809 5 0 := joinBlocks b4901 b4902
  have b4904 : edgeBlock 12 12809 5 32 := by decide +kernel
  have b4905 : edgeBlock 12 12809 6 0 := joinBlocks b4903 b4904
  have b4906 : edgeBlock 12 12809 6 64 := by decide +kernel
  have b4907 : edgeBlock 12 12809 7 0 := joinBlocks b4905 b4906
  have b4908 : edgeBlock 12 12809 7 128 := by decide +kernel
  have b4909 : edgeBlock 12 12809 8 0 := joinBlocks b4907 b4908
  have b4910 : edgeBlock 12 12809 8 256 := by decide +kernel
  have b4911 : edgeBlock 12 12809 9 0 := joinBlocks b4909 b4910
  exact b4911

set_option maxHeartbeats 0 in
private theorem grp307 : edgeBlock 13 1847 1 0 ∧ edgeBlock 13 1847 0 2 ∧ edgeBlock 12 23929 4 0 := by
  have b4912 : edgeBlock 12 12809 9 512 := by decide +kernel
  have b4913 : edgeBlock 12 12809 10 0 := joinBlocks grp306 b4912
  have b4914 : edgeBlock 12 12809 10 1024 := by decide +kernel
  have b4915 : edgeBlock 12 12809 11 0 := joinBlocks b4913 b4914
  have b4916 : edgeBlock 12 12809 11 2048 := by decide +kernel
  have b4917 : edgeBlock 12 12809 12 0 := joinBlocks b4915 b4916
  have b4918 : edgeBlock 12 12809 12 4096 := by decide +kernel
  have b4919 : edgeBlock 12 12809 13 0 := joinBlocks b4917 b4918
  have b4920 : passed 13 12809 := fromEdges (by decide +kernel) b4919
  have b4921 : edgeBlock 13 1847 0 0 := fromChild (p := 12809) (by decide +kernel) b4920
  have b4922 : edgeBlock 13 1847 0 1 := by decide +kernel
  have b4923 : edgeBlock 13 1847 1 0 := joinBlocks b4921 b4922
  have b4924 : edgeBlock 13 1847 0 2 := by decide +kernel
  have b4925 : edgeBlock 12 23929 3 0 := by decide +kernel
  have b4926 : edgeBlock 12 23929 3 8 := by decide +kernel
  have b4927 : edgeBlock 12 23929 4 0 := joinBlocks b4925 b4926
  exact ⟨b4923, b4924, b4927⟩

set_option maxHeartbeats 0 in
private theorem grp308 : edgeBlock 12 23929 12 0 := by
  have b4928 : edgeBlock 12 23929 4 16 := by decide +kernel
  have b4929 : edgeBlock 12 23929 5 0 := joinBlocks grp307.2.2 b4928
  have b4930 : edgeBlock 12 23929 5 32 := by decide +kernel
  have b4931 : edgeBlock 12 23929 6 0 := joinBlocks b4929 b4930
  have b4932 : edgeBlock 12 23929 6 64 := by decide +kernel
  have b4933 : edgeBlock 12 23929 7 0 := joinBlocks b4931 b4932
  have b4934 : edgeBlock 12 23929 7 128 := by decide +kernel
  have b4935 : edgeBlock 12 23929 8 0 := joinBlocks b4933 b4934
  have b4936 : edgeBlock 12 23929 8 256 := by decide +kernel
  have b4937 : edgeBlock 12 23929 9 0 := joinBlocks b4935 b4936
  have b4938 : edgeBlock 12 23929 9 512 := by decide +kernel
  have b4939 : edgeBlock 12 23929 10 0 := joinBlocks b4937 b4938
  have b4940 : edgeBlock 12 23929 10 1024 := by decide +kernel
  have b4941 : edgeBlock 12 23929 11 0 := joinBlocks b4939 b4940
  have b4942 : edgeBlock 12 23929 11 2048 := by decide +kernel
  have b4943 : edgeBlock 12 23929 12 0 := joinBlocks b4941 b4942
  exact b4943

set_option maxHeartbeats 0 in
private theorem grp309 : edgeBlock 13 1847 7 0 := by
  have b4944 : passed 13 23929 := fromEdges (by decide +kernel) grp308
  have b4945 : edgeBlock 13 1847 0 3 := fromChild (p := 23929) (by decide +kernel) b4944
  have b4946 : edgeBlock 13 1847 1 2 := joinBlocks grp307.2.1 b4945
  have b4947 : edgeBlock 13 1847 2 0 := joinBlocks grp307.1 b4946
  have b4948 : edgeBlock 13 1847 2 4 := by decide +kernel
  have b4949 : edgeBlock 13 1847 3 0 := joinBlocks b4947 b4948
  have b4950 : edgeBlock 13 1847 3 8 := by decide +kernel
  have b4951 : edgeBlock 13 1847 4 0 := joinBlocks b4949 b4950
  have b4952 : edgeBlock 13 1847 3 16 := by decide +kernel
  have b4953 : edgeBlock 13 1847 3 24 := by decide +kernel
  have b4954 : edgeBlock 13 1847 4 16 := joinBlocks b4952 b4953
  have b4955 : edgeBlock 13 1847 5 0 := joinBlocks b4951 b4954
  have b4956 : edgeBlock 13 1847 5 32 := by decide +kernel
  have b4957 : edgeBlock 13 1847 6 0 := joinBlocks b4955 b4956
  have b4958 : edgeBlock 13 1847 6 64 := by decide +kernel
  have b4959 : edgeBlock 13 1847 7 0 := joinBlocks b4957 b4958
  exact b4959

set_option maxHeartbeats 0 in
private theorem grp310 : edgeBlock 14 379 0 0 := by
  have b4960 : edgeBlock 13 1847 7 128 := by decide +kernel
  have b4961 : edgeBlock 13 1847 8 0 := joinBlocks grp309 b4960
  have b4962 : edgeBlock 13 1847 8 256 := by decide +kernel
  have b4963 : edgeBlock 13 1847 9 0 := joinBlocks b4961 b4962
  have b4964 : edgeBlock 13 1847 9 512 := by decide +kernel
  have b4965 : edgeBlock 13 1847 10 0 := joinBlocks b4963 b4964
  have b4966 : edgeBlock 13 1847 10 1024 := by decide +kernel
  have b4967 : edgeBlock 13 1847 11 0 := joinBlocks b4965 b4966
  have b4968 : edgeBlock 13 1847 11 2048 := by decide +kernel
  have b4969 : edgeBlock 13 1847 12 0 := joinBlocks b4967 b4968
  have b4970 : edgeBlock 13 1847 12 4096 := by decide +kernel
  have b4971 : edgeBlock 13 1847 13 0 := joinBlocks b4969 b4970
  have b4972 : edgeBlock 13 1847 13 8192 := by decide +kernel
  have b4973 : edgeBlock 13 1847 14 0 := joinBlocks b4971 b4972
  have b4974 : passed 14 1847 := fromEdges (by decide +kernel) b4973
  have b4975 : edgeBlock 14 379 0 0 := fromChild (p := 1847) (by decide +kernel) b4974
  exact b4975

set_option maxHeartbeats 0 in
private theorem grp311 : edgeBlock 14 379 1 0 ∧ edgeBlock 14 379 0 2 ∧ edgeBlock 13 4673 4 0 := by
  have b4976 : edgeBlock 14 379 0 1 := by decide +kernel
  have b4977 : edgeBlock 14 379 1 0 := joinBlocks grp310 b4976
  have b4978 : edgeBlock 14 379 0 2 := by decide +kernel
  have b4979 : edgeBlock 13 4673 2 0 := by decide +kernel
  have b4980 : edgeBlock 12 45751 10 0 := by decide +kernel
  have b4981 : edgeBlock 12 45751 10 1024 := by decide +kernel
  have b4982 : edgeBlock 12 45751 11 0 := joinBlocks b4980 b4981
  have b4983 : passed 13 45751 := fromEdges (by decide +kernel) b4982
  have b4984 : edgeBlock 13 4673 0 4 := fromChild (p := 45751) (by decide +kernel) b4983
  have b4985 : edgeBlock 13 4673 0 5 := by decide +kernel
  have b4986 : edgeBlock 13 4673 1 4 := joinBlocks b4984 b4985
  have b4987 : edgeBlock 13 4673 1 6 := by decide +kernel
  have b4988 : edgeBlock 13 4673 2 4 := joinBlocks b4986 b4987
  have b4989 : edgeBlock 13 4673 3 0 := joinBlocks b4979 b4988
  have b4990 : edgeBlock 13 4673 3 8 := by decide +kernel
  have b4991 : edgeBlock 13 4673 4 0 := joinBlocks b4989 b4990
  exact ⟨b4977, b4978, b4991⟩

set_option maxHeartbeats 0 in
private theorem grp312 : edgeBlock 13 4673 12 0 := by
  have b4992 : edgeBlock 13 4673 4 16 := by decide +kernel
  have b4993 : edgeBlock 13 4673 5 0 := joinBlocks grp311.2.2 b4992
  have b4994 : edgeBlock 13 4673 5 32 := by decide +kernel
  have b4995 : edgeBlock 13 4673 6 0 := joinBlocks b4993 b4994
  have b4996 : edgeBlock 13 4673 6 64 := by decide +kernel
  have b4997 : edgeBlock 13 4673 7 0 := joinBlocks b4995 b4996
  have b4998 : edgeBlock 13 4673 7 128 := by decide +kernel
  have b4999 : edgeBlock 13 4673 8 0 := joinBlocks b4997 b4998
  have b5000 : edgeBlock 13 4673 8 256 := by decide +kernel
  have b5001 : edgeBlock 13 4673 9 0 := joinBlocks b4999 b5000
  have b5002 : edgeBlock 13 4673 9 512 := by decide +kernel
  have b5003 : edgeBlock 13 4673 10 0 := joinBlocks b5001 b5002
  have b5004 : edgeBlock 13 4673 10 1024 := by decide +kernel
  have b5005 : edgeBlock 13 4673 11 0 := joinBlocks b5003 b5004
  have b5006 : edgeBlock 13 4673 11 2048 := by decide +kernel
  have b5007 : edgeBlock 13 4673 12 0 := joinBlocks b5005 b5006
  exact b5007

set_option maxHeartbeats 0 in
private theorem grp313 : edgeBlock 14 379 2 0 ∧ edgeBlock 13 8089 6 0 ∧ edgeBlock 13 8089 6 64 := by
  have b5008 : passed 14 4673 := fromEdges (by decide +kernel) grp312
  have b5009 : edgeBlock 14 379 0 3 := fromChild (p := 4673) (by decide +kernel) b5008
  have b5010 : edgeBlock 14 379 1 2 := joinBlocks grp311.2.1 b5009
  have b5011 : edgeBlock 14 379 2 0 := joinBlocks grp311.1 b5010
  have b5012 : edgeBlock 13 8089 1 0 := by decide +kernel
  have b5013 : edgeBlock 13 8089 1 2 := by decide +kernel
  have b5014 : edgeBlock 13 8089 2 0 := joinBlocks b5012 b5013
  have b5015 : edgeBlock 13 8089 2 4 := by decide +kernel
  have b5016 : edgeBlock 13 8089 3 0 := joinBlocks b5014 b5015
  have b5017 : edgeBlock 13 8089 3 8 := by decide +kernel
  have b5018 : edgeBlock 13 8089 4 0 := joinBlocks b5016 b5017
  have b5019 : edgeBlock 13 8089 4 16 := by decide +kernel
  have b5020 : edgeBlock 13 8089 5 0 := joinBlocks b5018 b5019
  have b5021 : edgeBlock 13 8089 5 32 := by decide +kernel
  have b5022 : edgeBlock 13 8089 6 0 := joinBlocks b5020 b5021
  have b5023 : edgeBlock 13 8089 6 64 := by decide +kernel
  exact ⟨b5011, b5022, b5023⟩

set_option maxHeartbeats 0 in
private theorem grp314 : edgeBlock 14 379 1 4 ∧ edgeBlock 13 6803 3 0 := by
  have b5024 : edgeBlock 13 8089 7 0 := joinBlocks grp313.2.1 grp313.2.2
  have b5025 : edgeBlock 13 8089 7 128 := by decide +kernel
  have b5026 : edgeBlock 13 8089 8 0 := joinBlocks b5024 b5025
  have b5027 : edgeBlock 13 8089 8 256 := by decide +kernel
  have b5028 : edgeBlock 13 8089 9 0 := joinBlocks b5026 b5027
  have b5029 : edgeBlock 13 8089 9 512 := by decide +kernel
  have b5030 : edgeBlock 13 8089 10 0 := joinBlocks b5028 b5029
  have b5031 : edgeBlock 13 8089 10 1024 := by decide +kernel
  have b5032 : edgeBlock 13 8089 11 0 := joinBlocks b5030 b5031
  have b5033 : edgeBlock 13 8089 11 2048 := by decide +kernel
  have b5034 : edgeBlock 13 8089 12 0 := joinBlocks b5032 b5033
  have b5035 : passed 14 8089 := fromEdges (by decide +kernel) b5034
  have b5036 : edgeBlock 14 379 0 4 := fromChild (p := 8089) (by decide +kernel) b5035
  have b5037 : edgeBlock 14 379 0 5 := by decide +kernel
  have b5038 : edgeBlock 14 379 1 4 := joinBlocks b5036 b5037
  have b5039 : edgeBlock 13 6803 3 0 := by decide +kernel
  exact ⟨b5038, b5039⟩

set_option maxHeartbeats 0 in
private theorem grp315 : edgeBlock 13 6803 11 0 := by
  have b5040 : edgeBlock 13 6803 3 8 := by decide +kernel
  have b5041 : edgeBlock 13 6803 4 0 := joinBlocks grp314.2 b5040
  have b5042 : edgeBlock 13 6803 4 16 := by decide +kernel
  have b5043 : edgeBlock 13 6803 5 0 := joinBlocks b5041 b5042
  have b5044 : edgeBlock 13 6803 5 32 := by decide +kernel
  have b5045 : edgeBlock 13 6803 6 0 := joinBlocks b5043 b5044
  have b5046 : edgeBlock 13 6803 6 64 := by decide +kernel
  have b5047 : edgeBlock 13 6803 7 0 := joinBlocks b5045 b5046
  have b5048 : edgeBlock 13 6803 7 128 := by decide +kernel
  have b5049 : edgeBlock 13 6803 8 0 := joinBlocks b5047 b5048
  have b5050 : edgeBlock 13 6803 8 256 := by decide +kernel
  have b5051 : edgeBlock 13 6803 9 0 := joinBlocks b5049 b5050
  have b5052 : edgeBlock 13 6803 9 512 := by decide +kernel
  have b5053 : edgeBlock 13 6803 10 0 := joinBlocks b5051 b5052
  have b5054 : edgeBlock 13 6803 10 1024 := by decide +kernel
  have b5055 : edgeBlock 13 6803 11 0 := joinBlocks b5053 b5054
  exact b5055

set_option maxHeartbeats 0 in
private theorem grp316 : edgeBlock 14 379 0 6 ∧ edgeBlock 11 80239 1 0 ∧ edgeBlock 11 80239 0 2 ∧ edgeBlock 9 3823411 7 0 ∧ edgeBlock 9 3823411 7 128 := by
  have b5056 : edgeBlock 13 6803 11 2048 := by decide +kernel
  have b5057 : edgeBlock 13 6803 12 0 := joinBlocks grp315 b5056
  have b5058 : passed 14 6803 := fromEdges (by decide +kernel) b5057
  have b5059 : edgeBlock 14 379 0 6 := fromChild (p := 6803) (by decide +kernel) b5058
  have b5060 : edgeBlock 11 80239 1 0 := by decide +kernel
  have b5061 : edgeBlock 11 80239 0 2 := by decide +kernel
  have b5062 : edgeBlock 9 3823411 3 0 := by decide +kernel
  have b5063 : edgeBlock 9 3823411 3 8 := by decide +kernel
  have b5064 : edgeBlock 9 3823411 4 0 := joinBlocks b5062 b5063
  have b5065 : edgeBlock 9 3823411 4 16 := by decide +kernel
  have b5066 : edgeBlock 9 3823411 5 0 := joinBlocks b5064 b5065
  have b5067 : edgeBlock 9 3823411 5 32 := by decide +kernel
  have b5068 : edgeBlock 9 3823411 6 0 := joinBlocks b5066 b5067
  have b5069 : edgeBlock 9 3823411 6 64 := by decide +kernel
  have b5070 : edgeBlock 9 3823411 7 0 := joinBlocks b5068 b5069
  have b5071 : edgeBlock 9 3823411 7 128 := by decide +kernel
  exact ⟨b5059, b5060, b5061, b5070, b5071⟩

set_option maxHeartbeats 0 in
private theorem grp317 : edgeBlock 10 671467 3 0 ∧ edgeBlock 10 671467 3 8 := by
  have b5072 : edgeBlock 9 3823411 8 0 := joinBlocks grp316.2.2.2.1 grp316.2.2.2.2
  have b5073 : edgeBlock 9 3823411 8 256 := by decide +kernel
  have b5074 : edgeBlock 9 3823411 9 0 := joinBlocks b5072 b5073
  have b5075 : edgeBlock 9 3823411 9 512 := by decide +kernel
  have b5076 : edgeBlock 9 3823411 10 0 := joinBlocks b5074 b5075
  have b5077 : edgeBlock 9 3823411 10 1024 := by decide +kernel
  have b5078 : edgeBlock 9 3823411 11 0 := joinBlocks b5076 b5077
  have b5079 : passed 10 3823411 := fromEdges (by decide +kernel) b5078
  have b5080 : edgeBlock 10 671467 0 0 := fromChild (p := 3823411) (by decide +kernel) b5079
  have b5081 : edgeBlock 10 671467 0 1 := by decide +kernel
  have b5082 : edgeBlock 10 671467 1 0 := joinBlocks b5080 b5081
  have b5083 : edgeBlock 10 671467 1 2 := by decide +kernel
  have b5084 : edgeBlock 10 671467 2 0 := joinBlocks b5082 b5083
  have b5085 : edgeBlock 10 671467 2 4 := by decide +kernel
  have b5086 : edgeBlock 10 671467 3 0 := joinBlocks b5084 b5085
  have b5087 : edgeBlock 10 671467 3 8 := by decide +kernel
  exact ⟨b5086, b5087⟩

set_option maxHeartbeats 0 in
private theorem grp318 : passed 11 671467 := by
  have b5088 : edgeBlock 10 671467 4 0 := joinBlocks grp317.1 grp317.2
  have b5089 : edgeBlock 10 671467 4 16 := by decide +kernel
  have b5090 : edgeBlock 10 671467 5 0 := joinBlocks b5088 b5089
  have b5091 : edgeBlock 10 671467 5 32 := by decide +kernel
  have b5092 : edgeBlock 10 671467 6 0 := joinBlocks b5090 b5091
  have b5093 : edgeBlock 10 671467 6 64 := by decide +kernel
  have b5094 : edgeBlock 10 671467 7 0 := joinBlocks b5092 b5093
  have b5095 : edgeBlock 10 671467 7 128 := by decide +kernel
  have b5096 : edgeBlock 10 671467 8 0 := joinBlocks b5094 b5095
  have b5097 : edgeBlock 10 671467 8 256 := by decide +kernel
  have b5098 : edgeBlock 10 671467 9 0 := joinBlocks b5096 b5097
  have b5099 : edgeBlock 10 671467 9 512 := by decide +kernel
  have b5100 : edgeBlock 10 671467 10 0 := joinBlocks b5098 b5099
  have b5101 : edgeBlock 10 671467 10 1024 := by decide +kernel
  have b5102 : edgeBlock 10 671467 11 0 := joinBlocks b5100 b5101
  have b5103 : passed 11 671467 := fromEdges (by decide +kernel) b5102
  exact b5103

set_option maxHeartbeats 0 in
private theorem grp319 : edgeBlock 11 80239 8 0 ∧ edgeBlock 11 80239 8 256 := by
  have b5104 : edgeBlock 11 80239 0 3 := fromChild (p := 671467) (by decide +kernel) grp318
  have b5105 : edgeBlock 11 80239 1 2 := joinBlocks grp316.2.2.1 b5104
  have b5106 : edgeBlock 11 80239 2 0 := joinBlocks grp316.2.1 b5105
  have b5107 : edgeBlock 11 80239 2 4 := by decide +kernel
  have b5108 : edgeBlock 11 80239 3 0 := joinBlocks b5106 b5107
  have b5109 : edgeBlock 11 80239 3 8 := by decide +kernel
  have b5110 : edgeBlock 11 80239 4 0 := joinBlocks b5108 b5109
  have b5111 : edgeBlock 11 80239 4 16 := by decide +kernel
  have b5112 : edgeBlock 11 80239 5 0 := joinBlocks b5110 b5111
  have b5113 : edgeBlock 11 80239 5 32 := by decide +kernel
  have b5114 : edgeBlock 11 80239 6 0 := joinBlocks b5112 b5113
  have b5115 : edgeBlock 11 80239 6 64 := by decide +kernel
  have b5116 : edgeBlock 11 80239 7 0 := joinBlocks b5114 b5115
  have b5117 : edgeBlock 11 80239 7 128 := by decide +kernel
  have b5118 : edgeBlock 11 80239 8 0 := joinBlocks b5116 b5117
  have b5119 : edgeBlock 11 80239 8 256 := by decide +kernel
  exact ⟨b5118, b5119⟩

set_option maxHeartbeats 0 in
private theorem grp320 : edgeBlock 12 25253 3 0 ∧ edgeBlock 12 25253 3 8 := by
  have b5120 : edgeBlock 11 80239 9 0 := joinBlocks grp319.1 grp319.2
  have b5121 : edgeBlock 11 80239 9 512 := by decide +kernel
  have b5122 : edgeBlock 11 80239 10 0 := joinBlocks b5120 b5121
  have b5123 : edgeBlock 11 80239 10 1024 := by decide +kernel
  have b5124 : edgeBlock 11 80239 11 0 := joinBlocks b5122 b5123
  have b5125 : edgeBlock 11 80239 11 2048 := by decide +kernel
  have b5126 : edgeBlock 11 80239 12 0 := joinBlocks b5124 b5125
  have b5127 : passed 12 80239 := fromEdges (by decide +kernel) b5126
  have b5128 : edgeBlock 12 25253 0 0 := fromChild (p := 80239) (by decide +kernel) b5127
  have b5129 : edgeBlock 12 25253 0 1 := by decide +kernel
  have b5130 : edgeBlock 12 25253 1 0 := joinBlocks b5128 b5129
  have b5131 : edgeBlock 12 25253 1 2 := by decide +kernel
  have b5132 : edgeBlock 12 25253 2 0 := joinBlocks b5130 b5131
  have b5133 : edgeBlock 12 25253 2 4 := by decide +kernel
  have b5134 : edgeBlock 12 25253 3 0 := joinBlocks b5132 b5133
  have b5135 : edgeBlock 12 25253 3 8 := by decide +kernel
  exact ⟨b5134, b5135⟩

set_option maxHeartbeats 0 in
private theorem grp321 : edgeBlock 12 25253 11 0 ∧ edgeBlock 12 25253 11 2048 := by
  have b5136 : edgeBlock 12 25253 4 0 := joinBlocks grp320.1 grp320.2
  have b5137 : edgeBlock 12 25253 4 16 := by decide +kernel
  have b5138 : edgeBlock 12 25253 5 0 := joinBlocks b5136 b5137
  have b5139 : edgeBlock 12 25253 5 32 := by decide +kernel
  have b5140 : edgeBlock 12 25253 6 0 := joinBlocks b5138 b5139
  have b5141 : edgeBlock 12 25253 6 64 := by decide +kernel
  have b5142 : edgeBlock 12 25253 7 0 := joinBlocks b5140 b5141
  have b5143 : edgeBlock 12 25253 7 128 := by decide +kernel
  have b5144 : edgeBlock 12 25253 8 0 := joinBlocks b5142 b5143
  have b5145 : edgeBlock 12 25253 8 256 := by decide +kernel
  have b5146 : edgeBlock 12 25253 9 0 := joinBlocks b5144 b5145
  have b5147 : edgeBlock 12 25253 9 512 := by decide +kernel
  have b5148 : edgeBlock 12 25253 10 0 := joinBlocks b5146 b5147
  have b5149 : edgeBlock 12 25253 10 1024 := by decide +kernel
  have b5150 : edgeBlock 12 25253 11 0 := joinBlocks b5148 b5149
  have b5151 : edgeBlock 12 25253 11 2048 := by decide +kernel
  exact ⟨b5150, b5151⟩

set_option maxHeartbeats 0 in
private theorem grp322 : edgeBlock 13 4231 3 0 ∧ edgeBlock 13 4231 0 8 ∧ edgeBlock 12 67709 6 0 ∧ edgeBlock 12 67709 6 64 := by
  have b5152 : edgeBlock 12 25253 12 0 := joinBlocks grp321.1 grp321.2
  have b5153 : passed 13 25253 := fromEdges (by decide +kernel) b5152
  have b5154 : edgeBlock 13 4231 0 0 := fromChild (p := 25253) (by decide +kernel) b5153
  have b5155 : edgeBlock 13 4231 0 1 := by decide +kernel
  have b5156 : edgeBlock 13 4231 1 0 := joinBlocks b5154 b5155
  have b5157 : edgeBlock 13 4231 1 2 := by decide +kernel
  have b5158 : edgeBlock 13 4231 2 0 := joinBlocks b5156 b5157
  have b5159 : edgeBlock 13 4231 2 4 := by decide +kernel
  have b5160 : edgeBlock 13 4231 3 0 := joinBlocks b5158 b5159
  have b5161 : edgeBlock 13 4231 0 8 := by decide +kernel
  have b5162 : edgeBlock 12 67709 4 0 := by decide +kernel
  have b5163 : edgeBlock 12 67709 4 16 := by decide +kernel
  have b5164 : edgeBlock 12 67709 5 0 := joinBlocks b5162 b5163
  have b5165 : edgeBlock 12 67709 5 32 := by decide +kernel
  have b5166 : edgeBlock 12 67709 6 0 := joinBlocks b5164 b5165
  have b5167 : edgeBlock 12 67709 6 64 := by decide +kernel
  exact ⟨b5160, b5161, b5166, b5167⟩

set_option maxHeartbeats 0 in
private theorem grp323 : edgeBlock 13 4231 4 0 ∧ edgeBlock 13 4231 4 16 := by
  have b5168 : edgeBlock 12 67709 7 0 := joinBlocks grp322.2.2.1 grp322.2.2.2
  have b5169 : edgeBlock 12 67709 7 128 := by decide +kernel
  have b5170 : edgeBlock 12 67709 8 0 := joinBlocks b5168 b5169
  have b5171 : edgeBlock 12 67709 8 256 := by decide +kernel
  have b5172 : edgeBlock 12 67709 9 0 := joinBlocks b5170 b5171
  have b5173 : edgeBlock 12 67709 9 512 := by decide +kernel
  have b5174 : edgeBlock 12 67709 10 0 := joinBlocks b5172 b5173
  have b5175 : passed 13 67709 := fromEdges (by decide +kernel) b5174
  have b5176 : edgeBlock 13 4231 0 9 := fromChild (p := 67709) (by decide +kernel) b5175
  have b5177 : edgeBlock 13 4231 1 8 := joinBlocks grp322.2.1 b5176
  have b5178 : edgeBlock 13 4231 1 10 := by decide +kernel
  have b5179 : edgeBlock 13 4231 2 8 := joinBlocks b5177 b5178
  have b5180 : edgeBlock 13 4231 2 12 := by decide +kernel
  have b5181 : edgeBlock 13 4231 3 8 := joinBlocks b5179 b5180
  have b5182 : edgeBlock 13 4231 4 0 := joinBlocks grp322.1 b5181
  have b5183 : edgeBlock 13 4231 4 16 := by decide +kernel
  exact ⟨b5182, b5183⟩

set_option maxHeartbeats 0 in
private theorem grp324 : passed 14 4231 := by
  have b5184 : edgeBlock 13 4231 5 0 := joinBlocks grp323.1 grp323.2
  have b5185 : edgeBlock 13 4231 5 32 := by decide +kernel
  have b5186 : edgeBlock 13 4231 6 0 := joinBlocks b5184 b5185
  have b5187 : edgeBlock 13 4231 6 64 := by decide +kernel
  have b5188 : edgeBlock 13 4231 7 0 := joinBlocks b5186 b5187
  have b5189 : edgeBlock 13 4231 7 128 := by decide +kernel
  have b5190 : edgeBlock 13 4231 8 0 := joinBlocks b5188 b5189
  have b5191 : edgeBlock 13 4231 8 256 := by decide +kernel
  have b5192 : edgeBlock 13 4231 9 0 := joinBlocks b5190 b5191
  have b5193 : edgeBlock 13 4231 9 512 := by decide +kernel
  have b5194 : edgeBlock 13 4231 10 0 := joinBlocks b5192 b5193
  have b5195 : edgeBlock 13 4231 10 1024 := by decide +kernel
  have b5196 : edgeBlock 13 4231 11 0 := joinBlocks b5194 b5195
  have b5197 : edgeBlock 13 4231 11 2048 := by decide +kernel
  have b5198 : edgeBlock 13 4231 12 0 := joinBlocks b5196 b5197
  have b5199 : passed 14 4231 := fromEdges (by decide +kernel) b5198
  exact b5199

set_option maxHeartbeats 0 in
private theorem grp325 : edgeBlock 14 379 6 0 := by
  have b5200 : edgeBlock 14 379 0 7 := fromChild (p := 4231) (by decide +kernel) grp324
  have b5201 : edgeBlock 14 379 1 6 := joinBlocks grp316.1 b5200
  have b5202 : edgeBlock 14 379 2 4 := joinBlocks grp314.1 b5201
  have b5203 : edgeBlock 14 379 3 0 := joinBlocks grp313.1 b5202
  have b5204 : edgeBlock 14 379 2 8 := by decide +kernel
  have b5205 : edgeBlock 14 379 2 12 := by decide +kernel
  have b5206 : edgeBlock 14 379 3 8 := joinBlocks b5204 b5205
  have b5207 : edgeBlock 14 379 4 0 := joinBlocks b5203 b5206
  have b5208 : edgeBlock 14 379 4 16 := by decide +kernel
  have b5209 : edgeBlock 14 379 5 0 := joinBlocks b5207 b5208
  have b5210 : edgeBlock 14 379 3 32 := by decide +kernel
  have b5211 : edgeBlock 14 379 3 40 := by decide +kernel
  have b5212 : edgeBlock 14 379 4 32 := joinBlocks b5210 b5211
  have b5213 : edgeBlock 14 379 4 48 := by decide +kernel
  have b5214 : edgeBlock 14 379 5 32 := joinBlocks b5212 b5213
  have b5215 : edgeBlock 14 379 6 0 := joinBlocks b5209 b5214
  exact b5215

set_option maxHeartbeats 0 in
private theorem grp326 : edgeBlock 14 379 11 0 := by
  have b5216 : edgeBlock 14 379 4 64 := by decide +kernel
  have b5217 : edgeBlock 14 379 4 80 := by decide +kernel
  have b5218 : edgeBlock 14 379 5 64 := joinBlocks b5216 b5217
  have b5219 : edgeBlock 14 379 5 96 := by decide +kernel
  have b5220 : edgeBlock 14 379 6 64 := joinBlocks b5218 b5219
  have b5221 : edgeBlock 14 379 7 0 := joinBlocks grp325 b5220
  have b5222 : edgeBlock 14 379 6 128 := by decide +kernel
  have b5223 : edgeBlock 14 379 6 192 := by decide +kernel
  have b5224 : edgeBlock 14 379 7 128 := joinBlocks b5222 b5223
  have b5225 : edgeBlock 14 379 8 0 := joinBlocks b5221 b5224
  have b5226 : edgeBlock 14 379 8 256 := by decide +kernel
  have b5227 : edgeBlock 14 379 9 0 := joinBlocks b5225 b5226
  have b5228 : edgeBlock 14 379 9 512 := by decide +kernel
  have b5229 : edgeBlock 14 379 10 0 := joinBlocks b5227 b5228
  have b5230 : edgeBlock 14 379 10 1024 := by decide +kernel
  have b5231 : edgeBlock 14 379 11 0 := joinBlocks b5229 b5230
  exact b5231

set_option maxHeartbeats 0 in
private theorem grp327 : edgeBlock 15 89 2 0 ∧ edgeBlock 13 5779 3 0 ∧ edgeBlock 13 5779 3 8 := by
  have b5232 : edgeBlock 14 379 11 2048 := by decide +kernel
  have b5233 : edgeBlock 14 379 12 0 := joinBlocks grp326 b5232
  have b5234 : edgeBlock 14 379 12 4096 := by decide +kernel
  have b5235 : edgeBlock 14 379 13 0 := joinBlocks b5233 b5234
  have b5236 : edgeBlock 14 379 13 8192 := by decide +kernel
  have b5237 : edgeBlock 14 379 14 0 := joinBlocks b5235 b5236
  have b5238 : passed 15 379 := fromEdges (by decide +kernel) b5237
  have b5239 : edgeBlock 15 89 0 0 := fromChild (p := 379) (by decide +kernel) b5238
  have b5240 : edgeBlock 15 89 0 1 := by decide +kernel
  have b5241 : edgeBlock 15 89 1 0 := joinBlocks b5239 b5240
  have b5242 : edgeBlock 15 89 1 2 := by decide +kernel
  have b5243 : edgeBlock 15 89 2 0 := joinBlocks b5241 b5242
  have b5244 : edgeBlock 13 5779 2 0 := by decide +kernel
  have b5245 : edgeBlock 13 5779 2 4 := by decide +kernel
  have b5246 : edgeBlock 13 5779 3 0 := joinBlocks b5244 b5245
  have b5247 : edgeBlock 13 5779 3 8 := by decide +kernel
  exact ⟨b5243, b5246, b5247⟩

set_option maxHeartbeats 0 in
private theorem grp328 : edgeBlock 13 5779 11 0 ∧ edgeBlock 13 5779 11 2048 := by
  have b5248 : edgeBlock 13 5779 4 0 := joinBlocks grp327.2.1 grp327.2.2
  have b5249 : edgeBlock 13 5779 4 16 := by decide +kernel
  have b5250 : edgeBlock 13 5779 5 0 := joinBlocks b5248 b5249
  have b5251 : edgeBlock 13 5779 5 32 := by decide +kernel
  have b5252 : edgeBlock 13 5779 6 0 := joinBlocks b5250 b5251
  have b5253 : edgeBlock 13 5779 6 64 := by decide +kernel
  have b5254 : edgeBlock 13 5779 7 0 := joinBlocks b5252 b5253
  have b5255 : edgeBlock 13 5779 7 128 := by decide +kernel
  have b5256 : edgeBlock 13 5779 8 0 := joinBlocks b5254 b5255
  have b5257 : edgeBlock 13 5779 8 256 := by decide +kernel
  have b5258 : edgeBlock 13 5779 9 0 := joinBlocks b5256 b5257
  have b5259 : edgeBlock 13 5779 9 512 := by decide +kernel
  have b5260 : edgeBlock 13 5779 10 0 := joinBlocks b5258 b5259
  have b5261 : edgeBlock 13 5779 10 1024 := by decide +kernel
  have b5262 : edgeBlock 13 5779 11 0 := joinBlocks b5260 b5261
  have b5263 : edgeBlock 13 5779 11 2048 := by decide +kernel
  exact ⟨b5262, b5263⟩

set_option maxHeartbeats 0 in
private theorem grp329 : edgeBlock 14 1289 6 0 ∧ edgeBlock 14 1289 6 64 := by
  have b5264 : edgeBlock 13 5779 12 0 := joinBlocks grp328.1 grp328.2
  have b5265 : passed 14 5779 := fromEdges (by decide +kernel) b5264
  have b5266 : edgeBlock 14 1289 0 0 := fromChild (p := 5779) (by decide +kernel) b5265
  have b5267 : edgeBlock 14 1289 0 1 := by decide +kernel
  have b5268 : edgeBlock 14 1289 1 0 := joinBlocks b5266 b5267
  have b5269 : edgeBlock 14 1289 1 2 := by decide +kernel
  have b5270 : edgeBlock 14 1289 2 0 := joinBlocks b5268 b5269
  have b5271 : edgeBlock 14 1289 2 4 := by decide +kernel
  have b5272 : edgeBlock 14 1289 3 0 := joinBlocks b5270 b5271
  have b5273 : edgeBlock 14 1289 3 8 := by decide +kernel
  have b5274 : edgeBlock 14 1289 4 0 := joinBlocks b5272 b5273
  have b5275 : edgeBlock 14 1289 4 16 := by decide +kernel
  have b5276 : edgeBlock 14 1289 5 0 := joinBlocks b5274 b5275
  have b5277 : edgeBlock 14 1289 5 32 := by decide +kernel
  have b5278 : edgeBlock 14 1289 6 0 := joinBlocks b5276 b5277
  have b5279 : edgeBlock 14 1289 6 64 := by decide +kernel
  exact ⟨b5278, b5279⟩

set_option maxHeartbeats 0 in
private theorem grp330 : edgeBlock 15 89 1 4 ∧ edgeBlock 14 1213 2 0 := by
  have b5280 : edgeBlock 14 1289 7 0 := joinBlocks grp329.1 grp329.2
  have b5281 : edgeBlock 14 1289 7 128 := by decide +kernel
  have b5282 : edgeBlock 14 1289 8 0 := joinBlocks b5280 b5281
  have b5283 : edgeBlock 14 1289 8 256 := by decide +kernel
  have b5284 : edgeBlock 14 1289 9 0 := joinBlocks b5282 b5283
  have b5285 : edgeBlock 14 1289 9 512 := by decide +kernel
  have b5286 : edgeBlock 14 1289 10 0 := joinBlocks b5284 b5285
  have b5287 : edgeBlock 14 1289 10 1024 := by decide +kernel
  have b5288 : edgeBlock 14 1289 11 0 := joinBlocks b5286 b5287
  have b5289 : edgeBlock 14 1289 11 2048 := by decide +kernel
  have b5290 : edgeBlock 14 1289 12 0 := joinBlocks b5288 b5289
  have b5291 : passed 15 1289 := fromEdges (by decide +kernel) b5290
  have b5292 : edgeBlock 15 89 0 4 := fromChild (p := 1289) (by decide +kernel) b5291
  have b5293 : edgeBlock 15 89 0 5 := by decide +kernel
  have b5294 : edgeBlock 15 89 1 4 := joinBlocks b5292 b5293
  have b5295 : edgeBlock 14 1213 2 0 := by decide +kernel
  exact ⟨b5294, b5295⟩

set_option maxHeartbeats 0 in
private theorem grp331 : edgeBlock 13 9839 8 0 ∧ edgeBlock 13 9839 8 256 := by
  have b5296 : edgeBlock 13 9839 2 0 := by decide +kernel
  have b5297 : edgeBlock 13 9839 1 4 := by decide +kernel
  have b5298 : edgeBlock 13 9839 1 6 := by decide +kernel
  have b5299 : edgeBlock 13 9839 2 4 := joinBlocks b5297 b5298
  have b5300 : edgeBlock 13 9839 3 0 := joinBlocks b5296 b5299
  have b5301 : edgeBlock 13 9839 3 8 := by decide +kernel
  have b5302 : edgeBlock 13 9839 4 0 := joinBlocks b5300 b5301
  have b5303 : edgeBlock 13 9839 4 16 := by decide +kernel
  have b5304 : edgeBlock 13 9839 5 0 := joinBlocks b5302 b5303
  have b5305 : edgeBlock 13 9839 5 32 := by decide +kernel
  have b5306 : edgeBlock 13 9839 6 0 := joinBlocks b5304 b5305
  have b5307 : edgeBlock 13 9839 6 64 := by decide +kernel
  have b5308 : edgeBlock 13 9839 7 0 := joinBlocks b5306 b5307
  have b5309 : edgeBlock 13 9839 7 128 := by decide +kernel
  have b5310 : edgeBlock 13 9839 8 0 := joinBlocks b5308 b5309
  have b5311 : edgeBlock 13 9839 8 256 := by decide +kernel
  exact ⟨b5310, b5311⟩

set_option maxHeartbeats 0 in
private theorem grp332 : edgeBlock 14 1213 5 0 := by
  have b5312 : edgeBlock 13 9839 9 0 := joinBlocks grp331.1 grp331.2
  have b5313 : edgeBlock 13 9839 9 512 := by decide +kernel
  have b5314 : edgeBlock 13 9839 10 0 := joinBlocks b5312 b5313
  have b5315 : edgeBlock 13 9839 10 1024 := by decide +kernel
  have b5316 : edgeBlock 13 9839 11 0 := joinBlocks b5314 b5315
  have b5317 : passed 14 9839 := fromEdges (by decide +kernel) b5316
  have b5318 : edgeBlock 14 1213 0 4 := fromChild (p := 9839) (by decide +kernel) b5317
  have b5319 : edgeBlock 14 1213 0 5 := by decide +kernel
  have b5320 : edgeBlock 14 1213 1 4 := joinBlocks b5318 b5319
  have b5321 : edgeBlock 14 1213 1 6 := by decide +kernel
  have b5322 : edgeBlock 14 1213 2 4 := joinBlocks b5320 b5321
  have b5323 : edgeBlock 14 1213 3 0 := joinBlocks grp330.2 b5322
  have b5324 : edgeBlock 14 1213 3 8 := by decide +kernel
  have b5325 : edgeBlock 14 1213 4 0 := joinBlocks b5323 b5324
  have b5326 : edgeBlock 14 1213 4 16 := by decide +kernel
  have b5327 : edgeBlock 14 1213 5 0 := joinBlocks b5325 b5326
  exact b5327

set_option maxHeartbeats 0 in
private theorem grp333 : edgeBlock 15 89 0 6 := by
  have b5328 : edgeBlock 14 1213 5 32 := by decide +kernel
  have b5329 : edgeBlock 14 1213 6 0 := joinBlocks grp332 b5328
  have b5330 : edgeBlock 14 1213 6 64 := by decide +kernel
  have b5331 : edgeBlock 14 1213 7 0 := joinBlocks b5329 b5330
  have b5332 : edgeBlock 14 1213 7 128 := by decide +kernel
  have b5333 : edgeBlock 14 1213 8 0 := joinBlocks b5331 b5332
  have b5334 : edgeBlock 14 1213 8 256 := by decide +kernel
  have b5335 : edgeBlock 14 1213 9 0 := joinBlocks b5333 b5334
  have b5336 : edgeBlock 14 1213 9 512 := by decide +kernel
  have b5337 : edgeBlock 14 1213 10 0 := joinBlocks b5335 b5336
  have b5338 : edgeBlock 14 1213 10 1024 := by decide +kernel
  have b5339 : edgeBlock 14 1213 11 0 := joinBlocks b5337 b5338
  have b5340 : edgeBlock 14 1213 11 2048 := by decide +kernel
  have b5341 : edgeBlock 14 1213 12 0 := joinBlocks b5339 b5340
  have b5342 : passed 15 1213 := fromEdges (by decide +kernel) b5341
  have b5343 : edgeBlock 15 89 0 6 := fromChild (p := 1213) (by decide +kernel) b5342
  exact b5343

set_option maxHeartbeats 0 in
private theorem grp334 : edgeBlock 15 89 3 0 ∧ edgeBlock 15 89 2 8 ∧ edgeBlock 14 2693 2 0 := by
  have b5344 : edgeBlock 15 89 0 7 := by decide +kernel
  have b5345 : edgeBlock 15 89 1 6 := joinBlocks grp333 b5344
  have b5346 : edgeBlock 15 89 2 4 := joinBlocks grp330.1 b5345
  have b5347 : edgeBlock 15 89 3 0 := joinBlocks grp327.1 b5346
  have b5348 : edgeBlock 15 89 2 8 := by decide +kernel
  have b5349 : edgeBlock 13 9803 9 0 := by decide +kernel
  have b5350 : edgeBlock 13 9803 9 512 := by decide +kernel
  have b5351 : edgeBlock 13 9803 10 0 := joinBlocks b5349 b5350
  have b5352 : edgeBlock 13 9803 10 1024 := by decide +kernel
  have b5353 : edgeBlock 13 9803 11 0 := joinBlocks b5351 b5352
  have b5354 : passed 14 9803 := fromEdges (by decide +kernel) b5353
  have b5355 : edgeBlock 14 2693 0 0 := fromChild (p := 9803) (by decide +kernel) b5354
  have b5356 : edgeBlock 14 2693 0 1 := by decide +kernel
  have b5357 : edgeBlock 14 2693 1 0 := joinBlocks b5355 b5356
  have b5358 : edgeBlock 14 2693 1 2 := by decide +kernel
  have b5359 : edgeBlock 14 2693 2 0 := joinBlocks b5357 b5358
  exact ⟨b5347, b5348, b5359⟩

set_option maxHeartbeats 0 in
private theorem grp335 : edgeBlock 14 2693 10 0 := by
  have b5360 : edgeBlock 14 2693 2 4 := by decide +kernel
  have b5361 : edgeBlock 14 2693 3 0 := joinBlocks grp334.2.2 b5360
  have b5362 : edgeBlock 14 2693 3 8 := by decide +kernel
  have b5363 : edgeBlock 14 2693 4 0 := joinBlocks b5361 b5362
  have b5364 : edgeBlock 14 2693 4 16 := by decide +kernel
  have b5365 : edgeBlock 14 2693 5 0 := joinBlocks b5363 b5364
  have b5366 : edgeBlock 14 2693 5 32 := by decide +kernel
  have b5367 : edgeBlock 14 2693 6 0 := joinBlocks b5365 b5366
  have b5368 : edgeBlock 14 2693 6 64 := by decide +kernel
  have b5369 : edgeBlock 14 2693 7 0 := joinBlocks b5367 b5368
  have b5370 : edgeBlock 14 2693 7 128 := by decide +kernel
  have b5371 : edgeBlock 14 2693 8 0 := joinBlocks b5369 b5370
  have b5372 : edgeBlock 14 2693 8 256 := by decide +kernel
  have b5373 : edgeBlock 14 2693 9 0 := joinBlocks b5371 b5372
  have b5374 : edgeBlock 14 2693 9 512 := by decide +kernel
  have b5375 : edgeBlock 14 2693 10 0 := joinBlocks b5373 b5374
  exact b5375

set_option maxHeartbeats 0 in
private theorem grp336 : edgeBlock 15 89 4 0 ∧ edgeBlock 15 89 1 16 ∧ edgeBlock 14 2087 9 0 := by
  have b5376 : edgeBlock 14 2693 10 1024 := by decide +kernel
  have b5377 : edgeBlock 14 2693 11 0 := joinBlocks grp335 b5376
  have b5378 : passed 15 2693 := fromEdges (by decide +kernel) b5377
  have b5379 : edgeBlock 15 89 0 12 := fromChild (p := 2693) (by decide +kernel) b5378
  have b5380 : edgeBlock 15 89 0 13 := by decide +kernel
  have b5381 : edgeBlock 15 89 1 12 := joinBlocks b5379 b5380
  have b5382 : edgeBlock 15 89 1 14 := by decide +kernel
  have b5383 : edgeBlock 15 89 2 12 := joinBlocks b5381 b5382
  have b5384 : edgeBlock 15 89 3 8 := joinBlocks grp334.2.1 b5383
  have b5385 : edgeBlock 15 89 4 0 := joinBlocks grp334.1 b5384
  have b5386 : edgeBlock 15 89 1 16 := by decide +kernel
  have b5387 : edgeBlock 14 2087 7 0 := by decide +kernel
  have b5388 : edgeBlock 14 2087 7 128 := by decide +kernel
  have b5389 : edgeBlock 14 2087 8 0 := joinBlocks b5387 b5388
  have b5390 : edgeBlock 14 2087 8 256 := by decide +kernel
  have b5391 : edgeBlock 14 2087 9 0 := joinBlocks b5389 b5390
  exact ⟨b5385, b5386, b5391⟩

set_option maxHeartbeats 0 in
private theorem grp337 : edgeBlock 15 89 5 0 ∧ edgeBlock 15 89 2 32 ∧ edgeBlock 15 89 0 36 := by
  have b5392 : edgeBlock 14 2087 9 512 := by decide +kernel
  have b5393 : edgeBlock 14 2087 10 0 := joinBlocks grp336.2.2 b5392
  have b5394 : edgeBlock 14 2087 10 1024 := by decide +kernel
  have b5395 : edgeBlock 14 2087 11 0 := joinBlocks b5393 b5394
  have b5396 : passed 15 2087 := fromEdges (by decide +kernel) b5395
  have b5397 : edgeBlock 15 89 0 18 := fromChild (p := 2087) (by decide +kernel) b5396
  have b5398 : edgeBlock 15 89 0 19 := by decide +kernel
  have b5399 : edgeBlock 15 89 1 18 := joinBlocks b5397 b5398
  have b5400 : edgeBlock 15 89 2 16 := joinBlocks grp336.2.1 b5399
  have b5401 : edgeBlock 15 89 2 20 := by decide +kernel
  have b5402 : edgeBlock 15 89 3 16 := joinBlocks b5400 b5401
  have b5403 : edgeBlock 15 89 3 24 := by decide +kernel
  have b5404 : edgeBlock 15 89 4 16 := joinBlocks b5402 b5403
  have b5405 : edgeBlock 15 89 5 0 := joinBlocks grp336.1 b5404
  have b5406 : edgeBlock 15 89 2 32 := by decide +kernel
  have b5407 : edgeBlock 15 89 0 36 := by decide +kernel
  exact ⟨b5405, b5406, b5407⟩

set_option maxHeartbeats 0 in
private theorem grp338 : edgeBlock 15 89 7 0 := by
  have b5408 : edgeBlock 15 89 0 37 := by decide +kernel
  have b5409 : edgeBlock 15 89 1 36 := joinBlocks grp337.2.2 b5408
  have b5410 : edgeBlock 15 89 1 38 := by decide +kernel
  have b5411 : edgeBlock 15 89 2 36 := joinBlocks b5409 b5410
  have b5412 : edgeBlock 15 89 3 32 := joinBlocks grp337.2.1 b5411
  have b5413 : edgeBlock 15 89 3 40 := by decide +kernel
  have b5414 : edgeBlock 15 89 4 32 := joinBlocks b5412 b5413
  have b5415 : edgeBlock 15 89 4 48 := by decide +kernel
  have b5416 : edgeBlock 15 89 5 32 := joinBlocks b5414 b5415
  have b5417 : edgeBlock 15 89 6 0 := joinBlocks grp337.1 b5416
  have b5418 : edgeBlock 15 89 4 64 := by decide +kernel
  have b5419 : edgeBlock 15 89 4 80 := by decide +kernel
  have b5420 : edgeBlock 15 89 5 64 := joinBlocks b5418 b5419
  have b5421 : edgeBlock 15 89 5 96 := by decide +kernel
  have b5422 : edgeBlock 15 89 6 64 := joinBlocks b5420 b5421
  have b5423 : edgeBlock 15 89 7 0 := joinBlocks b5417 b5422
  exact b5423

set_option maxHeartbeats 0 in
private theorem grp339 : edgeBlock 15 89 13 0 := by
  have b5424 : edgeBlock 15 89 5 128 := by decide +kernel
  have b5425 : edgeBlock 15 89 5 160 := by decide +kernel
  have b5426 : edgeBlock 15 89 6 128 := joinBlocks b5424 b5425
  have b5427 : edgeBlock 15 89 6 192 := by decide +kernel
  have b5428 : edgeBlock 15 89 7 128 := joinBlocks b5426 b5427
  have b5429 : edgeBlock 15 89 8 0 := joinBlocks grp338 b5428
  have b5430 : edgeBlock 15 89 8 256 := by decide +kernel
  have b5431 : edgeBlock 15 89 9 0 := joinBlocks b5429 b5430
  have b5432 : edgeBlock 15 89 9 512 := by decide +kernel
  have b5433 : edgeBlock 15 89 10 0 := joinBlocks b5431 b5432
  have b5434 : edgeBlock 15 89 10 1024 := by decide +kernel
  have b5435 : edgeBlock 15 89 11 0 := joinBlocks b5433 b5434
  have b5436 : edgeBlock 15 89 11 2048 := by decide +kernel
  have b5437 : edgeBlock 15 89 12 0 := joinBlocks b5435 b5436
  have b5438 : edgeBlock 15 89 12 4096 := by decide +kernel
  have b5439 : edgeBlock 15 89 13 0 := joinBlocks b5437 b5438
  exact b5439

set_option maxHeartbeats 0 in
private theorem grp340 : seedBlock 3 32 ∧ seedBlock 1 40 ∧ edgeBlock 14 769 2 0 ∧ edgeBlock 13 11321 4 0 ∧ edgeBlock 13 11321 4 16 := by
  have b5440 : edgeBlock 15 89 13 8192 := by decide +kernel
  have b5441 : edgeBlock 15 89 14 0 := joinBlocks grp339 b5440
  have b5442 : passed 16 89 := fromEdges (by decide +kernel) b5441
  have b5443 : seedBlock 0 35 := seedFromChild b5442
  have b5444 : seedBlock 1 34 := joinBlocks grp301.2.2.1 b5443
  have b5445 : seedBlock 2 32 := joinBlocks grp301.2.1 b5444
  have b5446 : seedBlock 2 36 := by decide +kernel
  have b5447 : seedBlock 3 32 := joinBlocks b5445 b5446
  have b5448 : seedBlock 1 40 := by decide +kernel
  have b5449 : edgeBlock 14 769 2 0 := by decide +kernel
  have b5450 : edgeBlock 13 11321 2 0 := by decide +kernel
  have b5451 : edgeBlock 13 11321 2 4 := by decide +kernel
  have b5452 : edgeBlock 13 11321 3 0 := joinBlocks b5450 b5451
  have b5453 : edgeBlock 13 11321 3 8 := by decide +kernel
  have b5454 : edgeBlock 13 11321 4 0 := joinBlocks b5452 b5453
  have b5455 : edgeBlock 13 11321 4 16 := by decide +kernel
  exact ⟨b5447, b5448, b5449, b5454, b5455⟩

set_option maxHeartbeats 0 in
private theorem grp341 : edgeBlock 14 769 0 4 ∧ edgeBlock 14 769 0 5 := by
  have b5456 : edgeBlock 13 11321 5 0 := joinBlocks grp340.2.2.2.1 grp340.2.2.2.2
  have b5457 : edgeBlock 13 11321 5 32 := by decide +kernel
  have b5458 : edgeBlock 13 11321 6 0 := joinBlocks b5456 b5457
  have b5459 : edgeBlock 13 11321 6 64 := by decide +kernel
  have b5460 : edgeBlock 13 11321 7 0 := joinBlocks b5458 b5459
  have b5461 : edgeBlock 13 11321 7 128 := by decide +kernel
  have b5462 : edgeBlock 13 11321 8 0 := joinBlocks b5460 b5461
  have b5463 : edgeBlock 13 11321 8 256 := by decide +kernel
  have b5464 : edgeBlock 13 11321 9 0 := joinBlocks b5462 b5463
  have b5465 : edgeBlock 13 11321 9 512 := by decide +kernel
  have b5466 : edgeBlock 13 11321 10 0 := joinBlocks b5464 b5465
  have b5467 : edgeBlock 13 11321 10 1024 := by decide +kernel
  have b5468 : edgeBlock 13 11321 11 0 := joinBlocks b5466 b5467
  have b5469 : passed 14 11321 := fromEdges (by decide +kernel) b5468
  have b5470 : edgeBlock 14 769 0 4 := fromChild (p := 11321) (by decide +kernel) b5469
  have b5471 : edgeBlock 14 769 0 5 := by decide +kernel
  exact ⟨b5470, b5471⟩

set_option maxHeartbeats 0 in
private theorem grp342 : edgeBlock 14 769 9 0 := by
  have b5472 : edgeBlock 14 769 1 4 := joinBlocks grp341.1 grp341.2
  have b5473 : edgeBlock 14 769 1 6 := by decide +kernel
  have b5474 : edgeBlock 14 769 2 4 := joinBlocks b5472 b5473
  have b5475 : edgeBlock 14 769 3 0 := joinBlocks grp340.2.2.1 b5474
  have b5476 : edgeBlock 14 769 3 8 := by decide +kernel
  have b5477 : edgeBlock 14 769 4 0 := joinBlocks b5475 b5476
  have b5478 : edgeBlock 14 769 4 16 := by decide +kernel
  have b5479 : edgeBlock 14 769 5 0 := joinBlocks b5477 b5478
  have b5480 : edgeBlock 14 769 5 32 := by decide +kernel
  have b5481 : edgeBlock 14 769 6 0 := joinBlocks b5479 b5480
  have b5482 : edgeBlock 14 769 6 64 := by decide +kernel
  have b5483 : edgeBlock 14 769 7 0 := joinBlocks b5481 b5482
  have b5484 : edgeBlock 14 769 7 128 := by decide +kernel
  have b5485 : edgeBlock 14 769 8 0 := joinBlocks b5483 b5484
  have b5486 : edgeBlock 14 769 8 256 := by decide +kernel
  have b5487 : edgeBlock 14 769 9 0 := joinBlocks b5485 b5486
  exact b5487

set_option maxHeartbeats 0 in
private theorem grp343 : edgeBlock 15 103 0 0 ∧ edgeBlock 14 557 1 0 ∧ edgeBlock 14 557 0 2 ∧ edgeBlock 10 524599 5 0 ∧ edgeBlock 10 524599 5 32 := by
  have b5488 : edgeBlock 14 769 9 512 := by decide +kernel
  have b5489 : edgeBlock 14 769 10 0 := joinBlocks grp342 b5488
  have b5490 : edgeBlock 14 769 10 1024 := by decide +kernel
  have b5491 : edgeBlock 14 769 11 0 := joinBlocks b5489 b5490
  have b5492 : edgeBlock 14 769 11 2048 := by decide +kernel
  have b5493 : edgeBlock 14 769 12 0 := joinBlocks b5491 b5492
  have b5494 : edgeBlock 14 769 12 4096 := by decide +kernel
  have b5495 : edgeBlock 14 769 13 0 := joinBlocks b5493 b5494
  have b5496 : passed 15 769 := fromEdges (by decide +kernel) b5495
  have b5497 : edgeBlock 15 103 0 0 := fromChild (p := 769) (by decide +kernel) b5496
  have b5498 : edgeBlock 14 557 1 0 := by decide +kernel
  have b5499 : edgeBlock 14 557 0 2 := by decide +kernel
  have b5500 : edgeBlock 10 524599 4 0 := by decide +kernel
  have b5501 : edgeBlock 10 524599 4 16 := by decide +kernel
  have b5502 : edgeBlock 10 524599 5 0 := joinBlocks b5500 b5501
  have b5503 : edgeBlock 10 524599 5 32 := by decide +kernel
  exact ⟨b5497, b5498, b5499, b5502, b5503⟩

set_option maxHeartbeats 0 in
private theorem grp344 : edgeBlock 11 193741 1 0 ∧ edgeBlock 11 193741 1 2 := by
  have b5504 : edgeBlock 10 524599 6 0 := joinBlocks grp343.2.2.2.1 grp343.2.2.2.2
  have b5505 : edgeBlock 10 524599 6 64 := by decide +kernel
  have b5506 : edgeBlock 10 524599 7 0 := joinBlocks b5504 b5505
  have b5507 : edgeBlock 10 524599 7 128 := by decide +kernel
  have b5508 : edgeBlock 10 524599 8 0 := joinBlocks b5506 b5507
  have b5509 : edgeBlock 10 524599 8 256 := by decide +kernel
  have b5510 : edgeBlock 10 524599 9 0 := joinBlocks b5508 b5509
  have b5511 : edgeBlock 10 524599 9 512 := by decide +kernel
  have b5512 : edgeBlock 10 524599 10 0 := joinBlocks b5510 b5511
  have b5513 : edgeBlock 10 524599 10 1024 := by decide +kernel
  have b5514 : edgeBlock 10 524599 11 0 := joinBlocks b5512 b5513
  have b5515 : passed 11 524599 := fromEdges (by decide +kernel) b5514
  have b5516 : edgeBlock 11 193741 0 0 := fromChild (p := 524599) (by decide +kernel) b5515
  have b5517 : edgeBlock 11 193741 0 1 := by decide +kernel
  have b5518 : edgeBlock 11 193741 1 0 := joinBlocks b5516 b5517
  have b5519 : edgeBlock 11 193741 1 2 := by decide +kernel
  exact ⟨b5518, b5519⟩

set_option maxHeartbeats 0 in
private theorem grp345 : edgeBlock 11 193741 9 0 ∧ edgeBlock 11 193741 9 512 := by
  have b5520 : edgeBlock 11 193741 2 0 := joinBlocks grp344.1 grp344.2
  have b5521 : edgeBlock 11 193741 2 4 := by decide +kernel
  have b5522 : edgeBlock 11 193741 3 0 := joinBlocks b5520 b5521
  have b5523 : edgeBlock 11 193741 3 8 := by decide +kernel
  have b5524 : edgeBlock 11 193741 4 0 := joinBlocks b5522 b5523
  have b5525 : edgeBlock 11 193741 4 16 := by decide +kernel
  have b5526 : edgeBlock 11 193741 5 0 := joinBlocks b5524 b5525
  have b5527 : edgeBlock 11 193741 5 32 := by decide +kernel
  have b5528 : edgeBlock 11 193741 6 0 := joinBlocks b5526 b5527
  have b5529 : edgeBlock 11 193741 6 64 := by decide +kernel
  have b5530 : edgeBlock 11 193741 7 0 := joinBlocks b5528 b5529
  have b5531 : edgeBlock 11 193741 7 128 := by decide +kernel
  have b5532 : edgeBlock 11 193741 8 0 := joinBlocks b5530 b5531
  have b5533 : edgeBlock 11 193741 8 256 := by decide +kernel
  have b5534 : edgeBlock 11 193741 9 0 := joinBlocks b5532 b5533
  have b5535 : edgeBlock 11 193741 9 512 := by decide +kernel
  exact ⟨b5534, b5535⟩

set_option maxHeartbeats 0 in
private theorem grp346 : edgeBlock 12 36697 5 0 ∧ edgeBlock 12 36697 5 32 := by
  have b5536 : edgeBlock 11 193741 10 0 := joinBlocks grp345.1 grp345.2
  have b5537 : edgeBlock 11 193741 10 1024 := by decide +kernel
  have b5538 : edgeBlock 11 193741 11 0 := joinBlocks b5536 b5537
  have b5539 : passed 12 193741 := fromEdges (by decide +kernel) b5538
  have b5540 : edgeBlock 12 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b5539
  have b5541 : edgeBlock 12 36697 0 1 := by decide +kernel
  have b5542 : edgeBlock 12 36697 1 0 := joinBlocks b5540 b5541
  have b5543 : edgeBlock 12 36697 1 2 := by decide +kernel
  have b5544 : edgeBlock 12 36697 2 0 := joinBlocks b5542 b5543
  have b5545 : edgeBlock 12 36697 2 4 := by decide +kernel
  have b5546 : edgeBlock 12 36697 3 0 := joinBlocks b5544 b5545
  have b5547 : edgeBlock 12 36697 3 8 := by decide +kernel
  have b5548 : edgeBlock 12 36697 4 0 := joinBlocks b5546 b5547
  have b5549 : edgeBlock 12 36697 4 16 := by decide +kernel
  have b5550 : edgeBlock 12 36697 5 0 := joinBlocks b5548 b5549
  have b5551 : edgeBlock 12 36697 5 32 := by decide +kernel
  exact ⟨b5550, b5551⟩

set_option maxHeartbeats 0 in
private theorem grp347 : edgeBlock 13 7933 1 0 ∧ edgeBlock 13 7933 1 2 := by
  have b5552 : edgeBlock 12 36697 6 0 := joinBlocks grp346.1 grp346.2
  have b5553 : edgeBlock 12 36697 6 64 := by decide +kernel
  have b5554 : edgeBlock 12 36697 7 0 := joinBlocks b5552 b5553
  have b5555 : edgeBlock 12 36697 7 128 := by decide +kernel
  have b5556 : edgeBlock 12 36697 8 0 := joinBlocks b5554 b5555
  have b5557 : edgeBlock 12 36697 8 256 := by decide +kernel
  have b5558 : edgeBlock 12 36697 9 0 := joinBlocks b5556 b5557
  have b5559 : edgeBlock 12 36697 9 512 := by decide +kernel
  have b5560 : edgeBlock 12 36697 10 0 := joinBlocks b5558 b5559
  have b5561 : edgeBlock 12 36697 10 1024 := by decide +kernel
  have b5562 : edgeBlock 12 36697 11 0 := joinBlocks b5560 b5561
  have b5563 : passed 13 36697 := fromEdges (by decide +kernel) b5562
  have b5564 : edgeBlock 13 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b5563
  have b5565 : edgeBlock 13 7933 0 1 := by decide +kernel
  have b5566 : edgeBlock 13 7933 1 0 := joinBlocks b5564 b5565
  have b5567 : edgeBlock 13 7933 1 2 := by decide +kernel
  exact ⟨b5566, b5567⟩

set_option maxHeartbeats 0 in
private theorem grp348 : edgeBlock 13 7933 8 0 ∧ edgeBlock 13 7933 8 256 := by
  have b5568 : edgeBlock 13 7933 2 0 := joinBlocks grp347.1 grp347.2
  have b5569 : edgeBlock 13 7933 2 4 := by decide +kernel
  have b5570 : edgeBlock 13 7933 3 0 := joinBlocks b5568 b5569
  have b5571 : edgeBlock 13 7933 2 8 := by decide +kernel
  have b5572 : edgeBlock 13 7933 2 12 := by decide +kernel
  have b5573 : edgeBlock 13 7933 3 8 := joinBlocks b5571 b5572
  have b5574 : edgeBlock 13 7933 4 0 := joinBlocks b5570 b5573
  have b5575 : edgeBlock 13 7933 4 16 := by decide +kernel
  have b5576 : edgeBlock 13 7933 5 0 := joinBlocks b5574 b5575
  have b5577 : edgeBlock 13 7933 5 32 := by decide +kernel
  have b5578 : edgeBlock 13 7933 6 0 := joinBlocks b5576 b5577
  have b5579 : edgeBlock 13 7933 6 64 := by decide +kernel
  have b5580 : edgeBlock 13 7933 7 0 := joinBlocks b5578 b5579
  have b5581 : edgeBlock 13 7933 7 128 := by decide +kernel
  have b5582 : edgeBlock 13 7933 8 0 := joinBlocks b5580 b5581
  have b5583 : edgeBlock 13 7933 8 256 := by decide +kernel
  exact ⟨b5582, b5583⟩

set_option maxHeartbeats 0 in
private theorem grp349 : edgeBlock 14 557 2 0 ∧ edgeBlock 12 25453 6 0 := by
  have b5584 : edgeBlock 13 7933 9 0 := joinBlocks grp348.1 grp348.2
  have b5585 : edgeBlock 13 7933 9 512 := by decide +kernel
  have b5586 : edgeBlock 13 7933 10 0 := joinBlocks b5584 b5585
  have b5587 : edgeBlock 13 7933 10 1024 := by decide +kernel
  have b5588 : edgeBlock 13 7933 11 0 := joinBlocks b5586 b5587
  have b5589 : edgeBlock 13 7933 11 2048 := by decide +kernel
  have b5590 : edgeBlock 13 7933 12 0 := joinBlocks b5588 b5589
  have b5591 : passed 14 7933 := fromEdges (by decide +kernel) b5590
  have b5592 : edgeBlock 14 557 0 3 := fromChild (p := 7933) (by decide +kernel) b5591
  have b5593 : edgeBlock 14 557 1 2 := joinBlocks grp343.2.2.1 b5592
  have b5594 : edgeBlock 14 557 2 0 := joinBlocks grp343.2.1 b5593
  have b5595 : edgeBlock 12 25453 4 0 := by decide +kernel
  have b5596 : edgeBlock 12 25453 4 16 := by decide +kernel
  have b5597 : edgeBlock 12 25453 5 0 := joinBlocks b5595 b5596
  have b5598 : edgeBlock 12 25453 5 32 := by decide +kernel
  have b5599 : edgeBlock 12 25453 6 0 := joinBlocks b5597 b5598
  exact ⟨b5594, b5599⟩

set_option maxHeartbeats 0 in
private theorem grp350 : edgeBlock 13 4679 1 0 := by
  have b5600 : edgeBlock 12 25453 6 64 := by decide +kernel
  have b5601 : edgeBlock 12 25453 7 0 := joinBlocks grp349.2 b5600
  have b5602 : edgeBlock 12 25453 7 128 := by decide +kernel
  have b5603 : edgeBlock 12 25453 8 0 := joinBlocks b5601 b5602
  have b5604 : edgeBlock 12 25453 8 256 := by decide +kernel
  have b5605 : edgeBlock 12 25453 9 0 := joinBlocks b5603 b5604
  have b5606 : edgeBlock 12 25453 9 512 := by decide +kernel
  have b5607 : edgeBlock 12 25453 10 0 := joinBlocks b5605 b5606
  have b5608 : edgeBlock 12 25453 10 1024 := by decide +kernel
  have b5609 : edgeBlock 12 25453 11 0 := joinBlocks b5607 b5608
  have b5610 : edgeBlock 12 25453 11 2048 := by decide +kernel
  have b5611 : edgeBlock 12 25453 12 0 := joinBlocks b5609 b5610
  have b5612 : passed 13 25453 := fromEdges (by decide +kernel) b5611
  have b5613 : edgeBlock 13 4679 0 0 := fromChild (p := 25453) (by decide +kernel) b5612
  have b5614 : edgeBlock 13 4679 0 1 := by decide +kernel
  have b5615 : edgeBlock 13 4679 1 0 := joinBlocks b5613 b5614
  exact b5615

set_option maxHeartbeats 0 in
private theorem grp351 : edgeBlock 13 4679 9 0 := by
  have b5616 : edgeBlock 13 4679 1 2 := by decide +kernel
  have b5617 : edgeBlock 13 4679 2 0 := joinBlocks grp350 b5616
  have b5618 : edgeBlock 13 4679 2 4 := by decide +kernel
  have b5619 : edgeBlock 13 4679 3 0 := joinBlocks b5617 b5618
  have b5620 : edgeBlock 13 4679 3 8 := by decide +kernel
  have b5621 : edgeBlock 13 4679 4 0 := joinBlocks b5619 b5620
  have b5622 : edgeBlock 13 4679 4 16 := by decide +kernel
  have b5623 : edgeBlock 13 4679 5 0 := joinBlocks b5621 b5622
  have b5624 : edgeBlock 13 4679 5 32 := by decide +kernel
  have b5625 : edgeBlock 13 4679 6 0 := joinBlocks b5623 b5624
  have b5626 : edgeBlock 13 4679 6 64 := by decide +kernel
  have b5627 : edgeBlock 13 4679 7 0 := joinBlocks b5625 b5626
  have b5628 : edgeBlock 13 4679 7 128 := by decide +kernel
  have b5629 : edgeBlock 13 4679 8 0 := joinBlocks b5627 b5628
  have b5630 : edgeBlock 13 4679 8 256 := by decide +kernel
  have b5631 : edgeBlock 13 4679 9 0 := joinBlocks b5629 b5630
  exact b5631

set_option maxHeartbeats 0 in
private theorem grp352 : edgeBlock 14 557 1 4 ∧ edgeBlock 14 557 0 6 ∧ edgeBlock 13 15013 5 0 := by
  have b5632 : edgeBlock 13 4679 9 512 := by decide +kernel
  have b5633 : edgeBlock 13 4679 10 0 := joinBlocks grp351 b5632
  have b5634 : edgeBlock 13 4679 10 1024 := by decide +kernel
  have b5635 : edgeBlock 13 4679 11 0 := joinBlocks b5633 b5634
  have b5636 : edgeBlock 13 4679 11 2048 := by decide +kernel
  have b5637 : edgeBlock 13 4679 12 0 := joinBlocks b5635 b5636
  have b5638 : passed 14 4679 := fromEdges (by decide +kernel) b5637
  have b5639 : edgeBlock 14 557 0 4 := fromChild (p := 4679) (by decide +kernel) b5638
  have b5640 : edgeBlock 14 557 0 5 := by decide +kernel
  have b5641 : edgeBlock 14 557 1 4 := joinBlocks b5639 b5640
  have b5642 : edgeBlock 14 557 0 6 := by decide +kernel
  have b5643 : edgeBlock 13 15013 3 0 := by decide +kernel
  have b5644 : edgeBlock 13 15013 3 8 := by decide +kernel
  have b5645 : edgeBlock 13 15013 4 0 := joinBlocks b5643 b5644
  have b5646 : edgeBlock 13 15013 4 16 := by decide +kernel
  have b5647 : edgeBlock 13 15013 5 0 := joinBlocks b5645 b5646
  exact ⟨b5641, b5642, b5647⟩

set_option maxHeartbeats 0 in
private theorem grp353 : edgeBlock 14 557 2 4 := by
  have b5648 : edgeBlock 13 15013 5 32 := by decide +kernel
  have b5649 : edgeBlock 13 15013 6 0 := joinBlocks grp352.2.2 b5648
  have b5650 : edgeBlock 13 15013 6 64 := by decide +kernel
  have b5651 : edgeBlock 13 15013 7 0 := joinBlocks b5649 b5650
  have b5652 : edgeBlock 13 15013 7 128 := by decide +kernel
  have b5653 : edgeBlock 13 15013 8 0 := joinBlocks b5651 b5652
  have b5654 : edgeBlock 13 15013 8 256 := by decide +kernel
  have b5655 : edgeBlock 13 15013 9 0 := joinBlocks b5653 b5654
  have b5656 : edgeBlock 13 15013 9 512 := by decide +kernel
  have b5657 : edgeBlock 13 15013 10 0 := joinBlocks b5655 b5656
  have b5658 : edgeBlock 13 15013 10 1024 := by decide +kernel
  have b5659 : edgeBlock 13 15013 11 0 := joinBlocks b5657 b5658
  have b5660 : passed 14 15013 := fromEdges (by decide +kernel) b5659
  have b5661 : edgeBlock 14 557 0 7 := fromChild (p := 15013) (by decide +kernel) b5660
  have b5662 : edgeBlock 14 557 1 6 := joinBlocks grp352.2.1 b5661
  have b5663 : edgeBlock 14 557 2 4 := joinBlocks grp352.1 b5662
  exact b5663

set_option maxHeartbeats 0 in
private theorem grp354 : edgeBlock 14 557 3 0 ∧ edgeBlock 14 557 2 8 ∧ edgeBlock 13 9791 9 0 ∧ edgeBlock 13 9791 9 512 := by
  have b5664 : edgeBlock 14 557 3 0 := joinBlocks grp349.1 grp353
  have b5665 : edgeBlock 14 557 1 8 := by decide +kernel
  have b5666 : edgeBlock 14 557 1 10 := by decide +kernel
  have b5667 : edgeBlock 14 557 2 8 := joinBlocks b5665 b5666
  have b5668 : edgeBlock 13 9791 4 0 := by decide +kernel
  have b5669 : edgeBlock 13 9791 4 16 := by decide +kernel
  have b5670 : edgeBlock 13 9791 5 0 := joinBlocks b5668 b5669
  have b5671 : edgeBlock 13 9791 5 32 := by decide +kernel
  have b5672 : edgeBlock 13 9791 6 0 := joinBlocks b5670 b5671
  have b5673 : edgeBlock 13 9791 6 64 := by decide +kernel
  have b5674 : edgeBlock 13 9791 7 0 := joinBlocks b5672 b5673
  have b5675 : edgeBlock 13 9791 7 128 := by decide +kernel
  have b5676 : edgeBlock 13 9791 8 0 := joinBlocks b5674 b5675
  have b5677 : edgeBlock 13 9791 8 256 := by decide +kernel
  have b5678 : edgeBlock 13 9791 9 0 := joinBlocks b5676 b5677
  have b5679 : edgeBlock 13 9791 9 512 := by decide +kernel
  exact ⟨b5664, b5667, b5678, b5679⟩

set_option maxHeartbeats 0 in
private theorem grp355 : edgeBlock 14 557 6 0 ∧ edgeBlock 14 557 6 64 := by
  have b5680 : edgeBlock 13 9791 10 0 := joinBlocks grp354.2.2.1 grp354.2.2.2
  have b5681 : edgeBlock 13 9791 10 1024 := by decide +kernel
  have b5682 : edgeBlock 13 9791 11 0 := joinBlocks b5680 b5681
  have b5683 : passed 14 9791 := fromEdges (by decide +kernel) b5682
  have b5684 : edgeBlock 14 557 0 12 := fromChild (p := 9791) (by decide +kernel) b5683
  have b5685 : edgeBlock 14 557 0 13 := by decide +kernel
  have b5686 : edgeBlock 14 557 1 12 := joinBlocks b5684 b5685
  have b5687 : edgeBlock 14 557 1 14 := by decide +kernel
  have b5688 : edgeBlock 14 557 2 12 := joinBlocks b5686 b5687
  have b5689 : edgeBlock 14 557 3 8 := joinBlocks grp354.2.1 b5688
  have b5690 : edgeBlock 14 557 4 0 := joinBlocks grp354.1 b5689
  have b5691 : edgeBlock 14 557 4 16 := by decide +kernel
  have b5692 : edgeBlock 14 557 5 0 := joinBlocks b5690 b5691
  have b5693 : edgeBlock 14 557 5 32 := by decide +kernel
  have b5694 : edgeBlock 14 557 6 0 := joinBlocks b5692 b5693
  have b5695 : edgeBlock 14 557 6 64 := by decide +kernel
  exact ⟨b5694, b5695⟩

set_option maxHeartbeats 0 in
private theorem grp356 : edgeBlock 15 103 1 0 := by
  have b5696 : edgeBlock 14 557 7 0 := joinBlocks grp355.1 grp355.2
  have b5697 : edgeBlock 14 557 7 128 := by decide +kernel
  have b5698 : edgeBlock 14 557 8 0 := joinBlocks b5696 b5697
  have b5699 : edgeBlock 14 557 8 256 := by decide +kernel
  have b5700 : edgeBlock 14 557 9 0 := joinBlocks b5698 b5699
  have b5701 : edgeBlock 14 557 9 512 := by decide +kernel
  have b5702 : edgeBlock 14 557 10 0 := joinBlocks b5700 b5701
  have b5703 : edgeBlock 14 557 10 1024 := by decide +kernel
  have b5704 : edgeBlock 14 557 11 0 := joinBlocks b5702 b5703
  have b5705 : edgeBlock 14 557 11 2048 := by decide +kernel
  have b5706 : edgeBlock 14 557 12 0 := joinBlocks b5704 b5705
  have b5707 : edgeBlock 14 557 12 4096 := by decide +kernel
  have b5708 : edgeBlock 14 557 13 0 := joinBlocks b5706 b5707
  have b5709 : passed 15 557 := fromEdges (by decide +kernel) b5708
  have b5710 : edgeBlock 15 103 0 1 := fromChild (p := 557) (by decide +kernel) b5709
  have b5711 : edgeBlock 15 103 1 0 := joinBlocks grp343.1 b5710
  exact b5711

set_option maxHeartbeats 0 in
private theorem grp357 : edgeBlock 15 103 3 0 ∧ edgeBlock 15 103 0 8 ∧ edgeBlock 14 2089 8 0 := by
  have b5712 : edgeBlock 15 103 1 2 := by decide +kernel
  have b5713 : edgeBlock 15 103 2 0 := joinBlocks grp356 b5712
  have b5714 : edgeBlock 15 103 1 4 := by decide +kernel
  have b5715 : edgeBlock 15 103 0 6 := by decide +kernel
  have b5716 : edgeBlock 15 103 0 7 := fromChild (p := 1327) (by decide +kernel) grp218.1
  have b5717 : edgeBlock 15 103 1 6 := joinBlocks b5715 b5716
  have b5718 : edgeBlock 15 103 2 4 := joinBlocks b5714 b5717
  have b5719 : edgeBlock 15 103 3 0 := joinBlocks b5713 b5718
  have b5720 : edgeBlock 15 103 0 8 := by decide +kernel
  have b5721 : edgeBlock 14 2089 5 0 := by decide +kernel
  have b5722 : edgeBlock 14 2089 5 32 := by decide +kernel
  have b5723 : edgeBlock 14 2089 6 0 := joinBlocks b5721 b5722
  have b5724 : edgeBlock 14 2089 6 64 := by decide +kernel
  have b5725 : edgeBlock 14 2089 7 0 := joinBlocks b5723 b5724
  have b5726 : edgeBlock 14 2089 7 128 := by decide +kernel
  have b5727 : edgeBlock 14 2089 8 0 := joinBlocks b5725 b5726
  exact ⟨b5719, b5720, b5727⟩

set_option maxHeartbeats 0 in
private theorem grp358 : edgeBlock 15 103 2 8 ∧ edgeBlock 15 103 0 12 ∧ passed 15 2531 := by
  have b5728 : edgeBlock 14 2089 8 256 := by decide +kernel
  have b5729 : edgeBlock 14 2089 9 0 := joinBlocks grp357.2.2 b5728
  have b5730 : edgeBlock 14 2089 9 512 := by decide +kernel
  have b5731 : edgeBlock 14 2089 10 0 := joinBlocks b5729 b5730
  have b5732 : edgeBlock 14 2089 10 1024 := by decide +kernel
  have b5733 : edgeBlock 14 2089 11 0 := joinBlocks b5731 b5732
  have b5734 : passed 15 2089 := fromEdges (by decide +kernel) b5733
  have b5735 : edgeBlock 15 103 0 9 := fromChild (p := 2089) (by decide +kernel) b5734
  have b5736 : edgeBlock 15 103 1 8 := joinBlocks grp357.2.1 b5735
  have b5737 : edgeBlock 15 103 1 10 := by decide +kernel
  have b5738 : edgeBlock 15 103 2 8 := joinBlocks b5736 b5737
  have b5739 : edgeBlock 15 103 0 12 := by decide +kernel
  have b5740 : edgeBlock 14 2531 10 0 := by decide +kernel
  have b5741 : edgeBlock 14 2531 10 1024 := by decide +kernel
  have b5742 : edgeBlock 14 2531 11 0 := joinBlocks b5740 b5741
  have b5743 : passed 15 2531 := fromEdges (by decide +kernel) b5742
  exact ⟨b5738, b5739, b5743⟩

set_option maxHeartbeats 0 in
private theorem grp359 : edgeBlock 15 103 4 0 ∧ edgeBlock 13 12959 4 0 ∧ edgeBlock 13 12959 4 16 := by
  have b5744 : edgeBlock 15 103 0 13 := fromChild (p := 2531) (by decide +kernel) grp358.2.2
  have b5745 : edgeBlock 15 103 1 12 := joinBlocks grp358.2.1 b5744
  have b5746 : edgeBlock 15 103 1 14 := by decide +kernel
  have b5747 : edgeBlock 15 103 2 12 := joinBlocks b5745 b5746
  have b5748 : edgeBlock 15 103 3 8 := joinBlocks grp358.1 b5747
  have b5749 : edgeBlock 15 103 4 0 := joinBlocks grp357.1 b5748
  have b5750 : edgeBlock 13 12959 0 0 := by decide +kernel
  have b5751 : edgeBlock 13 12959 0 1 := by decide +kernel
  have b5752 : edgeBlock 13 12959 1 0 := joinBlocks b5750 b5751
  have b5753 : edgeBlock 13 12959 1 2 := by decide +kernel
  have b5754 : edgeBlock 13 12959 2 0 := joinBlocks b5752 b5753
  have b5755 : edgeBlock 13 12959 2 4 := by decide +kernel
  have b5756 : edgeBlock 13 12959 3 0 := joinBlocks b5754 b5755
  have b5757 : edgeBlock 13 12959 3 8 := by decide +kernel
  have b5758 : edgeBlock 13 12959 4 0 := joinBlocks b5756 b5757
  have b5759 : edgeBlock 13 12959 4 16 := by decide +kernel
  exact ⟨b5749, b5758, b5759⟩

set_option maxHeartbeats 0 in
private theorem grp360 : edgeBlock 14 3191 0 0 ∧ edgeBlock 14 3191 0 1 := by
  have b5760 : edgeBlock 13 12959 5 0 := joinBlocks grp359.2.1 grp359.2.2
  have b5761 : edgeBlock 13 12959 5 32 := by decide +kernel
  have b5762 : edgeBlock 13 12959 6 0 := joinBlocks b5760 b5761
  have b5763 : edgeBlock 13 12959 6 64 := by decide +kernel
  have b5764 : edgeBlock 13 12959 7 0 := joinBlocks b5762 b5763
  have b5765 : edgeBlock 13 12959 7 128 := by decide +kernel
  have b5766 : edgeBlock 13 12959 8 0 := joinBlocks b5764 b5765
  have b5767 : edgeBlock 13 12959 8 256 := by decide +kernel
  have b5768 : edgeBlock 13 12959 9 0 := joinBlocks b5766 b5767
  have b5769 : edgeBlock 13 12959 9 512 := by decide +kernel
  have b5770 : edgeBlock 13 12959 10 0 := joinBlocks b5768 b5769
  have b5771 : edgeBlock 13 12959 10 1024 := by decide +kernel
  have b5772 : edgeBlock 13 12959 11 0 := joinBlocks b5770 b5771
  have b5773 : passed 14 12959 := fromEdges (by decide +kernel) b5772
  have b5774 : edgeBlock 14 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b5773
  have b5775 : edgeBlock 14 3191 0 1 := by decide +kernel
  exact ⟨b5774, b5775⟩

set_option maxHeartbeats 0 in
private theorem grp361 : edgeBlock 14 3191 8 0 ∧ edgeBlock 14 3191 8 256 := by
  have b5776 : edgeBlock 14 3191 1 0 := joinBlocks grp360.1 grp360.2
  have b5777 : edgeBlock 14 3191 1 2 := by decide +kernel
  have b5778 : edgeBlock 14 3191 2 0 := joinBlocks b5776 b5777
  have b5779 : edgeBlock 14 3191 2 4 := by decide +kernel
  have b5780 : edgeBlock 14 3191 3 0 := joinBlocks b5778 b5779
  have b5781 : edgeBlock 14 3191 3 8 := by decide +kernel
  have b5782 : edgeBlock 14 3191 4 0 := joinBlocks b5780 b5781
  have b5783 : edgeBlock 14 3191 4 16 := by decide +kernel
  have b5784 : edgeBlock 14 3191 5 0 := joinBlocks b5782 b5783
  have b5785 : edgeBlock 14 3191 5 32 := by decide +kernel
  have b5786 : edgeBlock 14 3191 6 0 := joinBlocks b5784 b5785
  have b5787 : edgeBlock 14 3191 6 64 := by decide +kernel
  have b5788 : edgeBlock 14 3191 7 0 := joinBlocks b5786 b5787
  have b5789 : edgeBlock 14 3191 7 128 := by decide +kernel
  have b5790 : edgeBlock 14 3191 8 0 := joinBlocks b5788 b5789
  have b5791 : edgeBlock 14 3191 8 256 := by decide +kernel
  exact ⟨b5790, b5791⟩

set_option maxHeartbeats 0 in
private theorem grp362 : edgeBlock 15 103 3 16 ∧ edgeBlock 15 103 2 24 ∧ edgeBlock 14 6691 7 0 ∧ edgeBlock 14 6691 7 128 := by
  have b5792 : edgeBlock 14 3191 9 0 := joinBlocks grp361.1 grp361.2
  have b5793 : edgeBlock 14 3191 9 512 := by decide +kernel
  have b5794 : edgeBlock 14 3191 10 0 := joinBlocks b5792 b5793
  have b5795 : edgeBlock 14 3191 10 1024 := by decide +kernel
  have b5796 : edgeBlock 14 3191 11 0 := joinBlocks b5794 b5795
  have b5797 : passed 15 3191 := fromEdges (by decide +kernel) b5796
  have b5798 : edgeBlock 15 103 0 16 := fromChild (p := 3191) (by decide +kernel) b5797
  have b5799 : edgeBlock 15 103 0 17 := by decide +kernel
  have b5800 : edgeBlock 15 103 1 16 := joinBlocks b5798 b5799
  have b5801 : edgeBlock 15 103 1 18 := by decide +kernel
  have b5802 : edgeBlock 15 103 2 16 := joinBlocks b5800 b5801
  have b5803 : edgeBlock 15 103 2 20 := by decide +kernel
  have b5804 : edgeBlock 15 103 3 16 := joinBlocks b5802 b5803
  have b5805 : edgeBlock 15 103 2 24 := by decide +kernel
  have b5806 : edgeBlock 14 6691 7 0 := by decide +kernel
  have b5807 : edgeBlock 14 6691 7 128 := by decide +kernel
  exact ⟨b5804, b5805, b5806, b5807⟩

set_option maxHeartbeats 0 in
private theorem grp363 : edgeBlock 15 103 5 0 ∧ edgeBlock 15 103 3 32 ∧ edgeBlock 15 103 3 40 := by
  have b5808 : edgeBlock 14 6691 8 0 := joinBlocks grp362.2.2.1 grp362.2.2.2
  have b5809 : edgeBlock 14 6691 8 256 := by decide +kernel
  have b5810 : edgeBlock 14 6691 9 0 := joinBlocks b5808 b5809
  have b5811 : edgeBlock 14 6691 9 512 := by decide +kernel
  have b5812 : edgeBlock 14 6691 10 0 := joinBlocks b5810 b5811
  have b5813 : passed 15 6691 := fromEdges (by decide +kernel) b5812
  have b5814 : edgeBlock 15 103 0 28 := fromChild (p := 6691) (by decide +kernel) b5813
  have b5815 : edgeBlock 15 103 0 29 := by decide +kernel
  have b5816 : edgeBlock 15 103 1 28 := joinBlocks b5814 b5815
  have b5817 : edgeBlock 15 103 1 30 := by decide +kernel
  have b5818 : edgeBlock 15 103 2 28 := joinBlocks b5816 b5817
  have b5819 : edgeBlock 15 103 3 24 := joinBlocks grp362.2.1 b5818
  have b5820 : edgeBlock 15 103 4 16 := joinBlocks grp362.1 b5819
  have b5821 : edgeBlock 15 103 5 0 := joinBlocks grp359.1 b5820
  have b5822 : edgeBlock 15 103 3 32 := by decide +kernel
  have b5823 : edgeBlock 15 103 3 40 := by decide +kernel
  exact ⟨b5821, b5822, b5823⟩

set_option maxHeartbeats 0 in
private theorem grp364 : edgeBlock 15 103 11 0 := by
  have b5824 : edgeBlock 15 103 4 32 := joinBlocks grp363.2.1 grp363.2.2
  have b5825 : edgeBlock 15 103 4 48 := by decide +kernel
  have b5826 : edgeBlock 15 103 5 32 := joinBlocks b5824 b5825
  have b5827 : edgeBlock 15 103 6 0 := joinBlocks grp363.1 b5826
  have b5828 : edgeBlock 15 103 5 64 := by decide +kernel
  have b5829 : edgeBlock 15 103 5 96 := by decide +kernel
  have b5830 : edgeBlock 15 103 6 64 := joinBlocks b5828 b5829
  have b5831 : edgeBlock 15 103 7 0 := joinBlocks b5827 b5830
  have b5832 : edgeBlock 15 103 7 128 := by decide +kernel
  have b5833 : edgeBlock 15 103 8 0 := joinBlocks b5831 b5832
  have b5834 : edgeBlock 15 103 8 256 := by decide +kernel
  have b5835 : edgeBlock 15 103 9 0 := joinBlocks b5833 b5834
  have b5836 : edgeBlock 15 103 9 512 := by decide +kernel
  have b5837 : edgeBlock 15 103 10 0 := joinBlocks b5835 b5836
  have b5838 : edgeBlock 15 103 10 1024 := by decide +kernel
  have b5839 : edgeBlock 15 103 11 0 := joinBlocks b5837 b5838
  exact b5839

set_option maxHeartbeats 0 in
private theorem grp365 : seedBlock 2 40 ∧ seedBlock 0 44 ∧ edgeBlock 15 109 2 0 ∧ edgeBlock 15 109 1 4 ∧ edgeBlock 12 25679 5 0 ∧ edgeBlock 12 25679 5 32 := by
  have b5840 : edgeBlock 15 103 11 2048 := by decide +kernel
  have b5841 : edgeBlock 15 103 12 0 := joinBlocks grp364 b5840
  have b5842 : edgeBlock 15 103 12 4096 := by decide +kernel
  have b5843 : edgeBlock 15 103 13 0 := joinBlocks b5841 b5842
  have b5844 : edgeBlock 15 103 13 8192 := by decide +kernel
  have b5845 : edgeBlock 15 103 14 0 := joinBlocks b5843 b5844
  have b5846 : passed 16 103 := fromEdges (by decide +kernel) b5845
  have b5847 : seedBlock 0 42 := seedFromChild b5846
  have b5848 : seedBlock 0 43 := by decide +kernel
  have b5849 : seedBlock 1 42 := joinBlocks b5847 b5848
  have b5850 : seedBlock 2 40 := joinBlocks grp340.2.1 b5849
  have b5851 : seedBlock 0 44 := by decide +kernel
  have b5852 : edgeBlock 15 109 2 0 := by decide +kernel
  have b5853 : edgeBlock 15 109 1 4 := by decide +kernel
  have b5854 : edgeBlock 12 25679 5 0 := by decide +kernel
  have b5855 : edgeBlock 12 25679 5 32 := by decide +kernel
  exact ⟨b5850, b5851, b5852, b5853, b5854, b5855⟩

set_option maxHeartbeats 0 in
private theorem grp366 : edgeBlock 13 6199 0 0 ∧ edgeBlock 13 6199 0 1 := by
  have b5856 : edgeBlock 12 25679 6 0 := joinBlocks grp365.2.2.2.2.1 grp365.2.2.2.2.2
  have b5857 : edgeBlock 12 25679 6 64 := by decide +kernel
  have b5858 : edgeBlock 12 25679 7 0 := joinBlocks b5856 b5857
  have b5859 : edgeBlock 12 25679 7 128 := by decide +kernel
  have b5860 : edgeBlock 12 25679 8 0 := joinBlocks b5858 b5859
  have b5861 : edgeBlock 12 25679 8 256 := by decide +kernel
  have b5862 : edgeBlock 12 25679 9 0 := joinBlocks b5860 b5861
  have b5863 : edgeBlock 12 25679 9 512 := by decide +kernel
  have b5864 : edgeBlock 12 25679 10 0 := joinBlocks b5862 b5863
  have b5865 : edgeBlock 12 25679 10 1024 := by decide +kernel
  have b5866 : edgeBlock 12 25679 11 0 := joinBlocks b5864 b5865
  have b5867 : edgeBlock 12 25679 11 2048 := by decide +kernel
  have b5868 : edgeBlock 12 25679 12 0 := joinBlocks b5866 b5867
  have b5869 : passed 13 25679 := fromEdges (by decide +kernel) b5868
  have b5870 : edgeBlock 13 6199 0 0 := fromChild (p := 25679) (by decide +kernel) b5869
  have b5871 : edgeBlock 13 6199 0 1 := by decide +kernel
  exact ⟨b5870, b5871⟩

set_option maxHeartbeats 0 in
private theorem grp367 : edgeBlock 13 6199 8 0 ∧ edgeBlock 13 6199 8 256 := by
  have b5872 : edgeBlock 13 6199 1 0 := joinBlocks grp366.1 grp366.2
  have b5873 : edgeBlock 13 6199 1 2 := by decide +kernel
  have b5874 : edgeBlock 13 6199 2 0 := joinBlocks b5872 b5873
  have b5875 : edgeBlock 13 6199 2 4 := by decide +kernel
  have b5876 : edgeBlock 13 6199 3 0 := joinBlocks b5874 b5875
  have b5877 : edgeBlock 13 6199 3 8 := by decide +kernel
  have b5878 : edgeBlock 13 6199 4 0 := joinBlocks b5876 b5877
  have b5879 : edgeBlock 13 6199 4 16 := by decide +kernel
  have b5880 : edgeBlock 13 6199 5 0 := joinBlocks b5878 b5879
  have b5881 : edgeBlock 13 6199 5 32 := by decide +kernel
  have b5882 : edgeBlock 13 6199 6 0 := joinBlocks b5880 b5881
  have b5883 : edgeBlock 13 6199 6 64 := by decide +kernel
  have b5884 : edgeBlock 13 6199 7 0 := joinBlocks b5882 b5883
  have b5885 : edgeBlock 13 6199 7 128 := by decide +kernel
  have b5886 : edgeBlock 13 6199 8 0 := joinBlocks b5884 b5885
  have b5887 : edgeBlock 13 6199 8 256 := by decide +kernel
  exact ⟨b5886, b5887⟩

set_option maxHeartbeats 0 in
private theorem grp368 : edgeBlock 14 1511 3 0 ∧ edgeBlock 14 1511 3 8 := by
  have b5888 : edgeBlock 13 6199 9 0 := joinBlocks grp367.1 grp367.2
  have b5889 : edgeBlock 13 6199 9 512 := by decide +kernel
  have b5890 : edgeBlock 13 6199 10 0 := joinBlocks b5888 b5889
  have b5891 : edgeBlock 13 6199 10 1024 := by decide +kernel
  have b5892 : edgeBlock 13 6199 11 0 := joinBlocks b5890 b5891
  have b5893 : edgeBlock 13 6199 11 2048 := by decide +kernel
  have b5894 : edgeBlock 13 6199 12 0 := joinBlocks b5892 b5893
  have b5895 : passed 14 6199 := fromEdges (by decide +kernel) b5894
  have b5896 : edgeBlock 14 1511 0 0 := fromChild (p := 6199) (by decide +kernel) b5895
  have b5897 : edgeBlock 14 1511 0 1 := by decide +kernel
  have b5898 : edgeBlock 14 1511 1 0 := joinBlocks b5896 b5897
  have b5899 : edgeBlock 14 1511 1 2 := by decide +kernel
  have b5900 : edgeBlock 14 1511 2 0 := joinBlocks b5898 b5899
  have b5901 : edgeBlock 14 1511 2 4 := by decide +kernel
  have b5902 : edgeBlock 14 1511 3 0 := joinBlocks b5900 b5901
  have b5903 : edgeBlock 14 1511 3 8 := by decide +kernel
  exact ⟨b5902, b5903⟩

set_option maxHeartbeats 0 in
private theorem grp369 : edgeBlock 14 1511 11 0 ∧ edgeBlock 14 1511 11 2048 := by
  have b5904 : edgeBlock 14 1511 4 0 := joinBlocks grp368.1 grp368.2
  have b5905 : edgeBlock 14 1511 4 16 := by decide +kernel
  have b5906 : edgeBlock 14 1511 5 0 := joinBlocks b5904 b5905
  have b5907 : edgeBlock 14 1511 5 32 := by decide +kernel
  have b5908 : edgeBlock 14 1511 6 0 := joinBlocks b5906 b5907
  have b5909 : edgeBlock 14 1511 6 64 := by decide +kernel
  have b5910 : edgeBlock 14 1511 7 0 := joinBlocks b5908 b5909
  have b5911 : edgeBlock 14 1511 7 128 := by decide +kernel
  have b5912 : edgeBlock 14 1511 8 0 := joinBlocks b5910 b5911
  have b5913 : edgeBlock 14 1511 8 256 := by decide +kernel
  have b5914 : edgeBlock 14 1511 9 0 := joinBlocks b5912 b5913
  have b5915 : edgeBlock 14 1511 9 512 := by decide +kernel
  have b5916 : edgeBlock 14 1511 10 0 := joinBlocks b5914 b5915
  have b5917 : edgeBlock 14 1511 10 1024 := by decide +kernel
  have b5918 : edgeBlock 14 1511 11 0 := joinBlocks b5916 b5917
  have b5919 : edgeBlock 14 1511 11 2048 := by decide +kernel
  exact ⟨b5918, b5919⟩

set_option maxHeartbeats 0 in
private theorem grp370 : edgeBlock 15 109 3 0 ∧ edgeBlock 15 109 2 8 ∧ edgeBlock 14 2467 3 0 ∧ edgeBlock 14 2467 3 8 := by
  have b5920 : edgeBlock 14 1511 12 0 := joinBlocks grp369.1 grp369.2
  have b5921 : passed 15 1511 := fromEdges (by decide +kernel) b5920
  have b5922 : edgeBlock 15 109 0 6 := fromChild (p := 1511) (by decide +kernel) b5921
  have b5923 : edgeBlock 15 109 0 7 := by decide +kernel
  have b5924 : edgeBlock 15 109 1 6 := joinBlocks b5922 b5923
  have b5925 : edgeBlock 15 109 2 4 := joinBlocks grp365.2.2.2.1 b5924
  have b5926 : edgeBlock 15 109 3 0 := joinBlocks grp365.2.2.1 b5925
  have b5927 : edgeBlock 15 109 2 8 := by decide +kernel
  have b5928 : edgeBlock 14 2467 0 0 := by decide +kernel
  have b5929 : edgeBlock 14 2467 0 1 := by decide +kernel
  have b5930 : edgeBlock 14 2467 1 0 := joinBlocks b5928 b5929
  have b5931 : edgeBlock 14 2467 1 2 := by decide +kernel
  have b5932 : edgeBlock 14 2467 2 0 := joinBlocks b5930 b5931
  have b5933 : edgeBlock 14 2467 2 4 := by decide +kernel
  have b5934 : edgeBlock 14 2467 3 0 := joinBlocks b5932 b5933
  have b5935 : edgeBlock 14 2467 3 8 := by decide +kernel
  exact ⟨b5926, b5927, b5934, b5935⟩

set_option maxHeartbeats 0 in
private theorem grp371 : passed 15 2467 := by
  have b5936 : edgeBlock 14 2467 4 0 := joinBlocks grp370.2.2.1 grp370.2.2.2
  have b5937 : edgeBlock 14 2467 4 16 := by decide +kernel
  have b5938 : edgeBlock 14 2467 5 0 := joinBlocks b5936 b5937
  have b5939 : edgeBlock 14 2467 5 32 := by decide +kernel
  have b5940 : edgeBlock 14 2467 6 0 := joinBlocks b5938 b5939
  have b5941 : edgeBlock 14 2467 6 64 := by decide +kernel
  have b5942 : edgeBlock 14 2467 7 0 := joinBlocks b5940 b5941
  have b5943 : edgeBlock 14 2467 7 128 := by decide +kernel
  have b5944 : edgeBlock 14 2467 8 0 := joinBlocks b5942 b5943
  have b5945 : edgeBlock 14 2467 8 256 := by decide +kernel
  have b5946 : edgeBlock 14 2467 9 0 := joinBlocks b5944 b5945
  have b5947 : edgeBlock 14 2467 9 512 := by decide +kernel
  have b5948 : edgeBlock 14 2467 10 0 := joinBlocks b5946 b5947
  have b5949 : edgeBlock 14 2467 10 1024 := by decide +kernel
  have b5950 : edgeBlock 14 2467 11 0 := joinBlocks b5948 b5949
  have b5951 : passed 15 2467 := fromEdges (by decide +kernel) b5950
  exact b5951

set_option maxHeartbeats 0 in
private theorem grp372 : edgeBlock 15 109 4 0 ∧ edgeBlock 14 2111 1 0 ∧ edgeBlock 14 2111 0 2 ∧ edgeBlock 13 22189 7 0 := by
  have b5952 : edgeBlock 15 109 0 12 := fromChild (p := 2467) (by decide +kernel) grp371
  have b5953 : edgeBlock 15 109 0 13 := by decide +kernel
  have b5954 : edgeBlock 15 109 1 12 := joinBlocks b5952 b5953
  have b5955 : edgeBlock 15 109 1 14 := by decide +kernel
  have b5956 : edgeBlock 15 109 2 12 := joinBlocks b5954 b5955
  have b5957 : edgeBlock 15 109 3 8 := joinBlocks grp370.2.1 b5956
  have b5958 : edgeBlock 15 109 4 0 := joinBlocks grp370.1 b5957
  have b5959 : edgeBlock 14 2111 1 0 := by decide +kernel
  have b5960 : edgeBlock 14 2111 0 2 := by decide +kernel
  have b5961 : edgeBlock 13 22189 4 0 := by decide +kernel
  have b5962 : edgeBlock 13 22189 4 16 := by decide +kernel
  have b5963 : edgeBlock 13 22189 5 0 := joinBlocks b5961 b5962
  have b5964 : edgeBlock 13 22189 5 32 := by decide +kernel
  have b5965 : edgeBlock 13 22189 6 0 := joinBlocks b5963 b5964
  have b5966 : edgeBlock 13 22189 6 64 := by decide +kernel
  have b5967 : edgeBlock 13 22189 7 0 := joinBlocks b5965 b5966
  exact ⟨b5958, b5959, b5960, b5967⟩

set_option maxHeartbeats 0 in
private theorem grp373 : edgeBlock 14 2111 5 0 := by
  have b5968 : edgeBlock 13 22189 7 128 := by decide +kernel
  have b5969 : edgeBlock 13 22189 8 0 := joinBlocks grp372.2.2.2 b5968
  have b5970 : edgeBlock 13 22189 8 256 := by decide +kernel
  have b5971 : edgeBlock 13 22189 9 0 := joinBlocks b5969 b5970
  have b5972 : edgeBlock 13 22189 9 512 := by decide +kernel
  have b5973 : edgeBlock 13 22189 10 0 := joinBlocks b5971 b5972
  have b5974 : passed 14 22189 := fromEdges (by decide +kernel) b5973
  have b5975 : edgeBlock 14 2111 0 3 := fromChild (p := 22189) (by decide +kernel) b5974
  have b5976 : edgeBlock 14 2111 1 2 := joinBlocks grp372.2.2.1 b5975
  have b5977 : edgeBlock 14 2111 2 0 := joinBlocks grp372.2.1 b5976
  have b5978 : edgeBlock 14 2111 2 4 := by decide +kernel
  have b5979 : edgeBlock 14 2111 3 0 := joinBlocks b5977 b5978
  have b5980 : edgeBlock 14 2111 3 8 := by decide +kernel
  have b5981 : edgeBlock 14 2111 4 0 := joinBlocks b5979 b5980
  have b5982 : edgeBlock 14 2111 4 16 := by decide +kernel
  have b5983 : edgeBlock 14 2111 5 0 := joinBlocks b5981 b5982
  exact b5983

set_option maxHeartbeats 0 in
private theorem grp374 : edgeBlock 15 109 1 16 := by
  have b5984 : edgeBlock 14 2111 5 32 := by decide +kernel
  have b5985 : edgeBlock 14 2111 6 0 := joinBlocks grp373 b5984
  have b5986 : edgeBlock 14 2111 6 64 := by decide +kernel
  have b5987 : edgeBlock 14 2111 7 0 := joinBlocks b5985 b5986
  have b5988 : edgeBlock 14 2111 7 128 := by decide +kernel
  have b5989 : edgeBlock 14 2111 8 0 := joinBlocks b5987 b5988
  have b5990 : edgeBlock 14 2111 8 256 := by decide +kernel
  have b5991 : edgeBlock 14 2111 9 0 := joinBlocks b5989 b5990
  have b5992 : edgeBlock 14 2111 9 512 := by decide +kernel
  have b5993 : edgeBlock 14 2111 10 0 := joinBlocks b5991 b5992
  have b5994 : edgeBlock 14 2111 10 1024 := by decide +kernel
  have b5995 : edgeBlock 14 2111 11 0 := joinBlocks b5993 b5994
  have b5996 : passed 15 2111 := fromEdges (by decide +kernel) b5995
  have b5997 : edgeBlock 15 109 0 16 := fromChild (p := 2111) (by decide +kernel) b5996
  have b5998 : edgeBlock 15 109 0 17 := by decide +kernel
  have b5999 : edgeBlock 15 109 1 16 := joinBlocks b5997 b5998
  exact b5999

set_option maxHeartbeats 0 in
private theorem grp375 : edgeBlock 15 109 5 0 ∧ edgeBlock 15 109 5 32 := by
  have b6000 : edgeBlock 15 109 1 18 := by decide +kernel
  have b6001 : edgeBlock 15 109 2 16 := joinBlocks grp374 b6000
  have b6002 : edgeBlock 15 109 2 20 := by decide +kernel
  have b6003 : edgeBlock 15 109 3 16 := joinBlocks b6001 b6002
  have b6004 : edgeBlock 15 109 2 24 := by decide +kernel
  have b6005 : edgeBlock 15 109 2 28 := by decide +kernel
  have b6006 : edgeBlock 15 109 3 24 := joinBlocks b6004 b6005
  have b6007 : edgeBlock 15 109 4 16 := joinBlocks b6003 b6006
  have b6008 : edgeBlock 15 109 5 0 := joinBlocks grp372.1 b6007
  have b6009 : edgeBlock 15 109 2 32 := by decide +kernel
  have b6010 : edgeBlock 15 109 2 36 := by decide +kernel
  have b6011 : edgeBlock 15 109 3 32 := joinBlocks b6009 b6010
  have b6012 : edgeBlock 15 109 3 40 := by decide +kernel
  have b6013 : edgeBlock 15 109 4 32 := joinBlocks b6011 b6012
  have b6014 : edgeBlock 15 109 4 48 := by decide +kernel
  have b6015 : edgeBlock 15 109 5 32 := joinBlocks b6013 b6014
  exact ⟨b6008, b6015⟩

set_option maxHeartbeats 0 in
private theorem grp376 : edgeBlock 15 109 11 0 ∧ edgeBlock 15 109 11 2048 := by
  have b6016 : edgeBlock 15 109 6 0 := joinBlocks grp375.1 grp375.2
  have b6017 : edgeBlock 15 109 4 64 := by decide +kernel
  have b6018 : edgeBlock 15 109 4 80 := by decide +kernel
  have b6019 : edgeBlock 15 109 5 64 := joinBlocks b6017 b6018
  have b6020 : edgeBlock 15 109 5 96 := by decide +kernel
  have b6021 : edgeBlock 15 109 6 64 := joinBlocks b6019 b6020
  have b6022 : edgeBlock 15 109 7 0 := joinBlocks b6016 b6021
  have b6023 : edgeBlock 15 109 7 128 := by decide +kernel
  have b6024 : edgeBlock 15 109 8 0 := joinBlocks b6022 b6023
  have b6025 : edgeBlock 15 109 8 256 := by decide +kernel
  have b6026 : edgeBlock 15 109 9 0 := joinBlocks b6024 b6025
  have b6027 : edgeBlock 15 109 9 512 := by decide +kernel
  have b6028 : edgeBlock 15 109 10 0 := joinBlocks b6026 b6027
  have b6029 : edgeBlock 15 109 10 1024 := by decide +kernel
  have b6030 : edgeBlock 15 109 11 0 := joinBlocks b6028 b6029
  have b6031 : edgeBlock 15 109 11 2048 := by decide +kernel
  exact ⟨b6030, b6031⟩

set_option maxHeartbeats 0 in
private theorem grp377 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ seedBlock 1 56 ∧ seedBlock 0 58 ∧ edgeBlock 15 137 1 0 := by
  have b6032 : edgeBlock 15 109 12 0 := joinBlocks grp376.1 grp376.2
  have b6033 : edgeBlock 15 109 12 4096 := by decide +kernel
  have b6034 : edgeBlock 15 109 13 0 := joinBlocks b6032 b6033
  have b6035 : edgeBlock 15 109 13 8192 := by decide +kernel
  have b6036 : edgeBlock 15 109 14 0 := joinBlocks b6034 b6035
  have b6037 : passed 16 109 := fromEdges (by decide +kernel) b6036
  have b6038 : seedBlock 0 45 := seedFromChild b6037
  have b6039 : seedBlock 1 44 := joinBlocks grp365.2.1 b6038
  have b6040 : seedBlock 1 46 := by decide +kernel
  have b6041 : seedBlock 2 44 := joinBlocks b6039 b6040
  have b6042 : seedBlock 3 40 := joinBlocks grp365.1 b6041
  have b6043 : seedBlock 4 32 := joinBlocks grp340.1 b6042
  have b6044 : seedBlock 3 48 := by decide +kernel
  have b6045 : seedBlock 1 56 := by decide +kernel
  have b6046 : seedBlock 0 58 := by decide +kernel
  have b6047 : edgeBlock 15 137 1 0 := by decide +kernel
  exact ⟨b6043, b6044, b6045, b6046, b6047⟩

set_option maxHeartbeats 0 in
private theorem grp378 : edgeBlock 15 137 0 2 ∧ edgeBlock 14 1597 11 0 := by
  have b6048 : edgeBlock 15 137 0 2 := by decide +kernel
  have b6049 : edgeBlock 14 1597 4 0 := by decide +kernel
  have b6050 : edgeBlock 14 1597 4 16 := by decide +kernel
  have b6051 : edgeBlock 14 1597 5 0 := joinBlocks b6049 b6050
  have b6052 : edgeBlock 14 1597 5 32 := by decide +kernel
  have b6053 : edgeBlock 14 1597 6 0 := joinBlocks b6051 b6052
  have b6054 : edgeBlock 14 1597 6 64 := by decide +kernel
  have b6055 : edgeBlock 14 1597 7 0 := joinBlocks b6053 b6054
  have b6056 : edgeBlock 14 1597 7 128 := by decide +kernel
  have b6057 : edgeBlock 14 1597 8 0 := joinBlocks b6055 b6056
  have b6058 : edgeBlock 14 1597 8 256 := by decide +kernel
  have b6059 : edgeBlock 14 1597 9 0 := joinBlocks b6057 b6058
  have b6060 : edgeBlock 14 1597 9 512 := by decide +kernel
  have b6061 : edgeBlock 14 1597 10 0 := joinBlocks b6059 b6060
  have b6062 : edgeBlock 14 1597 10 1024 := by decide +kernel
  have b6063 : edgeBlock 14 1597 11 0 := joinBlocks b6061 b6062
  exact ⟨b6048, b6063⟩

set_option maxHeartbeats 0 in
private theorem grp379 : edgeBlock 15 137 3 0 ∧ edgeBlock 15 137 2 8 ∧ edgeBlock 14 2591 5 0 := by
  have b6064 : edgeBlock 14 1597 11 2048 := by decide +kernel
  have b6065 : edgeBlock 14 1597 12 0 := joinBlocks grp378.2 b6064
  have b6066 : passed 15 1597 := fromEdges (by decide +kernel) b6065
  have b6067 : edgeBlock 15 137 0 3 := fromChild (p := 1597) (by decide +kernel) b6066
  have b6068 : edgeBlock 15 137 1 2 := joinBlocks grp378.1 b6067
  have b6069 : edgeBlock 15 137 2 0 := joinBlocks grp377.2.2.2.2 b6068
  have b6070 : edgeBlock 15 137 2 4 := by decide +kernel
  have b6071 : edgeBlock 15 137 3 0 := joinBlocks b6069 b6070
  have b6072 : edgeBlock 15 137 2 8 := by decide +kernel
  have b6073 : edgeBlock 14 2591 2 0 := by decide +kernel
  have b6074 : edgeBlock 14 2591 2 4 := by decide +kernel
  have b6075 : edgeBlock 14 2591 3 0 := joinBlocks b6073 b6074
  have b6076 : edgeBlock 14 2591 3 8 := by decide +kernel
  have b6077 : edgeBlock 14 2591 4 0 := joinBlocks b6075 b6076
  have b6078 : edgeBlock 14 2591 4 16 := by decide +kernel
  have b6079 : edgeBlock 14 2591 5 0 := joinBlocks b6077 b6078
  exact ⟨b6071, b6072, b6079⟩

set_option maxHeartbeats 0 in
private theorem grp380 : edgeBlock 15 137 1 12 := by
  have b6080 : edgeBlock 14 2591 5 32 := by decide +kernel
  have b6081 : edgeBlock 14 2591 6 0 := joinBlocks grp379.2.2 b6080
  have b6082 : edgeBlock 14 2591 6 64 := by decide +kernel
  have b6083 : edgeBlock 14 2591 7 0 := joinBlocks b6081 b6082
  have b6084 : edgeBlock 14 2591 7 128 := by decide +kernel
  have b6085 : edgeBlock 14 2591 8 0 := joinBlocks b6083 b6084
  have b6086 : edgeBlock 14 2591 8 256 := by decide +kernel
  have b6087 : edgeBlock 14 2591 9 0 := joinBlocks b6085 b6086
  have b6088 : edgeBlock 14 2591 9 512 := by decide +kernel
  have b6089 : edgeBlock 14 2591 10 0 := joinBlocks b6087 b6088
  have b6090 : edgeBlock 14 2591 10 1024 := by decide +kernel
  have b6091 : edgeBlock 14 2591 11 0 := joinBlocks b6089 b6090
  have b6092 : passed 15 2591 := fromEdges (by decide +kernel) b6091
  have b6093 : edgeBlock 15 137 0 12 := fromChild (p := 2591) (by decide +kernel) b6092
  have b6094 : edgeBlock 15 137 0 13 := by decide +kernel
  have b6095 : edgeBlock 15 137 1 12 := joinBlocks b6093 b6094
  exact b6095

set_option maxHeartbeats 0 in
private theorem grp381 : edgeBlock 15 137 5 0 ∧ edgeBlock 15 137 2 32 ∧ edgeBlock 15 137 2 36 := by
  have b6096 : edgeBlock 15 137 1 14 := by decide +kernel
  have b6097 : edgeBlock 15 137 2 12 := joinBlocks grp380 b6096
  have b6098 : edgeBlock 15 137 3 8 := joinBlocks grp379.2.1 b6097
  have b6099 : edgeBlock 15 137 4 0 := joinBlocks grp379.1 b6098
  have b6100 : edgeBlock 15 137 1 16 := by decide +kernel
  have b6101 : edgeBlock 15 137 0 18 := by decide +kernel
  have b6102 : edgeBlock 15 137 0 19 := by decide +kernel
  have b6103 : edgeBlock 15 137 1 18 := joinBlocks b6101 b6102
  have b6104 : edgeBlock 15 137 2 16 := joinBlocks b6100 b6103
  have b6105 : edgeBlock 15 137 2 20 := by decide +kernel
  have b6106 : edgeBlock 15 137 3 16 := joinBlocks b6104 b6105
  have b6107 : edgeBlock 15 137 3 24 := by decide +kernel
  have b6108 : edgeBlock 15 137 4 16 := joinBlocks b6106 b6107
  have b6109 : edgeBlock 15 137 5 0 := joinBlocks b6099 b6108
  have b6110 : edgeBlock 15 137 2 32 := by decide +kernel
  have b6111 : edgeBlock 15 137 2 36 := by decide +kernel
  exact ⟨b6109, b6110, b6111⟩

set_option maxHeartbeats 0 in
private theorem grp382 : edgeBlock 15 137 11 0 := by
  have b6112 : edgeBlock 15 137 3 32 := joinBlocks grp381.2.1 grp381.2.2
  have b6113 : edgeBlock 15 137 3 40 := by decide +kernel
  have b6114 : edgeBlock 15 137 4 32 := joinBlocks b6112 b6113
  have b6115 : edgeBlock 15 137 4 48 := by decide +kernel
  have b6116 : edgeBlock 15 137 5 32 := joinBlocks b6114 b6115
  have b6117 : edgeBlock 15 137 6 0 := joinBlocks grp381.1 b6116
  have b6118 : edgeBlock 15 137 6 64 := by decide +kernel
  have b6119 : edgeBlock 15 137 7 0 := joinBlocks b6117 b6118
  have b6120 : edgeBlock 15 137 7 128 := by decide +kernel
  have b6121 : edgeBlock 15 137 8 0 := joinBlocks b6119 b6120
  have b6122 : edgeBlock 15 137 8 256 := by decide +kernel
  have b6123 : edgeBlock 15 137 9 0 := joinBlocks b6121 b6122
  have b6124 : edgeBlock 15 137 9 512 := by decide +kernel
  have b6125 : edgeBlock 15 137 10 0 := joinBlocks b6123 b6124
  have b6126 : edgeBlock 15 137 10 1024 := by decide +kernel
  have b6127 : edgeBlock 15 137 11 0 := joinBlocks b6125 b6126
  exact b6127

set_option maxHeartbeats 0 in
private theorem grp383 : seedBlock 2 56 ∧ edgeBlock 15 139 0 0 ∧ edgeBlock 14 719 0 0 ∧ edgeBlock 12 23773 7 0 ∧ edgeBlock 12 23773 7 128 := by
  have b6128 : edgeBlock 15 137 11 2048 := by decide +kernel
  have b6129 : edgeBlock 15 137 12 0 := joinBlocks grp382 b6128
  have b6130 : edgeBlock 15 137 12 4096 := by decide +kernel
  have b6131 : edgeBlock 15 137 13 0 := joinBlocks b6129 b6130
  have b6132 : passed 16 137 := fromEdges (by decide +kernel) b6131
  have b6133 : seedBlock 0 59 := seedFromChild b6132
  have b6134 : seedBlock 1 58 := joinBlocks grp377.2.2.2.1 b6133
  have b6135 : seedBlock 2 56 := joinBlocks grp377.2.2.1 b6134
  have b6136 : edgeBlock 15 139 0 0 := by decide +kernel
  have b6137 : edgeBlock 14 719 0 0 := by decide +kernel
  have b6138 : edgeBlock 12 23773 5 0 := by decide +kernel
  have b6139 : edgeBlock 12 23773 5 32 := by decide +kernel
  have b6140 : edgeBlock 12 23773 6 0 := joinBlocks b6138 b6139
  have b6141 : edgeBlock 12 23773 6 64 := by decide +kernel
  have b6142 : edgeBlock 12 23773 7 0 := joinBlocks b6140 b6141
  have b6143 : edgeBlock 12 23773 7 128 := by decide +kernel
  exact ⟨b6135, b6136, b6137, b6142, b6143⟩

set_option maxHeartbeats 0 in
private theorem grp384 : edgeBlock 13 4793 1 0 ∧ edgeBlock 13 4793 0 2 ∧ edgeBlock 12 53171 4 0 ∧ edgeBlock 12 53171 4 16 := by
  have b6144 : edgeBlock 12 23773 8 0 := joinBlocks grp383.2.2.2.1 grp383.2.2.2.2
  have b6145 : edgeBlock 12 23773 8 256 := by decide +kernel
  have b6146 : edgeBlock 12 23773 9 0 := joinBlocks b6144 b6145
  have b6147 : edgeBlock 12 23773 9 512 := by decide +kernel
  have b6148 : edgeBlock 12 23773 10 0 := joinBlocks b6146 b6147
  have b6149 : edgeBlock 12 23773 10 1024 := by decide +kernel
  have b6150 : edgeBlock 12 23773 11 0 := joinBlocks b6148 b6149
  have b6151 : edgeBlock 12 23773 11 2048 := by decide +kernel
  have b6152 : edgeBlock 12 23773 12 0 := joinBlocks b6150 b6151
  have b6153 : passed 13 23773 := fromEdges (by decide +kernel) b6152
  have b6154 : edgeBlock 13 4793 0 0 := fromChild (p := 23773) (by decide +kernel) b6153
  have b6155 : edgeBlock 13 4793 0 1 := by decide +kernel
  have b6156 : edgeBlock 13 4793 1 0 := joinBlocks b6154 b6155
  have b6157 : edgeBlock 13 4793 0 2 := by decide +kernel
  have b6158 : edgeBlock 12 53171 4 0 := by decide +kernel
  have b6159 : edgeBlock 12 53171 4 16 := by decide +kernel
  exact ⟨b6156, b6157, b6158, b6159⟩

set_option maxHeartbeats 0 in
private theorem grp385 : edgeBlock 13 4793 1 2 := by
  have b6160 : edgeBlock 12 53171 5 0 := joinBlocks grp384.2.2.1 grp384.2.2.2
  have b6161 : edgeBlock 12 53171 5 32 := by decide +kernel
  have b6162 : edgeBlock 12 53171 6 0 := joinBlocks b6160 b6161
  have b6163 : edgeBlock 12 53171 6 64 := by decide +kernel
  have b6164 : edgeBlock 12 53171 7 0 := joinBlocks b6162 b6163
  have b6165 : edgeBlock 12 53171 7 128 := by decide +kernel
  have b6166 : edgeBlock 12 53171 8 0 := joinBlocks b6164 b6165
  have b6167 : edgeBlock 12 53171 8 256 := by decide +kernel
  have b6168 : edgeBlock 12 53171 9 0 := joinBlocks b6166 b6167
  have b6169 : edgeBlock 12 53171 9 512 := by decide +kernel
  have b6170 : edgeBlock 12 53171 10 0 := joinBlocks b6168 b6169
  have b6171 : edgeBlock 12 53171 10 1024 := by decide +kernel
  have b6172 : edgeBlock 12 53171 11 0 := joinBlocks b6170 b6171
  have b6173 : passed 13 53171 := fromEdges (by decide +kernel) b6172
  have b6174 : edgeBlock 13 4793 0 3 := fromChild (p := 53171) (by decide +kernel) b6173
  have b6175 : edgeBlock 13 4793 1 2 := joinBlocks grp384.2.1 b6174
  exact b6175

set_option maxHeartbeats 0 in
private theorem grp386 : edgeBlock 13 4793 9 0 ∧ edgeBlock 13 4793 9 512 := by
  have b6176 : edgeBlock 13 4793 2 0 := joinBlocks grp384.1 grp385
  have b6177 : edgeBlock 13 4793 2 4 := by decide +kernel
  have b6178 : edgeBlock 13 4793 3 0 := joinBlocks b6176 b6177
  have b6179 : edgeBlock 13 4793 3 8 := by decide +kernel
  have b6180 : edgeBlock 13 4793 4 0 := joinBlocks b6178 b6179
  have b6181 : edgeBlock 13 4793 4 16 := by decide +kernel
  have b6182 : edgeBlock 13 4793 5 0 := joinBlocks b6180 b6181
  have b6183 : edgeBlock 13 4793 5 32 := by decide +kernel
  have b6184 : edgeBlock 13 4793 6 0 := joinBlocks b6182 b6183
  have b6185 : edgeBlock 13 4793 6 64 := by decide +kernel
  have b6186 : edgeBlock 13 4793 7 0 := joinBlocks b6184 b6185
  have b6187 : edgeBlock 13 4793 7 128 := by decide +kernel
  have b6188 : edgeBlock 13 4793 8 0 := joinBlocks b6186 b6187
  have b6189 : edgeBlock 13 4793 8 256 := by decide +kernel
  have b6190 : edgeBlock 13 4793 9 0 := joinBlocks b6188 b6189
  have b6191 : edgeBlock 13 4793 9 512 := by decide +kernel
  exact ⟨b6190, b6191⟩

set_option maxHeartbeats 0 in
private theorem grp387 : edgeBlock 14 719 4 0 ∧ edgeBlock 14 719 3 16 ∧ edgeBlock 14 719 3 24 := by
  have b6192 : edgeBlock 13 4793 10 0 := joinBlocks grp386.1 grp386.2
  have b6193 : edgeBlock 13 4793 10 1024 := by decide +kernel
  have b6194 : edgeBlock 13 4793 11 0 := joinBlocks b6192 b6193
  have b6195 : edgeBlock 13 4793 11 2048 := by decide +kernel
  have b6196 : edgeBlock 13 4793 12 0 := joinBlocks b6194 b6195
  have b6197 : passed 14 4793 := fromEdges (by decide +kernel) b6196
  have b6198 : edgeBlock 14 719 0 1 := fromChild (p := 4793) (by decide +kernel) b6197
  have b6199 : edgeBlock 14 719 1 0 := joinBlocks grp383.2.2.1 b6198
  have b6200 : edgeBlock 14 719 1 2 := by decide +kernel
  have b6201 : edgeBlock 14 719 2 0 := joinBlocks b6199 b6200
  have b6202 : edgeBlock 14 719 2 4 := by decide +kernel
  have b6203 : edgeBlock 14 719 3 0 := joinBlocks b6201 b6202
  have b6204 : edgeBlock 14 719 3 8 := by decide +kernel
  have b6205 : edgeBlock 14 719 4 0 := joinBlocks b6203 b6204
  have b6206 : edgeBlock 14 719 3 16 := by decide +kernel
  have b6207 : edgeBlock 14 719 3 24 := by decide +kernel
  exact ⟨b6205, b6206, b6207⟩

set_option maxHeartbeats 0 in
private theorem grp388 : edgeBlock 14 719 12 0 := by
  have b6208 : edgeBlock 14 719 4 16 := joinBlocks grp387.2.1 grp387.2.2
  have b6209 : edgeBlock 14 719 5 0 := joinBlocks grp387.1 b6208
  have b6210 : edgeBlock 14 719 5 32 := by decide +kernel
  have b6211 : edgeBlock 14 719 6 0 := joinBlocks b6209 b6210
  have b6212 : edgeBlock 14 719 6 64 := by decide +kernel
  have b6213 : edgeBlock 14 719 7 0 := joinBlocks b6211 b6212
  have b6214 : edgeBlock 14 719 7 128 := by decide +kernel
  have b6215 : edgeBlock 14 719 8 0 := joinBlocks b6213 b6214
  have b6216 : edgeBlock 14 719 8 256 := by decide +kernel
  have b6217 : edgeBlock 14 719 9 0 := joinBlocks b6215 b6216
  have b6218 : edgeBlock 14 719 9 512 := by decide +kernel
  have b6219 : edgeBlock 14 719 10 0 := joinBlocks b6217 b6218
  have b6220 : edgeBlock 14 719 10 1024 := by decide +kernel
  have b6221 : edgeBlock 14 719 11 0 := joinBlocks b6219 b6220
  have b6222 : edgeBlock 14 719 11 2048 := by decide +kernel
  have b6223 : edgeBlock 14 719 12 0 := joinBlocks b6221 b6222
  exact b6223

set_option maxHeartbeats 0 in
private theorem grp389 : edgeBlock 15 139 1 0 ∧ edgeBlock 15 139 0 2 ∧ edgeBlock 14 1277 6 0 ∧ edgeBlock 14 1277 6 64 := by
  have b6224 : edgeBlock 14 719 12 4096 := by decide +kernel
  have b6225 : edgeBlock 14 719 13 0 := joinBlocks grp388 b6224
  have b6226 : passed 15 719 := fromEdges (by decide +kernel) b6225
  have b6227 : edgeBlock 15 139 0 1 := fromChild (p := 719) (by decide +kernel) b6226
  have b6228 : edgeBlock 15 139 1 0 := joinBlocks grp383.2.1 b6227
  have b6229 : edgeBlock 15 139 0 2 := by decide +kernel
  have b6230 : edgeBlock 14 1277 2 0 := by decide +kernel
  have b6231 : edgeBlock 14 1277 2 4 := by decide +kernel
  have b6232 : edgeBlock 14 1277 3 0 := joinBlocks b6230 b6231
  have b6233 : edgeBlock 14 1277 3 8 := by decide +kernel
  have b6234 : edgeBlock 14 1277 4 0 := joinBlocks b6232 b6233
  have b6235 : edgeBlock 14 1277 4 16 := by decide +kernel
  have b6236 : edgeBlock 14 1277 5 0 := joinBlocks b6234 b6235
  have b6237 : edgeBlock 14 1277 5 32 := by decide +kernel
  have b6238 : edgeBlock 14 1277 6 0 := joinBlocks b6236 b6237
  have b6239 : edgeBlock 14 1277 6 64 := by decide +kernel
  exact ⟨b6228, b6229, b6238, b6239⟩

set_option maxHeartbeats 0 in
private theorem grp390 : edgeBlock 15 139 2 0 ∧ edgeBlock 15 139 1 4 := by
  have b6240 : edgeBlock 14 1277 7 0 := joinBlocks grp389.2.2.1 grp389.2.2.2
  have b6241 : edgeBlock 14 1277 7 128 := by decide +kernel
  have b6242 : edgeBlock 14 1277 8 0 := joinBlocks b6240 b6241
  have b6243 : edgeBlock 14 1277 8 256 := by decide +kernel
  have b6244 : edgeBlock 14 1277 9 0 := joinBlocks b6242 b6243
  have b6245 : edgeBlock 14 1277 9 512 := by decide +kernel
  have b6246 : edgeBlock 14 1277 10 0 := joinBlocks b6244 b6245
  have b6247 : edgeBlock 14 1277 10 1024 := by decide +kernel
  have b6248 : edgeBlock 14 1277 11 0 := joinBlocks b6246 b6247
  have b6249 : edgeBlock 14 1277 11 2048 := by decide +kernel
  have b6250 : edgeBlock 14 1277 12 0 := joinBlocks b6248 b6249
  have b6251 : passed 15 1277 := fromEdges (by decide +kernel) b6250
  have b6252 : edgeBlock 15 139 0 3 := fromChild (p := 1277) (by decide +kernel) b6251
  have b6253 : edgeBlock 15 139 1 2 := joinBlocks grp389.2.1 b6252
  have b6254 : edgeBlock 15 139 2 0 := joinBlocks grp389.1 b6253
  have b6255 : edgeBlock 15 139 1 4 := by decide +kernel
  exact ⟨b6254, b6255⟩

set_option maxHeartbeats 0 in
private theorem grp391 : edgeBlock 15 139 4 0 ∧ edgeBlock 15 139 3 16 ∧ edgeBlock 15 139 0 24 ∧ edgeBlock 14 6007 2 0 := by
  have b6256 : edgeBlock 15 139 0 6 := by decide +kernel
  have b6257 : edgeBlock 15 139 0 7 := fromChild (p := 2213) (by decide +kernel) grp226.1
  have b6258 : edgeBlock 15 139 1 6 := joinBlocks b6256 b6257
  have b6259 : edgeBlock 15 139 2 4 := joinBlocks grp390.2 b6258
  have b6260 : edgeBlock 15 139 3 0 := joinBlocks grp390.1 b6259
  have b6261 : edgeBlock 15 139 3 8 := by decide +kernel
  have b6262 : edgeBlock 15 139 4 0 := joinBlocks b6260 b6261
  have b6263 : edgeBlock 15 139 2 16 := by decide +kernel
  have b6264 : edgeBlock 15 139 2 20 := by decide +kernel
  have b6265 : edgeBlock 15 139 3 16 := joinBlocks b6263 b6264
  have b6266 : edgeBlock 15 139 0 24 := by decide +kernel
  have b6267 : edgeBlock 14 6007 0 0 := by decide +kernel
  have b6268 : edgeBlock 14 6007 0 1 := by decide +kernel
  have b6269 : edgeBlock 14 6007 1 0 := joinBlocks b6267 b6268
  have b6270 : edgeBlock 14 6007 1 2 := by decide +kernel
  have b6271 : edgeBlock 14 6007 2 0 := joinBlocks b6269 b6270
  exact ⟨b6262, b6265, b6266, b6271⟩

set_option maxHeartbeats 0 in
private theorem grp392 : edgeBlock 14 6007 10 0 := by
  have b6272 : edgeBlock 14 6007 2 4 := by decide +kernel
  have b6273 : edgeBlock 14 6007 3 0 := joinBlocks grp391.2.2.2 b6272
  have b6274 : edgeBlock 14 6007 3 8 := by decide +kernel
  have b6275 : edgeBlock 14 6007 4 0 := joinBlocks b6273 b6274
  have b6276 : edgeBlock 14 6007 4 16 := by decide +kernel
  have b6277 : edgeBlock 14 6007 5 0 := joinBlocks b6275 b6276
  have b6278 : edgeBlock 14 6007 5 32 := by decide +kernel
  have b6279 : edgeBlock 14 6007 6 0 := joinBlocks b6277 b6278
  have b6280 : edgeBlock 14 6007 6 64 := by decide +kernel
  have b6281 : edgeBlock 14 6007 7 0 := joinBlocks b6279 b6280
  have b6282 : edgeBlock 14 6007 7 128 := by decide +kernel
  have b6283 : edgeBlock 14 6007 8 0 := joinBlocks b6281 b6282
  have b6284 : edgeBlock 14 6007 8 256 := by decide +kernel
  have b6285 : edgeBlock 14 6007 9 0 := joinBlocks b6283 b6284
  have b6286 : edgeBlock 14 6007 9 512 := by decide +kernel
  have b6287 : edgeBlock 14 6007 10 0 := joinBlocks b6285 b6286
  exact b6287

set_option maxHeartbeats 0 in
private theorem grp393 : edgeBlock 15 139 7 0 ∧ edgeBlock 15 139 7 128 := by
  have b6288 : passed 15 6007 := fromEdges (by decide +kernel) grp392
  have b6289 : edgeBlock 15 139 0 25 := fromChild (p := 6007) (by decide +kernel) b6288
  have b6290 : edgeBlock 15 139 1 24 := joinBlocks grp391.2.2.1 b6289
  have b6291 : edgeBlock 15 139 1 26 := by decide +kernel
  have b6292 : edgeBlock 15 139 2 24 := joinBlocks b6290 b6291
  have b6293 : edgeBlock 15 139 2 28 := by decide +kernel
  have b6294 : edgeBlock 15 139 3 24 := joinBlocks b6292 b6293
  have b6295 : edgeBlock 15 139 4 16 := joinBlocks grp391.2.1 b6294
  have b6296 : edgeBlock 15 139 5 0 := joinBlocks grp391.1 b6295
  have b6297 : edgeBlock 15 139 4 32 := by decide +kernel
  have b6298 : edgeBlock 15 139 4 48 := by decide +kernel
  have b6299 : edgeBlock 15 139 5 32 := joinBlocks b6297 b6298
  have b6300 : edgeBlock 15 139 6 0 := joinBlocks b6296 b6299
  have b6301 : edgeBlock 15 139 6 64 := by decide +kernel
  have b6302 : edgeBlock 15 139 7 0 := joinBlocks b6300 b6301
  have b6303 : edgeBlock 15 139 7 128 := by decide +kernel
  exact ⟨b6302, b6303⟩

set_option maxHeartbeats 0 in
private theorem grp394 : seedBlock 1 60 ∧ seedBlock 1 62 := by
  have b6304 : edgeBlock 15 139 8 0 := joinBlocks grp393.1 grp393.2
  have b6305 : edgeBlock 15 139 8 256 := by decide +kernel
  have b6306 : edgeBlock 15 139 9 0 := joinBlocks b6304 b6305
  have b6307 : edgeBlock 15 139 9 512 := by decide +kernel
  have b6308 : edgeBlock 15 139 10 0 := joinBlocks b6306 b6307
  have b6309 : edgeBlock 15 139 10 1024 := by decide +kernel
  have b6310 : edgeBlock 15 139 11 0 := joinBlocks b6308 b6309
  have b6311 : edgeBlock 15 139 11 2048 := by decide +kernel
  have b6312 : edgeBlock 15 139 12 0 := joinBlocks b6310 b6311
  have b6313 : edgeBlock 15 139 12 4096 := by decide +kernel
  have b6314 : edgeBlock 15 139 13 0 := joinBlocks b6312 b6313
  have b6315 : passed 16 139 := fromEdges (by decide +kernel) b6314
  have b6316 : seedBlock 0 60 := seedFromChild b6315
  have b6317 : seedBlock 0 61 := by decide +kernel
  have b6318 : seedBlock 1 60 := joinBlocks b6316 b6317
  have b6319 : seedBlock 1 62 := by decide +kernel
  exact ⟨b6318, b6319⟩

set_option maxHeartbeats 0 in
private theorem grp395 : seedBlock 6 0 ∧ seedBlock 0 64 ∧ edgeBlock 15 149 0 0 ∧ edgeBlock 14 1601 8 0 := by
  have b6320 : seedBlock 2 60 := joinBlocks grp394.1 grp394.2
  have b6321 : seedBlock 3 56 := joinBlocks grp383.1 b6320
  have b6322 : seedBlock 4 48 := joinBlocks grp377.2.1 b6321
  have b6323 : seedBlock 5 32 := joinBlocks grp377.1 b6322
  have b6324 : seedBlock 6 0 := joinBlocks grp301.1 b6323
  have b6325 : seedBlock 0 64 := by decide +kernel
  have b6326 : edgeBlock 15 149 0 0 := by decide +kernel
  have b6327 : edgeBlock 14 1601 4 0 := by decide +kernel
  have b6328 : edgeBlock 14 1601 4 16 := by decide +kernel
  have b6329 : edgeBlock 14 1601 5 0 := joinBlocks b6327 b6328
  have b6330 : edgeBlock 14 1601 5 32 := by decide +kernel
  have b6331 : edgeBlock 14 1601 6 0 := joinBlocks b6329 b6330
  have b6332 : edgeBlock 14 1601 6 64 := by decide +kernel
  have b6333 : edgeBlock 14 1601 7 0 := joinBlocks b6331 b6332
  have b6334 : edgeBlock 14 1601 7 128 := by decide +kernel
  have b6335 : edgeBlock 14 1601 8 0 := joinBlocks b6333 b6334
  exact ⟨b6324, b6325, b6326, b6335⟩

set_option maxHeartbeats 0 in
private theorem grp396 : edgeBlock 15 149 2 0 ∧ edgeBlock 12 37057 6 0 := by
  have b6336 : edgeBlock 14 1601 8 256 := by decide +kernel
  have b6337 : edgeBlock 14 1601 9 0 := joinBlocks grp395.2.2.2 b6336
  have b6338 : edgeBlock 14 1601 9 512 := by decide +kernel
  have b6339 : edgeBlock 14 1601 10 0 := joinBlocks b6337 b6338
  have b6340 : edgeBlock 14 1601 10 1024 := by decide +kernel
  have b6341 : edgeBlock 14 1601 11 0 := joinBlocks b6339 b6340
  have b6342 : edgeBlock 14 1601 11 2048 := by decide +kernel
  have b6343 : edgeBlock 14 1601 12 0 := joinBlocks b6341 b6342
  have b6344 : passed 15 1601 := fromEdges (by decide +kernel) b6343
  have b6345 : edgeBlock 15 149 0 1 := fromChild (p := 1601) (by decide +kernel) b6344
  have b6346 : edgeBlock 15 149 1 0 := joinBlocks grp395.2.2.1 b6345
  have b6347 : edgeBlock 15 149 1 2 := by decide +kernel
  have b6348 : edgeBlock 15 149 2 0 := joinBlocks b6346 b6347
  have b6349 : edgeBlock 12 37057 5 0 := by decide +kernel
  have b6350 : edgeBlock 12 37057 5 32 := by decide +kernel
  have b6351 : edgeBlock 12 37057 6 0 := joinBlocks b6349 b6350
  exact ⟨b6348, b6351⟩

set_option maxHeartbeats 0 in
private theorem grp397 : edgeBlock 13 6709 2 0 := by
  have b6352 : edgeBlock 12 37057 6 64 := by decide +kernel
  have b6353 : edgeBlock 12 37057 7 0 := joinBlocks grp396.2 b6352
  have b6354 : edgeBlock 12 37057 7 128 := by decide +kernel
  have b6355 : edgeBlock 12 37057 8 0 := joinBlocks b6353 b6354
  have b6356 : edgeBlock 12 37057 8 256 := by decide +kernel
  have b6357 : edgeBlock 12 37057 9 0 := joinBlocks b6355 b6356
  have b6358 : edgeBlock 12 37057 9 512 := by decide +kernel
  have b6359 : edgeBlock 12 37057 10 0 := joinBlocks b6357 b6358
  have b6360 : edgeBlock 12 37057 10 1024 := by decide +kernel
  have b6361 : edgeBlock 12 37057 11 0 := joinBlocks b6359 b6360
  have b6362 : passed 13 37057 := fromEdges (by decide +kernel) b6361
  have b6363 : edgeBlock 13 6709 0 0 := fromChild (p := 37057) (by decide +kernel) b6362
  have b6364 : edgeBlock 13 6709 0 1 := by decide +kernel
  have b6365 : edgeBlock 13 6709 1 0 := joinBlocks b6363 b6364
  have b6366 : edgeBlock 13 6709 1 2 := by decide +kernel
  have b6367 : edgeBlock 13 6709 2 0 := joinBlocks b6365 b6366
  exact b6367

set_option maxHeartbeats 0 in
private theorem grp398 : edgeBlock 12 72277 4 0 ∧ edgeBlock 12 72277 4 16 := by
  have b6368 : edgeBlock 11 306701 8 0 := by decide +kernel
  have b6369 : edgeBlock 11 306701 8 256 := by decide +kernel
  have b6370 : edgeBlock 11 306701 9 0 := joinBlocks b6368 b6369
  have b6371 : edgeBlock 11 306701 9 512 := by decide +kernel
  have b6372 : edgeBlock 11 306701 10 0 := joinBlocks b6370 b6371
  have b6373 : passed 12 306701 := fromEdges (by decide +kernel) b6372
  have b6374 : edgeBlock 12 72277 0 0 := fromChild (p := 306701) (by decide +kernel) b6373
  have b6375 : edgeBlock 12 72277 0 1 := by decide +kernel
  have b6376 : edgeBlock 12 72277 1 0 := joinBlocks b6374 b6375
  have b6377 : edgeBlock 12 72277 1 2 := by decide +kernel
  have b6378 : edgeBlock 12 72277 2 0 := joinBlocks b6376 b6377
  have b6379 : edgeBlock 12 72277 2 4 := by decide +kernel
  have b6380 : edgeBlock 12 72277 3 0 := joinBlocks b6378 b6379
  have b6381 : edgeBlock 12 72277 3 8 := by decide +kernel
  have b6382 : edgeBlock 12 72277 4 0 := joinBlocks b6380 b6381
  have b6383 : edgeBlock 12 72277 4 16 := by decide +kernel
  exact ⟨b6382, b6383⟩

set_option maxHeartbeats 0 in
private theorem grp399 : edgeBlock 13 6709 1 4 ∧ edgeBlock 13 6709 1 6 := by
  have b6384 : edgeBlock 12 72277 5 0 := joinBlocks grp398.1 grp398.2
  have b6385 : edgeBlock 12 72277 5 32 := by decide +kernel
  have b6386 : edgeBlock 12 72277 6 0 := joinBlocks b6384 b6385
  have b6387 : edgeBlock 12 72277 6 64 := by decide +kernel
  have b6388 : edgeBlock 12 72277 7 0 := joinBlocks b6386 b6387
  have b6389 : edgeBlock 12 72277 7 128 := by decide +kernel
  have b6390 : edgeBlock 12 72277 8 0 := joinBlocks b6388 b6389
  have b6391 : edgeBlock 12 72277 8 256 := by decide +kernel
  have b6392 : edgeBlock 12 72277 9 0 := joinBlocks b6390 b6391
  have b6393 : edgeBlock 12 72277 9 512 := by decide +kernel
  have b6394 : edgeBlock 12 72277 10 0 := joinBlocks b6392 b6393
  have b6395 : passed 13 72277 := fromEdges (by decide +kernel) b6394
  have b6396 : edgeBlock 13 6709 0 4 := fromChild (p := 72277) (by decide +kernel) b6395
  have b6397 : edgeBlock 13 6709 0 5 := by decide +kernel
  have b6398 : edgeBlock 13 6709 1 4 := joinBlocks b6396 b6397
  have b6399 : edgeBlock 13 6709 1 6 := by decide +kernel
  exact ⟨b6398, b6399⟩

set_option maxHeartbeats 0 in
private theorem grp400 : edgeBlock 13 6709 10 0 := by
  have b6400 : edgeBlock 13 6709 2 4 := joinBlocks grp399.1 grp399.2
  have b6401 : edgeBlock 13 6709 3 0 := joinBlocks grp397 b6400
  have b6402 : edgeBlock 13 6709 3 8 := by decide +kernel
  have b6403 : edgeBlock 13 6709 4 0 := joinBlocks b6401 b6402
  have b6404 : edgeBlock 13 6709 4 16 := by decide +kernel
  have b6405 : edgeBlock 13 6709 5 0 := joinBlocks b6403 b6404
  have b6406 : edgeBlock 13 6709 5 32 := by decide +kernel
  have b6407 : edgeBlock 13 6709 6 0 := joinBlocks b6405 b6406
  have b6408 : edgeBlock 13 6709 6 64 := by decide +kernel
  have b6409 : edgeBlock 13 6709 7 0 := joinBlocks b6407 b6408
  have b6410 : edgeBlock 13 6709 7 128 := by decide +kernel
  have b6411 : edgeBlock 13 6709 8 0 := joinBlocks b6409 b6410
  have b6412 : edgeBlock 13 6709 8 256 := by decide +kernel
  have b6413 : edgeBlock 13 6709 9 0 := joinBlocks b6411 b6412
  have b6414 : edgeBlock 13 6709 9 512 := by decide +kernel
  have b6415 : edgeBlock 13 6709 10 0 := joinBlocks b6413 b6414
  exact b6415

set_option maxHeartbeats 0 in
private theorem grp401 : edgeBlock 14 1103 0 0 ∧ edgeBlock 13 4751 2 0 ∧ edgeBlock 12 49807 7 0 := by
  have b6416 : edgeBlock 13 6709 10 1024 := by decide +kernel
  have b6417 : edgeBlock 13 6709 11 0 := joinBlocks grp400 b6416
  have b6418 : edgeBlock 13 6709 11 2048 := by decide +kernel
  have b6419 : edgeBlock 13 6709 12 0 := joinBlocks b6417 b6418
  have b6420 : passed 14 6709 := fromEdges (by decide +kernel) b6419
  have b6421 : edgeBlock 14 1103 0 0 := fromChild (p := 6709) (by decide +kernel) b6420
  have b6422 : edgeBlock 13 4751 2 0 := by decide +kernel
  have b6423 : edgeBlock 12 49807 3 0 := by decide +kernel
  have b6424 : edgeBlock 12 49807 3 8 := by decide +kernel
  have b6425 : edgeBlock 12 49807 4 0 := joinBlocks b6423 b6424
  have b6426 : edgeBlock 12 49807 4 16 := by decide +kernel
  have b6427 : edgeBlock 12 49807 5 0 := joinBlocks b6425 b6426
  have b6428 : edgeBlock 12 49807 5 32 := by decide +kernel
  have b6429 : edgeBlock 12 49807 6 0 := joinBlocks b6427 b6428
  have b6430 : edgeBlock 12 49807 6 64 := by decide +kernel
  have b6431 : edgeBlock 12 49807 7 0 := joinBlocks b6429 b6430
  exact ⟨b6421, b6422, b6431⟩

set_option maxHeartbeats 0 in
private theorem grp402 : edgeBlock 13 4751 3 0 ∧ edgeBlock 13 4751 3 8 := by
  have b6432 : edgeBlock 12 49807 7 128 := by decide +kernel
  have b6433 : edgeBlock 12 49807 8 0 := joinBlocks grp401.2.2 b6432
  have b6434 : edgeBlock 12 49807 8 256 := by decide +kernel
  have b6435 : edgeBlock 12 49807 9 0 := joinBlocks b6433 b6434
  have b6436 : edgeBlock 12 49807 9 512 := by decide +kernel
  have b6437 : edgeBlock 12 49807 10 0 := joinBlocks b6435 b6436
  have b6438 : edgeBlock 12 49807 10 1024 := by decide +kernel
  have b6439 : edgeBlock 12 49807 11 0 := joinBlocks b6437 b6438
  have b6440 : passed 13 49807 := fromEdges (by decide +kernel) b6439
  have b6441 : edgeBlock 13 4751 0 4 := fromChild (p := 49807) (by decide +kernel) b6440
  have b6442 : edgeBlock 13 4751 0 5 := by decide +kernel
  have b6443 : edgeBlock 13 4751 1 4 := joinBlocks b6441 b6442
  have b6444 : edgeBlock 13 4751 1 6 := by decide +kernel
  have b6445 : edgeBlock 13 4751 2 4 := joinBlocks b6443 b6444
  have b6446 : edgeBlock 13 4751 3 0 := joinBlocks grp401.2.1 b6445
  have b6447 : edgeBlock 13 4751 3 8 := by decide +kernel
  exact ⟨b6446, b6447⟩

set_option maxHeartbeats 0 in
private theorem grp403 : edgeBlock 13 4751 11 0 ∧ edgeBlock 13 4751 11 2048 := by
  have b6448 : edgeBlock 13 4751 4 0 := joinBlocks grp402.1 grp402.2
  have b6449 : edgeBlock 13 4751 4 16 := by decide +kernel
  have b6450 : edgeBlock 13 4751 5 0 := joinBlocks b6448 b6449
  have b6451 : edgeBlock 13 4751 5 32 := by decide +kernel
  have b6452 : edgeBlock 13 4751 6 0 := joinBlocks b6450 b6451
  have b6453 : edgeBlock 13 4751 6 64 := by decide +kernel
  have b6454 : edgeBlock 13 4751 7 0 := joinBlocks b6452 b6453
  have b6455 : edgeBlock 13 4751 7 128 := by decide +kernel
  have b6456 : edgeBlock 13 4751 8 0 := joinBlocks b6454 b6455
  have b6457 : edgeBlock 13 4751 8 256 := by decide +kernel
  have b6458 : edgeBlock 13 4751 9 0 := joinBlocks b6456 b6457
  have b6459 : edgeBlock 13 4751 9 512 := by decide +kernel
  have b6460 : edgeBlock 13 4751 10 0 := joinBlocks b6458 b6459
  have b6461 : edgeBlock 13 4751 10 1024 := by decide +kernel
  have b6462 : edgeBlock 13 4751 11 0 := joinBlocks b6460 b6461
  have b6463 : edgeBlock 13 4751 11 2048 := by decide +kernel
  exact ⟨b6462, b6463⟩

set_option maxHeartbeats 0 in
private theorem grp404 : edgeBlock 14 1103 7 0 := by
  have b6464 : edgeBlock 13 4751 12 0 := joinBlocks grp403.1 grp403.2
  have b6465 : passed 14 4751 := fromEdges (by decide +kernel) b6464
  have b6466 : edgeBlock 14 1103 0 1 := fromChild (p := 4751) (by decide +kernel) b6465
  have b6467 : edgeBlock 14 1103 1 0 := joinBlocks grp401.1 b6466
  have b6468 : edgeBlock 14 1103 1 2 := by decide +kernel
  have b6469 : edgeBlock 14 1103 2 0 := joinBlocks b6467 b6468
  have b6470 : edgeBlock 14 1103 2 4 := by decide +kernel
  have b6471 : edgeBlock 14 1103 3 0 := joinBlocks b6469 b6470
  have b6472 : edgeBlock 14 1103 3 8 := by decide +kernel
  have b6473 : edgeBlock 14 1103 4 0 := joinBlocks b6471 b6472
  have b6474 : edgeBlock 14 1103 4 16 := by decide +kernel
  have b6475 : edgeBlock 14 1103 5 0 := joinBlocks b6473 b6474
  have b6476 : edgeBlock 14 1103 5 32 := by decide +kernel
  have b6477 : edgeBlock 14 1103 6 0 := joinBlocks b6475 b6476
  have b6478 : edgeBlock 14 1103 6 64 := by decide +kernel
  have b6479 : edgeBlock 14 1103 7 0 := joinBlocks b6477 b6478
  exact b6479

set_option maxHeartbeats 0 in
private theorem grp405 : edgeBlock 15 149 2 4 := by
  have b6480 : edgeBlock 14 1103 7 128 := by decide +kernel
  have b6481 : edgeBlock 14 1103 8 0 := joinBlocks grp404 b6480
  have b6482 : edgeBlock 14 1103 8 256 := by decide +kernel
  have b6483 : edgeBlock 14 1103 9 0 := joinBlocks b6481 b6482
  have b6484 : edgeBlock 14 1103 9 512 := by decide +kernel
  have b6485 : edgeBlock 14 1103 10 0 := joinBlocks b6483 b6484
  have b6486 : edgeBlock 14 1103 10 1024 := by decide +kernel
  have b6487 : edgeBlock 14 1103 11 0 := joinBlocks b6485 b6486
  have b6488 : edgeBlock 14 1103 11 2048 := by decide +kernel
  have b6489 : edgeBlock 14 1103 12 0 := joinBlocks b6487 b6488
  have b6490 : passed 15 1103 := fromEdges (by decide +kernel) b6489
  have b6491 : edgeBlock 15 149 0 4 := fromChild (p := 1103) (by decide +kernel) b6490
  have b6492 : edgeBlock 15 149 0 5 := by decide +kernel
  have b6493 : edgeBlock 15 149 1 4 := joinBlocks b6491 b6492
  have b6494 : edgeBlock 15 149 1 6 := by decide +kernel
  have b6495 : edgeBlock 15 149 2 4 := joinBlocks b6493 b6494
  exact b6495

set_option maxHeartbeats 0 in
private theorem grp406 : edgeBlock 15 149 9 0 ∧ edgeBlock 15 149 9 512 := by
  have b6496 : edgeBlock 15 149 3 0 := joinBlocks grp396.1 grp405
  have b6497 : edgeBlock 15 149 3 8 := by decide +kernel
  have b6498 : edgeBlock 15 149 4 0 := joinBlocks b6496 b6497
  have b6499 : edgeBlock 15 149 4 16 := by decide +kernel
  have b6500 : edgeBlock 15 149 5 0 := joinBlocks b6498 b6499
  have b6501 : edgeBlock 15 149 5 32 := by decide +kernel
  have b6502 : edgeBlock 15 149 6 0 := joinBlocks b6500 b6501
  have b6503 : edgeBlock 15 149 5 64 := by decide +kernel
  have b6504 : edgeBlock 15 149 5 96 := by decide +kernel
  have b6505 : edgeBlock 15 149 6 64 := joinBlocks b6503 b6504
  have b6506 : edgeBlock 15 149 7 0 := joinBlocks b6502 b6505
  have b6507 : edgeBlock 15 149 7 128 := by decide +kernel
  have b6508 : edgeBlock 15 149 8 0 := joinBlocks b6506 b6507
  have b6509 : edgeBlock 15 149 8 256 := by decide +kernel
  have b6510 : edgeBlock 15 149 9 0 := joinBlocks b6508 b6509
  have b6511 : edgeBlock 15 149 9 512 := by decide +kernel
  exact ⟨b6510, b6511⟩

set_option maxHeartbeats 0 in
private theorem grp407 : seedBlock 2 64 ∧ seedBlock 0 68 ∧ edgeBlock 14 547 1 0 ∧ edgeBlock 14 547 0 2 ∧ edgeBlock 11 79349 0 0 := by
  have b6512 : edgeBlock 15 149 10 0 := joinBlocks grp406.1 grp406.2
  have b6513 : edgeBlock 15 149 10 1024 := by decide +kernel
  have b6514 : edgeBlock 15 149 11 0 := joinBlocks b6512 b6513
  have b6515 : edgeBlock 15 149 11 2048 := by decide +kernel
  have b6516 : edgeBlock 15 149 12 0 := joinBlocks b6514 b6515
  have b6517 : edgeBlock 15 149 12 4096 := by decide +kernel
  have b6518 : edgeBlock 15 149 13 0 := joinBlocks b6516 b6517
  have b6519 : passed 16 149 := fromEdges (by decide +kernel) b6518
  have b6520 : seedBlock 0 65 := seedFromChild b6519
  have b6521 : seedBlock 1 64 := joinBlocks grp395.2.1 b6520
  have b6522 : seedBlock 1 66 := by decide +kernel
  have b6523 : seedBlock 2 64 := joinBlocks b6521 b6522
  have b6524 : seedBlock 0 68 := by decide +kernel
  have b6525 : edgeBlock 14 547 1 0 := by decide +kernel
  have b6526 : edgeBlock 14 547 0 2 := by decide +kernel
  have b6527 : edgeBlock 11 79349 0 0 := by decide +kernel
  exact ⟨b6523, b6524, b6525, b6526, b6527⟩

set_option maxHeartbeats 0 in
private theorem grp408 : edgeBlock 11 79349 6 0 := by
  have b6528 : edgeBlock 10 842209 10 0 := by decide +kernel
  have b6529 : edgeBlock 10 842209 10 1024 := by decide +kernel
  have b6530 : edgeBlock 10 842209 11 0 := joinBlocks b6528 b6529
  have b6531 : passed 11 842209 := fromEdges (by decide +kernel) b6530
  have b6532 : edgeBlock 11 79349 0 1 := fromChild (p := 842209) (by decide +kernel) b6531
  have b6533 : edgeBlock 11 79349 1 0 := joinBlocks grp407.2.2.2.2 b6532
  have b6534 : edgeBlock 11 79349 1 2 := by decide +kernel
  have b6535 : edgeBlock 11 79349 2 0 := joinBlocks b6533 b6534
  have b6536 : edgeBlock 11 79349 2 4 := by decide +kernel
  have b6537 : edgeBlock 11 79349 3 0 := joinBlocks b6535 b6536
  have b6538 : edgeBlock 11 79349 3 8 := by decide +kernel
  have b6539 : edgeBlock 11 79349 4 0 := joinBlocks b6537 b6538
  have b6540 : edgeBlock 11 79349 4 16 := by decide +kernel
  have b6541 : edgeBlock 11 79349 5 0 := joinBlocks b6539 b6540
  have b6542 : edgeBlock 11 79349 5 32 := by decide +kernel
  have b6543 : edgeBlock 11 79349 6 0 := joinBlocks b6541 b6542
  exact b6543

set_option maxHeartbeats 0 in
private theorem grp409 : edgeBlock 12 17989 1 0 := by
  have b6544 : edgeBlock 11 79349 6 64 := by decide +kernel
  have b6545 : edgeBlock 11 79349 7 0 := joinBlocks grp408 b6544
  have b6546 : edgeBlock 11 79349 7 128 := by decide +kernel
  have b6547 : edgeBlock 11 79349 8 0 := joinBlocks b6545 b6546
  have b6548 : edgeBlock 11 79349 8 256 := by decide +kernel
  have b6549 : edgeBlock 11 79349 9 0 := joinBlocks b6547 b6548
  have b6550 : edgeBlock 11 79349 9 512 := by decide +kernel
  have b6551 : edgeBlock 11 79349 10 0 := joinBlocks b6549 b6550
  have b6552 : edgeBlock 11 79349 10 1024 := by decide +kernel
  have b6553 : edgeBlock 11 79349 11 0 := joinBlocks b6551 b6552
  have b6554 : edgeBlock 11 79349 11 2048 := by decide +kernel
  have b6555 : edgeBlock 11 79349 12 0 := joinBlocks b6553 b6554
  have b6556 : passed 12 79349 := fromEdges (by decide +kernel) b6555
  have b6557 : edgeBlock 12 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b6556
  have b6558 : edgeBlock 12 17989 0 1 := by decide +kernel
  have b6559 : edgeBlock 12 17989 1 0 := joinBlocks b6557 b6558
  exact b6559

set_option maxHeartbeats 0 in
private theorem grp410 : edgeBlock 12 17989 4 0 := by
  have b6560 : edgeBlock 12 17989 1 2 := by decide +kernel
  have b6561 : edgeBlock 12 17989 2 0 := joinBlocks grp409 b6560
  have b6562 : edgeBlock 11 132647 9 0 := by decide +kernel
  have b6563 : edgeBlock 11 132647 9 512 := by decide +kernel
  have b6564 : edgeBlock 11 132647 10 0 := joinBlocks b6562 b6563
  have b6565 : edgeBlock 11 132647 10 1024 := by decide +kernel
  have b6566 : edgeBlock 11 132647 11 0 := joinBlocks b6564 b6565
  have b6567 : passed 12 132647 := fromEdges (by decide +kernel) b6566
  have b6568 : edgeBlock 12 17989 0 4 := fromChild (p := 132647) (by decide +kernel) b6567
  have b6569 : edgeBlock 12 17989 0 5 := by decide +kernel
  have b6570 : edgeBlock 12 17989 1 4 := joinBlocks b6568 b6569
  have b6571 : edgeBlock 12 17989 1 6 := by decide +kernel
  have b6572 : edgeBlock 12 17989 2 4 := joinBlocks b6570 b6571
  have b6573 : edgeBlock 12 17989 3 0 := joinBlocks b6561 b6572
  have b6574 : edgeBlock 12 17989 3 8 := by decide +kernel
  have b6575 : edgeBlock 12 17989 4 0 := joinBlocks b6573 b6574
  exact b6575

set_option maxHeartbeats 0 in
private theorem grp411 : edgeBlock 12 17989 12 0 := by
  have b6576 : edgeBlock 12 17989 4 16 := by decide +kernel
  have b6577 : edgeBlock 12 17989 5 0 := joinBlocks grp410 b6576
  have b6578 : edgeBlock 12 17989 5 32 := by decide +kernel
  have b6579 : edgeBlock 12 17989 6 0 := joinBlocks b6577 b6578
  have b6580 : edgeBlock 12 17989 6 64 := by decide +kernel
  have b6581 : edgeBlock 12 17989 7 0 := joinBlocks b6579 b6580
  have b6582 : edgeBlock 12 17989 7 128 := by decide +kernel
  have b6583 : edgeBlock 12 17989 8 0 := joinBlocks b6581 b6582
  have b6584 : edgeBlock 12 17989 8 256 := by decide +kernel
  have b6585 : edgeBlock 12 17989 9 0 := joinBlocks b6583 b6584
  have b6586 : edgeBlock 12 17989 9 512 := by decide +kernel
  have b6587 : edgeBlock 12 17989 10 0 := joinBlocks b6585 b6586
  have b6588 : edgeBlock 12 17989 10 1024 := by decide +kernel
  have b6589 : edgeBlock 12 17989 11 0 := joinBlocks b6587 b6588
  have b6590 : edgeBlock 12 17989 11 2048 := by decide +kernel
  have b6591 : edgeBlock 12 17989 12 0 := joinBlocks b6589 b6590
  exact b6591

set_option maxHeartbeats 0 in
private theorem grp412 : edgeBlock 13 4157 3 0 ∧ edgeBlock 13 4157 1 8 ∧ edgeBlock 12 89939 8 0 := by
  have b6592 : passed 13 17989 := fromEdges (by decide +kernel) grp411
  have b6593 : edgeBlock 13 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b6592
  have b6594 : edgeBlock 13 4157 0 1 := by decide +kernel
  have b6595 : edgeBlock 13 4157 1 0 := joinBlocks b6593 b6594
  have b6596 : edgeBlock 13 4157 1 2 := by decide +kernel
  have b6597 : edgeBlock 13 4157 2 0 := joinBlocks b6595 b6596
  have b6598 : edgeBlock 13 4157 2 4 := by decide +kernel
  have b6599 : edgeBlock 13 4157 3 0 := joinBlocks b6597 b6598
  have b6600 : edgeBlock 13 4157 1 8 := by decide +kernel
  have b6601 : edgeBlock 12 89939 5 0 := by decide +kernel
  have b6602 : edgeBlock 12 89939 5 32 := by decide +kernel
  have b6603 : edgeBlock 12 89939 6 0 := joinBlocks b6601 b6602
  have b6604 : edgeBlock 12 89939 6 64 := by decide +kernel
  have b6605 : edgeBlock 12 89939 7 0 := joinBlocks b6603 b6604
  have b6606 : edgeBlock 12 89939 7 128 := by decide +kernel
  have b6607 : edgeBlock 12 89939 8 0 := joinBlocks b6605 b6606
  exact ⟨b6599, b6600, b6607⟩

set_option maxHeartbeats 0 in
private theorem grp413 : edgeBlock 13 4157 6 0 := by
  have b6608 : edgeBlock 12 89939 8 256 := by decide +kernel
  have b6609 : edgeBlock 12 89939 9 0 := joinBlocks grp412.2.2 b6608
  have b6610 : edgeBlock 12 89939 9 512 := by decide +kernel
  have b6611 : edgeBlock 12 89939 10 0 := joinBlocks b6609 b6610
  have b6612 : passed 13 89939 := fromEdges (by decide +kernel) b6611
  have b6613 : edgeBlock 13 4157 0 10 := fromChild (p := 89939) (by decide +kernel) b6612
  have b6614 : edgeBlock 13 4157 0 11 := by decide +kernel
  have b6615 : edgeBlock 13 4157 1 10 := joinBlocks b6613 b6614
  have b6616 : edgeBlock 13 4157 2 8 := joinBlocks grp412.2.1 b6615
  have b6617 : edgeBlock 13 4157 2 12 := by decide +kernel
  have b6618 : edgeBlock 13 4157 3 8 := joinBlocks b6616 b6617
  have b6619 : edgeBlock 13 4157 4 0 := joinBlocks grp412.1 b6618
  have b6620 : edgeBlock 13 4157 4 16 := by decide +kernel
  have b6621 : edgeBlock 13 4157 5 0 := joinBlocks b6619 b6620
  have b6622 : edgeBlock 13 4157 5 32 := by decide +kernel
  have b6623 : edgeBlock 13 4157 6 0 := joinBlocks b6621 b6622
  exact b6623

set_option maxHeartbeats 0 in
private theorem grp414 : edgeBlock 14 547 2 0 := by
  have b6624 : edgeBlock 13 4157 6 64 := by decide +kernel
  have b6625 : edgeBlock 13 4157 7 0 := joinBlocks grp413 b6624
  have b6626 : edgeBlock 13 4157 7 128 := by decide +kernel
  have b6627 : edgeBlock 13 4157 8 0 := joinBlocks b6625 b6626
  have b6628 : edgeBlock 13 4157 8 256 := by decide +kernel
  have b6629 : edgeBlock 13 4157 9 0 := joinBlocks b6627 b6628
  have b6630 : edgeBlock 13 4157 9 512 := by decide +kernel
  have b6631 : edgeBlock 13 4157 10 0 := joinBlocks b6629 b6630
  have b6632 : edgeBlock 13 4157 10 1024 := by decide +kernel
  have b6633 : edgeBlock 13 4157 11 0 := joinBlocks b6631 b6632
  have b6634 : edgeBlock 13 4157 11 2048 := by decide +kernel
  have b6635 : edgeBlock 13 4157 12 0 := joinBlocks b6633 b6634
  have b6636 : passed 14 4157 := fromEdges (by decide +kernel) b6635
  have b6637 : edgeBlock 14 547 0 3 := fromChild (p := 4157) (by decide +kernel) b6636
  have b6638 : edgeBlock 14 547 1 2 := joinBlocks grp407.2.2.2.1 b6637
  have b6639 : edgeBlock 14 547 2 0 := joinBlocks grp407.2.2.1 b6638
  exact b6639

set_option maxHeartbeats 0 in
private theorem grp415 : edgeBlock 14 547 4 0 ∧ edgeBlock 14 547 1 16 ∧ edgeBlock 14 547 0 18 := by
  have b6640 : edgeBlock 14 547 2 4 := by decide +kernel
  have b6641 : edgeBlock 14 547 3 0 := joinBlocks grp414 b6640
  have b6642 : edgeBlock 14 547 0 8 := by decide +kernel
  have b6643 : edgeBlock 13 10531 10 0 := by decide +kernel
  have b6644 : edgeBlock 13 10531 10 1024 := by decide +kernel
  have b6645 : edgeBlock 13 10531 11 0 := joinBlocks b6643 b6644
  have b6646 : passed 14 10531 := fromEdges (by decide +kernel) b6645
  have b6647 : edgeBlock 14 547 0 9 := fromChild (p := 10531) (by decide +kernel) b6646
  have b6648 : edgeBlock 14 547 1 8 := joinBlocks b6642 b6647
  have b6649 : edgeBlock 14 547 1 10 := by decide +kernel
  have b6650 : edgeBlock 14 547 2 8 := joinBlocks b6648 b6649
  have b6651 : edgeBlock 14 547 2 12 := by decide +kernel
  have b6652 : edgeBlock 14 547 3 8 := joinBlocks b6650 b6651
  have b6653 : edgeBlock 14 547 4 0 := joinBlocks b6641 b6652
  have b6654 : edgeBlock 14 547 1 16 := by decide +kernel
  have b6655 : edgeBlock 14 547 0 18 := by decide +kernel
  exact ⟨b6653, b6654, b6655⟩

set_option maxHeartbeats 0 in
private theorem grp416 : edgeBlock 14 547 3 16 ∧ edgeBlock 14 547 3 24 := by
  have b6656 : edgeBlock 13 17389 6 0 := by decide +kernel
  have b6657 : edgeBlock 13 17389 6 64 := by decide +kernel
  have b6658 : edgeBlock 13 17389 7 0 := joinBlocks b6656 b6657
  have b6659 : edgeBlock 13 17389 7 128 := by decide +kernel
  have b6660 : edgeBlock 13 17389 8 0 := joinBlocks b6658 b6659
  have b6661 : edgeBlock 13 17389 8 256 := by decide +kernel
  have b6662 : edgeBlock 13 17389 9 0 := joinBlocks b6660 b6661
  have b6663 : edgeBlock 13 17389 9 512 := by decide +kernel
  have b6664 : edgeBlock 13 17389 10 0 := joinBlocks b6662 b6663
  have b6665 : passed 14 17389 := fromEdges (by decide +kernel) b6664
  have b6666 : edgeBlock 14 547 0 19 := fromChild (p := 17389) (by decide +kernel) b6665
  have b6667 : edgeBlock 14 547 1 18 := joinBlocks grp415.2.2 b6666
  have b6668 : edgeBlock 14 547 2 16 := joinBlocks grp415.2.1 b6667
  have b6669 : edgeBlock 14 547 2 20 := by decide +kernel
  have b6670 : edgeBlock 14 547 3 16 := joinBlocks b6668 b6669
  have b6671 : edgeBlock 14 547 3 24 := by decide +kernel
  exact ⟨b6670, b6671⟩

set_option maxHeartbeats 0 in
private theorem grp417 : edgeBlock 14 547 12 0 := by
  have b6672 : edgeBlock 14 547 4 16 := joinBlocks grp416.1 grp416.2
  have b6673 : edgeBlock 14 547 5 0 := joinBlocks grp415.1 b6672
  have b6674 : edgeBlock 14 547 5 32 := by decide +kernel
  have b6675 : edgeBlock 14 547 6 0 := joinBlocks b6673 b6674
  have b6676 : edgeBlock 14 547 6 64 := by decide +kernel
  have b6677 : edgeBlock 14 547 7 0 := joinBlocks b6675 b6676
  have b6678 : edgeBlock 14 547 7 128 := by decide +kernel
  have b6679 : edgeBlock 14 547 8 0 := joinBlocks b6677 b6678
  have b6680 : edgeBlock 14 547 8 256 := by decide +kernel
  have b6681 : edgeBlock 14 547 9 0 := joinBlocks b6679 b6680
  have b6682 : edgeBlock 14 547 9 512 := by decide +kernel
  have b6683 : edgeBlock 14 547 10 0 := joinBlocks b6681 b6682
  have b6684 : edgeBlock 14 547 10 1024 := by decide +kernel
  have b6685 : edgeBlock 14 547 11 0 := joinBlocks b6683 b6684
  have b6686 : edgeBlock 14 547 11 2048 := by decide +kernel
  have b6687 : edgeBlock 14 547 12 0 := joinBlocks b6685 b6686
  exact b6687

set_option maxHeartbeats 0 in
private theorem grp418 : edgeBlock 15 157 1 0 ∧ edgeBlock 15 157 0 2 ∧ edgeBlock 13 14969 7 0 := by
  have b6688 : edgeBlock 14 547 12 4096 := by decide +kernel
  have b6689 : edgeBlock 14 547 13 0 := joinBlocks grp417 b6688
  have b6690 : passed 15 547 := fromEdges (by decide +kernel) b6689
  have b6691 : edgeBlock 15 157 0 0 := fromChild (p := 547) (by decide +kernel) b6690
  have b6692 : edgeBlock 15 157 0 1 := by decide +kernel
  have b6693 : edgeBlock 15 157 1 0 := joinBlocks b6691 b6692
  have b6694 : edgeBlock 15 157 0 2 := by decide +kernel
  have b6695 : edgeBlock 13 14969 3 0 := by decide +kernel
  have b6696 : edgeBlock 13 14969 3 8 := by decide +kernel
  have b6697 : edgeBlock 13 14969 4 0 := joinBlocks b6695 b6696
  have b6698 : edgeBlock 13 14969 4 16 := by decide +kernel
  have b6699 : edgeBlock 13 14969 5 0 := joinBlocks b6697 b6698
  have b6700 : edgeBlock 13 14969 5 32 := by decide +kernel
  have b6701 : edgeBlock 13 14969 6 0 := joinBlocks b6699 b6700
  have b6702 : edgeBlock 13 14969 6 64 := by decide +kernel
  have b6703 : edgeBlock 13 14969 7 0 := joinBlocks b6701 b6702
  exact ⟨b6693, b6694, b6703⟩

set_option maxHeartbeats 0 in
private theorem grp419 : edgeBlock 14 2027 3 0 := by
  have b6704 : edgeBlock 13 14969 7 128 := by decide +kernel
  have b6705 : edgeBlock 13 14969 8 0 := joinBlocks grp418.2.2 b6704
  have b6706 : edgeBlock 13 14969 8 256 := by decide +kernel
  have b6707 : edgeBlock 13 14969 9 0 := joinBlocks b6705 b6706
  have b6708 : edgeBlock 13 14969 9 512 := by decide +kernel
  have b6709 : edgeBlock 13 14969 10 0 := joinBlocks b6707 b6708
  have b6710 : edgeBlock 13 14969 10 1024 := by decide +kernel
  have b6711 : edgeBlock 13 14969 11 0 := joinBlocks b6709 b6710
  have b6712 : passed 14 14969 := fromEdges (by decide +kernel) b6711
  have b6713 : edgeBlock 14 2027 0 0 := fromChild (p := 14969) (by decide +kernel) b6712
  have b6714 : edgeBlock 14 2027 0 1 := by decide +kernel
  have b6715 : edgeBlock 14 2027 1 0 := joinBlocks b6713 b6714
  have b6716 : edgeBlock 14 2027 1 2 := by decide +kernel
  have b6717 : edgeBlock 14 2027 2 0 := joinBlocks b6715 b6716
  have b6718 : edgeBlock 14 2027 2 4 := by decide +kernel
  have b6719 : edgeBlock 14 2027 3 0 := joinBlocks b6717 b6718
  exact b6719

set_option maxHeartbeats 0 in
private theorem grp420 : edgeBlock 14 2027 11 0 := by
  have b6720 : edgeBlock 14 2027 3 8 := by decide +kernel
  have b6721 : edgeBlock 14 2027 4 0 := joinBlocks grp419 b6720
  have b6722 : edgeBlock 14 2027 4 16 := by decide +kernel
  have b6723 : edgeBlock 14 2027 5 0 := joinBlocks b6721 b6722
  have b6724 : edgeBlock 14 2027 5 32 := by decide +kernel
  have b6725 : edgeBlock 14 2027 6 0 := joinBlocks b6723 b6724
  have b6726 : edgeBlock 14 2027 6 64 := by decide +kernel
  have b6727 : edgeBlock 14 2027 7 0 := joinBlocks b6725 b6726
  have b6728 : edgeBlock 14 2027 7 128 := by decide +kernel
  have b6729 : edgeBlock 14 2027 8 0 := joinBlocks b6727 b6728
  have b6730 : edgeBlock 14 2027 8 256 := by decide +kernel
  have b6731 : edgeBlock 14 2027 9 0 := joinBlocks b6729 b6730
  have b6732 : edgeBlock 14 2027 9 512 := by decide +kernel
  have b6733 : edgeBlock 14 2027 10 0 := joinBlocks b6731 b6732
  have b6734 : edgeBlock 14 2027 10 1024 := by decide +kernel
  have b6735 : edgeBlock 14 2027 11 0 := joinBlocks b6733 b6734
  exact b6735

set_option maxHeartbeats 0 in
private theorem grp421 : edgeBlock 15 157 2 0 ∧ edgeBlock 14 1279 6 0 ∧ edgeBlock 14 1279 6 64 := by
  have b6736 : edgeBlock 14 2027 11 2048 := by decide +kernel
  have b6737 : edgeBlock 14 2027 12 0 := joinBlocks grp420 b6736
  have b6738 : passed 15 2027 := fromEdges (by decide +kernel) b6737
  have b6739 : edgeBlock 15 157 0 3 := fromChild (p := 2027) (by decide +kernel) b6738
  have b6740 : edgeBlock 15 157 1 2 := joinBlocks grp418.2.1 b6739
  have b6741 : edgeBlock 15 157 2 0 := joinBlocks grp418.1 b6740
  have b6742 : edgeBlock 14 1279 2 0 := by decide +kernel
  have b6743 : edgeBlock 14 1279 2 4 := by decide +kernel
  have b6744 : edgeBlock 14 1279 3 0 := joinBlocks b6742 b6743
  have b6745 : edgeBlock 14 1279 3 8 := by decide +kernel
  have b6746 : edgeBlock 14 1279 4 0 := joinBlocks b6744 b6745
  have b6747 : edgeBlock 14 1279 4 16 := by decide +kernel
  have b6748 : edgeBlock 14 1279 5 0 := joinBlocks b6746 b6747
  have b6749 : edgeBlock 14 1279 5 32 := by decide +kernel
  have b6750 : edgeBlock 14 1279 6 0 := joinBlocks b6748 b6749
  have b6751 : edgeBlock 14 1279 6 64 := by decide +kernel
  exact ⟨b6741, b6750, b6751⟩

set_option maxHeartbeats 0 in
private theorem grp422 : edgeBlock 15 157 1 4 ∧ edgeBlock 14 2917 7 0 := by
  have b6752 : edgeBlock 14 1279 7 0 := joinBlocks grp421.2.1 grp421.2.2
  have b6753 : edgeBlock 14 1279 7 128 := by decide +kernel
  have b6754 : edgeBlock 14 1279 8 0 := joinBlocks b6752 b6753
  have b6755 : edgeBlock 14 1279 8 256 := by decide +kernel
  have b6756 : edgeBlock 14 1279 9 0 := joinBlocks b6754 b6755
  have b6757 : edgeBlock 14 1279 9 512 := by decide +kernel
  have b6758 : edgeBlock 14 1279 10 0 := joinBlocks b6756 b6757
  have b6759 : edgeBlock 14 1279 10 1024 := by decide +kernel
  have b6760 : edgeBlock 14 1279 11 0 := joinBlocks b6758 b6759
  have b6761 : edgeBlock 14 1279 11 2048 := by decide +kernel
  have b6762 : edgeBlock 14 1279 12 0 := joinBlocks b6760 b6761
  have b6763 : passed 15 1279 := fromEdges (by decide +kernel) b6762
  have b6764 : edgeBlock 15 157 0 4 := fromChild (p := 1279) (by decide +kernel) b6763
  have b6765 : edgeBlock 15 157 0 5 := by decide +kernel
  have b6766 : edgeBlock 15 157 1 4 := joinBlocks b6764 b6765
  have b6767 : edgeBlock 14 2917 7 0 := by decide +kernel
  exact ⟨b6766, b6767⟩

set_option maxHeartbeats 0 in
private theorem grp423 : edgeBlock 15 157 4 0 := by
  have b6768 : edgeBlock 14 2917 7 128 := by decide +kernel
  have b6769 : edgeBlock 14 2917 8 0 := joinBlocks grp422.2 b6768
  have b6770 : edgeBlock 14 2917 8 256 := by decide +kernel
  have b6771 : edgeBlock 14 2917 9 0 := joinBlocks b6769 b6770
  have b6772 : edgeBlock 14 2917 9 512 := by decide +kernel
  have b6773 : edgeBlock 14 2917 10 0 := joinBlocks b6771 b6772
  have b6774 : edgeBlock 14 2917 10 1024 := by decide +kernel
  have b6775 : edgeBlock 14 2917 11 0 := joinBlocks b6773 b6774
  have b6776 : passed 15 2917 := fromEdges (by decide +kernel) b6775
  have b6777 : edgeBlock 15 157 0 6 := fromChild (p := 2917) (by decide +kernel) b6776
  have b6778 : edgeBlock 15 157 0 7 := by decide +kernel
  have b6779 : edgeBlock 15 157 1 6 := joinBlocks b6777 b6778
  have b6780 : edgeBlock 15 157 2 4 := joinBlocks grp422.1 b6779
  have b6781 : edgeBlock 15 157 3 0 := joinBlocks grp421.1 b6780
  have b6782 : edgeBlock 15 157 3 8 := by decide +kernel
  have b6783 : edgeBlock 15 157 4 0 := joinBlocks b6781 b6782
  exact b6783

set_option maxHeartbeats 0 in
private theorem grp424 : edgeBlock 15 157 12 0 := by
  have b6784 : edgeBlock 15 157 4 16 := by decide +kernel
  have b6785 : edgeBlock 15 157 5 0 := joinBlocks grp423 b6784
  have b6786 : edgeBlock 15 157 5 32 := by decide +kernel
  have b6787 : edgeBlock 15 157 6 0 := joinBlocks b6785 b6786
  have b6788 : edgeBlock 15 157 6 64 := by decide +kernel
  have b6789 : edgeBlock 15 157 7 0 := joinBlocks b6787 b6788
  have b6790 : edgeBlock 15 157 7 128 := by decide +kernel
  have b6791 : edgeBlock 15 157 8 0 := joinBlocks b6789 b6790
  have b6792 : edgeBlock 15 157 8 256 := by decide +kernel
  have b6793 : edgeBlock 15 157 9 0 := joinBlocks b6791 b6792
  have b6794 : edgeBlock 15 157 9 512 := by decide +kernel
  have b6795 : edgeBlock 15 157 10 0 := joinBlocks b6793 b6794
  have b6796 : edgeBlock 15 157 10 1024 := by decide +kernel
  have b6797 : edgeBlock 15 157 11 0 := joinBlocks b6795 b6796
  have b6798 : edgeBlock 15 157 11 2048 := by decide +kernel
  have b6799 : edgeBlock 15 157 12 0 := joinBlocks b6797 b6798
  exact b6799

set_option maxHeartbeats 0 in
private theorem grp425 : seedBlock 4 64 ∧ edgeBlock 13 7417 6 0 ∧ edgeBlock 13 7417 6 64 := by
  have b6800 : edgeBlock 15 157 12 4096 := by decide +kernel
  have b6801 : edgeBlock 15 157 13 0 := joinBlocks grp424 b6800
  have b6802 : passed 16 157 := fromEdges (by decide +kernel) b6801
  have b6803 : seedBlock 0 69 := seedFromChild b6802
  have b6804 : seedBlock 1 68 := joinBlocks grp407.2.1 b6803
  have b6805 : seedBlock 1 70 := by decide +kernel
  have b6806 : seedBlock 2 68 := joinBlocks b6804 b6805
  have b6807 : seedBlock 3 64 := joinBlocks grp407.1 b6806
  have b6808 : seedBlock 3 72 := by decide +kernel
  have b6809 : seedBlock 4 64 := joinBlocks b6807 b6808
  have b6810 : edgeBlock 13 7417 4 0 := by decide +kernel
  have b6811 : edgeBlock 13 7417 4 16 := by decide +kernel
  have b6812 : edgeBlock 13 7417 5 0 := joinBlocks b6810 b6811
  have b6813 : edgeBlock 13 7417 5 32 := by decide +kernel
  have b6814 : edgeBlock 13 7417 6 0 := joinBlocks b6812 b6813
  have b6815 : edgeBlock 13 7417 6 64 := by decide +kernel
  exact ⟨b6809, b6814, b6815⟩

set_option maxHeartbeats 0 in
private theorem grp426 : edgeBlock 14 1019 0 0 ∧ edgeBlock 12 29527 2 0 := by
  have b6816 : edgeBlock 13 7417 7 0 := joinBlocks grp425.2.1 grp425.2.2
  have b6817 : edgeBlock 13 7417 7 128 := by decide +kernel
  have b6818 : edgeBlock 13 7417 8 0 := joinBlocks b6816 b6817
  have b6819 : edgeBlock 13 7417 8 256 := by decide +kernel
  have b6820 : edgeBlock 13 7417 9 0 := joinBlocks b6818 b6819
  have b6821 : edgeBlock 13 7417 9 512 := by decide +kernel
  have b6822 : edgeBlock 13 7417 10 0 := joinBlocks b6820 b6821
  have b6823 : edgeBlock 13 7417 10 1024 := by decide +kernel
  have b6824 : edgeBlock 13 7417 11 0 := joinBlocks b6822 b6823
  have b6825 : edgeBlock 13 7417 11 2048 := by decide +kernel
  have b6826 : edgeBlock 13 7417 12 0 := joinBlocks b6824 b6825
  have b6827 : passed 14 7417 := fromEdges (by decide +kernel) b6826
  have b6828 : edgeBlock 14 1019 0 0 := fromChild (p := 7417) (by decide +kernel) b6827
  have b6829 : edgeBlock 12 29527 1 0 := by decide +kernel
  have b6830 : edgeBlock 12 29527 1 2 := by decide +kernel
  have b6831 : edgeBlock 12 29527 2 0 := joinBlocks b6829 b6830
  exact ⟨b6828, b6831⟩

set_option maxHeartbeats 0 in
private theorem grp427 : edgeBlock 12 29527 10 0 := by
  have b6832 : edgeBlock 12 29527 2 4 := by decide +kernel
  have b6833 : edgeBlock 12 29527 3 0 := joinBlocks grp426.2 b6832
  have b6834 : edgeBlock 12 29527 3 8 := by decide +kernel
  have b6835 : edgeBlock 12 29527 4 0 := joinBlocks b6833 b6834
  have b6836 : edgeBlock 12 29527 4 16 := by decide +kernel
  have b6837 : edgeBlock 12 29527 5 0 := joinBlocks b6835 b6836
  have b6838 : edgeBlock 12 29527 5 32 := by decide +kernel
  have b6839 : edgeBlock 12 29527 6 0 := joinBlocks b6837 b6838
  have b6840 : edgeBlock 12 29527 6 64 := by decide +kernel
  have b6841 : edgeBlock 12 29527 7 0 := joinBlocks b6839 b6840
  have b6842 : edgeBlock 12 29527 7 128 := by decide +kernel
  have b6843 : edgeBlock 12 29527 8 0 := joinBlocks b6841 b6842
  have b6844 : edgeBlock 12 29527 8 256 := by decide +kernel
  have b6845 : edgeBlock 12 29527 9 0 := joinBlocks b6843 b6844
  have b6846 : edgeBlock 12 29527 9 512 := by decide +kernel
  have b6847 : edgeBlock 12 29527 10 0 := joinBlocks b6845 b6846
  exact b6847

set_option maxHeartbeats 0 in
private theorem grp428 : edgeBlock 13 6011 0 0 ∧ edgeBlock 11 161047 5 0 ∧ edgeBlock 11 161047 5 32 := by
  have b6848 : edgeBlock 12 29527 10 1024 := by decide +kernel
  have b6849 : edgeBlock 12 29527 11 0 := joinBlocks grp427 b6848
  have b6850 : edgeBlock 12 29527 11 2048 := by decide +kernel
  have b6851 : edgeBlock 12 29527 12 0 := joinBlocks b6849 b6850
  have b6852 : passed 13 29527 := fromEdges (by decide +kernel) b6851
  have b6853 : edgeBlock 13 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b6852
  have b6854 : edgeBlock 11 161047 2 0 := by decide +kernel
  have b6855 : edgeBlock 11 161047 1 4 := by decide +kernel
  have b6856 : edgeBlock 11 161047 1 6 := by decide +kernel
  have b6857 : edgeBlock 11 161047 2 4 := joinBlocks b6855 b6856
  have b6858 : edgeBlock 11 161047 3 0 := joinBlocks b6854 b6857
  have b6859 : edgeBlock 11 161047 3 8 := by decide +kernel
  have b6860 : edgeBlock 11 161047 4 0 := joinBlocks b6858 b6859
  have b6861 : edgeBlock 11 161047 4 16 := by decide +kernel
  have b6862 : edgeBlock 11 161047 5 0 := joinBlocks b6860 b6861
  have b6863 : edgeBlock 11 161047 5 32 := by decide +kernel
  exact ⟨b6853, b6862, b6863⟩

set_option maxHeartbeats 0 in
private theorem grp429 : edgeBlock 12 47653 1 0 ∧ edgeBlock 12 47653 1 2 := by
  have b6864 : edgeBlock 11 161047 6 0 := joinBlocks grp428.2.1 grp428.2.2
  have b6865 : edgeBlock 11 161047 6 64 := by decide +kernel
  have b6866 : edgeBlock 11 161047 7 0 := joinBlocks b6864 b6865
  have b6867 : edgeBlock 11 161047 7 128 := by decide +kernel
  have b6868 : edgeBlock 11 161047 8 0 := joinBlocks b6866 b6867
  have b6869 : edgeBlock 11 161047 8 256 := by decide +kernel
  have b6870 : edgeBlock 11 161047 9 0 := joinBlocks b6868 b6869
  have b6871 : edgeBlock 11 161047 9 512 := by decide +kernel
  have b6872 : edgeBlock 11 161047 10 0 := joinBlocks b6870 b6871
  have b6873 : edgeBlock 11 161047 10 1024 := by decide +kernel
  have b6874 : edgeBlock 11 161047 11 0 := joinBlocks b6872 b6873
  have b6875 : passed 12 161047 := fromEdges (by decide +kernel) b6874
  have b6876 : edgeBlock 12 47653 0 0 := fromChild (p := 161047) (by decide +kernel) b6875
  have b6877 : edgeBlock 12 47653 0 1 := by decide +kernel
  have b6878 : edgeBlock 12 47653 1 0 := joinBlocks b6876 b6877
  have b6879 : edgeBlock 12 47653 1 2 := by decide +kernel
  exact ⟨b6878, b6879⟩

set_option maxHeartbeats 0 in
private theorem grp430 : edgeBlock 12 47653 9 0 ∧ edgeBlock 12 47653 9 512 := by
  have b6880 : edgeBlock 12 47653 2 0 := joinBlocks grp429.1 grp429.2
  have b6881 : edgeBlock 12 47653 2 4 := by decide +kernel
  have b6882 : edgeBlock 12 47653 3 0 := joinBlocks b6880 b6881
  have b6883 : edgeBlock 12 47653 3 8 := by decide +kernel
  have b6884 : edgeBlock 12 47653 4 0 := joinBlocks b6882 b6883
  have b6885 : edgeBlock 12 47653 4 16 := by decide +kernel
  have b6886 : edgeBlock 12 47653 5 0 := joinBlocks b6884 b6885
  have b6887 : edgeBlock 12 47653 5 32 := by decide +kernel
  have b6888 : edgeBlock 12 47653 6 0 := joinBlocks b6886 b6887
  have b6889 : edgeBlock 12 47653 6 64 := by decide +kernel
  have b6890 : edgeBlock 12 47653 7 0 := joinBlocks b6888 b6889
  have b6891 : edgeBlock 12 47653 7 128 := by decide +kernel
  have b6892 : edgeBlock 12 47653 8 0 := joinBlocks b6890 b6891
  have b6893 : edgeBlock 12 47653 8 256 := by decide +kernel
  have b6894 : edgeBlock 12 47653 9 0 := joinBlocks b6892 b6893
  have b6895 : edgeBlock 12 47653 9 512 := by decide +kernel
  exact ⟨b6894, b6895⟩

set_option maxHeartbeats 0 in
private theorem grp431 : edgeBlock 13 6011 6 0 := by
  have b6896 : edgeBlock 12 47653 10 0 := joinBlocks grp430.1 grp430.2
  have b6897 : edgeBlock 12 47653 10 1024 := by decide +kernel
  have b6898 : edgeBlock 12 47653 11 0 := joinBlocks b6896 b6897
  have b6899 : passed 13 47653 := fromEdges (by decide +kernel) b6898
  have b6900 : edgeBlock 13 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b6899
  have b6901 : edgeBlock 13 6011 1 0 := joinBlocks grp428.1 b6900
  have b6902 : edgeBlock 13 6011 1 2 := by decide +kernel
  have b6903 : edgeBlock 13 6011 2 0 := joinBlocks b6901 b6902
  have b6904 : edgeBlock 13 6011 2 4 := by decide +kernel
  have b6905 : edgeBlock 13 6011 3 0 := joinBlocks b6903 b6904
  have b6906 : edgeBlock 13 6011 3 8 := by decide +kernel
  have b6907 : edgeBlock 13 6011 4 0 := joinBlocks b6905 b6906
  have b6908 : edgeBlock 13 6011 4 16 := by decide +kernel
  have b6909 : edgeBlock 13 6011 5 0 := joinBlocks b6907 b6908
  have b6910 : edgeBlock 13 6011 5 32 := by decide +kernel
  have b6911 : edgeBlock 13 6011 6 0 := joinBlocks b6909 b6910
  exact b6911

set_option maxHeartbeats 0 in
private theorem grp432 : edgeBlock 14 1019 1 0 ∧ edgeBlock 14 1019 0 2 := by
  have b6912 : edgeBlock 13 6011 6 64 := by decide +kernel
  have b6913 : edgeBlock 13 6011 7 0 := joinBlocks grp431 b6912
  have b6914 : edgeBlock 13 6011 7 128 := by decide +kernel
  have b6915 : edgeBlock 13 6011 8 0 := joinBlocks b6913 b6914
  have b6916 : edgeBlock 13 6011 8 256 := by decide +kernel
  have b6917 : edgeBlock 13 6011 9 0 := joinBlocks b6915 b6916
  have b6918 : edgeBlock 13 6011 9 512 := by decide +kernel
  have b6919 : edgeBlock 13 6011 10 0 := joinBlocks b6917 b6918
  have b6920 : edgeBlock 13 6011 10 1024 := by decide +kernel
  have b6921 : edgeBlock 13 6011 11 0 := joinBlocks b6919 b6920
  have b6922 : edgeBlock 13 6011 11 2048 := by decide +kernel
  have b6923 : edgeBlock 13 6011 12 0 := joinBlocks b6921 b6922
  have b6924 : passed 14 6011 := fromEdges (by decide +kernel) b6923
  have b6925 : edgeBlock 14 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b6924
  have b6926 : edgeBlock 14 1019 1 0 := joinBlocks grp426.1 b6925
  have b6927 : edgeBlock 14 1019 0 2 := by decide +kernel
  exact ⟨b6926, b6927⟩

set_option maxHeartbeats 0 in
private theorem grp433 : edgeBlock 14 1019 2 0 ∧ edgeBlock 14 1019 2 4 := by
  have b6928 : edgeBlock 13 9461 6 0 := by decide +kernel
  have b6929 : edgeBlock 13 9461 6 64 := by decide +kernel
  have b6930 : edgeBlock 13 9461 7 0 := joinBlocks b6928 b6929
  have b6931 : edgeBlock 13 9461 7 128 := by decide +kernel
  have b6932 : edgeBlock 13 9461 8 0 := joinBlocks b6930 b6931
  have b6933 : edgeBlock 13 9461 8 256 := by decide +kernel
  have b6934 : edgeBlock 13 9461 9 0 := joinBlocks b6932 b6933
  have b6935 : edgeBlock 13 9461 9 512 := by decide +kernel
  have b6936 : edgeBlock 13 9461 10 0 := joinBlocks b6934 b6935
  have b6937 : edgeBlock 13 9461 10 1024 := by decide +kernel
  have b6938 : edgeBlock 13 9461 11 0 := joinBlocks b6936 b6937
  have b6939 : passed 14 9461 := fromEdges (by decide +kernel) b6938
  have b6940 : edgeBlock 14 1019 0 3 := fromChild (p := 9461) (by decide +kernel) b6939
  have b6941 : edgeBlock 14 1019 1 2 := joinBlocks grp432.2 b6940
  have b6942 : edgeBlock 14 1019 2 0 := joinBlocks grp432.1 b6941
  have b6943 : edgeBlock 14 1019 2 4 := by decide +kernel
  exact ⟨b6942, b6943⟩

set_option maxHeartbeats 0 in
private theorem grp434 : edgeBlock 14 1019 10 0 ∧ edgeBlock 14 1019 10 1024 := by
  have b6944 : edgeBlock 14 1019 3 0 := joinBlocks grp433.1 grp433.2
  have b6945 : edgeBlock 14 1019 3 8 := by decide +kernel
  have b6946 : edgeBlock 14 1019 4 0 := joinBlocks b6944 b6945
  have b6947 : edgeBlock 14 1019 4 16 := by decide +kernel
  have b6948 : edgeBlock 14 1019 5 0 := joinBlocks b6946 b6947
  have b6949 : edgeBlock 14 1019 5 32 := by decide +kernel
  have b6950 : edgeBlock 14 1019 6 0 := joinBlocks b6948 b6949
  have b6951 : edgeBlock 14 1019 6 64 := by decide +kernel
  have b6952 : edgeBlock 14 1019 7 0 := joinBlocks b6950 b6951
  have b6953 : edgeBlock 14 1019 7 128 := by decide +kernel
  have b6954 : edgeBlock 14 1019 8 0 := joinBlocks b6952 b6953
  have b6955 : edgeBlock 14 1019 8 256 := by decide +kernel
  have b6956 : edgeBlock 14 1019 9 0 := joinBlocks b6954 b6955
  have b6957 : edgeBlock 14 1019 9 512 := by decide +kernel
  have b6958 : edgeBlock 14 1019 10 0 := joinBlocks b6956 b6957
  have b6959 : edgeBlock 14 1019 10 1024 := by decide +kernel
  exact ⟨b6958, b6959⟩

set_option maxHeartbeats 0 in
private theorem grp435 : edgeBlock 15 179 2 0 ∧ edgeBlock 15 179 2 4 := by
  have b6960 : edgeBlock 14 1019 11 0 := joinBlocks grp434.1 grp434.2
  have b6961 : edgeBlock 14 1019 11 2048 := by decide +kernel
  have b6962 : edgeBlock 14 1019 12 0 := joinBlocks b6960 b6961
  have b6963 : edgeBlock 14 1019 12 4096 := by decide +kernel
  have b6964 : edgeBlock 14 1019 13 0 := joinBlocks b6962 b6963
  have b6965 : passed 15 1019 := fromEdges (by decide +kernel) b6964
  have b6966 : edgeBlock 15 179 0 0 := fromChild (p := 1019) (by decide +kernel) b6965
  have b6967 : edgeBlock 15 179 0 1 := by decide +kernel
  have b6968 : edgeBlock 15 179 1 0 := joinBlocks b6966 b6967
  have b6969 : edgeBlock 15 179 1 2 := by decide +kernel
  have b6970 : edgeBlock 15 179 2 0 := joinBlocks b6968 b6969
  have b6971 : edgeBlock 15 179 1 4 := by decide +kernel
  have b6972 : edgeBlock 15 179 0 6 := by decide +kernel
  have b6973 : edgeBlock 15 179 0 7 := fromChild (p := 2347) (by decide +kernel) grp230.1
  have b6974 : edgeBlock 15 179 1 6 := joinBlocks b6972 b6973
  have b6975 : edgeBlock 15 179 2 4 := joinBlocks b6971 b6974
  exact ⟨b6970, b6975⟩

set_option maxHeartbeats 0 in
private theorem grp436 : edgeBlock 15 179 3 0 ∧ edgeBlock 15 179 2 8 ∧ edgeBlock 15 179 1 12 ∧ edgeBlock 15 179 0 14 ∧ edgeBlock 14 5059 9 0 ∧ edgeBlock 14 5059 9 512 := by
  have b6976 : edgeBlock 15 179 3 0 := joinBlocks grp435.1 grp435.2
  have b6977 : edgeBlock 15 179 2 8 := by decide +kernel
  have b6978 : edgeBlock 15 179 1 12 := by decide +kernel
  have b6979 : edgeBlock 15 179 0 14 := by decide +kernel
  have b6980 : edgeBlock 14 5059 4 0 := by decide +kernel
  have b6981 : edgeBlock 14 5059 4 16 := by decide +kernel
  have b6982 : edgeBlock 14 5059 5 0 := joinBlocks b6980 b6981
  have b6983 : edgeBlock 14 5059 5 32 := by decide +kernel
  have b6984 : edgeBlock 14 5059 6 0 := joinBlocks b6982 b6983
  have b6985 : edgeBlock 14 5059 6 64 := by decide +kernel
  have b6986 : edgeBlock 14 5059 7 0 := joinBlocks b6984 b6985
  have b6987 : edgeBlock 14 5059 7 128 := by decide +kernel
  have b6988 : edgeBlock 14 5059 8 0 := joinBlocks b6986 b6987
  have b6989 : edgeBlock 14 5059 8 256 := by decide +kernel
  have b6990 : edgeBlock 14 5059 9 0 := joinBlocks b6988 b6989
  have b6991 : edgeBlock 14 5059 9 512 := by decide +kernel
  exact ⟨b6976, b6977, b6978, b6979, b6990, b6991⟩

set_option maxHeartbeats 0 in
private theorem grp437 : edgeBlock 15 179 7 0 ∧ edgeBlock 15 179 7 128 := by
  have b6992 : edgeBlock 14 5059 10 0 := joinBlocks grp436.2.2.2.2.1 grp436.2.2.2.2.2
  have b6993 : passed 15 5059 := fromEdges (by decide +kernel) b6992
  have b6994 : edgeBlock 15 179 0 15 := fromChild (p := 5059) (by decide +kernel) b6993
  have b6995 : edgeBlock 15 179 1 14 := joinBlocks grp436.2.2.2.1 b6994
  have b6996 : edgeBlock 15 179 2 12 := joinBlocks grp436.2.2.1 b6995
  have b6997 : edgeBlock 15 179 3 8 := joinBlocks grp436.2.1 b6996
  have b6998 : edgeBlock 15 179 4 0 := joinBlocks grp436.1 b6997
  have b6999 : edgeBlock 15 179 3 16 := by decide +kernel
  have b7000 : edgeBlock 15 179 3 24 := by decide +kernel
  have b7001 : edgeBlock 15 179 4 16 := joinBlocks b6999 b7000
  have b7002 : edgeBlock 15 179 5 0 := joinBlocks b6998 b7001
  have b7003 : edgeBlock 15 179 5 32 := by decide +kernel
  have b7004 : edgeBlock 15 179 6 0 := joinBlocks b7002 b7003
  have b7005 : edgeBlock 15 179 6 64 := by decide +kernel
  have b7006 : edgeBlock 15 179 7 0 := joinBlocks b7004 b7005
  have b7007 : edgeBlock 15 179 7 128 := by decide +kernel
  exact ⟨b7006, b7007⟩

set_option maxHeartbeats 0 in
private theorem grp438 : seedBlock 1 80 ∧ seedBlock 1 82 := by
  have b7008 : edgeBlock 15 179 8 0 := joinBlocks grp437.1 grp437.2
  have b7009 : edgeBlock 15 179 8 256 := by decide +kernel
  have b7010 : edgeBlock 15 179 9 0 := joinBlocks b7008 b7009
  have b7011 : edgeBlock 15 179 9 512 := by decide +kernel
  have b7012 : edgeBlock 15 179 10 0 := joinBlocks b7010 b7011
  have b7013 : edgeBlock 15 179 10 1024 := by decide +kernel
  have b7014 : edgeBlock 15 179 11 0 := joinBlocks b7012 b7013
  have b7015 : edgeBlock 15 179 11 2048 := by decide +kernel
  have b7016 : edgeBlock 15 179 12 0 := joinBlocks b7014 b7015
  have b7017 : edgeBlock 15 179 12 4096 := by decide +kernel
  have b7018 : edgeBlock 15 179 13 0 := joinBlocks b7016 b7017
  have b7019 : passed 16 179 := fromEdges (by decide +kernel) b7018
  have b7020 : seedBlock 0 80 := seedFromChild b7019
  have b7021 : seedBlock 0 81 := by decide +kernel
  have b7022 : seedBlock 1 80 := joinBlocks b7020 b7021
  have b7023 : seedBlock 1 82 := by decide +kernel
  exact ⟨b7022, b7023⟩

set_option maxHeartbeats 0 in
private theorem grp439 : seedBlock 2 80 ∧ seedBlock 1 84 ∧ edgeBlock 14 887 3 0 ∧ edgeBlock 14 887 0 8 := by
  have b7024 : seedBlock 2 80 := joinBlocks grp438.1 grp438.2
  have b7025 : seedBlock 1 84 := by decide +kernel
  have b7026 : edgeBlock 13 6481 10 0 := by decide +kernel
  have b7027 : edgeBlock 13 6481 10 1024 := by decide +kernel
  have b7028 : edgeBlock 13 6481 11 0 := joinBlocks b7026 b7027
  have b7029 : edgeBlock 13 6481 11 2048 := by decide +kernel
  have b7030 : edgeBlock 13 6481 12 0 := joinBlocks b7028 b7029
  have b7031 : passed 14 6481 := fromEdges (by decide +kernel) b7030
  have b7032 : edgeBlock 14 887 0 0 := fromChild (p := 6481) (by decide +kernel) b7031
  have b7033 : edgeBlock 14 887 0 1 := by decide +kernel
  have b7034 : edgeBlock 14 887 1 0 := joinBlocks b7032 b7033
  have b7035 : edgeBlock 14 887 1 2 := by decide +kernel
  have b7036 : edgeBlock 14 887 2 0 := joinBlocks b7034 b7035
  have b7037 : edgeBlock 14 887 2 4 := by decide +kernel
  have b7038 : edgeBlock 14 887 3 0 := joinBlocks b7036 b7037
  have b7039 : edgeBlock 14 887 0 8 := by decide +kernel
  exact ⟨b7024, b7025, b7038, b7039⟩

set_option maxHeartbeats 0 in
private theorem grp440 : edgeBlock 14 887 5 0 ∧ edgeBlock 14 887 5 32 := by
  have b7040 : edgeBlock 13 18169 8 0 := by decide +kernel
  have b7041 : edgeBlock 13 18169 8 256 := by decide +kernel
  have b7042 : edgeBlock 13 18169 9 0 := joinBlocks b7040 b7041
  have b7043 : edgeBlock 13 18169 9 512 := by decide +kernel
  have b7044 : edgeBlock 13 18169 10 0 := joinBlocks b7042 b7043
  have b7045 : passed 14 18169 := fromEdges (by decide +kernel) b7044
  have b7046 : edgeBlock 14 887 0 9 := fromChild (p := 18169) (by decide +kernel) b7045
  have b7047 : edgeBlock 14 887 1 8 := joinBlocks grp439.2.2.2 b7046
  have b7048 : edgeBlock 14 887 1 10 := by decide +kernel
  have b7049 : edgeBlock 14 887 2 8 := joinBlocks b7047 b7048
  have b7050 : edgeBlock 14 887 2 12 := by decide +kernel
  have b7051 : edgeBlock 14 887 3 8 := joinBlocks b7049 b7050
  have b7052 : edgeBlock 14 887 4 0 := joinBlocks grp439.2.2.1 b7051
  have b7053 : edgeBlock 14 887 4 16 := by decide +kernel
  have b7054 : edgeBlock 14 887 5 0 := joinBlocks b7052 b7053
  have b7055 : edgeBlock 14 887 5 32 := by decide +kernel
  exact ⟨b7054, b7055⟩

set_option maxHeartbeats 0 in
private theorem grp441 : passed 15 887 := by
  have b7056 : edgeBlock 14 887 6 0 := joinBlocks grp440.1 grp440.2
  have b7057 : edgeBlock 14 887 6 64 := by decide +kernel
  have b7058 : edgeBlock 14 887 7 0 := joinBlocks b7056 b7057
  have b7059 : edgeBlock 14 887 7 128 := by decide +kernel
  have b7060 : edgeBlock 14 887 8 0 := joinBlocks b7058 b7059
  have b7061 : edgeBlock 14 887 8 256 := by decide +kernel
  have b7062 : edgeBlock 14 887 9 0 := joinBlocks b7060 b7061
  have b7063 : edgeBlock 14 887 9 512 := by decide +kernel
  have b7064 : edgeBlock 14 887 10 0 := joinBlocks b7062 b7063
  have b7065 : edgeBlock 14 887 10 1024 := by decide +kernel
  have b7066 : edgeBlock 14 887 11 0 := joinBlocks b7064 b7065
  have b7067 : edgeBlock 14 887 11 2048 := by decide +kernel
  have b7068 : edgeBlock 14 887 12 0 := joinBlocks b7066 b7067
  have b7069 : edgeBlock 14 887 12 4096 := by decide +kernel
  have b7070 : edgeBlock 14 887 13 0 := joinBlocks b7068 b7069
  have b7071 : passed 15 887 := fromEdges (by decide +kernel) b7070
  exact b7071

set_option maxHeartbeats 0 in
private theorem grp442 : edgeBlock 15 191 3 0 ∧ edgeBlock 15 191 2 8 ∧ edgeBlock 15 191 0 12 ∧ edgeBlock 14 4253 1 0 := by
  have b7072 : edgeBlock 15 191 0 0 := fromChild (p := 887) (by decide +kernel) grp441
  have b7073 : edgeBlock 15 191 0 1 := by decide +kernel
  have b7074 : edgeBlock 15 191 1 0 := joinBlocks b7072 b7073
  have b7075 : edgeBlock 15 191 1 2 := by decide +kernel
  have b7076 : edgeBlock 15 191 2 0 := joinBlocks b7074 b7075
  have b7077 : edgeBlock 15 191 1 4 := by decide +kernel
  have b7078 : edgeBlock 15 191 0 6 := by decide +kernel
  have b7079 : edgeBlock 15 191 0 7 := by decide +kernel
  have b7080 : edgeBlock 15 191 1 6 := joinBlocks b7078 b7079
  have b7081 : edgeBlock 15 191 2 4 := joinBlocks b7077 b7080
  have b7082 : edgeBlock 15 191 3 0 := joinBlocks b7076 b7081
  have b7083 : edgeBlock 15 191 2 8 := by decide +kernel
  have b7084 : edgeBlock 15 191 0 12 := by decide +kernel
  have b7085 : edgeBlock 14 4253 0 0 := by decide +kernel
  have b7086 : edgeBlock 14 4253 0 1 := by decide +kernel
  have b7087 : edgeBlock 14 4253 1 0 := joinBlocks b7085 b7086
  exact ⟨b7082, b7083, b7084, b7087⟩

set_option maxHeartbeats 0 in
private theorem grp443 : edgeBlock 14 4253 9 0 := by
  have b7088 : edgeBlock 14 4253 1 2 := by decide +kernel
  have b7089 : edgeBlock 14 4253 2 0 := joinBlocks grp442.2.2.2 b7088
  have b7090 : edgeBlock 14 4253 2 4 := by decide +kernel
  have b7091 : edgeBlock 14 4253 3 0 := joinBlocks b7089 b7090
  have b7092 : edgeBlock 14 4253 3 8 := by decide +kernel
  have b7093 : edgeBlock 14 4253 4 0 := joinBlocks b7091 b7092
  have b7094 : edgeBlock 14 4253 4 16 := by decide +kernel
  have b7095 : edgeBlock 14 4253 5 0 := joinBlocks b7093 b7094
  have b7096 : edgeBlock 14 4253 5 32 := by decide +kernel
  have b7097 : edgeBlock 14 4253 6 0 := joinBlocks b7095 b7096
  have b7098 : edgeBlock 14 4253 6 64 := by decide +kernel
  have b7099 : edgeBlock 14 4253 7 0 := joinBlocks b7097 b7098
  have b7100 : edgeBlock 14 4253 7 128 := by decide +kernel
  have b7101 : edgeBlock 14 4253 8 0 := joinBlocks b7099 b7100
  have b7102 : edgeBlock 14 4253 8 256 := by decide +kernel
  have b7103 : edgeBlock 14 4253 9 0 := joinBlocks b7101 b7102
  exact b7103

set_option maxHeartbeats 0 in
private theorem grp444 : edgeBlock 15 191 7 0 ∧ edgeBlock 15 191 7 128 := by
  have b7104 : edgeBlock 14 4253 9 512 := by decide +kernel
  have b7105 : edgeBlock 14 4253 10 0 := joinBlocks grp443 b7104
  have b7106 : passed 15 4253 := fromEdges (by decide +kernel) b7105
  have b7107 : edgeBlock 15 191 0 13 := fromChild (p := 4253) (by decide +kernel) b7106
  have b7108 : edgeBlock 15 191 1 12 := joinBlocks grp442.2.2.1 b7107
  have b7109 : edgeBlock 15 191 1 14 := by decide +kernel
  have b7110 : edgeBlock 15 191 2 12 := joinBlocks b7108 b7109
  have b7111 : edgeBlock 15 191 3 8 := joinBlocks grp442.2.1 b7110
  have b7112 : edgeBlock 15 191 4 0 := joinBlocks grp442.1 b7111
  have b7113 : edgeBlock 15 191 4 16 := by decide +kernel
  have b7114 : edgeBlock 15 191 5 0 := joinBlocks b7112 b7113
  have b7115 : edgeBlock 15 191 5 32 := by decide +kernel
  have b7116 : edgeBlock 15 191 6 0 := joinBlocks b7114 b7115
  have b7117 : edgeBlock 15 191 6 64 := by decide +kernel
  have b7118 : edgeBlock 15 191 7 0 := joinBlocks b7116 b7117
  have b7119 : edgeBlock 15 191 7 128 := by decide +kernel
  exact ⟨b7118, b7119⟩

set_option maxHeartbeats 0 in
private theorem grp445 : seedBlock 2 84 := by
  have b7120 : edgeBlock 15 191 8 0 := joinBlocks grp444.1 grp444.2
  have b7121 : edgeBlock 15 191 8 256 := by decide +kernel
  have b7122 : edgeBlock 15 191 9 0 := joinBlocks b7120 b7121
  have b7123 : edgeBlock 15 191 9 512 := by decide +kernel
  have b7124 : edgeBlock 15 191 10 0 := joinBlocks b7122 b7123
  have b7125 : edgeBlock 15 191 10 1024 := by decide +kernel
  have b7126 : edgeBlock 15 191 11 0 := joinBlocks b7124 b7125
  have b7127 : edgeBlock 15 191 11 2048 := by decide +kernel
  have b7128 : edgeBlock 15 191 12 0 := joinBlocks b7126 b7127
  have b7129 : edgeBlock 15 191 12 4096 := by decide +kernel
  have b7130 : edgeBlock 15 191 13 0 := joinBlocks b7128 b7129
  have b7131 : passed 16 191 := fromEdges (by decide +kernel) b7130
  have b7132 : seedBlock 0 86 := seedFromChild b7131
  have b7133 : seedBlock 0 87 := by decide +kernel
  have b7134 : seedBlock 1 86 := joinBlocks b7132 b7133
  have b7135 : seedBlock 2 84 := joinBlocks grp439.2.1 b7134
  exact b7135

set_option maxHeartbeats 0 in
private theorem grp446 : seedBlock 5 64 ∧ edgeBlock 15 211 2 0 ∧ edgeBlock 15 211 1 4 ∧ edgeBlock 15 211 0 6 ∧ edgeBlock 15 211 0 7 := by
  have b7136 : seedBlock 3 80 := joinBlocks grp439.1 grp445
  have b7137 : seedBlock 3 88 := by decide +kernel
  have b7138 : seedBlock 4 80 := joinBlocks b7136 b7137
  have b7139 : seedBlock 5 64 := joinBlocks grp425.1 b7138
  have b7140 : edgeBlock 15 211 2 0 := by decide +kernel
  have b7141 : edgeBlock 14 3797 9 0 := by decide +kernel
  have b7142 : edgeBlock 14 3797 9 512 := by decide +kernel
  have b7143 : edgeBlock 14 3797 10 0 := joinBlocks b7141 b7142
  have b7144 : edgeBlock 14 3797 10 1024 := by decide +kernel
  have b7145 : edgeBlock 14 3797 11 0 := joinBlocks b7143 b7144
  have b7146 : passed 15 3797 := fromEdges (by decide +kernel) b7145
  have b7147 : edgeBlock 15 211 0 4 := fromChild (p := 3797) (by decide +kernel) b7146
  have b7148 : edgeBlock 15 211 0 5 := by decide +kernel
  have b7149 : edgeBlock 15 211 1 4 := joinBlocks b7147 b7148
  have b7150 : edgeBlock 15 211 0 6 := by decide +kernel
  have b7151 : edgeBlock 15 211 0 7 := by decide +kernel
  exact ⟨b7139, b7140, b7149, b7150, b7151⟩

set_option maxHeartbeats 0 in
private theorem grp447 : edgeBlock 15 211 7 0 ∧ edgeBlock 15 211 7 128 := by
  have b7152 : edgeBlock 15 211 1 6 := joinBlocks grp446.2.2.2.1 grp446.2.2.2.2
  have b7153 : edgeBlock 15 211 2 4 := joinBlocks grp446.2.2.1 b7152
  have b7154 : edgeBlock 15 211 3 0 := joinBlocks grp446.2.1 b7153
  have b7155 : edgeBlock 15 211 2 8 := by decide +kernel
  have b7156 : edgeBlock 15 211 1 12 := by decide +kernel
  have b7157 : edgeBlock 15 211 1 14 := by decide +kernel
  have b7158 : edgeBlock 15 211 2 12 := joinBlocks b7156 b7157
  have b7159 : edgeBlock 15 211 3 8 := joinBlocks b7155 b7158
  have b7160 : edgeBlock 15 211 4 0 := joinBlocks b7154 b7159
  have b7161 : edgeBlock 15 211 4 16 := by decide +kernel
  have b7162 : edgeBlock 15 211 5 0 := joinBlocks b7160 b7161
  have b7163 : edgeBlock 15 211 5 32 := by decide +kernel
  have b7164 : edgeBlock 15 211 6 0 := joinBlocks b7162 b7163
  have b7165 : edgeBlock 15 211 6 64 := by decide +kernel
  have b7166 : edgeBlock 15 211 7 0 := joinBlocks b7164 b7165
  have b7167 : edgeBlock 15 211 7 128 := by decide +kernel
  exact ⟨b7166, b7167⟩

set_option maxHeartbeats 0 in
private theorem grp448 : seedBlock 1 96 ∧ seedBlock 1 98 := by
  have b7168 : edgeBlock 15 211 8 0 := joinBlocks grp447.1 grp447.2
  have b7169 : edgeBlock 15 211 8 256 := by decide +kernel
  have b7170 : edgeBlock 15 211 9 0 := joinBlocks b7168 b7169
  have b7171 : edgeBlock 15 211 9 512 := by decide +kernel
  have b7172 : edgeBlock 15 211 10 0 := joinBlocks b7170 b7171
  have b7173 : edgeBlock 15 211 10 1024 := by decide +kernel
  have b7174 : edgeBlock 15 211 11 0 := joinBlocks b7172 b7173
  have b7175 : edgeBlock 15 211 11 2048 := by decide +kernel
  have b7176 : edgeBlock 15 211 12 0 := joinBlocks b7174 b7175
  have b7177 : edgeBlock 15 211 12 4096 := by decide +kernel
  have b7178 : edgeBlock 15 211 13 0 := joinBlocks b7176 b7177
  have b7179 : passed 16 211 := fromEdges (by decide +kernel) b7178
  have b7180 : seedBlock 0 96 := seedFromChild b7179
  have b7181 : seedBlock 0 97 := by decide +kernel
  have b7182 : seedBlock 1 96 := joinBlocks b7180 b7181
  have b7183 : seedBlock 1 98 := by decide +kernel
  exact ⟨b7182, b7183⟩

set_option maxHeartbeats 0 in
private theorem grp449 : seedBlock 3 96 ∧ seedBlock 2 104 ∧ seedBlock 1 108 ∧ edgeBlock 15 239 0 0 ∧ edgeBlock 14 1163 7 0 ∧ edgeBlock 14 1163 7 128 := by
  have b7184 : seedBlock 2 96 := joinBlocks grp448.1 grp448.2
  have b7185 : seedBlock 2 100 := by decide +kernel
  have b7186 : seedBlock 3 96 := joinBlocks b7184 b7185
  have b7187 : seedBlock 2 104 := by decide +kernel
  have b7188 : seedBlock 1 108 := by decide +kernel
  have b7189 : edgeBlock 15 239 0 0 := by decide +kernel
  have b7190 : edgeBlock 14 1163 3 0 := by decide +kernel
  have b7191 : edgeBlock 14 1163 3 8 := by decide +kernel
  have b7192 : edgeBlock 14 1163 4 0 := joinBlocks b7190 b7191
  have b7193 : edgeBlock 14 1163 4 16 := by decide +kernel
  have b7194 : edgeBlock 14 1163 5 0 := joinBlocks b7192 b7193
  have b7195 : edgeBlock 14 1163 5 32 := by decide +kernel
  have b7196 : edgeBlock 14 1163 6 0 := joinBlocks b7194 b7195
  have b7197 : edgeBlock 14 1163 6 64 := by decide +kernel
  have b7198 : edgeBlock 14 1163 7 0 := joinBlocks b7196 b7197
  have b7199 : edgeBlock 14 1163 7 128 := by decide +kernel
  exact ⟨b7186, b7187, b7188, b7189, b7198, b7199⟩

set_option maxHeartbeats 0 in
private theorem grp450 : edgeBlock 15 239 3 0 := by
  have b7200 : edgeBlock 14 1163 8 0 := joinBlocks grp449.2.2.2.2.1 grp449.2.2.2.2.2
  have b7201 : edgeBlock 14 1163 8 256 := by decide +kernel
  have b7202 : edgeBlock 14 1163 9 0 := joinBlocks b7200 b7201
  have b7203 : edgeBlock 14 1163 9 512 := by decide +kernel
  have b7204 : edgeBlock 14 1163 10 0 := joinBlocks b7202 b7203
  have b7205 : edgeBlock 14 1163 10 1024 := by decide +kernel
  have b7206 : edgeBlock 14 1163 11 0 := joinBlocks b7204 b7205
  have b7207 : edgeBlock 14 1163 11 2048 := by decide +kernel
  have b7208 : edgeBlock 14 1163 12 0 := joinBlocks b7206 b7207
  have b7209 : passed 15 1163 := fromEdges (by decide +kernel) b7208
  have b7210 : edgeBlock 15 239 0 1 := fromChild (p := 1163) (by decide +kernel) b7209
  have b7211 : edgeBlock 15 239 1 0 := joinBlocks grp449.2.2.2.1 b7210
  have b7212 : edgeBlock 15 239 1 2 := by decide +kernel
  have b7213 : edgeBlock 15 239 2 0 := joinBlocks b7211 b7212
  have b7214 : edgeBlock 15 239 2 4 := by decide +kernel
  have b7215 : edgeBlock 15 239 3 0 := joinBlocks b7213 b7214
  exact b7215

set_option maxHeartbeats 0 in
private theorem grp451 : edgeBlock 15 239 8 0 := by
  have b7216 : edgeBlock 15 239 2 8 := by decide +kernel
  have b7217 : edgeBlock 15 239 0 12 := by decide +kernel
  have b7218 : edgeBlock 15 239 0 13 := by decide +kernel
  have b7219 : edgeBlock 15 239 1 12 := joinBlocks b7217 b7218
  have b7220 : edgeBlock 15 239 1 14 := by decide +kernel
  have b7221 : edgeBlock 15 239 2 12 := joinBlocks b7219 b7220
  have b7222 : edgeBlock 15 239 3 8 := joinBlocks b7216 b7221
  have b7223 : edgeBlock 15 239 4 0 := joinBlocks grp450 b7222
  have b7224 : edgeBlock 15 239 4 16 := by decide +kernel
  have b7225 : edgeBlock 15 239 5 0 := joinBlocks b7223 b7224
  have b7226 : edgeBlock 15 239 5 32 := by decide +kernel
  have b7227 : edgeBlock 15 239 6 0 := joinBlocks b7225 b7226
  have b7228 : edgeBlock 15 239 6 64 := by decide +kernel
  have b7229 : edgeBlock 15 239 7 0 := joinBlocks b7227 b7228
  have b7230 : edgeBlock 15 239 7 128 := by decide +kernel
  have b7231 : edgeBlock 15 239 8 0 := joinBlocks b7229 b7230
  exact b7231

set_option maxHeartbeats 0 in
private theorem grp452 : seedBlock 0 110 ∧ edgeBlock 15 241 0 0 ∧ edgeBlock 14 1867 2 0 := by
  have b7232 : edgeBlock 15 239 8 256 := by decide +kernel
  have b7233 : edgeBlock 15 239 9 0 := joinBlocks grp451 b7232
  have b7234 : edgeBlock 15 239 9 512 := by decide +kernel
  have b7235 : edgeBlock 15 239 10 0 := joinBlocks b7233 b7234
  have b7236 : edgeBlock 15 239 10 1024 := by decide +kernel
  have b7237 : edgeBlock 15 239 11 0 := joinBlocks b7235 b7236
  have b7238 : edgeBlock 15 239 11 2048 := by decide +kernel
  have b7239 : edgeBlock 15 239 12 0 := joinBlocks b7237 b7238
  have b7240 : edgeBlock 15 239 12 4096 := by decide +kernel
  have b7241 : edgeBlock 15 239 13 0 := joinBlocks b7239 b7240
  have b7242 : passed 16 239 := fromEdges (by decide +kernel) b7241
  have b7243 : seedBlock 0 110 := seedFromChild b7242
  have b7244 : edgeBlock 15 241 0 0 := by decide +kernel
  have b7245 : edgeBlock 14 1867 1 0 := by decide +kernel
  have b7246 : edgeBlock 14 1867 1 2 := by decide +kernel
  have b7247 : edgeBlock 14 1867 2 0 := joinBlocks b7245 b7246
  exact ⟨b7243, b7244, b7247⟩

set_option maxHeartbeats 0 in
private theorem grp453 : edgeBlock 14 1867 10 0 := by
  have b7248 : edgeBlock 14 1867 2 4 := by decide +kernel
  have b7249 : edgeBlock 14 1867 3 0 := joinBlocks grp452.2.2 b7248
  have b7250 : edgeBlock 14 1867 3 8 := by decide +kernel
  have b7251 : edgeBlock 14 1867 4 0 := joinBlocks b7249 b7250
  have b7252 : edgeBlock 14 1867 4 16 := by decide +kernel
  have b7253 : edgeBlock 14 1867 5 0 := joinBlocks b7251 b7252
  have b7254 : edgeBlock 14 1867 5 32 := by decide +kernel
  have b7255 : edgeBlock 14 1867 6 0 := joinBlocks b7253 b7254
  have b7256 : edgeBlock 14 1867 6 64 := by decide +kernel
  have b7257 : edgeBlock 14 1867 7 0 := joinBlocks b7255 b7256
  have b7258 : edgeBlock 14 1867 7 128 := by decide +kernel
  have b7259 : edgeBlock 14 1867 8 0 := joinBlocks b7257 b7258
  have b7260 : edgeBlock 14 1867 8 256 := by decide +kernel
  have b7261 : edgeBlock 14 1867 9 0 := joinBlocks b7259 b7260
  have b7262 : edgeBlock 14 1867 9 512 := by decide +kernel
  have b7263 : edgeBlock 14 1867 10 0 := joinBlocks b7261 b7262
  exact b7263

set_option maxHeartbeats 0 in
private theorem grp454 : edgeBlock 15 241 5 0 ∧ edgeBlock 15 241 5 32 := by
  have b7264 : edgeBlock 14 1867 10 1024 := by decide +kernel
  have b7265 : edgeBlock 14 1867 11 0 := joinBlocks grp453 b7264
  have b7266 : edgeBlock 14 1867 11 2048 := by decide +kernel
  have b7267 : edgeBlock 14 1867 12 0 := joinBlocks b7265 b7266
  have b7268 : passed 15 1867 := fromEdges (by decide +kernel) b7267
  have b7269 : edgeBlock 15 241 0 1 := fromChild (p := 1867) (by decide +kernel) b7268
  have b7270 : edgeBlock 15 241 1 0 := joinBlocks grp452.2.1 b7269
  have b7271 : edgeBlock 15 241 1 2 := by decide +kernel
  have b7272 : edgeBlock 15 241 2 0 := joinBlocks b7270 b7271
  have b7273 : edgeBlock 15 241 2 4 := by decide +kernel
  have b7274 : edgeBlock 15 241 3 0 := joinBlocks b7272 b7273
  have b7275 : edgeBlock 15 241 3 8 := by decide +kernel
  have b7276 : edgeBlock 15 241 4 0 := joinBlocks b7274 b7275
  have b7277 : edgeBlock 15 241 4 16 := by decide +kernel
  have b7278 : edgeBlock 15 241 5 0 := joinBlocks b7276 b7277
  have b7279 : edgeBlock 15 241 5 32 := by decide +kernel
  exact ⟨b7278, b7279⟩

set_option maxHeartbeats 0 in
private theorem grp455 : passed 16 241 := by
  have b7280 : edgeBlock 15 241 6 0 := joinBlocks grp454.1 grp454.2
  have b7281 : edgeBlock 15 241 6 64 := by decide +kernel
  have b7282 : edgeBlock 15 241 7 0 := joinBlocks b7280 b7281
  have b7283 : edgeBlock 15 241 7 128 := by decide +kernel
  have b7284 : edgeBlock 15 241 8 0 := joinBlocks b7282 b7283
  have b7285 : edgeBlock 15 241 8 256 := by decide +kernel
  have b7286 : edgeBlock 15 241 9 0 := joinBlocks b7284 b7285
  have b7287 : edgeBlock 15 241 9 512 := by decide +kernel
  have b7288 : edgeBlock 15 241 10 0 := joinBlocks b7286 b7287
  have b7289 : edgeBlock 15 241 10 1024 := by decide +kernel
  have b7290 : edgeBlock 15 241 11 0 := joinBlocks b7288 b7289
  have b7291 : edgeBlock 15 241 11 2048 := by decide +kernel
  have b7292 : edgeBlock 15 241 12 0 := joinBlocks b7290 b7291
  have b7293 : edgeBlock 15 241 12 4096 := by decide +kernel
  have b7294 : edgeBlock 15 241 13 0 := joinBlocks b7292 b7293
  have b7295 : passed 16 241 := fromEdges (by decide +kernel) b7294
  exact b7295

set_option maxHeartbeats 0 in
private theorem grp456 : seedBlock 4 96 ∧ seedBlock 3 112 ∧ seedBlock 2 120 ∧ seedBlock 1 124 ∧ edgeBlock 15 271 8 0 ∧ edgeBlock 15 271 8 256 := by
  have b7296 : seedBlock 0 111 := seedFromChild grp455
  have b7297 : seedBlock 1 110 := joinBlocks grp452.1 b7296
  have b7298 : seedBlock 2 108 := joinBlocks grp449.2.2.1 b7297
  have b7299 : seedBlock 3 104 := joinBlocks grp449.2.1 b7298
  have b7300 : seedBlock 4 96 := joinBlocks grp449.1 b7299
  have b7301 : seedBlock 3 112 := by decide +kernel
  have b7302 : seedBlock 2 120 := by decide +kernel
  have b7303 : seedBlock 1 124 := by decide +kernel
  have b7304 : edgeBlock 15 271 5 0 := by decide +kernel
  have b7305 : edgeBlock 15 271 5 32 := by decide +kernel
  have b7306 : edgeBlock 15 271 6 0 := joinBlocks b7304 b7305
  have b7307 : edgeBlock 15 271 6 64 := by decide +kernel
  have b7308 : edgeBlock 15 271 7 0 := joinBlocks b7306 b7307
  have b7309 : edgeBlock 15 271 7 128 := by decide +kernel
  have b7310 : edgeBlock 15 271 8 0 := joinBlocks b7308 b7309
  have b7311 : edgeBlock 15 271 8 256 := by decide +kernel
  exact ⟨b7300, b7301, b7302, b7303, b7310, b7311⟩

set_option maxHeartbeats 0 in
private theorem grp457 : seedBlock 6 64 := by
  have b7312 : edgeBlock 15 271 9 0 := joinBlocks grp456.2.2.2.2.1 grp456.2.2.2.2.2
  have b7313 : edgeBlock 15 271 9 512 := by decide +kernel
  have b7314 : edgeBlock 15 271 10 0 := joinBlocks b7312 b7313
  have b7315 : edgeBlock 15 271 10 1024 := by decide +kernel
  have b7316 : edgeBlock 15 271 11 0 := joinBlocks b7314 b7315
  have b7317 : edgeBlock 15 271 11 2048 := by decide +kernel
  have b7318 : edgeBlock 15 271 12 0 := joinBlocks b7316 b7317
  have b7319 : passed 16 271 := fromEdges (by decide +kernel) b7318
  have b7320 : seedBlock 0 126 := seedFromChild b7319
  have b7321 : seedBlock 0 127 := by decide +kernel
  have b7322 : seedBlock 1 126 := joinBlocks b7320 b7321
  have b7323 : seedBlock 2 124 := joinBlocks grp456.2.2.2.1 b7322
  have b7324 : seedBlock 3 120 := joinBlocks grp456.2.2.1 b7323
  have b7325 : seedBlock 4 112 := joinBlocks grp456.2.1 b7324
  have b7326 : seedBlock 5 96 := joinBlocks grp456.1 b7325
  have b7327 : seedBlock 6 64 := joinBlocks grp446.1 b7326
  exact b7327

set_option maxHeartbeats 0 in
private theorem grp458 : seedBlock 7 0 ∧ seedBlock 1 128 ∧ seedBlock 0 130 ∧ edgeBlock 15 281 9 0 := by
  have b7328 : seedBlock 7 0 := joinBlocks grp395.1 grp457
  have b7329 : seedBlock 1 128 := by decide +kernel
  have b7330 : seedBlock 0 130 := by decide +kernel
  have b7331 : edgeBlock 15 281 3 0 := by decide +kernel
  have b7332 : edgeBlock 15 281 3 8 := by decide +kernel
  have b7333 : edgeBlock 15 281 4 0 := joinBlocks b7331 b7332
  have b7334 : edgeBlock 15 281 4 16 := by decide +kernel
  have b7335 : edgeBlock 15 281 5 0 := joinBlocks b7333 b7334
  have b7336 : edgeBlock 15 281 5 32 := by decide +kernel
  have b7337 : edgeBlock 15 281 6 0 := joinBlocks b7335 b7336
  have b7338 : edgeBlock 15 281 6 64 := by decide +kernel
  have b7339 : edgeBlock 15 281 7 0 := joinBlocks b7337 b7338
  have b7340 : edgeBlock 15 281 7 128 := by decide +kernel
  have b7341 : edgeBlock 15 281 8 0 := joinBlocks b7339 b7340
  have b7342 : edgeBlock 15 281 8 256 := by decide +kernel
  have b7343 : edgeBlock 15 281 9 0 := joinBlocks b7341 b7342
  exact ⟨b7328, b7329, b7330, b7343⟩

set_option maxHeartbeats 0 in
private theorem grp459 : seedBlock 3 128 ∧ seedBlock 0 136 ∧ edgeBlock 15 293 6 0 := by
  have b7344 : edgeBlock 15 281 9 512 := by decide +kernel
  have b7345 : edgeBlock 15 281 10 0 := joinBlocks grp458.2.2.2 b7344
  have b7346 : edgeBlock 15 281 10 1024 := by decide +kernel
  have b7347 : edgeBlock 15 281 11 0 := joinBlocks b7345 b7346
  have b7348 : edgeBlock 15 281 11 2048 := by decide +kernel
  have b7349 : edgeBlock 15 281 12 0 := joinBlocks b7347 b7348
  have b7350 : passed 16 281 := fromEdges (by decide +kernel) b7349
  have b7351 : seedBlock 0 131 := seedFromChild b7350
  have b7352 : seedBlock 1 130 := joinBlocks grp458.2.2.1 b7351
  have b7353 : seedBlock 2 128 := joinBlocks grp458.2.1 b7352
  have b7354 : seedBlock 2 132 := by decide +kernel
  have b7355 : seedBlock 3 128 := joinBlocks b7353 b7354
  have b7356 : seedBlock 0 136 := by decide +kernel
  have b7357 : edgeBlock 15 293 5 0 := by decide +kernel
  have b7358 : edgeBlock 15 293 5 32 := by decide +kernel
  have b7359 : edgeBlock 15 293 6 0 := joinBlocks b7357 b7358
  exact ⟨b7355, b7356, b7359⟩

set_option maxHeartbeats 0 in
private theorem grp460 : seedBlock 1 136 ∧ seedBlock 1 138 := by
  have b7360 : edgeBlock 15 293 6 64 := by decide +kernel
  have b7361 : edgeBlock 15 293 7 0 := joinBlocks grp459.2.2 b7360
  have b7362 : edgeBlock 15 293 7 128 := by decide +kernel
  have b7363 : edgeBlock 15 293 8 0 := joinBlocks b7361 b7362
  have b7364 : edgeBlock 15 293 8 256 := by decide +kernel
  have b7365 : edgeBlock 15 293 9 0 := joinBlocks b7363 b7364
  have b7366 : edgeBlock 15 293 9 512 := by decide +kernel
  have b7367 : edgeBlock 15 293 10 0 := joinBlocks b7365 b7366
  have b7368 : edgeBlock 15 293 10 1024 := by decide +kernel
  have b7369 : edgeBlock 15 293 11 0 := joinBlocks b7367 b7368
  have b7370 : edgeBlock 15 293 11 2048 := by decide +kernel
  have b7371 : edgeBlock 15 293 12 0 := joinBlocks b7369 b7370
  have b7372 : passed 16 293 := fromEdges (by decide +kernel) b7371
  have b7373 : seedBlock 0 137 := seedFromChild b7372
  have b7374 : seedBlock 1 136 := joinBlocks grp459.2.1 b7373
  have b7375 : seedBlock 1 138 := by decide +kernel
  exact ⟨b7374, b7375⟩

set_option maxHeartbeats 0 in
private theorem grp461 : seedBlock 4 128 ∧ seedBlock 1 144 ∧ edgeBlock 15 311 6 0 := by
  have b7376 : seedBlock 2 136 := joinBlocks grp460.1 grp460.2
  have b7377 : seedBlock 2 140 := by decide +kernel
  have b7378 : seedBlock 3 136 := joinBlocks b7376 b7377
  have b7379 : seedBlock 4 128 := joinBlocks grp459.1 b7378
  have b7380 : seedBlock 1 144 := by decide +kernel
  have b7381 : edgeBlock 15 311 2 0 := by decide +kernel
  have b7382 : edgeBlock 15 311 1 4 := by decide +kernel
  have b7383 : edgeBlock 15 311 1 6 := by decide +kernel
  have b7384 : edgeBlock 15 311 2 4 := joinBlocks b7382 b7383
  have b7385 : edgeBlock 15 311 3 0 := joinBlocks b7381 b7384
  have b7386 : edgeBlock 15 311 3 8 := by decide +kernel
  have b7387 : edgeBlock 15 311 4 0 := joinBlocks b7385 b7386
  have b7388 : edgeBlock 15 311 4 16 := by decide +kernel
  have b7389 : edgeBlock 15 311 5 0 := joinBlocks b7387 b7388
  have b7390 : edgeBlock 15 311 5 32 := by decide +kernel
  have b7391 : edgeBlock 15 311 6 0 := joinBlocks b7389 b7390
  exact ⟨b7379, b7380, b7391⟩

set_option maxHeartbeats 0 in
private theorem grp462 : seedBlock 1 146 := by
  have b7392 : edgeBlock 15 311 6 64 := by decide +kernel
  have b7393 : edgeBlock 15 311 7 0 := joinBlocks grp461.2.2 b7392
  have b7394 : edgeBlock 15 311 7 128 := by decide +kernel
  have b7395 : edgeBlock 15 311 8 0 := joinBlocks b7393 b7394
  have b7396 : edgeBlock 15 311 8 256 := by decide +kernel
  have b7397 : edgeBlock 15 311 9 0 := joinBlocks b7395 b7396
  have b7398 : edgeBlock 15 311 9 512 := by decide +kernel
  have b7399 : edgeBlock 15 311 10 0 := joinBlocks b7397 b7398
  have b7400 : edgeBlock 15 311 10 1024 := by decide +kernel
  have b7401 : edgeBlock 15 311 11 0 := joinBlocks b7399 b7400
  have b7402 : edgeBlock 15 311 11 2048 := by decide +kernel
  have b7403 : edgeBlock 15 311 12 0 := joinBlocks b7401 b7402
  have b7404 : passed 16 311 := fromEdges (by decide +kernel) b7403
  have b7405 : seedBlock 0 146 := seedFromChild b7404
  have b7406 : seedBlock 0 147 := by decide +kernel
  have b7407 : seedBlock 1 146 := joinBlocks b7405 b7406
  exact b7407

set_option maxHeartbeats 0 in
private theorem grp463 : seedBlock 2 144 ∧ seedBlock 0 148 ∧ edgeBlock 14 1123 10 0 ∧ edgeBlock 14 1123 10 1024 := by
  have b7408 : seedBlock 2 144 := joinBlocks grp461.2.1 grp462
  have b7409 : seedBlock 0 148 := by decide +kernel
  have b7410 : edgeBlock 14 1123 4 0 := by decide +kernel
  have b7411 : edgeBlock 14 1123 4 16 := by decide +kernel
  have b7412 : edgeBlock 14 1123 5 0 := joinBlocks b7410 b7411
  have b7413 : edgeBlock 14 1123 5 32 := by decide +kernel
  have b7414 : edgeBlock 14 1123 6 0 := joinBlocks b7412 b7413
  have b7415 : edgeBlock 14 1123 6 64 := by decide +kernel
  have b7416 : edgeBlock 14 1123 7 0 := joinBlocks b7414 b7415
  have b7417 : edgeBlock 14 1123 7 128 := by decide +kernel
  have b7418 : edgeBlock 14 1123 8 0 := joinBlocks b7416 b7417
  have b7419 : edgeBlock 14 1123 8 256 := by decide +kernel
  have b7420 : edgeBlock 14 1123 9 0 := joinBlocks b7418 b7419
  have b7421 : edgeBlock 14 1123 9 512 := by decide +kernel
  have b7422 : edgeBlock 14 1123 10 0 := joinBlocks b7420 b7421
  have b7423 : edgeBlock 14 1123 10 1024 := by decide +kernel
  exact ⟨b7408, b7409, b7422, b7423⟩

set_option maxHeartbeats 0 in
private theorem grp464 : edgeBlock 15 317 2 0 ∧ edgeBlock 15 317 1 4 ∧ edgeBlock 14 5653 7 0 ∧ edgeBlock 14 5653 7 128 := by
  have b7424 : edgeBlock 14 1123 11 0 := joinBlocks grp463.2.2.1 grp463.2.2.2
  have b7425 : edgeBlock 14 1123 11 2048 := by decide +kernel
  have b7426 : edgeBlock 14 1123 12 0 := joinBlocks b7424 b7425
  have b7427 : passed 15 1123 := fromEdges (by decide +kernel) b7426
  have b7428 : edgeBlock 15 317 0 0 := fromChild (p := 1123) (by decide +kernel) b7427
  have b7429 : edgeBlock 15 317 0 1 := by decide +kernel
  have b7430 : edgeBlock 15 317 1 0 := joinBlocks b7428 b7429
  have b7431 : edgeBlock 15 317 1 2 := by decide +kernel
  have b7432 : edgeBlock 15 317 2 0 := joinBlocks b7430 b7431
  have b7433 : edgeBlock 15 317 1 4 := by decide +kernel
  have b7434 : edgeBlock 14 5653 5 0 := by decide +kernel
  have b7435 : edgeBlock 14 5653 5 32 := by decide +kernel
  have b7436 : edgeBlock 14 5653 6 0 := joinBlocks b7434 b7435
  have b7437 : edgeBlock 14 5653 6 64 := by decide +kernel
  have b7438 : edgeBlock 14 5653 7 0 := joinBlocks b7436 b7437
  have b7439 : edgeBlock 14 5653 7 128 := by decide +kernel
  exact ⟨b7432, b7433, b7438, b7439⟩

set_option maxHeartbeats 0 in
private theorem grp465 : edgeBlock 15 317 5 0 ∧ edgeBlock 15 317 5 32 := by
  have b7440 : edgeBlock 14 5653 8 0 := joinBlocks grp464.2.2.1 grp464.2.2.2
  have b7441 : edgeBlock 14 5653 8 256 := by decide +kernel
  have b7442 : edgeBlock 14 5653 9 0 := joinBlocks b7440 b7441
  have b7443 : edgeBlock 14 5653 9 512 := by decide +kernel
  have b7444 : edgeBlock 14 5653 10 0 := joinBlocks b7442 b7443
  have b7445 : passed 15 5653 := fromEdges (by decide +kernel) b7444
  have b7446 : edgeBlock 15 317 0 6 := fromChild (p := 5653) (by decide +kernel) b7445
  have b7447 : edgeBlock 15 317 0 7 := by decide +kernel
  have b7448 : edgeBlock 15 317 1 6 := joinBlocks b7446 b7447
  have b7449 : edgeBlock 15 317 2 4 := joinBlocks grp464.2.1 b7448
  have b7450 : edgeBlock 15 317 3 0 := joinBlocks grp464.1 b7449
  have b7451 : edgeBlock 15 317 3 8 := by decide +kernel
  have b7452 : edgeBlock 15 317 4 0 := joinBlocks b7450 b7451
  have b7453 : edgeBlock 15 317 4 16 := by decide +kernel
  have b7454 : edgeBlock 15 317 5 0 := joinBlocks b7452 b7453
  have b7455 : edgeBlock 15 317 5 32 := by decide +kernel
  exact ⟨b7454, b7455⟩

set_option maxHeartbeats 0 in
private theorem grp466 : seedBlock 1 148 := by
  have b7456 : edgeBlock 15 317 6 0 := joinBlocks grp465.1 grp465.2
  have b7457 : edgeBlock 15 317 6 64 := by decide +kernel
  have b7458 : edgeBlock 15 317 7 0 := joinBlocks b7456 b7457
  have b7459 : edgeBlock 15 317 7 128 := by decide +kernel
  have b7460 : edgeBlock 15 317 8 0 := joinBlocks b7458 b7459
  have b7461 : edgeBlock 15 317 8 256 := by decide +kernel
  have b7462 : edgeBlock 15 317 9 0 := joinBlocks b7460 b7461
  have b7463 : edgeBlock 15 317 9 512 := by decide +kernel
  have b7464 : edgeBlock 15 317 10 0 := joinBlocks b7462 b7463
  have b7465 : edgeBlock 15 317 10 1024 := by decide +kernel
  have b7466 : edgeBlock 15 317 11 0 := joinBlocks b7464 b7465
  have b7467 : edgeBlock 15 317 11 2048 := by decide +kernel
  have b7468 : edgeBlock 15 317 12 0 := joinBlocks b7466 b7467
  have b7469 : passed 16 317 := fromEdges (by decide +kernel) b7468
  have b7470 : seedBlock 0 149 := seedFromChild b7469
  have b7471 : seedBlock 1 148 := joinBlocks grp463.2.1 b7470
  exact b7471

set_option maxHeartbeats 0 in
private theorem grp467 : seedBlock 5 128 ∧ seedBlock 2 160 ∧ edgeBlock 15 347 0 0 ∧ edgeBlock 13 11383 7 0 ∧ edgeBlock 13 11383 7 128 := by
  have b7472 : seedBlock 1 150 := by decide +kernel
  have b7473 : seedBlock 2 148 := joinBlocks grp466 b7472
  have b7474 : seedBlock 3 144 := joinBlocks grp463.1 b7473
  have b7475 : seedBlock 3 152 := by decide +kernel
  have b7476 : seedBlock 4 144 := joinBlocks b7474 b7475
  have b7477 : seedBlock 5 128 := joinBlocks grp461.1 b7476
  have b7478 : seedBlock 2 160 := by decide +kernel
  have b7479 : edgeBlock 15 347 0 0 := by decide +kernel
  have b7480 : edgeBlock 13 11383 4 0 := by decide +kernel
  have b7481 : edgeBlock 13 11383 4 16 := by decide +kernel
  have b7482 : edgeBlock 13 11383 5 0 := joinBlocks b7480 b7481
  have b7483 : edgeBlock 13 11383 5 32 := by decide +kernel
  have b7484 : edgeBlock 13 11383 6 0 := joinBlocks b7482 b7483
  have b7485 : edgeBlock 13 11383 6 64 := by decide +kernel
  have b7486 : edgeBlock 13 11383 7 0 := joinBlocks b7484 b7485
  have b7487 : edgeBlock 13 11383 7 128 := by decide +kernel
  exact ⟨b7477, b7478, b7479, b7486, b7487⟩

set_option maxHeartbeats 0 in
private theorem grp468 : edgeBlock 14 3049 3 0 ∧ edgeBlock 14 3049 3 8 := by
  have b7488 : edgeBlock 13 11383 8 0 := joinBlocks grp467.2.2.2.1 grp467.2.2.2.2
  have b7489 : edgeBlock 13 11383 8 256 := by decide +kernel
  have b7490 : edgeBlock 13 11383 9 0 := joinBlocks b7488 b7489
  have b7491 : edgeBlock 13 11383 9 512 := by decide +kernel
  have b7492 : edgeBlock 13 11383 10 0 := joinBlocks b7490 b7491
  have b7493 : edgeBlock 13 11383 10 1024 := by decide +kernel
  have b7494 : edgeBlock 13 11383 11 0 := joinBlocks b7492 b7493
  have b7495 : passed 14 11383 := fromEdges (by decide +kernel) b7494
  have b7496 : edgeBlock 14 3049 0 0 := fromChild (p := 11383) (by decide +kernel) b7495
  have b7497 : edgeBlock 14 3049 0 1 := by decide +kernel
  have b7498 : edgeBlock 14 3049 1 0 := joinBlocks b7496 b7497
  have b7499 : edgeBlock 14 3049 1 2 := by decide +kernel
  have b7500 : edgeBlock 14 3049 2 0 := joinBlocks b7498 b7499
  have b7501 : edgeBlock 14 3049 2 4 := by decide +kernel
  have b7502 : edgeBlock 14 3049 3 0 := joinBlocks b7500 b7501
  have b7503 : edgeBlock 14 3049 3 8 := by decide +kernel
  exact ⟨b7502, b7503⟩

set_option maxHeartbeats 0 in
private theorem grp469 : passed 15 3049 := by
  have b7504 : edgeBlock 14 3049 4 0 := joinBlocks grp468.1 grp468.2
  have b7505 : edgeBlock 14 3049 4 16 := by decide +kernel
  have b7506 : edgeBlock 14 3049 5 0 := joinBlocks b7504 b7505
  have b7507 : edgeBlock 14 3049 5 32 := by decide +kernel
  have b7508 : edgeBlock 14 3049 6 0 := joinBlocks b7506 b7507
  have b7509 : edgeBlock 14 3049 6 64 := by decide +kernel
  have b7510 : edgeBlock 14 3049 7 0 := joinBlocks b7508 b7509
  have b7511 : edgeBlock 14 3049 7 128 := by decide +kernel
  have b7512 : edgeBlock 14 3049 8 0 := joinBlocks b7510 b7511
  have b7513 : edgeBlock 14 3049 8 256 := by decide +kernel
  have b7514 : edgeBlock 14 3049 9 0 := joinBlocks b7512 b7513
  have b7515 : edgeBlock 14 3049 9 512 := by decide +kernel
  have b7516 : edgeBlock 14 3049 10 0 := joinBlocks b7514 b7515
  have b7517 : edgeBlock 14 3049 10 1024 := by decide +kernel
  have b7518 : edgeBlock 14 3049 11 0 := joinBlocks b7516 b7517
  have b7519 : passed 15 3049 := fromEdges (by decide +kernel) b7518
  exact b7519

set_option maxHeartbeats 0 in
private theorem grp470 : edgeBlock 15 347 1 0 ∧ edgeBlock 15 347 0 2 ∧ edgeBlock 14 2423 8 0 := by
  have b7520 : edgeBlock 15 347 0 1 := fromChild (p := 3049) (by decide +kernel) grp469
  have b7521 : edgeBlock 15 347 1 0 := joinBlocks grp467.2.2.1 b7520
  have b7522 : edgeBlock 15 347 0 2 := by decide +kernel
  have b7523 : edgeBlock 14 2423 2 0 := by decide +kernel
  have b7524 : edgeBlock 14 2423 2 4 := by decide +kernel
  have b7525 : edgeBlock 14 2423 3 0 := joinBlocks b7523 b7524
  have b7526 : edgeBlock 14 2423 3 8 := by decide +kernel
  have b7527 : edgeBlock 14 2423 4 0 := joinBlocks b7525 b7526
  have b7528 : edgeBlock 14 2423 4 16 := by decide +kernel
  have b7529 : edgeBlock 14 2423 5 0 := joinBlocks b7527 b7528
  have b7530 : edgeBlock 14 2423 5 32 := by decide +kernel
  have b7531 : edgeBlock 14 2423 6 0 := joinBlocks b7529 b7530
  have b7532 : edgeBlock 14 2423 6 64 := by decide +kernel
  have b7533 : edgeBlock 14 2423 7 0 := joinBlocks b7531 b7532
  have b7534 : edgeBlock 14 2423 7 128 := by decide +kernel
  have b7535 : edgeBlock 14 2423 8 0 := joinBlocks b7533 b7534
  exact ⟨b7521, b7522, b7535⟩

set_option maxHeartbeats 0 in
private theorem grp471 : edgeBlock 15 347 5 0 := by
  have b7536 : edgeBlock 14 2423 8 256 := by decide +kernel
  have b7537 : edgeBlock 14 2423 9 0 := joinBlocks grp470.2.2 b7536
  have b7538 : edgeBlock 14 2423 9 512 := by decide +kernel
  have b7539 : edgeBlock 14 2423 10 0 := joinBlocks b7537 b7538
  have b7540 : edgeBlock 14 2423 10 1024 := by decide +kernel
  have b7541 : edgeBlock 14 2423 11 0 := joinBlocks b7539 b7540
  have b7542 : passed 15 2423 := fromEdges (by decide +kernel) b7541
  have b7543 : edgeBlock 15 347 0 3 := fromChild (p := 2423) (by decide +kernel) b7542
  have b7544 : edgeBlock 15 347 1 2 := joinBlocks grp470.2.1 b7543
  have b7545 : edgeBlock 15 347 2 0 := joinBlocks grp470.1 b7544
  have b7546 : edgeBlock 15 347 2 4 := by decide +kernel
  have b7547 : edgeBlock 15 347 3 0 := joinBlocks b7545 b7546
  have b7548 : edgeBlock 15 347 3 8 := by decide +kernel
  have b7549 : edgeBlock 15 347 4 0 := joinBlocks b7547 b7548
  have b7550 : edgeBlock 15 347 4 16 := by decide +kernel
  have b7551 : edgeBlock 15 347 5 0 := joinBlocks b7549 b7550
  exact b7551

set_option maxHeartbeats 0 in
private theorem grp472 : seedBlock 0 164 := by
  have b7552 : edgeBlock 15 347 5 32 := by decide +kernel
  have b7553 : edgeBlock 15 347 6 0 := joinBlocks grp471 b7552
  have b7554 : edgeBlock 15 347 6 64 := by decide +kernel
  have b7555 : edgeBlock 15 347 7 0 := joinBlocks b7553 b7554
  have b7556 : edgeBlock 15 347 7 128 := by decide +kernel
  have b7557 : edgeBlock 15 347 8 0 := joinBlocks b7555 b7556
  have b7558 : edgeBlock 15 347 8 256 := by decide +kernel
  have b7559 : edgeBlock 15 347 9 0 := joinBlocks b7557 b7558
  have b7560 : edgeBlock 15 347 9 512 := by decide +kernel
  have b7561 : edgeBlock 15 347 10 0 := joinBlocks b7559 b7560
  have b7562 : edgeBlock 15 347 10 1024 := by decide +kernel
  have b7563 : edgeBlock 15 347 11 0 := joinBlocks b7561 b7562
  have b7564 : edgeBlock 15 347 11 2048 := by decide +kernel
  have b7565 : edgeBlock 15 347 12 0 := joinBlocks b7563 b7564
  have b7566 : passed 16 347 := fromEdges (by decide +kernel) b7565
  have b7567 : seedBlock 0 164 := seedFromChild b7566
  exact b7567

set_option maxHeartbeats 0 in
private theorem grp473 : seedBlock 3 160 ∧ seedBlock 2 168 ∧ seedBlock 1 172 ∧ edgeBlock 15 367 6 0 := by
  have b7568 : seedBlock 0 165 := by decide +kernel
  have b7569 : seedBlock 1 164 := joinBlocks grp472 b7568
  have b7570 : seedBlock 1 166 := by decide +kernel
  have b7571 : seedBlock 2 164 := joinBlocks b7569 b7570
  have b7572 : seedBlock 3 160 := joinBlocks grp467.2.1 b7571
  have b7573 : seedBlock 2 168 := by decide +kernel
  have b7574 : seedBlock 1 172 := by decide +kernel
  have b7575 : edgeBlock 15 367 2 0 := by decide +kernel
  have b7576 : edgeBlock 15 367 2 4 := by decide +kernel
  have b7577 : edgeBlock 15 367 3 0 := joinBlocks b7575 b7576
  have b7578 : edgeBlock 15 367 3 8 := by decide +kernel
  have b7579 : edgeBlock 15 367 4 0 := joinBlocks b7577 b7578
  have b7580 : edgeBlock 15 367 4 16 := by decide +kernel
  have b7581 : edgeBlock 15 367 5 0 := joinBlocks b7579 b7580
  have b7582 : edgeBlock 15 367 5 32 := by decide +kernel
  have b7583 : edgeBlock 15 367 6 0 := joinBlocks b7581 b7582
  exact ⟨b7572, b7573, b7574, b7583⟩

set_option maxHeartbeats 0 in
private theorem grp474 : seedBlock 1 174 := by
  have b7584 : edgeBlock 15 367 6 64 := by decide +kernel
  have b7585 : edgeBlock 15 367 7 0 := joinBlocks grp473.2.2.2 b7584
  have b7586 : edgeBlock 15 367 7 128 := by decide +kernel
  have b7587 : edgeBlock 15 367 8 0 := joinBlocks b7585 b7586
  have b7588 : edgeBlock 15 367 8 256 := by decide +kernel
  have b7589 : edgeBlock 15 367 9 0 := joinBlocks b7587 b7588
  have b7590 : edgeBlock 15 367 9 512 := by decide +kernel
  have b7591 : edgeBlock 15 367 10 0 := joinBlocks b7589 b7590
  have b7592 : edgeBlock 15 367 10 1024 := by decide +kernel
  have b7593 : edgeBlock 15 367 11 0 := joinBlocks b7591 b7592
  have b7594 : edgeBlock 15 367 11 2048 := by decide +kernel
  have b7595 : edgeBlock 15 367 12 0 := joinBlocks b7593 b7594
  have b7596 : passed 16 367 := fromEdges (by decide +kernel) b7595
  have b7597 : seedBlock 0 174 := seedFromChild b7596
  have b7598 : seedBlock 0 175 := by decide +kernel
  have b7599 : seedBlock 1 174 := joinBlocks b7597 b7598
  exact b7599

set_option maxHeartbeats 0 in
private theorem grp475 : seedBlock 4 160 ∧ seedBlock 2 176 ∧ edgeBlock 14 1847 0 0 ∧ edgeBlock 14 1847 0 1 := by
  have b7600 : seedBlock 2 172 := joinBlocks grp473.2.2.1 grp474
  have b7601 : seedBlock 3 168 := joinBlocks grp473.2.1 b7600
  have b7602 : seedBlock 4 160 := joinBlocks grp473.1 b7601
  have b7603 : seedBlock 2 176 := by decide +kernel
  have b7604 : edgeBlock 13 12809 7 0 := by decide +kernel
  have b7605 : edgeBlock 13 12809 7 128 := by decide +kernel
  have b7606 : edgeBlock 13 12809 8 0 := joinBlocks b7604 b7605
  have b7607 : edgeBlock 13 12809 8 256 := by decide +kernel
  have b7608 : edgeBlock 13 12809 9 0 := joinBlocks b7606 b7607
  have b7609 : edgeBlock 13 12809 9 512 := by decide +kernel
  have b7610 : edgeBlock 13 12809 10 0 := joinBlocks b7608 b7609
  have b7611 : edgeBlock 13 12809 10 1024 := by decide +kernel
  have b7612 : edgeBlock 13 12809 11 0 := joinBlocks b7610 b7611
  have b7613 : passed 14 12809 := fromEdges (by decide +kernel) b7612
  have b7614 : edgeBlock 14 1847 0 0 := fromChild (p := 12809) (by decide +kernel) b7613
  have b7615 : edgeBlock 14 1847 0 1 := by decide +kernel
  exact ⟨b7602, b7603, b7614, b7615⟩

set_option maxHeartbeats 0 in
private theorem grp476 : edgeBlock 14 1847 8 0 ∧ edgeBlock 14 1847 8 256 := by
  have b7616 : edgeBlock 14 1847 1 0 := joinBlocks grp475.2.2.1 grp475.2.2.2
  have b7617 : edgeBlock 14 1847 1 2 := by decide +kernel
  have b7618 : edgeBlock 14 1847 2 0 := joinBlocks b7616 b7617
  have b7619 : edgeBlock 14 1847 2 4 := by decide +kernel
  have b7620 : edgeBlock 14 1847 3 0 := joinBlocks b7618 b7619
  have b7621 : edgeBlock 14 1847 3 8 := by decide +kernel
  have b7622 : edgeBlock 14 1847 4 0 := joinBlocks b7620 b7621
  have b7623 : edgeBlock 14 1847 4 16 := by decide +kernel
  have b7624 : edgeBlock 14 1847 5 0 := joinBlocks b7622 b7623
  have b7625 : edgeBlock 14 1847 5 32 := by decide +kernel
  have b7626 : edgeBlock 14 1847 6 0 := joinBlocks b7624 b7625
  have b7627 : edgeBlock 14 1847 6 64 := by decide +kernel
  have b7628 : edgeBlock 14 1847 7 0 := joinBlocks b7626 b7627
  have b7629 : edgeBlock 14 1847 7 128 := by decide +kernel
  have b7630 : edgeBlock 14 1847 8 0 := joinBlocks b7628 b7629
  have b7631 : edgeBlock 14 1847 8 256 := by decide +kernel
  exact ⟨b7630, b7631⟩

set_option maxHeartbeats 0 in
private theorem grp477 : edgeBlock 15 379 2 0 ∧ edgeBlock 15 379 1 4 ∧ edgeBlock 15 379 0 6 ∧ edgeBlock 15 379 0 7 := by
  have b7632 : edgeBlock 14 1847 9 0 := joinBlocks grp476.1 grp476.2
  have b7633 : edgeBlock 14 1847 9 512 := by decide +kernel
  have b7634 : edgeBlock 14 1847 10 0 := joinBlocks b7632 b7633
  have b7635 : edgeBlock 14 1847 10 1024 := by decide +kernel
  have b7636 : edgeBlock 14 1847 11 0 := joinBlocks b7634 b7635
  have b7637 : edgeBlock 14 1847 11 2048 := by decide +kernel
  have b7638 : edgeBlock 14 1847 12 0 := joinBlocks b7636 b7637
  have b7639 : passed 15 1847 := fromEdges (by decide +kernel) b7638
  have b7640 : edgeBlock 15 379 0 0 := fromChild (p := 1847) (by decide +kernel) b7639
  have b7641 : edgeBlock 15 379 0 1 := by decide +kernel
  have b7642 : edgeBlock 15 379 1 0 := joinBlocks b7640 b7641
  have b7643 : edgeBlock 15 379 1 2 := by decide +kernel
  have b7644 : edgeBlock 15 379 2 0 := joinBlocks b7642 b7643
  have b7645 : edgeBlock 15 379 1 4 := by decide +kernel
  have b7646 : edgeBlock 15 379 0 6 := by decide +kernel
  have b7647 : edgeBlock 15 379 0 7 := fromChild (p := 4231) (by decide +kernel) grp235.1
  exact ⟨b7644, b7645, b7646, b7647⟩

set_option maxHeartbeats 0 in
private theorem grp478 : edgeBlock 15 379 9 0 ∧ edgeBlock 15 379 9 512 := by
  have b7648 : edgeBlock 15 379 1 6 := joinBlocks grp477.2.2.1 grp477.2.2.2
  have b7649 : edgeBlock 15 379 2 4 := joinBlocks grp477.2.1 b7648
  have b7650 : edgeBlock 15 379 3 0 := joinBlocks grp477.1 b7649
  have b7651 : edgeBlock 15 379 3 8 := by decide +kernel
  have b7652 : edgeBlock 15 379 4 0 := joinBlocks b7650 b7651
  have b7653 : edgeBlock 15 379 4 16 := by decide +kernel
  have b7654 : edgeBlock 15 379 5 0 := joinBlocks b7652 b7653
  have b7655 : edgeBlock 15 379 5 32 := by decide +kernel
  have b7656 : edgeBlock 15 379 6 0 := joinBlocks b7654 b7655
  have b7657 : edgeBlock 15 379 6 64 := by decide +kernel
  have b7658 : edgeBlock 15 379 7 0 := joinBlocks b7656 b7657
  have b7659 : edgeBlock 15 379 7 128 := by decide +kernel
  have b7660 : edgeBlock 15 379 8 0 := joinBlocks b7658 b7659
  have b7661 : edgeBlock 15 379 8 256 := by decide +kernel
  have b7662 : edgeBlock 15 379 9 0 := joinBlocks b7660 b7661
  have b7663 : edgeBlock 15 379 9 512 := by decide +kernel
  exact ⟨b7662, b7663⟩

set_option maxHeartbeats 0 in
private theorem grp479 : seedBlock 3 176 ∧ seedBlock 0 184 ∧ edgeBlock 13 6659 3 0 := by
  have b7664 : edgeBlock 15 379 10 0 := joinBlocks grp478.1 grp478.2
  have b7665 : edgeBlock 15 379 10 1024 := by decide +kernel
  have b7666 : edgeBlock 15 379 11 0 := joinBlocks b7664 b7665
  have b7667 : edgeBlock 15 379 11 2048 := by decide +kernel
  have b7668 : edgeBlock 15 379 12 0 := joinBlocks b7666 b7667
  have b7669 : passed 16 379 := fromEdges (by decide +kernel) b7668
  have b7670 : seedBlock 0 180 := seedFromChild b7669
  have b7671 : seedBlock 0 181 := by decide +kernel
  have b7672 : seedBlock 1 180 := joinBlocks b7670 b7671
  have b7673 : seedBlock 1 182 := by decide +kernel
  have b7674 : seedBlock 2 180 := joinBlocks b7672 b7673
  have b7675 : seedBlock 3 176 := joinBlocks grp475.2.1 b7674
  have b7676 : seedBlock 0 184 := by decide +kernel
  have b7677 : edgeBlock 13 6659 2 0 := by decide +kernel
  have b7678 : edgeBlock 13 6659 2 4 := by decide +kernel
  have b7679 : edgeBlock 13 6659 3 0 := joinBlocks b7677 b7678
  exact ⟨b7675, b7676, b7679⟩

set_option maxHeartbeats 0 in
private theorem grp480 : edgeBlock 13 6659 11 0 := by
  have b7680 : edgeBlock 13 6659 3 8 := by decide +kernel
  have b7681 : edgeBlock 13 6659 4 0 := joinBlocks grp479.2.2 b7680
  have b7682 : edgeBlock 13 6659 4 16 := by decide +kernel
  have b7683 : edgeBlock 13 6659 5 0 := joinBlocks b7681 b7682
  have b7684 : edgeBlock 13 6659 5 32 := by decide +kernel
  have b7685 : edgeBlock 13 6659 6 0 := joinBlocks b7683 b7684
  have b7686 : edgeBlock 13 6659 6 64 := by decide +kernel
  have b7687 : edgeBlock 13 6659 7 0 := joinBlocks b7685 b7686
  have b7688 : edgeBlock 13 6659 7 128 := by decide +kernel
  have b7689 : edgeBlock 13 6659 8 0 := joinBlocks b7687 b7688
  have b7690 : edgeBlock 13 6659 8 256 := by decide +kernel
  have b7691 : edgeBlock 13 6659 9 0 := joinBlocks b7689 b7690
  have b7692 : edgeBlock 13 6659 9 512 := by decide +kernel
  have b7693 : edgeBlock 13 6659 10 0 := joinBlocks b7691 b7692
  have b7694 : edgeBlock 13 6659 10 1024 := by decide +kernel
  have b7695 : edgeBlock 13 6659 11 0 := joinBlocks b7693 b7694
  exact b7695

set_option maxHeartbeats 0 in
private theorem grp481 : edgeBlock 14 1231 6 0 := by
  have b7696 : edgeBlock 13 6659 11 2048 := by decide +kernel
  have b7697 : edgeBlock 13 6659 12 0 := joinBlocks grp480 b7696
  have b7698 : passed 14 6659 := fromEdges (by decide +kernel) b7697
  have b7699 : edgeBlock 14 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b7698
  have b7700 : edgeBlock 14 1231 0 1 := by decide +kernel
  have b7701 : edgeBlock 14 1231 1 0 := joinBlocks b7699 b7700
  have b7702 : edgeBlock 14 1231 1 2 := by decide +kernel
  have b7703 : edgeBlock 14 1231 2 0 := joinBlocks b7701 b7702
  have b7704 : edgeBlock 14 1231 2 4 := by decide +kernel
  have b7705 : edgeBlock 14 1231 3 0 := joinBlocks b7703 b7704
  have b7706 : edgeBlock 14 1231 3 8 := by decide +kernel
  have b7707 : edgeBlock 14 1231 4 0 := joinBlocks b7705 b7706
  have b7708 : edgeBlock 14 1231 4 16 := by decide +kernel
  have b7709 : edgeBlock 14 1231 5 0 := joinBlocks b7707 b7708
  have b7710 : edgeBlock 14 1231 5 32 := by decide +kernel
  have b7711 : edgeBlock 14 1231 6 0 := joinBlocks b7709 b7710
  exact b7711

set_option maxHeartbeats 0 in
private theorem grp482 : edgeBlock 15 389 1 0 := by
  have b7712 : edgeBlock 14 1231 6 64 := by decide +kernel
  have b7713 : edgeBlock 14 1231 7 0 := joinBlocks grp481 b7712
  have b7714 : edgeBlock 14 1231 7 128 := by decide +kernel
  have b7715 : edgeBlock 14 1231 8 0 := joinBlocks b7713 b7714
  have b7716 : edgeBlock 14 1231 8 256 := by decide +kernel
  have b7717 : edgeBlock 14 1231 9 0 := joinBlocks b7715 b7716
  have b7718 : edgeBlock 14 1231 9 512 := by decide +kernel
  have b7719 : edgeBlock 14 1231 10 0 := joinBlocks b7717 b7718
  have b7720 : edgeBlock 14 1231 10 1024 := by decide +kernel
  have b7721 : edgeBlock 14 1231 11 0 := joinBlocks b7719 b7720
  have b7722 : edgeBlock 14 1231 11 2048 := by decide +kernel
  have b7723 : edgeBlock 14 1231 12 0 := joinBlocks b7721 b7722
  have b7724 : passed 15 1231 := fromEdges (by decide +kernel) b7723
  have b7725 : edgeBlock 15 389 0 0 := fromChild (p := 1231) (by decide +kernel) b7724
  have b7726 : edgeBlock 15 389 0 1 := by decide +kernel
  have b7727 : edgeBlock 15 389 1 0 := joinBlocks b7725 b7726
  exact b7727

set_option maxHeartbeats 0 in
private theorem grp483 : edgeBlock 15 389 8 0 := by
  have b7728 : edgeBlock 15 389 1 2 := by decide +kernel
  have b7729 : edgeBlock 15 389 2 0 := joinBlocks grp482 b7728
  have b7730 : edgeBlock 15 389 1 4 := by decide +kernel
  have b7731 : edgeBlock 15 389 1 6 := by decide +kernel
  have b7732 : edgeBlock 15 389 2 4 := joinBlocks b7730 b7731
  have b7733 : edgeBlock 15 389 3 0 := joinBlocks b7729 b7732
  have b7734 : edgeBlock 15 389 3 8 := by decide +kernel
  have b7735 : edgeBlock 15 389 4 0 := joinBlocks b7733 b7734
  have b7736 : edgeBlock 15 389 4 16 := by decide +kernel
  have b7737 : edgeBlock 15 389 5 0 := joinBlocks b7735 b7736
  have b7738 : edgeBlock 15 389 5 32 := by decide +kernel
  have b7739 : edgeBlock 15 389 6 0 := joinBlocks b7737 b7738
  have b7740 : edgeBlock 15 389 6 64 := by decide +kernel
  have b7741 : edgeBlock 15 389 7 0 := joinBlocks b7739 b7740
  have b7742 : edgeBlock 15 389 7 128 := by decide +kernel
  have b7743 : edgeBlock 15 389 8 0 := joinBlocks b7741 b7742
  exact b7743

set_option maxHeartbeats 0 in
private theorem grp484 : seedBlock 2 184 ∧ seedBlock 0 188 ∧ edgeBlock 15 397 4 0 ∧ edgeBlock 15 397 4 16 := by
  have b7744 : edgeBlock 15 389 8 256 := by decide +kernel
  have b7745 : edgeBlock 15 389 9 0 := joinBlocks grp483 b7744
  have b7746 : edgeBlock 15 389 9 512 := by decide +kernel
  have b7747 : edgeBlock 15 389 10 0 := joinBlocks b7745 b7746
  have b7748 : edgeBlock 15 389 10 1024 := by decide +kernel
  have b7749 : edgeBlock 15 389 11 0 := joinBlocks b7747 b7748
  have b7750 : edgeBlock 15 389 11 2048 := by decide +kernel
  have b7751 : edgeBlock 15 389 12 0 := joinBlocks b7749 b7750
  have b7752 : passed 16 389 := fromEdges (by decide +kernel) b7751
  have b7753 : seedBlock 0 185 := seedFromChild b7752
  have b7754 : seedBlock 1 184 := joinBlocks grp479.2.1 b7753
  have b7755 : seedBlock 1 186 := by decide +kernel
  have b7756 : seedBlock 2 184 := joinBlocks b7754 b7755
  have b7757 : seedBlock 0 188 := by decide +kernel
  have b7758 : edgeBlock 15 397 4 0 := by decide +kernel
  have b7759 : edgeBlock 15 397 4 16 := by decide +kernel
  exact ⟨b7756, b7757, b7758, b7759⟩

set_option maxHeartbeats 0 in
private theorem grp485 : passed 16 397 := by
  have b7760 : edgeBlock 15 397 5 0 := joinBlocks grp484.2.2.1 grp484.2.2.2
  have b7761 : edgeBlock 15 397 5 32 := by decide +kernel
  have b7762 : edgeBlock 15 397 6 0 := joinBlocks b7760 b7761
  have b7763 : edgeBlock 15 397 6 64 := by decide +kernel
  have b7764 : edgeBlock 15 397 7 0 := joinBlocks b7762 b7763
  have b7765 : edgeBlock 15 397 7 128 := by decide +kernel
  have b7766 : edgeBlock 15 397 8 0 := joinBlocks b7764 b7765
  have b7767 : edgeBlock 15 397 8 256 := by decide +kernel
  have b7768 : edgeBlock 15 397 9 0 := joinBlocks b7766 b7767
  have b7769 : edgeBlock 15 397 9 512 := by decide +kernel
  have b7770 : edgeBlock 15 397 10 0 := joinBlocks b7768 b7769
  have b7771 : edgeBlock 15 397 10 1024 := by decide +kernel
  have b7772 : edgeBlock 15 397 11 0 := joinBlocks b7770 b7771
  have b7773 : edgeBlock 15 397 11 2048 := by decide +kernel
  have b7774 : edgeBlock 15 397 12 0 := joinBlocks b7772 b7773
  have b7775 : passed 16 397 := fromEdges (by decide +kernel) b7774
  exact b7775

set_option maxHeartbeats 0 in
private theorem grp486 : seedBlock 1 188 ∧ seedBlock 0 190 ∧ edgeBlock 15 401 9 0 := by
  have b7776 : seedBlock 0 189 := seedFromChild grp485
  have b7777 : seedBlock 1 188 := joinBlocks grp484.2.1 b7776
  have b7778 : seedBlock 0 190 := by decide +kernel
  have b7779 : edgeBlock 15 401 3 0 := by decide +kernel
  have b7780 : edgeBlock 15 401 3 8 := by decide +kernel
  have b7781 : edgeBlock 15 401 4 0 := joinBlocks b7779 b7780
  have b7782 : edgeBlock 15 401 4 16 := by decide +kernel
  have b7783 : edgeBlock 15 401 5 0 := joinBlocks b7781 b7782
  have b7784 : edgeBlock 15 401 5 32 := by decide +kernel
  have b7785 : edgeBlock 15 401 6 0 := joinBlocks b7783 b7784
  have b7786 : edgeBlock 15 401 6 64 := by decide +kernel
  have b7787 : edgeBlock 15 401 7 0 := joinBlocks b7785 b7786
  have b7788 : edgeBlock 15 401 7 128 := by decide +kernel
  have b7789 : edgeBlock 15 401 8 0 := joinBlocks b7787 b7788
  have b7790 : edgeBlock 15 401 8 256 := by decide +kernel
  have b7791 : edgeBlock 15 401 9 0 := joinBlocks b7789 b7790
  exact ⟨b7777, b7778, b7791⟩

set_option maxHeartbeats 0 in
private theorem grp487 : seedBlock 6 128 ∧ seedBlock 3 192 ∧ edgeBlock 15 419 0 0 := by
  have b7792 : edgeBlock 15 401 9 512 := by decide +kernel
  have b7793 : edgeBlock 15 401 10 0 := joinBlocks grp486.2.2 b7792
  have b7794 : edgeBlock 15 401 10 1024 := by decide +kernel
  have b7795 : edgeBlock 15 401 11 0 := joinBlocks b7793 b7794
  have b7796 : edgeBlock 15 401 11 2048 := by decide +kernel
  have b7797 : edgeBlock 15 401 12 0 := joinBlocks b7795 b7796
  have b7798 : passed 16 401 := fromEdges (by decide +kernel) b7797
  have b7799 : seedBlock 0 191 := seedFromChild b7798
  have b7800 : seedBlock 1 190 := joinBlocks grp486.2.1 b7799
  have b7801 : seedBlock 2 188 := joinBlocks grp486.1 b7800
  have b7802 : seedBlock 3 184 := joinBlocks grp484.1 b7801
  have b7803 : seedBlock 4 176 := joinBlocks grp479.1 b7802
  have b7804 : seedBlock 5 160 := joinBlocks grp475.1 b7803
  have b7805 : seedBlock 6 128 := joinBlocks grp467.1 b7804
  have b7806 : seedBlock 3 192 := by decide +kernel
  have b7807 : edgeBlock 15 419 0 0 := by decide +kernel
  exact ⟨b7805, b7806, b7807⟩

set_option maxHeartbeats 0 in
private theorem grp488 : edgeBlock 13 8539 9 0 ∧ edgeBlock 13 8539 9 512 := by
  have b7808 : edgeBlock 13 8539 2 0 := by decide +kernel
  have b7809 : edgeBlock 13 8539 2 4 := by decide +kernel
  have b7810 : edgeBlock 13 8539 3 0 := joinBlocks b7808 b7809
  have b7811 : edgeBlock 13 8539 3 8 := by decide +kernel
  have b7812 : edgeBlock 13 8539 4 0 := joinBlocks b7810 b7811
  have b7813 : edgeBlock 13 8539 4 16 := by decide +kernel
  have b7814 : edgeBlock 13 8539 5 0 := joinBlocks b7812 b7813
  have b7815 : edgeBlock 13 8539 5 32 := by decide +kernel
  have b7816 : edgeBlock 13 8539 6 0 := joinBlocks b7814 b7815
  have b7817 : edgeBlock 13 8539 6 64 := by decide +kernel
  have b7818 : edgeBlock 13 8539 7 0 := joinBlocks b7816 b7817
  have b7819 : edgeBlock 13 8539 7 128 := by decide +kernel
  have b7820 : edgeBlock 13 8539 8 0 := joinBlocks b7818 b7819
  have b7821 : edgeBlock 13 8539 8 256 := by decide +kernel
  have b7822 : edgeBlock 13 8539 9 0 := joinBlocks b7820 b7821
  have b7823 : edgeBlock 13 8539 9 512 := by decide +kernel
  exact ⟨b7822, b7823⟩

set_option maxHeartbeats 0 in
private theorem grp489 : edgeBlock 14 2797 5 0 ∧ edgeBlock 14 2797 5 32 := by
  have b7824 : edgeBlock 13 8539 10 0 := joinBlocks grp488.1 grp488.2
  have b7825 : edgeBlock 13 8539 10 1024 := by decide +kernel
  have b7826 : edgeBlock 13 8539 11 0 := joinBlocks b7824 b7825
  have b7827 : passed 14 8539 := fromEdges (by decide +kernel) b7826
  have b7828 : edgeBlock 14 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b7827
  have b7829 : edgeBlock 14 2797 0 1 := by decide +kernel
  have b7830 : edgeBlock 14 2797 1 0 := joinBlocks b7828 b7829
  have b7831 : edgeBlock 14 2797 1 2 := by decide +kernel
  have b7832 : edgeBlock 14 2797 2 0 := joinBlocks b7830 b7831
  have b7833 : edgeBlock 14 2797 2 4 := by decide +kernel
  have b7834 : edgeBlock 14 2797 3 0 := joinBlocks b7832 b7833
  have b7835 : edgeBlock 14 2797 3 8 := by decide +kernel
  have b7836 : edgeBlock 14 2797 4 0 := joinBlocks b7834 b7835
  have b7837 : edgeBlock 14 2797 4 16 := by decide +kernel
  have b7838 : edgeBlock 14 2797 5 0 := joinBlocks b7836 b7837
  have b7839 : edgeBlock 14 2797 5 32 := by decide +kernel
  exact ⟨b7838, b7839⟩

set_option maxHeartbeats 0 in
private theorem grp490 : edgeBlock 15 419 2 0 := by
  have b7840 : edgeBlock 14 2797 6 0 := joinBlocks grp489.1 grp489.2
  have b7841 : edgeBlock 14 2797 6 64 := by decide +kernel
  have b7842 : edgeBlock 14 2797 7 0 := joinBlocks b7840 b7841
  have b7843 : edgeBlock 14 2797 7 128 := by decide +kernel
  have b7844 : edgeBlock 14 2797 8 0 := joinBlocks b7842 b7843
  have b7845 : edgeBlock 14 2797 8 256 := by decide +kernel
  have b7846 : edgeBlock 14 2797 9 0 := joinBlocks b7844 b7845
  have b7847 : edgeBlock 14 2797 9 512 := by decide +kernel
  have b7848 : edgeBlock 14 2797 10 0 := joinBlocks b7846 b7847
  have b7849 : edgeBlock 14 2797 10 1024 := by decide +kernel
  have b7850 : edgeBlock 14 2797 11 0 := joinBlocks b7848 b7849
  have b7851 : passed 15 2797 := fromEdges (by decide +kernel) b7850
  have b7852 : edgeBlock 15 419 0 1 := fromChild (p := 2797) (by decide +kernel) b7851
  have b7853 : edgeBlock 15 419 1 0 := joinBlocks grp487.2.2 b7852
  have b7854 : edgeBlock 15 419 1 2 := by decide +kernel
  have b7855 : edgeBlock 15 419 2 0 := joinBlocks b7853 b7854
  exact b7855

set_option maxHeartbeats 0 in
private theorem grp491 : edgeBlock 15 419 10 0 := by
  have b7856 : edgeBlock 15 419 2 4 := by decide +kernel
  have b7857 : edgeBlock 15 419 3 0 := joinBlocks grp490 b7856
  have b7858 : edgeBlock 15 419 3 8 := by decide +kernel
  have b7859 : edgeBlock 15 419 4 0 := joinBlocks b7857 b7858
  have b7860 : edgeBlock 15 419 4 16 := by decide +kernel
  have b7861 : edgeBlock 15 419 5 0 := joinBlocks b7859 b7860
  have b7862 : edgeBlock 15 419 5 32 := by decide +kernel
  have b7863 : edgeBlock 15 419 6 0 := joinBlocks b7861 b7862
  have b7864 : edgeBlock 15 419 6 64 := by decide +kernel
  have b7865 : edgeBlock 15 419 7 0 := joinBlocks b7863 b7864
  have b7866 : edgeBlock 15 419 7 128 := by decide +kernel
  have b7867 : edgeBlock 15 419 8 0 := joinBlocks b7865 b7866
  have b7868 : edgeBlock 15 419 8 256 := by decide +kernel
  have b7869 : edgeBlock 15 419 9 0 := joinBlocks b7867 b7868
  have b7870 : edgeBlock 15 419 9 512 := by decide +kernel
  have b7871 : edgeBlock 15 419 10 0 := joinBlocks b7869 b7870
  exact b7871

set_option maxHeartbeats 0 in
private theorem grp492 : seedBlock 4 192 ∧ seedBlock 1 208 ∧ edgeBlock 15 439 6 0 ∧ edgeBlock 15 439 6 64 := by
  have b7872 : edgeBlock 15 419 10 1024 := by decide +kernel
  have b7873 : edgeBlock 15 419 11 0 := joinBlocks grp491 b7872
  have b7874 : edgeBlock 15 419 11 2048 := by decide +kernel
  have b7875 : edgeBlock 15 419 12 0 := joinBlocks b7873 b7874
  have b7876 : passed 16 419 := fromEdges (by decide +kernel) b7875
  have b7877 : seedBlock 0 200 := seedFromChild b7876
  have b7878 : seedBlock 0 201 := by decide +kernel
  have b7879 : seedBlock 1 200 := joinBlocks b7877 b7878
  have b7880 : seedBlock 1 202 := by decide +kernel
  have b7881 : seedBlock 2 200 := joinBlocks b7879 b7880
  have b7882 : seedBlock 2 204 := by decide +kernel
  have b7883 : seedBlock 3 200 := joinBlocks b7881 b7882
  have b7884 : seedBlock 4 192 := joinBlocks grp487.2.1 b7883
  have b7885 : seedBlock 1 208 := by decide +kernel
  have b7886 : edgeBlock 15 439 6 0 := by decide +kernel
  have b7887 : edgeBlock 15 439 6 64 := by decide +kernel
  exact ⟨b7884, b7885, b7886, b7887⟩

set_option maxHeartbeats 0 in
private theorem grp493 : seedBlock 2 208 := by
  have b7888 : edgeBlock 15 439 7 0 := joinBlocks grp492.2.2.1 grp492.2.2.2
  have b7889 : edgeBlock 15 439 7 128 := by decide +kernel
  have b7890 : edgeBlock 15 439 8 0 := joinBlocks b7888 b7889
  have b7891 : edgeBlock 15 439 8 256 := by decide +kernel
  have b7892 : edgeBlock 15 439 9 0 := joinBlocks b7890 b7891
  have b7893 : edgeBlock 15 439 9 512 := by decide +kernel
  have b7894 : edgeBlock 15 439 10 0 := joinBlocks b7892 b7893
  have b7895 : edgeBlock 15 439 10 1024 := by decide +kernel
  have b7896 : edgeBlock 15 439 11 0 := joinBlocks b7894 b7895
  have b7897 : edgeBlock 15 439 11 2048 := by decide +kernel
  have b7898 : edgeBlock 15 439 12 0 := joinBlocks b7896 b7897
  have b7899 : passed 16 439 := fromEdges (by decide +kernel) b7898
  have b7900 : seedBlock 0 210 := seedFromChild b7899
  have b7901 : seedBlock 0 211 := by decide +kernel
  have b7902 : seedBlock 1 210 := joinBlocks b7900 b7901
  have b7903 : seedBlock 2 208 := joinBlocks grp492.2.1 b7902
  exact b7903

set_option maxHeartbeats 0 in
private theorem grp494 : seedBlock 3 208 ∧ seedBlock 1 216 ∧ seedBlock 0 218 ∧ edgeBlock 15 457 9 0 ∧ edgeBlock 15 457 9 512 := by
  have b7904 : seedBlock 2 212 := by decide +kernel
  have b7905 : seedBlock 3 208 := joinBlocks grp493 b7904
  have b7906 : seedBlock 1 216 := by decide +kernel
  have b7907 : seedBlock 0 218 := by decide +kernel
  have b7908 : edgeBlock 15 457 4 0 := by decide +kernel
  have b7909 : edgeBlock 15 457 4 16 := by decide +kernel
  have b7910 : edgeBlock 15 457 5 0 := joinBlocks b7908 b7909
  have b7911 : edgeBlock 15 457 5 32 := by decide +kernel
  have b7912 : edgeBlock 15 457 6 0 := joinBlocks b7910 b7911
  have b7913 : edgeBlock 15 457 6 64 := by decide +kernel
  have b7914 : edgeBlock 15 457 7 0 := joinBlocks b7912 b7913
  have b7915 : edgeBlock 15 457 7 128 := by decide +kernel
  have b7916 : edgeBlock 15 457 8 0 := joinBlocks b7914 b7915
  have b7917 : edgeBlock 15 457 8 256 := by decide +kernel
  have b7918 : edgeBlock 15 457 9 0 := joinBlocks b7916 b7917
  have b7919 : edgeBlock 15 457 9 512 := by decide +kernel
  exact ⟨b7905, b7906, b7907, b7918, b7919⟩

set_option maxHeartbeats 0 in
private theorem grp495 : seedBlock 5 192 ∧ edgeBlock 15 467 1 0 ∧ edgeBlock 15 467 0 2 ∧ edgeBlock 14 4357 8 0 := by
  have b7920 : edgeBlock 15 457 10 0 := joinBlocks grp494.2.2.2.1 grp494.2.2.2.2
  have b7921 : edgeBlock 15 457 10 1024 := by decide +kernel
  have b7922 : edgeBlock 15 457 11 0 := joinBlocks b7920 b7921
  have b7923 : edgeBlock 15 457 11 2048 := by decide +kernel
  have b7924 : edgeBlock 15 457 12 0 := joinBlocks b7922 b7923
  have b7925 : passed 16 457 := fromEdges (by decide +kernel) b7924
  have b7926 : seedBlock 0 219 := seedFromChild b7925
  have b7927 : seedBlock 1 218 := joinBlocks grp494.2.2.1 b7926
  have b7928 : seedBlock 2 216 := joinBlocks grp494.2.1 b7927
  have b7929 : seedBlock 2 220 := by decide +kernel
  have b7930 : seedBlock 3 216 := joinBlocks b7928 b7929
  have b7931 : seedBlock 4 208 := joinBlocks grp494.1 b7930
  have b7932 : seedBlock 5 192 := joinBlocks grp492.1 b7931
  have b7933 : edgeBlock 15 467 1 0 := by decide +kernel
  have b7934 : edgeBlock 15 467 0 2 := by decide +kernel
  have b7935 : edgeBlock 14 4357 8 0 := by decide +kernel
  exact ⟨b7932, b7933, b7934, b7935⟩

set_option maxHeartbeats 0 in
private theorem grp496 : edgeBlock 15 467 6 0 := by
  have b7936 : edgeBlock 14 4357 8 256 := by decide +kernel
  have b7937 : edgeBlock 14 4357 9 0 := joinBlocks grp495.2.2.2 b7936
  have b7938 : edgeBlock 14 4357 9 512 := by decide +kernel
  have b7939 : edgeBlock 14 4357 10 0 := joinBlocks b7937 b7938
  have b7940 : passed 15 4357 := fromEdges (by decide +kernel) b7939
  have b7941 : edgeBlock 15 467 0 3 := fromChild (p := 4357) (by decide +kernel) b7940
  have b7942 : edgeBlock 15 467 1 2 := joinBlocks grp495.2.2.1 b7941
  have b7943 : edgeBlock 15 467 2 0 := joinBlocks grp495.2.1 b7942
  have b7944 : edgeBlock 15 467 2 4 := by decide +kernel
  have b7945 : edgeBlock 15 467 3 0 := joinBlocks b7943 b7944
  have b7946 : edgeBlock 15 467 3 8 := by decide +kernel
  have b7947 : edgeBlock 15 467 4 0 := joinBlocks b7945 b7946
  have b7948 : edgeBlock 15 467 4 16 := by decide +kernel
  have b7949 : edgeBlock 15 467 5 0 := joinBlocks b7947 b7948
  have b7950 : edgeBlock 15 467 5 32 := by decide +kernel
  have b7951 : edgeBlock 15 467 6 0 := joinBlocks b7949 b7950
  exact b7951

set_option maxHeartbeats 0 in
private theorem grp497 : seedBlock 1 224 := by
  have b7952 : edgeBlock 15 467 6 64 := by decide +kernel
  have b7953 : edgeBlock 15 467 7 0 := joinBlocks grp496 b7952
  have b7954 : edgeBlock 15 467 7 128 := by decide +kernel
  have b7955 : edgeBlock 15 467 8 0 := joinBlocks b7953 b7954
  have b7956 : edgeBlock 15 467 8 256 := by decide +kernel
  have b7957 : edgeBlock 15 467 9 0 := joinBlocks b7955 b7956
  have b7958 : edgeBlock 15 467 9 512 := by decide +kernel
  have b7959 : edgeBlock 15 467 10 0 := joinBlocks b7957 b7958
  have b7960 : edgeBlock 15 467 10 1024 := by decide +kernel
  have b7961 : edgeBlock 15 467 11 0 := joinBlocks b7959 b7960
  have b7962 : edgeBlock 15 467 11 2048 := by decide +kernel
  have b7963 : edgeBlock 15 467 12 0 := joinBlocks b7961 b7962
  have b7964 : passed 16 467 := fromEdges (by decide +kernel) b7963
  have b7965 : seedBlock 0 224 := seedFromChild b7964
  have b7966 : seedBlock 0 225 := by decide +kernel
  have b7967 : seedBlock 1 224 := joinBlocks b7965 b7966
  exact b7967

set_option maxHeartbeats 0 in
private theorem grp498 : seedBlock 4 224 ∧ edgeBlock 15 499 6 0 ∧ edgeBlock 15 499 6 64 := by
  have b7968 : seedBlock 1 226 := by decide +kernel
  have b7969 : seedBlock 2 224 := joinBlocks grp497 b7968
  have b7970 : seedBlock 2 228 := by decide +kernel
  have b7971 : seedBlock 3 224 := joinBlocks b7969 b7970
  have b7972 : seedBlock 3 232 := by decide +kernel
  have b7973 : seedBlock 4 224 := joinBlocks b7971 b7972
  have b7974 : edgeBlock 15 499 2 0 := by decide +kernel
  have b7975 : edgeBlock 15 499 2 4 := by decide +kernel
  have b7976 : edgeBlock 15 499 3 0 := joinBlocks b7974 b7975
  have b7977 : edgeBlock 15 499 3 8 := by decide +kernel
  have b7978 : edgeBlock 15 499 4 0 := joinBlocks b7976 b7977
  have b7979 : edgeBlock 15 499 4 16 := by decide +kernel
  have b7980 : edgeBlock 15 499 5 0 := joinBlocks b7978 b7979
  have b7981 : edgeBlock 15 499 5 32 := by decide +kernel
  have b7982 : edgeBlock 15 499 6 0 := joinBlocks b7980 b7981
  have b7983 : edgeBlock 15 499 6 64 := by decide +kernel
  exact ⟨b7973, b7982, b7983⟩

set_option maxHeartbeats 0 in
private theorem grp499 : seedBlock 1 240 ∧ seedBlock 1 242 := by
  have b7984 : edgeBlock 15 499 7 0 := joinBlocks grp498.2.1 grp498.2.2
  have b7985 : edgeBlock 15 499 7 128 := by decide +kernel
  have b7986 : edgeBlock 15 499 8 0 := joinBlocks b7984 b7985
  have b7987 : edgeBlock 15 499 8 256 := by decide +kernel
  have b7988 : edgeBlock 15 499 9 0 := joinBlocks b7986 b7987
  have b7989 : edgeBlock 15 499 9 512 := by decide +kernel
  have b7990 : edgeBlock 15 499 10 0 := joinBlocks b7988 b7989
  have b7991 : edgeBlock 15 499 10 1024 := by decide +kernel
  have b7992 : edgeBlock 15 499 11 0 := joinBlocks b7990 b7991
  have b7993 : edgeBlock 15 499 11 2048 := by decide +kernel
  have b7994 : edgeBlock 15 499 12 0 := joinBlocks b7992 b7993
  have b7995 : passed 16 499 := fromEdges (by decide +kernel) b7994
  have b7996 : seedBlock 0 240 := seedFromChild b7995
  have b7997 : seedBlock 0 241 := by decide +kernel
  have b7998 : seedBlock 1 240 := joinBlocks b7996 b7997
  have b7999 : seedBlock 1 242 := by decide +kernel
  exact ⟨b7998, b7999⟩

set_option maxHeartbeats 0 in
private theorem grp500 : seedBlock 3 240 ∧ seedBlock 2 248 ∧ seedBlock 1 252 ∧ seedBlock 1 254 := by
  have b8000 : seedBlock 2 240 := joinBlocks grp499.1 grp499.2
  have b8001 : seedBlock 2 244 := by decide +kernel
  have b8002 : seedBlock 3 240 := joinBlocks b8000 b8001
  have b8003 : seedBlock 2 248 := by decide +kernel
  have b8004 : edgeBlock 15 523 8 0 := by decide +kernel
  have b8005 : edgeBlock 15 523 8 256 := by decide +kernel
  have b8006 : edgeBlock 15 523 9 0 := joinBlocks b8004 b8005
  have b8007 : edgeBlock 15 523 9 512 := by decide +kernel
  have b8008 : edgeBlock 15 523 10 0 := joinBlocks b8006 b8007
  have b8009 : edgeBlock 15 523 10 1024 := by decide +kernel
  have b8010 : edgeBlock 15 523 11 0 := joinBlocks b8008 b8009
  have b8011 : passed 16 523 := fromEdges (by decide +kernel) b8010
  have b8012 : seedBlock 0 252 := seedFromChild b8011
  have b8013 : seedBlock 0 253 := by decide +kernel
  have b8014 : seedBlock 1 252 := joinBlocks b8012 b8013
  have b8015 : seedBlock 1 254 := by decide +kernel
  exact ⟨b8002, b8003, b8014, b8015⟩

set_option maxHeartbeats 0 in
private theorem grp501 : seedBlock 8 0 ∧ seedBlock 2 256 ∧ seedBlock 0 260 ∧ edgeBlock 15 541 8 0 := by
  have b8016 : seedBlock 2 252 := joinBlocks grp500.2.2.1 grp500.2.2.2
  have b8017 : seedBlock 3 248 := joinBlocks grp500.2.1 b8016
  have b8018 : seedBlock 4 240 := joinBlocks grp500.1 b8017
  have b8019 : seedBlock 5 224 := joinBlocks grp498.1 b8018
  have b8020 : seedBlock 6 192 := joinBlocks grp495.1 b8019
  have b8021 : seedBlock 7 128 := joinBlocks grp487.1 b8020
  have b8022 : seedBlock 8 0 := joinBlocks grp458.1 b8021
  have b8023 : seedBlock 2 256 := by decide +kernel
  have b8024 : seedBlock 0 260 := by decide +kernel
  have b8025 : edgeBlock 15 541 5 0 := by decide +kernel
  have b8026 : edgeBlock 15 541 5 32 := by decide +kernel
  have b8027 : edgeBlock 15 541 6 0 := joinBlocks b8025 b8026
  have b8028 : edgeBlock 15 541 6 64 := by decide +kernel
  have b8029 : edgeBlock 15 541 7 0 := joinBlocks b8027 b8028
  have b8030 : edgeBlock 15 541 7 128 := by decide +kernel
  have b8031 : edgeBlock 15 541 8 0 := joinBlocks b8029 b8030
  exact ⟨b8022, b8023, b8024, b8031⟩

set_option maxHeartbeats 0 in
private theorem grp502 : seedBlock 3 256 ∧ edgeBlock 15 547 1 0 ∧ edgeBlock 15 547 0 2 ∧ edgeBlock 13 17989 4 0 ∧ edgeBlock 13 17989 4 16 := by
  have b8032 : edgeBlock 15 541 8 256 := by decide +kernel
  have b8033 : edgeBlock 15 541 9 0 := joinBlocks grp501.2.2.2 b8032
  have b8034 : edgeBlock 15 541 9 512 := by decide +kernel
  have b8035 : edgeBlock 15 541 10 0 := joinBlocks b8033 b8034
  have b8036 : edgeBlock 15 541 10 1024 := by decide +kernel
  have b8037 : edgeBlock 15 541 11 0 := joinBlocks b8035 b8036
  have b8038 : passed 16 541 := fromEdges (by decide +kernel) b8037
  have b8039 : seedBlock 0 261 := seedFromChild b8038
  have b8040 : seedBlock 1 260 := joinBlocks grp501.2.2.1 b8039
  have b8041 : seedBlock 1 262 := by decide +kernel
  have b8042 : seedBlock 2 260 := joinBlocks b8040 b8041
  have b8043 : seedBlock 3 256 := joinBlocks grp501.2.1 b8042
  have b8044 : edgeBlock 15 547 1 0 := by decide +kernel
  have b8045 : edgeBlock 15 547 0 2 := by decide +kernel
  have b8046 : edgeBlock 13 17989 4 0 := by decide +kernel
  have b8047 : edgeBlock 13 17989 4 16 := by decide +kernel
  exact ⟨b8043, b8044, b8045, b8046, b8047⟩

set_option maxHeartbeats 0 in
private theorem grp503 : edgeBlock 14 4157 1 0 ∧ edgeBlock 14 4157 1 2 := by
  have b8048 : edgeBlock 13 17989 5 0 := joinBlocks grp502.2.2.2.1 grp502.2.2.2.2
  have b8049 : edgeBlock 13 17989 5 32 := by decide +kernel
  have b8050 : edgeBlock 13 17989 6 0 := joinBlocks b8048 b8049
  have b8051 : edgeBlock 13 17989 6 64 := by decide +kernel
  have b8052 : edgeBlock 13 17989 7 0 := joinBlocks b8050 b8051
  have b8053 : edgeBlock 13 17989 7 128 := by decide +kernel
  have b8054 : edgeBlock 13 17989 8 0 := joinBlocks b8052 b8053
  have b8055 : edgeBlock 13 17989 8 256 := by decide +kernel
  have b8056 : edgeBlock 13 17989 9 0 := joinBlocks b8054 b8055
  have b8057 : edgeBlock 13 17989 9 512 := by decide +kernel
  have b8058 : edgeBlock 13 17989 10 0 := joinBlocks b8056 b8057
  have b8059 : passed 14 17989 := fromEdges (by decide +kernel) b8058
  have b8060 : edgeBlock 14 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b8059
  have b8061 : edgeBlock 14 4157 0 1 := by decide +kernel
  have b8062 : edgeBlock 14 4157 1 0 := joinBlocks b8060 b8061
  have b8063 : edgeBlock 14 4157 1 2 := by decide +kernel
  exact ⟨b8062, b8063⟩

set_option maxHeartbeats 0 in
private theorem grp504 : edgeBlock 14 4157 9 0 ∧ edgeBlock 14 4157 9 512 := by
  have b8064 : edgeBlock 14 4157 2 0 := joinBlocks grp503.1 grp503.2
  have b8065 : edgeBlock 14 4157 2 4 := by decide +kernel
  have b8066 : edgeBlock 14 4157 3 0 := joinBlocks b8064 b8065
  have b8067 : edgeBlock 14 4157 3 8 := by decide +kernel
  have b8068 : edgeBlock 14 4157 4 0 := joinBlocks b8066 b8067
  have b8069 : edgeBlock 14 4157 4 16 := by decide +kernel
  have b8070 : edgeBlock 14 4157 5 0 := joinBlocks b8068 b8069
  have b8071 : edgeBlock 14 4157 5 32 := by decide +kernel
  have b8072 : edgeBlock 14 4157 6 0 := joinBlocks b8070 b8071
  have b8073 : edgeBlock 14 4157 6 64 := by decide +kernel
  have b8074 : edgeBlock 14 4157 7 0 := joinBlocks b8072 b8073
  have b8075 : edgeBlock 14 4157 7 128 := by decide +kernel
  have b8076 : edgeBlock 14 4157 8 0 := joinBlocks b8074 b8075
  have b8077 : edgeBlock 14 4157 8 256 := by decide +kernel
  have b8078 : edgeBlock 14 4157 9 0 := joinBlocks b8076 b8077
  have b8079 : edgeBlock 14 4157 9 512 := by decide +kernel
  exact ⟨b8078, b8079⟩

set_option maxHeartbeats 0 in
private theorem grp505 : edgeBlock 15 547 7 0 ∧ edgeBlock 15 547 7 128 := by
  have b8080 : edgeBlock 14 4157 10 0 := joinBlocks grp504.1 grp504.2
  have b8081 : passed 15 4157 := fromEdges (by decide +kernel) b8080
  have b8082 : edgeBlock 15 547 0 3 := fromChild (p := 4157) (by decide +kernel) b8081
  have b8083 : edgeBlock 15 547 1 2 := joinBlocks grp502.2.2.1 b8082
  have b8084 : edgeBlock 15 547 2 0 := joinBlocks grp502.2.1 b8083
  have b8085 : edgeBlock 15 547 2 4 := by decide +kernel
  have b8086 : edgeBlock 15 547 3 0 := joinBlocks b8084 b8085
  have b8087 : edgeBlock 15 547 3 8 := by decide +kernel
  have b8088 : edgeBlock 15 547 4 0 := joinBlocks b8086 b8087
  have b8089 : edgeBlock 15 547 4 16 := by decide +kernel
  have b8090 : edgeBlock 15 547 5 0 := joinBlocks b8088 b8089
  have b8091 : edgeBlock 15 547 5 32 := by decide +kernel
  have b8092 : edgeBlock 15 547 6 0 := joinBlocks b8090 b8091
  have b8093 : edgeBlock 15 547 6 64 := by decide +kernel
  have b8094 : edgeBlock 15 547 7 0 := joinBlocks b8092 b8093
  have b8095 : edgeBlock 15 547 7 128 := by decide +kernel
  exact ⟨b8094, b8095⟩

set_option maxHeartbeats 0 in
private theorem grp506 : seedBlock 2 264 ∧ seedBlock 0 268 ∧ edgeBlock 15 557 1 0 ∧ edgeBlock 15 557 0 2 := by
  have b8096 : edgeBlock 15 547 8 0 := joinBlocks grp505.1 grp505.2
  have b8097 : edgeBlock 15 547 8 256 := by decide +kernel
  have b8098 : edgeBlock 15 547 9 0 := joinBlocks b8096 b8097
  have b8099 : edgeBlock 15 547 9 512 := by decide +kernel
  have b8100 : edgeBlock 15 547 10 0 := joinBlocks b8098 b8099
  have b8101 : edgeBlock 15 547 10 1024 := by decide +kernel
  have b8102 : edgeBlock 15 547 11 0 := joinBlocks b8100 b8101
  have b8103 : passed 16 547 := fromEdges (by decide +kernel) b8102
  have b8104 : seedBlock 0 264 := seedFromChild b8103
  have b8105 : seedBlock 0 265 := by decide +kernel
  have b8106 : seedBlock 1 264 := joinBlocks b8104 b8105
  have b8107 : seedBlock 1 266 := by decide +kernel
  have b8108 : seedBlock 2 264 := joinBlocks b8106 b8107
  have b8109 : seedBlock 0 268 := by decide +kernel
  have b8110 : edgeBlock 15 557 1 0 := by decide +kernel
  have b8111 : edgeBlock 15 557 0 2 := by decide +kernel
  exact ⟨b8108, b8109, b8110, b8111⟩

set_option maxHeartbeats 0 in
private theorem grp507 : edgeBlock 15 557 2 0 ∧ edgeBlock 15 557 2 4 := by
  have b8112 : edgeBlock 14 7933 5 0 := by decide +kernel
  have b8113 : edgeBlock 14 7933 5 32 := by decide +kernel
  have b8114 : edgeBlock 14 7933 6 0 := joinBlocks b8112 b8113
  have b8115 : edgeBlock 14 7933 6 64 := by decide +kernel
  have b8116 : edgeBlock 14 7933 7 0 := joinBlocks b8114 b8115
  have b8117 : edgeBlock 14 7933 7 128 := by decide +kernel
  have b8118 : edgeBlock 14 7933 8 0 := joinBlocks b8116 b8117
  have b8119 : edgeBlock 14 7933 8 256 := by decide +kernel
  have b8120 : edgeBlock 14 7933 9 0 := joinBlocks b8118 b8119
  have b8121 : edgeBlock 14 7933 9 512 := by decide +kernel
  have b8122 : edgeBlock 14 7933 10 0 := joinBlocks b8120 b8121
  have b8123 : passed 15 7933 := fromEdges (by decide +kernel) b8122
  have b8124 : edgeBlock 15 557 0 3 := fromChild (p := 7933) (by decide +kernel) b8123
  have b8125 : edgeBlock 15 557 1 2 := joinBlocks grp506.2.2.2 b8124
  have b8126 : edgeBlock 15 557 2 0 := joinBlocks grp506.2.2.1 b8125
  have b8127 : edgeBlock 15 557 2 4 := by decide +kernel
  exact ⟨b8126, b8127⟩

set_option maxHeartbeats 0 in
private theorem grp508 : edgeBlock 15 557 10 0 ∧ edgeBlock 15 557 10 1024 := by
  have b8128 : edgeBlock 15 557 3 0 := joinBlocks grp507.1 grp507.2
  have b8129 : edgeBlock 15 557 3 8 := by decide +kernel
  have b8130 : edgeBlock 15 557 4 0 := joinBlocks b8128 b8129
  have b8131 : edgeBlock 15 557 4 16 := by decide +kernel
  have b8132 : edgeBlock 15 557 5 0 := joinBlocks b8130 b8131
  have b8133 : edgeBlock 15 557 5 32 := by decide +kernel
  have b8134 : edgeBlock 15 557 6 0 := joinBlocks b8132 b8133
  have b8135 : edgeBlock 15 557 6 64 := by decide +kernel
  have b8136 : edgeBlock 15 557 7 0 := joinBlocks b8134 b8135
  have b8137 : edgeBlock 15 557 7 128 := by decide +kernel
  have b8138 : edgeBlock 15 557 8 0 := joinBlocks b8136 b8137
  have b8139 : edgeBlock 15 557 8 256 := by decide +kernel
  have b8140 : edgeBlock 15 557 9 0 := joinBlocks b8138 b8139
  have b8141 : edgeBlock 15 557 9 512 := by decide +kernel
  have b8142 : edgeBlock 15 557 10 0 := joinBlocks b8140 b8141
  have b8143 : edgeBlock 15 557 10 1024 := by decide +kernel
  exact ⟨b8142, b8143⟩

set_option maxHeartbeats 0 in
private theorem grp509 : seedBlock 4 256 ∧ edgeBlock 15 563 4 0 ∧ edgeBlock 15 563 4 16 := by
  have b8144 : edgeBlock 15 557 11 0 := joinBlocks grp508.1 grp508.2
  have b8145 : passed 16 557 := fromEdges (by decide +kernel) b8144
  have b8146 : seedBlock 0 269 := seedFromChild b8145
  have b8147 : seedBlock 1 268 := joinBlocks grp506.2.1 b8146
  have b8148 : seedBlock 1 270 := by decide +kernel
  have b8149 : seedBlock 2 268 := joinBlocks b8147 b8148
  have b8150 : seedBlock 3 264 := joinBlocks grp506.1 b8149
  have b8151 : seedBlock 4 256 := joinBlocks grp502.1 b8150
  have b8152 : edgeBlock 15 563 1 0 := by decide +kernel
  have b8153 : edgeBlock 15 563 1 2 := by decide +kernel
  have b8154 : edgeBlock 15 563 2 0 := joinBlocks b8152 b8153
  have b8155 : edgeBlock 15 563 2 4 := by decide +kernel
  have b8156 : edgeBlock 15 563 3 0 := joinBlocks b8154 b8155
  have b8157 : edgeBlock 15 563 3 8 := by decide +kernel
  have b8158 : edgeBlock 15 563 4 0 := joinBlocks b8156 b8157
  have b8159 : edgeBlock 15 563 4 16 := by decide +kernel
  exact ⟨b8151, b8158, b8159⟩

set_option maxHeartbeats 0 in
private theorem grp510 : seedBlock 0 272 ∧ seedBlock 0 273 := by
  have b8160 : edgeBlock 15 563 5 0 := joinBlocks grp509.2.1 grp509.2.2
  have b8161 : edgeBlock 15 563 5 32 := by decide +kernel
  have b8162 : edgeBlock 15 563 6 0 := joinBlocks b8160 b8161
  have b8163 : edgeBlock 15 563 6 64 := by decide +kernel
  have b8164 : edgeBlock 15 563 7 0 := joinBlocks b8162 b8163
  have b8165 : edgeBlock 15 563 7 128 := by decide +kernel
  have b8166 : edgeBlock 15 563 8 0 := joinBlocks b8164 b8165
  have b8167 : edgeBlock 15 563 8 256 := by decide +kernel
  have b8168 : edgeBlock 15 563 9 0 := joinBlocks b8166 b8167
  have b8169 : edgeBlock 15 563 9 512 := by decide +kernel
  have b8170 : edgeBlock 15 563 10 0 := joinBlocks b8168 b8169
  have b8171 : edgeBlock 15 563 10 1024 := by decide +kernel
  have b8172 : edgeBlock 15 563 11 0 := joinBlocks b8170 b8171
  have b8173 : passed 16 563 := fromEdges (by decide +kernel) b8172
  have b8174 : seedBlock 0 272 := seedFromChild b8173
  have b8175 : seedBlock 0 273 := by decide +kernel
  exact ⟨b8174, b8175⟩

set_option maxHeartbeats 0 in
private theorem grp511 : seedBlock 1 272 ∧ seedBlock 0 274 ∧ edgeBlock 13 8423 3 0 ∧ edgeBlock 13 8423 0 8 ∧ passed 13 134333 := by
  have b8176 : seedBlock 1 272 := joinBlocks grp510.1 grp510.2
  have b8177 : seedBlock 0 274 := by decide +kernel
  have b8178 : edgeBlock 13 8423 3 0 := by decide +kernel
  have b8179 : edgeBlock 13 8423 0 8 := by decide +kernel
  have b8180 : edgeBlock 12 134333 4 0 := by decide +kernel
  have b8181 : edgeBlock 12 134333 4 16 := by decide +kernel
  have b8182 : edgeBlock 12 134333 5 0 := joinBlocks b8180 b8181
  have b8183 : edgeBlock 12 134333 5 32 := by decide +kernel
  have b8184 : edgeBlock 12 134333 6 0 := joinBlocks b8182 b8183
  have b8185 : edgeBlock 12 134333 6 64 := by decide +kernel
  have b8186 : edgeBlock 12 134333 7 0 := joinBlocks b8184 b8185
  have b8187 : edgeBlock 12 134333 7 128 := by decide +kernel
  have b8188 : edgeBlock 12 134333 8 0 := joinBlocks b8186 b8187
  have b8189 : edgeBlock 12 134333 8 256 := by decide +kernel
  have b8190 : edgeBlock 12 134333 9 0 := joinBlocks b8188 b8189
  have b8191 : passed 13 134333 := fromEdges (by decide +kernel) b8190
  exact ⟨b8176, b8177, b8178, b8179, b8191⟩

set_option maxHeartbeats 0 in
private theorem grp512 : edgeBlock 13 8423 8 0 ∧ edgeBlock 13 8423 8 256 := by
  have b8192 : edgeBlock 13 8423 0 9 := fromChild (p := 134333) (by decide +kernel) grp511.2.2.2.2
  have b8193 : edgeBlock 13 8423 1 8 := joinBlocks grp511.2.2.2.1 b8192
  have b8194 : edgeBlock 13 8423 1 10 := by decide +kernel
  have b8195 : edgeBlock 13 8423 2 8 := joinBlocks b8193 b8194
  have b8196 : edgeBlock 13 8423 2 12 := by decide +kernel
  have b8197 : edgeBlock 13 8423 3 8 := joinBlocks b8195 b8196
  have b8198 : edgeBlock 13 8423 4 0 := joinBlocks grp511.2.2.1 b8197
  have b8199 : edgeBlock 13 8423 4 16 := by decide +kernel
  have b8200 : edgeBlock 13 8423 5 0 := joinBlocks b8198 b8199
  have b8201 : edgeBlock 13 8423 5 32 := by decide +kernel
  have b8202 : edgeBlock 13 8423 6 0 := joinBlocks b8200 b8201
  have b8203 : edgeBlock 13 8423 6 64 := by decide +kernel
  have b8204 : edgeBlock 13 8423 7 0 := joinBlocks b8202 b8203
  have b8205 : edgeBlock 13 8423 7 128 := by decide +kernel
  have b8206 : edgeBlock 13 8423 8 0 := joinBlocks b8204 b8205
  have b8207 : edgeBlock 13 8423 8 256 := by decide +kernel
  exact ⟨b8206, b8207⟩

set_option maxHeartbeats 0 in
private theorem grp513 : edgeBlock 14 2957 4 0 ∧ edgeBlock 14 2957 4 16 := by
  have b8208 : edgeBlock 13 8423 9 0 := joinBlocks grp512.1 grp512.2
  have b8209 : edgeBlock 13 8423 9 512 := by decide +kernel
  have b8210 : edgeBlock 13 8423 10 0 := joinBlocks b8208 b8209
  have b8211 : edgeBlock 13 8423 10 1024 := by decide +kernel
  have b8212 : edgeBlock 13 8423 11 0 := joinBlocks b8210 b8211
  have b8213 : passed 14 8423 := fromEdges (by decide +kernel) b8212
  have b8214 : edgeBlock 14 2957 0 0 := fromChild (p := 8423) (by decide +kernel) b8213
  have b8215 : edgeBlock 14 2957 0 1 := by decide +kernel
  have b8216 : edgeBlock 14 2957 1 0 := joinBlocks b8214 b8215
  have b8217 : edgeBlock 14 2957 1 2 := by decide +kernel
  have b8218 : edgeBlock 14 2957 2 0 := joinBlocks b8216 b8217
  have b8219 : edgeBlock 14 2957 2 4 := by decide +kernel
  have b8220 : edgeBlock 14 2957 3 0 := joinBlocks b8218 b8219
  have b8221 : edgeBlock 14 2957 3 8 := by decide +kernel
  have b8222 : edgeBlock 14 2957 4 0 := joinBlocks b8220 b8221
  have b8223 : edgeBlock 14 2957 4 16 := by decide +kernel
  exact ⟨b8222, b8223⟩

set_option maxHeartbeats 0 in
private theorem grp514 : edgeBlock 15 569 0 0 ∧ edgeBlock 15 569 0 1 := by
  have b8224 : edgeBlock 14 2957 5 0 := joinBlocks grp513.1 grp513.2
  have b8225 : edgeBlock 14 2957 5 32 := by decide +kernel
  have b8226 : edgeBlock 14 2957 6 0 := joinBlocks b8224 b8225
  have b8227 : edgeBlock 14 2957 6 64 := by decide +kernel
  have b8228 : edgeBlock 14 2957 7 0 := joinBlocks b8226 b8227
  have b8229 : edgeBlock 14 2957 7 128 := by decide +kernel
  have b8230 : edgeBlock 14 2957 8 0 := joinBlocks b8228 b8229
  have b8231 : edgeBlock 14 2957 8 256 := by decide +kernel
  have b8232 : edgeBlock 14 2957 9 0 := joinBlocks b8230 b8231
  have b8233 : edgeBlock 14 2957 9 512 := by decide +kernel
  have b8234 : edgeBlock 14 2957 10 0 := joinBlocks b8232 b8233
  have b8235 : edgeBlock 14 2957 10 1024 := by decide +kernel
  have b8236 : edgeBlock 14 2957 11 0 := joinBlocks b8234 b8235
  have b8237 : passed 15 2957 := fromEdges (by decide +kernel) b8236
  have b8238 : edgeBlock 15 569 0 0 := fromChild (p := 2957) (by decide +kernel) b8237
  have b8239 : edgeBlock 15 569 0 1 := by decide +kernel
  exact ⟨b8238, b8239⟩

set_option maxHeartbeats 0 in
private theorem grp515 : edgeBlock 15 569 8 0 ∧ edgeBlock 15 569 8 256 := by
  have b8240 : edgeBlock 15 569 1 0 := joinBlocks grp514.1 grp514.2
  have b8241 : edgeBlock 15 569 1 2 := by decide +kernel
  have b8242 : edgeBlock 15 569 2 0 := joinBlocks b8240 b8241
  have b8243 : edgeBlock 15 569 2 4 := by decide +kernel
  have b8244 : edgeBlock 15 569 3 0 := joinBlocks b8242 b8243
  have b8245 : edgeBlock 15 569 3 8 := by decide +kernel
  have b8246 : edgeBlock 15 569 4 0 := joinBlocks b8244 b8245
  have b8247 : edgeBlock 15 569 4 16 := by decide +kernel
  have b8248 : edgeBlock 15 569 5 0 := joinBlocks b8246 b8247
  have b8249 : edgeBlock 15 569 5 32 := by decide +kernel
  have b8250 : edgeBlock 15 569 6 0 := joinBlocks b8248 b8249
  have b8251 : edgeBlock 15 569 6 64 := by decide +kernel
  have b8252 : edgeBlock 15 569 7 0 := joinBlocks b8250 b8251
  have b8253 : edgeBlock 15 569 7 128 := by decide +kernel
  have b8254 : edgeBlock 15 569 8 0 := joinBlocks b8252 b8253
  have b8255 : edgeBlock 15 569 8 256 := by decide +kernel
  exact ⟨b8254, b8255⟩

set_option maxHeartbeats 0 in
private theorem grp516 : seedBlock 3 272 ∧ seedBlock 2 280 ∧ edgeBlock 15 587 3 0 ∧ edgeBlock 15 587 3 8 := by
  have b8256 : edgeBlock 15 569 9 0 := joinBlocks grp515.1 grp515.2
  have b8257 : edgeBlock 15 569 9 512 := by decide +kernel
  have b8258 : edgeBlock 15 569 10 0 := joinBlocks b8256 b8257
  have b8259 : edgeBlock 15 569 10 1024 := by decide +kernel
  have b8260 : edgeBlock 15 569 11 0 := joinBlocks b8258 b8259
  have b8261 : passed 16 569 := fromEdges (by decide +kernel) b8260
  have b8262 : seedBlock 0 275 := seedFromChild b8261
  have b8263 : seedBlock 1 274 := joinBlocks grp511.2.1 b8262
  have b8264 : seedBlock 2 272 := joinBlocks grp511.1 b8263
  have b8265 : seedBlock 2 276 := by decide +kernel
  have b8266 : seedBlock 3 272 := joinBlocks b8264 b8265
  have b8267 : seedBlock 2 280 := by decide +kernel
  have b8268 : edgeBlock 15 587 2 0 := by decide +kernel
  have b8269 : edgeBlock 15 587 2 4 := by decide +kernel
  have b8270 : edgeBlock 15 587 3 0 := joinBlocks b8268 b8269
  have b8271 : edgeBlock 15 587 3 8 := by decide +kernel
  exact ⟨b8266, b8267, b8270, b8271⟩

set_option maxHeartbeats 0 in
private theorem grp517 : passed 16 587 := by
  have b8272 : edgeBlock 15 587 4 0 := joinBlocks grp516.2.2.1 grp516.2.2.2
  have b8273 : edgeBlock 15 587 4 16 := by decide +kernel
  have b8274 : edgeBlock 15 587 5 0 := joinBlocks b8272 b8273
  have b8275 : edgeBlock 15 587 5 32 := by decide +kernel
  have b8276 : edgeBlock 15 587 6 0 := joinBlocks b8274 b8275
  have b8277 : edgeBlock 15 587 6 64 := by decide +kernel
  have b8278 : edgeBlock 15 587 7 0 := joinBlocks b8276 b8277
  have b8279 : edgeBlock 15 587 7 128 := by decide +kernel
  have b8280 : edgeBlock 15 587 8 0 := joinBlocks b8278 b8279
  have b8281 : edgeBlock 15 587 8 256 := by decide +kernel
  have b8282 : edgeBlock 15 587 9 0 := joinBlocks b8280 b8281
  have b8283 : edgeBlock 15 587 9 512 := by decide +kernel
  have b8284 : edgeBlock 15 587 10 0 := joinBlocks b8282 b8283
  have b8285 : edgeBlock 15 587 10 1024 := by decide +kernel
  have b8286 : edgeBlock 15 587 11 0 := joinBlocks b8284 b8285
  have b8287 : passed 16 587 := fromEdges (by decide +kernel) b8286
  exact b8287

set_option maxHeartbeats 0 in
private theorem grp518 : seedBlock 1 284 ∧ seedBlock 0 286 ∧ passed 16 593 := by
  have b8288 : seedBlock 0 284 := seedFromChild grp517
  have b8289 : seedBlock 0 285 := by decide +kernel
  have b8290 : seedBlock 1 284 := joinBlocks b8288 b8289
  have b8291 : seedBlock 0 286 := by decide +kernel
  have b8292 : edgeBlock 15 593 6 0 := by decide +kernel
  have b8293 : edgeBlock 15 593 6 64 := by decide +kernel
  have b8294 : edgeBlock 15 593 7 0 := joinBlocks b8292 b8293
  have b8295 : edgeBlock 15 593 7 128 := by decide +kernel
  have b8296 : edgeBlock 15 593 8 0 := joinBlocks b8294 b8295
  have b8297 : edgeBlock 15 593 8 256 := by decide +kernel
  have b8298 : edgeBlock 15 593 9 0 := joinBlocks b8296 b8297
  have b8299 : edgeBlock 15 593 9 512 := by decide +kernel
  have b8300 : edgeBlock 15 593 10 0 := joinBlocks b8298 b8299
  have b8301 : edgeBlock 15 593 10 1024 := by decide +kernel
  have b8302 : edgeBlock 15 593 11 0 := joinBlocks b8300 b8301
  have b8303 : passed 16 593 := fromEdges (by decide +kernel) b8302
  exact ⟨b8290, b8291, b8303⟩

set_option maxHeartbeats 0 in
private theorem grp519 : seedBlock 5 256 ∧ seedBlock 2 288 ∧ seedBlock 1 292 ∧ edgeBlock 15 607 5 0 ∧ edgeBlock 15 607 5 32 := by
  have b8304 : seedBlock 0 287 := seedFromChild grp518.2.2
  have b8305 : seedBlock 1 286 := joinBlocks grp518.2.1 b8304
  have b8306 : seedBlock 2 284 := joinBlocks grp518.1 b8305
  have b8307 : seedBlock 3 280 := joinBlocks grp516.2.1 b8306
  have b8308 : seedBlock 4 272 := joinBlocks grp516.1 b8307
  have b8309 : seedBlock 5 256 := joinBlocks grp509.1 b8308
  have b8310 : seedBlock 2 288 := by decide +kernel
  have b8311 : seedBlock 1 292 := by decide +kernel
  have b8312 : edgeBlock 15 607 2 0 := by decide +kernel
  have b8313 : edgeBlock 15 607 2 4 := by decide +kernel
  have b8314 : edgeBlock 15 607 3 0 := joinBlocks b8312 b8313
  have b8315 : edgeBlock 15 607 3 8 := by decide +kernel
  have b8316 : edgeBlock 15 607 4 0 := joinBlocks b8314 b8315
  have b8317 : edgeBlock 15 607 4 16 := by decide +kernel
  have b8318 : edgeBlock 15 607 5 0 := joinBlocks b8316 b8317
  have b8319 : edgeBlock 15 607 5 32 := by decide +kernel
  exact ⟨b8309, b8310, b8311, b8318, b8319⟩

set_option maxHeartbeats 0 in
private theorem grp520 : seedBlock 2 292 := by
  have b8320 : edgeBlock 15 607 6 0 := joinBlocks grp519.2.2.2.1 grp519.2.2.2.2
  have b8321 : edgeBlock 15 607 6 64 := by decide +kernel
  have b8322 : edgeBlock 15 607 7 0 := joinBlocks b8320 b8321
  have b8323 : edgeBlock 15 607 7 128 := by decide +kernel
  have b8324 : edgeBlock 15 607 8 0 := joinBlocks b8322 b8323
  have b8325 : edgeBlock 15 607 8 256 := by decide +kernel
  have b8326 : edgeBlock 15 607 9 0 := joinBlocks b8324 b8325
  have b8327 : edgeBlock 15 607 9 512 := by decide +kernel
  have b8328 : edgeBlock 15 607 10 0 := joinBlocks b8326 b8327
  have b8329 : edgeBlock 15 607 10 1024 := by decide +kernel
  have b8330 : edgeBlock 15 607 11 0 := joinBlocks b8328 b8329
  have b8331 : passed 16 607 := fromEdges (by decide +kernel) b8330
  have b8332 : seedBlock 0 294 := seedFromChild b8331
  have b8333 : seedBlock 0 295 := by decide +kernel
  have b8334 : seedBlock 1 294 := joinBlocks b8332 b8333
  have b8335 : seedBlock 2 292 := joinBlocks grp519.2.2.1 b8334
  exact b8335

set_option maxHeartbeats 0 in
private theorem grp521 : seedBlock 3 288 ∧ seedBlock 0 296 ∧ edgeBlock 14 2557 10 0 ∧ edgeBlock 14 2557 10 1024 := by
  have b8336 : seedBlock 3 288 := joinBlocks grp519.2.1 grp520
  have b8337 : seedBlock 0 296 := by decide +kernel
  have b8338 : edgeBlock 14 2557 4 0 := by decide +kernel
  have b8339 : edgeBlock 14 2557 4 16 := by decide +kernel
  have b8340 : edgeBlock 14 2557 5 0 := joinBlocks b8338 b8339
  have b8341 : edgeBlock 14 2557 5 32 := by decide +kernel
  have b8342 : edgeBlock 14 2557 6 0 := joinBlocks b8340 b8341
  have b8343 : edgeBlock 14 2557 6 64 := by decide +kernel
  have b8344 : edgeBlock 14 2557 7 0 := joinBlocks b8342 b8343
  have b8345 : edgeBlock 14 2557 7 128 := by decide +kernel
  have b8346 : edgeBlock 14 2557 8 0 := joinBlocks b8344 b8345
  have b8347 : edgeBlock 14 2557 8 256 := by decide +kernel
  have b8348 : edgeBlock 14 2557 9 0 := joinBlocks b8346 b8347
  have b8349 : edgeBlock 14 2557 9 512 := by decide +kernel
  have b8350 : edgeBlock 14 2557 10 0 := joinBlocks b8348 b8349
  have b8351 : edgeBlock 14 2557 10 1024 := by decide +kernel
  exact ⟨b8336, b8337, b8350, b8351⟩

set_option maxHeartbeats 0 in
private theorem grp522 : edgeBlock 15 613 6 0 ∧ edgeBlock 15 613 6 64 := by
  have b8352 : edgeBlock 14 2557 11 0 := joinBlocks grp521.2.2.1 grp521.2.2.2
  have b8353 : passed 15 2557 := fromEdges (by decide +kernel) b8352
  have b8354 : edgeBlock 15 613 0 0 := fromChild (p := 2557) (by decide +kernel) b8353
  have b8355 : edgeBlock 15 613 0 1 := by decide +kernel
  have b8356 : edgeBlock 15 613 1 0 := joinBlocks b8354 b8355
  have b8357 : edgeBlock 15 613 1 2 := by decide +kernel
  have b8358 : edgeBlock 15 613 2 0 := joinBlocks b8356 b8357
  have b8359 : edgeBlock 15 613 2 4 := by decide +kernel
  have b8360 : edgeBlock 15 613 3 0 := joinBlocks b8358 b8359
  have b8361 : edgeBlock 15 613 3 8 := by decide +kernel
  have b8362 : edgeBlock 15 613 4 0 := joinBlocks b8360 b8361
  have b8363 : edgeBlock 15 613 4 16 := by decide +kernel
  have b8364 : edgeBlock 15 613 5 0 := joinBlocks b8362 b8363
  have b8365 : edgeBlock 15 613 5 32 := by decide +kernel
  have b8366 : edgeBlock 15 613 6 0 := joinBlocks b8364 b8365
  have b8367 : edgeBlock 15 613 6 64 := by decide +kernel
  exact ⟨b8366, b8367⟩

set_option maxHeartbeats 0 in
private theorem grp523 : seedBlock 3 296 := by
  have b8368 : edgeBlock 15 613 7 0 := joinBlocks grp522.1 grp522.2
  have b8369 : edgeBlock 15 613 7 128 := by decide +kernel
  have b8370 : edgeBlock 15 613 8 0 := joinBlocks b8368 b8369
  have b8371 : edgeBlock 15 613 8 256 := by decide +kernel
  have b8372 : edgeBlock 15 613 9 0 := joinBlocks b8370 b8371
  have b8373 : edgeBlock 15 613 9 512 := by decide +kernel
  have b8374 : edgeBlock 15 613 10 0 := joinBlocks b8372 b8373
  have b8375 : edgeBlock 15 613 10 1024 := by decide +kernel
  have b8376 : edgeBlock 15 613 11 0 := joinBlocks b8374 b8375
  have b8377 : passed 16 613 := fromEdges (by decide +kernel) b8376
  have b8378 : seedBlock 0 297 := seedFromChild b8377
  have b8379 : seedBlock 1 296 := joinBlocks grp521.2.1 b8378
  have b8380 : seedBlock 1 298 := by decide +kernel
  have b8381 : seedBlock 2 296 := joinBlocks b8379 b8380
  have b8382 : seedBlock 2 300 := by decide +kernel
  have b8383 : seedBlock 3 296 := joinBlocks b8381 b8382
  exact b8383

set_option maxHeartbeats 0 in
private theorem grp524 : seedBlock 4 288 ∧ seedBlock 2 304 ∧ seedBlock 1 308 ∧ seedBlock 0 310 ∧ edgeBlock 14 2579 8 0 ∧ edgeBlock 14 2579 8 256 := by
  have b8384 : seedBlock 4 288 := joinBlocks grp521.1 grp523
  have b8385 : seedBlock 2 304 := by decide +kernel
  have b8386 : seedBlock 1 308 := by decide +kernel
  have b8387 : seedBlock 0 310 := by decide +kernel
  have b8388 : edgeBlock 14 2579 3 0 := by decide +kernel
  have b8389 : edgeBlock 14 2579 3 8 := by decide +kernel
  have b8390 : edgeBlock 14 2579 4 0 := joinBlocks b8388 b8389
  have b8391 : edgeBlock 14 2579 4 16 := by decide +kernel
  have b8392 : edgeBlock 14 2579 5 0 := joinBlocks b8390 b8391
  have b8393 : edgeBlock 14 2579 5 32 := by decide +kernel
  have b8394 : edgeBlock 14 2579 6 0 := joinBlocks b8392 b8393
  have b8395 : edgeBlock 14 2579 6 64 := by decide +kernel
  have b8396 : edgeBlock 14 2579 7 0 := joinBlocks b8394 b8395
  have b8397 : edgeBlock 14 2579 7 128 := by decide +kernel
  have b8398 : edgeBlock 14 2579 8 0 := joinBlocks b8396 b8397
  have b8399 : edgeBlock 14 2579 8 256 := by decide +kernel
  exact ⟨b8384, b8385, b8386, b8387, b8398, b8399⟩

set_option maxHeartbeats 0 in
private theorem grp525 : edgeBlock 15 641 4 0 ∧ edgeBlock 15 641 4 16 := by
  have b8400 : edgeBlock 14 2579 9 0 := joinBlocks grp524.2.2.2.2.1 grp524.2.2.2.2.2
  have b8401 : edgeBlock 14 2579 9 512 := by decide +kernel
  have b8402 : edgeBlock 14 2579 10 0 := joinBlocks b8400 b8401
  have b8403 : edgeBlock 14 2579 10 1024 := by decide +kernel
  have b8404 : edgeBlock 14 2579 11 0 := joinBlocks b8402 b8403
  have b8405 : passed 15 2579 := fromEdges (by decide +kernel) b8404
  have b8406 : edgeBlock 15 641 0 0 := fromChild (p := 2579) (by decide +kernel) b8405
  have b8407 : edgeBlock 15 641 0 1 := by decide +kernel
  have b8408 : edgeBlock 15 641 1 0 := joinBlocks b8406 b8407
  have b8409 : edgeBlock 15 641 1 2 := by decide +kernel
  have b8410 : edgeBlock 15 641 2 0 := joinBlocks b8408 b8409
  have b8411 : edgeBlock 15 641 2 4 := by decide +kernel
  have b8412 : edgeBlock 15 641 3 0 := joinBlocks b8410 b8411
  have b8413 : edgeBlock 15 641 3 8 := by decide +kernel
  have b8414 : edgeBlock 15 641 4 0 := joinBlocks b8412 b8413
  have b8415 : edgeBlock 15 641 4 16 := by decide +kernel
  exact ⟨b8414, b8415⟩

set_option maxHeartbeats 0 in
private theorem grp526 : seedBlock 1 310 := by
  have b8416 : edgeBlock 15 641 5 0 := joinBlocks grp525.1 grp525.2
  have b8417 : edgeBlock 15 641 5 32 := by decide +kernel
  have b8418 : edgeBlock 15 641 6 0 := joinBlocks b8416 b8417
  have b8419 : edgeBlock 15 641 6 64 := by decide +kernel
  have b8420 : edgeBlock 15 641 7 0 := joinBlocks b8418 b8419
  have b8421 : edgeBlock 15 641 7 128 := by decide +kernel
  have b8422 : edgeBlock 15 641 8 0 := joinBlocks b8420 b8421
  have b8423 : edgeBlock 15 641 8 256 := by decide +kernel
  have b8424 : edgeBlock 15 641 9 0 := joinBlocks b8422 b8423
  have b8425 : edgeBlock 15 641 9 512 := by decide +kernel
  have b8426 : edgeBlock 15 641 10 0 := joinBlocks b8424 b8425
  have b8427 : edgeBlock 15 641 10 1024 := by decide +kernel
  have b8428 : edgeBlock 15 641 11 0 := joinBlocks b8426 b8427
  have b8429 : passed 16 641 := fromEdges (by decide +kernel) b8428
  have b8430 : seedBlock 0 311 := seedFromChild b8429
  have b8431 : seedBlock 1 310 := joinBlocks grp524.2.2.2.1 b8430
  exact b8431

set_option maxHeartbeats 0 in
private theorem grp527 : seedBlock 6 256 := by
  have b8432 : seedBlock 2 308 := joinBlocks grp524.2.2.1 grp526
  have b8433 : seedBlock 3 304 := joinBlocks grp524.2.1 b8432
  have b8434 : seedBlock 1 312 := by decide +kernel
  have b8435 : edgeBlock 15 647 10 0 := by decide +kernel
  have b8436 : edgeBlock 15 647 10 1024 := by decide +kernel
  have b8437 : edgeBlock 15 647 11 0 := joinBlocks b8435 b8436
  have b8438 : passed 16 647 := fromEdges (by decide +kernel) b8437
  have b8439 : seedBlock 0 314 := seedFromChild b8438
  have b8440 : seedBlock 0 315 := by decide +kernel
  have b8441 : seedBlock 1 314 := joinBlocks b8439 b8440
  have b8442 : seedBlock 2 312 := joinBlocks b8434 b8441
  have b8443 : seedBlock 2 316 := by decide +kernel
  have b8444 : seedBlock 3 312 := joinBlocks b8442 b8443
  have b8445 : seedBlock 4 304 := joinBlocks b8433 b8444
  have b8446 : seedBlock 5 288 := joinBlocks grp524.1 b8445
  have b8447 : seedBlock 6 256 := joinBlocks grp519.1 b8446
  exact b8447

set_option maxHeartbeats 0 in
private theorem grp528 : edgeBlock 14 4019 1 0 ∧ edgeBlock 14 4019 1 2 := by
  have b8448 : edgeBlock 14 4019 0 0 := by decide +kernel
  have b8449 : edgeBlock 13 21467 5 0 := by decide +kernel
  have b8450 : edgeBlock 13 21467 5 32 := by decide +kernel
  have b8451 : edgeBlock 13 21467 6 0 := joinBlocks b8449 b8450
  have b8452 : edgeBlock 13 21467 6 64 := by decide +kernel
  have b8453 : edgeBlock 13 21467 7 0 := joinBlocks b8451 b8452
  have b8454 : edgeBlock 13 21467 7 128 := by decide +kernel
  have b8455 : edgeBlock 13 21467 8 0 := joinBlocks b8453 b8454
  have b8456 : edgeBlock 13 21467 8 256 := by decide +kernel
  have b8457 : edgeBlock 13 21467 9 0 := joinBlocks b8455 b8456
  have b8458 : edgeBlock 13 21467 9 512 := by decide +kernel
  have b8459 : edgeBlock 13 21467 10 0 := joinBlocks b8457 b8458
  have b8460 : passed 14 21467 := fromEdges (by decide +kernel) b8459
  have b8461 : edgeBlock 14 4019 0 1 := fromChild (p := 21467) (by decide +kernel) b8460
  have b8462 : edgeBlock 14 4019 1 0 := joinBlocks b8448 b8461
  have b8463 : edgeBlock 14 4019 1 2 := by decide +kernel
  exact ⟨b8462, b8463⟩

set_option maxHeartbeats 0 in
private theorem grp529 : edgeBlock 14 4019 9 0 ∧ edgeBlock 14 4019 9 512 := by
  have b8464 : edgeBlock 14 4019 2 0 := joinBlocks grp528.1 grp528.2
  have b8465 : edgeBlock 14 4019 2 4 := by decide +kernel
  have b8466 : edgeBlock 14 4019 3 0 := joinBlocks b8464 b8465
  have b8467 : edgeBlock 14 4019 3 8 := by decide +kernel
  have b8468 : edgeBlock 14 4019 4 0 := joinBlocks b8466 b8467
  have b8469 : edgeBlock 14 4019 4 16 := by decide +kernel
  have b8470 : edgeBlock 14 4019 5 0 := joinBlocks b8468 b8469
  have b8471 : edgeBlock 14 4019 5 32 := by decide +kernel
  have b8472 : edgeBlock 14 4019 6 0 := joinBlocks b8470 b8471
  have b8473 : edgeBlock 14 4019 6 64 := by decide +kernel
  have b8474 : edgeBlock 14 4019 7 0 := joinBlocks b8472 b8473
  have b8475 : edgeBlock 14 4019 7 128 := by decide +kernel
  have b8476 : edgeBlock 14 4019 8 0 := joinBlocks b8474 b8475
  have b8477 : edgeBlock 14 4019 8 256 := by decide +kernel
  have b8478 : edgeBlock 14 4019 9 0 := joinBlocks b8476 b8477
  have b8479 : edgeBlock 14 4019 9 512 := by decide +kernel
  exact ⟨b8478, b8479⟩

set_option maxHeartbeats 0 in
private theorem grp530 : edgeBlock 15 659 5 0 ∧ edgeBlock 15 659 5 32 := by
  have b8480 : edgeBlock 14 4019 10 0 := joinBlocks grp529.1 grp529.2
  have b8481 : edgeBlock 14 4019 10 1024 := by decide +kernel
  have b8482 : edgeBlock 14 4019 11 0 := joinBlocks b8480 b8481
  have b8483 : passed 15 4019 := fromEdges (by decide +kernel) b8482
  have b8484 : edgeBlock 15 659 0 0 := fromChild (p := 4019) (by decide +kernel) b8483
  have b8485 : edgeBlock 15 659 0 1 := by decide +kernel
  have b8486 : edgeBlock 15 659 1 0 := joinBlocks b8484 b8485
  have b8487 : edgeBlock 15 659 1 2 := by decide +kernel
  have b8488 : edgeBlock 15 659 2 0 := joinBlocks b8486 b8487
  have b8489 : edgeBlock 15 659 2 4 := by decide +kernel
  have b8490 : edgeBlock 15 659 3 0 := joinBlocks b8488 b8489
  have b8491 : edgeBlock 15 659 3 8 := by decide +kernel
  have b8492 : edgeBlock 15 659 4 0 := joinBlocks b8490 b8491
  have b8493 : edgeBlock 15 659 4 16 := by decide +kernel
  have b8494 : edgeBlock 15 659 5 0 := joinBlocks b8492 b8493
  have b8495 : edgeBlock 15 659 5 32 := by decide +kernel
  exact ⟨b8494, b8495⟩

set_option maxHeartbeats 0 in
private theorem grp531 : seedBlock 1 320 ∧ seedBlock 1 322 := by
  have b8496 : edgeBlock 15 659 6 0 := joinBlocks grp530.1 grp530.2
  have b8497 : edgeBlock 15 659 6 64 := by decide +kernel
  have b8498 : edgeBlock 15 659 7 0 := joinBlocks b8496 b8497
  have b8499 : edgeBlock 15 659 7 128 := by decide +kernel
  have b8500 : edgeBlock 15 659 8 0 := joinBlocks b8498 b8499
  have b8501 : edgeBlock 15 659 8 256 := by decide +kernel
  have b8502 : edgeBlock 15 659 9 0 := joinBlocks b8500 b8501
  have b8503 : edgeBlock 15 659 9 512 := by decide +kernel
  have b8504 : edgeBlock 15 659 10 0 := joinBlocks b8502 b8503
  have b8505 : edgeBlock 15 659 10 1024 := by decide +kernel
  have b8506 : edgeBlock 15 659 11 0 := joinBlocks b8504 b8505
  have b8507 : passed 16 659 := fromEdges (by decide +kernel) b8506
  have b8508 : seedBlock 0 320 := seedFromChild b8507
  have b8509 : seedBlock 0 321 := by decide +kernel
  have b8510 : seedBlock 1 320 := joinBlocks b8508 b8509
  have b8511 : seedBlock 1 322 := by decide +kernel
  exact ⟨b8510, b8511⟩

set_option maxHeartbeats 0 in
private theorem grp532 : seedBlock 4 320 ∧ seedBlock 3 336 ∧ seedBlock 2 344 ∧ seedBlock 1 348 ∧ edgeBlock 15 719 7 0 ∧ edgeBlock 15 719 7 128 := by
  have b8512 : seedBlock 2 320 := joinBlocks grp531.1 grp531.2
  have b8513 : seedBlock 2 324 := by decide +kernel
  have b8514 : seedBlock 3 320 := joinBlocks b8512 b8513
  have b8515 : seedBlock 3 328 := by decide +kernel
  have b8516 : seedBlock 4 320 := joinBlocks b8514 b8515
  have b8517 : seedBlock 3 336 := by decide +kernel
  have b8518 : seedBlock 2 344 := by decide +kernel
  have b8519 : seedBlock 1 348 := by decide +kernel
  have b8520 : edgeBlock 15 719 4 0 := by decide +kernel
  have b8521 : edgeBlock 15 719 4 16 := by decide +kernel
  have b8522 : edgeBlock 15 719 5 0 := joinBlocks b8520 b8521
  have b8523 : edgeBlock 15 719 5 32 := by decide +kernel
  have b8524 : edgeBlock 15 719 6 0 := joinBlocks b8522 b8523
  have b8525 : edgeBlock 15 719 6 64 := by decide +kernel
  have b8526 : edgeBlock 15 719 7 0 := joinBlocks b8524 b8525
  have b8527 : edgeBlock 15 719 7 128 := by decide +kernel
  exact ⟨b8516, b8517, b8518, b8519, b8526, b8527⟩

set_option maxHeartbeats 0 in
private theorem grp533 : seedBlock 5 320 ∧ seedBlock 2 352 := by
  have b8528 : edgeBlock 15 719 8 0 := joinBlocks grp532.2.2.2.2.1 grp532.2.2.2.2.2
  have b8529 : edgeBlock 15 719 8 256 := by decide +kernel
  have b8530 : edgeBlock 15 719 9 0 := joinBlocks b8528 b8529
  have b8531 : edgeBlock 15 719 9 512 := by decide +kernel
  have b8532 : edgeBlock 15 719 10 0 := joinBlocks b8530 b8531
  have b8533 : edgeBlock 15 719 10 1024 := by decide +kernel
  have b8534 : edgeBlock 15 719 11 0 := joinBlocks b8532 b8533
  have b8535 : passed 16 719 := fromEdges (by decide +kernel) b8534
  have b8536 : seedBlock 0 350 := seedFromChild b8535
  have b8537 : seedBlock 0 351 := by decide +kernel
  have b8538 : seedBlock 1 350 := joinBlocks b8536 b8537
  have b8539 : seedBlock 2 348 := joinBlocks grp532.2.2.2.1 b8538
  have b8540 : seedBlock 3 344 := joinBlocks grp532.2.2.1 b8539
  have b8541 : seedBlock 4 336 := joinBlocks grp532.2.1 b8540
  have b8542 : seedBlock 5 320 := joinBlocks grp532.1 b8541
  have b8543 : seedBlock 2 352 := by decide +kernel
  exact ⟨b8542, b8543⟩

set_option maxHeartbeats 0 in
private theorem grp534 : seedBlock 0 356 ∧ seedBlock 0 357 := by
  have b8544 : seedBlock 0 356 := by decide +kernel
  have b8545 : edgeBlock 15 733 5 0 := by decide +kernel
  have b8546 : edgeBlock 15 733 5 32 := by decide +kernel
  have b8547 : edgeBlock 15 733 6 0 := joinBlocks b8545 b8546
  have b8548 : edgeBlock 15 733 6 64 := by decide +kernel
  have b8549 : edgeBlock 15 733 7 0 := joinBlocks b8547 b8548
  have b8550 : edgeBlock 15 733 7 128 := by decide +kernel
  have b8551 : edgeBlock 15 733 8 0 := joinBlocks b8549 b8550
  have b8552 : edgeBlock 15 733 8 256 := by decide +kernel
  have b8553 : edgeBlock 15 733 9 0 := joinBlocks b8551 b8552
  have b8554 : edgeBlock 15 733 9 512 := by decide +kernel
  have b8555 : edgeBlock 15 733 10 0 := joinBlocks b8553 b8554
  have b8556 : edgeBlock 15 733 10 1024 := by decide +kernel
  have b8557 : edgeBlock 15 733 11 0 := joinBlocks b8555 b8556
  have b8558 : passed 16 733 := fromEdges (by decide +kernel) b8557
  have b8559 : seedBlock 0 357 := seedFromChild b8558
  exact ⟨b8544, b8559⟩

set_option maxHeartbeats 0 in
private theorem grp535 : seedBlock 3 352 ∧ seedBlock 1 360 ∧ seedBlock 0 362 := by
  have b8560 : seedBlock 1 356 := joinBlocks grp534.1 grp534.2
  have b8561 : seedBlock 1 358 := by decide +kernel
  have b8562 : seedBlock 2 356 := joinBlocks b8560 b8561
  have b8563 : seedBlock 3 352 := joinBlocks grp533.2 b8562
  have b8564 : seedBlock 1 360 := by decide +kernel
  have b8565 : edgeBlock 15 743 7 0 := by decide +kernel
  have b8566 : edgeBlock 15 743 7 128 := by decide +kernel
  have b8567 : edgeBlock 15 743 8 0 := joinBlocks b8565 b8566
  have b8568 : edgeBlock 15 743 8 256 := by decide +kernel
  have b8569 : edgeBlock 15 743 9 0 := joinBlocks b8567 b8568
  have b8570 : edgeBlock 15 743 9 512 := by decide +kernel
  have b8571 : edgeBlock 15 743 10 0 := joinBlocks b8569 b8570
  have b8572 : edgeBlock 15 743 10 1024 := by decide +kernel
  have b8573 : edgeBlock 15 743 11 0 := joinBlocks b8571 b8572
  have b8574 : passed 16 743 := fromEdges (by decide +kernel) b8573
  have b8575 : seedBlock 0 362 := seedFromChild b8574
  exact ⟨b8563, b8564, b8575⟩

set_option maxHeartbeats 0 in
private theorem grp536 : seedBlock 2 360 ∧ seedBlock 1 364 ∧ seedBlock 0 366 ∧ seedBlock 0 367 := by
  have b8576 : seedBlock 0 363 := by decide +kernel
  have b8577 : seedBlock 1 362 := joinBlocks grp535.2.2 b8576
  have b8578 : seedBlock 2 360 := joinBlocks grp535.2.1 b8577
  have b8579 : seedBlock 1 364 := by decide +kernel
  have b8580 : edgeBlock 15 751 7 0 := by decide +kernel
  have b8581 : edgeBlock 15 751 7 128 := by decide +kernel
  have b8582 : edgeBlock 15 751 8 0 := joinBlocks b8580 b8581
  have b8583 : edgeBlock 15 751 8 256 := by decide +kernel
  have b8584 : edgeBlock 15 751 9 0 := joinBlocks b8582 b8583
  have b8585 : edgeBlock 15 751 9 512 := by decide +kernel
  have b8586 : edgeBlock 15 751 10 0 := joinBlocks b8584 b8585
  have b8587 : edgeBlock 15 751 10 1024 := by decide +kernel
  have b8588 : edgeBlock 15 751 11 0 := joinBlocks b8586 b8587
  have b8589 : passed 16 751 := fromEdges (by decide +kernel) b8588
  have b8590 : seedBlock 0 366 := seedFromChild b8589
  have b8591 : seedBlock 0 367 := by decide +kernel
  exact ⟨b8578, b8579, b8590, b8591⟩

set_option maxHeartbeats 0 in
private theorem grp537 : seedBlock 4 352 ∧ seedBlock 1 368 ∧ seedBlock 0 370 ∧ edgeBlock 15 761 0 0 ∧ edgeBlock 15 761 0 1 := by
  have b8592 : seedBlock 1 366 := joinBlocks grp536.2.2.1 grp536.2.2.2
  have b8593 : seedBlock 2 364 := joinBlocks grp536.2.1 b8592
  have b8594 : seedBlock 3 360 := joinBlocks grp536.1 b8593
  have b8595 : seedBlock 4 352 := joinBlocks grp535.1 b8594
  have b8596 : seedBlock 1 368 := by decide +kernel
  have b8597 : seedBlock 0 370 := by decide +kernel
  have b8598 : edgeBlock 14 2999 8 0 := by decide +kernel
  have b8599 : edgeBlock 14 2999 8 256 := by decide +kernel
  have b8600 : edgeBlock 14 2999 9 0 := joinBlocks b8598 b8599
  have b8601 : edgeBlock 14 2999 9 512 := by decide +kernel
  have b8602 : edgeBlock 14 2999 10 0 := joinBlocks b8600 b8601
  have b8603 : edgeBlock 14 2999 10 1024 := by decide +kernel
  have b8604 : edgeBlock 14 2999 11 0 := joinBlocks b8602 b8603
  have b8605 : passed 15 2999 := fromEdges (by decide +kernel) b8604
  have b8606 : edgeBlock 15 761 0 0 := fromChild (p := 2999) (by decide +kernel) b8605
  have b8607 : edgeBlock 15 761 0 1 := by decide +kernel
  exact ⟨b8595, b8596, b8597, b8606, b8607⟩

set_option maxHeartbeats 0 in
private theorem grp538 : edgeBlock 15 761 8 0 ∧ edgeBlock 15 761 8 256 := by
  have b8608 : edgeBlock 15 761 1 0 := joinBlocks grp537.2.2.2.1 grp537.2.2.2.2
  have b8609 : edgeBlock 15 761 1 2 := by decide +kernel
  have b8610 : edgeBlock 15 761 2 0 := joinBlocks b8608 b8609
  have b8611 : edgeBlock 15 761 2 4 := by decide +kernel
  have b8612 : edgeBlock 15 761 3 0 := joinBlocks b8610 b8611
  have b8613 : edgeBlock 15 761 3 8 := by decide +kernel
  have b8614 : edgeBlock 15 761 4 0 := joinBlocks b8612 b8613
  have b8615 : edgeBlock 15 761 4 16 := by decide +kernel
  have b8616 : edgeBlock 15 761 5 0 := joinBlocks b8614 b8615
  have b8617 : edgeBlock 15 761 5 32 := by decide +kernel
  have b8618 : edgeBlock 15 761 6 0 := joinBlocks b8616 b8617
  have b8619 : edgeBlock 15 761 6 64 := by decide +kernel
  have b8620 : edgeBlock 15 761 7 0 := joinBlocks b8618 b8619
  have b8621 : edgeBlock 15 761 7 128 := by decide +kernel
  have b8622 : edgeBlock 15 761 8 0 := joinBlocks b8620 b8621
  have b8623 : edgeBlock 15 761 8 256 := by decide +kernel
  exact ⟨b8622, b8623⟩

set_option maxHeartbeats 0 in
private theorem grp539 : seedBlock 7 256 := by
  have b8624 : edgeBlock 15 761 9 0 := joinBlocks grp538.1 grp538.2
  have b8625 : edgeBlock 15 761 9 512 := by decide +kernel
  have b8626 : edgeBlock 15 761 10 0 := joinBlocks b8624 b8625
  have b8627 : edgeBlock 15 761 10 1024 := by decide +kernel
  have b8628 : edgeBlock 15 761 11 0 := joinBlocks b8626 b8627
  have b8629 : passed 16 761 := fromEdges (by decide +kernel) b8628
  have b8630 : seedBlock 0 371 := seedFromChild b8629
  have b8631 : seedBlock 1 370 := joinBlocks grp537.2.2.1 b8630
  have b8632 : seedBlock 2 368 := joinBlocks grp537.2.1 b8631
  have b8633 : seedBlock 2 372 := by decide +kernel
  have b8634 : seedBlock 3 368 := joinBlocks b8632 b8633
  have b8635 : seedBlock 3 376 := by decide +kernel
  have b8636 : seedBlock 4 368 := joinBlocks b8634 b8635
  have b8637 : seedBlock 5 352 := joinBlocks grp537.1 b8636
  have b8638 : seedBlock 6 320 := joinBlocks grp533.1 b8637
  have b8639 : seedBlock 7 256 := joinBlocks grp527 b8638
  exact b8639

set_option maxHeartbeats 0 in
private theorem grp540 : seedBlock 2 384 ∧ seedBlock 2 388 := by
  have b8640 : edgeBlock 15 787 7 0 := by decide +kernel
  have b8641 : edgeBlock 15 787 7 128 := by decide +kernel
  have b8642 : edgeBlock 15 787 8 0 := joinBlocks b8640 b8641
  have b8643 : edgeBlock 15 787 8 256 := by decide +kernel
  have b8644 : edgeBlock 15 787 9 0 := joinBlocks b8642 b8643
  have b8645 : edgeBlock 15 787 9 512 := by decide +kernel
  have b8646 : edgeBlock 15 787 10 0 := joinBlocks b8644 b8645
  have b8647 : edgeBlock 15 787 10 1024 := by decide +kernel
  have b8648 : edgeBlock 15 787 11 0 := joinBlocks b8646 b8647
  have b8649 : passed 16 787 := fromEdges (by decide +kernel) b8648
  have b8650 : seedBlock 0 384 := seedFromChild b8649
  have b8651 : seedBlock 0 385 := by decide +kernel
  have b8652 : seedBlock 1 384 := joinBlocks b8650 b8651
  have b8653 : seedBlock 1 386 := by decide +kernel
  have b8654 : seedBlock 2 384 := joinBlocks b8652 b8653
  have b8655 : seedBlock 2 388 := by decide +kernel
  exact ⟨b8654, b8655⟩

set_option maxHeartbeats 0 in
private theorem grp541 : seedBlock 3 384 ∧ seedBlock 1 392 ∧ seedBlock 0 394 ∧ edgeBlock 15 809 0 0 := by
  have b8656 : seedBlock 3 384 := joinBlocks grp540.1 grp540.2
  have b8657 : seedBlock 1 392 := by decide +kernel
  have b8658 : seedBlock 0 394 := by decide +kernel
  have b8659 : edgeBlock 14 2879 6 0 := by decide +kernel
  have b8660 : edgeBlock 14 2879 6 64 := by decide +kernel
  have b8661 : edgeBlock 14 2879 7 0 := joinBlocks b8659 b8660
  have b8662 : edgeBlock 14 2879 7 128 := by decide +kernel
  have b8663 : edgeBlock 14 2879 8 0 := joinBlocks b8661 b8662
  have b8664 : edgeBlock 14 2879 8 256 := by decide +kernel
  have b8665 : edgeBlock 14 2879 9 0 := joinBlocks b8663 b8664
  have b8666 : edgeBlock 14 2879 9 512 := by decide +kernel
  have b8667 : edgeBlock 14 2879 10 0 := joinBlocks b8665 b8666
  have b8668 : edgeBlock 14 2879 10 1024 := by decide +kernel
  have b8669 : edgeBlock 14 2879 11 0 := joinBlocks b8667 b8668
  have b8670 : passed 15 2879 := fromEdges (by decide +kernel) b8669
  have b8671 : edgeBlock 15 809 0 0 := fromChild (p := 2879) (by decide +kernel) b8670
  exact ⟨b8656, b8657, b8658, b8671⟩

set_option maxHeartbeats 0 in
private theorem grp542 : edgeBlock 15 809 8 0 := by
  have b8672 : edgeBlock 15 809 0 1 := by decide +kernel
  have b8673 : edgeBlock 15 809 1 0 := joinBlocks grp541.2.2.2 b8672
  have b8674 : edgeBlock 15 809 1 2 := by decide +kernel
  have b8675 : edgeBlock 15 809 2 0 := joinBlocks b8673 b8674
  have b8676 : edgeBlock 15 809 2 4 := by decide +kernel
  have b8677 : edgeBlock 15 809 3 0 := joinBlocks b8675 b8676
  have b8678 : edgeBlock 15 809 3 8 := by decide +kernel
  have b8679 : edgeBlock 15 809 4 0 := joinBlocks b8677 b8678
  have b8680 : edgeBlock 15 809 4 16 := by decide +kernel
  have b8681 : edgeBlock 15 809 5 0 := joinBlocks b8679 b8680
  have b8682 : edgeBlock 15 809 5 32 := by decide +kernel
  have b8683 : edgeBlock 15 809 6 0 := joinBlocks b8681 b8682
  have b8684 : edgeBlock 15 809 6 64 := by decide +kernel
  have b8685 : edgeBlock 15 809 7 0 := joinBlocks b8683 b8684
  have b8686 : edgeBlock 15 809 7 128 := by decide +kernel
  have b8687 : edgeBlock 15 809 8 0 := joinBlocks b8685 b8686
  exact b8687

set_option maxHeartbeats 0 in
private theorem grp543 : seedBlock 4 384 ∧ seedBlock 2 400 ∧ seedBlock 0 404 ∧ edgeBlock 15 829 3 0 := by
  have b8688 : edgeBlock 15 809 8 256 := by decide +kernel
  have b8689 : edgeBlock 15 809 9 0 := joinBlocks grp542 b8688
  have b8690 : edgeBlock 15 809 9 512 := by decide +kernel
  have b8691 : edgeBlock 15 809 10 0 := joinBlocks b8689 b8690
  have b8692 : edgeBlock 15 809 10 1024 := by decide +kernel
  have b8693 : edgeBlock 15 809 11 0 := joinBlocks b8691 b8692
  have b8694 : passed 16 809 := fromEdges (by decide +kernel) b8693
  have b8695 : seedBlock 0 395 := seedFromChild b8694
  have b8696 : seedBlock 1 394 := joinBlocks grp541.2.2.1 b8695
  have b8697 : seedBlock 2 392 := joinBlocks grp541.2.1 b8696
  have b8698 : seedBlock 2 396 := by decide +kernel
  have b8699 : seedBlock 3 392 := joinBlocks b8697 b8698
  have b8700 : seedBlock 4 384 := joinBlocks grp541.1 b8699
  have b8701 : seedBlock 2 400 := by decide +kernel
  have b8702 : seedBlock 0 404 := by decide +kernel
  have b8703 : edgeBlock 15 829 3 0 := by decide +kernel
  exact ⟨b8700, b8701, b8702, b8703⟩

set_option maxHeartbeats 0 in
private theorem grp544 : edgeBlock 15 829 11 0 := by
  have b8704 : edgeBlock 15 829 3 8 := by decide +kernel
  have b8705 : edgeBlock 15 829 4 0 := joinBlocks grp543.2.2.2 b8704
  have b8706 : edgeBlock 15 829 4 16 := by decide +kernel
  have b8707 : edgeBlock 15 829 5 0 := joinBlocks b8705 b8706
  have b8708 : edgeBlock 15 829 5 32 := by decide +kernel
  have b8709 : edgeBlock 15 829 6 0 := joinBlocks b8707 b8708
  have b8710 : edgeBlock 15 829 6 64 := by decide +kernel
  have b8711 : edgeBlock 15 829 7 0 := joinBlocks b8709 b8710
  have b8712 : edgeBlock 15 829 7 128 := by decide +kernel
  have b8713 : edgeBlock 15 829 8 0 := joinBlocks b8711 b8712
  have b8714 : edgeBlock 15 829 8 256 := by decide +kernel
  have b8715 : edgeBlock 15 829 9 0 := joinBlocks b8713 b8714
  have b8716 : edgeBlock 15 829 9 512 := by decide +kernel
  have b8717 : edgeBlock 15 829 10 0 := joinBlocks b8715 b8716
  have b8718 : edgeBlock 15 829 10 1024 := by decide +kernel
  have b8719 : edgeBlock 15 829 11 0 := joinBlocks b8717 b8718
  exact b8719

set_option maxHeartbeats 0 in
private theorem grp545 : seedBlock 5 384 ∧ seedBlock 3 416 ∧ seedBlock 2 424 ∧ seedBlock 0 428 := by
  have b8720 : passed 16 829 := fromEdges (by decide +kernel) grp544
  have b8721 : seedBlock 0 405 := seedFromChild b8720
  have b8722 : seedBlock 1 404 := joinBlocks grp543.2.2.1 b8721
  have b8723 : seedBlock 1 406 := by decide +kernel
  have b8724 : seedBlock 2 404 := joinBlocks b8722 b8723
  have b8725 : seedBlock 3 400 := joinBlocks grp543.2.1 b8724
  have b8726 : seedBlock 3 408 := by decide +kernel
  have b8727 : seedBlock 4 400 := joinBlocks b8725 b8726
  have b8728 : seedBlock 5 384 := joinBlocks grp543.1 b8727
  have b8729 : seedBlock 2 416 := by decide +kernel
  have b8730 : seedBlock 1 420 := by decide +kernel
  have b8731 : seedBlock 1 422 := by decide +kernel
  have b8732 : seedBlock 2 420 := joinBlocks b8730 b8731
  have b8733 : seedBlock 3 416 := joinBlocks b8729 b8732
  have b8734 : seedBlock 2 424 := by decide +kernel
  have b8735 : seedBlock 0 428 := by decide +kernel
  exact ⟨b8728, b8733, b8734, b8735⟩

set_option maxHeartbeats 0 in
private theorem grp546 : seedBlock 4 416 := by
  have b8736 : edgeBlock 15 877 7 0 := by decide +kernel
  have b8737 : edgeBlock 15 877 7 128 := by decide +kernel
  have b8738 : edgeBlock 15 877 8 0 := joinBlocks b8736 b8737
  have b8739 : edgeBlock 15 877 8 256 := by decide +kernel
  have b8740 : edgeBlock 15 877 9 0 := joinBlocks b8738 b8739
  have b8741 : edgeBlock 15 877 9 512 := by decide +kernel
  have b8742 : edgeBlock 15 877 10 0 := joinBlocks b8740 b8741
  have b8743 : edgeBlock 15 877 10 1024 := by decide +kernel
  have b8744 : edgeBlock 15 877 11 0 := joinBlocks b8742 b8743
  have b8745 : passed 16 877 := fromEdges (by decide +kernel) b8744
  have b8746 : seedBlock 0 429 := seedFromChild b8745
  have b8747 : seedBlock 1 428 := joinBlocks grp545.2.2.2 b8746
  have b8748 : seedBlock 1 430 := by decide +kernel
  have b8749 : seedBlock 2 428 := joinBlocks b8747 b8748
  have b8750 : seedBlock 3 424 := joinBlocks grp545.2.2.1 b8749
  have b8751 : seedBlock 4 416 := joinBlocks grp545.2.1 b8750
  exact b8751

set_option maxHeartbeats 0 in
private theorem grp547 : seedBlock 6 384 ∧ seedBlock 1 448 ∧ edgeBlock 15 919 8 0 ∧ edgeBlock 15 919 8 256 := by
  have b8752 : seedBlock 4 432 := by decide +kernel
  have b8753 : seedBlock 5 416 := joinBlocks grp546 b8752
  have b8754 : seedBlock 6 384 := joinBlocks grp545.1 b8753
  have b8755 : seedBlock 1 448 := by decide +kernel
  have b8756 : edgeBlock 15 919 3 0 := by decide +kernel
  have b8757 : edgeBlock 15 919 3 8 := by decide +kernel
  have b8758 : edgeBlock 15 919 4 0 := joinBlocks b8756 b8757
  have b8759 : edgeBlock 15 919 4 16 := by decide +kernel
  have b8760 : edgeBlock 15 919 5 0 := joinBlocks b8758 b8759
  have b8761 : edgeBlock 15 919 5 32 := by decide +kernel
  have b8762 : edgeBlock 15 919 6 0 := joinBlocks b8760 b8761
  have b8763 : edgeBlock 15 919 6 64 := by decide +kernel
  have b8764 : edgeBlock 15 919 7 0 := joinBlocks b8762 b8763
  have b8765 : edgeBlock 15 919 7 128 := by decide +kernel
  have b8766 : edgeBlock 15 919 8 0 := joinBlocks b8764 b8765
  have b8767 : edgeBlock 15 919 8 256 := by decide +kernel
  exact ⟨b8754, b8755, b8766, b8767⟩

set_option maxHeartbeats 0 in
private theorem grp548 : seedBlock 4 448 ∧ seedBlock 3 464 ∧ seedBlock 2 472 := by
  have b8768 : edgeBlock 15 919 9 0 := joinBlocks grp547.2.2.1 grp547.2.2.2
  have b8769 : edgeBlock 15 919 9 512 := by decide +kernel
  have b8770 : edgeBlock 15 919 10 0 := joinBlocks b8768 b8769
  have b8771 : edgeBlock 15 919 10 1024 := by decide +kernel
  have b8772 : edgeBlock 15 919 11 0 := joinBlocks b8770 b8771
  have b8773 : passed 16 919 := fromEdges (by decide +kernel) b8772
  have b8774 : seedBlock 0 450 := seedFromChild b8773
  have b8775 : seedBlock 0 451 := by decide +kernel
  have b8776 : seedBlock 1 450 := joinBlocks b8774 b8775
  have b8777 : seedBlock 2 448 := joinBlocks grp547.2.1 b8776
  have b8778 : seedBlock 2 452 := by decide +kernel
  have b8779 : seedBlock 3 448 := joinBlocks b8777 b8778
  have b8780 : seedBlock 3 456 := by decide +kernel
  have b8781 : seedBlock 4 448 := joinBlocks b8779 b8780
  have b8782 : seedBlock 3 464 := by decide +kernel
  have b8783 : seedBlock 2 472 := by decide +kernel
  exact ⟨b8781, b8782, b8783⟩

set_option maxHeartbeats 0 in
private theorem grp549 : seedBlock 5 448 ∧ seedBlock 3 480 ∧ seedBlock 0 488 ∧ edgeBlock 15 997 4 0 ∧ edgeBlock 15 997 4 16 := by
  have b8784 : seedBlock 1 476 := by decide +kernel
  have b8785 : seedBlock 1 478 := by decide +kernel
  have b8786 : seedBlock 2 476 := joinBlocks b8784 b8785
  have b8787 : seedBlock 3 472 := joinBlocks grp548.2.2 b8786
  have b8788 : seedBlock 4 464 := joinBlocks grp548.2.1 b8787
  have b8789 : seedBlock 5 448 := joinBlocks grp548.1 b8788
  have b8790 : seedBlock 2 480 := by decide +kernel
  have b8791 : seedBlock 2 484 := by decide +kernel
  have b8792 : seedBlock 3 480 := joinBlocks b8790 b8791
  have b8793 : seedBlock 0 488 := by decide +kernel
  have b8794 : edgeBlock 15 997 2 0 := by decide +kernel
  have b8795 : edgeBlock 15 997 2 4 := by decide +kernel
  have b8796 : edgeBlock 15 997 3 0 := joinBlocks b8794 b8795
  have b8797 : edgeBlock 15 997 3 8 := by decide +kernel
  have b8798 : edgeBlock 15 997 4 0 := joinBlocks b8796 b8797
  have b8799 : edgeBlock 15 997 4 16 := by decide +kernel
  exact ⟨b8789, b8792, b8793, b8798, b8799⟩

set_option maxHeartbeats 0 in
private theorem grp550 : seedBlock 1 488 := by
  have b8800 : edgeBlock 15 997 5 0 := joinBlocks grp549.2.2.2.1 grp549.2.2.2.2
  have b8801 : edgeBlock 15 997 5 32 := by decide +kernel
  have b8802 : edgeBlock 15 997 6 0 := joinBlocks b8800 b8801
  have b8803 : edgeBlock 15 997 6 64 := by decide +kernel
  have b8804 : edgeBlock 15 997 7 0 := joinBlocks b8802 b8803
  have b8805 : edgeBlock 15 997 7 128 := by decide +kernel
  have b8806 : edgeBlock 15 997 8 0 := joinBlocks b8804 b8805
  have b8807 : edgeBlock 15 997 8 256 := by decide +kernel
  have b8808 : edgeBlock 15 997 9 0 := joinBlocks b8806 b8807
  have b8809 : edgeBlock 15 997 9 512 := by decide +kernel
  have b8810 : edgeBlock 15 997 10 0 := joinBlocks b8808 b8809
  have b8811 : edgeBlock 15 997 10 1024 := by decide +kernel
  have b8812 : edgeBlock 15 997 11 0 := joinBlocks b8810 b8811
  have b8813 : passed 16 997 := fromEdges (by decide +kernel) b8812
  have b8814 : seedBlock 0 489 := seedFromChild b8813
  have b8815 : seedBlock 1 488 := joinBlocks grp549.2.2.1 b8814
  exact b8815

set_option maxHeartbeats 0 in
private theorem grp551 : seedBlock 4 480 ∧ seedBlock 1 496 := by
  have b8816 : seedBlock 1 490 := by decide +kernel
  have b8817 : seedBlock 2 488 := joinBlocks grp550 b8816
  have b8818 : seedBlock 2 492 := by decide +kernel
  have b8819 : seedBlock 3 488 := joinBlocks b8817 b8818
  have b8820 : seedBlock 4 480 := joinBlocks grp549.2.1 b8819
  have b8821 : seedBlock 0 496 := by decide +kernel
  have b8822 : edgeBlock 15 1013 8 0 := by decide +kernel
  have b8823 : edgeBlock 15 1013 8 256 := by decide +kernel
  have b8824 : edgeBlock 15 1013 9 0 := joinBlocks b8822 b8823
  have b8825 : edgeBlock 15 1013 9 512 := by decide +kernel
  have b8826 : edgeBlock 15 1013 10 0 := joinBlocks b8824 b8825
  have b8827 : edgeBlock 15 1013 10 1024 := by decide +kernel
  have b8828 : edgeBlock 15 1013 11 0 := joinBlocks b8826 b8827
  have b8829 : passed 16 1013 := fromEdges (by decide +kernel) b8828
  have b8830 : seedBlock 0 497 := seedFromChild b8829
  have b8831 : seedBlock 1 496 := joinBlocks b8821 b8830
  exact ⟨b8820, b8831⟩

set_option maxHeartbeats 0 in
private theorem grp552 : seedBlock 2 496 ∧ edgeBlock 15 1019 2 0 ∧ edgeBlock 15 1019 2 4 := by
  have b8832 : seedBlock 1 498 := by decide +kernel
  have b8833 : seedBlock 2 496 := joinBlocks grp551.2 b8832
  have b8834 : edgeBlock 15 1019 0 0 := by decide +kernel
  have b8835 : edgeBlock 14 6011 7 0 := by decide +kernel
  have b8836 : edgeBlock 14 6011 7 128 := by decide +kernel
  have b8837 : edgeBlock 14 6011 8 0 := joinBlocks b8835 b8836
  have b8838 : edgeBlock 14 6011 8 256 := by decide +kernel
  have b8839 : edgeBlock 14 6011 9 0 := joinBlocks b8837 b8838
  have b8840 : edgeBlock 14 6011 9 512 := by decide +kernel
  have b8841 : edgeBlock 14 6011 10 0 := joinBlocks b8839 b8840
  have b8842 : passed 15 6011 := fromEdges (by decide +kernel) b8841
  have b8843 : edgeBlock 15 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b8842
  have b8844 : edgeBlock 15 1019 1 0 := joinBlocks b8834 b8843
  have b8845 : edgeBlock 15 1019 1 2 := by decide +kernel
  have b8846 : edgeBlock 15 1019 2 0 := joinBlocks b8844 b8845
  have b8847 : edgeBlock 15 1019 2 4 := by decide +kernel
  exact ⟨b8833, b8846, b8847⟩

set_option maxHeartbeats 0 in
private theorem grp553 : edgeBlock 15 1019 10 0 ∧ edgeBlock 15 1019 10 1024 := by
  have b8848 : edgeBlock 15 1019 3 0 := joinBlocks grp552.2.1 grp552.2.2
  have b8849 : edgeBlock 15 1019 3 8 := by decide +kernel
  have b8850 : edgeBlock 15 1019 4 0 := joinBlocks b8848 b8849
  have b8851 : edgeBlock 15 1019 4 16 := by decide +kernel
  have b8852 : edgeBlock 15 1019 5 0 := joinBlocks b8850 b8851
  have b8853 : edgeBlock 15 1019 5 32 := by decide +kernel
  have b8854 : edgeBlock 15 1019 6 0 := joinBlocks b8852 b8853
  have b8855 : edgeBlock 15 1019 6 64 := by decide +kernel
  have b8856 : edgeBlock 15 1019 7 0 := joinBlocks b8854 b8855
  have b8857 : edgeBlock 15 1019 7 128 := by decide +kernel
  have b8858 : edgeBlock 15 1019 8 0 := joinBlocks b8856 b8857
  have b8859 : edgeBlock 15 1019 8 256 := by decide +kernel
  have b8860 : edgeBlock 15 1019 9 0 := joinBlocks b8858 b8859
  have b8861 : edgeBlock 15 1019 9 512 := by decide +kernel
  have b8862 : edgeBlock 15 1019 10 0 := joinBlocks b8860 b8861
  have b8863 : edgeBlock 15 1019 10 1024 := by decide +kernel
  exact ⟨b8862, b8863⟩

set_option maxHeartbeats 0 in
private theorem grp554 : seedBlock 3 496 ∧ seedBlock 1 504 ∧ edgeBlock 15 1031 10 0 := by
  have b8864 : edgeBlock 15 1019 11 0 := joinBlocks grp553.1 grp553.2
  have b8865 : passed 16 1019 := fromEdges (by decide +kernel) b8864
  have b8866 : seedBlock 0 500 := seedFromChild b8865
  have b8867 : seedBlock 0 501 := by decide +kernel
  have b8868 : seedBlock 1 500 := joinBlocks b8866 b8867
  have b8869 : seedBlock 1 502 := by decide +kernel
  have b8870 : seedBlock 2 500 := joinBlocks b8868 b8869
  have b8871 : seedBlock 3 496 := joinBlocks grp552.1 b8870
  have b8872 : seedBlock 1 504 := by decide +kernel
  have b8873 : edgeBlock 15 1031 7 0 := by decide +kernel
  have b8874 : edgeBlock 15 1031 7 128 := by decide +kernel
  have b8875 : edgeBlock 15 1031 8 0 := joinBlocks b8873 b8874
  have b8876 : edgeBlock 15 1031 8 256 := by decide +kernel
  have b8877 : edgeBlock 15 1031 9 0 := joinBlocks b8875 b8876
  have b8878 : edgeBlock 15 1031 9 512 := by decide +kernel
  have b8879 : edgeBlock 15 1031 10 0 := joinBlocks b8877 b8878
  exact ⟨b8871, b8872, b8879⟩

set_option maxHeartbeats 0 in
private theorem grp555 : seedBlock 9 0 ∧ seedBlock 3 512 ∧ seedBlock 1 520 ∧ seedBlock 1 522 := by
  have b8880 : passed 16 1031 := fromEdges (by decide +kernel) grp554.2.2
  have b8881 : seedBlock 0 506 := seedFromChild b8880
  have b8882 : seedBlock 0 507 := by decide +kernel
  have b8883 : seedBlock 1 506 := joinBlocks b8881 b8882
  have b8884 : seedBlock 2 504 := joinBlocks grp554.2.1 b8883
  have b8885 : seedBlock 2 508 := by decide +kernel
  have b8886 : seedBlock 3 504 := joinBlocks b8884 b8885
  have b8887 : seedBlock 4 496 := joinBlocks grp554.1 b8886
  have b8888 : seedBlock 5 480 := joinBlocks grp551.1 b8887
  have b8889 : seedBlock 6 448 := joinBlocks grp549.1 b8888
  have b8890 : seedBlock 7 384 := joinBlocks grp547.1 b8889
  have b8891 : seedBlock 8 256 := joinBlocks grp539 b8890
  have b8892 : seedBlock 9 0 := joinBlocks grp501.1 b8891
  have b8893 : seedBlock 3 512 := by decide +kernel
  have b8894 : seedBlock 1 520 := by decide +kernel
  have b8895 : seedBlock 1 522 := by decide +kernel
  exact ⟨b8892, b8893, b8894, b8895⟩

set_option maxHeartbeats 0 in
private theorem grp556 : seedBlock 4 512 ∧ seedBlock 3 528 ∧ seedBlock 2 536 ∧ seedBlock 1 540 ∧ edgeBlock 15 1103 4 0 := by
  have b8896 : seedBlock 2 520 := joinBlocks grp555.2.2.1 grp555.2.2.2
  have b8897 : seedBlock 2 524 := by decide +kernel
  have b8898 : seedBlock 3 520 := joinBlocks b8896 b8897
  have b8899 : seedBlock 4 512 := joinBlocks grp555.2.1 b8898
  have b8900 : seedBlock 3 528 := by decide +kernel
  have b8901 : seedBlock 2 536 := by decide +kernel
  have b8902 : seedBlock 1 540 := by decide +kernel
  have b8903 : edgeBlock 15 1103 0 0 := by decide +kernel
  have b8904 : edgeBlock 15 1103 0 1 := by decide +kernel
  have b8905 : edgeBlock 15 1103 1 0 := joinBlocks b8903 b8904
  have b8906 : edgeBlock 15 1103 1 2 := by decide +kernel
  have b8907 : edgeBlock 15 1103 2 0 := joinBlocks b8905 b8906
  have b8908 : edgeBlock 15 1103 2 4 := by decide +kernel
  have b8909 : edgeBlock 15 1103 3 0 := joinBlocks b8907 b8908
  have b8910 : edgeBlock 15 1103 3 8 := by decide +kernel
  have b8911 : edgeBlock 15 1103 4 0 := joinBlocks b8909 b8910
  exact ⟨b8899, b8900, b8901, b8902, b8911⟩

set_option maxHeartbeats 0 in
private theorem grp557 : seedBlock 1 542 := by
  have b8912 : edgeBlock 15 1103 4 16 := by decide +kernel
  have b8913 : edgeBlock 15 1103 5 0 := joinBlocks grp556.2.2.2.2 b8912
  have b8914 : edgeBlock 15 1103 5 32 := by decide +kernel
  have b8915 : edgeBlock 15 1103 6 0 := joinBlocks b8913 b8914
  have b8916 : edgeBlock 15 1103 6 64 := by decide +kernel
  have b8917 : edgeBlock 15 1103 7 0 := joinBlocks b8915 b8916
  have b8918 : edgeBlock 15 1103 7 128 := by decide +kernel
  have b8919 : edgeBlock 15 1103 8 0 := joinBlocks b8917 b8918
  have b8920 : edgeBlock 15 1103 8 256 := by decide +kernel
  have b8921 : edgeBlock 15 1103 9 0 := joinBlocks b8919 b8920
  have b8922 : edgeBlock 15 1103 9 512 := by decide +kernel
  have b8923 : edgeBlock 15 1103 10 0 := joinBlocks b8921 b8922
  have b8924 : passed 16 1103 := fromEdges (by decide +kernel) b8923
  have b8925 : seedBlock 0 542 := seedFromChild b8924
  have b8926 : seedBlock 0 543 := by decide +kernel
  have b8927 : seedBlock 1 542 := joinBlocks b8925 b8926
  exact b8927

set_option maxHeartbeats 0 in
private theorem grp558 : seedBlock 6 512 ∧ seedBlock 4 576 ∧ seedBlock 3 592 ∧ seedBlock 2 600 ∧ seedBlock 2 604 := by
  have b8928 : seedBlock 2 540 := joinBlocks grp556.2.2.2.1 grp557
  have b8929 : seedBlock 3 536 := joinBlocks grp556.2.2.1 b8928
  have b8930 : seedBlock 4 528 := joinBlocks grp556.2.1 b8929
  have b8931 : seedBlock 5 512 := joinBlocks grp556.1 b8930
  have b8932 : seedBlock 4 544 := by decide +kernel
  have b8933 : seedBlock 2 560 := by decide +kernel
  have b8934 : seedBlock 2 564 := by decide +kernel
  have b8935 : seedBlock 3 560 := joinBlocks b8933 b8934
  have b8936 : seedBlock 3 568 := by decide +kernel
  have b8937 : seedBlock 4 560 := joinBlocks b8935 b8936
  have b8938 : seedBlock 5 544 := joinBlocks b8932 b8937
  have b8939 : seedBlock 6 512 := joinBlocks b8931 b8938
  have b8940 : seedBlock 4 576 := by decide +kernel
  have b8941 : seedBlock 3 592 := by decide +kernel
  have b8942 : seedBlock 2 600 := by decide +kernel
  have b8943 : seedBlock 2 604 := by decide +kernel
  exact ⟨b8939, b8940, b8941, b8942, b8943⟩

set_option maxHeartbeats 0 in
private theorem grp559 : seedBlock 5 576 ∧ seedBlock 5 608 := by
  have b8944 : seedBlock 3 600 := joinBlocks grp558.2.2.2.1 grp558.2.2.2.2
  have b8945 : seedBlock 4 592 := joinBlocks grp558.2.2.1 b8944
  have b8946 : seedBlock 5 576 := joinBlocks grp558.2.1 b8945
  have b8947 : seedBlock 4 608 := by decide +kernel
  have b8948 : seedBlock 2 624 := by decide +kernel
  have b8949 : seedBlock 1 628 := by decide +kernel
  have b8950 : seedBlock 1 630 := by decide +kernel
  have b8951 : seedBlock 2 628 := joinBlocks b8949 b8950
  have b8952 : seedBlock 3 624 := joinBlocks b8948 b8951
  have b8953 : seedBlock 1 632 := by decide +kernel
  have b8954 : seedBlock 1 634 := by decide +kernel
  have b8955 : seedBlock 2 632 := joinBlocks b8953 b8954
  have b8956 : seedBlock 2 636 := by decide +kernel
  have b8957 : seedBlock 3 632 := joinBlocks b8955 b8956
  have b8958 : seedBlock 4 624 := joinBlocks b8952 b8957
  have b8959 : seedBlock 5 608 := joinBlocks b8947 b8958
  exact ⟨b8946, b8959⟩

set_option maxHeartbeats 0 in
private theorem grp560 : seedBlock 7 512 ∧ seedBlock 5 640 ∧ seedBlock 4 672 ∧ seedBlock 1 688 ∧ edgeBlock 15 1399 6 0 := by
  have b8960 : seedBlock 6 576 := joinBlocks grp559.1 grp559.2
  have b8961 : seedBlock 7 512 := joinBlocks grp558.1 b8960
  have b8962 : seedBlock 3 640 := by decide +kernel
  have b8963 : seedBlock 1 648 := by decide +kernel
  have b8964 : seedBlock 0 650 := by decide +kernel
  have b8965 : seedBlock 0 651 := by decide +kernel
  have b8966 : seedBlock 1 650 := joinBlocks b8964 b8965
  have b8967 : seedBlock 2 648 := joinBlocks b8963 b8966
  have b8968 : seedBlock 2 652 := by decide +kernel
  have b8969 : seedBlock 3 648 := joinBlocks b8967 b8968
  have b8970 : seedBlock 4 640 := joinBlocks b8962 b8969
  have b8971 : seedBlock 4 656 := by decide +kernel
  have b8972 : seedBlock 5 640 := joinBlocks b8970 b8971
  have b8973 : seedBlock 4 672 := by decide +kernel
  have b8974 : seedBlock 1 688 := by decide +kernel
  have b8975 : edgeBlock 15 1399 6 0 := by decide +kernel
  exact ⟨b8961, b8972, b8973, b8974, b8975⟩

set_option maxHeartbeats 0 in
private theorem grp561 : seedBlock 2 688 ∧ seedBlock 1 692 ∧ seedBlock 0 694 ∧ edgeBlock 15 1409 8 0 := by
  have b8976 : edgeBlock 15 1399 6 64 := by decide +kernel
  have b8977 : edgeBlock 15 1399 7 0 := joinBlocks grp560.2.2.2.2 b8976
  have b8978 : edgeBlock 15 1399 7 128 := by decide +kernel
  have b8979 : edgeBlock 15 1399 8 0 := joinBlocks b8977 b8978
  have b8980 : edgeBlock 15 1399 8 256 := by decide +kernel
  have b8981 : edgeBlock 15 1399 9 0 := joinBlocks b8979 b8980
  have b8982 : edgeBlock 15 1399 9 512 := by decide +kernel
  have b8983 : edgeBlock 15 1399 10 0 := joinBlocks b8981 b8982
  have b8984 : passed 16 1399 := fromEdges (by decide +kernel) b8983
  have b8985 : seedBlock 0 690 := seedFromChild b8984
  have b8986 : seedBlock 0 691 := by decide +kernel
  have b8987 : seedBlock 1 690 := joinBlocks b8985 b8986
  have b8988 : seedBlock 2 688 := joinBlocks grp560.2.2.2.1 b8987
  have b8989 : seedBlock 1 692 := by decide +kernel
  have b8990 : seedBlock 0 694 := by decide +kernel
  have b8991 : edgeBlock 15 1409 8 0 := by decide +kernel
  exact ⟨b8988, b8989, b8990, b8991⟩

set_option maxHeartbeats 0 in
private theorem grp562 : seedBlock 6 640 ∧ seedBlock 5 704 := by
  have b8992 : edgeBlock 15 1409 8 256 := by decide +kernel
  have b8993 : edgeBlock 15 1409 9 0 := joinBlocks grp561.2.2.2 b8992
  have b8994 : edgeBlock 15 1409 9 512 := by decide +kernel
  have b8995 : edgeBlock 15 1409 10 0 := joinBlocks b8993 b8994
  have b8996 : passed 16 1409 := fromEdges (by decide +kernel) b8995
  have b8997 : seedBlock 0 695 := seedFromChild b8996
  have b8998 : seedBlock 1 694 := joinBlocks grp561.2.2.1 b8997
  have b8999 : seedBlock 2 692 := joinBlocks grp561.2.1 b8998
  have b9000 : seedBlock 3 688 := joinBlocks grp561.1 b8999
  have b9001 : seedBlock 3 696 := by decide +kernel
  have b9002 : seedBlock 4 688 := joinBlocks b9000 b9001
  have b9003 : seedBlock 5 672 := joinBlocks grp560.2.2.1 b9002
  have b9004 : seedBlock 6 640 := joinBlocks grp560.2.1 b9003
  have b9005 : seedBlock 4 704 := by decide +kernel
  have b9006 : seedBlock 4 720 := by decide +kernel
  have b9007 : seedBlock 5 704 := joinBlocks b9005 b9006
  exact ⟨b9004, b9007⟩

set_option maxHeartbeats 0 in
private theorem grp563 : seedBlock 8 512 ∧ seedBlock 3 768 ∧ seedBlock 2 776 ∧ seedBlock 1 780 ∧ edgeBlock 15 1583 6 0 := by
  have b9008 : seedBlock 3 736 := by decide +kernel
  have b9009 : seedBlock 3 744 := by decide +kernel
  have b9010 : seedBlock 4 736 := joinBlocks b9008 b9009
  have b9011 : seedBlock 3 752 := by decide +kernel
  have b9012 : seedBlock 2 760 := by decide +kernel
  have b9013 : seedBlock 2 764 := by decide +kernel
  have b9014 : seedBlock 3 760 := joinBlocks b9012 b9013
  have b9015 : seedBlock 4 752 := joinBlocks b9011 b9014
  have b9016 : seedBlock 5 736 := joinBlocks b9010 b9015
  have b9017 : seedBlock 6 704 := joinBlocks grp562.2 b9016
  have b9018 : seedBlock 7 640 := joinBlocks grp562.1 b9017
  have b9019 : seedBlock 8 512 := joinBlocks grp560.1 b9018
  have b9020 : seedBlock 3 768 := by decide +kernel
  have b9021 : seedBlock 2 776 := by decide +kernel
  have b9022 : seedBlock 1 780 := by decide +kernel
  have b9023 : edgeBlock 15 1583 6 0 := by decide +kernel
  exact ⟨b9019, b9020, b9021, b9022, b9023⟩

set_option maxHeartbeats 0 in
private theorem grp564 : seedBlock 4 768 ∧ seedBlock 4 784 := by
  have b9024 : edgeBlock 15 1583 6 64 := by decide +kernel
  have b9025 : edgeBlock 15 1583 7 0 := joinBlocks grp563.2.2.2.2 b9024
  have b9026 : edgeBlock 15 1583 7 128 := by decide +kernel
  have b9027 : edgeBlock 15 1583 8 0 := joinBlocks b9025 b9026
  have b9028 : edgeBlock 15 1583 8 256 := by decide +kernel
  have b9029 : edgeBlock 15 1583 9 0 := joinBlocks b9027 b9028
  have b9030 : edgeBlock 15 1583 9 512 := by decide +kernel
  have b9031 : edgeBlock 15 1583 10 0 := joinBlocks b9029 b9030
  have b9032 : passed 16 1583 := fromEdges (by decide +kernel) b9031
  have b9033 : seedBlock 0 782 := seedFromChild b9032
  have b9034 : seedBlock 0 783 := by decide +kernel
  have b9035 : seedBlock 1 782 := joinBlocks b9033 b9034
  have b9036 : seedBlock 2 780 := joinBlocks grp563.2.2.2.1 b9035
  have b9037 : seedBlock 3 776 := joinBlocks grp563.2.2.1 b9036
  have b9038 : seedBlock 4 768 := joinBlocks grp563.2.1 b9037
  have b9039 : seedBlock 4 784 := by decide +kernel
  exact ⟨b9038, b9039⟩

set_option maxHeartbeats 0 in
private theorem grp565 : seedBlock 5 768 ∧ seedBlock 0 800 ∧ edgeBlock 15 1621 8 0 ∧ edgeBlock 15 1621 8 256 := by
  have b9040 : seedBlock 5 768 := joinBlocks grp564.1 grp564.2
  have b9041 : seedBlock 0 800 := by decide +kernel
  have b9042 : edgeBlock 15 1621 2 0 := by decide +kernel
  have b9043 : edgeBlock 15 1621 2 4 := by decide +kernel
  have b9044 : edgeBlock 15 1621 3 0 := joinBlocks b9042 b9043
  have b9045 : edgeBlock 15 1621 3 8 := by decide +kernel
  have b9046 : edgeBlock 15 1621 4 0 := joinBlocks b9044 b9045
  have b9047 : edgeBlock 15 1621 4 16 := by decide +kernel
  have b9048 : edgeBlock 15 1621 5 0 := joinBlocks b9046 b9047
  have b9049 : edgeBlock 15 1621 5 32 := by decide +kernel
  have b9050 : edgeBlock 15 1621 6 0 := joinBlocks b9048 b9049
  have b9051 : edgeBlock 15 1621 6 64 := by decide +kernel
  have b9052 : edgeBlock 15 1621 7 0 := joinBlocks b9050 b9051
  have b9053 : edgeBlock 15 1621 7 128 := by decide +kernel
  have b9054 : edgeBlock 15 1621 8 0 := joinBlocks b9052 b9053
  have b9055 : edgeBlock 15 1621 8 256 := by decide +kernel
  exact ⟨b9040, b9041, b9054, b9055⟩

set_option maxHeartbeats 0 in
private theorem grp566 : seedBlock 3 800 ∧ seedBlock 0 808 ∧ edgeBlock 15 1637 6 0 := by
  have b9056 : edgeBlock 15 1621 9 0 := joinBlocks grp565.2.2.1 grp565.2.2.2
  have b9057 : edgeBlock 15 1621 9 512 := by decide +kernel
  have b9058 : edgeBlock 15 1621 10 0 := joinBlocks b9056 b9057
  have b9059 : passed 16 1621 := fromEdges (by decide +kernel) b9058
  have b9060 : seedBlock 0 801 := seedFromChild b9059
  have b9061 : seedBlock 1 800 := joinBlocks grp565.2.1 b9060
  have b9062 : seedBlock 1 802 := by decide +kernel
  have b9063 : seedBlock 2 800 := joinBlocks b9061 b9062
  have b9064 : seedBlock 2 804 := by decide +kernel
  have b9065 : seedBlock 3 800 := joinBlocks b9063 b9064
  have b9066 : seedBlock 0 808 := by decide +kernel
  have b9067 : edgeBlock 15 1637 4 0 := by decide +kernel
  have b9068 : edgeBlock 15 1637 4 16 := by decide +kernel
  have b9069 : edgeBlock 15 1637 5 0 := joinBlocks b9067 b9068
  have b9070 : edgeBlock 15 1637 5 32 := by decide +kernel
  have b9071 : edgeBlock 15 1637 6 0 := joinBlocks b9069 b9070
  exact ⟨b9065, b9066, b9071⟩

set_option maxHeartbeats 0 in
private theorem grp567 : seedBlock 4 800 := by
  have b9072 : edgeBlock 15 1637 6 64 := by decide +kernel
  have b9073 : edgeBlock 15 1637 7 0 := joinBlocks grp566.2.2 b9072
  have b9074 : edgeBlock 15 1637 7 128 := by decide +kernel
  have b9075 : edgeBlock 15 1637 8 0 := joinBlocks b9073 b9074
  have b9076 : edgeBlock 15 1637 8 256 := by decide +kernel
  have b9077 : edgeBlock 15 1637 9 0 := joinBlocks b9075 b9076
  have b9078 : edgeBlock 15 1637 9 512 := by decide +kernel
  have b9079 : edgeBlock 15 1637 10 0 := joinBlocks b9077 b9078
  have b9080 : passed 16 1637 := fromEdges (by decide +kernel) b9079
  have b9081 : seedBlock 0 809 := seedFromChild b9080
  have b9082 : seedBlock 1 808 := joinBlocks grp566.2.1 b9081
  have b9083 : seedBlock 1 810 := by decide +kernel
  have b9084 : seedBlock 2 808 := joinBlocks b9082 b9083
  have b9085 : seedBlock 2 812 := by decide +kernel
  have b9086 : seedBlock 3 808 := joinBlocks b9084 b9085
  have b9087 : seedBlock 4 800 := joinBlocks grp566.1 b9086
  exact b9087

set_option maxHeartbeats 0 in
private theorem grp568 : seedBlock 7 768 ∧ seedBlock 4 896 ∧ seedBlock 3 912 ∧ seedBlock 3 920 := by
  have b9088 : seedBlock 3 816 := by decide +kernel
  have b9089 : seedBlock 3 824 := by decide +kernel
  have b9090 : seedBlock 4 816 := joinBlocks b9088 b9089
  have b9091 : seedBlock 5 800 := joinBlocks grp567 b9090
  have b9092 : seedBlock 6 768 := joinBlocks grp565.1 b9091
  have b9093 : seedBlock 4 832 := by decide +kernel
  have b9094 : seedBlock 4 848 := by decide +kernel
  have b9095 : seedBlock 5 832 := joinBlocks b9093 b9094
  have b9096 : seedBlock 4 864 := by decide +kernel
  have b9097 : seedBlock 4 880 := by decide +kernel
  have b9098 : seedBlock 5 864 := joinBlocks b9096 b9097
  have b9099 : seedBlock 6 832 := joinBlocks b9095 b9098
  have b9100 : seedBlock 7 768 := joinBlocks b9092 b9099
  have b9101 : seedBlock 4 896 := by decide +kernel
  have b9102 : seedBlock 3 912 := by decide +kernel
  have b9103 : seedBlock 3 920 := by decide +kernel
  exact ⟨b9100, b9101, b9102, b9103⟩

set_option maxHeartbeats 0 in
private theorem grp569 : seedBlock 7 896 := by
  have b9104 : seedBlock 4 912 := joinBlocks grp568.2.2.1 grp568.2.2.2
  have b9105 : seedBlock 5 896 := joinBlocks grp568.2.1 b9104
  have b9106 : seedBlock 4 928 := by decide +kernel
  have b9107 : seedBlock 3 944 := by decide +kernel
  have b9108 : seedBlock 3 952 := by decide +kernel
  have b9109 : seedBlock 4 944 := joinBlocks b9107 b9108
  have b9110 : seedBlock 5 928 := joinBlocks b9106 b9109
  have b9111 : seedBlock 6 896 := joinBlocks b9105 b9110
  have b9112 : seedBlock 5 960 := by decide +kernel
  have b9113 : seedBlock 4 992 := by decide +kernel
  have b9114 : seedBlock 3 1008 := by decide +kernel
  have b9115 : seedBlock 3 1016 := by decide +kernel
  have b9116 : seedBlock 4 1008 := joinBlocks b9114 b9115
  have b9117 : seedBlock 5 992 := joinBlocks b9113 b9116
  have b9118 : seedBlock 6 960 := joinBlocks b9112 b9117
  have b9119 : seedBlock 7 896 := joinBlocks b9111 b9118
  exact b9119

set_option maxHeartbeats 0 in
private theorem grp570 : seedBlock 10 0 ∧ seedBlock 6 1024 := by
  have b9120 : seedBlock 8 768 := joinBlocks grp568.1 grp569
  have b9121 : seedBlock 9 512 := joinBlocks grp563.1 b9120
  have b9122 : seedBlock 10 0 := joinBlocks grp555.1 b9121
  have b9123 : seedBlock 4 1024 := by decide +kernel
  have b9124 : seedBlock 3 1040 := by decide +kernel
  have b9125 : seedBlock 3 1048 := by decide +kernel
  have b9126 : seedBlock 4 1040 := joinBlocks b9124 b9125
  have b9127 : seedBlock 5 1024 := joinBlocks b9123 b9126
  have b9128 : seedBlock 2 1056 := by decide +kernel
  have b9129 : seedBlock 2 1060 := by decide +kernel
  have b9130 : seedBlock 3 1056 := joinBlocks b9128 b9129
  have b9131 : seedBlock 3 1064 := by decide +kernel
  have b9132 : seedBlock 4 1056 := joinBlocks b9130 b9131
  have b9133 : seedBlock 4 1072 := by decide +kernel
  have b9134 : seedBlock 5 1056 := joinBlocks b9132 b9133
  have b9135 : seedBlock 6 1024 := joinBlocks b9127 b9134
  exact ⟨b9122, b9135⟩

set_option maxHeartbeats 0 in
private theorem grp571 : seedBlock 7 1024 ∧ seedBlock 5 1152 ∧ seedBlock 4 1184 := by
  have b9136 : seedBlock 3 1088 := by decide +kernel
  have b9137 : seedBlock 3 1096 := by decide +kernel
  have b9138 : seedBlock 4 1088 := joinBlocks b9136 b9137
  have b9139 : seedBlock 4 1104 := by decide +kernel
  have b9140 : seedBlock 5 1088 := joinBlocks b9138 b9139
  have b9141 : seedBlock 3 1120 := by decide +kernel
  have b9142 : seedBlock 3 1128 := by decide +kernel
  have b9143 : seedBlock 4 1120 := joinBlocks b9141 b9142
  have b9144 : seedBlock 4 1136 := by decide +kernel
  have b9145 : seedBlock 5 1120 := joinBlocks b9143 b9144
  have b9146 : seedBlock 6 1088 := joinBlocks b9140 b9145
  have b9147 : seedBlock 7 1024 := joinBlocks grp570.2 b9146
  have b9148 : seedBlock 4 1152 := by decide +kernel
  have b9149 : seedBlock 4 1168 := by decide +kernel
  have b9150 : seedBlock 5 1152 := joinBlocks b9148 b9149
  have b9151 : seedBlock 4 1184 := by decide +kernel
  exact ⟨b9147, b9150, b9151⟩

set_option maxHeartbeats 0 in
private theorem grp572 : seedBlock 8 1024 ∧ seedBlock 5 1280 ∧ seedBlock 3 1312 := by
  have b9152 : seedBlock 4 1200 := by decide +kernel
  have b9153 : seedBlock 5 1184 := joinBlocks grp571.2.2 b9152
  have b9154 : seedBlock 6 1152 := joinBlocks grp571.2.1 b9153
  have b9155 : seedBlock 4 1216 := by decide +kernel
  have b9156 : seedBlock 4 1232 := by decide +kernel
  have b9157 : seedBlock 5 1216 := joinBlocks b9155 b9156
  have b9158 : seedBlock 4 1248 := by decide +kernel
  have b9159 : seedBlock 4 1264 := by decide +kernel
  have b9160 : seedBlock 5 1248 := joinBlocks b9158 b9159
  have b9161 : seedBlock 6 1216 := joinBlocks b9157 b9160
  have b9162 : seedBlock 7 1152 := joinBlocks b9154 b9161
  have b9163 : seedBlock 8 1024 := joinBlocks grp571.1 b9162
  have b9164 : seedBlock 4 1280 := by decide +kernel
  have b9165 : seedBlock 4 1296 := by decide +kernel
  have b9166 : seedBlock 5 1280 := joinBlocks b9164 b9165
  have b9167 : seedBlock 3 1312 := by decide +kernel
  exact ⟨b9163, b9166, b9167⟩

set_option maxHeartbeats 0 in
private theorem grp573 : seedBlock 6 1280 ∧ seedBlock 6 1344 := by
  have b9168 : seedBlock 3 1320 := by decide +kernel
  have b9169 : seedBlock 4 1312 := joinBlocks grp572.2.2 b9168
  have b9170 : seedBlock 4 1328 := by decide +kernel
  have b9171 : seedBlock 5 1312 := joinBlocks b9169 b9170
  have b9172 : seedBlock 6 1280 := joinBlocks grp572.2.1 b9171
  have b9173 : seedBlock 4 1344 := by decide +kernel
  have b9174 : seedBlock 2 1360 := by decide +kernel
  have b9175 : seedBlock 2 1364 := by decide +kernel
  have b9176 : seedBlock 3 1360 := joinBlocks b9174 b9175
  have b9177 : seedBlock 3 1368 := by decide +kernel
  have b9178 : seedBlock 4 1360 := joinBlocks b9176 b9177
  have b9179 : seedBlock 5 1344 := joinBlocks b9173 b9178
  have b9180 : seedBlock 4 1376 := by decide +kernel
  have b9181 : seedBlock 4 1392 := by decide +kernel
  have b9182 : seedBlock 5 1376 := joinBlocks b9180 b9181
  have b9183 : seedBlock 6 1344 := joinBlocks b9179 b9182
  exact ⟨b9172, b9183⟩

set_option maxHeartbeats 0 in
private theorem grp574 : seedBlock 7 1280 ∧ seedBlock 6 1408 ∧ seedBlock 5 1472 ∧ seedBlock 4 1504 := by
  have b9184 : seedBlock 7 1280 := joinBlocks grp573.1 grp573.2
  have b9185 : seedBlock 4 1408 := by decide +kernel
  have b9186 : seedBlock 4 1424 := by decide +kernel
  have b9187 : seedBlock 5 1408 := joinBlocks b9185 b9186
  have b9188 : seedBlock 4 1440 := by decide +kernel
  have b9189 : seedBlock 4 1456 := by decide +kernel
  have b9190 : seedBlock 5 1440 := joinBlocks b9188 b9189
  have b9191 : seedBlock 6 1408 := joinBlocks b9187 b9190
  have b9192 : seedBlock 4 1472 := by decide +kernel
  have b9193 : seedBlock 3 1488 := by decide +kernel
  have b9194 : seedBlock 3 1496 := by decide +kernel
  have b9195 : seedBlock 4 1488 := joinBlocks b9193 b9194
  have b9196 : seedBlock 5 1472 := joinBlocks b9192 b9195
  have b9197 : seedBlock 3 1504 := by decide +kernel
  have b9198 : seedBlock 3 1512 := by decide +kernel
  have b9199 : seedBlock 4 1504 := joinBlocks b9197 b9198
  exact ⟨b9184, b9191, b9196, b9199⟩

set_option maxHeartbeats 0 in
private theorem grp575 : seedBlock 9 1024 ∧ seedBlock 6 1536 ∧ seedBlock 5 1600 := by
  have b9200 : seedBlock 4 1520 := by decide +kernel
  have b9201 : seedBlock 5 1504 := joinBlocks grp574.2.2.2 b9200
  have b9202 : seedBlock 6 1472 := joinBlocks grp574.2.2.1 b9201
  have b9203 : seedBlock 7 1408 := joinBlocks grp574.2.1 b9202
  have b9204 : seedBlock 8 1280 := joinBlocks grp574.1 b9203
  have b9205 : seedBlock 9 1024 := joinBlocks grp572.1 b9204
  have b9206 : seedBlock 5 1536 := by decide +kernel
  have b9207 : seedBlock 4 1568 := by decide +kernel
  have b9208 : seedBlock 4 1584 := by decide +kernel
  have b9209 : seedBlock 5 1568 := joinBlocks b9207 b9208
  have b9210 : seedBlock 6 1536 := joinBlocks b9206 b9209
  have b9211 : seedBlock 4 1600 := by decide +kernel
  have b9212 : seedBlock 3 1616 := by decide +kernel
  have b9213 : seedBlock 3 1624 := by decide +kernel
  have b9214 : seedBlock 4 1616 := joinBlocks b9212 b9213
  have b9215 : seedBlock 5 1600 := joinBlocks b9211 b9214
  exact ⟨b9205, b9210, b9215⟩

set_option maxHeartbeats 0 in
private theorem grp576 : seedBlock 8 1536 ∧ seedBlock 7 1792 := by
  have b9216 : seedBlock 5 1632 := by decide +kernel
  have b9217 : seedBlock 6 1600 := joinBlocks grp575.2.2 b9216
  have b9218 : seedBlock 7 1536 := joinBlocks grp575.2.1 b9217
  have b9219 : seedBlock 5 1664 := by decide +kernel
  have b9220 : seedBlock 5 1696 := by decide +kernel
  have b9221 : seedBlock 6 1664 := joinBlocks b9219 b9220
  have b9222 : seedBlock 6 1728 := by decide +kernel
  have b9223 : seedBlock 7 1664 := joinBlocks b9221 b9222
  have b9224 : seedBlock 8 1536 := joinBlocks b9218 b9223
  have b9225 : seedBlock 5 1792 := by decide +kernel
  have b9226 : seedBlock 5 1824 := by decide +kernel
  have b9227 : seedBlock 6 1792 := joinBlocks b9225 b9226
  have b9228 : seedBlock 5 1856 := by decide +kernel
  have b9229 : seedBlock 5 1888 := by decide +kernel
  have b9230 : seedBlock 6 1856 := joinBlocks b9228 b9229
  have b9231 : seedBlock 7 1792 := joinBlocks b9227 b9230
  exact ⟨b9224, b9231⟩

set_option maxHeartbeats 0 in
private theorem grp577 : seedBlock 11 0 ∧ seedBlock 5 2048 := by
  have b9232 : seedBlock 5 1920 := by decide +kernel
  have b9233 : seedBlock 5 1952 := by decide +kernel
  have b9234 : seedBlock 6 1920 := joinBlocks b9232 b9233
  have b9235 : seedBlock 4 1984 := by decide +kernel
  have b9236 : seedBlock 4 2000 := by decide +kernel
  have b9237 : seedBlock 5 1984 := joinBlocks b9235 b9236
  have b9238 : seedBlock 5 2016 := by decide +kernel
  have b9239 : seedBlock 6 1984 := joinBlocks b9237 b9238
  have b9240 : seedBlock 7 1920 := joinBlocks b9234 b9239
  have b9241 : seedBlock 8 1792 := joinBlocks grp576.2 b9240
  have b9242 : seedBlock 9 1536 := joinBlocks grp576.1 b9241
  have b9243 : seedBlock 10 1024 := joinBlocks grp575.1 b9242
  have b9244 : seedBlock 11 0 := joinBlocks grp570.1 b9243
  have b9245 : seedBlock 4 2048 := by decide +kernel
  have b9246 : seedBlock 4 2064 := by decide +kernel
  have b9247 : seedBlock 5 2048 := joinBlocks b9245 b9246
  exact ⟨b9244, b9247⟩

set_option maxHeartbeats 0 in
private theorem grp578 : seedBlock 8 2048 ∧ seedBlock 7 2304 ∧ seedBlock 6 2432 ∧ seedBlock 5 2496 ∧ seedBlock 5 2528 := by
  have b9248 : seedBlock 5 2080 := by decide +kernel
  have b9249 : seedBlock 6 2048 := joinBlocks grp577.2 b9248
  have b9250 : seedBlock 5 2112 := by decide +kernel
  have b9251 : seedBlock 5 2144 := by decide +kernel
  have b9252 : seedBlock 6 2112 := joinBlocks b9250 b9251
  have b9253 : seedBlock 7 2048 := joinBlocks b9249 b9252
  have b9254 : seedBlock 6 2176 := by decide +kernel
  have b9255 : seedBlock 6 2240 := by decide +kernel
  have b9256 : seedBlock 7 2176 := joinBlocks b9254 b9255
  have b9257 : seedBlock 8 2048 := joinBlocks b9253 b9256
  have b9258 : seedBlock 6 2304 := by decide +kernel
  have b9259 : seedBlock 6 2368 := by decide +kernel
  have b9260 : seedBlock 7 2304 := joinBlocks b9258 b9259
  have b9261 : seedBlock 6 2432 := by decide +kernel
  have b9262 : seedBlock 5 2496 := by decide +kernel
  have b9263 : seedBlock 5 2528 := by decide +kernel
  exact ⟨b9257, b9260, b9261, b9262, b9263⟩

set_option maxHeartbeats 0 in
private theorem grp579 : seedBlock 9 2048 ∧ seedBlock 8 2560 ∧ seedBlock 7 2816 := by
  have b9264 : seedBlock 6 2496 := joinBlocks grp578.2.2.2.1 grp578.2.2.2.2
  have b9265 : seedBlock 7 2432 := joinBlocks grp578.2.2.1 b9264
  have b9266 : seedBlock 8 2304 := joinBlocks grp578.2.1 b9265
  have b9267 : seedBlock 9 2048 := joinBlocks grp578.1 b9266
  have b9268 : seedBlock 6 2560 := by decide +kernel
  have b9269 : seedBlock 6 2624 := by decide +kernel
  have b9270 : seedBlock 7 2560 := joinBlocks b9268 b9269
  have b9271 : seedBlock 5 2688 := by decide +kernel
  have b9272 : seedBlock 5 2720 := by decide +kernel
  have b9273 : seedBlock 6 2688 := joinBlocks b9271 b9272
  have b9274 : seedBlock 6 2752 := by decide +kernel
  have b9275 : seedBlock 7 2688 := joinBlocks b9273 b9274
  have b9276 : seedBlock 8 2560 := joinBlocks b9270 b9275
  have b9277 : seedBlock 6 2816 := by decide +kernel
  have b9278 : seedBlock 6 2880 := by decide +kernel
  have b9279 : seedBlock 7 2816 := joinBlocks b9277 b9278
  exact ⟨b9267, b9276, b9279⟩

set_option maxHeartbeats 0 in
private theorem grp580 : seedBlock 10 2048 ∧ seedBlock 8 3072 ∧ seedBlock 7 3328 := by
  have b9280 : seedBlock 6 2944 := by decide +kernel
  have b9281 : seedBlock 6 3008 := by decide +kernel
  have b9282 : seedBlock 7 2944 := joinBlocks b9280 b9281
  have b9283 : seedBlock 8 2816 := joinBlocks grp579.2.2 b9282
  have b9284 : seedBlock 9 2560 := joinBlocks grp579.2.1 b9283
  have b9285 : seedBlock 10 2048 := joinBlocks grp579.1 b9284
  have b9286 : seedBlock 6 3072 := by decide +kernel
  have b9287 : seedBlock 6 3136 := by decide +kernel
  have b9288 : seedBlock 7 3072 := joinBlocks b9286 b9287
  have b9289 : seedBlock 6 3200 := by decide +kernel
  have b9290 : seedBlock 6 3264 := by decide +kernel
  have b9291 : seedBlock 7 3200 := joinBlocks b9289 b9290
  have b9292 : seedBlock 8 3072 := joinBlocks b9288 b9291
  have b9293 : seedBlock 6 3328 := by decide +kernel
  have b9294 : seedBlock 6 3392 := by decide +kernel
  have b9295 : seedBlock 7 3328 := joinBlocks b9293 b9294
  exact ⟨b9285, b9292, b9295⟩

set_option maxHeartbeats 0 in
private theorem grp581 : seedBlock 9 3072 ∧ seedBlock 9 3584 := by
  have b9296 : seedBlock 6 3456 := by decide +kernel
  have b9297 : seedBlock 6 3520 := by decide +kernel
  have b9298 : seedBlock 7 3456 := joinBlocks b9296 b9297
  have b9299 : seedBlock 8 3328 := joinBlocks grp580.2.2 b9298
  have b9300 : seedBlock 9 3072 := joinBlocks grp580.2.1 b9299
  have b9301 : seedBlock 7 3584 := by decide +kernel
  have b9302 : seedBlock 6 3712 := by decide +kernel
  have b9303 : seedBlock 6 3776 := by decide +kernel
  have b9304 : seedBlock 7 3712 := joinBlocks b9302 b9303
  have b9305 : seedBlock 8 3584 := joinBlocks b9301 b9304
  have b9306 : seedBlock 6 3840 := by decide +kernel
  have b9307 : seedBlock 6 3904 := by decide +kernel
  have b9308 : seedBlock 7 3840 := joinBlocks b9306 b9307
  have b9309 : seedBlock 7 3968 := by decide +kernel
  have b9310 : seedBlock 8 3840 := joinBlocks b9308 b9309
  have b9311 : seedBlock 9 3584 := joinBlocks b9305 b9310
  exact ⟨b9300, b9311⟩

set_option maxHeartbeats 0 in
private theorem grp582 : seedBlock 12 0 ∧ seedBlock 9 4096 ∧ seedBlock 8 4608 ∧ seedBlock 8 4864 := by
  have b9312 : seedBlock 10 3072 := joinBlocks grp581.1 grp581.2
  have b9313 : seedBlock 11 2048 := joinBlocks grp580.1 b9312
  have b9314 : seedBlock 12 0 := joinBlocks grp577.1 b9313
  have b9315 : seedBlock 7 4096 := by decide +kernel
  have b9316 : seedBlock 7 4224 := by decide +kernel
  have b9317 : seedBlock 8 4096 := joinBlocks b9315 b9316
  have b9318 : seedBlock 7 4352 := by decide +kernel
  have b9319 : seedBlock 7 4480 := by decide +kernel
  have b9320 : seedBlock 8 4352 := joinBlocks b9318 b9319
  have b9321 : seedBlock 9 4096 := joinBlocks b9317 b9320
  have b9322 : seedBlock 7 4608 := by decide +kernel
  have b9323 : seedBlock 7 4736 := by decide +kernel
  have b9324 : seedBlock 8 4608 := joinBlocks b9322 b9323
  have b9325 : seedBlock 7 4864 := by decide +kernel
  have b9326 : seedBlock 7 4992 := by decide +kernel
  have b9327 : seedBlock 8 4864 := joinBlocks b9325 b9326
  exact ⟨b9314, b9321, b9324, b9327⟩

set_option maxHeartbeats 0 in
private theorem grp583 : seedBlock 11 4096 := by
  have b9328 : seedBlock 9 4608 := joinBlocks grp582.2.2.1 grp582.2.2.2
  have b9329 : seedBlock 10 4096 := joinBlocks grp582.2.1 b9328
  have b9330 : seedBlock 7 5120 := by decide +kernel
  have b9331 : seedBlock 7 5248 := by decide +kernel
  have b9332 : seedBlock 8 5120 := joinBlocks b9330 b9331
  have b9333 : seedBlock 7 5376 := by decide +kernel
  have b9334 : seedBlock 7 5504 := by decide +kernel
  have b9335 : seedBlock 8 5376 := joinBlocks b9333 b9334
  have b9336 : seedBlock 9 5120 := joinBlocks b9332 b9335
  have b9337 : seedBlock 7 5632 := by decide +kernel
  have b9338 : seedBlock 7 5760 := by decide +kernel
  have b9339 : seedBlock 8 5632 := joinBlocks b9337 b9338
  have b9340 : seedBlock 8 5888 := by decide +kernel
  have b9341 : seedBlock 9 5632 := joinBlocks b9339 b9340
  have b9342 : seedBlock 10 5120 := joinBlocks b9336 b9341
  have b9343 : seedBlock 11 4096 := joinBlocks b9329 b9342
  exact b9343

set_option maxHeartbeats 0 in
private theorem grp584 : seedBlock 10 6144 ∧ seedBlock 10 7168 := by
  have b9344 : seedBlock 7 6144 := by decide +kernel
  have b9345 : seedBlock 7 6272 := by decide +kernel
  have b9346 : seedBlock 8 6144 := joinBlocks b9344 b9345
  have b9347 : seedBlock 8 6400 := by decide +kernel
  have b9348 : seedBlock 9 6144 := joinBlocks b9346 b9347
  have b9349 : seedBlock 8 6656 := by decide +kernel
  have b9350 : seedBlock 8 6912 := by decide +kernel
  have b9351 : seedBlock 9 6656 := joinBlocks b9349 b9350
  have b9352 : seedBlock 10 6144 := joinBlocks b9348 b9351
  have b9353 : seedBlock 8 7168 := by decide +kernel
  have b9354 : seedBlock 8 7424 := by decide +kernel
  have b9355 : seedBlock 9 7168 := joinBlocks b9353 b9354
  have b9356 : seedBlock 8 7680 := by decide +kernel
  have b9357 : seedBlock 8 7936 := by decide +kernel
  have b9358 : seedBlock 9 7680 := joinBlocks b9356 b9357
  have b9359 : seedBlock 10 7168 := joinBlocks b9355 b9358
  exact ⟨b9352, b9359⟩

set_option maxHeartbeats 0 in
private theorem grp585 : seedBlock 13 0 ∧ seedBlock 10 8192 ∧ seedBlock 9 9216 ∧ seedBlock 9 9728 := by
  have b9360 : seedBlock 11 6144 := joinBlocks grp584.1 grp584.2
  have b9361 : seedBlock 12 4096 := joinBlocks grp583 b9360
  have b9362 : seedBlock 13 0 := joinBlocks grp582.1 b9361
  have b9363 : seedBlock 8 8192 := by decide +kernel
  have b9364 : seedBlock 8 8448 := by decide +kernel
  have b9365 : seedBlock 9 8192 := joinBlocks b9363 b9364
  have b9366 : seedBlock 8 8704 := by decide +kernel
  have b9367 : seedBlock 8 8960 := by decide +kernel
  have b9368 : seedBlock 9 8704 := joinBlocks b9366 b9367
  have b9369 : seedBlock 10 8192 := joinBlocks b9365 b9368
  have b9370 : seedBlock 8 9216 := by decide +kernel
  have b9371 : seedBlock 8 9472 := by decide +kernel
  have b9372 : seedBlock 9 9216 := joinBlocks b9370 b9371
  have b9373 : seedBlock 8 9728 := by decide +kernel
  have b9374 : seedBlock 8 9984 := by decide +kernel
  have b9375 : seedBlock 9 9728 := joinBlocks b9373 b9374
  exact ⟨b9362, b9369, b9372, b9375⟩

set_option maxHeartbeats 0 in
private theorem grp586 : seedBlock 12 8192 ∧ seedBlock 10 12288 ∧ seedBlock 10 13312 := by
  have b9376 : seedBlock 10 9216 := joinBlocks grp585.2.2.1 grp585.2.2.2
  have b9377 : seedBlock 11 8192 := joinBlocks grp585.2.1 b9376
  have b9378 : seedBlock 9 10240 := by decide +kernel
  have b9379 : seedBlock 9 10752 := by decide +kernel
  have b9380 : seedBlock 10 10240 := joinBlocks b9378 b9379
  have b9381 : seedBlock 9 11264 := by decide +kernel
  have b9382 : seedBlock 9 11776 := by decide +kernel
  have b9383 : seedBlock 10 11264 := joinBlocks b9381 b9382
  have b9384 : seedBlock 11 10240 := joinBlocks b9380 b9383
  have b9385 : seedBlock 12 8192 := joinBlocks b9377 b9384
  have b9386 : seedBlock 9 12288 := by decide +kernel
  have b9387 : seedBlock 9 12800 := by decide +kernel
  have b9388 : seedBlock 10 12288 := joinBlocks b9386 b9387
  have b9389 : seedBlock 9 13312 := by decide +kernel
  have b9390 : seedBlock 9 13824 := by decide +kernel
  have b9391 : seedBlock 10 13312 := joinBlocks b9389 b9390
  exact ⟨b9385, b9388, b9391⟩

set_option maxHeartbeats 0 in
private theorem grp587 : seedBlock 14 0 ∧ seedBlock 11 16384 ∧ seedBlock 10 18432 ∧ seedBlock 10 19456 := by
  have b9392 : seedBlock 11 12288 := joinBlocks grp586.2.1 grp586.2.2
  have b9393 : seedBlock 9 14336 := by decide +kernel
  have b9394 : seedBlock 9 14848 := by decide +kernel
  have b9395 : seedBlock 10 14336 := joinBlocks b9393 b9394
  have b9396 : seedBlock 9 15360 := by decide +kernel
  have b9397 : seedBlock 9 15872 := by decide +kernel
  have b9398 : seedBlock 10 15360 := joinBlocks b9396 b9397
  have b9399 : seedBlock 11 14336 := joinBlocks b9395 b9398
  have b9400 : seedBlock 12 12288 := joinBlocks b9392 b9399
  have b9401 : seedBlock 13 8192 := joinBlocks grp586.1 b9400
  have b9402 : seedBlock 14 0 := joinBlocks grp585.1 b9401
  have b9403 : seedBlock 10 16384 := by decide +kernel
  have b9404 : seedBlock 10 17408 := by decide +kernel
  have b9405 : seedBlock 11 16384 := joinBlocks b9403 b9404
  have b9406 : seedBlock 10 18432 := by decide +kernel
  have b9407 : seedBlock 10 19456 := by decide +kernel
  exact ⟨b9402, b9405, b9406, b9407⟩

set_option maxHeartbeats 0 in
private theorem grp588 : seedBlock 13 16384 ∧ seedBlock 11 24576 ∧ seedBlock 11 26624 := by
  have b9408 : seedBlock 11 18432 := joinBlocks grp587.2.2.1 grp587.2.2.2
  have b9409 : seedBlock 12 16384 := joinBlocks grp587.2.1 b9408
  have b9410 : seedBlock 10 20480 := by decide +kernel
  have b9411 : seedBlock 10 21504 := by decide +kernel
  have b9412 : seedBlock 11 20480 := joinBlocks b9410 b9411
  have b9413 : seedBlock 10 22528 := by decide +kernel
  have b9414 : seedBlock 10 23552 := by decide +kernel
  have b9415 : seedBlock 11 22528 := joinBlocks b9413 b9414
  have b9416 : seedBlock 12 20480 := joinBlocks b9412 b9415
  have b9417 : seedBlock 13 16384 := joinBlocks b9409 b9416
  have b9418 : seedBlock 10 24576 := by decide +kernel
  have b9419 : seedBlock 10 25600 := by decide +kernel
  have b9420 : seedBlock 11 24576 := joinBlocks b9418 b9419
  have b9421 : seedBlock 10 26624 := by decide +kernel
  have b9422 : seedBlock 10 27648 := by decide +kernel
  have b9423 : seedBlock 11 26624 := joinBlocks b9421 b9422
  exact ⟨b9417, b9420, b9423⟩

set_option maxHeartbeats 0 in
private theorem grp589 : seedBlock 15 0 ∧ seedBlock 13 32768 ∧ seedBlock 11 40960 ∧ seedBlock 11 43008 := by
  have b9424 : seedBlock 12 24576 := joinBlocks grp588.2.1 grp588.2.2
  have b9425 : seedBlock 11 28672 := by decide +kernel
  have b9426 : seedBlock 11 30720 := by decide +kernel
  have b9427 : seedBlock 12 28672 := joinBlocks b9425 b9426
  have b9428 : seedBlock 13 24576 := joinBlocks b9424 b9427
  have b9429 : seedBlock 14 16384 := joinBlocks grp588.1 b9428
  have b9430 : seedBlock 15 0 := joinBlocks grp587.1 b9429
  have b9431 : seedBlock 11 32768 := by decide +kernel
  have b9432 : seedBlock 11 34816 := by decide +kernel
  have b9433 : seedBlock 12 32768 := joinBlocks b9431 b9432
  have b9434 : seedBlock 11 36864 := by decide +kernel
  have b9435 : seedBlock 11 38912 := by decide +kernel
  have b9436 : seedBlock 12 36864 := joinBlocks b9434 b9435
  have b9437 : seedBlock 13 32768 := joinBlocks b9433 b9436
  have b9438 : seedBlock 11 40960 := by decide +kernel
  have b9439 : seedBlock 11 43008 := by decide +kernel
  exact ⟨b9430, b9437, b9438, b9439⟩

set_option maxHeartbeats 0 in
private theorem grp590 : seedBlock 14 32768 ∧ seedBlock 13 49152 ∧ seedBlock 12 57344 := by
  have b9440 : seedBlock 12 40960 := joinBlocks grp589.2.2.1 grp589.2.2.2
  have b9441 : seedBlock 11 45056 := by decide +kernel
  have b9442 : seedBlock 11 47104 := by decide +kernel
  have b9443 : seedBlock 12 45056 := joinBlocks b9441 b9442
  have b9444 : seedBlock 13 40960 := joinBlocks b9440 b9443
  have b9445 : seedBlock 14 32768 := joinBlocks grp589.2.1 b9444
  have b9446 : seedBlock 11 49152 := by decide +kernel
  have b9447 : seedBlock 11 51200 := by decide +kernel
  have b9448 : seedBlock 12 49152 := joinBlocks b9446 b9447
  have b9449 : seedBlock 11 53248 := by decide +kernel
  have b9450 : seedBlock 11 55296 := by decide +kernel
  have b9451 : seedBlock 12 53248 := joinBlocks b9449 b9450
  have b9452 : seedBlock 13 49152 := joinBlocks b9448 b9451
  have b9453 : seedBlock 11 57344 := by decide +kernel
  have b9454 : seedBlock 11 59392 := by decide +kernel
  have b9455 : seedBlock 12 57344 := joinBlocks b9453 b9454
  exact ⟨b9445, b9452, b9455⟩

set_option maxHeartbeats 0 in
private theorem grp591 : seedBlock 16 0 ∧ seedBlock 14 65536 ∧ seedBlock 13 81920 ∧ seedBlock 12 90112 := by
  have b9456 : seedBlock 12 61440 := by decide +kernel
  have b9457 : seedBlock 13 57344 := joinBlocks grp590.2.2 b9456
  have b9458 : seedBlock 14 49152 := joinBlocks grp590.2.1 b9457
  have b9459 : seedBlock 15 32768 := joinBlocks grp590.1 b9458
  have b9460 : seedBlock 16 0 := joinBlocks grp589.1 b9459
  have b9461 : seedBlock 12 65536 := by decide +kernel
  have b9462 : seedBlock 12 69632 := by decide +kernel
  have b9463 : seedBlock 13 65536 := joinBlocks b9461 b9462
  have b9464 : seedBlock 12 73728 := by decide +kernel
  have b9465 : seedBlock 12 77824 := by decide +kernel
  have b9466 : seedBlock 13 73728 := joinBlocks b9464 b9465
  have b9467 : seedBlock 14 65536 := joinBlocks b9463 b9466
  have b9468 : seedBlock 12 81920 := by decide +kernel
  have b9469 : seedBlock 12 86016 := by decide +kernel
  have b9470 : seedBlock 13 81920 := joinBlocks b9468 b9469
  have b9471 : seedBlock 12 90112 := by decide +kernel
  exact ⟨b9460, b9467, b9470, b9471⟩

set_option maxHeartbeats 0 in
private theorem grp592 : seedBlock 15 65536 ∧ seedBlock 14 98304 ∧ seedBlock 13 114688 ∧ seedBlock 12 122880 ∧ seedBlock 12 126976 := by
  have b9472 : seedBlock 12 94208 := by decide +kernel
  have b9473 : seedBlock 13 90112 := joinBlocks grp591.2.2.2 b9472
  have b9474 : seedBlock 14 81920 := joinBlocks grp591.2.2.1 b9473
  have b9475 : seedBlock 15 65536 := joinBlocks grp591.2.1 b9474
  have b9476 : seedBlock 12 98304 := by decide +kernel
  have b9477 : seedBlock 12 102400 := by decide +kernel
  have b9478 : seedBlock 13 98304 := joinBlocks b9476 b9477
  have b9479 : seedBlock 12 106496 := by decide +kernel
  have b9480 : seedBlock 12 110592 := by decide +kernel
  have b9481 : seedBlock 13 106496 := joinBlocks b9479 b9480
  have b9482 : seedBlock 14 98304 := joinBlocks b9478 b9481
  have b9483 : seedBlock 12 114688 := by decide +kernel
  have b9484 : seedBlock 12 118784 := by decide +kernel
  have b9485 : seedBlock 13 114688 := joinBlocks b9483 b9484
  have b9486 : seedBlock 12 122880 := by decide +kernel
  have b9487 : seedBlock 12 126976 := by decide +kernel
  exact ⟨b9475, b9482, b9485, b9486, b9487⟩

set_option maxHeartbeats 0 in
private theorem grp593 : seedBlock 17 0 ∧ seedBlock 14 131072 ∧ seedBlock 13 147456 ∧ seedBlock 12 155648 := by
  have b9488 : seedBlock 13 122880 := joinBlocks grp592.2.2.2.1 grp592.2.2.2.2
  have b9489 : seedBlock 14 114688 := joinBlocks grp592.2.2.1 b9488
  have b9490 : seedBlock 15 98304 := joinBlocks grp592.2.1 b9489
  have b9491 : seedBlock 16 65536 := joinBlocks grp592.1 b9490
  have b9492 : seedBlock 17 0 := joinBlocks grp591.1 b9491
  have b9493 : seedBlock 12 131072 := by decide +kernel
  have b9494 : seedBlock 12 135168 := by decide +kernel
  have b9495 : seedBlock 13 131072 := joinBlocks b9493 b9494
  have b9496 : seedBlock 12 139264 := by decide +kernel
  have b9497 : seedBlock 12 143360 := by decide +kernel
  have b9498 : seedBlock 13 139264 := joinBlocks b9496 b9497
  have b9499 : seedBlock 14 131072 := joinBlocks b9495 b9498
  have b9500 : seedBlock 12 147456 := by decide +kernel
  have b9501 : seedBlock 12 151552 := by decide +kernel
  have b9502 : seedBlock 13 147456 := joinBlocks b9500 b9501
  have b9503 : seedBlock 12 155648 := by decide +kernel
  exact ⟨b9492, b9499, b9502, b9503⟩

set_option maxHeartbeats 0 in
private theorem grp594 : seedBlock 15 131072 ∧ seedBlock 14 163840 ∧ seedBlock 13 180224 ∧ seedBlock 12 188416 ∧ seedBlock 12 192512 := by
  have b9504 : seedBlock 12 159744 := by decide +kernel
  have b9505 : seedBlock 13 155648 := joinBlocks grp593.2.2.2 b9504
  have b9506 : seedBlock 14 147456 := joinBlocks grp593.2.2.1 b9505
  have b9507 : seedBlock 15 131072 := joinBlocks grp593.2.1 b9506
  have b9508 : seedBlock 12 163840 := by decide +kernel
  have b9509 : seedBlock 12 167936 := by decide +kernel
  have b9510 : seedBlock 13 163840 := joinBlocks b9508 b9509
  have b9511 : seedBlock 12 172032 := by decide +kernel
  have b9512 : seedBlock 12 176128 := by decide +kernel
  have b9513 : seedBlock 13 172032 := joinBlocks b9511 b9512
  have b9514 : seedBlock 14 163840 := joinBlocks b9510 b9513
  have b9515 : seedBlock 12 180224 := by decide +kernel
  have b9516 : seedBlock 12 184320 := by decide +kernel
  have b9517 : seedBlock 13 180224 := joinBlocks b9515 b9516
  have b9518 : seedBlock 12 188416 := by decide +kernel
  have b9519 : seedBlock 12 192512 := by decide +kernel
  exact ⟨b9507, b9514, b9517, b9518, b9519⟩

set_option maxHeartbeats 0 in
private theorem grp595 : seedBlock 16 131072 ∧ seedBlock 15 196608 ∧ seedBlock 14 229376 := by
  have b9520 : seedBlock 13 188416 := joinBlocks grp594.2.2.2.1 grp594.2.2.2.2
  have b9521 : seedBlock 14 180224 := joinBlocks grp594.2.2.1 b9520
  have b9522 : seedBlock 15 163840 := joinBlocks grp594.2.1 b9521
  have b9523 : seedBlock 16 131072 := joinBlocks grp594.1 b9522
  have b9524 : seedBlock 12 196608 := by decide +kernel
  have b9525 : seedBlock 12 200704 := by decide +kernel
  have b9526 : seedBlock 13 196608 := joinBlocks b9524 b9525
  have b9527 : seedBlock 13 204800 := by decide +kernel
  have b9528 : seedBlock 14 196608 := joinBlocks b9526 b9527
  have b9529 : seedBlock 13 212992 := by decide +kernel
  have b9530 : seedBlock 13 221184 := by decide +kernel
  have b9531 : seedBlock 14 212992 := joinBlocks b9529 b9530
  have b9532 : seedBlock 15 196608 := joinBlocks b9528 b9531
  have b9533 : seedBlock 13 229376 := by decide +kernel
  have b9534 : seedBlock 13 237568 := by decide +kernel
  have b9535 : seedBlock 14 229376 := joinBlocks b9533 b9534
  exact ⟨b9523, b9532, b9535⟩

set_option maxHeartbeats 0 in
private theorem grp596 : seedBlock 18 0 := by
  have b9536 : seedBlock 13 245760 := by decide +kernel
  have b9537 : seedBlock 13 253952 := by decide +kernel
  have b9538 : seedBlock 14 245760 := joinBlocks b9536 b9537
  have b9539 : seedBlock 15 229376 := joinBlocks grp595.2.2 b9538
  have b9540 : seedBlock 16 196608 := joinBlocks grp595.2.1 b9539
  have b9541 : seedBlock 17 131072 := joinBlocks grp595.1 b9540
  have b9542 : seedBlock 18 0 := joinBlocks grp593.1 b9541
  exact b9542

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 16) (bad : ¬ (OMA.S_oeis_a235146.revbits q).Prime) : passed 16 q :=
  seed_of_blocks grp596 q hp ho lo hi bad

end A235146Index17

namespace A235146Index17
open A235146Bridge A235146StableSeed OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 1419724003673429) : A235145 k ≤ 16 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 1419724003673428
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse56 leaf
    (fun n h => A235146WideReverse.reverse56_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 51 ≤ 56))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index17Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 17} 1419724003673429 := by
  refine ⟨A235146RecordOrbits.N1419724003673429.preperiod, ?_⟩
  intro k hk
  change A235145 k = 17 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega

end A235146Index17
