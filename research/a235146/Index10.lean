import OMAStatements.S_oeis_a235146

/-! The least initial value of preperiod ten in OEIS A235145 is 2181602389.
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

namespace N2181602389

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

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p6007 : Nat.Prime 6007 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p8329 : Nat.Prime 8329 := by norm_num

private theorem p33317 : Nat.Prime 33317 :=
  lucas 33317 2 [2, 2, 8329] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p8329 primeNil)))

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p161093 : Nat.Prime 161093 :=
  lucas 161093 3 [2, 2, 17, 23, 103] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p23 (primeCons p103 primeNil)))))

private theorem p5399 : Nat.Prime 5399 := by norm_num

private theorem p10799 : Nat.Prime 10799 :=
  lucas 10799 19 [2, 5399] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5399 primeNil))

private theorem p1058303 : Nat.Prime 1058303 :=
  lucas 1058303 5 [2, 7, 7, 10799] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p10799 primeNil))))

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p24057497 : Nat.Prime 24057497 :=
  lucas 24057497 3 [2, 2, 2, 19, 163, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p163 (primeCons p971 primeNil))))))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p23059 : Nat.Prime 23059 :=
  lucas 23059 3 [2, 3, 3, 3, 7, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p61 primeNil))))))

private theorem p92237 : Nat.Prime 92237 :=
  lucas 92237 2 [2, 2, 23059] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p23059 primeNil)))

private theorem p100169383 : Nat.Prime 100169383 :=
  lucas 100169383 5 [2, 3, 181, 92237] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p181 (primeCons p92237 primeNil))))

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p1433 : Nat.Prime 1433 := by norm_num

private theorem p7285373 : Nat.Prime 7285373 :=
  lucas 7285373 2 [2, 2, 31, 41, 1433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p41 (primeCons p1433 primeNil)))))

private theorem p14570747 : Nat.Prime 14570747 :=
  lucas 14570747 2 [2, 7285373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7285373 primeNil))

private theorem p203990459 : Nat.Prime 203990459 :=
  lucas 203990459 2 [2, 7, 14570747] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p14570747 primeNil)))

private theorem p407980919 : Nat.Prime 407980919 :=
  lucas 407980919 11 [2, 203990459] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p203990459 primeNil))

private theorem p4831 : Nat.Prime 4831 := by norm_num

private theorem p25971457 : Nat.Prime 25971457 :=
  lucas 25971457 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 4831] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p4831 primeNil)))))))))))

private theorem p2181602389 : Nat.Prime 2181602389 :=
  lucas 2181602389 14 [2, 2, 3, 7, 25971457] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p25971457 primeNil)))))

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

private theorem mapped139 : A235027 139 = 209 := by
  rw [A235146Bridge.map_prime p139, if_neg (by decide)]
  decide

private theorem mapped6007 : A235027 6007 = 7645 := by
  rw [A235146Bridge.map_prime p6007, if_neg (by decide)]
  decide

private theorem mapped33317 : A235027 33317 = 42049 := by
  rw [A235146Bridge.map_prime p33317, if_neg (by decide)]
  decide

private theorem mapped161093 : A235027 161093 = 166585 := by
  rw [A235146Bridge.map_prime p161093, if_neg (by decide)]
  decide

private theorem mapped1058303 : A235027 1058303 = 2094209 := by
  rw [A235146Bridge.map_prime p1058303, if_neg (by decide)]
  decide

private theorem mapped24057497 : A235027 24057497 = 20107757 := by
  rw [A235146Bridge.map_prime p24057497, if_neg (by decide)]
  decide

private theorem mapped100169383 : A235027 100169383 = 120287485 := by
  rw [A235146Bridge.map_prime p100169383, if_neg (by decide)]
  decide

private theorem mapped407980919 : A235027 407980919 = 500846915 := by
  rw [A235146Bridge.map_prime p407980919, if_neg (by decide)]
  decide

private theorem mapped2181602389 : A235027 2181602389 = 2855866433 := by
  rw [A235146Bridge.map_prime p2181602389, if_neg (by decide)]
  decide

private theorem step0 : A235027 2181602389 = 2855866433 := by
  exact mapped2181602389

private theorem step1 : A235027 2855866433 = 3505928405 := by
  change A235027 (7*407980919) = _
  simp only [A235146Bridge.map_mul, mapped7, mapped407980919]

private theorem step2 : A235027 3505928405 = 4210061975 := by
  change A235027 (5*7*100169383) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped100169383]

private theorem step3 : A235027 4210061975 = 3518857475 := by
  change A235027 (5*5*7*24057497) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped24057497]

private theorem step4 : A235027 3518857475 = 9162164375 := by
  change A235027 (5*5*7*19*1058303) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped19, mapped1058303]

private theorem step5 : A235027 9162164375 = 8016903125 := by
  change A235027 (5*5*5*5*7*13*161093) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped161093]

private theorem step6 : A235027 8016903125 = 11957684375 := by
  change A235027 (5*5*5*5*5*7*11*33317) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped33317]

private theorem step7 : A235027 11957684375 = 12877046875 := by
  change A235027 (5*5*5*5*5*7*7*13*6007) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped6007]

private theorem step8 : A235027 12877046875 = 27042640625 := by
  change A235027 (5*5*5*5*5*5*7*7*11*11*139) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped139]

private theorem step9 : A235027 27042640625 = 30108203125 := by
  change A235027 (5*5*5*5*5*5*7*7*11*13*13*19) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13, mapped19]

private theorem step10 : A235027 30108203125 = 35582421875 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*11*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

private theorem step11 : A235027 35582421875 = 30108203125 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*13*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

theorem preperiod : A235145 2181602389 = 10 := by
  have h0 : A235027^[0] 2181602389 = 2181602389 := rfl
  have h1 : A235027^[1] 2181602389 = 2855866433 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 2181602389 = 3505928405 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 2181602389 = 4210061975 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 2181602389 = 3518857475 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 2181602389 = 9162164375 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 2181602389 = 8016903125 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 2181602389 = 11957684375 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 2181602389 = 12877046875 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 2181602389 = 27042640625 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 2181602389 = 30108203125 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 2181602389 = 35582421875 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 2181602389 = 30108203125 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  apply A235146Orbit.exact_preperiod (d := 9)
  · exact h12.trans h10.symm
  · change A235027^[11] 2181602389 ≠ A235027^[9] 2181602389
    rw [h11, h9]
    decide

theorem transformed : A056539 2181602389 = 2855866433 := by decide

end N2181602389

end A235146RecordOrbits

namespace A235146Index10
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

/-- After removing r nonlinear prime-factor steps from a 32-bit input,
the next composite reversal has at most 32-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 2181602388 else (2^(34-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(32-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index10

namespace A235146Index10
open A235146WideReverse

def candidates : List ℕ := [
  314207653, 356410519, 407232071, 427860781, 512505277,
  613783409, 629218207, 641837171, 658996553, 685398253,
  766519991, 790199119, 801406841, 810289049, 810311687,
  829714451, 902197631, 922209481, 961871387, 1083249581,
  1104537853, 1123484599, 1124311051, 1135114447, 1140482303,
  1148890933, 1149397901, 1160682959, 1175018711, 1180339861,
  1180354079, 1186435121, 1191246769, 1202058547, 1231709053,
  1269647593, 1284470801, 1289793143, 1312854947, 1324750513,
  1375326031, 1382077133, 1417673311, 1474616789, 1508720891,
  1533828799, 1566614807, 1590632363, 1619224693, 1630068787,
  1653314587, 1677341863, 1686034621, 1706605309, 1717822901,
  1734674783, 1770200863, 1841946131, 1846632859, 1866695297,
  1868592181, 1872781291, 1898984449, 1903762559, 1919837519,
  1933425061, 1947025667, 1953286171, 1962171089, 1971874403,
  1991703227, 1995509393, 2013910357, 2022124781, 2030926943,
  2051832019, 2075448559, 2079080533, 2126788207, 2144689447,
  2151557329, 2151582431, 2152881217, 2162519189, 2172161503,
  2173569689, 2180897879]

def leaf (p : ℕ) : Bool := candidates.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 9 || !possible p || scan A235146WideReverse.reverse leaf 9 p

end A235146Index10

namespace A235146Index10
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(32-2*r)-1)/q - 3)/2
  i ≥ count || (let p := reverse (q*(2*i+5))
                p > cap r || !possible p || scan reverse leaf r p)

abbrev seedBlock (h a : ℕ) := allBlock seed h a = true
abbrev edgeBlock (r q h a : ℕ) := allBlock (edge r q) h a = true
abbrev passed (r q : ℕ) := scan reverse leaf r q = true

theorem joinBlocks {f : ℕ → Bool} {h a : ℕ}
    (left : allBlock f h a = true) (right : allBlock f h (a+2^h) = true) :
    allBlock f (h+1) a = true := by
  simp only [allBlock, left, right, Bool.and_self]

theorem fromChild {r q i p : ℕ} (eq : reverse (q*(2*i+5)) = p)
    (child : passed r p) : edgeBlock r q 0 i := by
  change scan reverse leaf r p = true at child
  simp [edgeBlock, allBlock, edge, eq, child]

theorem seedFromChild {i : ℕ} (child : passed 9 (2*i+19)) : seedBlock 0 i := by
  change scan reverse leaf 9 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(32-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 13 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 9) : passed 9 q := by
  have small : q ≤ 13107 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 13) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Index10

namespace A235146Index10
open A235146Enumeration (of_allBefore)

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 9) :
    cap r < 2^(32-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 9) :
    cap (r+1) = (2^(32-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^32, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 9 →
      scan rev leaf 9 q = true)
    {p : ℕ} (chain : UpChain 9 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 9) (hpbound : p ≤ cap (9-d)) :
      scan rev leaf (9-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 9-(d+1)
      have hrlt : r < 9 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(32-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(32-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 9-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(32-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(32-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index10

/-!
The terminal reverse-search frontier contains 87 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 9`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index10Leaves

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

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p751 : Nat.Prime 751 := by norm_num

private theorem p827 : Nat.Prime 827 := by norm_num

private theorem p883 : Nat.Prime 883 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1069 : Nat.Prime 1069 := by norm_num

private theorem p1091 : Nat.Prime 1091 := by norm_num

private theorem p1097 : Nat.Prime 1097 := by norm_num

private theorem p1181 : Nat.Prime 1181 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p1423 : Nat.Prime 1423 := by norm_num

private theorem p1481 : Nat.Prime 1481 := by norm_num

private theorem p1487 : Nat.Prime 1487 := by norm_num

private theorem p1531 : Nat.Prime 1531 := by norm_num

private theorem p1553 : Nat.Prime 1553 := by norm_num

private theorem p1627 : Nat.Prime 1627 := by norm_num

private theorem p1747 : Nat.Prime 1747 := by norm_num

private theorem p1789 : Nat.Prime 1789 := by norm_num

private theorem p1823 : Nat.Prime 1823 := by norm_num

private theorem p1933 : Nat.Prime 1933 := by norm_num

private theorem p1949 : Nat.Prime 1949 := by norm_num

private theorem p2027 : Nat.Prime 2027 := by norm_num

private theorem p2087 : Nat.Prime 2087 := by norm_num

private theorem p2803 : Nat.Prime 2803 := by norm_num

private theorem p3259 : Nat.Prime 3259 := by norm_num

private theorem p3529 : Nat.Prime 3529 := by norm_num

private theorem p3539 : Nat.Prime 3539 := by norm_num

private theorem p3541 : Nat.Prime 3541 := by norm_num

private theorem p4027 : Nat.Prime 4027 := by norm_num

private theorem p4153 : Nat.Prime 4153 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4861 : Nat.Prime 4861 := by norm_num

private theorem p4993 : Nat.Prime 4993 := by norm_num

private theorem p5237 : Nat.Prime 5237 := by norm_num

private theorem p5573 : Nat.Prime 5573 := by norm_num

private theorem p5783 : Nat.Prime 5783 := by norm_num

private theorem p6011 : Nat.Prime 6011 := by norm_num

private theorem p6121 : Nat.Prime 6121 := by norm_num

private theorem p6133 : Nat.Prime 6133 := by norm_num

private theorem p6311 : Nat.Prime 6311 := by norm_num

private theorem p6689 : Nat.Prime 6689 := by norm_num

private theorem p6791 : Nat.Prime 6791 := by norm_num

private theorem p6899 : Nat.Prime 6899 := by norm_num

private theorem p7211 : Nat.Prime 7211 := by norm_num

private theorem p7331 : Nat.Prime 7331 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p8753 : Nat.Prime 8753 := by norm_num

private theorem p9587 : Nat.Prime 9587 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p10369 : Nat.Prime 10369 :=
  lucas 10369 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 primeNil)))))))))))

private theorem p5903 : Nat.Prime 5903 := by norm_num

private theorem p11807 : Nat.Prime 11807 :=
  lucas 11807 5 [2, 5903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5903 primeNil))

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p14779 : Nat.Prime 14779 :=
  lucas 14779 3 [2, 3, 3, 821] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p821 primeNil))))

private theorem p311 : Nat.Prime 311 := by norm_num

private theorem p14929 : Nat.Prime 14929 :=
  lucas 14929 7 [2, 2, 2, 2, 3, 311] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p311 primeNil))))))

private theorem p1871 : Nat.Prime 1871 := by norm_num

private theorem p14969 : Nat.Prime 14969 :=
  lucas 14969 3 [2, 2, 2, 1871] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1871 primeNil))))

private theorem p15901 : Nat.Prime 15901 :=
  lucas 15901 10 [2, 2, 3, 5, 5, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p53 primeNil))))))

private theorem p2903 : Nat.Prime 2903 := by norm_num

private theorem p17419 : Nat.Prime 17419 :=
  lucas 17419 3 [2, 3, 2903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2903 primeNil)))

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 :=
  lucas 17989 2 [2, 2, 3, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1499 primeNil))))

private theorem p18191 : Nat.Prime 18191 :=
  lucas 18191 29 [2, 5, 17, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p17 (primeCons p107 primeNil))))

private theorem p3391 : Nat.Prime 3391 := by norm_num

private theorem p20347 : Nat.Prime 20347 :=
  lucas 20347 3 [2, 3, 3391] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3391 primeNil)))

private theorem p2383 : Nat.Prime 2383 := by norm_num

private theorem p23831 : Nat.Prime 23831 :=
  lucas 23831 11 [2, 5, 2383] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p2383 primeNil)))

private theorem p4091 : Nat.Prime 4091 := by norm_num

private theorem p24547 : Nat.Prime 24547 :=
  lucas 24547 2 [2, 3, 4091] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p4091 primeNil)))

private theorem p26641 : Nat.Prime 26641 :=
  lucas 26641 7 [2, 2, 2, 2, 3, 3, 5, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p37 primeNil))))))))

private theorem p28537 : Nat.Prime 28537 :=
  lucas 28537 5 [2, 2, 2, 3, 29, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p29 (primeCons p41 primeNil))))))

private theorem p29527 : Nat.Prime 29527 :=
  lucas 29527 3 [2, 3, 7, 19, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p19 (primeCons p37 primeNil)))))

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p29789 : Nat.Prime 29789 :=
  lucas 29789 2 [2, 2, 11, 677] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p677 primeNil))))

private theorem p34301 : Nat.Prime 34301 :=
  lucas 34301 3 [2, 2, 5, 5, 7, 7, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p7 primeNil)))))))

private theorem p36697 : Nat.Prime 36697 :=
  lucas 36697 5 [2, 2, 2, 3, 11, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p139 primeNil))))))

private theorem p1033 : Nat.Prime 1033 := by norm_num

private theorem p37189 : Nat.Prime 37189 :=
  lucas 37189 2 [2, 2, 3, 3, 1033] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1033 primeNil)))))

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p41609 : Nat.Prime 41609 :=
  lucas 41609 3 [2, 2, 2, 7, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p743 primeNil)))))

private theorem p47653 : Nat.Prime 47653 :=
  lucas 47653 13 [2, 2, 3, 11, 19, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p19 (primeCons p19 primeNil))))))

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p49057 : Nat.Prime 49057 :=
  lucas 49057 5 [2, 2, 2, 2, 2, 3, 7, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p73 primeNil))))))))

private theorem p49613 : Nat.Prime 49613 :=
  lucas 49613 2 [2, 2, 79, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p79 (primeCons p157 primeNil))))

private theorem p51361 : Nat.Prime 51361 :=
  lucas 51361 37 [2, 2, 2, 2, 2, 3, 5, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p107 primeNil))))))))

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p58057 : Nat.Prime 58057 :=
  lucas 58057 7 [2, 2, 2, 3, 41, 59] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p59 primeNil))))))

private theorem p76243 : Nat.Prime 76243 :=
  lucas 76243 3 [2, 3, 97, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p97 (primeCons p131 primeNil))))

private theorem p1879 : Nat.Prime 1879 := by norm_num

private theorem p78919 : Nat.Prime 78919 :=
  lucas 78919 3 [2, 3, 7, 1879] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p1879 primeNil))))

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p79349 : Nat.Prime 79349 :=
  lucas 79349 2 [2, 2, 83, 239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p83 (primeCons p239 primeNil))))

private theorem p89939 : Nat.Prime 89939 :=
  lucas 89939 2 [2, 193, 233] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p193 (primeCons p233 primeNil)))

private theorem p449 : Nat.Prime 449 := by norm_num

private theorem p94291 : Nat.Prime 94291 :=
  lucas 94291 2 [2, 3, 5, 7, 449] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p449 primeNil)))))

private theorem p1523 : Nat.Prime 1523 := by norm_num

private theorem p100519 : Nat.Prime 100519 :=
  lucas 100519 6 [2, 3, 11, 1523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p1523 primeNil))))

private theorem p104233 : Nat.Prime 104233 :=
  lucas 104233 7 [2, 2, 2, 3, 43, 101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p43 (primeCons p101 primeNil))))))

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p161047 : Nat.Prime 161047 :=
  lucas 161047 5 [2, 3, 3, 23, 389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p389 primeNil)))))

private theorem p165551 : Nat.Prime 165551 :=
  lucas 165551 7 [2, 5, 5, 7, 11, 43] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p11 (primeCons p43 primeNil))))))

private theorem p3229 : Nat.Prime 3229 := by norm_num

private theorem p193741 : Nat.Prime 193741 :=
  lucas 193741 2 [2, 2, 3, 5, 3229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p3229 primeNil)))))

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p295417 : Nat.Prime 295417 :=
  lucas 295417 5 [2, 2, 2, 3, 3, 11, 373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p373 primeNil)))))))

private theorem p2549 : Nat.Prime 2549 := by norm_num

private theorem p387449 : Nat.Prime 387449 :=
  lucas 387449 3 [2, 2, 2, 19, 2549] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p2549 primeNil)))))

private theorem p399023 : Nat.Prime 399023 :=
  lucas 399023 5 [2, 13, 103, 149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p103 (primeCons p149 primeNil))))

private theorem p3643 : Nat.Prime 3643 := by norm_num

private theorem p87433 : Nat.Prime 87433 :=
  lucas 87433 5 [2, 2, 2, 3, 3643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3643 primeNil)))))

private theorem p524599 : Nat.Prime 524599 :=
  lucas 524599 3 [2, 3, 87433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p87433 primeNil)))

private theorem p1021 : Nat.Prime 1021 := by norm_num

private theorem p561551 : Nat.Prime 561551 :=
  lucas 561551 7 [2, 5, 5, 11, 1021] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p1021 primeNil)))))

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p163729 : Nat.Prime 163729 :=
  lucas 163729 7 [2, 2, 2, 2, 3, 3, 3, 379] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p379 primeNil))))))))

private theorem p654917 : Nat.Prime 654917 :=
  lucas 654917 2 [2, 2, 163729] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p163729 primeNil)))

private theorem p9277 : Nat.Prime 9277 := by norm_num

private theorem p705053 : Nat.Prime 705053 :=
  lucas 705053 2 [2, 2, 19, 9277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p9277 primeNil))))

private theorem p842209 : Nat.Prime 842209 :=
  lucas 842209 17 [2, 2, 2, 2, 2, 3, 31, 283] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p283 primeNil))))))))

private theorem p5209 : Nat.Prime 5209 := by norm_num

private theorem p1531447 : Nat.Prime 1531447 :=
  lucas 1531447 5 [2, 3, 7, 7, 5209] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p5209 primeNil)))))

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p1552669 : Nat.Prime 1552669 :=
  lucas 1552669 2 [2, 2, 3, 13, 37, 269] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p37 (primeCons p269 primeNil))))))

private theorem p7867 : Nat.Prime 7867 := by norm_num

private theorem p2249963 : Nat.Prime 2249963 :=
  lucas 2249963 2 [2, 11, 13, 7867] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p13 (primeCons p7867 primeNil))))

private theorem p2460877 : Nat.Prime 2460877 :=
  lucas 2460877 2 [2, 2, 3, 11, 103, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p103 (primeCons p181 primeNil))))))

private theorem p5741 : Nat.Prime 5741 := by norm_num

private theorem p413353 : Nat.Prime 413353 :=
  lucas 413353 7 [2, 2, 2, 3, 3, 5741] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5741 primeNil))))))

private theorem p2480119 : Nat.Prime 2480119 :=
  lucas 2480119 3 [2, 3, 413353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p413353 primeNil)))

private theorem p5849 : Nat.Prime 5849 := by norm_num

private theorem p2538467 : Nat.Prime 2538467 :=
  lucas 2538467 5 [2, 7, 31, 5849] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p31 (primeCons p5849 primeNil))))

private theorem p708823 : Nat.Prime 708823 :=
  lucas 708823 5 [2, 3, 3, 53, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p53 (primeCons p743 primeNil)))))

private theorem p2835293 : Nat.Prime 2835293 :=
  lucas 2835293 2 [2, 2, 708823] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p708823 primeNil)))

private theorem p467 : Nat.Prime 467 := by norm_num

private theorem p14011 : Nat.Prime 14011 :=
  lucas 14011 2 [2, 3, 5, 467] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p467 primeNil))))

private theorem p4511543 : Nat.Prime 4511543 :=
  lucas 4511543 5 [2, 7, 23, 14011] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p23 (primeCons p14011 primeNil))))

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p6273767 : Nat.Prime 6273767 :=
  lucas 6273767 5 [2, 73, 97, 443] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p73 (primeCons p97 (primeCons p443 primeNil))))

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p6944779 : Nat.Prime 6944779 :=
  lucas 6944779 7 [2, 3, 3, 3, 3, 163, 263] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p163 (primeCons p263 primeNil)))))))

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p9112091 : Nat.Prime 9112091 :=
  lucas 9112091 2 [2, 5, 13, 29, 2417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p29 (primeCons p2417 primeNil)))))

private theorem p1229 : Nat.Prime 1229 := by norm_num

private theorem p22123 : Nat.Prime 22123 :=
  lucas 22123 2 [2, 3, 3, 1229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1229 primeNil))))

private theorem p132739 : Nat.Prime 132739 :=
  lucas 132739 10 [2, 3, 22123] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p22123 primeNil)))

private theorem p11946511 : Nat.Prime 11946511 :=
  lucas 11946511 12 [2, 3, 3, 5, 132739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p132739 primeNil)))))

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p57413 : Nat.Prime 57413 :=
  lucas 57413 2 [2, 2, 31, 463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p463 primeNil))))

private theorem p344479 : Nat.Prime 344479 :=
  lucas 344479 6 [2, 3, 57413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p57413 primeNil)))

private theorem p14468119 : Nat.Prime 14468119 :=
  lucas 14468119 3 [2, 3, 7, 344479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p344479 primeNil))))

private theorem p1163 : Nat.Prime 1163 := by norm_num

private theorem p16944911 : Nat.Prime 16944911 :=
  lucas 16944911 7 [2, 5, 31, 47, 1163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p47 (primeCons p1163 primeNil)))))

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p23899 : Nat.Prime 23899 :=
  lucas 23899 2 [2, 3, 7, 569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p569 primeNil))))

private theorem p95597 : Nat.Prime 95597 :=
  lucas 95597 2 [2, 2, 23899] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p23899 primeNil)))

private theorem p2867911 : Nat.Prime 2867911 :=
  lucas 2867911 3 [2, 3, 5, 95597] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p95597 primeNil))))

private theorem p17207467 : Nat.Prime 17207467 :=
  lucas 17207467 3 [2, 3, 2867911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2867911 primeNil)))

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p18252859 : Nat.Prime 18252859 :=
  lucas 18252859 2 [2, 3, 13, 241, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p241 (primeCons p971 primeNil)))))

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p26017 : Nat.Prime 26017 :=
  lucas 26017 5 [2, 2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p271 primeNil)))))))

private theorem p24664117 : Nat.Prime 24664117 :=
  lucas 24664117 2 [2, 2, 3, 79, 26017] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p26017 primeNil)))))

private theorem p2267 : Nat.Prime 2267 := by norm_num

private theorem p27516847 : Nat.Prime 27516847 :=
  lucas 27516847 5 [2, 3, 7, 17, 17, 2267] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p17 (primeCons p17 (primeCons p2267 primeNil))))))

private theorem p2917 : Nat.Prime 2917 := by norm_num

private theorem p87511 : Nat.Prime 87511 :=
  lucas 87511 3 [2, 3, 5, 2917] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p2917 primeNil))))

private theorem p1575199 : Nat.Prime 1575199 :=
  lucas 1575199 13 [2, 3, 3, 87511] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p87511 primeNil))))

private theorem p28353583 : Nat.Prime 28353583 :=
  lucas 28353583 11 [2, 3, 3, 1575199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1575199 primeNil))))

private theorem p997 : Nat.Prime 997 := by norm_num

private theorem p28522177 : Nat.Prime 28522177 :=
  lucas 28522177 11 [2, 2, 2, 2, 2, 2, 3, 149, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p149 (primeCons p997 primeNil)))))))))

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p37920193 : Nat.Prime 37920193 :=
  lucas 37920193 7 [2, 2, 2, 2, 2, 2, 3, 23, 31, 277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p23 (primeCons p31 (primeCons p277 primeNil))))))))))

private theorem p34913 : Nat.Prime 34913 :=
  lucas 34913 3 [2, 2, 2, 2, 2, 1091] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1091 primeNil))))))

private theorem p49646287 : Nat.Prime 49646287 :=
  lucas 49646287 3 [2, 3, 3, 79, 34913] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p79 (primeCons p34913 primeNil)))))

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p53171 : Nat.Prime 53171 :=
  lucas 53171 2 [2, 5, 13, 409] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p409 primeNil))))

private theorem p2233183 : Nat.Prime 2233183 :=
  lucas 2233183 17 [2, 3, 7, 53171] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p53171 primeNil))))

private theorem p8932733 : Nat.Prime 8932733 :=
  lucas 8932733 2 [2, 2, 2233183] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2233183 primeNil)))

private theorem p53596399 : Nat.Prime 53596399 :=
  lucas 53596399 3 [2, 3, 8932733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p8932733 primeNil)))

private theorem p2503 : Nat.Prime 2503 := by norm_num

private theorem p3671 : Nat.Prime 3671 := by norm_num

private theorem p55131079 : Nat.Prime 55131079 :=
  lucas 55131079 6 [2, 3, 2503, 3671] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2503 (primeCons p3671 primeNil))))

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p21491 : Nat.Prime 21491 :=
  lucas 21491 2 [2, 5, 7, 307] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p307 primeNil))))

private theorem p644731 : Nat.Prime 644731 :=
  lucas 644731 2 [2, 3, 5, 21491] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p21491 primeNil))))

private theorem p61894177 : Nat.Prime 61894177 :=
  lucas 61894177 5 [2, 2, 2, 2, 2, 3, 644731] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p644731 primeNil)))))))

private theorem p69850243 : Nat.Prime 69850243 :=
  lucas 69850243 2 [2, 3, 3, 3, 7, 11, 107, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p11 (primeCons p107 (primeCons p157 primeNil))))))))

private theorem p13567 : Nat.Prime 13567 :=
  lucas 13567 3 [2, 3, 7, 17, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p17 (primeCons p19 primeNil)))))

private theorem p135671 : Nat.Prime 135671 :=
  lucas 135671 7 [2, 5, 13567] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13567 primeNil)))

private theorem p73262341 : Nat.Prime 73262341 :=
  lucas 73262341 6 [2, 2, 3, 3, 3, 5, 135671] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p135671 primeNil)))))))

private theorem p195413 : Nat.Prime 195413 :=
  lucas 195413 2 [2, 2, 7, 7, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p997 primeNil)))))

private theorem p37910123 : Nat.Prime 37910123 :=
  lucas 37910123 2 [2, 97, 195413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p97 (primeCons p195413 primeNil)))

private theorem p75820247 : Nat.Prime 75820247 :=
  lucas 75820247 5 [2, 37910123] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p37910123 primeNil))

private theorem p2389 : Nat.Prime 2389 := by norm_num

private theorem p43003 : Nat.Prime 43003 :=
  lucas 43003 5 [2, 3, 3, 2389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p2389 primeNil))))

private theorem p2322163 : Nat.Prime 2322163 :=
  lucas 2322163 2 [2, 3, 3, 3, 43003] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p43003 primeNil)))))

private theorem p78953543 : Nat.Prime 78953543 :=
  lucas 78953543 5 [2, 17, 2322163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p2322163 primeNil)))

private theorem p3907 : Nat.Prime 3907 := by norm_num

private theorem p15629 : Nat.Prime 15629 :=
  lucas 15629 2 [2, 2, 3907] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3907 primeNil)))

private theorem p375097 : Nat.Prime 375097 :=
  lucas 375097 10 [2, 2, 2, 3, 15629] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p15629 primeNil)))))

private theorem p90023281 : Nat.Prime 90023281 :=
  lucas 90023281 7 [2, 2, 2, 2, 3, 5, 375097] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p375097 primeNil)))))))

private theorem p254831 : Nat.Prime 254831 :=
  lucas 254831 11 [2, 5, 17, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p17 (primeCons p1499 primeNil))))

private theorem p92248823 : Nat.Prime 92248823 :=
  lucas 92248823 5 [2, 181, 254831] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p181 (primeCons p254831 primeNil)))

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p351829 : Nat.Prime 351829 :=
  lucas 351829 2 [2, 2, 3, 3, 29, 337] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p337 primeNil))))))

private theorem p94993831 : Nat.Prime 94993831 :=
  lucas 94993831 3 [2, 3, 3, 3, 5, 351829] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p351829 primeNil))))))

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p1447 : Nat.Prime 1447 := by norm_num

private theorem p96404929 : Nat.Prime 96404929 :=
  lucas 96404929 7 [2, 2, 2, 2, 2, 2, 3, 347, 1447] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p347 (primeCons p1447 primeNil)))))))))

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p183871 : Nat.Prime 183871 :=
  lucas 183871 7 [2, 3, 3, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p227 primeNil)))))))

private theorem p119883893 : Nat.Prime 119883893 :=
  lucas 119883893 2 [2, 2, 163, 183871] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p163 (primeCons p183871 primeNil))))

private theorem p2203 : Nat.Prime 2203 := by norm_num

private theorem p762239 : Nat.Prime 762239 :=
  lucas 762239 7 [2, 173, 2203] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p173 (primeCons p2203 primeNil)))

private theorem p123482719 : Nat.Prime 123482719 :=
  lucas 123482719 6 [2, 3, 3, 3, 3, 762239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p762239 primeNil))))))

private theorem p3583 : Nat.Prime 3583 := by norm_num

private theorem p57329 : Nat.Prime 57329 :=
  lucas 57329 3 [2, 2, 2, 2, 3583] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3583 primeNil)))))

private theorem p153871037 : Nat.Prime 153871037 :=
  lucas 153871037 2 [2, 2, 11, 61, 57329] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p61 (primeCons p57329 primeNil)))))

private theorem p32957 : Nat.Prime 32957 :=
  lucas 32957 12 [2, 2, 7, 11, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p11 (primeCons p107 primeNil)))))

private theorem p154897901 : Nat.Prime 154897901 :=
  lucas 154897901 2 [2, 2, 5, 5, 47, 32957] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p47 (primeCons p32957 primeNil))))))

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p135019 : Nat.Prime 135019 :=
  lucas 135019 2 [2, 3, 3, 13, 577] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p577 primeNil)))))

private theorem p177414967 : Nat.Prime 177414967 :=
  lucas 177414967 3 [2, 3, 3, 73, 135019] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p73 (primeCons p135019 primeNil)))))

private theorem p1087 : Nat.Prime 1087 := by norm_num

private theorem p237020351 : Nat.Prime 237020351 :=
  lucas 237020351 7 [2, 5, 5, 7, 7, 89, 1087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p89 (primeCons p1087 primeNil)))))))

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p29411 : Nat.Prime 29411 :=
  lucas 29411 2 [2, 5, 17, 173] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p17 (primeCons p173 primeNil))))

private theorem p291345367 : Nat.Prime 291345367 :=
  lucas 291345367 5 [2, 3, 13, 127, 29411] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p127 (primeCons p29411 primeNil)))))

private theorem p527207 : Nat.Prime 527207 :=
  lucas 527207 5 [2, 23, 73, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p23 (primeCons p73 (primeCons p157 primeNil))))

private theorem p292072679 : Nat.Prime 292072679 :=
  lucas 292072679 13 [2, 277, 527207] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p277 (primeCons p527207 primeNil)))

private theorem p601 : Nat.Prime 601 := by norm_num

private theorem p710383 : Nat.Prime 710383 :=
  lucas 710383 3 [2, 3, 197, 601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p197 (primeCons p601 primeNil))))

private theorem p298360861 : Nat.Prime 298360861 :=
  lucas 298360861 2 [2, 2, 3, 5, 7, 710383] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p710383 primeNil))))))

private theorem p1495009 : Nat.Prime 1495009 :=
  lucas 1495009 7 [2, 2, 2, 2, 2, 3, 3, 29, 179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p179 primeNil)))))))))

private theorem p304981837 : Nat.Prime 304981837 :=
  lucas 304981837 2 [2, 2, 3, 17, 1495009] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p1495009 primeNil)))))

private theorem p221653 : Nat.Prime 221653 :=
  lucas 221653 5 [2, 2, 3, 3, 47, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p47 (primeCons p131 primeNil))))))

private theorem p320066933 : Nat.Prime 320066933 :=
  lucas 320066933 2 [2, 2, 19, 19, 221653] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p19 (primeCons p221653 primeNil)))))

private theorem p4339 : Nat.Prime 4339 := by norm_num

private theorem p52069 : Nat.Prime 52069 :=
  lucas 52069 2 [2, 2, 3, 4339] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p4339 primeNil))))

private theorem p342301607 : Nat.Prime 342301607 :=
  lucas 342301607 5 [2, 19, 173, 52069] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p173 (primeCons p52069 primeNil))))

private theorem p3853 : Nat.Prime 3853 := by norm_num

private theorem p15413 : Nat.Prime 15413 :=
  lucas 15413 2 [2, 2, 3853] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3853 primeNil)))

private theorem p36251377 : Nat.Prime 36251377 :=
  lucas 36251377 11 [2, 2, 2, 2, 3, 7, 7, 15413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p15413 primeNil))))))))

private theorem p362513771 : Nat.Prime 362513771 :=
  lucas 362513771 2 [2, 5, 36251377] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p36251377 primeNil)))

private theorem p9719 : Nat.Prime 9719 := by norm_num

private theorem p371401867 : Nat.Prime 371401867 :=
  lucas 371401867 5 [2, 3, 3, 11, 193, 9719] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p193 (primeCons p9719 primeNil))))))

private theorem p1031 : Nat.Prime 1031 := by norm_num

private theorem p2591 : Nat.Prime 2591 := by norm_num

private theorem p416726077 : Nat.Prime 416726077 :=
  lucas 416726077 2 [2, 2, 3, 13, 1031, 2591] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p1031 (primeCons p2591 primeNil))))))

private theorem p2657 : Nat.Prime 2657 := by norm_num

private theorem p5468107 : Nat.Prime 5468107 :=
  lucas 5468107 2 [2, 3, 7, 7, 7, 2657] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p7 (primeCons p2657 primeNil))))))

private theorem p426512347 : Nat.Prime 426512347 :=
  lucas 426512347 3 [2, 3, 13, 5468107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p5468107 primeNil))))

private theorem p4211 : Nat.Prime 4211 := by norm_num

private theorem p134753 : Nat.Prime 134753 :=
  lucas 134753 3 [2, 2, 2, 2, 2, 4211] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p4211 primeNil))))))

private theorem p602345911 : Nat.Prime 602345911 :=
  lucas 602345911 6 [2, 3, 5, 149, 134753] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p149 (primeCons p134753 primeNil)))))

private theorem g0_5 : Good 0 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 0

private theorem g0_23 : Good 0 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 0

private theorem g0_37 : Good 0 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 0

private theorem g0_41 : Good 0 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 0

private theorem g1_5 : Good 1 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 1

private theorem g1_7 : Good 1 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 1

private theorem g1_11 : Good 1 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 1

private theorem g1_19 : Good 1 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g0_5 (goodCons p5 g0_5 (goodNil 0)))

private theorem g1_103 : Good 1 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g0_5 (goodCons p23 g0_23 (goodNil 0)))

private theorem g1_157 : Good 1 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g0_5 (goodCons p37 g0_37 (goodNil 0)))

private theorem g1_179 : Good 1 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g0_5 (goodCons p41 g0_41 (goodNil 0)))

private theorem g2_5 : Good 2 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 2

private theorem g2_7 : Good 2 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 2

private theorem g2_11 : Good 2 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 2

private theorem g2_37 : Good 2 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 2

private theorem g2_547 : Good 2 547 :=
  goodFactors [5, 157] (by decide +kernel) (goodCons p5 g1_5 (goodCons p157 g1_157 (goodNil 1)))

private theorem g2_557 : Good 2 557 :=
  goodFactors [7, 103] (by decide +kernel) (goodCons p7 g1_7 (goodCons p103 g1_103 (goodNil 1)))

private theorem g2_1019 : Good 2 1019 :=
  goodFactors [5, 179] (by decide +kernel) (goodCons p5 g1_5 (goodCons p179 g1_179 (goodNil 1)))

private theorem g2_1327 : Good 2 1327 :=
  goodFactors [19, 103] (by decide +kernel) (goodCons p19 g1_19 (goodCons p103 g1_103 (goodNil 1)))

private theorem g2_2027 : Good 2 2027 :=
  goodFactors [11, 157] (by decide +kernel) (goodCons p11 g1_11 (goodCons p157 g1_157 (goodNil 1)))

private theorem g3_5 : Good 3 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 3

private theorem g3_7 : Good 3 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 3

private theorem g3_13 : Good 3 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 3

private theorem g3_17 : Good 3 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 3

private theorem g3_101 : Good 3 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 3

private theorem g3_4157 : Good 3 4157 :=
  goodFactors [11, 547] (by decide +kernel) (goodCons p11 g2_11 (goodCons p547 g2_547 (goodNil 2)))

private theorem g3_6011 : Good 3 6011 :=
  goodFactors [7, 1019] (by decide +kernel) (goodCons p7 g2_7 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g3_6899 : Good 3 6899 :=
  goodFactors [5, 1327] (by decide +kernel) (goodCons p5 g2_5 (goodCons p1327 g2_1327 (goodNil 2)))

private theorem g3_7933 : Good 3 7933 :=
  goodFactors [11, 557] (by decide +kernel) (goodCons p11 g2_11 (goodCons p557 g2_557 (goodNil 2)))

private theorem g3_14969 : Good 3 14969 :=
  goodFactors [5, 2027] (by decide +kernel) (goodCons p5 g2_5 (goodCons p2027 g2_2027 (goodNil 2)))

private theorem g3_58057 : Good 3 58057 :=
  goodFactors [37, 1019] (by decide +kernel) (goodCons p37 g2_37 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g4_5 : Good 4 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 4

private theorem g4_11 : Good 4 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 4

private theorem g4_37 : Good 4 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 4

private theorem g4_17989 : Good 4 17989 :=
  goodFactors [5, 4157] (by decide +kernel) (goodCons p5 g3_5 (goodCons p4157 g3_4157 (goodNil 3)))

private theorem g4_29527 : Good 4 29527 :=
  goodFactors [5, 6011] (by decide +kernel) (goodCons p5 g3_5 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g4_36697 : Good 4 36697 :=
  goodFactors [5, 7933] (by decide +kernel) (goodCons p5 g3_5 (goodCons p7933 g3_7933 (goodNil 3)))

private theorem g4_47653 : Good 4 47653 :=
  goodFactors [7, 6011] (by decide +kernel) (goodCons p7 g3_7 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g4_89939 : Good 4 89939 :=
  goodFactors [5, 5, 4157] (by decide +kernel) (goodCons p5 g3_5 (goodCons p5 g3_5 (goodCons p4157 g3_4157 (goodNil 3))))

private theorem g4_100519 : Good 4 100519 :=
  goodFactors [17, 6899] (by decide +kernel) (goodCons p17 g3_17 (goodCons p6899 g3_6899 (goodNil 3)))

private theorem g4_705053 : Good 4 705053 :=
  goodFactors [13, 58057] (by decide +kernel) (goodCons p13 g3_13 (goodCons p58057 g3_58057 (goodNil 3)))

private theorem g4_1552669 : Good 4 1552669 :=
  goodFactors [101, 14969] (by decide +kernel) (goodCons p101 g3_101 (goodCons p14969 g3_14969 (goodNil 3)))

private theorem g5_5 : Good 5 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 5

private theorem g5_7 : Good 5 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 5

private theorem g5_11 : Good 5 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 5

private theorem g5_13 : Good 5 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 5

private theorem g5_19 : Good 5 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g4_5 (goodCons p5 g4_5 (goodNil 4)))

private theorem g5_37 : Good 5 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 5

private theorem g5_131 : Good 5 131 :=
  goodBase (base_of_rev_prime p131 ((show revbits 131 = 193 from by decide +kernel).symm ▸ p193)) 5

private theorem g5_167 : Good 5 167 :=
  goodBase (base_of_rev_prime p167 ((show revbits 167 = 229 from by decide +kernel).symm ▸ p229)) 5

private theorem g5_79349 : Good 5 79349 :=
  goodFactors [5, 17989] (by decide +kernel) (goodCons p5 g4_5 (goodCons p17989 g4_17989 (goodNil 4)))

private theorem g5_161047 : Good 5 161047 :=
  goodFactors [5, 47653] (by decide +kernel) (goodCons p5 g4_5 (goodCons p47653 g4_47653 (goodNil 4)))

private theorem g5_193741 : Good 5 193741 :=
  goodFactors [5, 36697] (by decide +kernel) (goodCons p5 g4_5 (goodCons p36697 g4_36697 (goodNil 4)))

private theorem g5_387449 : Good 5 387449 :=
  goodFactors [11, 29527] (by decide +kernel) (goodCons p11 g4_11 (goodCons p29527 g4_29527 (goodNil 4)))

private theorem g5_399023 : Good 5 399023 :=
  goodFactors [5, 100519] (by decide +kernel) (goodCons p5 g4_5 (goodCons p100519 g4_100519 (goodNil 4)))

private theorem g5_561551 : Good 5 561551 :=
  goodFactors [11, 89939] (by decide +kernel) (goodCons p11 g4_11 (goodCons p89939 g4_89939 (goodNil 4)))

private theorem g5_654917 : Good 5 654917 :=
  goodFactors [37, 17989] (by decide +kernel) (goodCons p37 g4_37 (goodCons p17989 g4_17989 (goodNil 4)))

private theorem g5_2249963 : Good 5 2249963 :=
  goodFactors [5, 705053] (by decide +kernel) (goodCons p5 g4_5 (goodCons p705053 g4_705053 (goodNil 4)))

private theorem g5_4511543 : Good 5 4511543 :=
  goodFactors [5, 1552669] (by decide +kernel) (goodCons p5 g4_5 (goodCons p1552669 g4_1552669 (goodNil 4)))

private theorem g6_5 : Good 6 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 6

private theorem g6_7 : Good 6 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 6

private theorem g6_11 : Good 6 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 6

private theorem g6_13 : Good 6 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 6

private theorem g6_19 : Good 6 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g5_5 (goodCons p5 g5_5 (goodNil 5)))

private theorem g6_23 : Good 6 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 6

private theorem g6_29 : Good 6 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 6

private theorem g6_31 : Good 6 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 6

private theorem g6_41 : Good 6 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 6

private theorem g6_43 : Good 6 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 6

private theorem g6_61 : Good 6 61 :=
  goodBase (base_of_rev_prime p61 ((show revbits 61 = 47 from by decide +kernel).symm ▸ p47)) 6

private theorem g6_67 : Good 6 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 6

private theorem g6_97 : Good 6 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 6

private theorem g6_107 : Good 6 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 6

private theorem g6_149 : Good 6 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g5_13 (goodCons p13 g5_13 (goodNil 5)))

private theorem g6_181 : Good 6 181 :=
  goodBase (base_of_rev_prime p181 ((show revbits 181 = 173 from by decide +kernel).symm ▸ p173)) 6

private theorem g6_433 : Good 6 433 :=
  goodBase (base_of_rev_prime p433 ((show revbits 433 = 283 from by decide +kernel).symm ▸ p283)) 6

private theorem g6_1069 : Good 6 1069 :=
  goodFactors [11, 131] (by decide +kernel) (goodCons p11 g5_11 (goodCons p131 g5_131 (goodNil 5)))

private theorem g6_1091 : Good 6 1091 :=
  goodBase (base_of_rev_prime p1091 ((show revbits 1091 = 1553 from by decide +kernel).symm ▸ p1553)) 6

private theorem g6_1097 : Good 6 1097 :=
  goodFactors [7, 167] (by decide +kernel) (goodCons p7 g5_7 (goodCons p167 g5_167 (goodNil 5)))

private theorem g6_1627 : Good 6 1627 :=
  goodBase (base_of_rev_prime p1627 ((show revbits 1627 = 1747 from by decide +kernel).symm ▸ p1747)) 6

private theorem g6_11807 : Good 6 11807 :=
  goodBase (base_of_rev_prime p11807 ((show revbits 11807 = 15901 from by decide +kernel).symm ▸ p15901)) 6

private theorem g6_524599 : Good 6 524599 :=
  goodFactors [5, 193741] (by decide +kernel) (goodCons p5 g5_5 (goodCons p193741 g5_193741 (goodNil 5)))

private theorem g6_842209 : Good 6 842209 :=
  goodFactors [7, 79349] (by decide +kernel) (goodCons p7 g5_7 (goodCons p79349 g5_79349 (goodNil 5)))

private theorem g6_1531447 : Good 6 1531447 :=
  goodFactors [5, 387449] (by decide +kernel) (goodCons p5 g5_5 (goodCons p387449 g5_387449 (goodNil 5)))

private theorem g6_2460877 : Good 6 2460877 :=
  goodFactors [37, 79349] (by decide +kernel) (goodCons p37 g5_37 (goodCons p79349 g5_79349 (goodNil 5)))

private theorem g6_2480119 : Good 6 2480119 :=
  goodFactors [7, 561551] (by decide +kernel) (goodCons p7 g5_7 (goodCons p561551 g5_561551 (goodNil 5)))

private theorem g6_2538467 : Good 6 2538467 :=
  goodFactors [5, 654917] (by decide +kernel) (goodCons p5 g5_5 (goodCons p654917 g5_654917 (goodNil 5)))

private theorem g6_2835293 : Good 6 2835293 :=
  goodFactors [19, 161047] (by decide +kernel) (goodCons p19 g5_19 (goodCons p161047 g5_161047 (goodNil 5)))

private theorem g6_6273767 : Good 6 6273767 :=
  goodFactors [19, 399023] (by decide +kernel) (goodCons p19 g5_19 (goodCons p399023 g5_399023 (goodNil 5)))

private theorem g6_11946511 : Good 6 11946511 :=
  goodFactors [7, 2249963] (by decide +kernel) (goodCons p7 g5_7 (goodCons p2249963 g5_2249963 (goodNil 5)))

private theorem g6_16944911 : Good 6 16944911 :=
  goodFactors [7, 4511543] (by decide +kernel) (goodCons p7 g5_7 (goodCons p4511543 g5_4511543 (goodNil 5)))

private theorem g7_5 : Good 7 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 7

private theorem g7_7 : Good 7 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 7

private theorem g7_11 : Good 7 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 7

private theorem g7_13 : Good 7 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 7

private theorem g7_17 : Good 7 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 7

private theorem g7_19 : Good 7 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g6_5 (goodCons p5 g6_5 (goodNil 6)))

private theorem g7_23 : Good 7 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 7

private theorem g7_37 : Good 7 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 7

private theorem g7_41 : Good 7 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 7

private theorem g7_47 : Good 7 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 7

private theorem g7_53 : Good 7 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 7

private theorem g7_67 : Good 7 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 7

private theorem g7_71 : Good 7 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 7

private theorem g7_79 : Good 7 79 :=
  goodFactors [11, 11] (by decide +kernel) (goodCons p11 g6_11 (goodCons p11 g6_11 (goodNil 6)))

private theorem g7_89 : Good 7 89 :=
  goodFactors [7, 11] (by decide +kernel) (goodCons p7 g6_7 (goodCons p11 g6_11 (goodNil 6)))

private theorem g7_101 : Good 7 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 7

private theorem g7_139 : Good 7 139 :=
  goodFactors [11, 19] (by decide +kernel) (goodCons p11 g6_11 (goodCons p19 g6_19 (goodNil 6)))

private theorem g7_163 : Good 7 163 :=
  goodBase (base_of_rev_prime p163 ((show revbits 163 = 197 from by decide +kernel).symm ▸ p197)) 7

private theorem g7_179 : Good 7 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g6_5 (goodCons p41 g6_41 (goodNil 6)))

private theorem g7_191 : Good 7 191 :=
  goodFactors [11, 23] (by decide +kernel) (goodCons p11 g6_11 (goodCons p23 g6_23 (goodNil 6)))

private theorem g7_233 : Good 7 233 :=
  goodBase (base_of_rev_prime p233 ((show revbits 233 = 151 from by decide +kernel).symm ▸ p151)) 7

private theorem g7_751 : Good 7 751 :=
  goodFactors [23, 43] (by decide +kernel) (goodCons p23 g6_23 (goodCons p43 g6_43 (goodNil 6)))

private theorem g7_827 : Good 7 827 :=
  goodBase (base_of_rev_prime p827 ((show revbits 827 = 883 from by decide +kernel).symm ▸ p883)) 7

private theorem g7_1823 : Good 7 1823 :=
  goodFactors [11, 181] (by decide +kernel) (goodCons p11 g6_11 (goodCons p181 g6_181 (goodNil 6)))

private theorem g7_1949 : Good 7 1949 :=
  goodBase (base_of_rev_prime p1949 ((show revbits 1949 = 1487 from by decide +kernel).symm ▸ p1487)) 7

private theorem g7_2803 : Good 7 2803 :=
  goodFactors [31, 107] (by decide +kernel) (goodCons p31 g6_31 (goodCons p107 g6_107 (goodNil 6)))

private theorem g7_3539 : Good 7 3539 :=
  goodBase (base_of_rev_prime p3539 ((show revbits 3539 = 3259 from by decide +kernel).symm ▸ p3259)) 7

private theorem g7_3541 : Good 7 3541 :=
  goodFactors [41, 67] (by decide +kernel) (goodCons p41 g6_41 (goodCons p67 g6_67 (goodNil 6)))

private theorem g7_5783 : Good 7 5783 :=
  goodFactors [7, 11, 97] (by decide +kernel) (goodCons p7 g6_7 (goodCons p11 g6_11 (goodCons p97 g6_97 (goodNil 6))))

private theorem g7_6121 : Good 7 6121 :=
  goodBase (base_of_rev_prime p6121 ((show revbits 6121 = 4861 from by decide +kernel).symm ▸ p4861)) 7

private theorem g7_6133 : Good 7 6133 :=
  goodFactors [13, 433] (by decide +kernel) (goodCons p13 g6_13 (goodCons p433 g6_433 (goodNil 6)))

private theorem g7_6689 : Good 7 6689 :=
  goodFactors [5, 7, 11, 11] (by decide +kernel) (goodCons p5 g6_5 (goodCons p7 g6_7 (goodCons p11 g6_11 (goodCons p11 g6_11 (goodNil 6)))))

private theorem g7_7331 : Good 7 7331 :=
  goodBase (base_of_rev_prime p7331 ((show revbits 7331 = 6311 from by decide +kernel).symm ▸ p6311)) 7

private theorem g7_14779 : Good 7 14779 :=
  goodFactors [13, 1091] (by decide +kernel) (goodCons p13 g6_13 (goodCons p1091 g6_1091 (goodNil 6)))

private theorem g7_29789 : Good 7 29789 :=
  goodBase (base_of_rev_prime p29789 ((show revbits 29789 = 23831 from by decide +kernel).symm ▸ p23831)) 7

private theorem g7_6944779 : Good 7 6944779 :=
  goodFactors [13, 524599] (by decide +kernel) (goodCons p13 g6_13 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_9112091 : Good 7 9112091 :=
  goodFactors [5, 2835293] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2835293 g6_2835293 (goodNil 6)))

private theorem g7_14468119 : Good 7 14468119 :=
  goodFactors [29, 524599] (by decide +kernel) (goodCons p29 g6_29 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_17207467 : Good 7 17207467 :=
  goodFactors [11, 2538467] (by decide +kernel) (goodCons p11 g6_11 (goodCons p2538467 g6_2538467 (goodNil 6)))

private theorem g7_18252859 : Good 7 18252859 :=
  goodFactors [5, 11, 524599] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p524599 g6_524599 (goodNil 6))))

private theorem g7_24664117 : Good 7 24664117 :=
  goodFactors [43, 524599] (by decide +kernel) (goodCons p43 g6_43 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_27516847 : Good 7 27516847 :=
  goodFactors [13, 2480119] (by decide +kernel) (goodCons p13 g6_13 (goodCons p2480119 g6_2480119 (goodNil 6)))

private theorem g7_28353583 : Good 7 28353583 :=
  goodFactors [61, 524599] (by decide +kernel) (goodCons p61 g6_61 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_28522177 : Good 7 28522177 :=
  goodFactors [7, 2460877] (by decide +kernel) (goodCons p7 g6_7 (goodCons p2460877 g6_2460877 (goodNil 6)))

private theorem g7_37920193 : Good 7 37920193 :=
  goodFactors [41, 842209] (by decide +kernel) (goodCons p41 g6_41 (goodCons p842209 g6_842209 (goodNil 6)))

private theorem g7_53596399 : Good 7 53596399 :=
  goodFactors [5, 1097, 11807] (by decide +kernel) (goodCons p5 g6_5 (goodCons p1097 g6_1097 (goodCons p11807 g6_11807 (goodNil 6))))

private theorem g7_55131079 : Good 7 55131079 :=
  goodFactors [5, 11946511] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11946511 g6_11946511 (goodNil 6)))

private theorem g7_73262341 : Good 7 73262341 :=
  goodFactors [5, 11, 1531447] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p1531447 g6_1531447 (goodNil 6))))

private theorem g7_78953543 : Good 7 78953543 :=
  goodFactors [7, 16944911] (by decide +kernel) (goodCons p7 g6_7 (goodCons p16944911 g6_16944911 (goodNil 6)))

private theorem g7_90023281 : Good 7 90023281 :=
  goodFactors [43, 1069, 1627] (by decide +kernel) (goodCons p43 g6_43 (goodCons p1069 g6_1069 (goodCons p1627 g6_1627 (goodNil 6))))

private theorem g7_92248823 : Good 7 92248823 :=
  goodFactors [149, 842209] (by decide +kernel) (goodCons p149 g6_149 (goodCons p842209 g6_842209 (goodNil 6)))

private theorem g7_96404929 : Good 7 96404929 :=
  goodFactors [11, 6273767] (by decide +kernel) (goodCons p11 g6_11 (goodCons p6273767 g6_6273767 (goodNil 6)))

private theorem g8_5 : Good 8 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 8

private theorem g8_7 : Good 8 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 8

private theorem g8_11 : Good 8 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 8

private theorem g8_13 : Good 8 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 8

private theorem g8_17 : Good 8 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 8

private theorem g8_19 : Good 8 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g7_5 (goodCons p5 g7_5 (goodNil 7)))

private theorem g8_23 : Good 8 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 8

private theorem g8_29 : Good 8 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 8

private theorem g8_41 : Good 8 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 8

private theorem g8_47 : Good 8 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 8

private theorem g8_1181 : Good 8 1181 :=
  goodBase (base_of_rev_prime p1181 ((show revbits 1181 = 1481 from by decide +kernel).symm ▸ p1481)) 8

private theorem g8_1423 : Good 8 1423 :=
  goodBase (base_of_rev_prime p1423 ((show revbits 1423 = 1933 from by decide +kernel).symm ▸ p1933)) 8

private theorem g8_1531 : Good 8 1531 :=
  goodBase (base_of_rev_prime p1531 ((show revbits 1531 = 1789 from by decide +kernel).symm ▸ p1789)) 8

private theorem g8_2087 : Good 8 2087 :=
  goodFactors [41, 89] (by decide +kernel) (goodCons p41 g7_41 (goodCons p89 g7_89 (goodNil 7)))

private theorem g8_3529 : Good 8 3529 :=
  goodFactors [17, 139] (by decide +kernel) (goodCons p17 g7_17 (goodCons p139 g7_139 (goodNil 7)))

private theorem g8_4027 : Good 8 4027 :=
  goodFactors [53, 67] (by decide +kernel) (goodCons p53 g7_53 (goodCons p67 g7_67 (goodNil 7)))

private theorem g8_4153 : Good 8 4153 :=
  goodBase (base_of_rev_prime p4153 ((show revbits 4153 = 4993 from by decide +kernel).symm ▸ p4993)) 8

private theorem g8_5237 : Good 8 5237 :=
  goodBase (base_of_rev_prime p5237 ((show revbits 5237 = 5573 from by decide +kernel).symm ▸ p5573)) 8

private theorem g8_7211 : Good 8 7211 :=
  goodBase (base_of_rev_prime p7211 ((show revbits 7211 = 6791 from by decide +kernel).symm ▸ p6791)) 8

private theorem g8_8753 : Good 8 8753 :=
  goodFactors [47, 191] (by decide +kernel) (goodCons p47 g7_47 (goodCons p191 g7_191 (goodNil 7)))

private theorem g8_9587 : Good 8 9587 :=
  goodFactors [5, 5, 23, 23] (by decide +kernel) (goodCons p5 g7_5 (goodCons p5 g7_5 (goodCons p23 g7_23 (goodCons p23 g7_23 (goodNil 7)))))

private theorem g8_10369 : Good 8 10369 :=
  goodFactors [11, 751] (by decide +kernel) (goodCons p11 g7_11 (goodCons p751 g7_751 (goodNil 7)))

private theorem g8_14929 : Good 8 14929 :=
  goodFactors [5, 7, 11, 23] (by decide +kernel) (goodCons p5 g7_5 (goodCons p7 g7_7 (goodCons p11 g7_11 (goodCons p23 g7_23 (goodNil 7)))))

private theorem g8_17419 : Good 8 17419 :=
  goodBase (base_of_rev_prime p17419 ((show revbits 17419 = 26641 from by decide +kernel).symm ▸ p26641)) 8

private theorem g8_18191 : Good 8 18191 :=
  goodFactors [11, 2803] (by decide +kernel) (goodCons p11 g7_11 (goodCons p2803 g7_2803 (goodNil 7)))

private theorem g8_20347 : Good 8 20347 :=
  goodBase (base_of_rev_prime p20347 ((show revbits 20347 = 28537 from by decide +kernel).symm ▸ p28537)) 8

private theorem g8_24547 : Good 8 24547 :=
  goodFactors [11, 13, 179] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodCons p179 g7_179 (goodNil 7))))

private theorem g8_41609 : Good 8 41609 :=
  goodBase (base_of_rev_prime p41609 ((show revbits 41609 = 37189 from by decide +kernel).symm ▸ p37189)) 8

private theorem g8_49057 : Good 8 49057 :=
  goodBase (base_of_rev_prime p49057 ((show revbits 49057 = 34301 from by decide +kernel).symm ▸ p34301)) 8

private theorem g8_49613 : Good 8 49613 :=
  goodFactors [5, 7, 13, 101] (by decide +kernel) (goodCons p5 g7_5 (goodCons p7 g7_7 (goodCons p13 g7_13 (goodCons p101 g7_101 (goodNil 7)))))

private theorem g8_51361 : Good 8 51361 :=
  goodFactors [11, 19, 163] (by decide +kernel) (goodCons p11 g7_11 (goodCons p19 g7_19 (goodCons p163 g7_163 (goodNil 7))))

private theorem g8_78919 : Good 8 78919 :=
  goodFactors [7, 71, 233] (by decide +kernel) (goodCons p7 g7_7 (goodCons p71 g7_71 (goodCons p233 g7_233 (goodNil 7))))

private theorem g8_94291 : Good 8 94291 :=
  goodFactors [7, 14779] (by decide +kernel) (goodCons p7 g7_7 (goodCons p14779 g7_14779 (goodNil 7)))

private theorem g8_104233 : Good 8 104233 :=
  goodBase (base_of_rev_prime p104233 ((show revbits 104233 = 76243 from by decide +kernel).symm ▸ p76243)) 8

private theorem g8_165551 : Good 8 165551 :=
  goodFactors [71, 3539] (by decide +kernel) (goodCons p71 g7_71 (goodCons p3539 g7_3539 (goodNil 7)))

private theorem g8_295417 : Good 8 295417 :=
  goodFactors [5, 79, 827] (by decide +kernel) (goodCons p5 g7_5 (goodCons p79 g7_79 (goodCons p827 g7_827 (goodNil 7))))

private theorem g8_49646287 : Good 8 49646287 :=
  goodFactors [7, 9112091] (by decide +kernel) (goodCons p7 g7_7 (goodCons p9112091 g7_9112091 (goodNil 7)))

private theorem g8_61894177 : Good 8 61894177 :=
  goodFactors [5, 6944779] (by decide +kernel) (goodCons p5 g7_5 (goodCons p6944779 g7_6944779 (goodNil 7)))

private theorem g8_69850243 : Good 8 69850243 :=
  goodFactors [7, 14468119] (by decide +kernel) (goodCons p7 g7_7 (goodCons p14468119 g7_14468119 (goodNil 7)))

private theorem g8_75820247 : Good 8 75820247 :=
  goodFactors [5, 24664117] (by decide +kernel) (goodCons p5 g7_5 (goodCons p24664117 g7_24664117 (goodNil 7)))

private theorem g8_94993831 : Good 8 94993831 :=
  goodFactors [7, 17207467] (by decide +kernel) (goodCons p7 g7_7 (goodCons p17207467 g7_17207467 (goodNil 7)))

private theorem g8_119883893 : Good 8 119883893 :=
  goodFactors [5, 18252859] (by decide +kernel) (goodCons p5 g7_5 (goodCons p18252859 g7_18252859 (goodNil 7)))

private theorem g8_123482719 : Good 8 123482719 :=
  goodFactors [11, 1949, 6121] (by decide +kernel) (goodCons p11 g7_11 (goodCons p1949 g7_1949 (goodCons p6121 g7_6121 (goodNil 7))))

private theorem g8_153871037 : Good 8 153871037 :=
  goodFactors [7, 28353583] (by decide +kernel) (goodCons p7 g7_7 (goodCons p28353583 g7_28353583 (goodNil 7)))

private theorem g8_154897901 : Good 8 154897901 :=
  goodFactors [7, 27516847] (by decide +kernel) (goodCons p7 g7_7 (goodCons p27516847 g7_27516847 (goodNil 7)))

private theorem g8_177414967 : Good 8 177414967 :=
  goodFactors [7, 5783, 6133] (by decide +kernel) (goodCons p7 g7_7 (goodCons p5783 g7_5783 (goodCons p6133 g7_6133 (goodNil 7))))

private theorem g8_237020351 : Good 8 237020351 :=
  goodFactors [7, 37920193] (by decide +kernel) (goodCons p7 g7_7 (goodCons p37920193 g7_37920193 (goodNil 7)))

private theorem g8_291345367 : Good 8 291345367 :=
  goodFactors [37, 1823, 7331] (by decide +kernel) (goodCons p37 g7_37 (goodCons p1823 g7_1823 (goodCons p7331 g7_7331 (goodNil 7))))

private theorem g8_292072679 : Good 8 292072679 :=
  goodFactors [17, 28522177] (by decide +kernel) (goodCons p17 g7_17 (goodCons p28522177 g7_28522177 (goodNil 7)))

private theorem g8_298360861 : Good 8 298360861 :=
  goodFactors [7, 55131079] (by decide +kernel) (goodCons p7 g7_7 (goodCons p55131079 g7_55131079 (goodNil 7)))

private theorem g8_304981837 : Good 8 304981837 :=
  goodFactors [7, 53596399] (by decide +kernel) (goodCons p7 g7_7 (goodCons p53596399 g7_53596399 (goodNil 7)))

private theorem g8_320066933 : Good 8 320066933 :=
  goodFactors [5, 73262341] (by decide +kernel) (goodCons p5 g7_5 (goodCons p73262341 g7_73262341 (goodNil 7)))

private theorem g8_342301607 : Good 8 342301607 :=
  goodFactors [5, 96404929] (by decide +kernel) (goodCons p5 g7_5 (goodCons p96404929 g7_96404929 (goodNil 7)))

private theorem g8_362513771 : Good 8 362513771 :=
  goodFactors [5, 90023281] (by decide +kernel) (goodCons p5 g7_5 (goodCons p90023281 g7_90023281 (goodNil 7)))

private theorem g8_371401867 : Good 8 371401867 :=
  goodFactors [5, 7, 3539, 3541] (by decide +kernel) (goodCons p5 g7_5 (goodCons p7 g7_7 (goodCons p3539 g7_3539 (goodCons p3541 g7_3541 (goodNil 7)))))

private theorem g8_416726077 : Good 8 416726077 :=
  goodFactors [5, 78953543] (by decide +kernel) (goodCons p5 g7_5 (goodCons p78953543 g7_78953543 (goodNil 7)))

private theorem g8_426512347 : Good 8 426512347 :=
  goodFactors [5, 92248823] (by decide +kernel) (goodCons p5 g7_5 (goodCons p92248823 g7_92248823 (goodNil 7)))

private theorem g8_602345911 : Good 8 602345911 :=
  goodFactors [5, 6689, 29789] (by decide +kernel) (goodCons p5 g7_5 (goodCons p6689 g7_6689 (goodCons p29789 g7_29789 (goodNil 7))))

private theorem g9_314207653 : Good 9 314207653 :=
  goodFactors [7, 49646287] (by decide +kernel) (goodCons p7 g8_7 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_356410519 : Good 9 356410519 :=
  goodFactors [7, 69850243] (by decide +kernel) (goodCons p7 g8_7 (goodCons p69850243 g8_69850243 (goodNil 8)))

private theorem g9_427860781 : Good 9 427860781 :=
  goodFactors [5, 75820247] (by decide +kernel) (goodCons p5 g8_5 (goodCons p75820247 g8_75820247 (goodNil 8)))

private theorem g9_613783409 : Good 9 613783409 :=
  goodFactors [5, 119883893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p119883893 g8_119883893 (goodNil 8)))

private theorem g9_641837171 : Good 9 641837171 :=
  goodFactors [7, 123482719] (by decide +kernel) (goodCons p7 g8_7 (goodCons p123482719 g8_123482719 (goodNil 8)))

private theorem g9_658996553 : Good 9 658996553 :=
  goodFactors [5, 1181, 104233] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1181 g8_1181 (goodCons p104233 g8_104233 (goodNil 8))))

private theorem g9_790199119 : Good 9 790199119 :=
  goodFactors [5, 4153, 49057] (by decide +kernel) (goodCons p5 g8_5 (goodCons p4153 g8_4153 (goodCons p49057 g8_49057 (goodNil 8))))

private theorem g9_801406841 : Good 9 801406841 :=
  goodFactors [7, 5237, 18191] (by decide +kernel) (goodCons p7 g8_7 (goodCons p5237 g8_5237 (goodCons p18191 g8_18191 (goodNil 8))))

private theorem g9_1083249581 : Good 9 1083249581 :=
  goodFactors [5, 304981837] (by decide +kernel) (goodCons p5 g8_5 (goodCons p304981837 g8_304981837 (goodNil 8)))

private theorem g9_1149397901 : Good 9 1149397901 :=
  goodFactors [5, 298360861] (by decide +kernel) (goodCons p5 g8_5 (goodCons p298360861 g8_298360861 (goodNil 8)))

private theorem g9_1160682959 : Good 9 1160682959 :=
  goodFactors [7, 292072679] (by decide +kernel) (goodCons p7 g8_7 (goodCons p292072679 g8_292072679 (goodNil 8)))

private theorem g9_1180354079 : Good 9 1180354079 :=
  goodFactors [5, 416726077] (by decide +kernel) (goodCons p5 g8_5 (goodCons p416726077 g8_416726077 (goodNil 8)))

private theorem g9_1231709053 : Good 9 1231709053 :=
  goodFactors [5, 320066933] (by decide +kernel) (goodCons p5 g8_5 (goodCons p320066933 g8_320066933 (goodNil 8)))

private theorem g9_1269647593 : Good 9 1269647593 :=
  goodFactors [5, 1531, 165551] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1531 g8_1531 (goodCons p165551 g8_165551 (goodNil 8))))

private theorem g9_1284470801 : Good 9 1284470801 :=
  goodFactors [23, 49646287] (by decide +kernel) (goodCons p23 g8_23 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_1289793143 : Good 9 1289793143 :=
  goodFactors [13, 153871037] (by decide +kernel) (goodCons p13 g8_13 (goodCons p153871037 g8_153871037 (goodNil 8)))

private theorem g9_1312854947 : Good 9 1312854947 :=
  goodFactors [7, 237020351] (by decide +kernel) (goodCons p7 g8_7 (goodCons p237020351 g8_237020351 (goodNil 8)))

private theorem g9_1375326031 : Good 9 1375326031 :=
  goodFactors [17, 119883893] (by decide +kernel) (goodCons p17 g8_17 (goodCons p119883893 g8_119883893 (goodNil 8)))

private theorem g9_1382077133 : Good 9 1382077133 :=
  goodFactors [7, 8753, 24547] (by decide +kernel) (goodCons p7 g8_7 (goodCons p8753 g8_8753 (goodCons p24547 g8_24547 (goodNil 8))))

private theorem g9_1417673311 : Good 9 1417673311 :=
  goodFactors [7, 7211, 41609] (by decide +kernel) (goodCons p7 g8_7 (goodCons p7211 g8_7211 (goodCons p41609 g8_41609 (goodNil 8))))

private theorem g9_1533828799 : Good 9 1533828799 :=
  goodFactors [7, 14929, 20347] (by decide +kernel) (goodCons p7 g8_7 (goodCons p14929 g8_14929 (goodCons p20347 g8_20347 (goodNil 8))))

private theorem g9_1566614807 : Good 9 1566614807 :=
  goodFactors [11, 177414967] (by decide +kernel) (goodCons p11 g8_11 (goodCons p177414967 g8_177414967 (goodNil 8)))

private theorem g9_1590632363 : Good 9 1590632363 :=
  goodFactors [29, 61894177] (by decide +kernel) (goodCons p29 g8_29 (goodCons p61894177 g8_61894177 (goodNil 8)))

private theorem g9_1630068787 : Good 9 1630068787 :=
  goodFactors [5, 342301607] (by decide +kernel) (goodCons p5 g8_5 (goodCons p342301607 g8_342301607 (goodNil 8)))

private theorem g9_1717822901 : Good 9 1717822901 :=
  goodFactors [5, 291345367] (by decide +kernel) (goodCons p5 g8_5 (goodCons p291345367 g8_291345367 (goodNil 8)))

private theorem g9_1734674783 : Good 9 1734674783 :=
  goodFactors [5, 1423, 295417] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1423 g8_1423 (goodCons p295417 g8_295417 (goodNil 8))))

private theorem g9_1770200863 : Good 9 1770200863 :=
  goodFactors [7, 298360861] (by decide +kernel) (goodCons p7 g8_7 (goodCons p298360861 g8_298360861 (goodNil 8)))

private theorem g9_1866695297 : Good 9 1866695297 :=
  goodFactors [7, 154897901] (by decide +kernel) (goodCons p7 g8_7 (goodCons p154897901 g8_154897901 (goodNil 8)))

private theorem g9_1903762559 : Good 9 1903762559 :=
  goodFactors [5, 426512347] (by decide +kernel) (goodCons p5 g8_5 (goodCons p426512347 g8_426512347 (goodNil 8)))

private theorem g9_1919837519 : Good 9 1919837519 :=
  goodFactors [41, 49646287] (by decide +kernel) (goodCons p41 g8_41 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_1947025667 : Good 9 1947025667 :=
  goodFactors [17, 94993831] (by decide +kernel) (goodCons p17 g8_17 (goodCons p94993831 g8_94993831 (goodNil 8)))

private theorem g9_1953286171 : Good 9 1953286171 :=
  goodFactors [5, 362513771] (by decide +kernel) (goodCons p5 g8_5 (goodCons p362513771 g8_362513771 (goodNil 8)))

private theorem g9_1962171089 : Good 9 1962171089 :=
  goodFactors [7, 9587, 17419] (by decide +kernel) (goodCons p7 g8_7 (goodCons p9587 g8_9587 (goodCons p17419 g8_17419 (goodNil 8))))

private theorem g9_1971874403 : Good 9 1971874403 :=
  goodFactors [5, 3529, 94291] (by decide +kernel) (goodCons p5 g8_5 (goodCons p3529 g8_3529 (goodCons p94291 g8_94291 (goodNil 8))))

private theorem g9_1991703227 : Good 9 1991703227 :=
  goodFactors [5, 371401867] (by decide +kernel) (goodCons p5 g8_5 (goodCons p371401867 g8_371401867 (goodNil 8)))

private theorem g9_1995509393 : Good 9 1995509393 :=
  goodFactors [7, 2087, 78919] (by decide +kernel) (goodCons p7 g8_7 (goodCons p2087 g8_2087 (goodCons p78919 g8_78919 (goodNil 8))))

private theorem g9_2051832019 : Good 9 2051832019 :=
  goodFactors [11, 154897901] (by decide +kernel) (goodCons p11 g8_11 (goodCons p154897901 g8_154897901 (goodNil 8)))

private theorem g9_2079080533 : Good 9 2079080533 :=
  goodFactors [7, 4153, 49057] (by decide +kernel) (goodCons p7 g8_7 (goodCons p4153 g8_4153 (goodCons p49057 g8_49057 (goodNil 8))))

private theorem g9_2151557329 : Good 9 2151557329 :=
  goodFactors [47, 49646287] (by decide +kernel) (goodCons p47 g8_47 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_2151582431 : Good 9 2151582431 :=
  goodFactors [7, 602345911] (by decide +kernel) (goodCons p7 g8_7 (goodCons p602345911 g8_602345911 (goodNil 8)))

private theorem g9_2152881217 : Good 9 2152881217 :=
  goodFactors [23, 94993831] (by decide +kernel) (goodCons p23 g8_23 (goodCons p94993831 g8_94993831 (goodNil 8)))

private theorem g9_2162519189 : Good 9 2162519189 :=
  goodFactors [17, 9587, 17419] (by decide +kernel) (goodCons p17 g8_17 (goodCons p9587 g8_9587 (goodCons p17419 g8_17419 (goodNil 8))))

private theorem g9_2173569689 : Good 9 2173569689 :=
  goodFactors [5, 10369, 49613] (by decide +kernel) (goodCons p5 g8_5 (goodCons p10369 g8_10369 (goodCons p49613 g8_49613 (goodNil 8))))

private theorem g9_2180897879 : Good 9 2180897879 :=
  goodFactors [19, 4027, 51361] (by decide +kernel) (goodCons p19 g8_19 (goodCons p4027 g8_4027 (goodCons p51361 g8_51361 (goodNil 8))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index10.leaf p = true) : Good 9 p := by
  have hmem : p ∈ A235146Index10.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index10.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g9_314207653
  · exact g9_356410519
  · have h := (Nat.dvd_prime hp).mp (show 4139 ∣ 407232071 from ⟨98389, rfl⟩)
    omega
  · exact g9_427860781
  · have h := (Nat.dvd_prime hp).mp (show 22501 ∣ 512505277 from ⟨22777, rfl⟩)
    omega
  · exact g9_613783409
  · have h := (Nat.dvd_prime hp).mp (show 1867 ∣ 629218207 from ⟨337021, rfl⟩)
    omega
  · exact g9_641837171
  · exact g9_658996553
  · have h := (Nat.dvd_prime hp).mp (show 4111 ∣ 685398253 from ⟨166723, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 12161 ∣ 766519991 from ⟨63031, rfl⟩)
    omega
  · exact g9_790199119
  · exact g9_801406841
  · have h := (Nat.dvd_prime hp).mp (show 14713 ∣ 810289049 from ⟨55073, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 8369 ∣ 810311687 from ⟨96823, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3533 ∣ 829714451 from ⟨234847, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4217 ∣ 902197631 from ⟨213943, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 9371 ∣ 922209481 from ⟨98411, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 20959 ∣ 961871387 from ⟨45893, rfl⟩)
    omega
  · exact g9_1083249581
  · have h := (Nat.dvd_prime hp).mp (show 2333 ∣ 1104537853 from ⟨473441, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 12269 ∣ 1123484599 from ⟨91571, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6869 ∣ 1124311051 from ⟨163679, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1193 ∣ 1135114447 from ⟨951479, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3881 ∣ 1140482303 from ⟨293863, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 28279 ∣ 1148890933 from ⟨40627, rfl⟩)
    omega
  · exact g9_1149397901
  · exact g9_1160682959
  · have h := (Nat.dvd_prime hp).mp (show 2357 ∣ 1175018711 from ⟨498523, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 19309 ∣ 1180339861 from ⟨61129, rfl⟩)
    omega
  · exact g9_1180354079
  · have h := (Nat.dvd_prime hp).mp (show 5897 ∣ 1186435121 from ⟨201193, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1831 ∣ 1191246769 from ⟨650599, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3181 ∣ 1202058547 from ⟨377887, rfl⟩)
    omega
  · exact g9_1231709053
  · exact g9_1269647593
  · exact g9_1284470801
  · exact g9_1289793143
  · exact g9_1312854947
  · have h := (Nat.dvd_prime hp).mp (show 16217 ∣ 1324750513 from ⟨81689, rfl⟩)
    omega
  · exact g9_1375326031
  · exact g9_1382077133
  · exact g9_1417673311
  · have h := (Nat.dvd_prime hp).mp (show 20549 ∣ 1474616789 from ⟨71761, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1583 ∣ 1508720891 from ⟨953077, rfl⟩)
    omega
  · exact g9_1533828799
  · exact g9_1566614807
  · exact g9_1590632363
  · have h := (Nat.dvd_prime hp).mp (show 4007 ∣ 1619224693 from ⟨404099, rfl⟩)
    omega
  · exact g9_1630068787
  · have h := (Nat.dvd_prime hp).mp (show 1439 ∣ 1653314587 from ⟨1148933, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 20389 ∣ 1677341863 from ⟨82267, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6781 ∣ 1686034621 from ⟨248641, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3851 ∣ 1706605309 from ⟨443159, rfl⟩)
    omega
  · exact g9_1717822901
  · exact g9_1734674783
  · exact g9_1770200863
  · have h := (Nat.dvd_prime hp).mp (show 17359 ∣ 1841946131 from ⟨106109, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2129 ∣ 1846632859 from ⟨867371, rfl⟩)
    omega
  · exact g9_1866695297
  · have h := (Nat.dvd_prime hp).mp (show 14033 ∣ 1868592181 from ⟨133157, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 24077 ∣ 1872781291 from ⟨77783, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 20117 ∣ 1898984449 from ⟨94397, rfl⟩)
    omega
  · exact g9_1903762559
  · exact g9_1919837519
  · have h := (Nat.dvd_prime hp).mp (show 4517 ∣ 1933425061 from ⟨428033, rfl⟩)
    omega
  · exact g9_1947025667
  · exact g9_1953286171
  · exact g9_1962171089
  · exact g9_1971874403
  · exact g9_1991703227
  · exact g9_1995509393
  · have h := (Nat.dvd_prime hp).mp (show 4621 ∣ 2013910357 from ⟨435817, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1049 ∣ 2022124781 from ⟨1927669, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1061 ∣ 2030926943 from ⟨1914163, rfl⟩)
    omega
  · exact g9_2051832019
  · have h := (Nat.dvd_prime hp).mp (show 4363 ∣ 2075448559 from ⟨475693, rfl⟩)
    omega
  · exact g9_2079080533
  · have h := (Nat.dvd_prime hp).mp (show 2789 ∣ 2126788207 from ⟨762563, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 8807 ∣ 2144689447 from ⟨243521, rfl⟩)
    omega
  · exact g9_2151557329
  · exact g9_2151582431
  · exact g9_2152881217
  · exact g9_2162519189
  · have h := (Nat.dvd_prime hp).mp (show 3583 ∣ 2172161503 from ⟨606241, rfl⟩)
    omega
  · exact g9_2173569689
  · exact g9_2180897879

end A235146Index10Leaves

namespace A235146Index10

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 8 19 1 0 ∧ edgeBlock 8 19 0 2 ∧ edgeBlock 7 139 0 0 ∧ edgeBlock 6 719 5 0 := by
  have b0 : edgeBlock 8 19 1 0 := by decide +kernel
  have b1 : edgeBlock 8 19 0 2 := by decide +kernel
  have b2 : edgeBlock 7 139 0 0 := by decide +kernel
  have b3 : edgeBlock 6 719 0 0 := by decide +kernel
  have b4 : edgeBlock 5 4793 1 0 := by decide +kernel
  have b5 : edgeBlock 5 4793 1 2 := by decide +kernel
  have b6 : edgeBlock 5 4793 2 0 := joinBlocks b4 b5
  have b7 : edgeBlock 5 4793 2 4 := by decide +kernel
  have b8 : edgeBlock 5 4793 3 0 := joinBlocks b6 b7
  have b9 : edgeBlock 5 4793 3 8 := by decide +kernel
  have b10 : edgeBlock 5 4793 4 0 := joinBlocks b8 b9
  have b11 : edgeBlock 5 4793 4 16 := by decide +kernel
  have b12 : edgeBlock 5 4793 5 0 := joinBlocks b10 b11
  have b13 : edgeBlock 5 4793 5 32 := by decide +kernel
  have b14 : edgeBlock 5 4793 6 0 := joinBlocks b12 b13
  have b15 : edgeBlock 5 4793 6 64 := by decide +kernel
  have b16 : edgeBlock 5 4793 7 0 := joinBlocks b14 b15
  have b17 : edgeBlock 5 4793 7 128 := by decide +kernel
  have b18 : edgeBlock 5 4793 8 0 := joinBlocks b16 b17
  have b19 : edgeBlock 5 4793 8 256 := by decide +kernel
  have b20 : edgeBlock 5 4793 9 0 := joinBlocks b18 b19
  have b21 : passed 6 4793 := fromEdges (by decide +kernel) b20
  have b22 : edgeBlock 6 719 0 1 := fromChild (p := 4793) (by decide +kernel) b21
  have b23 : edgeBlock 6 719 1 0 := joinBlocks b3 b22
  have b24 : edgeBlock 6 719 1 2 := by decide +kernel
  have b25 : edgeBlock 6 719 2 0 := joinBlocks b23 b24
  have b26 : edgeBlock 6 719 2 4 := by decide +kernel
  have b27 : edgeBlock 6 719 3 0 := joinBlocks b25 b26
  have b28 : edgeBlock 6 719 3 8 := by decide +kernel
  have b29 : edgeBlock 6 719 4 0 := joinBlocks b27 b28
  have b30 : edgeBlock 6 719 4 16 := by decide +kernel
  have b31 : edgeBlock 6 719 5 0 := joinBlocks b29 b30
  exact ⟨b0, b1, b2, b31⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 7 139 2 0 ∧ edgeBlock 7 139 1 4 ∧ edgeBlock 7 139 0 6 ∧ edgeBlock 6 2213 3 0 := by
  have b32 : edgeBlock 6 719 5 32 := by decide +kernel
  have b33 : edgeBlock 6 719 6 0 := joinBlocks grp0.2.2.2 b32
  have b34 : edgeBlock 6 719 6 64 := by decide +kernel
  have b35 : edgeBlock 6 719 7 0 := joinBlocks b33 b34
  have b36 : edgeBlock 6 719 7 128 := by decide +kernel
  have b37 : edgeBlock 6 719 8 0 := joinBlocks b35 b36
  have b38 : edgeBlock 6 719 8 256 := by decide +kernel
  have b39 : edgeBlock 6 719 9 0 := joinBlocks b37 b38
  have b40 : edgeBlock 6 719 9 512 := by decide +kernel
  have b41 : edgeBlock 6 719 10 0 := joinBlocks b39 b40
  have b42 : passed 7 719 := fromEdges (by decide +kernel) b41
  have b43 : edgeBlock 7 139 0 1 := fromChild (p := 719) (by decide +kernel) b42
  have b44 : edgeBlock 7 139 1 0 := joinBlocks grp0.2.2.1 b43
  have b45 : edgeBlock 7 139 0 2 := by decide +kernel
  have b46 : edgeBlock 6 1277 5 0 := by decide +kernel
  have b47 : edgeBlock 6 1277 5 32 := by decide +kernel
  have b48 : edgeBlock 6 1277 6 0 := joinBlocks b46 b47
  have b49 : edgeBlock 6 1277 6 64 := by decide +kernel
  have b50 : edgeBlock 6 1277 7 0 := joinBlocks b48 b49
  have b51 : edgeBlock 6 1277 7 128 := by decide +kernel
  have b52 : edgeBlock 6 1277 8 0 := joinBlocks b50 b51
  have b53 : edgeBlock 6 1277 8 256 := by decide +kernel
  have b54 : edgeBlock 6 1277 9 0 := joinBlocks b52 b53
  have b55 : passed 7 1277 := fromEdges (by decide +kernel) b54
  have b56 : edgeBlock 7 139 0 3 := fromChild (p := 1277) (by decide +kernel) b55
  have b57 : edgeBlock 7 139 1 2 := joinBlocks b45 b56
  have b58 : edgeBlock 7 139 2 0 := joinBlocks b44 b57
  have b59 : edgeBlock 7 139 1 4 := by decide +kernel
  have b60 : edgeBlock 7 139 0 6 := by decide +kernel
  have b61 : edgeBlock 6 2213 2 0 := by decide +kernel
  have b62 : edgeBlock 6 2213 2 4 := by decide +kernel
  have b63 : edgeBlock 6 2213 3 0 := joinBlocks b61 b62
  exact ⟨b58, b59, b60, b63⟩

set_option maxHeartbeats 0 in
private theorem grp2 : passed 8 139 := by
  have b64 : edgeBlock 6 2213 3 8 := by decide +kernel
  have b65 : edgeBlock 6 2213 4 0 := joinBlocks grp1.2.2.2 b64
  have b66 : edgeBlock 6 2213 4 16 := by decide +kernel
  have b67 : edgeBlock 6 2213 5 0 := joinBlocks b65 b66
  have b68 : edgeBlock 6 2213 5 32 := by decide +kernel
  have b69 : edgeBlock 6 2213 6 0 := joinBlocks b67 b68
  have b70 : edgeBlock 6 2213 6 64 := by decide +kernel
  have b71 : edgeBlock 6 2213 7 0 := joinBlocks b69 b70
  have b72 : edgeBlock 6 2213 7 128 := by decide +kernel
  have b73 : edgeBlock 6 2213 8 0 := joinBlocks b71 b72
  have b74 : passed 7 2213 := fromEdges (by decide +kernel) b73
  have b75 : edgeBlock 7 139 0 7 := fromChild (p := 2213) (by decide +kernel) b74
  have b76 : edgeBlock 7 139 1 6 := joinBlocks grp1.2.2.1 b75
  have b77 : edgeBlock 7 139 2 4 := joinBlocks grp1.2.1 b76
  have b78 : edgeBlock 7 139 3 0 := joinBlocks grp1.1 b77
  have b79 : edgeBlock 7 139 3 8 := by decide +kernel
  have b80 : edgeBlock 7 139 4 0 := joinBlocks b78 b79
  have b81 : edgeBlock 7 139 3 16 := by decide +kernel
  have b82 : edgeBlock 7 139 3 24 := by decide +kernel
  have b83 : edgeBlock 7 139 4 16 := joinBlocks b81 b82
  have b84 : edgeBlock 7 139 5 0 := joinBlocks b80 b83
  have b85 : edgeBlock 7 139 5 32 := by decide +kernel
  have b86 : edgeBlock 7 139 6 0 := joinBlocks b84 b85
  have b87 : edgeBlock 7 139 6 64 := by decide +kernel
  have b88 : edgeBlock 7 139 7 0 := joinBlocks b86 b87
  have b89 : edgeBlock 7 139 7 128 := by decide +kernel
  have b90 : edgeBlock 7 139 8 0 := joinBlocks b88 b89
  have b91 : edgeBlock 7 139 8 256 := by decide +kernel
  have b92 : edgeBlock 7 139 9 0 := joinBlocks b90 b91
  have b93 : edgeBlock 7 139 9 512 := by decide +kernel
  have b94 : edgeBlock 7 139 10 0 := joinBlocks b92 b93
  have b95 : passed 8 139 := fromEdges (by decide +kernel) b94
  exact b95

set_option maxHeartbeats 0 in
private theorem grp3 : edgeBlock 8 19 2 0 ∧ edgeBlock 7 239 8 0 := by
  have b96 : edgeBlock 8 19 0 3 := fromChild (p := 139) (by decide +kernel) grp2
  have b97 : edgeBlock 8 19 1 2 := joinBlocks grp0.2.1 b96
  have b98 : edgeBlock 8 19 2 0 := joinBlocks grp0.1 b97
  have b99 : edgeBlock 7 239 0 0 := by decide +kernel
  have b100 : edgeBlock 6 1163 4 0 := by decide +kernel
  have b101 : edgeBlock 6 1163 4 16 := by decide +kernel
  have b102 : edgeBlock 6 1163 5 0 := joinBlocks b100 b101
  have b103 : edgeBlock 6 1163 5 32 := by decide +kernel
  have b104 : edgeBlock 6 1163 6 0 := joinBlocks b102 b103
  have b105 : edgeBlock 6 1163 6 64 := by decide +kernel
  have b106 : edgeBlock 6 1163 7 0 := joinBlocks b104 b105
  have b107 : edgeBlock 6 1163 7 128 := by decide +kernel
  have b108 : edgeBlock 6 1163 8 0 := joinBlocks b106 b107
  have b109 : edgeBlock 6 1163 8 256 := by decide +kernel
  have b110 : edgeBlock 6 1163 9 0 := joinBlocks b108 b109
  have b111 : passed 7 1163 := fromEdges (by decide +kernel) b110
  have b112 : edgeBlock 7 239 0 1 := fromChild (p := 1163) (by decide +kernel) b111
  have b113 : edgeBlock 7 239 1 0 := joinBlocks b99 b112
  have b114 : edgeBlock 7 239 1 2 := by decide +kernel
  have b115 : edgeBlock 7 239 2 0 := joinBlocks b113 b114
  have b116 : edgeBlock 7 239 2 4 := by decide +kernel
  have b117 : edgeBlock 7 239 3 0 := joinBlocks b115 b116
  have b118 : edgeBlock 7 239 3 8 := by decide +kernel
  have b119 : edgeBlock 7 239 4 0 := joinBlocks b117 b118
  have b120 : edgeBlock 7 239 4 16 := by decide +kernel
  have b121 : edgeBlock 7 239 5 0 := joinBlocks b119 b120
  have b122 : edgeBlock 7 239 5 32 := by decide +kernel
  have b123 : edgeBlock 7 239 6 0 := joinBlocks b121 b122
  have b124 : edgeBlock 7 239 6 64 := by decide +kernel
  have b125 : edgeBlock 7 239 7 0 := joinBlocks b123 b124
  have b126 : edgeBlock 7 239 7 128 := by decide +kernel
  have b127 : edgeBlock 7 239 8 0 := joinBlocks b125 b126
  exact ⟨b98, b127⟩

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 8 19 1 4 ∧ edgeBlock 6 1231 6 0 ∧ edgeBlock 6 1231 6 64 := by
  have b128 : edgeBlock 7 239 8 256 := by decide +kernel
  have b129 : edgeBlock 7 239 9 0 := joinBlocks grp3.2 b128
  have b130 : edgeBlock 7 239 9 512 := by decide +kernel
  have b131 : edgeBlock 7 239 10 0 := joinBlocks b129 b130
  have b132 : passed 8 239 := fromEdges (by decide +kernel) b131
  have b133 : edgeBlock 8 19 0 4 := fromChild (p := 239) (by decide +kernel) b132
  have b134 : edgeBlock 8 19 0 5 := by decide +kernel
  have b135 : edgeBlock 8 19 1 4 := joinBlocks b133 b134
  have b136 : edgeBlock 5 6659 5 0 := by decide +kernel
  have b137 : edgeBlock 5 6659 5 32 := by decide +kernel
  have b138 : edgeBlock 5 6659 6 0 := joinBlocks b136 b137
  have b139 : edgeBlock 5 6659 6 64 := by decide +kernel
  have b140 : edgeBlock 5 6659 7 0 := joinBlocks b138 b139
  have b141 : edgeBlock 5 6659 7 128 := by decide +kernel
  have b142 : edgeBlock 5 6659 8 0 := joinBlocks b140 b141
  have b143 : edgeBlock 5 6659 8 256 := by decide +kernel
  have b144 : edgeBlock 5 6659 9 0 := joinBlocks b142 b143
  have b145 : passed 6 6659 := fromEdges (by decide +kernel) b144
  have b146 : edgeBlock 6 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b145
  have b147 : edgeBlock 6 1231 0 1 := by decide +kernel
  have b148 : edgeBlock 6 1231 1 0 := joinBlocks b146 b147
  have b149 : edgeBlock 6 1231 1 2 := by decide +kernel
  have b150 : edgeBlock 6 1231 2 0 := joinBlocks b148 b149
  have b151 : edgeBlock 6 1231 2 4 := by decide +kernel
  have b152 : edgeBlock 6 1231 3 0 := joinBlocks b150 b151
  have b153 : edgeBlock 6 1231 3 8 := by decide +kernel
  have b154 : edgeBlock 6 1231 4 0 := joinBlocks b152 b153
  have b155 : edgeBlock 6 1231 4 16 := by decide +kernel
  have b156 : edgeBlock 6 1231 5 0 := joinBlocks b154 b155
  have b157 : edgeBlock 6 1231 5 32 := by decide +kernel
  have b158 : edgeBlock 6 1231 6 0 := joinBlocks b156 b157
  have b159 : edgeBlock 6 1231 6 64 := by decide +kernel
  exact ⟨b135, b158, b159⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 8 19 3 0 ∧ edgeBlock 8 19 0 8 := by
  have b160 : edgeBlock 6 1231 7 0 := joinBlocks grp4.2.1 grp4.2.2
  have b161 : edgeBlock 6 1231 7 128 := by decide +kernel
  have b162 : edgeBlock 6 1231 8 0 := joinBlocks b160 b161
  have b163 : edgeBlock 6 1231 8 256 := by decide +kernel
  have b164 : edgeBlock 6 1231 9 0 := joinBlocks b162 b163
  have b165 : passed 7 1231 := fromEdges (by decide +kernel) b164
  have b166 : edgeBlock 7 389 0 0 := fromChild (p := 1231) (by decide +kernel) b165
  have b167 : edgeBlock 7 389 0 1 := by decide +kernel
  have b168 : edgeBlock 7 389 1 0 := joinBlocks b166 b167
  have b169 : edgeBlock 7 389 1 2 := by decide +kernel
  have b170 : edgeBlock 7 389 2 0 := joinBlocks b168 b169
  have b171 : edgeBlock 7 389 2 4 := by decide +kernel
  have b172 : edgeBlock 7 389 3 0 := joinBlocks b170 b171
  have b173 : edgeBlock 7 389 3 8 := by decide +kernel
  have b174 : edgeBlock 7 389 4 0 := joinBlocks b172 b173
  have b175 : edgeBlock 7 389 4 16 := by decide +kernel
  have b176 : edgeBlock 7 389 5 0 := joinBlocks b174 b175
  have b177 : edgeBlock 7 389 5 32 := by decide +kernel
  have b178 : edgeBlock 7 389 6 0 := joinBlocks b176 b177
  have b179 : edgeBlock 7 389 6 64 := by decide +kernel
  have b180 : edgeBlock 7 389 7 0 := joinBlocks b178 b179
  have b181 : edgeBlock 7 389 7 128 := by decide +kernel
  have b182 : edgeBlock 7 389 8 0 := joinBlocks b180 b181
  have b183 : edgeBlock 7 389 8 256 := by decide +kernel
  have b184 : edgeBlock 7 389 9 0 := joinBlocks b182 b183
  have b185 : passed 8 389 := fromEdges (by decide +kernel) b184
  have b186 : edgeBlock 8 19 0 6 := fromChild (p := 389) (by decide +kernel) b185
  have b187 : edgeBlock 8 19 0 7 := by decide +kernel
  have b188 : edgeBlock 8 19 1 6 := joinBlocks b186 b187
  have b189 : edgeBlock 8 19 2 4 := joinBlocks grp4.1 b188
  have b190 : edgeBlock 8 19 3 0 := joinBlocks grp3.1 b189
  have b191 : edgeBlock 8 19 0 8 := by decide +kernel
  exact ⟨b190, b191⟩

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 7 347 4 0 ∧ edgeBlock 7 347 4 16 := by
  have b192 : edgeBlock 7 347 0 0 := by decide +kernel
  have b193 : edgeBlock 6 3049 2 0 := by decide +kernel
  have b194 : edgeBlock 6 3049 2 4 := by decide +kernel
  have b195 : edgeBlock 6 3049 3 0 := joinBlocks b193 b194
  have b196 : edgeBlock 6 3049 3 8 := by decide +kernel
  have b197 : edgeBlock 6 3049 4 0 := joinBlocks b195 b196
  have b198 : edgeBlock 6 3049 4 16 := by decide +kernel
  have b199 : edgeBlock 6 3049 5 0 := joinBlocks b197 b198
  have b200 : edgeBlock 6 3049 5 32 := by decide +kernel
  have b201 : edgeBlock 6 3049 6 0 := joinBlocks b199 b200
  have b202 : edgeBlock 6 3049 6 64 := by decide +kernel
  have b203 : edgeBlock 6 3049 7 0 := joinBlocks b201 b202
  have b204 : edgeBlock 6 3049 7 128 := by decide +kernel
  have b205 : edgeBlock 6 3049 8 0 := joinBlocks b203 b204
  have b206 : passed 7 3049 := fromEdges (by decide +kernel) b205
  have b207 : edgeBlock 7 347 0 1 := fromChild (p := 3049) (by decide +kernel) b206
  have b208 : edgeBlock 7 347 1 0 := joinBlocks b192 b207
  have b209 : edgeBlock 7 347 0 2 := by decide +kernel
  have b210 : edgeBlock 6 2423 6 0 := by decide +kernel
  have b211 : edgeBlock 6 2423 6 64 := by decide +kernel
  have b212 : edgeBlock 6 2423 7 0 := joinBlocks b210 b211
  have b213 : edgeBlock 6 2423 7 128 := by decide +kernel
  have b214 : edgeBlock 6 2423 8 0 := joinBlocks b212 b213
  have b215 : passed 7 2423 := fromEdges (by decide +kernel) b214
  have b216 : edgeBlock 7 347 0 3 := fromChild (p := 2423) (by decide +kernel) b215
  have b217 : edgeBlock 7 347 1 2 := joinBlocks b209 b216
  have b218 : edgeBlock 7 347 2 0 := joinBlocks b208 b217
  have b219 : edgeBlock 7 347 2 4 := by decide +kernel
  have b220 : edgeBlock 7 347 3 0 := joinBlocks b218 b219
  have b221 : edgeBlock 7 347 3 8 := by decide +kernel
  have b222 : edgeBlock 7 347 4 0 := joinBlocks b220 b221
  have b223 : edgeBlock 7 347 4 16 := by decide +kernel
  exact ⟨b222, b223⟩

set_option maxHeartbeats 0 in
private theorem grp7 : passed 8 347 ∧ edgeBlock 8 19 2 8 ∧ edgeBlock 8 19 1 12 ∧ edgeBlock 8 19 0 14 ∧ passed 8 613 := by
  have b224 : edgeBlock 7 347 5 0 := joinBlocks grp6.1 grp6.2
  have b225 : edgeBlock 7 347 5 32 := by decide +kernel
  have b226 : edgeBlock 7 347 6 0 := joinBlocks b224 b225
  have b227 : edgeBlock 7 347 6 64 := by decide +kernel
  have b228 : edgeBlock 7 347 7 0 := joinBlocks b226 b227
  have b229 : edgeBlock 7 347 7 128 := by decide +kernel
  have b230 : edgeBlock 7 347 8 0 := joinBlocks b228 b229
  have b231 : edgeBlock 7 347 8 256 := by decide +kernel
  have b232 : edgeBlock 7 347 9 0 := joinBlocks b230 b231
  have b233 : passed 8 347 := fromEdges (by decide +kernel) b232
  have b234 : edgeBlock 8 19 0 9 := fromChild (p := 347) (by decide +kernel) b233
  have b235 : edgeBlock 8 19 1 8 := joinBlocks grp5.2 b234
  have b236 : edgeBlock 8 19 1 10 := by decide +kernel
  have b237 : edgeBlock 8 19 2 8 := joinBlocks b235 b236
  have b238 : edgeBlock 8 19 1 12 := by decide +kernel
  have b239 : edgeBlock 8 19 0 14 := by decide +kernel
  have b240 : edgeBlock 7 613 1 0 := by decide +kernel
  have b241 : edgeBlock 7 613 1 2 := by decide +kernel
  have b242 : edgeBlock 7 613 2 0 := joinBlocks b240 b241
  have b243 : edgeBlock 7 613 2 4 := by decide +kernel
  have b244 : edgeBlock 7 613 3 0 := joinBlocks b242 b243
  have b245 : edgeBlock 7 613 3 8 := by decide +kernel
  have b246 : edgeBlock 7 613 4 0 := joinBlocks b244 b245
  have b247 : edgeBlock 7 613 4 16 := by decide +kernel
  have b248 : edgeBlock 7 613 5 0 := joinBlocks b246 b247
  have b249 : edgeBlock 7 613 5 32 := by decide +kernel
  have b250 : edgeBlock 7 613 6 0 := joinBlocks b248 b249
  have b251 : edgeBlock 7 613 6 64 := by decide +kernel
  have b252 : edgeBlock 7 613 7 0 := joinBlocks b250 b251
  have b253 : edgeBlock 7 613 7 128 := by decide +kernel
  have b254 : edgeBlock 7 613 8 0 := joinBlocks b252 b253
  have b255 : passed 8 613 := fromEdges (by decide +kernel) b254
  exact ⟨b233, b237, b238, b239, b255⟩

set_option maxHeartbeats 0 in
private theorem grp8 : passed 8 563 ∧ edgeBlock 8 19 5 0 ∧ edgeBlock 8 19 4 32 ∧ edgeBlock 8 19 2 48 ∧ edgeBlock 8 19 2 52 := by
  have b256 : edgeBlock 8 19 0 15 := fromChild (p := 613) (by decide +kernel) grp7.2.2.2.2
  have b257 : edgeBlock 8 19 1 14 := joinBlocks grp7.2.2.2.1 b256
  have b258 : edgeBlock 8 19 2 12 := joinBlocks grp7.2.2.1 b257
  have b259 : edgeBlock 8 19 3 8 := joinBlocks grp7.2.1 b258
  have b260 : edgeBlock 8 19 4 0 := joinBlocks grp5.1 b259
  have b261 : edgeBlock 8 19 1 16 := by decide +kernel
  have b262 : edgeBlock 8 19 0 18 := by decide +kernel
  have b263 : edgeBlock 7 563 4 0 := by decide +kernel
  have b264 : edgeBlock 7 563 4 16 := by decide +kernel
  have b265 : edgeBlock 7 563 5 0 := joinBlocks b263 b264
  have b266 : edgeBlock 7 563 5 32 := by decide +kernel
  have b267 : edgeBlock 7 563 6 0 := joinBlocks b265 b266
  have b268 : edgeBlock 7 563 6 64 := by decide +kernel
  have b269 : edgeBlock 7 563 7 0 := joinBlocks b267 b268
  have b270 : edgeBlock 7 563 7 128 := by decide +kernel
  have b271 : edgeBlock 7 563 8 0 := joinBlocks b269 b270
  have b272 : passed 8 563 := fromEdges (by decide +kernel) b271
  have b273 : edgeBlock 8 19 0 19 := fromChild (p := 563) (by decide +kernel) b272
  have b274 : edgeBlock 8 19 1 18 := joinBlocks b262 b273
  have b275 : edgeBlock 8 19 2 16 := joinBlocks b261 b274
  have b276 : edgeBlock 8 19 2 20 := by decide +kernel
  have b277 : edgeBlock 8 19 3 16 := joinBlocks b275 b276
  have b278 : edgeBlock 8 19 3 24 := by decide +kernel
  have b279 : edgeBlock 8 19 4 16 := joinBlocks b277 b278
  have b280 : edgeBlock 8 19 5 0 := joinBlocks b260 b279
  have b281 : edgeBlock 8 19 3 32 := by decide +kernel
  have b282 : edgeBlock 8 19 3 40 := by decide +kernel
  have b283 : edgeBlock 8 19 4 32 := joinBlocks b281 b282
  have b284 : edgeBlock 8 19 1 48 := by decide +kernel
  have b285 : edgeBlock 8 19 1 50 := by decide +kernel
  have b286 : edgeBlock 8 19 2 48 := joinBlocks b284 b285
  have b287 : edgeBlock 8 19 2 52 := by decide +kernel
  exact ⟨b272, b280, b283, b286, b287⟩

set_option maxHeartbeats 0 in
private theorem grp9 : seedBlock 1 0 ∧ edgeBlock 6 769 2 0 ∧ edgeBlock 6 769 0 4 ∧ edgeBlock 6 769 0 5 := by
  have b288 : edgeBlock 8 19 3 48 := joinBlocks grp8.2.2.2.1 grp8.2.2.2.2
  have b289 : edgeBlock 8 19 3 56 := by decide +kernel
  have b290 : edgeBlock 8 19 4 48 := joinBlocks b288 b289
  have b291 : edgeBlock 8 19 5 32 := joinBlocks grp8.2.2.1 b290
  have b292 : edgeBlock 8 19 6 0 := joinBlocks grp8.2.1 b291
  have b293 : edgeBlock 8 19 5 64 := by decide +kernel
  have b294 : edgeBlock 8 19 5 96 := by decide +kernel
  have b295 : edgeBlock 8 19 6 64 := joinBlocks b293 b294
  have b296 : edgeBlock 8 19 7 0 := joinBlocks b292 b295
  have b297 : edgeBlock 8 19 6 128 := by decide +kernel
  have b298 : edgeBlock 8 19 6 192 := by decide +kernel
  have b299 : edgeBlock 8 19 7 128 := joinBlocks b297 b298
  have b300 : edgeBlock 8 19 8 0 := joinBlocks b296 b299
  have b301 : edgeBlock 8 19 8 256 := by decide +kernel
  have b302 : edgeBlock 8 19 9 0 := joinBlocks b300 b301
  have b303 : edgeBlock 8 19 9 512 := by decide +kernel
  have b304 : edgeBlock 8 19 10 0 := joinBlocks b302 b303
  have b305 : edgeBlock 8 19 9 1024 := by decide +kernel
  have b306 : edgeBlock 8 19 9 1536 := by decide +kernel
  have b307 : edgeBlock 8 19 10 1024 := joinBlocks b305 b306
  have b308 : edgeBlock 8 19 11 0 := joinBlocks b304 b307
  have b309 : passed 9 19 := fromEdges (by decide +kernel) b308
  have b310 : seedBlock 0 0 := seedFromChild b309
  have b311 : seedBlock 0 1 := by decide +kernel
  have b312 : seedBlock 1 0 := joinBlocks b310 b311
  have b313 : edgeBlock 6 769 2 0 := by decide +kernel
  have b314 : edgeBlock 5 11321 7 0 := by decide +kernel
  have b315 : edgeBlock 5 11321 7 128 := by decide +kernel
  have b316 : edgeBlock 5 11321 8 0 := joinBlocks b314 b315
  have b317 : passed 6 11321 := fromEdges (by decide +kernel) b316
  have b318 : edgeBlock 6 769 0 4 := fromChild (p := 11321) (by decide +kernel) b317
  have b319 : edgeBlock 6 769 0 5 := by decide +kernel
  exact ⟨b312, b313, b318, b319⟩

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 7 103 0 0 ∧ edgeBlock 6 557 1 0 ∧ edgeBlock 6 557 0 2 ∧ edgeBlock 4 36697 0 0 ∧ edgeBlock 4 36697 0 1 := by
  have b320 : edgeBlock 6 769 1 4 := joinBlocks grp9.2.2.1 grp9.2.2.2
  have b321 : edgeBlock 6 769 1 6 := by decide +kernel
  have b322 : edgeBlock 6 769 2 4 := joinBlocks b320 b321
  have b323 : edgeBlock 6 769 3 0 := joinBlocks grp9.2.1 b322
  have b324 : edgeBlock 6 769 3 8 := by decide +kernel
  have b325 : edgeBlock 6 769 4 0 := joinBlocks b323 b324
  have b326 : edgeBlock 6 769 4 16 := by decide +kernel
  have b327 : edgeBlock 6 769 5 0 := joinBlocks b325 b326
  have b328 : edgeBlock 6 769 5 32 := by decide +kernel
  have b329 : edgeBlock 6 769 6 0 := joinBlocks b327 b328
  have b330 : edgeBlock 6 769 6 64 := by decide +kernel
  have b331 : edgeBlock 6 769 7 0 := joinBlocks b329 b330
  have b332 : edgeBlock 6 769 7 128 := by decide +kernel
  have b333 : edgeBlock 6 769 8 0 := joinBlocks b331 b332
  have b334 : edgeBlock 6 769 8 256 := by decide +kernel
  have b335 : edgeBlock 6 769 9 0 := joinBlocks b333 b334
  have b336 : edgeBlock 6 769 9 512 := by decide +kernel
  have b337 : edgeBlock 6 769 10 0 := joinBlocks b335 b336
  have b338 : passed 7 769 := fromEdges (by decide +kernel) b337
  have b339 : edgeBlock 7 103 0 0 := fromChild (p := 769) (by decide +kernel) b338
  have b340 : edgeBlock 6 557 1 0 := by decide +kernel
  have b341 : edgeBlock 6 557 0 2 := by decide +kernel
  have b342 : edgeBlock 3 193741 5 0 := by decide +kernel
  have b343 : edgeBlock 3 193741 5 32 := by decide +kernel
  have b344 : edgeBlock 3 193741 6 0 := joinBlocks b342 b343
  have b345 : edgeBlock 3 193741 6 64 := by decide +kernel
  have b346 : edgeBlock 3 193741 7 0 := joinBlocks b344 b345
  have b347 : edgeBlock 3 193741 7 128 := by decide +kernel
  have b348 : edgeBlock 3 193741 8 0 := joinBlocks b346 b347
  have b349 : passed 4 193741 := fromEdges (by decide +kernel) b348
  have b350 : edgeBlock 4 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b349
  have b351 : edgeBlock 4 36697 0 1 := by decide +kernel
  exact ⟨b339, b340, b341, b350, b351⟩

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 5 7933 7 0 ∧ edgeBlock 5 7933 7 128 := by
  have b352 : edgeBlock 4 36697 1 0 := joinBlocks grp10.2.2.2.1 grp10.2.2.2.2
  have b353 : edgeBlock 4 36697 1 2 := by decide +kernel
  have b354 : edgeBlock 4 36697 2 0 := joinBlocks b352 b353
  have b355 : edgeBlock 4 36697 2 4 := by decide +kernel
  have b356 : edgeBlock 4 36697 3 0 := joinBlocks b354 b355
  have b357 : edgeBlock 4 36697 3 8 := by decide +kernel
  have b358 : edgeBlock 4 36697 4 0 := joinBlocks b356 b357
  have b359 : edgeBlock 4 36697 4 16 := by decide +kernel
  have b360 : edgeBlock 4 36697 5 0 := joinBlocks b358 b359
  have b361 : edgeBlock 4 36697 5 32 := by decide +kernel
  have b362 : edgeBlock 4 36697 6 0 := joinBlocks b360 b361
  have b363 : edgeBlock 4 36697 6 64 := by decide +kernel
  have b364 : edgeBlock 4 36697 7 0 := joinBlocks b362 b363
  have b365 : edgeBlock 4 36697 7 128 := by decide +kernel
  have b366 : edgeBlock 4 36697 8 0 := joinBlocks b364 b365
  have b367 : passed 5 36697 := fromEdges (by decide +kernel) b366
  have b368 : edgeBlock 5 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b367
  have b369 : edgeBlock 5 7933 0 1 := by decide +kernel
  have b370 : edgeBlock 5 7933 1 0 := joinBlocks b368 b369
  have b371 : edgeBlock 5 7933 1 2 := by decide +kernel
  have b372 : edgeBlock 5 7933 2 0 := joinBlocks b370 b371
  have b373 : edgeBlock 5 7933 2 4 := by decide +kernel
  have b374 : edgeBlock 5 7933 3 0 := joinBlocks b372 b373
  have b375 : edgeBlock 5 7933 3 8 := by decide +kernel
  have b376 : edgeBlock 5 7933 4 0 := joinBlocks b374 b375
  have b377 : edgeBlock 5 7933 4 16 := by decide +kernel
  have b378 : edgeBlock 5 7933 5 0 := joinBlocks b376 b377
  have b379 : edgeBlock 5 7933 5 32 := by decide +kernel
  have b380 : edgeBlock 5 7933 6 0 := joinBlocks b378 b379
  have b381 : edgeBlock 5 7933 6 64 := by decide +kernel
  have b382 : edgeBlock 5 7933 7 0 := joinBlocks b380 b381
  have b383 : edgeBlock 5 7933 7 128 := by decide +kernel
  exact ⟨b382, b383⟩

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 6 557 3 0 ∧ edgeBlock 6 557 3 8 := by
  have b384 : edgeBlock 5 7933 8 0 := joinBlocks grp11.1 grp11.2
  have b385 : edgeBlock 5 7933 8 256 := by decide +kernel
  have b386 : edgeBlock 5 7933 9 0 := joinBlocks b384 b385
  have b387 : passed 6 7933 := fromEdges (by decide +kernel) b386
  have b388 : edgeBlock 6 557 0 3 := fromChild (p := 7933) (by decide +kernel) b387
  have b389 : edgeBlock 6 557 1 2 := joinBlocks grp10.2.2.1 b388
  have b390 : edgeBlock 6 557 2 0 := joinBlocks grp10.2.1 b389
  have b391 : edgeBlock 5 4679 3 0 := by decide +kernel
  have b392 : edgeBlock 5 4679 3 8 := by decide +kernel
  have b393 : edgeBlock 5 4679 4 0 := joinBlocks b391 b392
  have b394 : edgeBlock 5 4679 4 16 := by decide +kernel
  have b395 : edgeBlock 5 4679 5 0 := joinBlocks b393 b394
  have b396 : edgeBlock 5 4679 5 32 := by decide +kernel
  have b397 : edgeBlock 5 4679 6 0 := joinBlocks b395 b396
  have b398 : edgeBlock 5 4679 6 64 := by decide +kernel
  have b399 : edgeBlock 5 4679 7 0 := joinBlocks b397 b398
  have b400 : edgeBlock 5 4679 7 128 := by decide +kernel
  have b401 : edgeBlock 5 4679 8 0 := joinBlocks b399 b400
  have b402 : edgeBlock 5 4679 8 256 := by decide +kernel
  have b403 : edgeBlock 5 4679 9 0 := joinBlocks b401 b402
  have b404 : passed 6 4679 := fromEdges (by decide +kernel) b403
  have b405 : edgeBlock 6 557 0 4 := fromChild (p := 4679) (by decide +kernel) b404
  have b406 : edgeBlock 6 557 0 5 := by decide +kernel
  have b407 : edgeBlock 6 557 1 4 := joinBlocks b405 b406
  have b408 : edgeBlock 6 557 1 6 := by decide +kernel
  have b409 : edgeBlock 6 557 2 4 := joinBlocks b407 b408
  have b410 : edgeBlock 6 557 3 0 := joinBlocks b390 b409
  have b411 : edgeBlock 6 557 2 8 := by decide +kernel
  have b412 : edgeBlock 6 557 1 12 := by decide +kernel
  have b413 : edgeBlock 6 557 1 14 := by decide +kernel
  have b414 : edgeBlock 6 557 2 12 := joinBlocks b412 b413
  have b415 : edgeBlock 6 557 3 8 := joinBlocks b411 b414
  exact ⟨b410, b415⟩

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 7 103 2 0 ∧ edgeBlock 7 103 1 4 ∧ edgeBlock 7 103 0 6 ∧ edgeBlock 6 1327 1 0 ∧ edgeBlock 6 1327 1 2 := by
  have b416 : edgeBlock 6 557 4 0 := joinBlocks grp12.1 grp12.2
  have b417 : edgeBlock 6 557 4 16 := by decide +kernel
  have b418 : edgeBlock 6 557 5 0 := joinBlocks b416 b417
  have b419 : edgeBlock 6 557 5 32 := by decide +kernel
  have b420 : edgeBlock 6 557 6 0 := joinBlocks b418 b419
  have b421 : edgeBlock 6 557 6 64 := by decide +kernel
  have b422 : edgeBlock 6 557 7 0 := joinBlocks b420 b421
  have b423 : edgeBlock 6 557 7 128 := by decide +kernel
  have b424 : edgeBlock 6 557 8 0 := joinBlocks b422 b423
  have b425 : edgeBlock 6 557 8 256 := by decide +kernel
  have b426 : edgeBlock 6 557 9 0 := joinBlocks b424 b425
  have b427 : edgeBlock 6 557 9 512 := by decide +kernel
  have b428 : edgeBlock 6 557 10 0 := joinBlocks b426 b427
  have b429 : passed 7 557 := fromEdges (by decide +kernel) b428
  have b430 : edgeBlock 7 103 0 1 := fromChild (p := 557) (by decide +kernel) b429
  have b431 : edgeBlock 7 103 1 0 := joinBlocks grp10.1 b430
  have b432 : edgeBlock 7 103 1 2 := by decide +kernel
  have b433 : edgeBlock 7 103 2 0 := joinBlocks b431 b432
  have b434 : edgeBlock 7 103 1 4 := by decide +kernel
  have b435 : edgeBlock 7 103 0 6 := by decide +kernel
  have b436 : edgeBlock 5 6899 6 0 := by decide +kernel
  have b437 : edgeBlock 5 6899 6 64 := by decide +kernel
  have b438 : edgeBlock 5 6899 7 0 := joinBlocks b436 b437
  have b439 : edgeBlock 5 6899 7 128 := by decide +kernel
  have b440 : edgeBlock 5 6899 8 0 := joinBlocks b438 b439
  have b441 : edgeBlock 5 6899 8 256 := by decide +kernel
  have b442 : edgeBlock 5 6899 9 0 := joinBlocks b440 b441
  have b443 : passed 6 6899 := fromEdges (by decide +kernel) b442
  have b444 : edgeBlock 6 1327 0 0 := fromChild (p := 6899) (by decide +kernel) b443
  have b445 : edgeBlock 6 1327 0 1 := by decide +kernel
  have b446 : edgeBlock 6 1327 1 0 := joinBlocks b444 b445
  have b447 : edgeBlock 6 1327 1 2 := by decide +kernel
  exact ⟨b433, b434, b435, b446, b447⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 7 103 4 0 ∧ edgeBlock 5 12959 7 0 ∧ edgeBlock 5 12959 7 128 := by
  have b448 : edgeBlock 6 1327 2 0 := joinBlocks grp13.2.2.2.1 grp13.2.2.2.2
  have b449 : edgeBlock 6 1327 2 4 := by decide +kernel
  have b450 : edgeBlock 6 1327 3 0 := joinBlocks b448 b449
  have b451 : edgeBlock 6 1327 3 8 := by decide +kernel
  have b452 : edgeBlock 6 1327 4 0 := joinBlocks b450 b451
  have b453 : edgeBlock 6 1327 4 16 := by decide +kernel
  have b454 : edgeBlock 6 1327 5 0 := joinBlocks b452 b453
  have b455 : edgeBlock 6 1327 5 32 := by decide +kernel
  have b456 : edgeBlock 6 1327 6 0 := joinBlocks b454 b455
  have b457 : edgeBlock 6 1327 6 64 := by decide +kernel
  have b458 : edgeBlock 6 1327 7 0 := joinBlocks b456 b457
  have b459 : edgeBlock 6 1327 7 128 := by decide +kernel
  have b460 : edgeBlock 6 1327 8 0 := joinBlocks b458 b459
  have b461 : edgeBlock 6 1327 8 256 := by decide +kernel
  have b462 : edgeBlock 6 1327 9 0 := joinBlocks b460 b461
  have b463 : passed 7 1327 := fromEdges (by decide +kernel) b462
  have b464 : edgeBlock 7 103 0 7 := fromChild (p := 1327) (by decide +kernel) b463
  have b465 : edgeBlock 7 103 1 6 := joinBlocks grp13.2.2.1 b464
  have b466 : edgeBlock 7 103 2 4 := joinBlocks grp13.2.1 b465
  have b467 : edgeBlock 7 103 3 0 := joinBlocks grp13.1 b466
  have b468 : edgeBlock 7 103 2 8 := by decide +kernel
  have b469 : edgeBlock 7 103 2 12 := by decide +kernel
  have b470 : edgeBlock 7 103 3 8 := joinBlocks b468 b469
  have b471 : edgeBlock 7 103 4 0 := joinBlocks b467 b470
  have b472 : edgeBlock 5 12959 4 0 := by decide +kernel
  have b473 : edgeBlock 5 12959 4 16 := by decide +kernel
  have b474 : edgeBlock 5 12959 5 0 := joinBlocks b472 b473
  have b475 : edgeBlock 5 12959 5 32 := by decide +kernel
  have b476 : edgeBlock 5 12959 6 0 := joinBlocks b474 b475
  have b477 : edgeBlock 5 12959 6 64 := by decide +kernel
  have b478 : edgeBlock 5 12959 7 0 := joinBlocks b476 b477
  have b479 : edgeBlock 5 12959 7 128 := by decide +kernel
  exact ⟨b471, b478, b479⟩

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 7 103 6 0 := by
  have b480 : edgeBlock 5 12959 8 0 := joinBlocks grp14.2.1 grp14.2.2
  have b481 : passed 6 12959 := fromEdges (by decide +kernel) b480
  have b482 : edgeBlock 6 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b481
  have b483 : edgeBlock 6 3191 0 1 := by decide +kernel
  have b484 : edgeBlock 6 3191 1 0 := joinBlocks b482 b483
  have b485 : edgeBlock 6 3191 1 2 := by decide +kernel
  have b486 : edgeBlock 6 3191 2 0 := joinBlocks b484 b485
  have b487 : edgeBlock 6 3191 2 4 := by decide +kernel
  have b488 : edgeBlock 6 3191 3 0 := joinBlocks b486 b487
  have b489 : edgeBlock 6 3191 3 8 := by decide +kernel
  have b490 : edgeBlock 6 3191 4 0 := joinBlocks b488 b489
  have b491 : edgeBlock 6 3191 4 16 := by decide +kernel
  have b492 : edgeBlock 6 3191 5 0 := joinBlocks b490 b491
  have b493 : edgeBlock 6 3191 5 32 := by decide +kernel
  have b494 : edgeBlock 6 3191 6 0 := joinBlocks b492 b493
  have b495 : edgeBlock 6 3191 6 64 := by decide +kernel
  have b496 : edgeBlock 6 3191 7 0 := joinBlocks b494 b495
  have b497 : edgeBlock 6 3191 7 128 := by decide +kernel
  have b498 : edgeBlock 6 3191 8 0 := joinBlocks b496 b497
  have b499 : passed 7 3191 := fromEdges (by decide +kernel) b498
  have b500 : edgeBlock 7 103 0 16 := fromChild (p := 3191) (by decide +kernel) b499
  have b501 : edgeBlock 7 103 0 17 := by decide +kernel
  have b502 : edgeBlock 7 103 1 16 := joinBlocks b500 b501
  have b503 : edgeBlock 7 103 1 18 := by decide +kernel
  have b504 : edgeBlock 7 103 2 16 := joinBlocks b502 b503
  have b505 : edgeBlock 7 103 2 20 := by decide +kernel
  have b506 : edgeBlock 7 103 3 16 := joinBlocks b504 b505
  have b507 : edgeBlock 7 103 3 24 := by decide +kernel
  have b508 : edgeBlock 7 103 4 16 := joinBlocks b506 b507
  have b509 : edgeBlock 7 103 5 0 := joinBlocks grp14.1 b508
  have b510 : edgeBlock 7 103 5 32 := by decide +kernel
  have b511 : edgeBlock 7 103 6 0 := joinBlocks b509 b510
  exact b511

set_option maxHeartbeats 0 in
private theorem grp16 : edgeBlock 8 23 1 0 ∧ edgeBlock 8 23 0 2 ∧ edgeBlock 7 191 0 0 := by
  have b512 : edgeBlock 7 103 6 64 := by decide +kernel
  have b513 : edgeBlock 7 103 7 0 := joinBlocks grp15 b512
  have b514 : edgeBlock 7 103 7 128 := by decide +kernel
  have b515 : edgeBlock 7 103 8 0 := joinBlocks b513 b514
  have b516 : edgeBlock 7 103 8 256 := by decide +kernel
  have b517 : edgeBlock 7 103 9 0 := joinBlocks b515 b516
  have b518 : edgeBlock 7 103 9 512 := by decide +kernel
  have b519 : edgeBlock 7 103 10 0 := joinBlocks b517 b518
  have b520 : edgeBlock 7 103 10 1024 := by decide +kernel
  have b521 : edgeBlock 7 103 11 0 := joinBlocks b519 b520
  have b522 : passed 8 103 := fromEdges (by decide +kernel) b521
  have b523 : edgeBlock 8 23 0 0 := fromChild (p := 103) (by decide +kernel) b522
  have b524 : edgeBlock 8 23 0 1 := by decide +kernel
  have b525 : edgeBlock 8 23 1 0 := joinBlocks b523 b524
  have b526 : edgeBlock 8 23 0 2 := by decide +kernel
  have b527 : edgeBlock 6 887 3 0 := by decide +kernel
  have b528 : edgeBlock 6 887 3 8 := by decide +kernel
  have b529 : edgeBlock 6 887 4 0 := joinBlocks b527 b528
  have b530 : edgeBlock 6 887 4 16 := by decide +kernel
  have b531 : edgeBlock 6 887 5 0 := joinBlocks b529 b530
  have b532 : edgeBlock 6 887 5 32 := by decide +kernel
  have b533 : edgeBlock 6 887 6 0 := joinBlocks b531 b532
  have b534 : edgeBlock 6 887 6 64 := by decide +kernel
  have b535 : edgeBlock 6 887 7 0 := joinBlocks b533 b534
  have b536 : edgeBlock 6 887 7 128 := by decide +kernel
  have b537 : edgeBlock 6 887 8 0 := joinBlocks b535 b536
  have b538 : edgeBlock 6 887 8 256 := by decide +kernel
  have b539 : edgeBlock 6 887 9 0 := joinBlocks b537 b538
  have b540 : edgeBlock 6 887 9 512 := by decide +kernel
  have b541 : edgeBlock 6 887 10 0 := joinBlocks b539 b540
  have b542 : passed 7 887 := fromEdges (by decide +kernel) b541
  have b543 : edgeBlock 7 191 0 0 := fromChild (p := 887) (by decide +kernel) b542
  exact ⟨b525, b526, b543⟩

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 7 191 10 0 := by
  have b544 : edgeBlock 7 191 0 1 := by decide +kernel
  have b545 : edgeBlock 7 191 1 0 := joinBlocks grp16.2.2 b544
  have b546 : edgeBlock 7 191 1 2 := by decide +kernel
  have b547 : edgeBlock 7 191 2 0 := joinBlocks b545 b546
  have b548 : edgeBlock 7 191 2 4 := by decide +kernel
  have b549 : edgeBlock 7 191 3 0 := joinBlocks b547 b548
  have b550 : edgeBlock 7 191 2 8 := by decide +kernel
  have b551 : edgeBlock 7 191 0 12 := by decide +kernel
  have b552 : edgeBlock 6 4253 5 0 := by decide +kernel
  have b553 : edgeBlock 6 4253 5 32 := by decide +kernel
  have b554 : edgeBlock 6 4253 6 0 := joinBlocks b552 b553
  have b555 : edgeBlock 6 4253 6 64 := by decide +kernel
  have b556 : edgeBlock 6 4253 7 0 := joinBlocks b554 b555
  have b557 : passed 7 4253 := fromEdges (by decide +kernel) b556
  have b558 : edgeBlock 7 191 0 13 := fromChild (p := 4253) (by decide +kernel) b557
  have b559 : edgeBlock 7 191 1 12 := joinBlocks b551 b558
  have b560 : edgeBlock 7 191 1 14 := by decide +kernel
  have b561 : edgeBlock 7 191 2 12 := joinBlocks b559 b560
  have b562 : edgeBlock 7 191 3 8 := joinBlocks b550 b561
  have b563 : edgeBlock 7 191 4 0 := joinBlocks b549 b562
  have b564 : edgeBlock 7 191 4 16 := by decide +kernel
  have b565 : edgeBlock 7 191 5 0 := joinBlocks b563 b564
  have b566 : edgeBlock 7 191 5 32 := by decide +kernel
  have b567 : edgeBlock 7 191 6 0 := joinBlocks b565 b566
  have b568 : edgeBlock 7 191 6 64 := by decide +kernel
  have b569 : edgeBlock 7 191 7 0 := joinBlocks b567 b568
  have b570 : edgeBlock 7 191 7 128 := by decide +kernel
  have b571 : edgeBlock 7 191 8 0 := joinBlocks b569 b570
  have b572 : edgeBlock 7 191 8 256 := by decide +kernel
  have b573 : edgeBlock 7 191 9 0 := joinBlocks b571 b572
  have b574 : edgeBlock 7 191 9 512 := by decide +kernel
  have b575 : edgeBlock 7 191 10 0 := joinBlocks b573 b574
  exact b575

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 8 23 3 0 ∧ edgeBlock 8 23 2 8 ∧ edgeBlock 8 23 1 12 ∧ edgeBlock 8 23 0 14 ∧ edgeBlock 7 659 4 0 := by
  have b576 : passed 8 191 := fromEdges (by decide +kernel) grp17
  have b577 : edgeBlock 8 23 0 3 := fromChild (p := 191) (by decide +kernel) b576
  have b578 : edgeBlock 8 23 1 2 := joinBlocks grp16.2.1 b577
  have b579 : edgeBlock 8 23 2 0 := joinBlocks grp16.1 b578
  have b580 : edgeBlock 8 23 1 4 := by decide +kernel
  have b581 : edgeBlock 8 23 0 6 := by decide +kernel
  have b582 : edgeBlock 8 23 0 7 := fromChild (p := 347) (by decide +kernel) grp7.1
  have b583 : edgeBlock 8 23 1 6 := joinBlocks b581 b582
  have b584 : edgeBlock 8 23 2 4 := joinBlocks b580 b583
  have b585 : edgeBlock 8 23 3 0 := joinBlocks b579 b584
  have b586 : edgeBlock 8 23 2 8 := by decide +kernel
  have b587 : edgeBlock 8 23 1 12 := by decide +kernel
  have b588 : edgeBlock 8 23 0 14 := by decide +kernel
  have b589 : edgeBlock 6 4019 4 0 := by decide +kernel
  have b590 : edgeBlock 6 4019 4 16 := by decide +kernel
  have b591 : edgeBlock 6 4019 5 0 := joinBlocks b589 b590
  have b592 : edgeBlock 6 4019 5 32 := by decide +kernel
  have b593 : edgeBlock 6 4019 6 0 := joinBlocks b591 b592
  have b594 : edgeBlock 6 4019 6 64 := by decide +kernel
  have b595 : edgeBlock 6 4019 7 0 := joinBlocks b593 b594
  have b596 : edgeBlock 6 4019 7 128 := by decide +kernel
  have b597 : edgeBlock 6 4019 8 0 := joinBlocks b595 b596
  have b598 : passed 7 4019 := fromEdges (by decide +kernel) b597
  have b599 : edgeBlock 7 659 0 0 := fromChild (p := 4019) (by decide +kernel) b598
  have b600 : edgeBlock 7 659 0 1 := by decide +kernel
  have b601 : edgeBlock 7 659 1 0 := joinBlocks b599 b600
  have b602 : edgeBlock 7 659 1 2 := by decide +kernel
  have b603 : edgeBlock 7 659 2 0 := joinBlocks b601 b602
  have b604 : edgeBlock 7 659 2 4 := by decide +kernel
  have b605 : edgeBlock 7 659 3 0 := joinBlocks b603 b604
  have b606 : edgeBlock 7 659 3 8 := by decide +kernel
  have b607 : edgeBlock 7 659 4 0 := joinBlocks b605 b606
  exact ⟨b585, b586, b587, b588, b607⟩

set_option maxHeartbeats 0 in
private theorem grp19 : edgeBlock 8 23 5 0 ∧ edgeBlock 8 23 4 32 ∧ edgeBlock 8 23 4 48 := by
  have b608 : edgeBlock 7 659 4 16 := by decide +kernel
  have b609 : edgeBlock 7 659 5 0 := joinBlocks grp18.2.2.2.2 b608
  have b610 : edgeBlock 7 659 5 32 := by decide +kernel
  have b611 : edgeBlock 7 659 6 0 := joinBlocks b609 b610
  have b612 : edgeBlock 7 659 6 64 := by decide +kernel
  have b613 : edgeBlock 7 659 7 0 := joinBlocks b611 b612
  have b614 : edgeBlock 7 659 7 128 := by decide +kernel
  have b615 : edgeBlock 7 659 8 0 := joinBlocks b613 b614
  have b616 : passed 8 659 := fromEdges (by decide +kernel) b615
  have b617 : edgeBlock 8 23 0 15 := fromChild (p := 659) (by decide +kernel) b616
  have b618 : edgeBlock 8 23 1 14 := joinBlocks grp18.2.2.2.1 b617
  have b619 : edgeBlock 8 23 2 12 := joinBlocks grp18.2.2.1 b618
  have b620 : edgeBlock 8 23 3 8 := joinBlocks grp18.2.1 b619
  have b621 : edgeBlock 8 23 4 0 := joinBlocks grp18.1 b620
  have b622 : edgeBlock 8 23 1 16 := by decide +kernel
  have b623 : edgeBlock 8 23 0 18 := by decide +kernel
  have b624 : edgeBlock 8 23 0 19 := by decide +kernel
  have b625 : edgeBlock 8 23 1 18 := joinBlocks b623 b624
  have b626 : edgeBlock 8 23 2 16 := joinBlocks b622 b625
  have b627 : edgeBlock 8 23 2 20 := by decide +kernel
  have b628 : edgeBlock 8 23 3 16 := joinBlocks b626 b627
  have b629 : edgeBlock 8 23 3 24 := by decide +kernel
  have b630 : edgeBlock 8 23 4 16 := joinBlocks b628 b629
  have b631 : edgeBlock 8 23 5 0 := joinBlocks b621 b630
  have b632 : edgeBlock 8 23 2 32 := by decide +kernel
  have b633 : edgeBlock 8 23 1 36 := by decide +kernel
  have b634 : edgeBlock 8 23 1 38 := by decide +kernel
  have b635 : edgeBlock 8 23 2 36 := joinBlocks b633 b634
  have b636 : edgeBlock 8 23 3 32 := joinBlocks b632 b635
  have b637 : edgeBlock 8 23 3 40 := by decide +kernel
  have b638 : edgeBlock 8 23 4 32 := joinBlocks b636 b637
  have b639 : edgeBlock 8 23 4 48 := by decide +kernel
  exact ⟨b631, b638, b639⟩

set_option maxHeartbeats 0 in
private theorem grp20 : seedBlock 2 0 ∧ seedBlock 0 4 ∧ edgeBlock 7 137 2 0 ∧ edgeBlock 7 137 2 4 := by
  have b640 : edgeBlock 8 23 5 32 := joinBlocks grp19.2.1 grp19.2.2
  have b641 : edgeBlock 8 23 6 0 := joinBlocks grp19.1 b640
  have b642 : edgeBlock 8 23 5 64 := by decide +kernel
  have b643 : edgeBlock 8 23 5 96 := by decide +kernel
  have b644 : edgeBlock 8 23 6 64 := joinBlocks b642 b643
  have b645 : edgeBlock 8 23 7 0 := joinBlocks b641 b644
  have b646 : edgeBlock 8 23 7 128 := by decide +kernel
  have b647 : edgeBlock 8 23 8 0 := joinBlocks b645 b646
  have b648 : edgeBlock 8 23 8 256 := by decide +kernel
  have b649 : edgeBlock 8 23 9 0 := joinBlocks b647 b648
  have b650 : edgeBlock 8 23 9 512 := by decide +kernel
  have b651 : edgeBlock 8 23 10 0 := joinBlocks b649 b650
  have b652 : edgeBlock 8 23 10 1024 := by decide +kernel
  have b653 : edgeBlock 8 23 11 0 := joinBlocks b651 b652
  have b654 : passed 9 23 := fromEdges (by decide +kernel) b653
  have b655 : seedBlock 0 2 := seedFromChild b654
  have b656 : seedBlock 0 3 := by decide +kernel
  have b657 : seedBlock 1 2 := joinBlocks b655 b656
  have b658 : seedBlock 2 0 := joinBlocks grp9.1 b657
  have b659 : seedBlock 0 4 := by decide +kernel
  have b660 : edgeBlock 7 137 1 0 := by decide +kernel
  have b661 : edgeBlock 7 137 0 2 := by decide +kernel
  have b662 : edgeBlock 6 1597 7 0 := by decide +kernel
  have b663 : edgeBlock 6 1597 7 128 := by decide +kernel
  have b664 : edgeBlock 6 1597 8 0 := joinBlocks b662 b663
  have b665 : edgeBlock 6 1597 8 256 := by decide +kernel
  have b666 : edgeBlock 6 1597 9 0 := joinBlocks b664 b665
  have b667 : passed 7 1597 := fromEdges (by decide +kernel) b666
  have b668 : edgeBlock 7 137 0 3 := fromChild (p := 1597) (by decide +kernel) b667
  have b669 : edgeBlock 7 137 1 2 := joinBlocks b661 b668
  have b670 : edgeBlock 7 137 2 0 := joinBlocks b660 b669
  have b671 : edgeBlock 7 137 2 4 := by decide +kernel
  exact ⟨b658, b659, b670, b671⟩

set_option maxHeartbeats 0 in
private theorem grp21 : edgeBlock 8 29 0 0 ∧ edgeBlock 7 211 3 0 := by
  have b672 : edgeBlock 7 137 3 0 := joinBlocks grp20.2.2.1 grp20.2.2.2
  have b673 : edgeBlock 7 137 2 8 := by decide +kernel
  have b674 : edgeBlock 7 137 0 12 := by decide +kernel
  have b675 : edgeBlock 7 137 0 13 := by decide +kernel
  have b676 : edgeBlock 7 137 1 12 := joinBlocks b674 b675
  have b677 : edgeBlock 7 137 1 14 := by decide +kernel
  have b678 : edgeBlock 7 137 2 12 := joinBlocks b676 b677
  have b679 : edgeBlock 7 137 3 8 := joinBlocks b673 b678
  have b680 : edgeBlock 7 137 4 0 := joinBlocks b672 b679
  have b681 : edgeBlock 7 137 2 16 := by decide +kernel
  have b682 : edgeBlock 7 137 2 20 := by decide +kernel
  have b683 : edgeBlock 7 137 3 16 := joinBlocks b681 b682
  have b684 : edgeBlock 7 137 3 24 := by decide +kernel
  have b685 : edgeBlock 7 137 4 16 := joinBlocks b683 b684
  have b686 : edgeBlock 7 137 5 0 := joinBlocks b680 b685
  have b687 : edgeBlock 7 137 5 32 := by decide +kernel
  have b688 : edgeBlock 7 137 6 0 := joinBlocks b686 b687
  have b689 : edgeBlock 7 137 6 64 := by decide +kernel
  have b690 : edgeBlock 7 137 7 0 := joinBlocks b688 b689
  have b691 : edgeBlock 7 137 7 128 := by decide +kernel
  have b692 : edgeBlock 7 137 8 0 := joinBlocks b690 b691
  have b693 : edgeBlock 7 137 8 256 := by decide +kernel
  have b694 : edgeBlock 7 137 9 0 := joinBlocks b692 b693
  have b695 : edgeBlock 7 137 9 512 := by decide +kernel
  have b696 : edgeBlock 7 137 10 0 := joinBlocks b694 b695
  have b697 : passed 8 137 := fromEdges (by decide +kernel) b696
  have b698 : edgeBlock 8 29 0 0 := fromChild (p := 137) (by decide +kernel) b697
  have b699 : edgeBlock 7 211 2 0 := by decide +kernel
  have b700 : edgeBlock 7 211 1 4 := by decide +kernel
  have b701 : edgeBlock 7 211 1 6 := by decide +kernel
  have b702 : edgeBlock 7 211 2 4 := joinBlocks b700 b701
  have b703 : edgeBlock 7 211 3 0 := joinBlocks b699 b702
  exact ⟨b698, b703⟩

set_option maxHeartbeats 0 in
private theorem grp22 : edgeBlock 8 29 2 0 ∧ edgeBlock 7 317 1 0 := by
  have b704 : edgeBlock 7 211 2 8 := by decide +kernel
  have b705 : edgeBlock 7 211 2 12 := by decide +kernel
  have b706 : edgeBlock 7 211 3 8 := joinBlocks b704 b705
  have b707 : edgeBlock 7 211 4 0 := joinBlocks grp21.2 b706
  have b708 : edgeBlock 7 211 4 16 := by decide +kernel
  have b709 : edgeBlock 7 211 5 0 := joinBlocks b707 b708
  have b710 : edgeBlock 7 211 5 32 := by decide +kernel
  have b711 : edgeBlock 7 211 6 0 := joinBlocks b709 b710
  have b712 : edgeBlock 7 211 6 64 := by decide +kernel
  have b713 : edgeBlock 7 211 7 0 := joinBlocks b711 b712
  have b714 : edgeBlock 7 211 7 128 := by decide +kernel
  have b715 : edgeBlock 7 211 8 0 := joinBlocks b713 b714
  have b716 : edgeBlock 7 211 8 256 := by decide +kernel
  have b717 : edgeBlock 7 211 9 0 := joinBlocks b715 b716
  have b718 : edgeBlock 7 211 9 512 := by decide +kernel
  have b719 : edgeBlock 7 211 10 0 := joinBlocks b717 b718
  have b720 : passed 8 211 := fromEdges (by decide +kernel) b719
  have b721 : edgeBlock 8 29 0 1 := fromChild (p := 211) (by decide +kernel) b720
  have b722 : edgeBlock 8 29 1 0 := joinBlocks grp21.1 b721
  have b723 : edgeBlock 8 29 1 2 := by decide +kernel
  have b724 : edgeBlock 8 29 2 0 := joinBlocks b722 b723
  have b725 : edgeBlock 6 1123 6 0 := by decide +kernel
  have b726 : edgeBlock 6 1123 6 64 := by decide +kernel
  have b727 : edgeBlock 6 1123 7 0 := joinBlocks b725 b726
  have b728 : edgeBlock 6 1123 7 128 := by decide +kernel
  have b729 : edgeBlock 6 1123 8 0 := joinBlocks b727 b728
  have b730 : edgeBlock 6 1123 8 256 := by decide +kernel
  have b731 : edgeBlock 6 1123 9 0 := joinBlocks b729 b730
  have b732 : passed 7 1123 := fromEdges (by decide +kernel) b731
  have b733 : edgeBlock 7 317 0 0 := fromChild (p := 1123) (by decide +kernel) b732
  have b734 : edgeBlock 7 317 0 1 := by decide +kernel
  have b735 : edgeBlock 7 317 1 0 := joinBlocks b733 b734
  exact ⟨b724, b735⟩

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 8 29 1 4 ∧ passed 8 367 := by
  have b736 : edgeBlock 7 317 1 2 := by decide +kernel
  have b737 : edgeBlock 7 317 2 0 := joinBlocks grp22.2 b736
  have b738 : edgeBlock 7 317 2 4 := by decide +kernel
  have b739 : edgeBlock 7 317 3 0 := joinBlocks b737 b738
  have b740 : edgeBlock 7 317 3 8 := by decide +kernel
  have b741 : edgeBlock 7 317 4 0 := joinBlocks b739 b740
  have b742 : edgeBlock 7 317 4 16 := by decide +kernel
  have b743 : edgeBlock 7 317 5 0 := joinBlocks b741 b742
  have b744 : edgeBlock 7 317 5 32 := by decide +kernel
  have b745 : edgeBlock 7 317 6 0 := joinBlocks b743 b744
  have b746 : edgeBlock 7 317 6 64 := by decide +kernel
  have b747 : edgeBlock 7 317 7 0 := joinBlocks b745 b746
  have b748 : edgeBlock 7 317 7 128 := by decide +kernel
  have b749 : edgeBlock 7 317 8 0 := joinBlocks b747 b748
  have b750 : edgeBlock 7 317 8 256 := by decide +kernel
  have b751 : edgeBlock 7 317 9 0 := joinBlocks b749 b750
  have b752 : passed 8 317 := fromEdges (by decide +kernel) b751
  have b753 : edgeBlock 8 29 0 4 := fromChild (p := 317) (by decide +kernel) b752
  have b754 : edgeBlock 8 29 0 5 := by decide +kernel
  have b755 : edgeBlock 8 29 1 4 := joinBlocks b753 b754
  have b756 : edgeBlock 7 367 4 0 := by decide +kernel
  have b757 : edgeBlock 7 367 4 16 := by decide +kernel
  have b758 : edgeBlock 7 367 5 0 := joinBlocks b756 b757
  have b759 : edgeBlock 7 367 5 32 := by decide +kernel
  have b760 : edgeBlock 7 367 6 0 := joinBlocks b758 b759
  have b761 : edgeBlock 7 367 6 64 := by decide +kernel
  have b762 : edgeBlock 7 367 7 0 := joinBlocks b760 b761
  have b763 : edgeBlock 7 367 7 128 := by decide +kernel
  have b764 : edgeBlock 7 367 8 0 := joinBlocks b762 b763
  have b765 : edgeBlock 7 367 8 256 := by decide +kernel
  have b766 : edgeBlock 7 367 9 0 := joinBlocks b764 b765
  have b767 : passed 8 367 := fromEdges (by decide +kernel) b766
  exact ⟨b755, b767⟩

set_option maxHeartbeats 0 in
private theorem grp24 : edgeBlock 8 29 6 0 ∧ edgeBlock 8 29 6 64 := by
  have b768 : edgeBlock 8 29 0 6 := fromChild (p := 367) (by decide +kernel) grp23.2
  have b769 : edgeBlock 8 29 0 7 := by decide +kernel
  have b770 : edgeBlock 8 29 1 6 := joinBlocks b768 b769
  have b771 : edgeBlock 8 29 2 4 := joinBlocks grp23.1 b770
  have b772 : edgeBlock 8 29 3 0 := joinBlocks grp22.1 b771
  have b773 : edgeBlock 8 29 2 8 := by decide +kernel
  have b774 : edgeBlock 7 587 5 0 := by decide +kernel
  have b775 : edgeBlock 7 587 5 32 := by decide +kernel
  have b776 : edgeBlock 7 587 6 0 := joinBlocks b774 b775
  have b777 : edgeBlock 7 587 6 64 := by decide +kernel
  have b778 : edgeBlock 7 587 7 0 := joinBlocks b776 b777
  have b779 : edgeBlock 7 587 7 128 := by decide +kernel
  have b780 : edgeBlock 7 587 8 0 := joinBlocks b778 b779
  have b781 : passed 8 587 := fromEdges (by decide +kernel) b780
  have b782 : edgeBlock 8 29 0 12 := fromChild (p := 587) (by decide +kernel) b781
  have b783 : edgeBlock 8 29 0 13 := by decide +kernel
  have b784 : edgeBlock 8 29 1 12 := joinBlocks b782 b783
  have b785 : edgeBlock 8 29 1 14 := by decide +kernel
  have b786 : edgeBlock 8 29 2 12 := joinBlocks b784 b785
  have b787 : edgeBlock 8 29 3 8 := joinBlocks b773 b786
  have b788 : edgeBlock 8 29 4 0 := joinBlocks b772 b787
  have b789 : edgeBlock 8 29 2 16 := by decide +kernel
  have b790 : edgeBlock 8 29 2 20 := by decide +kernel
  have b791 : edgeBlock 8 29 3 16 := joinBlocks b789 b790
  have b792 : edgeBlock 8 29 3 24 := by decide +kernel
  have b793 : edgeBlock 8 29 4 16 := joinBlocks b791 b792
  have b794 : edgeBlock 8 29 5 0 := joinBlocks b788 b793
  have b795 : edgeBlock 8 29 4 32 := by decide +kernel
  have b796 : edgeBlock 8 29 4 48 := by decide +kernel
  have b797 : edgeBlock 8 29 5 32 := joinBlocks b795 b796
  have b798 : edgeBlock 8 29 6 0 := joinBlocks b794 b797
  have b799 : edgeBlock 8 29 6 64 := by decide +kernel
  exact ⟨b798, b799⟩

set_option maxHeartbeats 0 in
private theorem grp25 : seedBlock 3 0 ∧ seedBlock 0 8 := by
  have b800 : edgeBlock 8 29 7 0 := joinBlocks grp24.1 grp24.2
  have b801 : edgeBlock 8 29 7 128 := by decide +kernel
  have b802 : edgeBlock 8 29 8 0 := joinBlocks b800 b801
  have b803 : edgeBlock 8 29 8 256 := by decide +kernel
  have b804 : edgeBlock 8 29 9 0 := joinBlocks b802 b803
  have b805 : edgeBlock 8 29 9 512 := by decide +kernel
  have b806 : edgeBlock 8 29 10 0 := joinBlocks b804 b805
  have b807 : edgeBlock 8 29 10 1024 := by decide +kernel
  have b808 : edgeBlock 8 29 11 0 := joinBlocks b806 b807
  have b809 : passed 9 29 := fromEdges (by decide +kernel) b808
  have b810 : seedBlock 0 5 := seedFromChild b809
  have b811 : seedBlock 1 4 := joinBlocks grp20.2.1 b810
  have b812 : edgeBlock 8 31 5 0 := by decide +kernel
  have b813 : edgeBlock 8 31 5 32 := by decide +kernel
  have b814 : edgeBlock 8 31 6 0 := joinBlocks b812 b813
  have b815 : edgeBlock 8 31 6 64 := by decide +kernel
  have b816 : edgeBlock 8 31 7 0 := joinBlocks b814 b815
  have b817 : edgeBlock 8 31 7 128 := by decide +kernel
  have b818 : edgeBlock 8 31 8 0 := joinBlocks b816 b817
  have b819 : edgeBlock 8 31 8 256 := by decide +kernel
  have b820 : edgeBlock 8 31 9 0 := joinBlocks b818 b819
  have b821 : edgeBlock 8 31 9 512 := by decide +kernel
  have b822 : edgeBlock 8 31 10 0 := joinBlocks b820 b821
  have b823 : edgeBlock 8 31 10 1024 := by decide +kernel
  have b824 : edgeBlock 8 31 11 0 := joinBlocks b822 b823
  have b825 : passed 9 31 := fromEdges (by decide +kernel) b824
  have b826 : seedBlock 0 6 := seedFromChild b825
  have b827 : seedBlock 0 7 := by decide +kernel
  have b828 : seedBlock 1 6 := joinBlocks b826 b827
  have b829 : seedBlock 2 4 := joinBlocks b811 b828
  have b830 : seedBlock 3 0 := joinBlocks grp20.1 b829
  have b831 : seedBlock 0 8 := by decide +kernel
  exact ⟨b830, b831⟩

set_option maxHeartbeats 0 in
private theorem grp26 : edgeBlock 6 547 1 0 ∧ edgeBlock 6 547 0 2 ∧ edgeBlock 4 17989 8 0 ∧ edgeBlock 4 17989 8 256 := by
  have b832 : edgeBlock 6 547 1 0 := by decide +kernel
  have b833 : edgeBlock 6 547 0 2 := by decide +kernel
  have b834 : edgeBlock 3 79349 4 0 := by decide +kernel
  have b835 : edgeBlock 3 79349 4 16 := by decide +kernel
  have b836 : edgeBlock 3 79349 5 0 := joinBlocks b834 b835
  have b837 : edgeBlock 3 79349 5 32 := by decide +kernel
  have b838 : edgeBlock 3 79349 6 0 := joinBlocks b836 b837
  have b839 : edgeBlock 3 79349 6 64 := by decide +kernel
  have b840 : edgeBlock 3 79349 7 0 := joinBlocks b838 b839
  have b841 : edgeBlock 3 79349 7 128 := by decide +kernel
  have b842 : edgeBlock 3 79349 8 0 := joinBlocks b840 b841
  have b843 : edgeBlock 3 79349 8 256 := by decide +kernel
  have b844 : edgeBlock 3 79349 9 0 := joinBlocks b842 b843
  have b845 : passed 4 79349 := fromEdges (by decide +kernel) b844
  have b846 : edgeBlock 4 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b845
  have b847 : edgeBlock 4 17989 0 1 := by decide +kernel
  have b848 : edgeBlock 4 17989 1 0 := joinBlocks b846 b847
  have b849 : edgeBlock 4 17989 1 2 := by decide +kernel
  have b850 : edgeBlock 4 17989 2 0 := joinBlocks b848 b849
  have b851 : edgeBlock 4 17989 2 4 := by decide +kernel
  have b852 : edgeBlock 4 17989 3 0 := joinBlocks b850 b851
  have b853 : edgeBlock 4 17989 3 8 := by decide +kernel
  have b854 : edgeBlock 4 17989 4 0 := joinBlocks b852 b853
  have b855 : edgeBlock 4 17989 4 16 := by decide +kernel
  have b856 : edgeBlock 4 17989 5 0 := joinBlocks b854 b855
  have b857 : edgeBlock 4 17989 5 32 := by decide +kernel
  have b858 : edgeBlock 4 17989 6 0 := joinBlocks b856 b857
  have b859 : edgeBlock 4 17989 6 64 := by decide +kernel
  have b860 : edgeBlock 4 17989 7 0 := joinBlocks b858 b859
  have b861 : edgeBlock 4 17989 7 128 := by decide +kernel
  have b862 : edgeBlock 4 17989 8 0 := joinBlocks b860 b861
  have b863 : edgeBlock 4 17989 8 256 := by decide +kernel
  exact ⟨b832, b833, b862, b863⟩

set_option maxHeartbeats 0 in
private theorem grp27 : edgeBlock 6 547 4 0 ∧ edgeBlock 6 547 2 16 := by
  have b864 : edgeBlock 4 17989 9 0 := joinBlocks grp26.2.2.1 grp26.2.2.2
  have b865 : passed 5 17989 := fromEdges (by decide +kernel) b864
  have b866 : edgeBlock 5 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b865
  have b867 : edgeBlock 5 4157 0 1 := by decide +kernel
  have b868 : edgeBlock 5 4157 1 0 := joinBlocks b866 b867
  have b869 : edgeBlock 5 4157 1 2 := by decide +kernel
  have b870 : edgeBlock 5 4157 2 0 := joinBlocks b868 b869
  have b871 : edgeBlock 5 4157 2 4 := by decide +kernel
  have b872 : edgeBlock 5 4157 3 0 := joinBlocks b870 b871
  have b873 : edgeBlock 5 4157 2 8 := by decide +kernel
  have b874 : edgeBlock 5 4157 2 12 := by decide +kernel
  have b875 : edgeBlock 5 4157 3 8 := joinBlocks b873 b874
  have b876 : edgeBlock 5 4157 4 0 := joinBlocks b872 b875
  have b877 : edgeBlock 5 4157 4 16 := by decide +kernel
  have b878 : edgeBlock 5 4157 5 0 := joinBlocks b876 b877
  have b879 : edgeBlock 5 4157 5 32 := by decide +kernel
  have b880 : edgeBlock 5 4157 6 0 := joinBlocks b878 b879
  have b881 : edgeBlock 5 4157 6 64 := by decide +kernel
  have b882 : edgeBlock 5 4157 7 0 := joinBlocks b880 b881
  have b883 : edgeBlock 5 4157 7 128 := by decide +kernel
  have b884 : edgeBlock 5 4157 8 0 := joinBlocks b882 b883
  have b885 : edgeBlock 5 4157 8 256 := by decide +kernel
  have b886 : edgeBlock 5 4157 9 0 := joinBlocks b884 b885
  have b887 : passed 6 4157 := fromEdges (by decide +kernel) b886
  have b888 : edgeBlock 6 547 0 3 := fromChild (p := 4157) (by decide +kernel) b887
  have b889 : edgeBlock 6 547 1 2 := joinBlocks grp26.2.1 b888
  have b890 : edgeBlock 6 547 2 0 := joinBlocks grp26.1 b889
  have b891 : edgeBlock 6 547 2 4 := by decide +kernel
  have b892 : edgeBlock 6 547 3 0 := joinBlocks b890 b891
  have b893 : edgeBlock 6 547 3 8 := by decide +kernel
  have b894 : edgeBlock 6 547 4 0 := joinBlocks b892 b893
  have b895 : edgeBlock 6 547 2 16 := by decide +kernel
  exact ⟨b894, b895⟩

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 7 157 1 0 ∧ edgeBlock 7 157 0 2 ∧ edgeBlock 6 2027 7 0 ∧ edgeBlock 6 2027 7 128 := by
  have b896 : edgeBlock 6 547 2 20 := by decide +kernel
  have b897 : edgeBlock 6 547 3 16 := joinBlocks grp27.2 b896
  have b898 : edgeBlock 6 547 3 24 := by decide +kernel
  have b899 : edgeBlock 6 547 4 16 := joinBlocks b897 b898
  have b900 : edgeBlock 6 547 5 0 := joinBlocks grp27.1 b899
  have b901 : edgeBlock 6 547 5 32 := by decide +kernel
  have b902 : edgeBlock 6 547 6 0 := joinBlocks b900 b901
  have b903 : edgeBlock 6 547 6 64 := by decide +kernel
  have b904 : edgeBlock 6 547 7 0 := joinBlocks b902 b903
  have b905 : edgeBlock 6 547 7 128 := by decide +kernel
  have b906 : edgeBlock 6 547 8 0 := joinBlocks b904 b905
  have b907 : edgeBlock 6 547 8 256 := by decide +kernel
  have b908 : edgeBlock 6 547 9 0 := joinBlocks b906 b907
  have b909 : edgeBlock 6 547 9 512 := by decide +kernel
  have b910 : edgeBlock 6 547 10 0 := joinBlocks b908 b909
  have b911 : passed 7 547 := fromEdges (by decide +kernel) b910
  have b912 : edgeBlock 7 157 0 0 := fromChild (p := 547) (by decide +kernel) b911
  have b913 : edgeBlock 7 157 0 1 := by decide +kernel
  have b914 : edgeBlock 7 157 1 0 := joinBlocks b912 b913
  have b915 : edgeBlock 7 157 0 2 := by decide +kernel
  have b916 : edgeBlock 6 2027 2 0 := by decide +kernel
  have b917 : edgeBlock 6 2027 2 4 := by decide +kernel
  have b918 : edgeBlock 6 2027 3 0 := joinBlocks b916 b917
  have b919 : edgeBlock 6 2027 3 8 := by decide +kernel
  have b920 : edgeBlock 6 2027 4 0 := joinBlocks b918 b919
  have b921 : edgeBlock 6 2027 4 16 := by decide +kernel
  have b922 : edgeBlock 6 2027 5 0 := joinBlocks b920 b921
  have b923 : edgeBlock 6 2027 5 32 := by decide +kernel
  have b924 : edgeBlock 6 2027 6 0 := joinBlocks b922 b923
  have b925 : edgeBlock 6 2027 6 64 := by decide +kernel
  have b926 : edgeBlock 6 2027 7 0 := joinBlocks b924 b925
  have b927 : edgeBlock 6 2027 7 128 := by decide +kernel
  exact ⟨b914, b915, b926, b927⟩

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 7 157 5 0 ∧ edgeBlock 7 157 5 32 := by
  have b928 : edgeBlock 6 2027 8 0 := joinBlocks grp28.2.2.1 grp28.2.2.2
  have b929 : edgeBlock 6 2027 8 256 := by decide +kernel
  have b930 : edgeBlock 6 2027 9 0 := joinBlocks b928 b929
  have b931 : passed 7 2027 := fromEdges (by decide +kernel) b930
  have b932 : edgeBlock 7 157 0 3 := fromChild (p := 2027) (by decide +kernel) b931
  have b933 : edgeBlock 7 157 1 2 := joinBlocks grp28.2.1 b932
  have b934 : edgeBlock 7 157 2 0 := joinBlocks grp28.1 b933
  have b935 : edgeBlock 6 1279 3 0 := by decide +kernel
  have b936 : edgeBlock 6 1279 3 8 := by decide +kernel
  have b937 : edgeBlock 6 1279 4 0 := joinBlocks b935 b936
  have b938 : edgeBlock 6 1279 4 16 := by decide +kernel
  have b939 : edgeBlock 6 1279 5 0 := joinBlocks b937 b938
  have b940 : edgeBlock 6 1279 5 32 := by decide +kernel
  have b941 : edgeBlock 6 1279 6 0 := joinBlocks b939 b940
  have b942 : edgeBlock 6 1279 6 64 := by decide +kernel
  have b943 : edgeBlock 6 1279 7 0 := joinBlocks b941 b942
  have b944 : edgeBlock 6 1279 7 128 := by decide +kernel
  have b945 : edgeBlock 6 1279 8 0 := joinBlocks b943 b944
  have b946 : edgeBlock 6 1279 8 256 := by decide +kernel
  have b947 : edgeBlock 6 1279 9 0 := joinBlocks b945 b946
  have b948 : passed 7 1279 := fromEdges (by decide +kernel) b947
  have b949 : edgeBlock 7 157 0 4 := fromChild (p := 1279) (by decide +kernel) b948
  have b950 : edgeBlock 7 157 0 5 := by decide +kernel
  have b951 : edgeBlock 7 157 1 4 := joinBlocks b949 b950
  have b952 : edgeBlock 7 157 1 6 := by decide +kernel
  have b953 : edgeBlock 7 157 2 4 := joinBlocks b951 b952
  have b954 : edgeBlock 7 157 3 0 := joinBlocks b934 b953
  have b955 : edgeBlock 7 157 3 8 := by decide +kernel
  have b956 : edgeBlock 7 157 4 0 := joinBlocks b954 b955
  have b957 : edgeBlock 7 157 4 16 := by decide +kernel
  have b958 : edgeBlock 7 157 5 0 := joinBlocks b956 b957
  have b959 : edgeBlock 7 157 5 32 := by decide +kernel
  exact ⟨b958, b959⟩

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 8 37 2 0 ∧ edgeBlock 8 37 0 4 := by
  have b960 : edgeBlock 7 157 6 0 := joinBlocks grp29.1 grp29.2
  have b961 : edgeBlock 7 157 6 64 := by decide +kernel
  have b962 : edgeBlock 7 157 7 0 := joinBlocks b960 b961
  have b963 : edgeBlock 7 157 7 128 := by decide +kernel
  have b964 : edgeBlock 7 157 8 0 := joinBlocks b962 b963
  have b965 : edgeBlock 7 157 8 256 := by decide +kernel
  have b966 : edgeBlock 7 157 9 0 := joinBlocks b964 b965
  have b967 : edgeBlock 7 157 9 512 := by decide +kernel
  have b968 : edgeBlock 7 157 10 0 := joinBlocks b966 b967
  have b969 : passed 8 157 := fromEdges (by decide +kernel) b968
  have b970 : edgeBlock 8 37 0 0 := fromChild (p := 157) (by decide +kernel) b969
  have b971 : edgeBlock 8 37 0 1 := by decide +kernel
  have b972 : edgeBlock 8 37 1 0 := joinBlocks b970 b971
  have b973 : edgeBlock 8 37 0 2 := by decide +kernel
  have b974 : edgeBlock 7 467 7 0 := by decide +kernel
  have b975 : edgeBlock 7 467 7 128 := by decide +kernel
  have b976 : edgeBlock 7 467 8 0 := joinBlocks b974 b975
  have b977 : edgeBlock 7 467 8 256 := by decide +kernel
  have b978 : edgeBlock 7 467 9 0 := joinBlocks b976 b977
  have b979 : passed 8 467 := fromEdges (by decide +kernel) b978
  have b980 : edgeBlock 8 37 0 3 := fromChild (p := 467) (by decide +kernel) b979
  have b981 : edgeBlock 8 37 1 2 := joinBlocks b973 b980
  have b982 : edgeBlock 8 37 2 0 := joinBlocks b972 b981
  have b983 : edgeBlock 7 271 6 0 := by decide +kernel
  have b984 : edgeBlock 7 271 6 64 := by decide +kernel
  have b985 : edgeBlock 7 271 7 0 := joinBlocks b983 b984
  have b986 : edgeBlock 7 271 7 128 := by decide +kernel
  have b987 : edgeBlock 7 271 8 0 := joinBlocks b985 b986
  have b988 : edgeBlock 7 271 8 256 := by decide +kernel
  have b989 : edgeBlock 7 271 9 0 := joinBlocks b987 b988
  have b990 : passed 8 271 := fromEdges (by decide +kernel) b989
  have b991 : edgeBlock 8 37 0 4 := fromChild (p := 271) (by decide +kernel) b990
  exact ⟨b982, b991⟩

set_option maxHeartbeats 0 in
private theorem grp31 : seedBlock 1 8 ∧ seedBlock 0 10 ∧ edgeBlock 6 1019 0 0 ∧ edgeBlock 4 29527 7 0 ∧ edgeBlock 4 29527 7 128 := by
  have b992 : edgeBlock 8 37 0 5 := by decide +kernel
  have b993 : edgeBlock 8 37 1 4 := joinBlocks grp30.2 b992
  have b994 : edgeBlock 8 37 1 6 := by decide +kernel
  have b995 : edgeBlock 8 37 2 4 := joinBlocks b993 b994
  have b996 : edgeBlock 8 37 3 0 := joinBlocks grp30.1 b995
  have b997 : edgeBlock 8 37 2 8 := by decide +kernel
  have b998 : edgeBlock 8 37 2 12 := by decide +kernel
  have b999 : edgeBlock 8 37 3 8 := joinBlocks b997 b998
  have b1000 : edgeBlock 8 37 4 0 := joinBlocks b996 b999
  have b1001 : edgeBlock 8 37 4 16 := by decide +kernel
  have b1002 : edgeBlock 8 37 5 0 := joinBlocks b1000 b1001
  have b1003 : edgeBlock 8 37 5 32 := by decide +kernel
  have b1004 : edgeBlock 8 37 6 0 := joinBlocks b1002 b1003
  have b1005 : edgeBlock 8 37 6 64 := by decide +kernel
  have b1006 : edgeBlock 8 37 7 0 := joinBlocks b1004 b1005
  have b1007 : edgeBlock 8 37 7 128 := by decide +kernel
  have b1008 : edgeBlock 8 37 8 0 := joinBlocks b1006 b1007
  have b1009 : edgeBlock 8 37 8 256 := by decide +kernel
  have b1010 : edgeBlock 8 37 9 0 := joinBlocks b1008 b1009
  have b1011 : edgeBlock 8 37 9 512 := by decide +kernel
  have b1012 : edgeBlock 8 37 10 0 := joinBlocks b1010 b1011
  have b1013 : passed 9 37 := fromEdges (by decide +kernel) b1012
  have b1014 : seedBlock 0 9 := seedFromChild b1013
  have b1015 : seedBlock 1 8 := joinBlocks grp25.2 b1014
  have b1016 : seedBlock 0 10 := by decide +kernel
  have b1017 : edgeBlock 6 1019 0 0 := by decide +kernel
  have b1018 : edgeBlock 4 29527 5 0 := by decide +kernel
  have b1019 : edgeBlock 4 29527 5 32 := by decide +kernel
  have b1020 : edgeBlock 4 29527 6 0 := joinBlocks b1018 b1019
  have b1021 : edgeBlock 4 29527 6 64 := by decide +kernel
  have b1022 : edgeBlock 4 29527 7 0 := joinBlocks b1020 b1021
  have b1023 : edgeBlock 4 29527 7 128 := by decide +kernel
  exact ⟨b1015, b1016, b1017, b1022, b1023⟩

set_option maxHeartbeats 0 in
private theorem grp32 : passed 6 6011 := by
  have b1024 : edgeBlock 4 29527 8 0 := joinBlocks grp31.2.2.2.1 grp31.2.2.2.2
  have b1025 : edgeBlock 4 29527 8 256 := by decide +kernel
  have b1026 : edgeBlock 4 29527 9 0 := joinBlocks b1024 b1025
  have b1027 : passed 5 29527 := fromEdges (by decide +kernel) b1026
  have b1028 : edgeBlock 5 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b1027
  have b1029 : edgeBlock 4 47653 5 0 := by decide +kernel
  have b1030 : edgeBlock 4 47653 5 32 := by decide +kernel
  have b1031 : edgeBlock 4 47653 6 0 := joinBlocks b1029 b1030
  have b1032 : edgeBlock 4 47653 6 64 := by decide +kernel
  have b1033 : edgeBlock 4 47653 7 0 := joinBlocks b1031 b1032
  have b1034 : edgeBlock 4 47653 7 128 := by decide +kernel
  have b1035 : edgeBlock 4 47653 8 0 := joinBlocks b1033 b1034
  have b1036 : passed 5 47653 := fromEdges (by decide +kernel) b1035
  have b1037 : edgeBlock 5 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b1036
  have b1038 : edgeBlock 5 6011 1 0 := joinBlocks b1028 b1037
  have b1039 : edgeBlock 5 6011 1 2 := by decide +kernel
  have b1040 : edgeBlock 5 6011 2 0 := joinBlocks b1038 b1039
  have b1041 : edgeBlock 5 6011 2 4 := by decide +kernel
  have b1042 : edgeBlock 5 6011 3 0 := joinBlocks b1040 b1041
  have b1043 : edgeBlock 5 6011 3 8 := by decide +kernel
  have b1044 : edgeBlock 5 6011 4 0 := joinBlocks b1042 b1043
  have b1045 : edgeBlock 5 6011 4 16 := by decide +kernel
  have b1046 : edgeBlock 5 6011 5 0 := joinBlocks b1044 b1045
  have b1047 : edgeBlock 5 6011 5 32 := by decide +kernel
  have b1048 : edgeBlock 5 6011 6 0 := joinBlocks b1046 b1047
  have b1049 : edgeBlock 5 6011 6 64 := by decide +kernel
  have b1050 : edgeBlock 5 6011 7 0 := joinBlocks b1048 b1049
  have b1051 : edgeBlock 5 6011 7 128 := by decide +kernel
  have b1052 : edgeBlock 5 6011 8 0 := joinBlocks b1050 b1051
  have b1053 : edgeBlock 5 6011 8 256 := by decide +kernel
  have b1054 : edgeBlock 5 6011 9 0 := joinBlocks b1052 b1053
  have b1055 : passed 6 6011 := fromEdges (by decide +kernel) b1054
  exact b1055

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 7 179 3 0 ∧ edgeBlock 7 179 2 8 ∧ edgeBlock 7 179 2 12 := by
  have b1056 : edgeBlock 6 1019 0 1 := fromChild (p := 6011) (by decide +kernel) grp32
  have b1057 : edgeBlock 6 1019 1 0 := joinBlocks grp31.2.2.1 b1056
  have b1058 : edgeBlock 6 1019 1 2 := by decide +kernel
  have b1059 : edgeBlock 6 1019 2 0 := joinBlocks b1057 b1058
  have b1060 : edgeBlock 6 1019 2 4 := by decide +kernel
  have b1061 : edgeBlock 6 1019 3 0 := joinBlocks b1059 b1060
  have b1062 : edgeBlock 6 1019 3 8 := by decide +kernel
  have b1063 : edgeBlock 6 1019 4 0 := joinBlocks b1061 b1062
  have b1064 : edgeBlock 6 1019 4 16 := by decide +kernel
  have b1065 : edgeBlock 6 1019 5 0 := joinBlocks b1063 b1064
  have b1066 : edgeBlock 6 1019 5 32 := by decide +kernel
  have b1067 : edgeBlock 6 1019 6 0 := joinBlocks b1065 b1066
  have b1068 : edgeBlock 6 1019 6 64 := by decide +kernel
  have b1069 : edgeBlock 6 1019 7 0 := joinBlocks b1067 b1068
  have b1070 : edgeBlock 6 1019 7 128 := by decide +kernel
  have b1071 : edgeBlock 6 1019 8 0 := joinBlocks b1069 b1070
  have b1072 : edgeBlock 6 1019 8 256 := by decide +kernel
  have b1073 : edgeBlock 6 1019 9 0 := joinBlocks b1071 b1072
  have b1074 : edgeBlock 6 1019 9 512 := by decide +kernel
  have b1075 : edgeBlock 6 1019 10 0 := joinBlocks b1073 b1074
  have b1076 : passed 7 1019 := fromEdges (by decide +kernel) b1075
  have b1077 : edgeBlock 7 179 0 0 := fromChild (p := 1019) (by decide +kernel) b1076
  have b1078 : edgeBlock 7 179 0 1 := by decide +kernel
  have b1079 : edgeBlock 7 179 1 0 := joinBlocks b1077 b1078
  have b1080 : edgeBlock 7 179 1 2 := by decide +kernel
  have b1081 : edgeBlock 7 179 2 0 := joinBlocks b1079 b1080
  have b1082 : edgeBlock 7 179 2 4 := by decide +kernel
  have b1083 : edgeBlock 7 179 3 0 := joinBlocks b1081 b1082
  have b1084 : edgeBlock 7 179 2 8 := by decide +kernel
  have b1085 : edgeBlock 7 179 1 12 := by decide +kernel
  have b1086 : edgeBlock 7 179 1 14 := by decide +kernel
  have b1087 : edgeBlock 7 179 2 12 := joinBlocks b1085 b1086
  exact ⟨b1083, b1084, b1087⟩

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 8 41 7 0 := by
  have b1088 : edgeBlock 7 179 3 8 := joinBlocks grp33.2.1 grp33.2.2
  have b1089 : edgeBlock 7 179 4 0 := joinBlocks grp33.1 b1088
  have b1090 : edgeBlock 7 179 4 16 := by decide +kernel
  have b1091 : edgeBlock 7 179 5 0 := joinBlocks b1089 b1090
  have b1092 : edgeBlock 7 179 5 32 := by decide +kernel
  have b1093 : edgeBlock 7 179 6 0 := joinBlocks b1091 b1092
  have b1094 : edgeBlock 7 179 6 64 := by decide +kernel
  have b1095 : edgeBlock 7 179 7 0 := joinBlocks b1093 b1094
  have b1096 : edgeBlock 7 179 7 128 := by decide +kernel
  have b1097 : edgeBlock 7 179 8 0 := joinBlocks b1095 b1096
  have b1098 : edgeBlock 7 179 8 256 := by decide +kernel
  have b1099 : edgeBlock 7 179 9 0 := joinBlocks b1097 b1098
  have b1100 : edgeBlock 7 179 9 512 := by decide +kernel
  have b1101 : edgeBlock 7 179 10 0 := joinBlocks b1099 b1100
  have b1102 : passed 8 179 := fromEdges (by decide +kernel) b1101
  have b1103 : edgeBlock 8 41 0 0 := fromChild (p := 179) (by decide +kernel) b1102
  have b1104 : edgeBlock 8 41 0 1 := by decide +kernel
  have b1105 : edgeBlock 8 41 1 0 := joinBlocks b1103 b1104
  have b1106 : edgeBlock 8 41 1 2 := by decide +kernel
  have b1107 : edgeBlock 8 41 2 0 := joinBlocks b1105 b1106
  have b1108 : edgeBlock 8 41 2 4 := by decide +kernel
  have b1109 : edgeBlock 8 41 3 0 := joinBlocks b1107 b1108
  have b1110 : edgeBlock 8 41 2 8 := by decide +kernel
  have b1111 : edgeBlock 8 41 2 12 := by decide +kernel
  have b1112 : edgeBlock 8 41 3 8 := joinBlocks b1110 b1111
  have b1113 : edgeBlock 8 41 4 0 := joinBlocks b1109 b1112
  have b1114 : edgeBlock 8 41 4 16 := by decide +kernel
  have b1115 : edgeBlock 8 41 5 0 := joinBlocks b1113 b1114
  have b1116 : edgeBlock 8 41 5 32 := by decide +kernel
  have b1117 : edgeBlock 8 41 6 0 := joinBlocks b1115 b1116
  have b1118 : edgeBlock 8 41 6 64 := by decide +kernel
  have b1119 : edgeBlock 8 41 7 0 := joinBlocks b1117 b1118
  exact b1119

set_option maxHeartbeats 0 in
private theorem grp35 : seedBlock 2 8 ∧ edgeBlock 8 43 2 0 ∧ edgeBlock 8 43 2 4 := by
  have b1120 : edgeBlock 8 41 7 128 := by decide +kernel
  have b1121 : edgeBlock 8 41 8 0 := joinBlocks grp34 b1120
  have b1122 : edgeBlock 8 41 8 256 := by decide +kernel
  have b1123 : edgeBlock 8 41 9 0 := joinBlocks b1121 b1122
  have b1124 : edgeBlock 8 41 9 512 := by decide +kernel
  have b1125 : edgeBlock 8 41 10 0 := joinBlocks b1123 b1124
  have b1126 : passed 9 41 := fromEdges (by decide +kernel) b1125
  have b1127 : seedBlock 0 11 := seedFromChild b1126
  have b1128 : seedBlock 1 10 := joinBlocks grp31.2.1 b1127
  have b1129 : seedBlock 2 8 := joinBlocks grp31.1 b1128
  have b1130 : edgeBlock 8 43 1 0 := by decide +kernel
  have b1131 : edgeBlock 8 43 0 2 := by decide +kernel
  have b1132 : edgeBlock 7 311 4 0 := by decide +kernel
  have b1133 : edgeBlock 7 311 4 16 := by decide +kernel
  have b1134 : edgeBlock 7 311 5 0 := joinBlocks b1132 b1133
  have b1135 : edgeBlock 7 311 5 32 := by decide +kernel
  have b1136 : edgeBlock 7 311 6 0 := joinBlocks b1134 b1135
  have b1137 : edgeBlock 7 311 6 64 := by decide +kernel
  have b1138 : edgeBlock 7 311 7 0 := joinBlocks b1136 b1137
  have b1139 : edgeBlock 7 311 7 128 := by decide +kernel
  have b1140 : edgeBlock 7 311 8 0 := joinBlocks b1138 b1139
  have b1141 : edgeBlock 7 311 8 256 := by decide +kernel
  have b1142 : edgeBlock 7 311 9 0 := joinBlocks b1140 b1141
  have b1143 : passed 8 311 := fromEdges (by decide +kernel) b1142
  have b1144 : edgeBlock 8 43 0 3 := fromChild (p := 311) (by decide +kernel) b1143
  have b1145 : edgeBlock 8 43 1 2 := joinBlocks b1131 b1144
  have b1146 : edgeBlock 8 43 2 0 := joinBlocks b1130 b1145
  have b1147 : edgeBlock 8 43 1 4 := by decide +kernel
  have b1148 : edgeBlock 8 43 0 6 := by decide +kernel
  have b1149 : edgeBlock 8 43 0 7 := fromChild (p := 563) (by decide +kernel) grp8.1
  have b1150 : edgeBlock 8 43 1 6 := joinBlocks b1148 b1149
  have b1151 : edgeBlock 8 43 2 4 := joinBlocks b1147 b1150
  exact ⟨b1129, b1146, b1151⟩

set_option maxHeartbeats 0 in
private theorem grp36 : seedBlock 1 12 ∧ edgeBlock 8 47 1 0 ∧ edgeBlock 8 47 0 2 ∧ edgeBlock 7 641 2 0 := by
  have b1152 : edgeBlock 8 43 3 0 := joinBlocks grp35.2.1 grp35.2.2
  have b1153 : edgeBlock 8 43 2 8 := by decide +kernel
  have b1154 : edgeBlock 8 43 2 12 := by decide +kernel
  have b1155 : edgeBlock 8 43 3 8 := joinBlocks b1153 b1154
  have b1156 : edgeBlock 8 43 4 0 := joinBlocks b1152 b1155
  have b1157 : edgeBlock 8 43 4 16 := by decide +kernel
  have b1158 : edgeBlock 8 43 5 0 := joinBlocks b1156 b1157
  have b1159 : edgeBlock 8 43 5 32 := by decide +kernel
  have b1160 : edgeBlock 8 43 6 0 := joinBlocks b1158 b1159
  have b1161 : edgeBlock 8 43 6 64 := by decide +kernel
  have b1162 : edgeBlock 8 43 7 0 := joinBlocks b1160 b1161
  have b1163 : edgeBlock 8 43 7 128 := by decide +kernel
  have b1164 : edgeBlock 8 43 8 0 := joinBlocks b1162 b1163
  have b1165 : edgeBlock 8 43 8 256 := by decide +kernel
  have b1166 : edgeBlock 8 43 9 0 := joinBlocks b1164 b1165
  have b1167 : edgeBlock 8 43 9 512 := by decide +kernel
  have b1168 : edgeBlock 8 43 10 0 := joinBlocks b1166 b1167
  have b1169 : passed 9 43 := fromEdges (by decide +kernel) b1168
  have b1170 : seedBlock 0 12 := seedFromChild b1169
  have b1171 : seedBlock 0 13 := by decide +kernel
  have b1172 : seedBlock 1 12 := joinBlocks b1170 b1171
  have b1173 : edgeBlock 8 47 0 0 := by decide +kernel
  have b1174 : edgeBlock 7 293 7 0 := by decide +kernel
  have b1175 : edgeBlock 7 293 7 128 := by decide +kernel
  have b1176 : edgeBlock 7 293 8 0 := joinBlocks b1174 b1175
  have b1177 : edgeBlock 7 293 8 256 := by decide +kernel
  have b1178 : edgeBlock 7 293 9 0 := joinBlocks b1176 b1177
  have b1179 : passed 8 293 := fromEdges (by decide +kernel) b1178
  have b1180 : edgeBlock 8 47 0 1 := fromChild (p := 293) (by decide +kernel) b1179
  have b1181 : edgeBlock 8 47 1 0 := joinBlocks b1173 b1180
  have b1182 : edgeBlock 8 47 0 2 := by decide +kernel
  have b1183 : edgeBlock 7 641 2 0 := by decide +kernel
  exact ⟨b1172, b1181, b1182, b1183⟩

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 8 47 9 0 := by
  have b1184 : edgeBlock 7 641 2 4 := by decide +kernel
  have b1185 : edgeBlock 7 641 3 0 := joinBlocks grp36.2.2.2 b1184
  have b1186 : edgeBlock 7 641 3 8 := by decide +kernel
  have b1187 : edgeBlock 7 641 4 0 := joinBlocks b1185 b1186
  have b1188 : edgeBlock 7 641 4 16 := by decide +kernel
  have b1189 : edgeBlock 7 641 5 0 := joinBlocks b1187 b1188
  have b1190 : edgeBlock 7 641 5 32 := by decide +kernel
  have b1191 : edgeBlock 7 641 6 0 := joinBlocks b1189 b1190
  have b1192 : edgeBlock 7 641 6 64 := by decide +kernel
  have b1193 : edgeBlock 7 641 7 0 := joinBlocks b1191 b1192
  have b1194 : edgeBlock 7 641 7 128 := by decide +kernel
  have b1195 : edgeBlock 7 641 8 0 := joinBlocks b1193 b1194
  have b1196 : passed 8 641 := fromEdges (by decide +kernel) b1195
  have b1197 : edgeBlock 8 47 0 3 := fromChild (p := 641) (by decide +kernel) b1196
  have b1198 : edgeBlock 8 47 1 2 := joinBlocks grp36.2.2.1 b1197
  have b1199 : edgeBlock 8 47 2 0 := joinBlocks grp36.2.1 b1198
  have b1200 : edgeBlock 8 47 2 4 := by decide +kernel
  have b1201 : edgeBlock 8 47 3 0 := joinBlocks b1199 b1200
  have b1202 : edgeBlock 8 47 2 8 := by decide +kernel
  have b1203 : edgeBlock 8 47 2 12 := by decide +kernel
  have b1204 : edgeBlock 8 47 3 8 := joinBlocks b1202 b1203
  have b1205 : edgeBlock 8 47 4 0 := joinBlocks b1201 b1204
  have b1206 : edgeBlock 8 47 4 16 := by decide +kernel
  have b1207 : edgeBlock 8 47 5 0 := joinBlocks b1205 b1206
  have b1208 : edgeBlock 8 47 5 32 := by decide +kernel
  have b1209 : edgeBlock 8 47 6 0 := joinBlocks b1207 b1208
  have b1210 : edgeBlock 8 47 6 64 := by decide +kernel
  have b1211 : edgeBlock 8 47 7 0 := joinBlocks b1209 b1210
  have b1212 : edgeBlock 8 47 7 128 := by decide +kernel
  have b1213 : edgeBlock 8 47 8 0 := joinBlocks b1211 b1212
  have b1214 : edgeBlock 8 47 8 256 := by decide +kernel
  have b1215 : edgeBlock 8 47 9 0 := joinBlocks b1213 b1214
  exact b1215

set_option maxHeartbeats 0 in
private theorem grp38 : seedBlock 4 0 ∧ seedBlock 2 16 ∧ edgeBlock 8 59 3 0 ∧ edgeBlock 8 59 3 8 := by
  have b1216 : edgeBlock 8 47 9 512 := by decide +kernel
  have b1217 : edgeBlock 8 47 10 0 := joinBlocks grp37 b1216
  have b1218 : passed 9 47 := fromEdges (by decide +kernel) b1217
  have b1219 : seedBlock 0 14 := seedFromChild b1218
  have b1220 : seedBlock 0 15 := by decide +kernel
  have b1221 : seedBlock 1 14 := joinBlocks b1219 b1220
  have b1222 : seedBlock 2 12 := joinBlocks grp36.1 b1221
  have b1223 : seedBlock 3 8 := joinBlocks grp35.1 b1222
  have b1224 : seedBlock 4 0 := joinBlocks grp25.1 b1223
  have b1225 : seedBlock 0 16 := by decide +kernel
  have b1226 : edgeBlock 8 53 4 0 := by decide +kernel
  have b1227 : edgeBlock 8 53 4 16 := by decide +kernel
  have b1228 : edgeBlock 8 53 5 0 := joinBlocks b1226 b1227
  have b1229 : edgeBlock 8 53 5 32 := by decide +kernel
  have b1230 : edgeBlock 8 53 6 0 := joinBlocks b1228 b1229
  have b1231 : edgeBlock 8 53 6 64 := by decide +kernel
  have b1232 : edgeBlock 8 53 7 0 := joinBlocks b1230 b1231
  have b1233 : edgeBlock 8 53 7 128 := by decide +kernel
  have b1234 : edgeBlock 8 53 8 0 := joinBlocks b1232 b1233
  have b1235 : edgeBlock 8 53 8 256 := by decide +kernel
  have b1236 : edgeBlock 8 53 9 0 := joinBlocks b1234 b1235
  have b1237 : edgeBlock 8 53 9 512 := by decide +kernel
  have b1238 : edgeBlock 8 53 10 0 := joinBlocks b1236 b1237
  have b1239 : passed 9 53 := fromEdges (by decide +kernel) b1238
  have b1240 : seedBlock 0 17 := seedFromChild b1239
  have b1241 : seedBlock 1 16 := joinBlocks b1225 b1240
  have b1242 : seedBlock 1 18 := by decide +kernel
  have b1243 : seedBlock 2 16 := joinBlocks b1241 b1242
  have b1244 : edgeBlock 8 59 2 0 := by decide +kernel
  have b1245 : edgeBlock 8 59 2 4 := by decide +kernel
  have b1246 : edgeBlock 8 59 3 0 := joinBlocks b1244 b1245
  have b1247 : edgeBlock 8 59 3 8 := by decide +kernel
  exact ⟨b1224, b1243, b1246, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp39 : seedBlock 0 20 ∧ edgeBlock 8 61 3 0 := by
  have b1248 : edgeBlock 8 59 4 0 := joinBlocks grp38.2.2.1 grp38.2.2.2
  have b1249 : edgeBlock 8 59 4 16 := by decide +kernel
  have b1250 : edgeBlock 8 59 5 0 := joinBlocks b1248 b1249
  have b1251 : edgeBlock 8 59 5 32 := by decide +kernel
  have b1252 : edgeBlock 8 59 6 0 := joinBlocks b1250 b1251
  have b1253 : edgeBlock 8 59 6 64 := by decide +kernel
  have b1254 : edgeBlock 8 59 7 0 := joinBlocks b1252 b1253
  have b1255 : edgeBlock 8 59 7 128 := by decide +kernel
  have b1256 : edgeBlock 8 59 8 0 := joinBlocks b1254 b1255
  have b1257 : edgeBlock 8 59 8 256 := by decide +kernel
  have b1258 : edgeBlock 8 59 9 0 := joinBlocks b1256 b1257
  have b1259 : edgeBlock 8 59 9 512 := by decide +kernel
  have b1260 : edgeBlock 8 59 10 0 := joinBlocks b1258 b1259
  have b1261 : passed 9 59 := fromEdges (by decide +kernel) b1260
  have b1262 : seedBlock 0 20 := seedFromChild b1261
  have b1263 : edgeBlock 7 281 5 0 := by decide +kernel
  have b1264 : edgeBlock 7 281 5 32 := by decide +kernel
  have b1265 : edgeBlock 7 281 6 0 := joinBlocks b1263 b1264
  have b1266 : edgeBlock 7 281 6 64 := by decide +kernel
  have b1267 : edgeBlock 7 281 7 0 := joinBlocks b1265 b1266
  have b1268 : edgeBlock 7 281 7 128 := by decide +kernel
  have b1269 : edgeBlock 7 281 8 0 := joinBlocks b1267 b1268
  have b1270 : edgeBlock 7 281 8 256 := by decide +kernel
  have b1271 : edgeBlock 7 281 9 0 := joinBlocks b1269 b1270
  have b1272 : passed 8 281 := fromEdges (by decide +kernel) b1271
  have b1273 : edgeBlock 8 61 0 0 := fromChild (p := 281) (by decide +kernel) b1272
  have b1274 : edgeBlock 8 61 0 1 := by decide +kernel
  have b1275 : edgeBlock 8 61 1 0 := joinBlocks b1273 b1274
  have b1276 : edgeBlock 8 61 1 2 := by decide +kernel
  have b1277 : edgeBlock 8 61 2 0 := joinBlocks b1275 b1276
  have b1278 : edgeBlock 8 61 2 4 := by decide +kernel
  have b1279 : edgeBlock 8 61 3 0 := joinBlocks b1277 b1278
  exact ⟨b1262, b1279⟩

set_option maxHeartbeats 0 in
private theorem grp40 : seedBlock 3 16 ∧ edgeBlock 8 67 8 0 ∧ edgeBlock 8 67 8 256 := by
  have b1280 : edgeBlock 8 61 3 8 := by decide +kernel
  have b1281 : edgeBlock 8 61 4 0 := joinBlocks grp39.2 b1280
  have b1282 : edgeBlock 8 61 4 16 := by decide +kernel
  have b1283 : edgeBlock 8 61 5 0 := joinBlocks b1281 b1282
  have b1284 : edgeBlock 8 61 5 32 := by decide +kernel
  have b1285 : edgeBlock 8 61 6 0 := joinBlocks b1283 b1284
  have b1286 : edgeBlock 8 61 6 64 := by decide +kernel
  have b1287 : edgeBlock 8 61 7 0 := joinBlocks b1285 b1286
  have b1288 : edgeBlock 8 61 7 128 := by decide +kernel
  have b1289 : edgeBlock 8 61 8 0 := joinBlocks b1287 b1288
  have b1290 : edgeBlock 8 61 8 256 := by decide +kernel
  have b1291 : edgeBlock 8 61 9 0 := joinBlocks b1289 b1290
  have b1292 : edgeBlock 8 61 9 512 := by decide +kernel
  have b1293 : edgeBlock 8 61 10 0 := joinBlocks b1291 b1292
  have b1294 : passed 9 61 := fromEdges (by decide +kernel) b1293
  have b1295 : seedBlock 0 21 := seedFromChild b1294
  have b1296 : seedBlock 1 20 := joinBlocks grp39.1 b1295
  have b1297 : seedBlock 1 22 := by decide +kernel
  have b1298 : seedBlock 2 20 := joinBlocks b1296 b1297
  have b1299 : seedBlock 3 16 := joinBlocks grp38.2.1 b1298
  have b1300 : edgeBlock 8 67 3 0 := by decide +kernel
  have b1301 : edgeBlock 8 67 3 8 := by decide +kernel
  have b1302 : edgeBlock 8 67 4 0 := joinBlocks b1300 b1301
  have b1303 : edgeBlock 8 67 4 16 := by decide +kernel
  have b1304 : edgeBlock 8 67 5 0 := joinBlocks b1302 b1303
  have b1305 : edgeBlock 8 67 5 32 := by decide +kernel
  have b1306 : edgeBlock 8 67 6 0 := joinBlocks b1304 b1305
  have b1307 : edgeBlock 8 67 6 64 := by decide +kernel
  have b1308 : edgeBlock 8 67 7 0 := joinBlocks b1306 b1307
  have b1309 : edgeBlock 8 67 7 128 := by decide +kernel
  have b1310 : edgeBlock 8 67 8 0 := joinBlocks b1308 b1309
  have b1311 : edgeBlock 8 67 8 256 := by decide +kernel
  exact ⟨b1299, b1310, b1311⟩

set_option maxHeartbeats 0 in
private theorem grp41 : seedBlock 1 24 ∧ seedBlock 0 26 := by
  have b1312 : edgeBlock 8 67 9 0 := joinBlocks grp40.2.1 grp40.2.2
  have b1313 : passed 9 67 := fromEdges (by decide +kernel) b1312
  have b1314 : seedBlock 0 24 := seedFromChild b1313
  have b1315 : seedBlock 0 25 := by decide +kernel
  have b1316 : seedBlock 1 24 := joinBlocks b1314 b1315
  have b1317 : edgeBlock 7 397 7 0 := by decide +kernel
  have b1318 : edgeBlock 7 397 7 128 := by decide +kernel
  have b1319 : edgeBlock 7 397 8 0 := joinBlocks b1317 b1318
  have b1320 : edgeBlock 7 397 8 256 := by decide +kernel
  have b1321 : edgeBlock 7 397 9 0 := joinBlocks b1319 b1320
  have b1322 : passed 8 397 := fromEdges (by decide +kernel) b1321
  have b1323 : edgeBlock 8 71 0 0 := fromChild (p := 397) (by decide +kernel) b1322
  have b1324 : edgeBlock 8 71 0 1 := by decide +kernel
  have b1325 : edgeBlock 8 71 1 0 := joinBlocks b1323 b1324
  have b1326 : edgeBlock 8 71 1 2 := by decide +kernel
  have b1327 : edgeBlock 8 71 2 0 := joinBlocks b1325 b1326
  have b1328 : edgeBlock 8 71 2 4 := by decide +kernel
  have b1329 : edgeBlock 8 71 3 0 := joinBlocks b1327 b1328
  have b1330 : edgeBlock 8 71 3 8 := by decide +kernel
  have b1331 : edgeBlock 8 71 4 0 := joinBlocks b1329 b1330
  have b1332 : edgeBlock 8 71 4 16 := by decide +kernel
  have b1333 : edgeBlock 8 71 5 0 := joinBlocks b1331 b1332
  have b1334 : edgeBlock 8 71 5 32 := by decide +kernel
  have b1335 : edgeBlock 8 71 6 0 := joinBlocks b1333 b1334
  have b1336 : edgeBlock 8 71 6 64 := by decide +kernel
  have b1337 : edgeBlock 8 71 7 0 := joinBlocks b1335 b1336
  have b1338 : edgeBlock 8 71 7 128 := by decide +kernel
  have b1339 : edgeBlock 8 71 8 0 := joinBlocks b1337 b1338
  have b1340 : edgeBlock 8 71 8 256 := by decide +kernel
  have b1341 : edgeBlock 8 71 9 0 := joinBlocks b1339 b1340
  have b1342 : passed 9 71 := fromEdges (by decide +kernel) b1341
  have b1343 : seedBlock 0 26 := seedFromChild b1342
  exact ⟨b1316, b1343⟩

set_option maxHeartbeats 0 in
private theorem grp42 : seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 7 419 0 0 ∧ edgeBlock 6 2797 4 0 := by
  have b1344 : edgeBlock 8 73 3 0 := by decide +kernel
  have b1345 : edgeBlock 8 73 3 8 := by decide +kernel
  have b1346 : edgeBlock 8 73 4 0 := joinBlocks b1344 b1345
  have b1347 : edgeBlock 8 73 4 16 := by decide +kernel
  have b1348 : edgeBlock 8 73 5 0 := joinBlocks b1346 b1347
  have b1349 : edgeBlock 8 73 5 32 := by decide +kernel
  have b1350 : edgeBlock 8 73 6 0 := joinBlocks b1348 b1349
  have b1351 : edgeBlock 8 73 6 64 := by decide +kernel
  have b1352 : edgeBlock 8 73 7 0 := joinBlocks b1350 b1351
  have b1353 : edgeBlock 8 73 7 128 := by decide +kernel
  have b1354 : edgeBlock 8 73 8 0 := joinBlocks b1352 b1353
  have b1355 : edgeBlock 8 73 8 256 := by decide +kernel
  have b1356 : edgeBlock 8 73 9 0 := joinBlocks b1354 b1355
  have b1357 : passed 9 73 := fromEdges (by decide +kernel) b1356
  have b1358 : seedBlock 0 27 := seedFromChild b1357
  have b1359 : seedBlock 1 26 := joinBlocks grp41.2 b1358
  have b1360 : seedBlock 2 24 := joinBlocks grp41.1 b1359
  have b1361 : seedBlock 1 28 := by decide +kernel
  have b1362 : edgeBlock 7 419 0 0 := by decide +kernel
  have b1363 : edgeBlock 5 8539 7 0 := by decide +kernel
  have b1364 : edgeBlock 5 8539 7 128 := by decide +kernel
  have b1365 : edgeBlock 5 8539 8 0 := joinBlocks b1363 b1364
  have b1366 : passed 6 8539 := fromEdges (by decide +kernel) b1365
  have b1367 : edgeBlock 6 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b1366
  have b1368 : edgeBlock 6 2797 0 1 := by decide +kernel
  have b1369 : edgeBlock 6 2797 1 0 := joinBlocks b1367 b1368
  have b1370 : edgeBlock 6 2797 1 2 := by decide +kernel
  have b1371 : edgeBlock 6 2797 2 0 := joinBlocks b1369 b1370
  have b1372 : edgeBlock 6 2797 2 4 := by decide +kernel
  have b1373 : edgeBlock 6 2797 3 0 := joinBlocks b1371 b1372
  have b1374 : edgeBlock 6 2797 3 8 := by decide +kernel
  have b1375 : edgeBlock 6 2797 4 0 := joinBlocks b1373 b1374
  exact ⟨b1360, b1361, b1362, b1375⟩

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 8 79 1 0 ∧ edgeBlock 8 79 1 2 := by
  have b1376 : edgeBlock 6 2797 4 16 := by decide +kernel
  have b1377 : edgeBlock 6 2797 5 0 := joinBlocks grp42.2.2.2 b1376
  have b1378 : edgeBlock 6 2797 5 32 := by decide +kernel
  have b1379 : edgeBlock 6 2797 6 0 := joinBlocks b1377 b1378
  have b1380 : edgeBlock 6 2797 6 64 := by decide +kernel
  have b1381 : edgeBlock 6 2797 7 0 := joinBlocks b1379 b1380
  have b1382 : edgeBlock 6 2797 7 128 := by decide +kernel
  have b1383 : edgeBlock 6 2797 8 0 := joinBlocks b1381 b1382
  have b1384 : passed 7 2797 := fromEdges (by decide +kernel) b1383
  have b1385 : edgeBlock 7 419 0 1 := fromChild (p := 2797) (by decide +kernel) b1384
  have b1386 : edgeBlock 7 419 1 0 := joinBlocks grp42.2.2.1 b1385
  have b1387 : edgeBlock 7 419 1 2 := by decide +kernel
  have b1388 : edgeBlock 7 419 2 0 := joinBlocks b1386 b1387
  have b1389 : edgeBlock 7 419 2 4 := by decide +kernel
  have b1390 : edgeBlock 7 419 3 0 := joinBlocks b1388 b1389
  have b1391 : edgeBlock 7 419 3 8 := by decide +kernel
  have b1392 : edgeBlock 7 419 4 0 := joinBlocks b1390 b1391
  have b1393 : edgeBlock 7 419 4 16 := by decide +kernel
  have b1394 : edgeBlock 7 419 5 0 := joinBlocks b1392 b1393
  have b1395 : edgeBlock 7 419 5 32 := by decide +kernel
  have b1396 : edgeBlock 7 419 6 0 := joinBlocks b1394 b1395
  have b1397 : edgeBlock 7 419 6 64 := by decide +kernel
  have b1398 : edgeBlock 7 419 7 0 := joinBlocks b1396 b1397
  have b1399 : edgeBlock 7 419 7 128 := by decide +kernel
  have b1400 : edgeBlock 7 419 8 0 := joinBlocks b1398 b1399
  have b1401 : edgeBlock 7 419 8 256 := by decide +kernel
  have b1402 : edgeBlock 7 419 9 0 := joinBlocks b1400 b1401
  have b1403 : passed 8 419 := fromEdges (by decide +kernel) b1402
  have b1404 : edgeBlock 8 79 0 0 := fromChild (p := 419) (by decide +kernel) b1403
  have b1405 : edgeBlock 8 79 0 1 := by decide +kernel
  have b1406 : edgeBlock 8 79 1 0 := joinBlocks b1404 b1405
  have b1407 : edgeBlock 8 79 1 2 := by decide +kernel
  exact ⟨b1406, b1407⟩

set_option maxHeartbeats 0 in
private theorem grp44 : seedBlock 5 0 ∧ edgeBlock 7 499 8 0 := by
  have b1408 : edgeBlock 8 79 2 0 := joinBlocks grp43.1 grp43.2
  have b1409 : edgeBlock 8 79 2 4 := by decide +kernel
  have b1410 : edgeBlock 8 79 3 0 := joinBlocks b1408 b1409
  have b1411 : edgeBlock 8 79 3 8 := by decide +kernel
  have b1412 : edgeBlock 8 79 4 0 := joinBlocks b1410 b1411
  have b1413 : edgeBlock 8 79 4 16 := by decide +kernel
  have b1414 : edgeBlock 8 79 5 0 := joinBlocks b1412 b1413
  have b1415 : edgeBlock 8 79 5 32 := by decide +kernel
  have b1416 : edgeBlock 8 79 6 0 := joinBlocks b1414 b1415
  have b1417 : edgeBlock 8 79 6 64 := by decide +kernel
  have b1418 : edgeBlock 8 79 7 0 := joinBlocks b1416 b1417
  have b1419 : edgeBlock 8 79 7 128 := by decide +kernel
  have b1420 : edgeBlock 8 79 8 0 := joinBlocks b1418 b1419
  have b1421 : edgeBlock 8 79 8 256 := by decide +kernel
  have b1422 : edgeBlock 8 79 9 0 := joinBlocks b1420 b1421
  have b1423 : passed 9 79 := fromEdges (by decide +kernel) b1422
  have b1424 : seedBlock 0 30 := seedFromChild b1423
  have b1425 : seedBlock 0 31 := by decide +kernel
  have b1426 : seedBlock 1 30 := joinBlocks b1424 b1425
  have b1427 : seedBlock 2 28 := joinBlocks grp42.2.1 b1426
  have b1428 : seedBlock 3 24 := joinBlocks grp42.1 b1427
  have b1429 : seedBlock 4 16 := joinBlocks grp40.1 b1428
  have b1430 : seedBlock 5 0 := joinBlocks grp38.1 b1429
  have b1431 : edgeBlock 7 499 4 0 := by decide +kernel
  have b1432 : edgeBlock 7 499 4 16 := by decide +kernel
  have b1433 : edgeBlock 7 499 5 0 := joinBlocks b1431 b1432
  have b1434 : edgeBlock 7 499 5 32 := by decide +kernel
  have b1435 : edgeBlock 7 499 6 0 := joinBlocks b1433 b1434
  have b1436 : edgeBlock 7 499 6 64 := by decide +kernel
  have b1437 : edgeBlock 7 499 7 0 := joinBlocks b1435 b1436
  have b1438 : edgeBlock 7 499 7 128 := by decide +kernel
  have b1439 : edgeBlock 7 499 8 0 := joinBlocks b1437 b1438
  exact ⟨b1430, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp45 : seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 6 1847 8 0 := by
  have b1440 : edgeBlock 7 499 8 256 := by decide +kernel
  have b1441 : edgeBlock 7 499 9 0 := joinBlocks grp44.2 b1440
  have b1442 : passed 8 499 := fromEdges (by decide +kernel) b1441
  have b1443 : edgeBlock 8 83 0 0 := fromChild (p := 499) (by decide +kernel) b1442
  have b1444 : edgeBlock 8 83 0 1 := by decide +kernel
  have b1445 : edgeBlock 8 83 1 0 := joinBlocks b1443 b1444
  have b1446 : edgeBlock 8 83 1 2 := by decide +kernel
  have b1447 : edgeBlock 8 83 2 0 := joinBlocks b1445 b1446
  have b1448 : edgeBlock 8 83 2 4 := by decide +kernel
  have b1449 : edgeBlock 8 83 3 0 := joinBlocks b1447 b1448
  have b1450 : edgeBlock 8 83 3 8 := by decide +kernel
  have b1451 : edgeBlock 8 83 4 0 := joinBlocks b1449 b1450
  have b1452 : edgeBlock 8 83 4 16 := by decide +kernel
  have b1453 : edgeBlock 8 83 5 0 := joinBlocks b1451 b1452
  have b1454 : edgeBlock 8 83 5 32 := by decide +kernel
  have b1455 : edgeBlock 8 83 6 0 := joinBlocks b1453 b1454
  have b1456 : edgeBlock 8 83 6 64 := by decide +kernel
  have b1457 : edgeBlock 8 83 7 0 := joinBlocks b1455 b1456
  have b1458 : edgeBlock 8 83 7 128 := by decide +kernel
  have b1459 : edgeBlock 8 83 8 0 := joinBlocks b1457 b1458
  have b1460 : edgeBlock 8 83 8 256 := by decide +kernel
  have b1461 : edgeBlock 8 83 9 0 := joinBlocks b1459 b1460
  have b1462 : passed 9 83 := fromEdges (by decide +kernel) b1461
  have b1463 : seedBlock 0 32 := seedFromChild b1462
  have b1464 : seedBlock 0 33 := by decide +kernel
  have b1465 : seedBlock 1 32 := joinBlocks b1463 b1464
  have b1466 : seedBlock 0 34 := by decide +kernel
  have b1467 : edgeBlock 6 1847 6 0 := by decide +kernel
  have b1468 : edgeBlock 6 1847 6 64 := by decide +kernel
  have b1469 : edgeBlock 6 1847 7 0 := joinBlocks b1467 b1468
  have b1470 : edgeBlock 6 1847 7 128 := by decide +kernel
  have b1471 : edgeBlock 6 1847 8 0 := joinBlocks b1469 b1470
  exact ⟨b1465, b1466, b1471⟩

set_option maxHeartbeats 0 in
private theorem grp46 : edgeBlock 8 89 2 0 := by
  have b1472 : edgeBlock 6 1847 8 256 := by decide +kernel
  have b1473 : edgeBlock 6 1847 9 0 := joinBlocks grp45.2.2 b1472
  have b1474 : passed 7 1847 := fromEdges (by decide +kernel) b1473
  have b1475 : edgeBlock 7 379 0 0 := fromChild (p := 1847) (by decide +kernel) b1474
  have b1476 : edgeBlock 7 379 0 1 := by decide +kernel
  have b1477 : edgeBlock 7 379 1 0 := joinBlocks b1475 b1476
  have b1478 : edgeBlock 7 379 1 2 := by decide +kernel
  have b1479 : edgeBlock 7 379 2 0 := joinBlocks b1477 b1478
  have b1480 : edgeBlock 7 379 1 4 := by decide +kernel
  have b1481 : edgeBlock 7 379 0 6 := by decide +kernel
  have b1482 : edgeBlock 7 379 0 7 := by decide +kernel
  have b1483 : edgeBlock 7 379 1 6 := joinBlocks b1481 b1482
  have b1484 : edgeBlock 7 379 2 4 := joinBlocks b1480 b1483
  have b1485 : edgeBlock 7 379 3 0 := joinBlocks b1479 b1484
  have b1486 : edgeBlock 7 379 3 8 := by decide +kernel
  have b1487 : edgeBlock 7 379 4 0 := joinBlocks b1485 b1486
  have b1488 : edgeBlock 7 379 4 16 := by decide +kernel
  have b1489 : edgeBlock 7 379 5 0 := joinBlocks b1487 b1488
  have b1490 : edgeBlock 7 379 5 32 := by decide +kernel
  have b1491 : edgeBlock 7 379 6 0 := joinBlocks b1489 b1490
  have b1492 : edgeBlock 7 379 6 64 := by decide +kernel
  have b1493 : edgeBlock 7 379 7 0 := joinBlocks b1491 b1492
  have b1494 : edgeBlock 7 379 7 128 := by decide +kernel
  have b1495 : edgeBlock 7 379 8 0 := joinBlocks b1493 b1494
  have b1496 : edgeBlock 7 379 8 256 := by decide +kernel
  have b1497 : edgeBlock 7 379 9 0 := joinBlocks b1495 b1496
  have b1498 : passed 8 379 := fromEdges (by decide +kernel) b1497
  have b1499 : edgeBlock 8 89 0 0 := fromChild (p := 379) (by decide +kernel) b1498
  have b1500 : edgeBlock 8 89 0 1 := by decide +kernel
  have b1501 : edgeBlock 8 89 1 0 := joinBlocks b1499 b1500
  have b1502 : edgeBlock 8 89 1 2 := by decide +kernel
  have b1503 : edgeBlock 8 89 2 0 := joinBlocks b1501 b1502
  exact b1503

set_option maxHeartbeats 0 in
private theorem grp47 : seedBlock 3 32 ∧ seedBlock 0 40 ∧ edgeBlock 8 101 3 0 := by
  have b1504 : edgeBlock 8 89 2 4 := by decide +kernel
  have b1505 : edgeBlock 8 89 3 0 := joinBlocks grp46 b1504
  have b1506 : edgeBlock 8 89 3 8 := by decide +kernel
  have b1507 : edgeBlock 8 89 4 0 := joinBlocks b1505 b1506
  have b1508 : edgeBlock 8 89 4 16 := by decide +kernel
  have b1509 : edgeBlock 8 89 5 0 := joinBlocks b1507 b1508
  have b1510 : edgeBlock 8 89 5 32 := by decide +kernel
  have b1511 : edgeBlock 8 89 6 0 := joinBlocks b1509 b1510
  have b1512 : edgeBlock 8 89 6 64 := by decide +kernel
  have b1513 : edgeBlock 8 89 7 0 := joinBlocks b1511 b1512
  have b1514 : edgeBlock 8 89 7 128 := by decide +kernel
  have b1515 : edgeBlock 8 89 8 0 := joinBlocks b1513 b1514
  have b1516 : edgeBlock 8 89 8 256 := by decide +kernel
  have b1517 : edgeBlock 8 89 9 0 := joinBlocks b1515 b1516
  have b1518 : passed 9 89 := fromEdges (by decide +kernel) b1517
  have b1519 : seedBlock 0 35 := seedFromChild b1518
  have b1520 : seedBlock 1 34 := joinBlocks grp45.2.1 b1519
  have b1521 : seedBlock 2 32 := joinBlocks grp45.1 b1520
  have b1522 : seedBlock 1 36 := by decide +kernel
  have b1523 : seedBlock 0 38 := by decide +kernel
  have b1524 : edgeBlock 8 97 7 0 := by decide +kernel
  have b1525 : edgeBlock 8 97 7 128 := by decide +kernel
  have b1526 : edgeBlock 8 97 8 0 := joinBlocks b1524 b1525
  have b1527 : edgeBlock 8 97 8 256 := by decide +kernel
  have b1528 : edgeBlock 8 97 9 0 := joinBlocks b1526 b1527
  have b1529 : passed 9 97 := fromEdges (by decide +kernel) b1528
  have b1530 : seedBlock 0 39 := seedFromChild b1529
  have b1531 : seedBlock 1 38 := joinBlocks b1523 b1530
  have b1532 : seedBlock 2 36 := joinBlocks b1522 b1531
  have b1533 : seedBlock 3 32 := joinBlocks b1521 b1532
  have b1534 : seedBlock 0 40 := by decide +kernel
  have b1535 : edgeBlock 8 101 3 0 := by decide +kernel
  exact ⟨b1533, b1534, b1535⟩

set_option maxHeartbeats 0 in
private theorem grp48 : seedBlock 1 40 ∧ edgeBlock 8 103 1 0 := by
  have b1536 : edgeBlock 8 101 3 8 := by decide +kernel
  have b1537 : edgeBlock 8 101 4 0 := joinBlocks grp47.2.2 b1536
  have b1538 : edgeBlock 8 101 4 16 := by decide +kernel
  have b1539 : edgeBlock 8 101 5 0 := joinBlocks b1537 b1538
  have b1540 : edgeBlock 8 101 5 32 := by decide +kernel
  have b1541 : edgeBlock 8 101 6 0 := joinBlocks b1539 b1540
  have b1542 : edgeBlock 8 101 6 64 := by decide +kernel
  have b1543 : edgeBlock 8 101 7 0 := joinBlocks b1541 b1542
  have b1544 : edgeBlock 8 101 7 128 := by decide +kernel
  have b1545 : edgeBlock 8 101 8 0 := joinBlocks b1543 b1544
  have b1546 : edgeBlock 8 101 8 256 := by decide +kernel
  have b1547 : edgeBlock 8 101 9 0 := joinBlocks b1545 b1546
  have b1548 : passed 9 101 := fromEdges (by decide +kernel) b1547
  have b1549 : seedBlock 0 41 := seedFromChild b1548
  have b1550 : seedBlock 1 40 := joinBlocks grp47.2.1 b1549
  have b1551 : edgeBlock 8 103 0 0 := by decide +kernel
  have b1552 : edgeBlock 7 557 2 0 := by decide +kernel
  have b1553 : edgeBlock 7 557 2 4 := by decide +kernel
  have b1554 : edgeBlock 7 557 3 0 := joinBlocks b1552 b1553
  have b1555 : edgeBlock 7 557 3 8 := by decide +kernel
  have b1556 : edgeBlock 7 557 4 0 := joinBlocks b1554 b1555
  have b1557 : edgeBlock 7 557 4 16 := by decide +kernel
  have b1558 : edgeBlock 7 557 5 0 := joinBlocks b1556 b1557
  have b1559 : edgeBlock 7 557 5 32 := by decide +kernel
  have b1560 : edgeBlock 7 557 6 0 := joinBlocks b1558 b1559
  have b1561 : edgeBlock 7 557 6 64 := by decide +kernel
  have b1562 : edgeBlock 7 557 7 0 := joinBlocks b1560 b1561
  have b1563 : edgeBlock 7 557 7 128 := by decide +kernel
  have b1564 : edgeBlock 7 557 8 0 := joinBlocks b1562 b1563
  have b1565 : passed 8 557 := fromEdges (by decide +kernel) b1564
  have b1566 : edgeBlock 8 103 0 1 := fromChild (p := 557) (by decide +kernel) b1565
  have b1567 : edgeBlock 8 103 1 0 := joinBlocks b1551 b1566
  exact ⟨b1550, b1567⟩

set_option maxHeartbeats 0 in
private theorem grp49 : seedBlock 2 40 ∧ edgeBlock 8 107 7 0 := by
  have b1568 : edgeBlock 8 103 1 2 := by decide +kernel
  have b1569 : edgeBlock 8 103 2 0 := joinBlocks grp48.2 b1568
  have b1570 : edgeBlock 8 103 2 4 := by decide +kernel
  have b1571 : edgeBlock 8 103 3 0 := joinBlocks b1569 b1570
  have b1572 : edgeBlock 8 103 3 8 := by decide +kernel
  have b1573 : edgeBlock 8 103 4 0 := joinBlocks b1571 b1572
  have b1574 : edgeBlock 8 103 4 16 := by decide +kernel
  have b1575 : edgeBlock 8 103 5 0 := joinBlocks b1573 b1574
  have b1576 : edgeBlock 8 103 5 32 := by decide +kernel
  have b1577 : edgeBlock 8 103 6 0 := joinBlocks b1575 b1576
  have b1578 : edgeBlock 8 103 6 64 := by decide +kernel
  have b1579 : edgeBlock 8 103 7 0 := joinBlocks b1577 b1578
  have b1580 : edgeBlock 8 103 7 128 := by decide +kernel
  have b1581 : edgeBlock 8 103 8 0 := joinBlocks b1579 b1580
  have b1582 : edgeBlock 8 103 8 256 := by decide +kernel
  have b1583 : edgeBlock 8 103 9 0 := joinBlocks b1581 b1582
  have b1584 : passed 9 103 := fromEdges (by decide +kernel) b1583
  have b1585 : seedBlock 0 42 := seedFromChild b1584
  have b1586 : seedBlock 0 43 := by decide +kernel
  have b1587 : seedBlock 1 42 := joinBlocks b1585 b1586
  have b1588 : seedBlock 2 40 := joinBlocks grp48.1 b1587
  have b1589 : edgeBlock 8 107 2 0 := by decide +kernel
  have b1590 : edgeBlock 8 107 2 4 := by decide +kernel
  have b1591 : edgeBlock 8 107 3 0 := joinBlocks b1589 b1590
  have b1592 : edgeBlock 8 107 3 8 := by decide +kernel
  have b1593 : edgeBlock 8 107 4 0 := joinBlocks b1591 b1592
  have b1594 : edgeBlock 8 107 4 16 := by decide +kernel
  have b1595 : edgeBlock 8 107 5 0 := joinBlocks b1593 b1594
  have b1596 : edgeBlock 8 107 5 32 := by decide +kernel
  have b1597 : edgeBlock 8 107 6 0 := joinBlocks b1595 b1596
  have b1598 : edgeBlock 8 107 6 64 := by decide +kernel
  have b1599 : edgeBlock 8 107 7 0 := joinBlocks b1597 b1598
  exact ⟨b1588, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp50 : seedBlock 2 44 := by
  have b1600 : edgeBlock 8 107 7 128 := by decide +kernel
  have b1601 : edgeBlock 8 107 8 0 := joinBlocks grp49.2 b1600
  have b1602 : edgeBlock 8 107 8 256 := by decide +kernel
  have b1603 : edgeBlock 8 107 9 0 := joinBlocks b1601 b1602
  have b1604 : passed 9 107 := fromEdges (by decide +kernel) b1603
  have b1605 : seedBlock 0 44 := seedFromChild b1604
  have b1606 : edgeBlock 8 109 4 0 := by decide +kernel
  have b1607 : edgeBlock 8 109 4 16 := by decide +kernel
  have b1608 : edgeBlock 8 109 5 0 := joinBlocks b1606 b1607
  have b1609 : edgeBlock 8 109 5 32 := by decide +kernel
  have b1610 : edgeBlock 8 109 6 0 := joinBlocks b1608 b1609
  have b1611 : edgeBlock 8 109 6 64 := by decide +kernel
  have b1612 : edgeBlock 8 109 7 0 := joinBlocks b1610 b1611
  have b1613 : edgeBlock 8 109 7 128 := by decide +kernel
  have b1614 : edgeBlock 8 109 8 0 := joinBlocks b1612 b1613
  have b1615 : edgeBlock 8 109 8 256 := by decide +kernel
  have b1616 : edgeBlock 8 109 9 0 := joinBlocks b1614 b1615
  have b1617 : passed 9 109 := fromEdges (by decide +kernel) b1616
  have b1618 : seedBlock 0 45 := seedFromChild b1617
  have b1619 : seedBlock 1 44 := joinBlocks b1605 b1618
  have b1620 : seedBlock 0 46 := by decide +kernel
  have b1621 : edgeBlock 8 113 6 0 := by decide +kernel
  have b1622 : edgeBlock 8 113 6 64 := by decide +kernel
  have b1623 : edgeBlock 8 113 7 0 := joinBlocks b1621 b1622
  have b1624 : edgeBlock 8 113 7 128 := by decide +kernel
  have b1625 : edgeBlock 8 113 8 0 := joinBlocks b1623 b1624
  have b1626 : edgeBlock 8 113 8 256 := by decide +kernel
  have b1627 : edgeBlock 8 113 9 0 := joinBlocks b1625 b1626
  have b1628 : passed 9 113 := fromEdges (by decide +kernel) b1627
  have b1629 : seedBlock 0 47 := seedFromChild b1628
  have b1630 : seedBlock 1 46 := joinBlocks b1620 b1629
  have b1631 : seedBlock 2 44 := joinBlocks b1619 b1630
  exact b1631

set_option maxHeartbeats 0 in
private theorem grp51 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ seedBlock 2 56 ∧ edgeBlock 8 139 6 0 ∧ edgeBlock 8 139 6 64 := by
  have b1632 : seedBlock 3 40 := joinBlocks grp49.1 grp50
  have b1633 : seedBlock 4 32 := joinBlocks grp47.1 b1632
  have b1634 : seedBlock 3 48 := by decide +kernel
  have b1635 : edgeBlock 8 131 6 0 := by decide +kernel
  have b1636 : edgeBlock 8 131 6 64 := by decide +kernel
  have b1637 : edgeBlock 8 131 7 0 := joinBlocks b1635 b1636
  have b1638 : edgeBlock 8 131 7 128 := by decide +kernel
  have b1639 : edgeBlock 8 131 8 0 := joinBlocks b1637 b1638
  have b1640 : passed 9 131 := fromEdges (by decide +kernel) b1639
  have b1641 : seedBlock 0 56 := seedFromChild b1640
  have b1642 : seedBlock 0 57 := by decide +kernel
  have b1643 : seedBlock 1 56 := joinBlocks b1641 b1642
  have b1644 : seedBlock 0 58 := by decide +kernel
  have b1645 : edgeBlock 8 137 7 0 := by decide +kernel
  have b1646 : edgeBlock 8 137 7 128 := by decide +kernel
  have b1647 : edgeBlock 8 137 8 0 := joinBlocks b1645 b1646
  have b1648 : passed 9 137 := fromEdges (by decide +kernel) b1647
  have b1649 : seedBlock 0 59 := seedFromChild b1648
  have b1650 : seedBlock 1 58 := joinBlocks b1644 b1649
  have b1651 : seedBlock 2 56 := joinBlocks b1643 b1650
  have b1652 : edgeBlock 8 139 1 0 := by decide +kernel
  have b1653 : edgeBlock 8 139 1 2 := by decide +kernel
  have b1654 : edgeBlock 8 139 2 0 := joinBlocks b1652 b1653
  have b1655 : edgeBlock 8 139 2 4 := by decide +kernel
  have b1656 : edgeBlock 8 139 3 0 := joinBlocks b1654 b1655
  have b1657 : edgeBlock 8 139 3 8 := by decide +kernel
  have b1658 : edgeBlock 8 139 4 0 := joinBlocks b1656 b1657
  have b1659 : edgeBlock 8 139 4 16 := by decide +kernel
  have b1660 : edgeBlock 8 139 5 0 := joinBlocks b1658 b1659
  have b1661 : edgeBlock 8 139 5 32 := by decide +kernel
  have b1662 : edgeBlock 8 139 6 0 := joinBlocks b1660 b1661
  have b1663 : edgeBlock 8 139 6 64 := by decide +kernel
  exact ⟨b1633, b1634, b1651, b1662, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp52 : seedBlock 6 0 ∧ seedBlock 1 64 ∧ edgeBlock 8 151 1 0 ∧ edgeBlock 8 151 1 2 := by
  have b1664 : edgeBlock 8 139 7 0 := joinBlocks grp51.2.2.2.1 grp51.2.2.2.2
  have b1665 : edgeBlock 8 139 7 128 := by decide +kernel
  have b1666 : edgeBlock 8 139 8 0 := joinBlocks b1664 b1665
  have b1667 : passed 9 139 := fromEdges (by decide +kernel) b1666
  have b1668 : seedBlock 0 60 := seedFromChild b1667
  have b1669 : seedBlock 0 61 := by decide +kernel
  have b1670 : seedBlock 1 60 := joinBlocks b1668 b1669
  have b1671 : seedBlock 1 62 := by decide +kernel
  have b1672 : seedBlock 2 60 := joinBlocks b1670 b1671
  have b1673 : seedBlock 3 56 := joinBlocks grp51.2.2.1 b1672
  have b1674 : seedBlock 4 48 := joinBlocks grp51.2.1 b1673
  have b1675 : seedBlock 5 32 := joinBlocks grp51.1 b1674
  have b1676 : seedBlock 6 0 := joinBlocks grp44.1 b1675
  have b1677 : seedBlock 0 64 := by decide +kernel
  have b1678 : edgeBlock 8 149 2 0 := by decide +kernel
  have b1679 : edgeBlock 8 149 2 4 := by decide +kernel
  have b1680 : edgeBlock 8 149 3 0 := joinBlocks b1678 b1679
  have b1681 : edgeBlock 8 149 3 8 := by decide +kernel
  have b1682 : edgeBlock 8 149 4 0 := joinBlocks b1680 b1681
  have b1683 : edgeBlock 8 149 4 16 := by decide +kernel
  have b1684 : edgeBlock 8 149 5 0 := joinBlocks b1682 b1683
  have b1685 : edgeBlock 8 149 5 32 := by decide +kernel
  have b1686 : edgeBlock 8 149 6 0 := joinBlocks b1684 b1685
  have b1687 : edgeBlock 8 149 6 64 := by decide +kernel
  have b1688 : edgeBlock 8 149 7 0 := joinBlocks b1686 b1687
  have b1689 : edgeBlock 8 149 7 128 := by decide +kernel
  have b1690 : edgeBlock 8 149 8 0 := joinBlocks b1688 b1689
  have b1691 : passed 9 149 := fromEdges (by decide +kernel) b1690
  have b1692 : seedBlock 0 65 := seedFromChild b1691
  have b1693 : seedBlock 1 64 := joinBlocks b1677 b1692
  have b1694 : edgeBlock 8 151 1 0 := by decide +kernel
  have b1695 : edgeBlock 8 151 1 2 := by decide +kernel
  exact ⟨b1676, b1693, b1694, b1695⟩

set_option maxHeartbeats 0 in
private theorem grp53 : seedBlock 2 64 ∧ seedBlock 0 68 ∧ edgeBlock 8 157 0 0 := by
  have b1696 : edgeBlock 8 151 2 0 := joinBlocks grp52.2.2.1 grp52.2.2.2
  have b1697 : edgeBlock 8 151 2 4 := by decide +kernel
  have b1698 : edgeBlock 8 151 3 0 := joinBlocks b1696 b1697
  have b1699 : edgeBlock 8 151 3 8 := by decide +kernel
  have b1700 : edgeBlock 8 151 4 0 := joinBlocks b1698 b1699
  have b1701 : edgeBlock 8 151 4 16 := by decide +kernel
  have b1702 : edgeBlock 8 151 5 0 := joinBlocks b1700 b1701
  have b1703 : edgeBlock 8 151 5 32 := by decide +kernel
  have b1704 : edgeBlock 8 151 6 0 := joinBlocks b1702 b1703
  have b1705 : edgeBlock 8 151 6 64 := by decide +kernel
  have b1706 : edgeBlock 8 151 7 0 := joinBlocks b1704 b1705
  have b1707 : edgeBlock 8 151 7 128 := by decide +kernel
  have b1708 : edgeBlock 8 151 8 0 := joinBlocks b1706 b1707
  have b1709 : passed 9 151 := fromEdges (by decide +kernel) b1708
  have b1710 : seedBlock 0 66 := seedFromChild b1709
  have b1711 : seedBlock 0 67 := by decide +kernel
  have b1712 : seedBlock 1 66 := joinBlocks b1710 b1711
  have b1713 : seedBlock 2 64 := joinBlocks grp52.2.1 b1712
  have b1714 : seedBlock 0 68 := by decide +kernel
  have b1715 : edgeBlock 7 547 3 0 := by decide +kernel
  have b1716 : edgeBlock 7 547 3 8 := by decide +kernel
  have b1717 : edgeBlock 7 547 4 0 := joinBlocks b1715 b1716
  have b1718 : edgeBlock 7 547 4 16 := by decide +kernel
  have b1719 : edgeBlock 7 547 5 0 := joinBlocks b1717 b1718
  have b1720 : edgeBlock 7 547 5 32 := by decide +kernel
  have b1721 : edgeBlock 7 547 6 0 := joinBlocks b1719 b1720
  have b1722 : edgeBlock 7 547 6 64 := by decide +kernel
  have b1723 : edgeBlock 7 547 7 0 := joinBlocks b1721 b1722
  have b1724 : edgeBlock 7 547 7 128 := by decide +kernel
  have b1725 : edgeBlock 7 547 8 0 := joinBlocks b1723 b1724
  have b1726 : passed 8 547 := fromEdges (by decide +kernel) b1725
  have b1727 : edgeBlock 8 157 0 0 := fromChild (p := 547) (by decide +kernel) b1726
  exact ⟨b1713, b1714, b1727⟩

set_option maxHeartbeats 0 in
private theorem grp54 : seedBlock 3 64 ∧ edgeBlock 8 163 7 0 ∧ edgeBlock 8 163 7 128 := by
  have b1728 : edgeBlock 8 157 0 1 := by decide +kernel
  have b1729 : edgeBlock 8 157 1 0 := joinBlocks grp53.2.2 b1728
  have b1730 : edgeBlock 8 157 1 2 := by decide +kernel
  have b1731 : edgeBlock 8 157 2 0 := joinBlocks b1729 b1730
  have b1732 : edgeBlock 8 157 2 4 := by decide +kernel
  have b1733 : edgeBlock 8 157 3 0 := joinBlocks b1731 b1732
  have b1734 : edgeBlock 8 157 3 8 := by decide +kernel
  have b1735 : edgeBlock 8 157 4 0 := joinBlocks b1733 b1734
  have b1736 : edgeBlock 8 157 4 16 := by decide +kernel
  have b1737 : edgeBlock 8 157 5 0 := joinBlocks b1735 b1736
  have b1738 : edgeBlock 8 157 5 32 := by decide +kernel
  have b1739 : edgeBlock 8 157 6 0 := joinBlocks b1737 b1738
  have b1740 : edgeBlock 8 157 6 64 := by decide +kernel
  have b1741 : edgeBlock 8 157 7 0 := joinBlocks b1739 b1740
  have b1742 : edgeBlock 8 157 7 128 := by decide +kernel
  have b1743 : edgeBlock 8 157 8 0 := joinBlocks b1741 b1742
  have b1744 : passed 9 157 := fromEdges (by decide +kernel) b1743
  have b1745 : seedBlock 0 69 := seedFromChild b1744
  have b1746 : seedBlock 1 68 := joinBlocks grp53.2.1 b1745
  have b1747 : seedBlock 1 70 := by decide +kernel
  have b1748 : seedBlock 2 68 := joinBlocks b1746 b1747
  have b1749 : seedBlock 3 64 := joinBlocks grp53.1 b1748
  have b1750 : edgeBlock 8 163 3 0 := by decide +kernel
  have b1751 : edgeBlock 8 163 3 8 := by decide +kernel
  have b1752 : edgeBlock 8 163 4 0 := joinBlocks b1750 b1751
  have b1753 : edgeBlock 8 163 4 16 := by decide +kernel
  have b1754 : edgeBlock 8 163 5 0 := joinBlocks b1752 b1753
  have b1755 : edgeBlock 8 163 5 32 := by decide +kernel
  have b1756 : edgeBlock 8 163 6 0 := joinBlocks b1754 b1755
  have b1757 : edgeBlock 8 163 6 64 := by decide +kernel
  have b1758 : edgeBlock 8 163 7 0 := joinBlocks b1756 b1757
  have b1759 : edgeBlock 8 163 7 128 := by decide +kernel
  exact ⟨b1749, b1758, b1759⟩

set_option maxHeartbeats 0 in
private theorem grp55 : seedBlock 4 64 ∧ edgeBlock 8 179 2 0 ∧ edgeBlock 8 179 2 4 := by
  have b1760 : edgeBlock 8 163 8 0 := joinBlocks grp54.2.1 grp54.2.2
  have b1761 : passed 9 163 := fromEdges (by decide +kernel) b1760
  have b1762 : seedBlock 0 72 := seedFromChild b1761
  have b1763 : seedBlock 0 73 := by decide +kernel
  have b1764 : seedBlock 1 72 := joinBlocks b1762 b1763
  have b1765 : edgeBlock 8 167 4 0 := by decide +kernel
  have b1766 : edgeBlock 8 167 4 16 := by decide +kernel
  have b1767 : edgeBlock 8 167 5 0 := joinBlocks b1765 b1766
  have b1768 : edgeBlock 8 167 5 32 := by decide +kernel
  have b1769 : edgeBlock 8 167 6 0 := joinBlocks b1767 b1768
  have b1770 : edgeBlock 8 167 6 64 := by decide +kernel
  have b1771 : edgeBlock 8 167 7 0 := joinBlocks b1769 b1770
  have b1772 : edgeBlock 8 167 7 128 := by decide +kernel
  have b1773 : edgeBlock 8 167 8 0 := joinBlocks b1771 b1772
  have b1774 : passed 9 167 := fromEdges (by decide +kernel) b1773
  have b1775 : seedBlock 0 74 := seedFromChild b1774
  have b1776 : seedBlock 0 75 := by decide +kernel
  have b1777 : seedBlock 1 74 := joinBlocks b1775 b1776
  have b1778 : seedBlock 2 72 := joinBlocks b1764 b1777
  have b1779 : seedBlock 2 76 := by decide +kernel
  have b1780 : seedBlock 3 72 := joinBlocks b1778 b1779
  have b1781 : seedBlock 4 64 := joinBlocks grp54.1 b1780
  have b1782 : edgeBlock 7 1019 6 0 := by decide +kernel
  have b1783 : edgeBlock 7 1019 6 64 := by decide +kernel
  have b1784 : edgeBlock 7 1019 7 0 := joinBlocks b1782 b1783
  have b1785 : passed 8 1019 := fromEdges (by decide +kernel) b1784
  have b1786 : edgeBlock 8 179 0 0 := fromChild (p := 1019) (by decide +kernel) b1785
  have b1787 : edgeBlock 8 179 0 1 := by decide +kernel
  have b1788 : edgeBlock 8 179 1 0 := joinBlocks b1786 b1787
  have b1789 : edgeBlock 8 179 1 2 := by decide +kernel
  have b1790 : edgeBlock 8 179 2 0 := joinBlocks b1788 b1789
  have b1791 : edgeBlock 8 179 2 4 := by decide +kernel
  exact ⟨b1781, b1790, b1791⟩

set_option maxHeartbeats 0 in
private theorem grp56 : seedBlock 3 80 ∧ seedBlock 2 88 := by
  have b1792 : edgeBlock 8 179 3 0 := joinBlocks grp55.2.1 grp55.2.2
  have b1793 : edgeBlock 8 179 3 8 := by decide +kernel
  have b1794 : edgeBlock 8 179 4 0 := joinBlocks b1792 b1793
  have b1795 : edgeBlock 8 179 4 16 := by decide +kernel
  have b1796 : edgeBlock 8 179 5 0 := joinBlocks b1794 b1795
  have b1797 : edgeBlock 8 179 5 32 := by decide +kernel
  have b1798 : edgeBlock 8 179 6 0 := joinBlocks b1796 b1797
  have b1799 : edgeBlock 8 179 6 64 := by decide +kernel
  have b1800 : edgeBlock 8 179 7 0 := joinBlocks b1798 b1799
  have b1801 : edgeBlock 8 179 7 128 := by decide +kernel
  have b1802 : edgeBlock 8 179 8 0 := joinBlocks b1800 b1801
  have b1803 : passed 9 179 := fromEdges (by decide +kernel) b1802
  have b1804 : seedBlock 0 80 := seedFromChild b1803
  have b1805 : seedBlock 0 81 := by decide +kernel
  have b1806 : seedBlock 1 80 := joinBlocks b1804 b1805
  have b1807 : seedBlock 1 82 := by decide +kernel
  have b1808 : seedBlock 2 80 := joinBlocks b1806 b1807
  have b1809 : seedBlock 1 84 := by decide +kernel
  have b1810 : edgeBlock 8 191 6 0 := by decide +kernel
  have b1811 : edgeBlock 8 191 6 64 := by decide +kernel
  have b1812 : edgeBlock 8 191 7 0 := joinBlocks b1810 b1811
  have b1813 : edgeBlock 8 191 7 128 := by decide +kernel
  have b1814 : edgeBlock 8 191 8 0 := joinBlocks b1812 b1813
  have b1815 : passed 9 191 := fromEdges (by decide +kernel) b1814
  have b1816 : seedBlock 0 86 := seedFromChild b1815
  have b1817 : seedBlock 0 87 := by decide +kernel
  have b1818 : seedBlock 1 86 := joinBlocks b1816 b1817
  have b1819 : seedBlock 2 84 := joinBlocks b1809 b1818
  have b1820 : seedBlock 3 80 := joinBlocks b1808 b1819
  have b1821 : seedBlock 1 88 := by decide +kernel
  have b1822 : seedBlock 1 90 := by decide +kernel
  have b1823 : seedBlock 2 88 := joinBlocks b1821 b1822
  exact ⟨b1820, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp57 : seedBlock 7 0 ∧ seedBlock 4 128 ∧ seedBlock 2 144 ∧ seedBlock 2 148 := by
  have b1824 : seedBlock 2 92 := by decide +kernel
  have b1825 : seedBlock 3 88 := joinBlocks grp56.2 b1824
  have b1826 : seedBlock 4 80 := joinBlocks grp56.1 b1825
  have b1827 : seedBlock 5 64 := joinBlocks grp55.1 b1826
  have b1828 : seedBlock 3 96 := by decide +kernel
  have b1829 : seedBlock 0 104 := by decide +kernel
  have b1830 : seedBlock 0 105 := by decide +kernel
  have b1831 : seedBlock 1 104 := joinBlocks b1829 b1830
  have b1832 : seedBlock 1 106 := by decide +kernel
  have b1833 : seedBlock 2 104 := joinBlocks b1831 b1832
  have b1834 : seedBlock 1 108 := by decide +kernel
  have b1835 : seedBlock 0 110 := by decide +kernel
  have b1836 : seedBlock 0 111 := by decide +kernel
  have b1837 : seedBlock 1 110 := joinBlocks b1835 b1836
  have b1838 : seedBlock 2 108 := joinBlocks b1834 b1837
  have b1839 : seedBlock 3 104 := joinBlocks b1833 b1838
  have b1840 : seedBlock 4 96 := joinBlocks b1828 b1839
  have b1841 : seedBlock 3 112 := by decide +kernel
  have b1842 : seedBlock 3 120 := by decide +kernel
  have b1843 : seedBlock 4 112 := joinBlocks b1841 b1842
  have b1844 : seedBlock 5 96 := joinBlocks b1840 b1843
  have b1845 : seedBlock 6 64 := joinBlocks b1827 b1844
  have b1846 : seedBlock 7 0 := joinBlocks grp52.1 b1845
  have b1847 : seedBlock 2 128 := by decide +kernel
  have b1848 : seedBlock 2 132 := by decide +kernel
  have b1849 : seedBlock 3 128 := joinBlocks b1847 b1848
  have b1850 : seedBlock 3 136 := by decide +kernel
  have b1851 : seedBlock 4 128 := joinBlocks b1849 b1850
  have b1852 : seedBlock 1 144 := by decide +kernel
  have b1853 : seedBlock 1 146 := by decide +kernel
  have b1854 : seedBlock 2 144 := joinBlocks b1852 b1853
  have b1855 : seedBlock 2 148 := by decide +kernel
  exact ⟨b1846, b1851, b1854, b1855⟩

set_option maxHeartbeats 0 in
private theorem grp58 : seedBlock 6 128 ∧ seedBlock 5 192 ∧ seedBlock 4 224 ∧ seedBlock 3 240 ∧ seedBlock 3 248 := by
  have b1856 : seedBlock 3 144 := joinBlocks grp57.2.2.1 grp57.2.2.2
  have b1857 : seedBlock 3 152 := by decide +kernel
  have b1858 : seedBlock 4 144 := joinBlocks b1856 b1857
  have b1859 : seedBlock 5 128 := joinBlocks grp57.2.1 b1858
  have b1860 : seedBlock 2 160 := by decide +kernel
  have b1861 : seedBlock 1 164 := by decide +kernel
  have b1862 : seedBlock 1 166 := by decide +kernel
  have b1863 : seedBlock 2 164 := joinBlocks b1861 b1862
  have b1864 : seedBlock 3 160 := joinBlocks b1860 b1863
  have b1865 : seedBlock 3 168 := by decide +kernel
  have b1866 : seedBlock 4 160 := joinBlocks b1864 b1865
  have b1867 : seedBlock 2 176 := by decide +kernel
  have b1868 : seedBlock 1 180 := by decide +kernel
  have b1869 : seedBlock 1 182 := by decide +kernel
  have b1870 : seedBlock 2 180 := joinBlocks b1868 b1869
  have b1871 : seedBlock 3 176 := joinBlocks b1867 b1870
  have b1872 : seedBlock 2 184 := by decide +kernel
  have b1873 : seedBlock 2 188 := by decide +kernel
  have b1874 : seedBlock 3 184 := joinBlocks b1872 b1873
  have b1875 : seedBlock 4 176 := joinBlocks b1871 b1874
  have b1876 : seedBlock 5 160 := joinBlocks b1866 b1875
  have b1877 : seedBlock 6 128 := joinBlocks b1859 b1876
  have b1878 : seedBlock 3 192 := by decide +kernel
  have b1879 : seedBlock 3 200 := by decide +kernel
  have b1880 : seedBlock 4 192 := joinBlocks b1878 b1879
  have b1881 : seedBlock 3 208 := by decide +kernel
  have b1882 : seedBlock 3 216 := by decide +kernel
  have b1883 : seedBlock 4 208 := joinBlocks b1881 b1882
  have b1884 : seedBlock 5 192 := joinBlocks b1880 b1883
  have b1885 : seedBlock 4 224 := by decide +kernel
  have b1886 : seedBlock 3 240 := by decide +kernel
  have b1887 : seedBlock 3 248 := by decide +kernel
  exact ⟨b1877, b1884, b1885, b1886, b1887⟩

set_option maxHeartbeats 0 in
private theorem grp59 : seedBlock 8 0 ∧ seedBlock 7 256 ∧ seedBlock 6 384 ∧ seedBlock 6 448 := by
  have b1888 : seedBlock 4 240 := joinBlocks grp58.2.2.2.1 grp58.2.2.2.2
  have b1889 : seedBlock 5 224 := joinBlocks grp58.2.2.1 b1888
  have b1890 : seedBlock 6 192 := joinBlocks grp58.2.1 b1889
  have b1891 : seedBlock 7 128 := joinBlocks grp58.1 b1890
  have b1892 : seedBlock 8 0 := joinBlocks grp57.1 b1891
  have b1893 : seedBlock 4 256 := by decide +kernel
  have b1894 : seedBlock 3 272 := by decide +kernel
  have b1895 : seedBlock 3 280 := by decide +kernel
  have b1896 : seedBlock 4 272 := joinBlocks b1894 b1895
  have b1897 : seedBlock 5 256 := joinBlocks b1893 b1896
  have b1898 : seedBlock 3 288 := by decide +kernel
  have b1899 : seedBlock 3 296 := by decide +kernel
  have b1900 : seedBlock 4 288 := joinBlocks b1898 b1899
  have b1901 : seedBlock 4 304 := by decide +kernel
  have b1902 : seedBlock 5 288 := joinBlocks b1900 b1901
  have b1903 : seedBlock 6 256 := joinBlocks b1897 b1902
  have b1904 : seedBlock 4 320 := by decide +kernel
  have b1905 : seedBlock 4 336 := by decide +kernel
  have b1906 : seedBlock 5 320 := joinBlocks b1904 b1905
  have b1907 : seedBlock 4 352 := by decide +kernel
  have b1908 : seedBlock 4 368 := by decide +kernel
  have b1909 : seedBlock 5 352 := joinBlocks b1907 b1908
  have b1910 : seedBlock 6 320 := joinBlocks b1906 b1909
  have b1911 : seedBlock 7 256 := joinBlocks b1903 b1910
  have b1912 : seedBlock 4 384 := by decide +kernel
  have b1913 : seedBlock 4 400 := by decide +kernel
  have b1914 : seedBlock 5 384 := joinBlocks b1912 b1913
  have b1915 : seedBlock 5 416 := by decide +kernel
  have b1916 : seedBlock 6 384 := joinBlocks b1914 b1915
  have b1917 : seedBlock 5 448 := by decide +kernel
  have b1918 : seedBlock 5 480 := by decide +kernel
  have b1919 : seedBlock 6 448 := joinBlocks b1917 b1918
  exact ⟨b1892, b1911, b1916, b1919⟩

set_option maxHeartbeats 0 in
private theorem grp60 : seedBlock 10 0 ∧ seedBlock 9 1024 := by
  have b1920 : seedBlock 7 384 := joinBlocks grp59.2.2.1 grp59.2.2.2
  have b1921 : seedBlock 8 256 := joinBlocks grp59.2.1 b1920
  have b1922 : seedBlock 9 0 := joinBlocks grp59.1 b1921
  have b1923 : seedBlock 5 512 := by decide +kernel
  have b1924 : seedBlock 5 544 := by decide +kernel
  have b1925 : seedBlock 6 512 := joinBlocks b1923 b1924
  have b1926 : seedBlock 5 576 := by decide +kernel
  have b1927 : seedBlock 5 608 := by decide +kernel
  have b1928 : seedBlock 6 576 := joinBlocks b1926 b1927
  have b1929 : seedBlock 7 512 := joinBlocks b1925 b1928
  have b1930 : seedBlock 6 640 := by decide +kernel
  have b1931 : seedBlock 5 704 := by decide +kernel
  have b1932 : seedBlock 5 736 := by decide +kernel
  have b1933 : seedBlock 6 704 := joinBlocks b1931 b1932
  have b1934 : seedBlock 7 640 := joinBlocks b1930 b1933
  have b1935 : seedBlock 8 512 := joinBlocks b1929 b1934
  have b1936 : seedBlock 6 768 := by decide +kernel
  have b1937 : seedBlock 6 832 := by decide +kernel
  have b1938 : seedBlock 7 768 := joinBlocks b1936 b1937
  have b1939 : seedBlock 7 896 := by decide +kernel
  have b1940 : seedBlock 8 768 := joinBlocks b1938 b1939
  have b1941 : seedBlock 9 512 := joinBlocks b1935 b1940
  have b1942 : seedBlock 10 0 := joinBlocks b1922 b1941
  have b1943 : seedBlock 6 1024 := by decide +kernel
  have b1944 : seedBlock 6 1088 := by decide +kernel
  have b1945 : seedBlock 7 1024 := joinBlocks b1943 b1944
  have b1946 : seedBlock 7 1152 := by decide +kernel
  have b1947 : seedBlock 8 1024 := joinBlocks b1945 b1946
  have b1948 : seedBlock 7 1280 := by decide +kernel
  have b1949 : seedBlock 7 1408 := by decide +kernel
  have b1950 : seedBlock 8 1280 := joinBlocks b1948 b1949
  have b1951 : seedBlock 9 1024 := joinBlocks b1947 b1950
  exact ⟨b1942, b1951⟩

set_option maxHeartbeats 0 in
private theorem grp61 : seedBlock 13 0 := by
  have b1952 : seedBlock 8 1536 := by decide +kernel
  have b1953 : seedBlock 8 1792 := by decide +kernel
  have b1954 : seedBlock 9 1536 := joinBlocks b1952 b1953
  have b1955 : seedBlock 10 1024 := joinBlocks grp60.2 b1954
  have b1956 : seedBlock 11 0 := joinBlocks grp60.1 b1955
  have b1957 : seedBlock 8 2048 := by decide +kernel
  have b1958 : seedBlock 8 2304 := by decide +kernel
  have b1959 : seedBlock 9 2048 := joinBlocks b1957 b1958
  have b1960 : seedBlock 8 2560 := by decide +kernel
  have b1961 : seedBlock 8 2816 := by decide +kernel
  have b1962 : seedBlock 9 2560 := joinBlocks b1960 b1961
  have b1963 : seedBlock 10 2048 := joinBlocks b1959 b1962
  have b1964 : seedBlock 9 3072 := by decide +kernel
  have b1965 : seedBlock 9 3584 := by decide +kernel
  have b1966 : seedBlock 10 3072 := joinBlocks b1964 b1965
  have b1967 : seedBlock 11 2048 := joinBlocks b1963 b1966
  have b1968 : seedBlock 12 0 := joinBlocks b1956 b1967
  have b1969 : seedBlock 9 4096 := by decide +kernel
  have b1970 : seedBlock 9 4608 := by decide +kernel
  have b1971 : seedBlock 10 4096 := joinBlocks b1969 b1970
  have b1972 : seedBlock 9 5120 := by decide +kernel
  have b1973 : seedBlock 9 5632 := by decide +kernel
  have b1974 : seedBlock 10 5120 := joinBlocks b1972 b1973
  have b1975 : seedBlock 11 4096 := joinBlocks b1971 b1974
  have b1976 : seedBlock 9 6144 := by decide +kernel
  have b1977 : seedBlock 9 6656 := by decide +kernel
  have b1978 : seedBlock 10 6144 := joinBlocks b1976 b1977
  have b1979 : seedBlock 10 7168 := by decide +kernel
  have b1980 : seedBlock 11 6144 := joinBlocks b1978 b1979
  have b1981 : seedBlock 12 4096 := joinBlocks b1975 b1980
  have b1982 : seedBlock 13 0 := joinBlocks b1968 b1981
  exact b1982

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 9) : passed 9 q :=
  seed_of_blocks grp61 q hp ho lo hi

end A235146Index10

/-!
# Least input of preperiod ten in OEIS A235145

The certified orbit reaches depth ten at 2,181,602,389. Any earlier input with
depth greater than nine would have a prime factor generating a nine-edge inverse
chain. The finite search enumerates these chains using the cofactor bound of
five. Every surviving terminal prime has a checked bound of depth nine.
-/

namespace A235146Index10
open A235146Bridge A235146Chain OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 2181602389) : A235145 k ≤ 9 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 2181602388
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse leaf
    (fun n h => A235146WideReverse.reverse_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 40))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index10Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 10} 2181602389 := by
  refine ⟨A235146RecordOrbits.N2181602389.preperiod, ?_⟩
  intro k hk
  change A235145 k = 10 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega

end A235146Index10
