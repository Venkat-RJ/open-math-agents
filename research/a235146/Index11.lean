import OMAStatements.S_oeis_a235146

/-! The least initial value of preperiod eleven in OEIS A235145 is 11861710717.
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

namespace N11861710717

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

private theorem p17 : Nat.Prime 17 := by norm_num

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

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p671467 : Nat.Prime 671467 :=
  lucas 671467 2 [2, 3, 17, 29, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p29 (primeCons p227 primeNil)))))

private theorem p4973 : Nat.Prime 4973 := by norm_num

private theorem p5967601 : Nat.Prime 5967601 :=
  lucas 5967601 11 [2, 2, 2, 2, 3, 5, 5, 4973] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p4973 primeNil))))))))

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p1559 : Nat.Prime 1559 := by norm_num

private theorem p67370627 : Nat.Prime 67370627 :=
  lucas 67370627 2 [2, 17, 31, 41, 1559] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p31 (primeCons p41 (primeCons p1559 primeNil)))))

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p1239397 : Nat.Prime 1239397 :=
  lucas 1239397 2 [2, 2, 3, 179, 577] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p179 (primeCons p577 primeNil)))))

private theorem p42139499 : Nat.Prime 42139499 :=
  lucas 42139499 2 [2, 17, 1239397] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p1239397 primeNil)))

private theorem p505673989 : Nat.Prime 505673989 :=
  lucas 505673989 10 [2, 2, 3, 42139499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p42139499 primeNil))))

private theorem p383 : Nat.Prime 383 := by norm_num

private theorem p2161 : Nat.Prime 2161 := by norm_num

private theorem p2562444649 : Nat.Prime 2562444649 :=
  lucas 2562444649 11 [2, 2, 2, 3, 3, 43, 383, 2161] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p43 (primeCons p383 (primeCons p2161 primeNil))))))))

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p947 : Nat.Prime 947 := by norm_num

private theorem p79549 : Nat.Prime 79549 :=
  lucas 79549 2 [2, 2, 3, 7, 947] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p947 primeNil)))))

private theorem p52025047 : Nat.Prime 52025047 :=
  lucas 52025047 3 [2, 3, 109, 79549] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p109 (primeCons p79549 primeNil))))

private theorem p11861710717 : Nat.Prime 11861710717 :=
  lucas 11861710717 2 [2, 2, 3, 19, 52025047] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p19 (primeCons p52025047 primeNil)))))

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

private theorem mapped17 : A235027 17 = 17 := by
  rw [A235146Bridge.map_prime p17, if_neg (by decide)]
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

private theorem mapped5967601 : A235027 5967601 = 4700269 := by
  rw [A235146Bridge.map_prime p5967601, if_neg (by decide)]
  decide

private theorem mapped67370627 : A235027 67370627 = 101449217 := by
  rw [A235146Bridge.map_prime p67370627, if_neg (by decide)]
  decide

private theorem mapped505673989 : A235027 505673989 = 336853135 := by
  rw [A235146Bridge.map_prime p505673989, if_neg (by decide)]
  decide

private theorem mapped2562444649 : A235027 2562444649 = 2528369945 := by
  rw [A235146Bridge.map_prime p2562444649, if_neg (by decide)]
  decide

private theorem mapped11861710717 : A235027 11861710717 = 12812223245 := by
  rw [A235146Bridge.map_prime p11861710717, if_neg (by decide)]
  decide

private theorem step0 : A235027 11861710717 = 12812223245 := by
  exact mapped11861710717

private theorem step1 : A235027 12812223245 = 12641849725 := by
  change A235027 (5*2562444649) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped2562444649]

private theorem step2 : A235027 12641849725 = 8421328375 := by
  change A235027 (5*5*505673989) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped505673989]

private theorem step3 : A235027 8421328375 = 12681152125 := by
  change A235027 (5*5*5*67370627) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped67370627]

private theorem step4 : A235027 12681152125 = 9988071625 := by
  change A235027 (5*5*5*17*5967601) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped17, mapped5967601]

private theorem step5 : A235027 9988071625 = 13129106375 := by
  change A235027 (5*5*5*7*17*671467) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped17, mapped671467]

private theorem step6 : A235027 13129106375 = 24416494375 := by
  change A235027 (5*5*5*7*11*17*80239) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped17, mapped80239]

private theorem step7 : A235027 24416494375 = 17307434375 := by
  change A235027 (5*5*5*5*7*13*17*25253) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped17, mapped25253]

private theorem step8 : A235027 17307434375 = 34812334375 := by
  change A235027 (5*5*5*5*5*7*11*17*4231) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped17, mapped4231]

private theorem step9 : A235027 34812334375 = 45508203125 := by
  change A235027 (5*5*5*5*5*7*13*17*19*379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped17, mapped19, mapped379]

private theorem step10 : A235027 45508203125 = 46530859375 := by
  change A235027 (5*5*5*5*5*5*5*5*7*11*17*89) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped17, mapped89]

private theorem step11 : A235027 46530859375 = 46530859375 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*13*17) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13, mapped17]

private theorem step12 : A235027 46530859375 = 46530859375 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*13*17) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13, mapped17]

theorem preperiod : A235145 11861710717 = 11 := by
  have h0 : A235027^[0] 11861710717 = 11861710717 := rfl
  have h1 : A235027^[1] 11861710717 = 12812223245 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 11861710717 = 12641849725 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 11861710717 = 8421328375 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 11861710717 = 12681152125 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 11861710717 = 9988071625 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 11861710717 = 13129106375 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 11861710717 = 24416494375 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 11861710717 = 17307434375 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 11861710717 = 34812334375 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 11861710717 = 45508203125 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 11861710717 = 46530859375 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 11861710717 = 46530859375 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  have h13 : A235027^[13] 11861710717 = 46530859375 := by
    rw [show 13 = 12+1 by rfl, iterate_succ_apply', h12, step12]
  apply A235146Orbit.exact_preperiod (d := 10)
  · exact h13.trans h11.symm
  · change A235027^[12] 11861710717 ≠ A235027^[10] 11861710717
    rw [h12, h10]
    decide

theorem transformed : A056539 11861710717 = 12812223245 := by decide

end N11861710717

end A235146RecordOrbits

namespace A235146Index11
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

/-- After removing r nonlinear prime-factor steps from a 34-bit input,
the next composite reversal has at most 34-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 11861710716 else (2^(36-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(34-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index11

namespace A235146Index11
open A235146WideReverse

def candidates : List ℕ := [
  1140482303, 2235417139, 2257186511, 4806186571, 4811633279,
  5000971343, 5184668353, 5469235559, 5849891213, 6343504823,
  6431351579, 6585880603, 6724467823, 6753982181, 6831995627,
  7175514193, 7789465601, 7859102287, 7908578591, 8296448561,
  8353267733, 8596851947, 8686657241, 8701585367, 8874327727,
  9197825909, 9306186917, 9384705787, 9412839071, 9502871101,
  9506222459, 9721068559, 9726116051, 9857740279, 9932041099,
  9961203067, 9974874643, 9987993329, 10021384297, 10093665979,
  10344755539, 10418537149, 10438309733, 10505681237, 10605269533,
  10793469527, 10823566339, 11073980317, 11094488359, 11174039663,
  11174797397, 11404179931, 11426439131, 11498507791, 11743147901,
  11765337743]

def leaf (p : ℕ) : Bool := candidates.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 10 || !possible p || scan A235146WideReverse.reverse leaf 10 p

end A235146Index11

namespace A235146Index11
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(34-2*r)-1)/q - 3)/2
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

theorem seedFromChild {i : ℕ} (child : passed 10 (2*i+19)) : seedBlock 0 i := by
  change scan reverse leaf 10 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(34-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 13 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 10) : passed 10 q := by
  have small : q ≤ 13107 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 13) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Index11

namespace A235146Index11
open A235146Enumeration (of_allBefore)

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 10) :
    cap r < 2^(34-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 10) :
    cap (r+1) = (2^(34-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^34, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 10 →
      scan rev leaf 10 q = true)
    {p : ℕ} (chain : UpChain 10 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 10) (hpbound : p ≤ cap (10-d)) :
      scan rev leaf (10-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 10-(d+1)
      have hrlt : r < 10 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(34-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(34-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 10-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(34-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(34-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index11

/-!
The terminal reverse-search frontier contains 56 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 10`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index11Leaves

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

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p293 : Nat.Prime 293 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p661 : Nat.Prime 661 := by norm_num

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1097 : Nat.Prime 1097 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p1483 : Nat.Prime 1483 := by norm_num

private theorem p1487 : Nat.Prime 1487 := by norm_num

private theorem p1693 : Nat.Prime 1693 := by norm_num

private theorem p1867 : Nat.Prime 1867 := by norm_num

private theorem p1949 : Nat.Prime 1949 := by norm_num

private theorem p2287 : Nat.Prime 2287 := by norm_num

private theorem p2647 : Nat.Prime 2647 := by norm_num

private theorem p4073 : Nat.Prime 4073 := by norm_num

private theorem p4139 : Nat.Prime 4139 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4861 : Nat.Prime 4861 := by norm_num

private theorem p5197 : Nat.Prime 5197 := by norm_num

private theorem p5701 : Nat.Prime 5701 := by norm_num

private theorem p6011 : Nat.Prime 6011 := by norm_num

private theorem p6121 : Nat.Prime 6121 := by norm_num

private theorem p6899 : Nat.Prime 6899 := by norm_num

private theorem p7127 : Nat.Prime 7127 := by norm_num

private theorem p7547 : Nat.Prime 7547 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p8287 : Nat.Prime 8287 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p11779 : Nat.Prime 11779 :=
  lucas 11779 2 [2, 3, 13, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p151 primeNil))))

private theorem p5903 : Nat.Prime 5903 := by norm_num

private theorem p11807 : Nat.Prime 11807 :=
  lucas 11807 5 [2, 5903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5903 primeNil))

private theorem p3067 : Nat.Prime 3067 := by norm_num

private theorem p12269 : Nat.Prime 12269 :=
  lucas 12269 2 [2, 2, 3067] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3067 primeNil)))

private theorem p15139 : Nat.Prime 15139 :=
  lucas 15139 2 [2, 3, 3, 29, 29] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p29 primeNil)))))

private theorem p15901 : Nat.Prime 15901 :=
  lucas 15901 10 [2, 2, 3, 5, 5, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p53 primeNil))))))

private theorem p16001 : Nat.Prime 16001 :=
  lucas 16001 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 primeNil))))))))))

private theorem p16931 : Nat.Prime 16931 :=
  lucas 16931 2 [2, 5, 1693] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1693 primeNil)))

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p17359 : Nat.Prime 17359 :=
  lucas 17359 3 [2, 3, 11, 263] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p263 primeNil))))

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 :=
  lucas 17989 2 [2, 2, 3, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1499 primeNil))))

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p21493 : Nat.Prime 21493 :=
  lucas 21493 2 [2, 2, 3, 3, 3, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p199 primeNil))))))

private theorem p22501 : Nat.Prime 22501 :=
  lucas 22501 2 [2, 2, 3, 3, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p5 primeNil))))))))

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p22777 : Nat.Prime 22777 :=
  lucas 22777 7 [2, 2, 2, 3, 13, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p73 primeNil))))))

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p23899 : Nat.Prime 23899 :=
  lucas 23899 2 [2, 3, 7, 569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p569 primeNil))))

private theorem p25121 : Nat.Prime 25121 :=
  lucas 25121 3 [2, 2, 2, 2, 2, 5, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p157 primeNil)))))))

private theorem p2333 : Nat.Prime 2333 := by norm_num

private theorem p27997 : Nat.Prime 27997 :=
  lucas 27997 5 [2, 2, 3, 2333] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p2333 primeNil))))

private theorem p1571 : Nat.Prime 1571 := by norm_num

private theorem p28279 : Nat.Prime 28279 :=
  lucas 28279 3 [2, 3, 3, 1571] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1571 primeNil))))

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p36697 : Nat.Prime 36697 :=
  lucas 36697 5 [2, 2, 2, 3, 11, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p139 primeNil))))))

private theorem p40627 : Nat.Prime 40627 :=
  lucas 40627 2 [2, 3, 3, 37, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p37 (primeCons p61 primeNil)))))

private theorem p47653 : Nat.Prime 47653 :=
  lucas 47653 13 [2, 2, 3, 11, 19, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p19 (primeCons p19 primeNil))))))

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p79349 : Nat.Prime 79349 :=
  lucas 79349 2 [2, 2, 83, 239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p83 (primeCons p239 primeNil))))

private theorem p1087 : Nat.Prime 1087 := by norm_num

private theorem p91309 : Nat.Prime 91309 :=
  lucas 91309 10 [2, 2, 3, 7, 1087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p1087 primeNil)))))

private theorem p9157 : Nat.Prime 9157 := by norm_num

private theorem p91571 : Nat.Prime 91571 :=
  lucas 91571 2 [2, 5, 9157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p9157 primeNil)))

private theorem p48761 : Nat.Prime 48761 :=
  lucas 48761 3 [2, 2, 2, 5, 23, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p23 (primeCons p53 primeNil))))))

private theorem p97523 : Nat.Prime 97523 :=
  lucas 97523 2 [2, 48761] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p48761 primeNil))

private theorem p911 : Nat.Prime 911 := by norm_num

private theorem p98389 : Nat.Prime 98389 :=
  lucas 98389 2 [2, 2, 3, 3, 3, 911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p911 primeNil))))))

private theorem p1523 : Nat.Prime 1523 := by norm_num

private theorem p100519 : Nat.Prime 100519 :=
  lucas 100519 6 [2, 3, 11, 1523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p1523 primeNil))))

private theorem p647 : Nat.Prime 647 := by norm_num

private theorem p106109 : Nat.Prime 106109 :=
  lucas 106109 2 [2, 2, 41, 647] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p41 (primeCons p647 primeNil))))

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p161047 : Nat.Prime 161047 :=
  lucas 161047 5 [2, 3, 3, 23, 389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p389 primeNil)))))

private theorem p5569 : Nat.Prime 5569 := by norm_num

private theorem p167071 : Nat.Prime 167071 :=
  lucas 167071 3 [2, 3, 5, 5569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5569 primeNil))))

private theorem p3229 : Nat.Prime 3229 := by norm_num

private theorem p193741 : Nat.Prime 193741 :=
  lucas 193741 2 [2, 2, 3, 5, 3229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p3229 primeNil)))))

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p63793 : Nat.Prime 63793 :=
  lucas 63793 5 [2, 2, 2, 2, 3, 3, 443] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p443 primeNil)))))))

private theorem p255173 : Nat.Prime 255173 :=
  lucas 255173 2 [2, 2, 63793] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p63793 primeNil)))

private theorem p19739 : Nat.Prime 19739 :=
  lucas 19739 2 [2, 71, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p71 (primeCons p139 primeNil)))

private theorem p276347 : Nat.Prime 276347 :=
  lucas 276347 5 [2, 7, 19739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p19739 primeNil)))

private theorem p337021 : Nat.Prime 337021 :=
  lucas 337021 10 [2, 2, 3, 5, 41, 137] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p41 (primeCons p137 primeNil))))))

private theorem p2113 : Nat.Prime 2113 := by norm_num

private theorem p388793 : Nat.Prime 388793 :=
  lucas 388793 3 [2, 2, 2, 23, 2113] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p2113 primeNil)))))

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p399023 : Nat.Prime 399023 :=
  lucas 399023 5 [2, 13, 103, 149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p103 (primeCons p149 primeNil))))

private theorem p12577 : Nat.Prime 12577 :=
  lucas 12577 10 [2, 2, 2, 2, 2, 3, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p131 primeNil)))))))

private theorem p427619 : Nat.Prime 427619 :=
  lucas 427619 2 [2, 17, 12577] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p12577 primeNil)))

private theorem p3643 : Nat.Prime 3643 := by norm_num

private theorem p87433 : Nat.Prime 87433 :=
  lucas 87433 5 [2, 2, 2, 3, 3643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3643 primeNil)))))

private theorem p524599 : Nat.Prime 524599 :=
  lucas 524599 3 [2, 3, 87433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p87433 primeNil)))

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p842209 : Nat.Prime 842209 :=
  lucas 842209 17 [2, 2, 2, 2, 2, 3, 31, 283] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p283 primeNil))))))))

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p2460877 : Nat.Prime 2460877 :=
  lucas 2460877 2 [2, 2, 3, 11, 103, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p103 (primeCons p181 primeNil))))))

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p708823 : Nat.Prime 708823 :=
  lucas 708823 5 [2, 3, 3, 53, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p53 (primeCons p743 primeNil)))))

private theorem p2835293 : Nat.Prime 2835293 :=
  lucas 2835293 2 [2, 2, 708823] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p708823 primeNil)))

private theorem p6273767 : Nat.Prime 6273767 :=
  lucas 6273767 5 [2, 73, 97, 443] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p73 (primeCons p97 (primeCons p443 primeNil))))

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p9112091 : Nat.Prime 9112091 :=
  lucas 9112091 2 [2, 5, 13, 29, 2417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p29 (primeCons p2417 primeNil)))))

private theorem p413911 : Nat.Prime 413911 :=
  lucas 413911 3 [2, 3, 3, 3, 3, 5, 7, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p73 primeNil))))))))

private theorem p12417331 : Nat.Prime 12417331 :=
  lucas 12417331 2 [2, 3, 5, 413911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p413911 primeNil))))

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p57413 : Nat.Prime 57413 :=
  lucas 57413 2 [2, 2, 31, 463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p463 primeNil))))

private theorem p344479 : Nat.Prime 344479 :=
  lucas 344479 6 [2, 3, 57413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p57413 primeNil)))

private theorem p14468119 : Nat.Prime 14468119 :=
  lucas 14468119 3 [2, 3, 7, 344479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p344479 primeNil))))

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p18252859 : Nat.Prime 18252859 :=
  lucas 18252859 2 [2, 3, 13, 241, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p241 (primeCons p971 primeNil)))))

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p26017 : Nat.Prime 26017 :=
  lucas 26017 5 [2, 2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p271 primeNil)))))))

private theorem p24664117 : Nat.Prime 24664117 :=
  lucas 24664117 2 [2, 2, 3, 79, 26017] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p26017 primeNil)))))

private theorem p997 : Nat.Prime 997 := by norm_num

private theorem p28522177 : Nat.Prime 28522177 :=
  lucas 28522177 11 [2, 2, 2, 2, 2, 2, 3, 149, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p149 (primeCons p997 primeNil)))))))))

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p37920193 : Nat.Prime 37920193 :=
  lucas 37920193 7 [2, 2, 2, 2, 2, 2, 3, 23, 31, 277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p23 (primeCons p31 (primeCons p277 primeNil))))))))))

private theorem p1091 : Nat.Prime 1091 := by norm_num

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

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p69850243 : Nat.Prime 69850243 :=
  lucas 69850243 2 [2, 3, 3, 3, 7, 11, 107, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p11 (primeCons p107 (primeCons p157 primeNil))))))))

private theorem p195413 : Nat.Prime 195413 :=
  lucas 195413 2 [2, 2, 7, 7, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p997 primeNil)))))

private theorem p37910123 : Nat.Prime 37910123 :=
  lucas 37910123 2 [2, 97, 195413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p97 (primeCons p195413 primeNil)))

private theorem p75820247 : Nat.Prime 75820247 :=
  lucas 75820247 5 [2, 37910123] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p37910123 primeNil))

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p1447 : Nat.Prime 1447 := by norm_num

private theorem p96404929 : Nat.Prime 96404929 :=
  lucas 96404929 7 [2, 2, 2, 2, 2, 2, 3, 347, 1447] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p347 (primeCons p1447 primeNil)))))))))

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p183871 : Nat.Prime 183871 :=
  lucas 183871 7 [2, 3, 3, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p227 primeNil)))))))

private theorem p119883893 : Nat.Prime 119883893 :=
  lucas 119883893 2 [2, 2, 163, 183871] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p163 (primeCons p183871 primeNil))))

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p2203 : Nat.Prime 2203 := by norm_num

private theorem p762239 : Nat.Prime 762239 :=
  lucas 762239 7 [2, 173, 2203] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p173 (primeCons p2203 primeNil)))

private theorem p123482719 : Nat.Prime 123482719 :=
  lucas 123482719 6 [2, 3, 3, 3, 3, 762239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p762239 primeNil))))))

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p377231 : Nat.Prime 377231 :=
  lucas 377231 14 [2, 5, 7, 17, 317] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p17 (primeCons p317 primeNil)))))

private theorem p154664711 : Nat.Prime 154664711 :=
  lucas 154664711 13 [2, 5, 41, 377231] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p41 (primeCons p377231 primeNil))))

private theorem p3253 : Nat.Prime 3253 := by norm_num

private theorem p32531 : Nat.Prime 32531 :=
  lucas 32531 2 [2, 5, 3253] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p3253 primeNil)))

private theorem p160052521 : Nat.Prime 160052521 :=
  lucas 160052521 7 [2, 2, 2, 3, 5, 41, 32531] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p41 (primeCons p32531 primeNil)))))))

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p237020351 : Nat.Prime 237020351 :=
  lucas 237020351 7 [2, 5, 5, 7, 7, 89, 1087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p89 (primeCons p1087 primeNil)))))))

private theorem p527207 : Nat.Prime 527207 :=
  lucas 527207 5 [2, 23, 73, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p23 (primeCons p73 (primeCons p157 primeNil))))

private theorem p292072679 : Nat.Prime 292072679 :=
  lucas 292072679 13 [2, 277, 527207] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p277 (primeCons p527207 primeNil)))

private theorem p1495009 : Nat.Prime 1495009 :=
  lucas 1495009 7 [2, 2, 2, 2, 2, 3, 3, 29, 179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p179 primeNil)))))))))

private theorem p304981837 : Nat.Prime 304981837 :=
  lucas 304981837 2 [2, 2, 3, 17, 1495009] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p1495009 primeNil)))))

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p9371 : Nat.Prime 9371 := by norm_num

private theorem p18743 : Nat.Prime 18743 :=
  lucas 18743 5 [2, 9371] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p9371 primeNil))

private theorem p314207653 : Nat.Prime 314207653 :=
  lucas 314207653 2 [2, 2, 3, 11, 127, 18743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p127 (primeCons p18743 primeNil))))))

private theorem p4339 : Nat.Prime 4339 := by norm_num

private theorem p52069 : Nat.Prime 52069 :=
  lucas 52069 2 [2, 2, 3, 4339] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p4339 primeNil))))

private theorem p342301607 : Nat.Prime 342301607 :=
  lucas 342301607 5 [2, 19, 173, 52069] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p173 (primeCons p52069 primeNil))))

private theorem p4751 : Nat.Prime 4751 := by norm_num

private theorem p12503 : Nat.Prime 12503 :=
  lucas 12503 5 [2, 7, 19, 47] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p19 (primeCons p47 primeNil))))

private theorem p356410519 : Nat.Prime 356410519 :=
  lucas 356410519 3 [2, 3, 4751, 12503] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p4751 (primeCons p12503 primeNil))))

private theorem p4391 : Nat.Prime 4391 := by norm_num

private theorem p245897 : Nat.Prime 245897 :=
  lucas 245897 3 [2, 2, 2, 7, 4391] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p4391 primeNil)))))

private theorem p427860781 : Nat.Prime 427860781 :=
  lucas 427860781 2 [2, 2, 3, 5, 29, 245897] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p29 (primeCons p245897 primeNil))))))

private theorem p1153 : Nat.Prime 1153 := by norm_num

private theorem p613783409 : Nat.Prime 613783409 :=
  lucas 613783409 3 [2, 2, 2, 2, 7, 7, 7, 97, 1153] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p7 (primeCons p97 (primeCons p1153 primeNil)))))))))

private theorem p1439 : Nat.Prime 1439 := by norm_num

private theorem p641837171 : Nat.Prime 641837171 :=
  lucas 641837171 6 [2, 5, 13, 47, 73, 1439] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p47 (primeCons p73 (primeCons p1439 primeNil))))))

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p2371 : Nat.Prime 2371 := by norm_num

private theorem p753152893 : Nat.Prime 753152893 :=
  lucas 753152893 2 [2, 2, 3, 103, 257, 2371] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p103 (primeCons p257 (primeCons p2371 primeNil))))))

private theorem p773 : Nat.Prime 773 := by norm_num

private theorem p94307 : Nat.Prime 94307 :=
  lucas 94307 2 [2, 61, 773] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p61 (primeCons p773 primeNil)))

private theorem p825752093 : Nat.Prime 825752093 :=
  lucas 825752093 2 [2, 2, 11, 199, 94307] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p199 (primeCons p94307 primeNil)))))

private theorem p3767 : Nat.Prime 3767 := by norm_num

private theorem p97943 : Nat.Prime 97943 :=
  lucas 97943 5 [2, 13, 3767] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p3767 primeNil)))

private theorem p1083249581 : Nat.Prime 1083249581 :=
  lucas 1083249581 12 [2, 2, 5, 7, 79, 97943] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p79 (primeCons p97943 primeNil))))))

private theorem p12097 : Nat.Prime 12097 :=
  lucas 12097 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 primeNil))))))))))

private theorem p580341479 : Nat.Prime 580341479 :=
  lucas 580341479 7 [2, 17, 17, 83, 12097] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p17 (primeCons p83 (primeCons p12097 primeNil)))))

private theorem p1160682959 : Nat.Prime 1160682959 :=
  lucas 1160682959 7 [2, 580341479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p580341479 primeNil))

private theorem p1733 : Nat.Prime 1733 := by norm_num

private theorem p607 : Nat.Prime 607 := by norm_num

private theorem p29137 : Nat.Prime 29137 :=
  lucas 29137 5 [2, 2, 2, 2, 3, 607] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p607 primeNil))))))

private theorem p1312854947 : Nat.Prime 1312854947 :=
  lucas 1312854947 2 [2, 13, 1733, 29137] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p1733 (primeCons p29137 primeNil))))

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p32353 : Nat.Prime 32353 :=
  lucas 32353 15 [2, 2, 2, 2, 2, 3, 337] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p337 primeNil)))))))

private theorem p1375326031 : Nat.Prime 1375326031 :=
  lucas 1375326031 6 [2, 3, 5, 13, 109, 32353] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p13 (primeCons p109 (primeCons p32353 primeNil))))))

private theorem p1630068787 : Nat.Prime 1630068787 :=
  lucas 1630068787 2 [2, 3, 3, 3, 3, 3, 3, 19, 19, 19, 163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p19 (primeCons p19 (primeCons p19 (primeCons p163 primeNil)))))))))))

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p18149 : Nat.Prime 18149 :=
  lucas 18149 2 [2, 2, 13, 349] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p349 primeNil))))

private theorem p1919837519 : Nat.Prime 1919837519 :=
  lucas 1919837519 13 [2, 227, 233, 18149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p227 (primeCons p233 (primeCons p18149 primeNil))))

private theorem p19469 : Nat.Prime 19469 :=
  lucas 19469 2 [2, 2, 31, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p157 primeNil))))

private theorem p272567 : Nat.Prime 272567 :=
  lucas 272567 5 [2, 7, 19469] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p19469 primeNil)))

private theorem p2303191151 : Nat.Prime 2303191151 :=
  lucas 2303191151 7 [2, 5, 5, 13, 13, 272567] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p13 (primeCons p13 (primeCons p272567 primeNil))))))

private theorem p2089 : Nat.Prime 2089 := by norm_num

private theorem p38149 : Nat.Prime 38149 :=
  lucas 38149 6 [2, 2, 3, 11, 17, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p17 (primeCons p17 primeNil))))))

private theorem p2390797831 : Nat.Prime 2390797831 :=
  lucas 2390797831 3 [2, 3, 5, 2089, 38149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p2089 (primeCons p38149 primeNil)))))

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

private theorem g2_547 : Good 2 547 :=
  goodFactors [5, 157] (by decide +kernel) (goodCons p5 g1_5 (goodCons p157 g1_157 (goodNil 1)))

private theorem g2_557 : Good 2 557 :=
  goodFactors [7, 103] (by decide +kernel) (goodCons p7 g1_7 (goodCons p103 g1_103 (goodNil 1)))

private theorem g2_1019 : Good 2 1019 :=
  goodFactors [5, 179] (by decide +kernel) (goodCons p5 g1_5 (goodCons p179 g1_179 (goodNil 1)))

private theorem g2_1327 : Good 2 1327 :=
  goodFactors [19, 103] (by decide +kernel) (goodCons p19 g1_19 (goodCons p103 g1_103 (goodNil 1)))

private theorem g3_5 : Good 3 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 3

private theorem g3_7 : Good 3 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 3

private theorem g3_17 : Good 3 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 3

private theorem g3_4157 : Good 3 4157 :=
  goodFactors [11, 547] (by decide +kernel) (goodCons p11 g2_11 (goodCons p547 g2_547 (goodNil 2)))

private theorem g3_6011 : Good 3 6011 :=
  goodFactors [7, 1019] (by decide +kernel) (goodCons p7 g2_7 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g3_6899 : Good 3 6899 :=
  goodFactors [5, 1327] (by decide +kernel) (goodCons p5 g2_5 (goodCons p1327 g2_1327 (goodNil 2)))

private theorem g3_7933 : Good 3 7933 :=
  goodFactors [11, 557] (by decide +kernel) (goodCons p11 g2_11 (goodCons p557 g2_557 (goodNil 2)))

private theorem g4_5 : Good 4 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 4

private theorem g4_7 : Good 4 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 4

private theorem g4_13 : Good 4 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 4

private theorem g4_17989 : Good 4 17989 :=
  goodFactors [5, 4157] (by decide +kernel) (goodCons p5 g3_5 (goodCons p4157 g3_4157 (goodNil 3)))

private theorem g4_36697 : Good 4 36697 :=
  goodFactors [5, 7933] (by decide +kernel) (goodCons p5 g3_5 (goodCons p7933 g3_7933 (goodNil 3)))

private theorem g4_47653 : Good 4 47653 :=
  goodFactors [7, 6011] (by decide +kernel) (goodCons p7 g3_7 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g4_100519 : Good 4 100519 :=
  goodFactors [17, 6899] (by decide +kernel) (goodCons p17 g3_17 (goodCons p6899 g3_6899 (goodNil 3)))

private theorem g5_5 : Good 5 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 5

private theorem g5_7 : Good 5 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 5

private theorem g5_13 : Good 5 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 5

private theorem g5_19 : Good 5 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g4_5 (goodCons p5 g4_5 (goodNil 4)))

private theorem g5_23 : Good 5 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 5

private theorem g5_37 : Good 5 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 5

private theorem g5_109 : Good 5 109 :=
  goodFactors [7, 13] (by decide +kernel) (goodCons p7 g4_7 (goodCons p13 g4_13 (goodNil 4)))

private theorem g5_113 : Good 5 113 :=
  goodBase (base_of_rev_prime p113 ((show revbits 113 = 71 from by decide +kernel).symm ▸ p71)) 5

private theorem g5_163 : Good 5 163 :=
  goodBase (base_of_rev_prime p163 ((show revbits 163 = 197 from by decide +kernel).symm ▸ p197)) 5

private theorem g5_167 : Good 5 167 :=
  goodBase (base_of_rev_prime p167 ((show revbits 167 = 229 from by decide +kernel).symm ▸ p229)) 5

private theorem g5_79349 : Good 5 79349 :=
  goodFactors [5, 17989] (by decide +kernel) (goodCons p5 g4_5 (goodCons p17989 g4_17989 (goodNil 4)))

private theorem g5_161047 : Good 5 161047 :=
  goodFactors [5, 47653] (by decide +kernel) (goodCons p5 g4_5 (goodCons p47653 g4_47653 (goodNil 4)))

private theorem g5_193741 : Good 5 193741 :=
  goodFactors [5, 36697] (by decide +kernel) (goodCons p5 g4_5 (goodCons p36697 g4_36697 (goodNil 4)))

private theorem g5_399023 : Good 5 399023 :=
  goodFactors [5, 100519] (by decide +kernel) (goodCons p5 g4_5 (goodCons p100519 g4_100519 (goodNil 4)))

private theorem g6_5 : Good 6 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 6

private theorem g6_7 : Good 6 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 6

private theorem g6_11 : Good 6 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 6

private theorem g6_19 : Good 6 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g5_5 (goodCons p5 g5_5 (goodNil 5)))

private theorem g6_29 : Good 6 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 6

private theorem g6_41 : Good 6 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 6

private theorem g6_43 : Good 6 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 6

private theorem g6_1097 : Good 6 1097 :=
  goodFactors [7, 167] (by decide +kernel) (goodCons p7 g5_7 (goodCons p167 g5_167 (goodNil 5)))

private theorem g6_2647 : Good 6 2647 :=
  goodFactors [23, 163] (by decide +kernel) (goodCons p23 g5_23 (goodCons p163 g5_163 (goodNil 5)))

private theorem g6_11779 : Good 6 11779 :=
  goodFactors [109, 113] (by decide +kernel) (goodCons p109 g5_109 (goodCons p113 g5_113 (goodNil 5)))

private theorem g6_11807 : Good 6 11807 :=
  goodBase (base_of_rev_prime p11807 ((show revbits 11807 = 15901 from by decide +kernel).symm ▸ p15901)) 6

private theorem g6_524599 : Good 6 524599 :=
  goodFactors [5, 193741] (by decide +kernel) (goodCons p5 g5_5 (goodCons p193741 g5_193741 (goodNil 5)))

private theorem g6_842209 : Good 6 842209 :=
  goodFactors [7, 79349] (by decide +kernel) (goodCons p7 g5_7 (goodCons p79349 g5_79349 (goodNil 5)))

private theorem g6_2460877 : Good 6 2460877 :=
  goodFactors [37, 79349] (by decide +kernel) (goodCons p37 g5_37 (goodCons p79349 g5_79349 (goodNil 5)))

private theorem g6_2835293 : Good 6 2835293 :=
  goodFactors [19, 161047] (by decide +kernel) (goodCons p19 g5_19 (goodCons p161047 g5_161047 (goodNil 5)))

private theorem g6_6273767 : Good 6 6273767 :=
  goodFactors [19, 399023] (by decide +kernel) (goodCons p19 g5_19 (goodCons p399023 g5_399023 (goodNil 5)))

private theorem g6_12417331 : Good 6 12417331 :=
  goodFactors [13, 13, 79349] (by decide +kernel) (goodCons p13 g5_13 (goodCons p13 g5_13 (goodCons p79349 g5_79349 (goodNil 5))))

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

private theorem g7_23 : Good 7 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 7

private theorem g7_47 : Good 7 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 7

private theorem g7_59 : Good 7 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodNil 6)))

private theorem g7_67 : Good 7 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 7

private theorem g7_137 : Good 7 137 :=
  goodFactors [5, 29] (by decide +kernel) (goodCons p5 g6_5 (goodCons p29 g6_29 (goodNil 6)))

private theorem g7_677 : Good 7 677 :=
  goodBase (base_of_rev_prime p677 ((show revbits 677 = 661 from by decide +kernel).symm ▸ p661)) 7

private theorem g7_1949 : Good 7 1949 :=
  goodBase (base_of_rev_prime p1949 ((show revbits 1949 = 1487 from by decide +kernel).symm ▸ p1487)) 7

private theorem g7_6121 : Good 7 6121 :=
  goodBase (base_of_rev_prime p6121 ((show revbits 6121 = 4861 from by decide +kernel).symm ▸ p4861)) 7

private theorem g7_9112091 : Good 7 9112091 :=
  goodFactors [5, 2835293] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2835293 g6_2835293 (goodNil 6)))

private theorem g7_14468119 : Good 7 14468119 :=
  goodFactors [29, 524599] (by decide +kernel) (goodCons p29 g6_29 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_18252859 : Good 7 18252859 :=
  goodFactors [5, 11, 524599] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p524599 g6_524599 (goodNil 6))))

private theorem g7_24664117 : Good 7 24664117 :=
  goodFactors [43, 524599] (by decide +kernel) (goodCons p43 g6_43 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_28522177 : Good 7 28522177 :=
  goodFactors [7, 2460877] (by decide +kernel) (goodCons p7 g6_7 (goodCons p2460877 g6_2460877 (goodNil 6)))

private theorem g7_37920193 : Good 7 37920193 :=
  goodFactors [41, 842209] (by decide +kernel) (goodCons p41 g6_41 (goodCons p842209 g6_842209 (goodNil 6)))

private theorem g7_53596399 : Good 7 53596399 :=
  goodFactors [5, 1097, 11807] (by decide +kernel) (goodCons p5 g6_5 (goodCons p1097 g6_1097 (goodCons p11807 g6_11807 (goodNil 6))))

private theorem g7_96404929 : Good 7 96404929 :=
  goodFactors [11, 6273767] (by decide +kernel) (goodCons p11 g6_11 (goodCons p6273767 g6_6273767 (goodNil 6)))

private theorem g7_154664711 : Good 7 154664711 :=
  goodFactors [19, 12417331] (by decide +kernel) (goodCons p19 g6_19 (goodCons p12417331 g6_12417331 (goodNil 6)))

private theorem g7_160052521 : Good 7 160052521 :=
  goodFactors [5, 2647, 11779] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2647 g6_2647 (goodCons p11779 g6_11779 (goodNil 6))))

private theorem g8_5 : Good 8 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 8

private theorem g8_7 : Good 8 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 8

private theorem g8_11 : Good 8 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 8

private theorem g8_17 : Good 8 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 8

private theorem g8_23 : Good 8 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 8

private theorem g8_31 : Good 8 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 8

private theorem g8_41 : Good 8 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 8

private theorem g8_43 : Good 8 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 8

private theorem g8_59 : Good 8 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g7_5 (goodCons p11 g7_11 (goodNil 7)))

private theorem g8_61 : Good 8 61 :=
  goodBase (base_of_rev_prime p61 ((show revbits 61 = 47 from by decide +kernel).symm ▸ p47)) 8

private theorem g8_71 : Good 8 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 8

private theorem g8_101 : Good 8 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 8

private theorem g8_103 : Good 8 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g7_5 (goodCons p23 g7_23 (goodNil 7)))

private theorem g8_131 : Good 8 131 :=
  goodBase (base_of_rev_prime p131 ((show revbits 131 = 193 from by decide +kernel).symm ▸ p193)) 8

private theorem g8_193 : Good 8 193 :=
  goodBase (base_of_rev_prime p193 ((show revbits 193 = 131 from by decide +kernel).symm ▸ p131)) 8

private theorem g8_233 : Good 8 233 :=
  goodBase (base_of_rev_prime p233 ((show revbits 233 = 151 from by decide +kernel).symm ▸ p151)) 8

private theorem g8_241 : Good 8 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodNil 7)))

private theorem g8_293 : Good 8 293 :=
  goodFactors [7, 47] (by decide +kernel) (goodCons p7 g7_7 (goodCons p47 g7_47 (goodNil 7)))

private theorem g8_761 : Good 8 761 :=
  goodFactors [7, 7, 13] (by decide +kernel) (goodCons p7 g7_7 (goodCons p7 g7_7 (goodCons p13 g7_13 (goodNil 7))))

private theorem g8_1483 : Good 8 1483 :=
  goodBase (base_of_rev_prime p1483 ((show revbits 1483 = 1693 from by decide +kernel).symm ▸ p1693)) 8

private theorem g8_2287 : Good 8 2287 :=
  goodFactors [59, 67] (by decide +kernel) (goodCons p59 g7_59 (goodCons p67 g7_67 (goodNil 7)))

private theorem g8_4073 : Good 8 4073 :=
  goodFactors [11, 13, 17] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodCons p17 g7_17 (goodNil 7))))

private theorem g8_16931 : Good 8 16931 :=
  goodBase (base_of_rev_prime p16931 ((show revbits 16931 = 25121 from by decide +kernel).symm ▸ p25121)) 8

private theorem g8_23899 : Good 8 23899 :=
  goodBase (base_of_rev_prime p23899 ((show revbits 23899 = 27997 from by decide +kernel).symm ▸ p27997)) 8

private theorem g8_91309 : Good 8 91309 :=
  goodFactors [137, 677] (by decide +kernel) (goodCons p137 g7_137 (goodCons p677 g7_677 (goodNil 7)))

private theorem g8_49646287 : Good 8 49646287 :=
  goodFactors [7, 9112091] (by decide +kernel) (goodCons p7 g7_7 (goodCons p9112091 g7_9112091 (goodNil 7)))

private theorem g8_69850243 : Good 8 69850243 :=
  goodFactors [7, 14468119] (by decide +kernel) (goodCons p7 g7_7 (goodCons p14468119 g7_14468119 (goodNil 7)))

private theorem g8_75820247 : Good 8 75820247 :=
  goodFactors [5, 24664117] (by decide +kernel) (goodCons p5 g7_5 (goodCons p24664117 g7_24664117 (goodNil 7)))

private theorem g8_119883893 : Good 8 119883893 :=
  goodFactors [5, 18252859] (by decide +kernel) (goodCons p5 g7_5 (goodCons p18252859 g7_18252859 (goodNil 7)))

private theorem g8_123482719 : Good 8 123482719 :=
  goodFactors [11, 1949, 6121] (by decide +kernel) (goodCons p11 g7_11 (goodCons p1949 g7_1949 (goodCons p6121 g7_6121 (goodNil 7))))

private theorem g8_237020351 : Good 8 237020351 :=
  goodFactors [7, 37920193] (by decide +kernel) (goodCons p7 g7_7 (goodCons p37920193 g7_37920193 (goodNil 7)))

private theorem g8_292072679 : Good 8 292072679 :=
  goodFactors [17, 28522177] (by decide +kernel) (goodCons p17 g7_17 (goodCons p28522177 g7_28522177 (goodNil 7)))

private theorem g8_304981837 : Good 8 304981837 :=
  goodFactors [7, 53596399] (by decide +kernel) (goodCons p7 g7_7 (goodCons p53596399 g7_53596399 (goodNil 7)))

private theorem g8_342301607 : Good 8 342301607 :=
  goodFactors [5, 96404929] (by decide +kernel) (goodCons p5 g7_5 (goodCons p96404929 g7_96404929 (goodNil 7)))

private theorem g8_753152893 : Good 8 753152893 :=
  goodFactors [5, 160052521] (by decide +kernel) (goodCons p5 g7_5 (goodCons p160052521 g7_160052521 (goodNil 7)))

private theorem g8_825752093 : Good 8 825752093 :=
  goodFactors [5, 154664711] (by decide +kernel) (goodCons p5 g7_5 (goodCons p154664711 g7_154664711 (goodNil 7)))

private theorem g9_5 : Good 9 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 9

private theorem g9_7 : Good 9 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 9

private theorem g9_11 : Good 9 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 9

private theorem g9_13 : Good 9 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 9

private theorem g9_17 : Good 9 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 9

private theorem g9_19 : Good 9 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g8_5 (goodCons p5 g8_5 (goodNil 8)))

private theorem g9_23 : Good 9 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 9

private theorem g9_1867 : Good 9 1867 :=
  goodFactors [7, 241] (by decide +kernel) (goodCons p7 g8_7 (goodCons p241 g8_241 (goodNil 8)))

private theorem g9_4139 : Good 9 4139 :=
  goodFactors [5, 23, 59] (by decide +kernel) (goodCons p5 g8_5 (goodCons p23 g8_23 (goodCons p59 g8_59 (goodNil 8))))

private theorem g9_5701 : Good 9 5701 :=
  goodBase (base_of_rev_prime p5701 ((show revbits 5701 = 5197 from by decide +kernel).symm ▸ p5197)) 9

private theorem g9_7547 : Good 9 7547 :=
  goodBase (base_of_rev_prime p7547 ((show revbits 7547 = 7127 from by decide +kernel).symm ▸ p7127)) 9

private theorem g9_8287 : Good 9 8287 :=
  goodBase (base_of_rev_prime p8287 ((show revbits 8287 = 16001 from by decide +kernel).symm ▸ p16001)) 9

private theorem g9_12269 : Good 9 12269 :=
  goodFactors [61, 193] (by decide +kernel) (goodCons p61 g8_61 (goodCons p193 g8_193 (goodNil 8)))

private theorem g9_15139 : Good 9 15139 :=
  goodFactors [43, 293] (by decide +kernel) (goodCons p43 g8_43 (goodCons p293 g8_293 (goodNil 8)))

private theorem g9_17359 : Good 9 17359 :=
  goodFactors [41, 761] (by decide +kernel) (goodCons p41 g8_41 (goodCons p761 g8_761 (goodNil 8)))

private theorem g9_22501 : Good 9 22501 :=
  goodBase (base_of_rev_prime p22501 ((show revbits 22501 = 21493 from by decide +kernel).symm ▸ p21493)) 9

private theorem g9_22777 : Good 9 22777 :=
  goodFactors [5, 4073] (by decide +kernel) (goodCons p5 g8_5 (goodCons p4073 g8_4073 (goodNil 8)))

private theorem g9_28279 : Good 9 28279 :=
  goodFactors [131, 233] (by decide +kernel) (goodCons p131 g8_131 (goodCons p233 g8_233 (goodNil 8)))

private theorem g9_40627 : Good 9 40627 :=
  goodFactors [23, 2287] (by decide +kernel) (goodCons p23 g8_23 (goodCons p2287 g8_2287 (goodNil 8)))

private theorem g9_91571 : Good 9 91571 :=
  goodFactors [71, 1483] (by decide +kernel) (goodCons p71 g8_71 (goodCons p1483 g8_1483 (goodNil 8)))

private theorem g9_98389 : Good 9 98389 :=
  goodFactors [11, 41, 193] (by decide +kernel) (goodCons p11 g8_11 (goodCons p41 g8_41 (goodCons p193 g8_193 (goodNil 8))))

private theorem g9_106109 : Good 9 106109 :=
  goodBase (base_of_rev_prime p106109 ((show revbits 106109 = 97523 from by decide +kernel).symm ▸ p97523)) 9

private theorem g9_167071 : Good 9 167071 :=
  goodBase (base_of_rev_prime p167071 ((show revbits 167071 = 255173 from by decide +kernel).symm ▸ p255173)) 9

private theorem g9_276347 : Good 9 276347 :=
  goodFactors [5, 91309] (by decide +kernel) (goodCons p5 g8_5 (goodCons p91309 g8_91309 (goodNil 8)))

private theorem g9_337021 : Good 9 337021 :=
  goodFactors [23, 16931] (by decide +kernel) (goodCons p23 g8_23 (goodCons p16931 g8_16931 (goodNil 8)))

private theorem g9_388793 : Good 9 388793 :=
  goodFactors [31, 101, 103] (by decide +kernel) (goodCons p31 g8_31 (goodCons p101 g8_101 (goodCons p103 g8_103 (goodNil 8))))

private theorem g9_427619 : Good 9 427619 :=
  goodFactors [17, 23899] (by decide +kernel) (goodCons p17 g8_17 (goodCons p23899 g8_23899 (goodNil 8)))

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

private theorem g9_1083249581 : Good 9 1083249581 :=
  goodFactors [5, 304981837] (by decide +kernel) (goodCons p5 g8_5 (goodCons p304981837 g8_304981837 (goodNil 8)))

private theorem g9_1160682959 : Good 9 1160682959 :=
  goodFactors [7, 292072679] (by decide +kernel) (goodCons p7 g8_7 (goodCons p292072679 g8_292072679 (goodNil 8)))

private theorem g9_1312854947 : Good 9 1312854947 :=
  goodFactors [7, 237020351] (by decide +kernel) (goodCons p7 g8_7 (goodCons p237020351 g8_237020351 (goodNil 8)))

private theorem g9_1375326031 : Good 9 1375326031 :=
  goodFactors [17, 119883893] (by decide +kernel) (goodCons p17 g8_17 (goodCons p119883893 g8_119883893 (goodNil 8)))

private theorem g9_1630068787 : Good 9 1630068787 :=
  goodFactors [5, 342301607] (by decide +kernel) (goodCons p5 g8_5 (goodCons p342301607 g8_342301607 (goodNil 8)))

private theorem g9_1919837519 : Good 9 1919837519 :=
  goodFactors [41, 49646287] (by decide +kernel) (goodCons p41 g8_41 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_2303191151 : Good 9 2303191151 :=
  goodFactors [5, 825752093] (by decide +kernel) (goodCons p5 g8_5 (goodCons p825752093 g8_825752093 (goodNil 8)))

private theorem g9_2390797831 : Good 9 2390797831 :=
  goodFactors [5, 753152893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p753152893 g8_753152893 (goodNil 8)))

private theorem g10_5000971343 : Good 10 5000971343 :=
  goodFactors [7, 1160682959] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1160682959 g9_1160682959 (goodNil 9)))

private theorem g10_5184668353 : Good 10 5184668353 :=
  goodFactors [7, 1867, 337021] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1867 g9_1867 (goodCons p337021 g9_337021 (goodNil 9))))

private theorem g10_5469235559 : Good 10 5469235559 :=
  goodFactors [19, 4139, 98389] (by decide +kernel) (goodCons p19 g9_19 (goodCons p4139 g9_4139 (goodCons p98389 g9_98389 (goodNil 9))))

private theorem g10_6343504823 : Good 10 6343504823 :=
  goodFactors [13, 613783409] (by decide +kernel) (goodCons p13 g9_13 (goodCons p613783409 g9_613783409 (goodNil 9)))

private theorem g10_6431351579 : Good 10 6431351579 :=
  goodFactors [17, 427860781] (by decide +kernel) (goodCons p17 g9_17 (goodCons p427860781 g9_427860781 (goodNil 9)))

private theorem g10_6753982181 : Good 10 6753982181 :=
  goodFactors [5, 12269, 91571] (by decide +kernel) (goodCons p5 g9_5 (goodCons p12269 g9_12269 (goodCons p91571 g9_91571 (goodNil 9))))

private theorem g10_6831995627 : Good 10 6831995627 :=
  goodFactors [23, 314207653] (by decide +kernel) (goodCons p23 g9_23 (goodCons p314207653 g9_314207653 (goodNil 9)))

private theorem g10_7175514193 : Good 10 7175514193 :=
  goodFactors [13, 356410519] (by decide +kernel) (goodCons p13 g9_13 (goodCons p356410519 g9_356410519 (goodNil 9)))

private theorem g10_7859102287 : Good 10 7859102287 :=
  goodFactors [19, 427860781] (by decide +kernel) (goodCons p19 g9_19 (goodCons p427860781 g9_427860781 (goodNil 9)))

private theorem g10_8296448561 : Good 10 8296448561 :=
  goodFactors [11, 427860781] (by decide +kernel) (goodCons p11 g9_11 (goodCons p427860781 g9_427860781 (goodNil 9)))

private theorem g10_8353267733 : Good 10 8353267733 :=
  goodFactors [11, 22501, 22777] (by decide +kernel) (goodCons p11 g9_11 (goodCons p22501 g9_22501 (goodCons p22777 g9_22777 (goodNil 9))))

private theorem g10_8596851947 : Good 10 8596851947 :=
  goodFactors [11, 1312854947] (by decide +kernel) (goodCons p11 g9_11 (goodCons p1312854947 g9_1312854947 (goodNil 9)))

private theorem g10_9306186917 : Good 10 9306186917 :=
  goodFactors [5, 5701, 388793] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5701 g9_5701 (goodCons p388793 g9_388793 (goodNil 9))))

private theorem g10_9412839071 : Good 10 9412839071 :=
  goodFactors [7, 2390797831] (by decide +kernel) (goodCons p7 g9_7 (goodCons p2390797831 g9_2390797831 (goodNil 9)))

private theorem g10_9502871101 : Good 10 9502871101 :=
  goodFactors [5, 15139, 167071] (by decide +kernel) (goodCons p5 g9_5 (goodCons p15139 g9_15139 (goodCons p167071 g9_167071 (goodNil 9))))

private theorem g10_9506222459 : Good 10 9506222459 :=
  goodFactors [13, 28279, 40627] (by decide +kernel) (goodCons p13 g9_13 (goodCons p28279 g9_28279 (goodCons p40627 g9_40627 (goodNil 9))))

private theorem g10_9721068559 : Good 10 9721068559 :=
  goodFactors [7, 2303191151] (by decide +kernel) (goodCons p7 g9_7 (goodCons p2303191151 g9_2303191151 (goodNil 9)))

private theorem g10_9932041099 : Good 10 9932041099 :=
  goodFactors [13, 1083249581] (by decide +kernel) (goodCons p13 g9_13 (goodCons p1083249581 g9_1083249581 (goodNil 9)))

private theorem g10_9974874643 : Good 10 9974874643 :=
  goodFactors [7, 1919837519] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1919837519 g9_1919837519 (goodNil 9)))

private theorem g10_9987993329 : Good 10 9987993329 :=
  goodFactors [7, 1375326031] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1375326031 g9_1375326031 (goodNil 9)))

private theorem g10_10505681237 : Good 10 10505681237 :=
  goodFactors [5, 8287, 276347] (by decide +kernel) (goodCons p5 g9_5 (goodCons p8287 g9_8287 (goodCons p276347 g9_276347 (goodNil 9))))

private theorem g10_10823566339 : Good 10 10823566339 :=
  goodFactors [7, 17359, 106109] (by decide +kernel) (goodCons p7 g9_7 (goodCons p17359 g9_17359 (goodCons p106109 g9_106109 (goodNil 9))))

private theorem g10_11073980317 : Good 10 11073980317 :=
  goodFactors [5, 7, 356410519] (by decide +kernel) (goodCons p5 g9_5 (goodCons p7 g9_7 (goodCons p356410519 g9_356410519 (goodNil 9))))

private theorem g10_11174797397 : Good 10 11174797397 :=
  goodFactors [7, 1630068787] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1630068787 g9_1630068787 (goodNil 9)))

private theorem g10_11426439131 : Good 10 11426439131 :=
  goodFactors [23, 641837171] (by decide +kernel) (goodCons p23 g9_23 (goodCons p641837171 g9_641837171 (goodNil 9)))

private theorem g10_11498507791 : Good 10 11498507791 :=
  goodFactors [5, 7547, 427619] (by decide +kernel) (goodCons p5 g9_5 (goodCons p7547 g9_7547 (goodCons p427619 g9_427619 (goodNil 9))))

private theorem g10_11743147901 : Good 10 11743147901 :=
  goodFactors [5, 5, 22501, 22777] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p22501 g9_22501 (goodCons p22777 g9_22777 (goodNil 9)))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index11.leaf p = true) : Good 10 p := by
  have hmem : p ∈ A235146Index11.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index11.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (Nat.dvd_prime hp).mp (show 3881 ∣ 1140482303 from ⟨293863, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 5417 ∣ 2235417139 from ⟨412667, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 10151 ∣ 2257186511 from ⟨222361, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 21757 ∣ 4806186571 from ⟨220903, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 24527 ∣ 4811633279 from ⟨196177, rfl⟩)
    omega
  · exact g10_5000971343
  · exact g10_5184668353
  · exact g10_5469235559
  · have h := (Nat.dvd_prime hp).mp (show 50839 ∣ 5849891213 from ⟨115067, rfl⟩)
    omega
  · exact g10_6343504823
  · exact g10_6431351579
  · have h := (Nat.dvd_prime hp).mp (show 26489 ∣ 6585880603 from ⟨248627, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 79997 ∣ 6724467823 from ⟨84059, rfl⟩)
    omega
  · exact g10_6753982181
  · exact g10_6831995627
  · exact g10_7175514193
  · have h := (Nat.dvd_prime hp).mp (show 28351 ∣ 7789465601 from ⟨274751, rfl⟩)
    omega
  · exact g10_7859102287
  · have h := (Nat.dvd_prime hp).mp (show 18329 ∣ 7908578591 from ⟨431479, rfl⟩)
    omega
  · exact g10_8296448561
  · exact g10_8353267733
  · exact g10_8596851947
  · have h := (Nat.dvd_prime hp).mp (show 50377 ∣ 8686657241 from ⟨172433, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 9511 ∣ 8701585367 from ⟨914897, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 11059 ∣ 8874327727 from ⟨802453, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1867 ∣ 9197825909 from ⟨4926527, rfl⟩)
    omega
  · exact g10_9306186917
  · have h := (Nat.dvd_prime hp).mp (show 1789 ∣ 9384705787 from ⟨5245783, rfl⟩)
    omega
  · exact g10_9412839071
  · exact g10_9502871101
  · exact g10_9506222459
  · exact g10_9721068559
  · have h := (Nat.dvd_prime hp).mp (show 16369 ∣ 9726116051 from ⟨594179, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6329 ∣ 9857740279 from ⟨1557551, rfl⟩)
    omega
  · exact g10_9932041099
  · have h := (Nat.dvd_prime hp).mp (show 6959 ∣ 9961203067 from ⟨1431413, rfl⟩)
    omega
  · exact g10_9974874643
  · exact g10_9987993329
  · have h := (Nat.dvd_prime hp).mp (show 2591 ∣ 10021384297 from ⟨3867767, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 30223 ∣ 10093665979 from ⟨333973, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 43013 ∣ 10344755539 from ⟨240503, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4441 ∣ 10418537149 from ⟨2345989, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1627 ∣ 10438309733 from ⟨6415679, rfl⟩)
    omega
  · exact g10_10505681237
  · have h := (Nat.dvd_prime hp).mp (show 17029 ∣ 10605269533 from ⟨622777, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2063 ∣ 10793469527 from ⟨5231929, rfl⟩)
    omega
  · exact g10_10823566339
  · exact g10_11073980317
  · have h := (Nat.dvd_prime hp).mp (show 5807 ∣ 11094488359 from ⟨1910537, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 48023 ∣ 11174039663 from ⟨232681, rfl⟩)
    omega
  · exact g10_11174797397
  · have h := (Nat.dvd_prime hp).mp (show 2741 ∣ 11404179931 from ⟨4160591, rfl⟩)
    omega
  · exact g10_11426439131
  · exact g10_11498507791
  · exact g10_11743147901
  · have h := (Nat.dvd_prime hp).mp (show 10289 ∣ 11765337743 from ⟨1143487, rfl⟩)
    omega

end A235146Index11Leaves

namespace A235146Index11

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 9 19 1 0 ∧ edgeBlock 9 19 0 2 ∧ edgeBlock 8 139 0 0 ∧ edgeBlock 7 719 5 0 := by
  have b0 : edgeBlock 9 19 1 0 := by decide +kernel
  have b1 : edgeBlock 9 19 0 2 := by decide +kernel
  have b2 : edgeBlock 8 139 0 0 := by decide +kernel
  have b3 : edgeBlock 7 719 0 0 := by decide +kernel
  have b4 : edgeBlock 6 4793 1 0 := by decide +kernel
  have b5 : edgeBlock 6 4793 1 2 := by decide +kernel
  have b6 : edgeBlock 6 4793 2 0 := joinBlocks b4 b5
  have b7 : edgeBlock 6 4793 2 4 := by decide +kernel
  have b8 : edgeBlock 6 4793 3 0 := joinBlocks b6 b7
  have b9 : edgeBlock 6 4793 3 8 := by decide +kernel
  have b10 : edgeBlock 6 4793 4 0 := joinBlocks b8 b9
  have b11 : edgeBlock 6 4793 4 16 := by decide +kernel
  have b12 : edgeBlock 6 4793 5 0 := joinBlocks b10 b11
  have b13 : edgeBlock 6 4793 5 32 := by decide +kernel
  have b14 : edgeBlock 6 4793 6 0 := joinBlocks b12 b13
  have b15 : edgeBlock 6 4793 6 64 := by decide +kernel
  have b16 : edgeBlock 6 4793 7 0 := joinBlocks b14 b15
  have b17 : edgeBlock 6 4793 7 128 := by decide +kernel
  have b18 : edgeBlock 6 4793 8 0 := joinBlocks b16 b17
  have b19 : edgeBlock 6 4793 8 256 := by decide +kernel
  have b20 : edgeBlock 6 4793 9 0 := joinBlocks b18 b19
  have b21 : passed 7 4793 := fromEdges (by decide +kernel) b20
  have b22 : edgeBlock 7 719 0 1 := fromChild (p := 4793) (by decide +kernel) b21
  have b23 : edgeBlock 7 719 1 0 := joinBlocks b3 b22
  have b24 : edgeBlock 7 719 1 2 := by decide +kernel
  have b25 : edgeBlock 7 719 2 0 := joinBlocks b23 b24
  have b26 : edgeBlock 7 719 2 4 := by decide +kernel
  have b27 : edgeBlock 7 719 3 0 := joinBlocks b25 b26
  have b28 : edgeBlock 7 719 3 8 := by decide +kernel
  have b29 : edgeBlock 7 719 4 0 := joinBlocks b27 b28
  have b30 : edgeBlock 7 719 4 16 := by decide +kernel
  have b31 : edgeBlock 7 719 5 0 := joinBlocks b29 b30
  exact ⟨b0, b1, b2, b31⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 8 139 2 0 ∧ edgeBlock 8 139 1 4 ∧ edgeBlock 8 139 0 6 ∧ edgeBlock 7 2213 3 0 := by
  have b32 : edgeBlock 7 719 5 32 := by decide +kernel
  have b33 : edgeBlock 7 719 6 0 := joinBlocks grp0.2.2.2 b32
  have b34 : edgeBlock 7 719 6 64 := by decide +kernel
  have b35 : edgeBlock 7 719 7 0 := joinBlocks b33 b34
  have b36 : edgeBlock 7 719 7 128 := by decide +kernel
  have b37 : edgeBlock 7 719 8 0 := joinBlocks b35 b36
  have b38 : edgeBlock 7 719 8 256 := by decide +kernel
  have b39 : edgeBlock 7 719 9 0 := joinBlocks b37 b38
  have b40 : edgeBlock 7 719 9 512 := by decide +kernel
  have b41 : edgeBlock 7 719 10 0 := joinBlocks b39 b40
  have b42 : passed 8 719 := fromEdges (by decide +kernel) b41
  have b43 : edgeBlock 8 139 0 1 := fromChild (p := 719) (by decide +kernel) b42
  have b44 : edgeBlock 8 139 1 0 := joinBlocks grp0.2.2.1 b43
  have b45 : edgeBlock 8 139 0 2 := by decide +kernel
  have b46 : edgeBlock 7 1277 5 0 := by decide +kernel
  have b47 : edgeBlock 7 1277 5 32 := by decide +kernel
  have b48 : edgeBlock 7 1277 6 0 := joinBlocks b46 b47
  have b49 : edgeBlock 7 1277 6 64 := by decide +kernel
  have b50 : edgeBlock 7 1277 7 0 := joinBlocks b48 b49
  have b51 : edgeBlock 7 1277 7 128 := by decide +kernel
  have b52 : edgeBlock 7 1277 8 0 := joinBlocks b50 b51
  have b53 : edgeBlock 7 1277 8 256 := by decide +kernel
  have b54 : edgeBlock 7 1277 9 0 := joinBlocks b52 b53
  have b55 : passed 8 1277 := fromEdges (by decide +kernel) b54
  have b56 : edgeBlock 8 139 0 3 := fromChild (p := 1277) (by decide +kernel) b55
  have b57 : edgeBlock 8 139 1 2 := joinBlocks b45 b56
  have b58 : edgeBlock 8 139 2 0 := joinBlocks b44 b57
  have b59 : edgeBlock 8 139 1 4 := by decide +kernel
  have b60 : edgeBlock 8 139 0 6 := by decide +kernel
  have b61 : edgeBlock 7 2213 2 0 := by decide +kernel
  have b62 : edgeBlock 7 2213 2 4 := by decide +kernel
  have b63 : edgeBlock 7 2213 3 0 := joinBlocks b61 b62
  exact ⟨b58, b59, b60, b63⟩

set_option maxHeartbeats 0 in
private theorem grp2 : passed 9 139 := by
  have b64 : edgeBlock 7 2213 3 8 := by decide +kernel
  have b65 : edgeBlock 7 2213 4 0 := joinBlocks grp1.2.2.2 b64
  have b66 : edgeBlock 7 2213 4 16 := by decide +kernel
  have b67 : edgeBlock 7 2213 5 0 := joinBlocks b65 b66
  have b68 : edgeBlock 7 2213 5 32 := by decide +kernel
  have b69 : edgeBlock 7 2213 6 0 := joinBlocks b67 b68
  have b70 : edgeBlock 7 2213 6 64 := by decide +kernel
  have b71 : edgeBlock 7 2213 7 0 := joinBlocks b69 b70
  have b72 : edgeBlock 7 2213 7 128 := by decide +kernel
  have b73 : edgeBlock 7 2213 8 0 := joinBlocks b71 b72
  have b74 : passed 8 2213 := fromEdges (by decide +kernel) b73
  have b75 : edgeBlock 8 139 0 7 := fromChild (p := 2213) (by decide +kernel) b74
  have b76 : edgeBlock 8 139 1 6 := joinBlocks grp1.2.2.1 b75
  have b77 : edgeBlock 8 139 2 4 := joinBlocks grp1.2.1 b76
  have b78 : edgeBlock 8 139 3 0 := joinBlocks grp1.1 b77
  have b79 : edgeBlock 8 139 3 8 := by decide +kernel
  have b80 : edgeBlock 8 139 4 0 := joinBlocks b78 b79
  have b81 : edgeBlock 8 139 3 16 := by decide +kernel
  have b82 : edgeBlock 8 139 3 24 := by decide +kernel
  have b83 : edgeBlock 8 139 4 16 := joinBlocks b81 b82
  have b84 : edgeBlock 8 139 5 0 := joinBlocks b80 b83
  have b85 : edgeBlock 8 139 5 32 := by decide +kernel
  have b86 : edgeBlock 8 139 6 0 := joinBlocks b84 b85
  have b87 : edgeBlock 8 139 6 64 := by decide +kernel
  have b88 : edgeBlock 8 139 7 0 := joinBlocks b86 b87
  have b89 : edgeBlock 8 139 7 128 := by decide +kernel
  have b90 : edgeBlock 8 139 8 0 := joinBlocks b88 b89
  have b91 : edgeBlock 8 139 8 256 := by decide +kernel
  have b92 : edgeBlock 8 139 9 0 := joinBlocks b90 b91
  have b93 : edgeBlock 8 139 9 512 := by decide +kernel
  have b94 : edgeBlock 8 139 10 0 := joinBlocks b92 b93
  have b95 : passed 9 139 := fromEdges (by decide +kernel) b94
  exact b95

set_option maxHeartbeats 0 in
private theorem grp3 : edgeBlock 9 19 2 0 ∧ edgeBlock 8 239 8 0 := by
  have b96 : edgeBlock 9 19 0 3 := fromChild (p := 139) (by decide +kernel) grp2
  have b97 : edgeBlock 9 19 1 2 := joinBlocks grp0.2.1 b96
  have b98 : edgeBlock 9 19 2 0 := joinBlocks grp0.1 b97
  have b99 : edgeBlock 8 239 0 0 := by decide +kernel
  have b100 : edgeBlock 7 1163 4 0 := by decide +kernel
  have b101 : edgeBlock 7 1163 4 16 := by decide +kernel
  have b102 : edgeBlock 7 1163 5 0 := joinBlocks b100 b101
  have b103 : edgeBlock 7 1163 5 32 := by decide +kernel
  have b104 : edgeBlock 7 1163 6 0 := joinBlocks b102 b103
  have b105 : edgeBlock 7 1163 6 64 := by decide +kernel
  have b106 : edgeBlock 7 1163 7 0 := joinBlocks b104 b105
  have b107 : edgeBlock 7 1163 7 128 := by decide +kernel
  have b108 : edgeBlock 7 1163 8 0 := joinBlocks b106 b107
  have b109 : edgeBlock 7 1163 8 256 := by decide +kernel
  have b110 : edgeBlock 7 1163 9 0 := joinBlocks b108 b109
  have b111 : passed 8 1163 := fromEdges (by decide +kernel) b110
  have b112 : edgeBlock 8 239 0 1 := fromChild (p := 1163) (by decide +kernel) b111
  have b113 : edgeBlock 8 239 1 0 := joinBlocks b99 b112
  have b114 : edgeBlock 8 239 1 2 := by decide +kernel
  have b115 : edgeBlock 8 239 2 0 := joinBlocks b113 b114
  have b116 : edgeBlock 8 239 2 4 := by decide +kernel
  have b117 : edgeBlock 8 239 3 0 := joinBlocks b115 b116
  have b118 : edgeBlock 8 239 3 8 := by decide +kernel
  have b119 : edgeBlock 8 239 4 0 := joinBlocks b117 b118
  have b120 : edgeBlock 8 239 4 16 := by decide +kernel
  have b121 : edgeBlock 8 239 5 0 := joinBlocks b119 b120
  have b122 : edgeBlock 8 239 5 32 := by decide +kernel
  have b123 : edgeBlock 8 239 6 0 := joinBlocks b121 b122
  have b124 : edgeBlock 8 239 6 64 := by decide +kernel
  have b125 : edgeBlock 8 239 7 0 := joinBlocks b123 b124
  have b126 : edgeBlock 8 239 7 128 := by decide +kernel
  have b127 : edgeBlock 8 239 8 0 := joinBlocks b125 b126
  exact ⟨b98, b127⟩

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 9 19 1 4 ∧ edgeBlock 7 1231 6 0 ∧ edgeBlock 7 1231 6 64 := by
  have b128 : edgeBlock 8 239 8 256 := by decide +kernel
  have b129 : edgeBlock 8 239 9 0 := joinBlocks grp3.2 b128
  have b130 : edgeBlock 8 239 9 512 := by decide +kernel
  have b131 : edgeBlock 8 239 10 0 := joinBlocks b129 b130
  have b132 : passed 9 239 := fromEdges (by decide +kernel) b131
  have b133 : edgeBlock 9 19 0 4 := fromChild (p := 239) (by decide +kernel) b132
  have b134 : edgeBlock 9 19 0 5 := by decide +kernel
  have b135 : edgeBlock 9 19 1 4 := joinBlocks b133 b134
  have b136 : edgeBlock 6 6659 5 0 := by decide +kernel
  have b137 : edgeBlock 6 6659 5 32 := by decide +kernel
  have b138 : edgeBlock 6 6659 6 0 := joinBlocks b136 b137
  have b139 : edgeBlock 6 6659 6 64 := by decide +kernel
  have b140 : edgeBlock 6 6659 7 0 := joinBlocks b138 b139
  have b141 : edgeBlock 6 6659 7 128 := by decide +kernel
  have b142 : edgeBlock 6 6659 8 0 := joinBlocks b140 b141
  have b143 : edgeBlock 6 6659 8 256 := by decide +kernel
  have b144 : edgeBlock 6 6659 9 0 := joinBlocks b142 b143
  have b145 : passed 7 6659 := fromEdges (by decide +kernel) b144
  have b146 : edgeBlock 7 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b145
  have b147 : edgeBlock 7 1231 0 1 := by decide +kernel
  have b148 : edgeBlock 7 1231 1 0 := joinBlocks b146 b147
  have b149 : edgeBlock 7 1231 1 2 := by decide +kernel
  have b150 : edgeBlock 7 1231 2 0 := joinBlocks b148 b149
  have b151 : edgeBlock 7 1231 2 4 := by decide +kernel
  have b152 : edgeBlock 7 1231 3 0 := joinBlocks b150 b151
  have b153 : edgeBlock 7 1231 3 8 := by decide +kernel
  have b154 : edgeBlock 7 1231 4 0 := joinBlocks b152 b153
  have b155 : edgeBlock 7 1231 4 16 := by decide +kernel
  have b156 : edgeBlock 7 1231 5 0 := joinBlocks b154 b155
  have b157 : edgeBlock 7 1231 5 32 := by decide +kernel
  have b158 : edgeBlock 7 1231 6 0 := joinBlocks b156 b157
  have b159 : edgeBlock 7 1231 6 64 := by decide +kernel
  exact ⟨b135, b158, b159⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 9 19 3 0 ∧ edgeBlock 9 19 0 8 := by
  have b160 : edgeBlock 7 1231 7 0 := joinBlocks grp4.2.1 grp4.2.2
  have b161 : edgeBlock 7 1231 7 128 := by decide +kernel
  have b162 : edgeBlock 7 1231 8 0 := joinBlocks b160 b161
  have b163 : edgeBlock 7 1231 8 256 := by decide +kernel
  have b164 : edgeBlock 7 1231 9 0 := joinBlocks b162 b163
  have b165 : passed 8 1231 := fromEdges (by decide +kernel) b164
  have b166 : edgeBlock 8 389 0 0 := fromChild (p := 1231) (by decide +kernel) b165
  have b167 : edgeBlock 8 389 0 1 := by decide +kernel
  have b168 : edgeBlock 8 389 1 0 := joinBlocks b166 b167
  have b169 : edgeBlock 8 389 1 2 := by decide +kernel
  have b170 : edgeBlock 8 389 2 0 := joinBlocks b168 b169
  have b171 : edgeBlock 8 389 2 4 := by decide +kernel
  have b172 : edgeBlock 8 389 3 0 := joinBlocks b170 b171
  have b173 : edgeBlock 8 389 3 8 := by decide +kernel
  have b174 : edgeBlock 8 389 4 0 := joinBlocks b172 b173
  have b175 : edgeBlock 8 389 4 16 := by decide +kernel
  have b176 : edgeBlock 8 389 5 0 := joinBlocks b174 b175
  have b177 : edgeBlock 8 389 5 32 := by decide +kernel
  have b178 : edgeBlock 8 389 6 0 := joinBlocks b176 b177
  have b179 : edgeBlock 8 389 6 64 := by decide +kernel
  have b180 : edgeBlock 8 389 7 0 := joinBlocks b178 b179
  have b181 : edgeBlock 8 389 7 128 := by decide +kernel
  have b182 : edgeBlock 8 389 8 0 := joinBlocks b180 b181
  have b183 : edgeBlock 8 389 8 256 := by decide +kernel
  have b184 : edgeBlock 8 389 9 0 := joinBlocks b182 b183
  have b185 : passed 9 389 := fromEdges (by decide +kernel) b184
  have b186 : edgeBlock 9 19 0 6 := fromChild (p := 389) (by decide +kernel) b185
  have b187 : edgeBlock 9 19 0 7 := by decide +kernel
  have b188 : edgeBlock 9 19 1 6 := joinBlocks b186 b187
  have b189 : edgeBlock 9 19 2 4 := joinBlocks grp4.1 b188
  have b190 : edgeBlock 9 19 3 0 := joinBlocks grp3.1 b189
  have b191 : edgeBlock 9 19 0 8 := by decide +kernel
  exact ⟨b190, b191⟩

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 8 347 4 0 ∧ edgeBlock 8 347 4 16 := by
  have b192 : edgeBlock 8 347 0 0 := by decide +kernel
  have b193 : edgeBlock 7 3049 2 0 := by decide +kernel
  have b194 : edgeBlock 7 3049 2 4 := by decide +kernel
  have b195 : edgeBlock 7 3049 3 0 := joinBlocks b193 b194
  have b196 : edgeBlock 7 3049 3 8 := by decide +kernel
  have b197 : edgeBlock 7 3049 4 0 := joinBlocks b195 b196
  have b198 : edgeBlock 7 3049 4 16 := by decide +kernel
  have b199 : edgeBlock 7 3049 5 0 := joinBlocks b197 b198
  have b200 : edgeBlock 7 3049 5 32 := by decide +kernel
  have b201 : edgeBlock 7 3049 6 0 := joinBlocks b199 b200
  have b202 : edgeBlock 7 3049 6 64 := by decide +kernel
  have b203 : edgeBlock 7 3049 7 0 := joinBlocks b201 b202
  have b204 : edgeBlock 7 3049 7 128 := by decide +kernel
  have b205 : edgeBlock 7 3049 8 0 := joinBlocks b203 b204
  have b206 : passed 8 3049 := fromEdges (by decide +kernel) b205
  have b207 : edgeBlock 8 347 0 1 := fromChild (p := 3049) (by decide +kernel) b206
  have b208 : edgeBlock 8 347 1 0 := joinBlocks b192 b207
  have b209 : edgeBlock 8 347 0 2 := by decide +kernel
  have b210 : edgeBlock 7 2423 6 0 := by decide +kernel
  have b211 : edgeBlock 7 2423 6 64 := by decide +kernel
  have b212 : edgeBlock 7 2423 7 0 := joinBlocks b210 b211
  have b213 : edgeBlock 7 2423 7 128 := by decide +kernel
  have b214 : edgeBlock 7 2423 8 0 := joinBlocks b212 b213
  have b215 : passed 8 2423 := fromEdges (by decide +kernel) b214
  have b216 : edgeBlock 8 347 0 3 := fromChild (p := 2423) (by decide +kernel) b215
  have b217 : edgeBlock 8 347 1 2 := joinBlocks b209 b216
  have b218 : edgeBlock 8 347 2 0 := joinBlocks b208 b217
  have b219 : edgeBlock 8 347 2 4 := by decide +kernel
  have b220 : edgeBlock 8 347 3 0 := joinBlocks b218 b219
  have b221 : edgeBlock 8 347 3 8 := by decide +kernel
  have b222 : edgeBlock 8 347 4 0 := joinBlocks b220 b221
  have b223 : edgeBlock 8 347 4 16 := by decide +kernel
  exact ⟨b222, b223⟩

set_option maxHeartbeats 0 in
private theorem grp7 : passed 9 347 ∧ edgeBlock 9 19 2 8 ∧ edgeBlock 9 19 1 12 ∧ edgeBlock 9 19 0 14 ∧ passed 9 613 := by
  have b224 : edgeBlock 8 347 5 0 := joinBlocks grp6.1 grp6.2
  have b225 : edgeBlock 8 347 5 32 := by decide +kernel
  have b226 : edgeBlock 8 347 6 0 := joinBlocks b224 b225
  have b227 : edgeBlock 8 347 6 64 := by decide +kernel
  have b228 : edgeBlock 8 347 7 0 := joinBlocks b226 b227
  have b229 : edgeBlock 8 347 7 128 := by decide +kernel
  have b230 : edgeBlock 8 347 8 0 := joinBlocks b228 b229
  have b231 : edgeBlock 8 347 8 256 := by decide +kernel
  have b232 : edgeBlock 8 347 9 0 := joinBlocks b230 b231
  have b233 : passed 9 347 := fromEdges (by decide +kernel) b232
  have b234 : edgeBlock 9 19 0 9 := fromChild (p := 347) (by decide +kernel) b233
  have b235 : edgeBlock 9 19 1 8 := joinBlocks grp5.2 b234
  have b236 : edgeBlock 9 19 1 10 := by decide +kernel
  have b237 : edgeBlock 9 19 2 8 := joinBlocks b235 b236
  have b238 : edgeBlock 9 19 1 12 := by decide +kernel
  have b239 : edgeBlock 9 19 0 14 := by decide +kernel
  have b240 : edgeBlock 8 613 1 0 := by decide +kernel
  have b241 : edgeBlock 8 613 1 2 := by decide +kernel
  have b242 : edgeBlock 8 613 2 0 := joinBlocks b240 b241
  have b243 : edgeBlock 8 613 2 4 := by decide +kernel
  have b244 : edgeBlock 8 613 3 0 := joinBlocks b242 b243
  have b245 : edgeBlock 8 613 3 8 := by decide +kernel
  have b246 : edgeBlock 8 613 4 0 := joinBlocks b244 b245
  have b247 : edgeBlock 8 613 4 16 := by decide +kernel
  have b248 : edgeBlock 8 613 5 0 := joinBlocks b246 b247
  have b249 : edgeBlock 8 613 5 32 := by decide +kernel
  have b250 : edgeBlock 8 613 6 0 := joinBlocks b248 b249
  have b251 : edgeBlock 8 613 6 64 := by decide +kernel
  have b252 : edgeBlock 8 613 7 0 := joinBlocks b250 b251
  have b253 : edgeBlock 8 613 7 128 := by decide +kernel
  have b254 : edgeBlock 8 613 8 0 := joinBlocks b252 b253
  have b255 : passed 9 613 := fromEdges (by decide +kernel) b254
  exact ⟨b233, b237, b238, b239, b255⟩

set_option maxHeartbeats 0 in
private theorem grp8 : passed 9 563 ∧ edgeBlock 9 19 5 0 ∧ edgeBlock 9 19 4 32 ∧ edgeBlock 9 19 2 48 ∧ edgeBlock 9 19 2 52 := by
  have b256 : edgeBlock 9 19 0 15 := fromChild (p := 613) (by decide +kernel) grp7.2.2.2.2
  have b257 : edgeBlock 9 19 1 14 := joinBlocks grp7.2.2.2.1 b256
  have b258 : edgeBlock 9 19 2 12 := joinBlocks grp7.2.2.1 b257
  have b259 : edgeBlock 9 19 3 8 := joinBlocks grp7.2.1 b258
  have b260 : edgeBlock 9 19 4 0 := joinBlocks grp5.1 b259
  have b261 : edgeBlock 9 19 1 16 := by decide +kernel
  have b262 : edgeBlock 9 19 0 18 := by decide +kernel
  have b263 : edgeBlock 8 563 4 0 := by decide +kernel
  have b264 : edgeBlock 8 563 4 16 := by decide +kernel
  have b265 : edgeBlock 8 563 5 0 := joinBlocks b263 b264
  have b266 : edgeBlock 8 563 5 32 := by decide +kernel
  have b267 : edgeBlock 8 563 6 0 := joinBlocks b265 b266
  have b268 : edgeBlock 8 563 6 64 := by decide +kernel
  have b269 : edgeBlock 8 563 7 0 := joinBlocks b267 b268
  have b270 : edgeBlock 8 563 7 128 := by decide +kernel
  have b271 : edgeBlock 8 563 8 0 := joinBlocks b269 b270
  have b272 : passed 9 563 := fromEdges (by decide +kernel) b271
  have b273 : edgeBlock 9 19 0 19 := fromChild (p := 563) (by decide +kernel) b272
  have b274 : edgeBlock 9 19 1 18 := joinBlocks b262 b273
  have b275 : edgeBlock 9 19 2 16 := joinBlocks b261 b274
  have b276 : edgeBlock 9 19 2 20 := by decide +kernel
  have b277 : edgeBlock 9 19 3 16 := joinBlocks b275 b276
  have b278 : edgeBlock 9 19 3 24 := by decide +kernel
  have b279 : edgeBlock 9 19 4 16 := joinBlocks b277 b278
  have b280 : edgeBlock 9 19 5 0 := joinBlocks b260 b279
  have b281 : edgeBlock 9 19 3 32 := by decide +kernel
  have b282 : edgeBlock 9 19 3 40 := by decide +kernel
  have b283 : edgeBlock 9 19 4 32 := joinBlocks b281 b282
  have b284 : edgeBlock 9 19 1 48 := by decide +kernel
  have b285 : edgeBlock 9 19 1 50 := by decide +kernel
  have b286 : edgeBlock 9 19 2 48 := joinBlocks b284 b285
  have b287 : edgeBlock 9 19 2 52 := by decide +kernel
  exact ⟨b272, b280, b283, b286, b287⟩

set_option maxHeartbeats 0 in
private theorem grp9 : seedBlock 1 0 ∧ edgeBlock 7 769 2 0 ∧ edgeBlock 7 769 0 4 ∧ edgeBlock 7 769 0 5 := by
  have b288 : edgeBlock 9 19 3 48 := joinBlocks grp8.2.2.2.1 grp8.2.2.2.2
  have b289 : edgeBlock 9 19 3 56 := by decide +kernel
  have b290 : edgeBlock 9 19 4 48 := joinBlocks b288 b289
  have b291 : edgeBlock 9 19 5 32 := joinBlocks grp8.2.2.1 b290
  have b292 : edgeBlock 9 19 6 0 := joinBlocks grp8.2.1 b291
  have b293 : edgeBlock 9 19 5 64 := by decide +kernel
  have b294 : edgeBlock 9 19 5 96 := by decide +kernel
  have b295 : edgeBlock 9 19 6 64 := joinBlocks b293 b294
  have b296 : edgeBlock 9 19 7 0 := joinBlocks b292 b295
  have b297 : edgeBlock 9 19 6 128 := by decide +kernel
  have b298 : edgeBlock 9 19 6 192 := by decide +kernel
  have b299 : edgeBlock 9 19 7 128 := joinBlocks b297 b298
  have b300 : edgeBlock 9 19 8 0 := joinBlocks b296 b299
  have b301 : edgeBlock 9 19 8 256 := by decide +kernel
  have b302 : edgeBlock 9 19 9 0 := joinBlocks b300 b301
  have b303 : edgeBlock 9 19 9 512 := by decide +kernel
  have b304 : edgeBlock 9 19 10 0 := joinBlocks b302 b303
  have b305 : edgeBlock 9 19 9 1024 := by decide +kernel
  have b306 : edgeBlock 9 19 9 1536 := by decide +kernel
  have b307 : edgeBlock 9 19 10 1024 := joinBlocks b305 b306
  have b308 : edgeBlock 9 19 11 0 := joinBlocks b304 b307
  have b309 : passed 10 19 := fromEdges (by decide +kernel) b308
  have b310 : seedBlock 0 0 := seedFromChild b309
  have b311 : seedBlock 0 1 := by decide +kernel
  have b312 : seedBlock 1 0 := joinBlocks b310 b311
  have b313 : edgeBlock 7 769 2 0 := by decide +kernel
  have b314 : edgeBlock 6 11321 7 0 := by decide +kernel
  have b315 : edgeBlock 6 11321 7 128 := by decide +kernel
  have b316 : edgeBlock 6 11321 8 0 := joinBlocks b314 b315
  have b317 : passed 7 11321 := fromEdges (by decide +kernel) b316
  have b318 : edgeBlock 7 769 0 4 := fromChild (p := 11321) (by decide +kernel) b317
  have b319 : edgeBlock 7 769 0 5 := by decide +kernel
  exact ⟨b312, b313, b318, b319⟩

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 8 103 0 0 ∧ edgeBlock 7 557 1 0 ∧ edgeBlock 7 557 0 2 ∧ passed 5 193741 := by
  have b320 : edgeBlock 7 769 1 4 := joinBlocks grp9.2.2.1 grp9.2.2.2
  have b321 : edgeBlock 7 769 1 6 := by decide +kernel
  have b322 : edgeBlock 7 769 2 4 := joinBlocks b320 b321
  have b323 : edgeBlock 7 769 3 0 := joinBlocks grp9.2.1 b322
  have b324 : edgeBlock 7 769 3 8 := by decide +kernel
  have b325 : edgeBlock 7 769 4 0 := joinBlocks b323 b324
  have b326 : edgeBlock 7 769 4 16 := by decide +kernel
  have b327 : edgeBlock 7 769 5 0 := joinBlocks b325 b326
  have b328 : edgeBlock 7 769 5 32 := by decide +kernel
  have b329 : edgeBlock 7 769 6 0 := joinBlocks b327 b328
  have b330 : edgeBlock 7 769 6 64 := by decide +kernel
  have b331 : edgeBlock 7 769 7 0 := joinBlocks b329 b330
  have b332 : edgeBlock 7 769 7 128 := by decide +kernel
  have b333 : edgeBlock 7 769 8 0 := joinBlocks b331 b332
  have b334 : edgeBlock 7 769 8 256 := by decide +kernel
  have b335 : edgeBlock 7 769 9 0 := joinBlocks b333 b334
  have b336 : edgeBlock 7 769 9 512 := by decide +kernel
  have b337 : edgeBlock 7 769 10 0 := joinBlocks b335 b336
  have b338 : passed 8 769 := fromEdges (by decide +kernel) b337
  have b339 : edgeBlock 8 103 0 0 := fromChild (p := 769) (by decide +kernel) b338
  have b340 : edgeBlock 7 557 1 0 := by decide +kernel
  have b341 : edgeBlock 7 557 0 2 := by decide +kernel
  have b342 : edgeBlock 4 193741 4 0 := by decide +kernel
  have b343 : edgeBlock 4 193741 4 16 := by decide +kernel
  have b344 : edgeBlock 4 193741 5 0 := joinBlocks b342 b343
  have b345 : edgeBlock 4 193741 5 32 := by decide +kernel
  have b346 : edgeBlock 4 193741 6 0 := joinBlocks b344 b345
  have b347 : edgeBlock 4 193741 6 64 := by decide +kernel
  have b348 : edgeBlock 4 193741 7 0 := joinBlocks b346 b347
  have b349 : edgeBlock 4 193741 7 128 := by decide +kernel
  have b350 : edgeBlock 4 193741 8 0 := joinBlocks b348 b349
  have b351 : passed 5 193741 := fromEdges (by decide +kernel) b350
  exact ⟨b339, b340, b341, b351⟩

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 6 7933 6 0 ∧ edgeBlock 6 7933 6 64 := by
  have b352 : edgeBlock 5 36697 0 0 := fromChild (p := 193741) (by decide +kernel) grp10.2.2.2
  have b353 : edgeBlock 5 36697 0 1 := by decide +kernel
  have b354 : edgeBlock 5 36697 1 0 := joinBlocks b352 b353
  have b355 : edgeBlock 5 36697 1 2 := by decide +kernel
  have b356 : edgeBlock 5 36697 2 0 := joinBlocks b354 b355
  have b357 : edgeBlock 5 36697 2 4 := by decide +kernel
  have b358 : edgeBlock 5 36697 3 0 := joinBlocks b356 b357
  have b359 : edgeBlock 5 36697 3 8 := by decide +kernel
  have b360 : edgeBlock 5 36697 4 0 := joinBlocks b358 b359
  have b361 : edgeBlock 5 36697 4 16 := by decide +kernel
  have b362 : edgeBlock 5 36697 5 0 := joinBlocks b360 b361
  have b363 : edgeBlock 5 36697 5 32 := by decide +kernel
  have b364 : edgeBlock 5 36697 6 0 := joinBlocks b362 b363
  have b365 : edgeBlock 5 36697 6 64 := by decide +kernel
  have b366 : edgeBlock 5 36697 7 0 := joinBlocks b364 b365
  have b367 : edgeBlock 5 36697 7 128 := by decide +kernel
  have b368 : edgeBlock 5 36697 8 0 := joinBlocks b366 b367
  have b369 : passed 6 36697 := fromEdges (by decide +kernel) b368
  have b370 : edgeBlock 6 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b369
  have b371 : edgeBlock 6 7933 0 1 := by decide +kernel
  have b372 : edgeBlock 6 7933 1 0 := joinBlocks b370 b371
  have b373 : edgeBlock 6 7933 1 2 := by decide +kernel
  have b374 : edgeBlock 6 7933 2 0 := joinBlocks b372 b373
  have b375 : edgeBlock 6 7933 2 4 := by decide +kernel
  have b376 : edgeBlock 6 7933 3 0 := joinBlocks b374 b375
  have b377 : edgeBlock 6 7933 3 8 := by decide +kernel
  have b378 : edgeBlock 6 7933 4 0 := joinBlocks b376 b377
  have b379 : edgeBlock 6 7933 4 16 := by decide +kernel
  have b380 : edgeBlock 6 7933 5 0 := joinBlocks b378 b379
  have b381 : edgeBlock 6 7933 5 32 := by decide +kernel
  have b382 : edgeBlock 6 7933 6 0 := joinBlocks b380 b381
  have b383 : edgeBlock 6 7933 6 64 := by decide +kernel
  exact ⟨b382, b383⟩

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 7 557 3 0 ∧ edgeBlock 7 557 2 8 ∧ edgeBlock 7 557 1 12 ∧ edgeBlock 7 557 1 14 := by
  have b384 : edgeBlock 6 7933 7 0 := joinBlocks grp11.1 grp11.2
  have b385 : edgeBlock 6 7933 7 128 := by decide +kernel
  have b386 : edgeBlock 6 7933 8 0 := joinBlocks b384 b385
  have b387 : edgeBlock 6 7933 8 256 := by decide +kernel
  have b388 : edgeBlock 6 7933 9 0 := joinBlocks b386 b387
  have b389 : passed 7 7933 := fromEdges (by decide +kernel) b388
  have b390 : edgeBlock 7 557 0 3 := fromChild (p := 7933) (by decide +kernel) b389
  have b391 : edgeBlock 7 557 1 2 := joinBlocks grp10.2.2.1 b390
  have b392 : edgeBlock 7 557 2 0 := joinBlocks grp10.2.1 b391
  have b393 : edgeBlock 6 4679 3 0 := by decide +kernel
  have b394 : edgeBlock 6 4679 3 8 := by decide +kernel
  have b395 : edgeBlock 6 4679 4 0 := joinBlocks b393 b394
  have b396 : edgeBlock 6 4679 4 16 := by decide +kernel
  have b397 : edgeBlock 6 4679 5 0 := joinBlocks b395 b396
  have b398 : edgeBlock 6 4679 5 32 := by decide +kernel
  have b399 : edgeBlock 6 4679 6 0 := joinBlocks b397 b398
  have b400 : edgeBlock 6 4679 6 64 := by decide +kernel
  have b401 : edgeBlock 6 4679 7 0 := joinBlocks b399 b400
  have b402 : edgeBlock 6 4679 7 128 := by decide +kernel
  have b403 : edgeBlock 6 4679 8 0 := joinBlocks b401 b402
  have b404 : edgeBlock 6 4679 8 256 := by decide +kernel
  have b405 : edgeBlock 6 4679 9 0 := joinBlocks b403 b404
  have b406 : passed 7 4679 := fromEdges (by decide +kernel) b405
  have b407 : edgeBlock 7 557 0 4 := fromChild (p := 4679) (by decide +kernel) b406
  have b408 : edgeBlock 7 557 0 5 := by decide +kernel
  have b409 : edgeBlock 7 557 1 4 := joinBlocks b407 b408
  have b410 : edgeBlock 7 557 1 6 := by decide +kernel
  have b411 : edgeBlock 7 557 2 4 := joinBlocks b409 b410
  have b412 : edgeBlock 7 557 3 0 := joinBlocks b392 b411
  have b413 : edgeBlock 7 557 2 8 := by decide +kernel
  have b414 : edgeBlock 7 557 1 12 := by decide +kernel
  have b415 : edgeBlock 7 557 1 14 := by decide +kernel
  exact ⟨b412, b413, b414, b415⟩

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 8 103 2 0 ∧ edgeBlock 8 103 1 4 ∧ edgeBlock 8 103 0 6 ∧ edgeBlock 7 1327 0 0 ∧ edgeBlock 7 1327 0 1 := by
  have b416 : edgeBlock 7 557 2 12 := joinBlocks grp12.2.2.1 grp12.2.2.2
  have b417 : edgeBlock 7 557 3 8 := joinBlocks grp12.2.1 b416
  have b418 : edgeBlock 7 557 4 0 := joinBlocks grp12.1 b417
  have b419 : edgeBlock 7 557 4 16 := by decide +kernel
  have b420 : edgeBlock 7 557 5 0 := joinBlocks b418 b419
  have b421 : edgeBlock 7 557 5 32 := by decide +kernel
  have b422 : edgeBlock 7 557 6 0 := joinBlocks b420 b421
  have b423 : edgeBlock 7 557 6 64 := by decide +kernel
  have b424 : edgeBlock 7 557 7 0 := joinBlocks b422 b423
  have b425 : edgeBlock 7 557 7 128 := by decide +kernel
  have b426 : edgeBlock 7 557 8 0 := joinBlocks b424 b425
  have b427 : edgeBlock 7 557 8 256 := by decide +kernel
  have b428 : edgeBlock 7 557 9 0 := joinBlocks b426 b427
  have b429 : edgeBlock 7 557 9 512 := by decide +kernel
  have b430 : edgeBlock 7 557 10 0 := joinBlocks b428 b429
  have b431 : passed 8 557 := fromEdges (by decide +kernel) b430
  have b432 : edgeBlock 8 103 0 1 := fromChild (p := 557) (by decide +kernel) b431
  have b433 : edgeBlock 8 103 1 0 := joinBlocks grp10.1 b432
  have b434 : edgeBlock 8 103 1 2 := by decide +kernel
  have b435 : edgeBlock 8 103 2 0 := joinBlocks b433 b434
  have b436 : edgeBlock 8 103 1 4 := by decide +kernel
  have b437 : edgeBlock 8 103 0 6 := by decide +kernel
  have b438 : edgeBlock 6 6899 6 0 := by decide +kernel
  have b439 : edgeBlock 6 6899 6 64 := by decide +kernel
  have b440 : edgeBlock 6 6899 7 0 := joinBlocks b438 b439
  have b441 : edgeBlock 6 6899 7 128 := by decide +kernel
  have b442 : edgeBlock 6 6899 8 0 := joinBlocks b440 b441
  have b443 : edgeBlock 6 6899 8 256 := by decide +kernel
  have b444 : edgeBlock 6 6899 9 0 := joinBlocks b442 b443
  have b445 : passed 7 6899 := fromEdges (by decide +kernel) b444
  have b446 : edgeBlock 7 1327 0 0 := fromChild (p := 6899) (by decide +kernel) b445
  have b447 : edgeBlock 7 1327 0 1 := by decide +kernel
  exact ⟨b435, b436, b437, b446, b447⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 8 103 4 0 ∧ edgeBlock 6 12959 6 0 ∧ edgeBlock 6 12959 6 64 := by
  have b448 : edgeBlock 7 1327 1 0 := joinBlocks grp13.2.2.2.1 grp13.2.2.2.2
  have b449 : edgeBlock 7 1327 1 2 := by decide +kernel
  have b450 : edgeBlock 7 1327 2 0 := joinBlocks b448 b449
  have b451 : edgeBlock 7 1327 2 4 := by decide +kernel
  have b452 : edgeBlock 7 1327 3 0 := joinBlocks b450 b451
  have b453 : edgeBlock 7 1327 3 8 := by decide +kernel
  have b454 : edgeBlock 7 1327 4 0 := joinBlocks b452 b453
  have b455 : edgeBlock 7 1327 4 16 := by decide +kernel
  have b456 : edgeBlock 7 1327 5 0 := joinBlocks b454 b455
  have b457 : edgeBlock 7 1327 5 32 := by decide +kernel
  have b458 : edgeBlock 7 1327 6 0 := joinBlocks b456 b457
  have b459 : edgeBlock 7 1327 6 64 := by decide +kernel
  have b460 : edgeBlock 7 1327 7 0 := joinBlocks b458 b459
  have b461 : edgeBlock 7 1327 7 128 := by decide +kernel
  have b462 : edgeBlock 7 1327 8 0 := joinBlocks b460 b461
  have b463 : edgeBlock 7 1327 8 256 := by decide +kernel
  have b464 : edgeBlock 7 1327 9 0 := joinBlocks b462 b463
  have b465 : passed 8 1327 := fromEdges (by decide +kernel) b464
  have b466 : edgeBlock 8 103 0 7 := fromChild (p := 1327) (by decide +kernel) b465
  have b467 : edgeBlock 8 103 1 6 := joinBlocks grp13.2.2.1 b466
  have b468 : edgeBlock 8 103 2 4 := joinBlocks grp13.2.1 b467
  have b469 : edgeBlock 8 103 3 0 := joinBlocks grp13.1 b468
  have b470 : edgeBlock 8 103 2 8 := by decide +kernel
  have b471 : edgeBlock 8 103 2 12 := by decide +kernel
  have b472 : edgeBlock 8 103 3 8 := joinBlocks b470 b471
  have b473 : edgeBlock 8 103 4 0 := joinBlocks b469 b472
  have b474 : edgeBlock 6 12959 4 0 := by decide +kernel
  have b475 : edgeBlock 6 12959 4 16 := by decide +kernel
  have b476 : edgeBlock 6 12959 5 0 := joinBlocks b474 b475
  have b477 : edgeBlock 6 12959 5 32 := by decide +kernel
  have b478 : edgeBlock 6 12959 6 0 := joinBlocks b476 b477
  have b479 : edgeBlock 6 12959 6 64 := by decide +kernel
  exact ⟨b473, b478, b479⟩

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 8 103 5 0 := by
  have b480 : edgeBlock 6 12959 7 0 := joinBlocks grp14.2.1 grp14.2.2
  have b481 : edgeBlock 6 12959 7 128 := by decide +kernel
  have b482 : edgeBlock 6 12959 8 0 := joinBlocks b480 b481
  have b483 : passed 7 12959 := fromEdges (by decide +kernel) b482
  have b484 : edgeBlock 7 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b483
  have b485 : edgeBlock 7 3191 0 1 := by decide +kernel
  have b486 : edgeBlock 7 3191 1 0 := joinBlocks b484 b485
  have b487 : edgeBlock 7 3191 1 2 := by decide +kernel
  have b488 : edgeBlock 7 3191 2 0 := joinBlocks b486 b487
  have b489 : edgeBlock 7 3191 2 4 := by decide +kernel
  have b490 : edgeBlock 7 3191 3 0 := joinBlocks b488 b489
  have b491 : edgeBlock 7 3191 3 8 := by decide +kernel
  have b492 : edgeBlock 7 3191 4 0 := joinBlocks b490 b491
  have b493 : edgeBlock 7 3191 4 16 := by decide +kernel
  have b494 : edgeBlock 7 3191 5 0 := joinBlocks b492 b493
  have b495 : edgeBlock 7 3191 5 32 := by decide +kernel
  have b496 : edgeBlock 7 3191 6 0 := joinBlocks b494 b495
  have b497 : edgeBlock 7 3191 6 64 := by decide +kernel
  have b498 : edgeBlock 7 3191 7 0 := joinBlocks b496 b497
  have b499 : edgeBlock 7 3191 7 128 := by decide +kernel
  have b500 : edgeBlock 7 3191 8 0 := joinBlocks b498 b499
  have b501 : passed 8 3191 := fromEdges (by decide +kernel) b500
  have b502 : edgeBlock 8 103 0 16 := fromChild (p := 3191) (by decide +kernel) b501
  have b503 : edgeBlock 8 103 0 17 := by decide +kernel
  have b504 : edgeBlock 8 103 1 16 := joinBlocks b502 b503
  have b505 : edgeBlock 8 103 1 18 := by decide +kernel
  have b506 : edgeBlock 8 103 2 16 := joinBlocks b504 b505
  have b507 : edgeBlock 8 103 2 20 := by decide +kernel
  have b508 : edgeBlock 8 103 3 16 := joinBlocks b506 b507
  have b509 : edgeBlock 8 103 3 24 := by decide +kernel
  have b510 : edgeBlock 8 103 4 16 := joinBlocks b508 b509
  have b511 : edgeBlock 8 103 5 0 := joinBlocks grp14.1 b510
  exact b511

set_option maxHeartbeats 0 in
private theorem grp16 : edgeBlock 9 23 1 0 ∧ edgeBlock 9 23 0 2 ∧ edgeBlock 7 887 10 0 := by
  have b512 : edgeBlock 8 103 5 32 := by decide +kernel
  have b513 : edgeBlock 8 103 6 0 := joinBlocks grp15 b512
  have b514 : edgeBlock 8 103 6 64 := by decide +kernel
  have b515 : edgeBlock 8 103 7 0 := joinBlocks b513 b514
  have b516 : edgeBlock 8 103 7 128 := by decide +kernel
  have b517 : edgeBlock 8 103 8 0 := joinBlocks b515 b516
  have b518 : edgeBlock 8 103 8 256 := by decide +kernel
  have b519 : edgeBlock 8 103 9 0 := joinBlocks b517 b518
  have b520 : edgeBlock 8 103 9 512 := by decide +kernel
  have b521 : edgeBlock 8 103 10 0 := joinBlocks b519 b520
  have b522 : edgeBlock 8 103 10 1024 := by decide +kernel
  have b523 : edgeBlock 8 103 11 0 := joinBlocks b521 b522
  have b524 : passed 9 103 := fromEdges (by decide +kernel) b523
  have b525 : edgeBlock 9 23 0 0 := fromChild (p := 103) (by decide +kernel) b524
  have b526 : edgeBlock 9 23 0 1 := by decide +kernel
  have b527 : edgeBlock 9 23 1 0 := joinBlocks b525 b526
  have b528 : edgeBlock 9 23 0 2 := by decide +kernel
  have b529 : edgeBlock 7 887 3 0 := by decide +kernel
  have b530 : edgeBlock 7 887 3 8 := by decide +kernel
  have b531 : edgeBlock 7 887 4 0 := joinBlocks b529 b530
  have b532 : edgeBlock 7 887 4 16 := by decide +kernel
  have b533 : edgeBlock 7 887 5 0 := joinBlocks b531 b532
  have b534 : edgeBlock 7 887 5 32 := by decide +kernel
  have b535 : edgeBlock 7 887 6 0 := joinBlocks b533 b534
  have b536 : edgeBlock 7 887 6 64 := by decide +kernel
  have b537 : edgeBlock 7 887 7 0 := joinBlocks b535 b536
  have b538 : edgeBlock 7 887 7 128 := by decide +kernel
  have b539 : edgeBlock 7 887 8 0 := joinBlocks b537 b538
  have b540 : edgeBlock 7 887 8 256 := by decide +kernel
  have b541 : edgeBlock 7 887 9 0 := joinBlocks b539 b540
  have b542 : edgeBlock 7 887 9 512 := by decide +kernel
  have b543 : edgeBlock 7 887 10 0 := joinBlocks b541 b542
  exact ⟨b527, b528, b543⟩

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 8 191 9 0 := by
  have b544 : passed 8 887 := fromEdges (by decide +kernel) grp16.2.2
  have b545 : edgeBlock 8 191 0 0 := fromChild (p := 887) (by decide +kernel) b544
  have b546 : edgeBlock 8 191 0 1 := by decide +kernel
  have b547 : edgeBlock 8 191 1 0 := joinBlocks b545 b546
  have b548 : edgeBlock 8 191 1 2 := by decide +kernel
  have b549 : edgeBlock 8 191 2 0 := joinBlocks b547 b548
  have b550 : edgeBlock 8 191 2 4 := by decide +kernel
  have b551 : edgeBlock 8 191 3 0 := joinBlocks b549 b550
  have b552 : edgeBlock 8 191 2 8 := by decide +kernel
  have b553 : edgeBlock 8 191 0 12 := by decide +kernel
  have b554 : edgeBlock 7 4253 5 0 := by decide +kernel
  have b555 : edgeBlock 7 4253 5 32 := by decide +kernel
  have b556 : edgeBlock 7 4253 6 0 := joinBlocks b554 b555
  have b557 : edgeBlock 7 4253 6 64 := by decide +kernel
  have b558 : edgeBlock 7 4253 7 0 := joinBlocks b556 b557
  have b559 : passed 8 4253 := fromEdges (by decide +kernel) b558
  have b560 : edgeBlock 8 191 0 13 := fromChild (p := 4253) (by decide +kernel) b559
  have b561 : edgeBlock 8 191 1 12 := joinBlocks b553 b560
  have b562 : edgeBlock 8 191 1 14 := by decide +kernel
  have b563 : edgeBlock 8 191 2 12 := joinBlocks b561 b562
  have b564 : edgeBlock 8 191 3 8 := joinBlocks b552 b563
  have b565 : edgeBlock 8 191 4 0 := joinBlocks b551 b564
  have b566 : edgeBlock 8 191 4 16 := by decide +kernel
  have b567 : edgeBlock 8 191 5 0 := joinBlocks b565 b566
  have b568 : edgeBlock 8 191 5 32 := by decide +kernel
  have b569 : edgeBlock 8 191 6 0 := joinBlocks b567 b568
  have b570 : edgeBlock 8 191 6 64 := by decide +kernel
  have b571 : edgeBlock 8 191 7 0 := joinBlocks b569 b570
  have b572 : edgeBlock 8 191 7 128 := by decide +kernel
  have b573 : edgeBlock 8 191 8 0 := joinBlocks b571 b572
  have b574 : edgeBlock 8 191 8 256 := by decide +kernel
  have b575 : edgeBlock 8 191 9 0 := joinBlocks b573 b574
  exact b575

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 9 23 3 0 ∧ edgeBlock 9 23 2 8 ∧ edgeBlock 9 23 1 12 ∧ edgeBlock 9 23 0 14 ∧ edgeBlock 8 659 3 0 := by
  have b576 : edgeBlock 8 191 9 512 := by decide +kernel
  have b577 : edgeBlock 8 191 10 0 := joinBlocks grp17 b576
  have b578 : passed 9 191 := fromEdges (by decide +kernel) b577
  have b579 : edgeBlock 9 23 0 3 := fromChild (p := 191) (by decide +kernel) b578
  have b580 : edgeBlock 9 23 1 2 := joinBlocks grp16.2.1 b579
  have b581 : edgeBlock 9 23 2 0 := joinBlocks grp16.1 b580
  have b582 : edgeBlock 9 23 1 4 := by decide +kernel
  have b583 : edgeBlock 9 23 0 6 := by decide +kernel
  have b584 : edgeBlock 9 23 0 7 := fromChild (p := 347) (by decide +kernel) grp7.1
  have b585 : edgeBlock 9 23 1 6 := joinBlocks b583 b584
  have b586 : edgeBlock 9 23 2 4 := joinBlocks b582 b585
  have b587 : edgeBlock 9 23 3 0 := joinBlocks b581 b586
  have b588 : edgeBlock 9 23 2 8 := by decide +kernel
  have b589 : edgeBlock 9 23 1 12 := by decide +kernel
  have b590 : edgeBlock 9 23 0 14 := by decide +kernel
  have b591 : edgeBlock 7 4019 4 0 := by decide +kernel
  have b592 : edgeBlock 7 4019 4 16 := by decide +kernel
  have b593 : edgeBlock 7 4019 5 0 := joinBlocks b591 b592
  have b594 : edgeBlock 7 4019 5 32 := by decide +kernel
  have b595 : edgeBlock 7 4019 6 0 := joinBlocks b593 b594
  have b596 : edgeBlock 7 4019 6 64 := by decide +kernel
  have b597 : edgeBlock 7 4019 7 0 := joinBlocks b595 b596
  have b598 : edgeBlock 7 4019 7 128 := by decide +kernel
  have b599 : edgeBlock 7 4019 8 0 := joinBlocks b597 b598
  have b600 : passed 8 4019 := fromEdges (by decide +kernel) b599
  have b601 : edgeBlock 8 659 0 0 := fromChild (p := 4019) (by decide +kernel) b600
  have b602 : edgeBlock 8 659 0 1 := by decide +kernel
  have b603 : edgeBlock 8 659 1 0 := joinBlocks b601 b602
  have b604 : edgeBlock 8 659 1 2 := by decide +kernel
  have b605 : edgeBlock 8 659 2 0 := joinBlocks b603 b604
  have b606 : edgeBlock 8 659 2 4 := by decide +kernel
  have b607 : edgeBlock 8 659 3 0 := joinBlocks b605 b606
  exact ⟨b587, b588, b589, b590, b607⟩

set_option maxHeartbeats 0 in
private theorem grp19 : edgeBlock 9 23 5 0 ∧ edgeBlock 9 23 3 32 ∧ edgeBlock 9 23 3 40 := by
  have b608 : edgeBlock 8 659 3 8 := by decide +kernel
  have b609 : edgeBlock 8 659 4 0 := joinBlocks grp18.2.2.2.2 b608
  have b610 : edgeBlock 8 659 4 16 := by decide +kernel
  have b611 : edgeBlock 8 659 5 0 := joinBlocks b609 b610
  have b612 : edgeBlock 8 659 5 32 := by decide +kernel
  have b613 : edgeBlock 8 659 6 0 := joinBlocks b611 b612
  have b614 : edgeBlock 8 659 6 64 := by decide +kernel
  have b615 : edgeBlock 8 659 7 0 := joinBlocks b613 b614
  have b616 : edgeBlock 8 659 7 128 := by decide +kernel
  have b617 : edgeBlock 8 659 8 0 := joinBlocks b615 b616
  have b618 : passed 9 659 := fromEdges (by decide +kernel) b617
  have b619 : edgeBlock 9 23 0 15 := fromChild (p := 659) (by decide +kernel) b618
  have b620 : edgeBlock 9 23 1 14 := joinBlocks grp18.2.2.2.1 b619
  have b621 : edgeBlock 9 23 2 12 := joinBlocks grp18.2.2.1 b620
  have b622 : edgeBlock 9 23 3 8 := joinBlocks grp18.2.1 b621
  have b623 : edgeBlock 9 23 4 0 := joinBlocks grp18.1 b622
  have b624 : edgeBlock 9 23 1 16 := by decide +kernel
  have b625 : edgeBlock 9 23 0 18 := by decide +kernel
  have b626 : edgeBlock 9 23 0 19 := by decide +kernel
  have b627 : edgeBlock 9 23 1 18 := joinBlocks b625 b626
  have b628 : edgeBlock 9 23 2 16 := joinBlocks b624 b627
  have b629 : edgeBlock 9 23 2 20 := by decide +kernel
  have b630 : edgeBlock 9 23 3 16 := joinBlocks b628 b629
  have b631 : edgeBlock 9 23 3 24 := by decide +kernel
  have b632 : edgeBlock 9 23 4 16 := joinBlocks b630 b631
  have b633 : edgeBlock 9 23 5 0 := joinBlocks b623 b632
  have b634 : edgeBlock 9 23 2 32 := by decide +kernel
  have b635 : edgeBlock 9 23 1 36 := by decide +kernel
  have b636 : edgeBlock 9 23 1 38 := by decide +kernel
  have b637 : edgeBlock 9 23 2 36 := joinBlocks b635 b636
  have b638 : edgeBlock 9 23 3 32 := joinBlocks b634 b637
  have b639 : edgeBlock 9 23 3 40 := by decide +kernel
  exact ⟨b633, b638, b639⟩

set_option maxHeartbeats 0 in
private theorem grp20 : seedBlock 2 0 ∧ seedBlock 0 4 ∧ edgeBlock 8 137 1 0 ∧ edgeBlock 8 137 1 2 := by
  have b640 : edgeBlock 9 23 4 32 := joinBlocks grp19.2.1 grp19.2.2
  have b641 : edgeBlock 9 23 4 48 := by decide +kernel
  have b642 : edgeBlock 9 23 5 32 := joinBlocks b640 b641
  have b643 : edgeBlock 9 23 6 0 := joinBlocks grp19.1 b642
  have b644 : edgeBlock 9 23 5 64 := by decide +kernel
  have b645 : edgeBlock 9 23 5 96 := by decide +kernel
  have b646 : edgeBlock 9 23 6 64 := joinBlocks b644 b645
  have b647 : edgeBlock 9 23 7 0 := joinBlocks b643 b646
  have b648 : edgeBlock 9 23 7 128 := by decide +kernel
  have b649 : edgeBlock 9 23 8 0 := joinBlocks b647 b648
  have b650 : edgeBlock 9 23 8 256 := by decide +kernel
  have b651 : edgeBlock 9 23 9 0 := joinBlocks b649 b650
  have b652 : edgeBlock 9 23 9 512 := by decide +kernel
  have b653 : edgeBlock 9 23 10 0 := joinBlocks b651 b652
  have b654 : edgeBlock 9 23 10 1024 := by decide +kernel
  have b655 : edgeBlock 9 23 11 0 := joinBlocks b653 b654
  have b656 : passed 10 23 := fromEdges (by decide +kernel) b655
  have b657 : seedBlock 0 2 := seedFromChild b656
  have b658 : seedBlock 0 3 := by decide +kernel
  have b659 : seedBlock 1 2 := joinBlocks b657 b658
  have b660 : seedBlock 2 0 := joinBlocks grp9.1 b659
  have b661 : seedBlock 0 4 := by decide +kernel
  have b662 : edgeBlock 8 137 1 0 := by decide +kernel
  have b663 : edgeBlock 8 137 0 2 := by decide +kernel
  have b664 : edgeBlock 7 1597 7 0 := by decide +kernel
  have b665 : edgeBlock 7 1597 7 128 := by decide +kernel
  have b666 : edgeBlock 7 1597 8 0 := joinBlocks b664 b665
  have b667 : edgeBlock 7 1597 8 256 := by decide +kernel
  have b668 : edgeBlock 7 1597 9 0 := joinBlocks b666 b667
  have b669 : passed 8 1597 := fromEdges (by decide +kernel) b668
  have b670 : edgeBlock 8 137 0 3 := fromChild (p := 1597) (by decide +kernel) b669
  have b671 : edgeBlock 8 137 1 2 := joinBlocks b663 b670
  exact ⟨b660, b661, b662, b671⟩

set_option maxHeartbeats 0 in
private theorem grp21 : edgeBlock 9 29 0 0 ∧ edgeBlock 8 211 2 0 ∧ edgeBlock 8 211 1 4 ∧ edgeBlock 8 211 1 6 := by
  have b672 : edgeBlock 8 137 2 0 := joinBlocks grp20.2.2.1 grp20.2.2.2
  have b673 : edgeBlock 8 137 2 4 := by decide +kernel
  have b674 : edgeBlock 8 137 3 0 := joinBlocks b672 b673
  have b675 : edgeBlock 8 137 2 8 := by decide +kernel
  have b676 : edgeBlock 8 137 0 12 := by decide +kernel
  have b677 : edgeBlock 8 137 0 13 := by decide +kernel
  have b678 : edgeBlock 8 137 1 12 := joinBlocks b676 b677
  have b679 : edgeBlock 8 137 1 14 := by decide +kernel
  have b680 : edgeBlock 8 137 2 12 := joinBlocks b678 b679
  have b681 : edgeBlock 8 137 3 8 := joinBlocks b675 b680
  have b682 : edgeBlock 8 137 4 0 := joinBlocks b674 b681
  have b683 : edgeBlock 8 137 2 16 := by decide +kernel
  have b684 : edgeBlock 8 137 2 20 := by decide +kernel
  have b685 : edgeBlock 8 137 3 16 := joinBlocks b683 b684
  have b686 : edgeBlock 8 137 3 24 := by decide +kernel
  have b687 : edgeBlock 8 137 4 16 := joinBlocks b685 b686
  have b688 : edgeBlock 8 137 5 0 := joinBlocks b682 b687
  have b689 : edgeBlock 8 137 5 32 := by decide +kernel
  have b690 : edgeBlock 8 137 6 0 := joinBlocks b688 b689
  have b691 : edgeBlock 8 137 6 64 := by decide +kernel
  have b692 : edgeBlock 8 137 7 0 := joinBlocks b690 b691
  have b693 : edgeBlock 8 137 7 128 := by decide +kernel
  have b694 : edgeBlock 8 137 8 0 := joinBlocks b692 b693
  have b695 : edgeBlock 8 137 8 256 := by decide +kernel
  have b696 : edgeBlock 8 137 9 0 := joinBlocks b694 b695
  have b697 : edgeBlock 8 137 9 512 := by decide +kernel
  have b698 : edgeBlock 8 137 10 0 := joinBlocks b696 b697
  have b699 : passed 9 137 := fromEdges (by decide +kernel) b698
  have b700 : edgeBlock 9 29 0 0 := fromChild (p := 137) (by decide +kernel) b699
  have b701 : edgeBlock 8 211 2 0 := by decide +kernel
  have b702 : edgeBlock 8 211 1 4 := by decide +kernel
  have b703 : edgeBlock 8 211 1 6 := by decide +kernel
  exact ⟨b700, b701, b702, b703⟩

set_option maxHeartbeats 0 in
private theorem grp22 : edgeBlock 9 29 2 0 ∧ edgeBlock 8 317 0 0 := by
  have b704 : edgeBlock 8 211 2 4 := joinBlocks grp21.2.2.1 grp21.2.2.2
  have b705 : edgeBlock 8 211 3 0 := joinBlocks grp21.2.1 b704
  have b706 : edgeBlock 8 211 2 8 := by decide +kernel
  have b707 : edgeBlock 8 211 2 12 := by decide +kernel
  have b708 : edgeBlock 8 211 3 8 := joinBlocks b706 b707
  have b709 : edgeBlock 8 211 4 0 := joinBlocks b705 b708
  have b710 : edgeBlock 8 211 4 16 := by decide +kernel
  have b711 : edgeBlock 8 211 5 0 := joinBlocks b709 b710
  have b712 : edgeBlock 8 211 5 32 := by decide +kernel
  have b713 : edgeBlock 8 211 6 0 := joinBlocks b711 b712
  have b714 : edgeBlock 8 211 6 64 := by decide +kernel
  have b715 : edgeBlock 8 211 7 0 := joinBlocks b713 b714
  have b716 : edgeBlock 8 211 7 128 := by decide +kernel
  have b717 : edgeBlock 8 211 8 0 := joinBlocks b715 b716
  have b718 : edgeBlock 8 211 8 256 := by decide +kernel
  have b719 : edgeBlock 8 211 9 0 := joinBlocks b717 b718
  have b720 : edgeBlock 8 211 9 512 := by decide +kernel
  have b721 : edgeBlock 8 211 10 0 := joinBlocks b719 b720
  have b722 : passed 9 211 := fromEdges (by decide +kernel) b721
  have b723 : edgeBlock 9 29 0 1 := fromChild (p := 211) (by decide +kernel) b722
  have b724 : edgeBlock 9 29 1 0 := joinBlocks grp21.1 b723
  have b725 : edgeBlock 9 29 1 2 := by decide +kernel
  have b726 : edgeBlock 9 29 2 0 := joinBlocks b724 b725
  have b727 : edgeBlock 7 1123 6 0 := by decide +kernel
  have b728 : edgeBlock 7 1123 6 64 := by decide +kernel
  have b729 : edgeBlock 7 1123 7 0 := joinBlocks b727 b728
  have b730 : edgeBlock 7 1123 7 128 := by decide +kernel
  have b731 : edgeBlock 7 1123 8 0 := joinBlocks b729 b730
  have b732 : edgeBlock 7 1123 8 256 := by decide +kernel
  have b733 : edgeBlock 7 1123 9 0 := joinBlocks b731 b732
  have b734 : passed 8 1123 := fromEdges (by decide +kernel) b733
  have b735 : edgeBlock 8 317 0 0 := fromChild (p := 1123) (by decide +kernel) b734
  exact ⟨b726, b735⟩

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 9 29 1 4 ∧ edgeBlock 8 367 8 0 ∧ edgeBlock 8 367 8 256 := by
  have b736 : edgeBlock 8 317 0 1 := by decide +kernel
  have b737 : edgeBlock 8 317 1 0 := joinBlocks grp22.2 b736
  have b738 : edgeBlock 8 317 1 2 := by decide +kernel
  have b739 : edgeBlock 8 317 2 0 := joinBlocks b737 b738
  have b740 : edgeBlock 8 317 2 4 := by decide +kernel
  have b741 : edgeBlock 8 317 3 0 := joinBlocks b739 b740
  have b742 : edgeBlock 8 317 3 8 := by decide +kernel
  have b743 : edgeBlock 8 317 4 0 := joinBlocks b741 b742
  have b744 : edgeBlock 8 317 4 16 := by decide +kernel
  have b745 : edgeBlock 8 317 5 0 := joinBlocks b743 b744
  have b746 : edgeBlock 8 317 5 32 := by decide +kernel
  have b747 : edgeBlock 8 317 6 0 := joinBlocks b745 b746
  have b748 : edgeBlock 8 317 6 64 := by decide +kernel
  have b749 : edgeBlock 8 317 7 0 := joinBlocks b747 b748
  have b750 : edgeBlock 8 317 7 128 := by decide +kernel
  have b751 : edgeBlock 8 317 8 0 := joinBlocks b749 b750
  have b752 : edgeBlock 8 317 8 256 := by decide +kernel
  have b753 : edgeBlock 8 317 9 0 := joinBlocks b751 b752
  have b754 : passed 9 317 := fromEdges (by decide +kernel) b753
  have b755 : edgeBlock 9 29 0 4 := fromChild (p := 317) (by decide +kernel) b754
  have b756 : edgeBlock 9 29 0 5 := by decide +kernel
  have b757 : edgeBlock 9 29 1 4 := joinBlocks b755 b756
  have b758 : edgeBlock 8 367 4 0 := by decide +kernel
  have b759 : edgeBlock 8 367 4 16 := by decide +kernel
  have b760 : edgeBlock 8 367 5 0 := joinBlocks b758 b759
  have b761 : edgeBlock 8 367 5 32 := by decide +kernel
  have b762 : edgeBlock 8 367 6 0 := joinBlocks b760 b761
  have b763 : edgeBlock 8 367 6 64 := by decide +kernel
  have b764 : edgeBlock 8 367 7 0 := joinBlocks b762 b763
  have b765 : edgeBlock 8 367 7 128 := by decide +kernel
  have b766 : edgeBlock 8 367 8 0 := joinBlocks b764 b765
  have b767 : edgeBlock 8 367 8 256 := by decide +kernel
  exact ⟨b757, b766, b767⟩

set_option maxHeartbeats 0 in
private theorem grp24 : edgeBlock 9 29 5 0 ∧ edgeBlock 9 29 5 32 := by
  have b768 : edgeBlock 8 367 9 0 := joinBlocks grp23.2.1 grp23.2.2
  have b769 : passed 9 367 := fromEdges (by decide +kernel) b768
  have b770 : edgeBlock 9 29 0 6 := fromChild (p := 367) (by decide +kernel) b769
  have b771 : edgeBlock 9 29 0 7 := by decide +kernel
  have b772 : edgeBlock 9 29 1 6 := joinBlocks b770 b771
  have b773 : edgeBlock 9 29 2 4 := joinBlocks grp23.1 b772
  have b774 : edgeBlock 9 29 3 0 := joinBlocks grp22.1 b773
  have b775 : edgeBlock 9 29 2 8 := by decide +kernel
  have b776 : edgeBlock 8 587 5 0 := by decide +kernel
  have b777 : edgeBlock 8 587 5 32 := by decide +kernel
  have b778 : edgeBlock 8 587 6 0 := joinBlocks b776 b777
  have b779 : edgeBlock 8 587 6 64 := by decide +kernel
  have b780 : edgeBlock 8 587 7 0 := joinBlocks b778 b779
  have b781 : edgeBlock 8 587 7 128 := by decide +kernel
  have b782 : edgeBlock 8 587 8 0 := joinBlocks b780 b781
  have b783 : passed 9 587 := fromEdges (by decide +kernel) b782
  have b784 : edgeBlock 9 29 0 12 := fromChild (p := 587) (by decide +kernel) b783
  have b785 : edgeBlock 9 29 0 13 := by decide +kernel
  have b786 : edgeBlock 9 29 1 12 := joinBlocks b784 b785
  have b787 : edgeBlock 9 29 1 14 := by decide +kernel
  have b788 : edgeBlock 9 29 2 12 := joinBlocks b786 b787
  have b789 : edgeBlock 9 29 3 8 := joinBlocks b775 b788
  have b790 : edgeBlock 9 29 4 0 := joinBlocks b774 b789
  have b791 : edgeBlock 9 29 2 16 := by decide +kernel
  have b792 : edgeBlock 9 29 2 20 := by decide +kernel
  have b793 : edgeBlock 9 29 3 16 := joinBlocks b791 b792
  have b794 : edgeBlock 9 29 3 24 := by decide +kernel
  have b795 : edgeBlock 9 29 4 16 := joinBlocks b793 b794
  have b796 : edgeBlock 9 29 5 0 := joinBlocks b790 b795
  have b797 : edgeBlock 9 29 4 32 := by decide +kernel
  have b798 : edgeBlock 9 29 4 48 := by decide +kernel
  have b799 : edgeBlock 9 29 5 32 := joinBlocks b797 b798
  exact ⟨b796, b799⟩

set_option maxHeartbeats 0 in
private theorem grp25 : seedBlock 2 4 := by
  have b800 : edgeBlock 9 29 6 0 := joinBlocks grp24.1 grp24.2
  have b801 : edgeBlock 9 29 6 64 := by decide +kernel
  have b802 : edgeBlock 9 29 7 0 := joinBlocks b800 b801
  have b803 : edgeBlock 9 29 7 128 := by decide +kernel
  have b804 : edgeBlock 9 29 8 0 := joinBlocks b802 b803
  have b805 : edgeBlock 9 29 8 256 := by decide +kernel
  have b806 : edgeBlock 9 29 9 0 := joinBlocks b804 b805
  have b807 : edgeBlock 9 29 9 512 := by decide +kernel
  have b808 : edgeBlock 9 29 10 0 := joinBlocks b806 b807
  have b809 : edgeBlock 9 29 10 1024 := by decide +kernel
  have b810 : edgeBlock 9 29 11 0 := joinBlocks b808 b809
  have b811 : passed 10 29 := fromEdges (by decide +kernel) b810
  have b812 : seedBlock 0 5 := seedFromChild b811
  have b813 : seedBlock 1 4 := joinBlocks grp20.2.1 b812
  have b814 : edgeBlock 9 31 5 0 := by decide +kernel
  have b815 : edgeBlock 9 31 5 32 := by decide +kernel
  have b816 : edgeBlock 9 31 6 0 := joinBlocks b814 b815
  have b817 : edgeBlock 9 31 6 64 := by decide +kernel
  have b818 : edgeBlock 9 31 7 0 := joinBlocks b816 b817
  have b819 : edgeBlock 9 31 7 128 := by decide +kernel
  have b820 : edgeBlock 9 31 8 0 := joinBlocks b818 b819
  have b821 : edgeBlock 9 31 8 256 := by decide +kernel
  have b822 : edgeBlock 9 31 9 0 := joinBlocks b820 b821
  have b823 : edgeBlock 9 31 9 512 := by decide +kernel
  have b824 : edgeBlock 9 31 10 0 := joinBlocks b822 b823
  have b825 : edgeBlock 9 31 10 1024 := by decide +kernel
  have b826 : edgeBlock 9 31 11 0 := joinBlocks b824 b825
  have b827 : passed 10 31 := fromEdges (by decide +kernel) b826
  have b828 : seedBlock 0 6 := seedFromChild b827
  have b829 : seedBlock 0 7 := by decide +kernel
  have b830 : seedBlock 1 6 := joinBlocks b828 b829
  have b831 : seedBlock 2 4 := joinBlocks b813 b830
  exact b831

set_option maxHeartbeats 0 in
private theorem grp26 : seedBlock 3 0 ∧ seedBlock 0 8 ∧ edgeBlock 7 547 1 0 ∧ edgeBlock 7 547 0 2 ∧ edgeBlock 5 17989 7 0 ∧ edgeBlock 5 17989 7 128 := by
  have b832 : seedBlock 3 0 := joinBlocks grp20.1 grp25
  have b833 : seedBlock 0 8 := by decide +kernel
  have b834 : edgeBlock 7 547 1 0 := by decide +kernel
  have b835 : edgeBlock 7 547 0 2 := by decide +kernel
  have b836 : edgeBlock 4 79349 4 0 := by decide +kernel
  have b837 : edgeBlock 4 79349 4 16 := by decide +kernel
  have b838 : edgeBlock 4 79349 5 0 := joinBlocks b836 b837
  have b839 : edgeBlock 4 79349 5 32 := by decide +kernel
  have b840 : edgeBlock 4 79349 6 0 := joinBlocks b838 b839
  have b841 : edgeBlock 4 79349 6 64 := by decide +kernel
  have b842 : edgeBlock 4 79349 7 0 := joinBlocks b840 b841
  have b843 : edgeBlock 4 79349 7 128 := by decide +kernel
  have b844 : edgeBlock 4 79349 8 0 := joinBlocks b842 b843
  have b845 : edgeBlock 4 79349 8 256 := by decide +kernel
  have b846 : edgeBlock 4 79349 9 0 := joinBlocks b844 b845
  have b847 : passed 5 79349 := fromEdges (by decide +kernel) b846
  have b848 : edgeBlock 5 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b847
  have b849 : edgeBlock 5 17989 0 1 := by decide +kernel
  have b850 : edgeBlock 5 17989 1 0 := joinBlocks b848 b849
  have b851 : edgeBlock 5 17989 1 2 := by decide +kernel
  have b852 : edgeBlock 5 17989 2 0 := joinBlocks b850 b851
  have b853 : edgeBlock 5 17989 2 4 := by decide +kernel
  have b854 : edgeBlock 5 17989 3 0 := joinBlocks b852 b853
  have b855 : edgeBlock 5 17989 3 8 := by decide +kernel
  have b856 : edgeBlock 5 17989 4 0 := joinBlocks b854 b855
  have b857 : edgeBlock 5 17989 4 16 := by decide +kernel
  have b858 : edgeBlock 5 17989 5 0 := joinBlocks b856 b857
  have b859 : edgeBlock 5 17989 5 32 := by decide +kernel
  have b860 : edgeBlock 5 17989 6 0 := joinBlocks b858 b859
  have b861 : edgeBlock 5 17989 6 64 := by decide +kernel
  have b862 : edgeBlock 5 17989 7 0 := joinBlocks b860 b861
  have b863 : edgeBlock 5 17989 7 128 := by decide +kernel
  exact ⟨b832, b833, b834, b835, b862, b863⟩

set_option maxHeartbeats 0 in
private theorem grp27 : edgeBlock 7 547 3 0 ∧ edgeBlock 7 547 3 8 := by
  have b864 : edgeBlock 5 17989 8 0 := joinBlocks grp26.2.2.2.2.1 grp26.2.2.2.2.2
  have b865 : edgeBlock 5 17989 8 256 := by decide +kernel
  have b866 : edgeBlock 5 17989 9 0 := joinBlocks b864 b865
  have b867 : passed 6 17989 := fromEdges (by decide +kernel) b866
  have b868 : edgeBlock 6 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b867
  have b869 : edgeBlock 6 4157 0 1 := by decide +kernel
  have b870 : edgeBlock 6 4157 1 0 := joinBlocks b868 b869
  have b871 : edgeBlock 6 4157 1 2 := by decide +kernel
  have b872 : edgeBlock 6 4157 2 0 := joinBlocks b870 b871
  have b873 : edgeBlock 6 4157 2 4 := by decide +kernel
  have b874 : edgeBlock 6 4157 3 0 := joinBlocks b872 b873
  have b875 : edgeBlock 6 4157 2 8 := by decide +kernel
  have b876 : edgeBlock 6 4157 2 12 := by decide +kernel
  have b877 : edgeBlock 6 4157 3 8 := joinBlocks b875 b876
  have b878 : edgeBlock 6 4157 4 0 := joinBlocks b874 b877
  have b879 : edgeBlock 6 4157 4 16 := by decide +kernel
  have b880 : edgeBlock 6 4157 5 0 := joinBlocks b878 b879
  have b881 : edgeBlock 6 4157 5 32 := by decide +kernel
  have b882 : edgeBlock 6 4157 6 0 := joinBlocks b880 b881
  have b883 : edgeBlock 6 4157 6 64 := by decide +kernel
  have b884 : edgeBlock 6 4157 7 0 := joinBlocks b882 b883
  have b885 : edgeBlock 6 4157 7 128 := by decide +kernel
  have b886 : edgeBlock 6 4157 8 0 := joinBlocks b884 b885
  have b887 : edgeBlock 6 4157 8 256 := by decide +kernel
  have b888 : edgeBlock 6 4157 9 0 := joinBlocks b886 b887
  have b889 : passed 7 4157 := fromEdges (by decide +kernel) b888
  have b890 : edgeBlock 7 547 0 3 := fromChild (p := 4157) (by decide +kernel) b889
  have b891 : edgeBlock 7 547 1 2 := joinBlocks grp26.2.2.2.1 b890
  have b892 : edgeBlock 7 547 2 0 := joinBlocks grp26.2.2.1 b891
  have b893 : edgeBlock 7 547 2 4 := by decide +kernel
  have b894 : edgeBlock 7 547 3 0 := joinBlocks b892 b893
  have b895 : edgeBlock 7 547 3 8 := by decide +kernel
  exact ⟨b894, b895⟩

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 8 157 1 0 ∧ edgeBlock 8 157 0 2 ∧ edgeBlock 7 2027 6 0 ∧ edgeBlock 7 2027 6 64 := by
  have b896 : edgeBlock 7 547 4 0 := joinBlocks grp27.1 grp27.2
  have b897 : edgeBlock 7 547 2 16 := by decide +kernel
  have b898 : edgeBlock 7 547 2 20 := by decide +kernel
  have b899 : edgeBlock 7 547 3 16 := joinBlocks b897 b898
  have b900 : edgeBlock 7 547 3 24 := by decide +kernel
  have b901 : edgeBlock 7 547 4 16 := joinBlocks b899 b900
  have b902 : edgeBlock 7 547 5 0 := joinBlocks b896 b901
  have b903 : edgeBlock 7 547 5 32 := by decide +kernel
  have b904 : edgeBlock 7 547 6 0 := joinBlocks b902 b903
  have b905 : edgeBlock 7 547 6 64 := by decide +kernel
  have b906 : edgeBlock 7 547 7 0 := joinBlocks b904 b905
  have b907 : edgeBlock 7 547 7 128 := by decide +kernel
  have b908 : edgeBlock 7 547 8 0 := joinBlocks b906 b907
  have b909 : edgeBlock 7 547 8 256 := by decide +kernel
  have b910 : edgeBlock 7 547 9 0 := joinBlocks b908 b909
  have b911 : edgeBlock 7 547 9 512 := by decide +kernel
  have b912 : edgeBlock 7 547 10 0 := joinBlocks b910 b911
  have b913 : passed 8 547 := fromEdges (by decide +kernel) b912
  have b914 : edgeBlock 8 157 0 0 := fromChild (p := 547) (by decide +kernel) b913
  have b915 : edgeBlock 8 157 0 1 := by decide +kernel
  have b916 : edgeBlock 8 157 1 0 := joinBlocks b914 b915
  have b917 : edgeBlock 8 157 0 2 := by decide +kernel
  have b918 : edgeBlock 7 2027 2 0 := by decide +kernel
  have b919 : edgeBlock 7 2027 2 4 := by decide +kernel
  have b920 : edgeBlock 7 2027 3 0 := joinBlocks b918 b919
  have b921 : edgeBlock 7 2027 3 8 := by decide +kernel
  have b922 : edgeBlock 7 2027 4 0 := joinBlocks b920 b921
  have b923 : edgeBlock 7 2027 4 16 := by decide +kernel
  have b924 : edgeBlock 7 2027 5 0 := joinBlocks b922 b923
  have b925 : edgeBlock 7 2027 5 32 := by decide +kernel
  have b926 : edgeBlock 7 2027 6 0 := joinBlocks b924 b925
  have b927 : edgeBlock 7 2027 6 64 := by decide +kernel
  exact ⟨b916, b917, b926, b927⟩

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 8 157 4 0 ∧ edgeBlock 8 157 4 16 := by
  have b928 : edgeBlock 7 2027 7 0 := joinBlocks grp28.2.2.1 grp28.2.2.2
  have b929 : edgeBlock 7 2027 7 128 := by decide +kernel
  have b930 : edgeBlock 7 2027 8 0 := joinBlocks b928 b929
  have b931 : edgeBlock 7 2027 8 256 := by decide +kernel
  have b932 : edgeBlock 7 2027 9 0 := joinBlocks b930 b931
  have b933 : passed 8 2027 := fromEdges (by decide +kernel) b932
  have b934 : edgeBlock 8 157 0 3 := fromChild (p := 2027) (by decide +kernel) b933
  have b935 : edgeBlock 8 157 1 2 := joinBlocks grp28.2.1 b934
  have b936 : edgeBlock 8 157 2 0 := joinBlocks grp28.1 b935
  have b937 : edgeBlock 7 1279 3 0 := by decide +kernel
  have b938 : edgeBlock 7 1279 3 8 := by decide +kernel
  have b939 : edgeBlock 7 1279 4 0 := joinBlocks b937 b938
  have b940 : edgeBlock 7 1279 4 16 := by decide +kernel
  have b941 : edgeBlock 7 1279 5 0 := joinBlocks b939 b940
  have b942 : edgeBlock 7 1279 5 32 := by decide +kernel
  have b943 : edgeBlock 7 1279 6 0 := joinBlocks b941 b942
  have b944 : edgeBlock 7 1279 6 64 := by decide +kernel
  have b945 : edgeBlock 7 1279 7 0 := joinBlocks b943 b944
  have b946 : edgeBlock 7 1279 7 128 := by decide +kernel
  have b947 : edgeBlock 7 1279 8 0 := joinBlocks b945 b946
  have b948 : edgeBlock 7 1279 8 256 := by decide +kernel
  have b949 : edgeBlock 7 1279 9 0 := joinBlocks b947 b948
  have b950 : passed 8 1279 := fromEdges (by decide +kernel) b949
  have b951 : edgeBlock 8 157 0 4 := fromChild (p := 1279) (by decide +kernel) b950
  have b952 : edgeBlock 8 157 0 5 := by decide +kernel
  have b953 : edgeBlock 8 157 1 4 := joinBlocks b951 b952
  have b954 : edgeBlock 8 157 1 6 := by decide +kernel
  have b955 : edgeBlock 8 157 2 4 := joinBlocks b953 b954
  have b956 : edgeBlock 8 157 3 0 := joinBlocks b936 b955
  have b957 : edgeBlock 8 157 3 8 := by decide +kernel
  have b958 : edgeBlock 8 157 4 0 := joinBlocks b956 b957
  have b959 : edgeBlock 8 157 4 16 := by decide +kernel
  exact ⟨b958, b959⟩

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 9 37 2 0 ∧ edgeBlock 8 271 9 0 := by
  have b960 : edgeBlock 8 157 5 0 := joinBlocks grp29.1 grp29.2
  have b961 : edgeBlock 8 157 5 32 := by decide +kernel
  have b962 : edgeBlock 8 157 6 0 := joinBlocks b960 b961
  have b963 : edgeBlock 8 157 6 64 := by decide +kernel
  have b964 : edgeBlock 8 157 7 0 := joinBlocks b962 b963
  have b965 : edgeBlock 8 157 7 128 := by decide +kernel
  have b966 : edgeBlock 8 157 8 0 := joinBlocks b964 b965
  have b967 : edgeBlock 8 157 8 256 := by decide +kernel
  have b968 : edgeBlock 8 157 9 0 := joinBlocks b966 b967
  have b969 : edgeBlock 8 157 9 512 := by decide +kernel
  have b970 : edgeBlock 8 157 10 0 := joinBlocks b968 b969
  have b971 : passed 9 157 := fromEdges (by decide +kernel) b970
  have b972 : edgeBlock 9 37 0 0 := fromChild (p := 157) (by decide +kernel) b971
  have b973 : edgeBlock 9 37 0 1 := by decide +kernel
  have b974 : edgeBlock 9 37 1 0 := joinBlocks b972 b973
  have b975 : edgeBlock 9 37 0 2 := by decide +kernel
  have b976 : edgeBlock 8 467 7 0 := by decide +kernel
  have b977 : edgeBlock 8 467 7 128 := by decide +kernel
  have b978 : edgeBlock 8 467 8 0 := joinBlocks b976 b977
  have b979 : edgeBlock 8 467 8 256 := by decide +kernel
  have b980 : edgeBlock 8 467 9 0 := joinBlocks b978 b979
  have b981 : passed 9 467 := fromEdges (by decide +kernel) b980
  have b982 : edgeBlock 9 37 0 3 := fromChild (p := 467) (by decide +kernel) b981
  have b983 : edgeBlock 9 37 1 2 := joinBlocks b975 b982
  have b984 : edgeBlock 9 37 2 0 := joinBlocks b974 b983
  have b985 : edgeBlock 8 271 6 0 := by decide +kernel
  have b986 : edgeBlock 8 271 6 64 := by decide +kernel
  have b987 : edgeBlock 8 271 7 0 := joinBlocks b985 b986
  have b988 : edgeBlock 8 271 7 128 := by decide +kernel
  have b989 : edgeBlock 8 271 8 0 := joinBlocks b987 b988
  have b990 : edgeBlock 8 271 8 256 := by decide +kernel
  have b991 : edgeBlock 8 271 9 0 := joinBlocks b989 b990
  exact ⟨b984, b991⟩

set_option maxHeartbeats 0 in
private theorem grp31 : seedBlock 1 8 ∧ seedBlock 0 10 ∧ edgeBlock 7 1019 0 0 ∧ edgeBlock 5 29527 6 0 ∧ edgeBlock 5 29527 6 64 := by
  have b992 : passed 9 271 := fromEdges (by decide +kernel) grp30.2
  have b993 : edgeBlock 9 37 0 4 := fromChild (p := 271) (by decide +kernel) b992
  have b994 : edgeBlock 9 37 0 5 := by decide +kernel
  have b995 : edgeBlock 9 37 1 4 := joinBlocks b993 b994
  have b996 : edgeBlock 9 37 1 6 := by decide +kernel
  have b997 : edgeBlock 9 37 2 4 := joinBlocks b995 b996
  have b998 : edgeBlock 9 37 3 0 := joinBlocks grp30.1 b997
  have b999 : edgeBlock 9 37 2 8 := by decide +kernel
  have b1000 : edgeBlock 9 37 2 12 := by decide +kernel
  have b1001 : edgeBlock 9 37 3 8 := joinBlocks b999 b1000
  have b1002 : edgeBlock 9 37 4 0 := joinBlocks b998 b1001
  have b1003 : edgeBlock 9 37 4 16 := by decide +kernel
  have b1004 : edgeBlock 9 37 5 0 := joinBlocks b1002 b1003
  have b1005 : edgeBlock 9 37 5 32 := by decide +kernel
  have b1006 : edgeBlock 9 37 6 0 := joinBlocks b1004 b1005
  have b1007 : edgeBlock 9 37 6 64 := by decide +kernel
  have b1008 : edgeBlock 9 37 7 0 := joinBlocks b1006 b1007
  have b1009 : edgeBlock 9 37 7 128 := by decide +kernel
  have b1010 : edgeBlock 9 37 8 0 := joinBlocks b1008 b1009
  have b1011 : edgeBlock 9 37 8 256 := by decide +kernel
  have b1012 : edgeBlock 9 37 9 0 := joinBlocks b1010 b1011
  have b1013 : edgeBlock 9 37 9 512 := by decide +kernel
  have b1014 : edgeBlock 9 37 10 0 := joinBlocks b1012 b1013
  have b1015 : passed 10 37 := fromEdges (by decide +kernel) b1014
  have b1016 : seedBlock 0 9 := seedFromChild b1015
  have b1017 : seedBlock 1 8 := joinBlocks grp26.2.1 b1016
  have b1018 : seedBlock 0 10 := by decide +kernel
  have b1019 : edgeBlock 7 1019 0 0 := by decide +kernel
  have b1020 : edgeBlock 5 29527 5 0 := by decide +kernel
  have b1021 : edgeBlock 5 29527 5 32 := by decide +kernel
  have b1022 : edgeBlock 5 29527 6 0 := joinBlocks b1020 b1021
  have b1023 : edgeBlock 5 29527 6 64 := by decide +kernel
  exact ⟨b1017, b1018, b1019, b1022, b1023⟩

set_option maxHeartbeats 0 in
private theorem grp32 : edgeBlock 6 6011 6 0 ∧ edgeBlock 6 6011 6 64 := by
  have b1024 : edgeBlock 5 29527 7 0 := joinBlocks grp31.2.2.2.1 grp31.2.2.2.2
  have b1025 : edgeBlock 5 29527 7 128 := by decide +kernel
  have b1026 : edgeBlock 5 29527 8 0 := joinBlocks b1024 b1025
  have b1027 : edgeBlock 5 29527 8 256 := by decide +kernel
  have b1028 : edgeBlock 5 29527 9 0 := joinBlocks b1026 b1027
  have b1029 : passed 6 29527 := fromEdges (by decide +kernel) b1028
  have b1030 : edgeBlock 6 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b1029
  have b1031 : edgeBlock 5 47653 3 0 := by decide +kernel
  have b1032 : edgeBlock 5 47653 3 8 := by decide +kernel
  have b1033 : edgeBlock 5 47653 4 0 := joinBlocks b1031 b1032
  have b1034 : edgeBlock 5 47653 4 16 := by decide +kernel
  have b1035 : edgeBlock 5 47653 5 0 := joinBlocks b1033 b1034
  have b1036 : edgeBlock 5 47653 5 32 := by decide +kernel
  have b1037 : edgeBlock 5 47653 6 0 := joinBlocks b1035 b1036
  have b1038 : edgeBlock 5 47653 6 64 := by decide +kernel
  have b1039 : edgeBlock 5 47653 7 0 := joinBlocks b1037 b1038
  have b1040 : edgeBlock 5 47653 7 128 := by decide +kernel
  have b1041 : edgeBlock 5 47653 8 0 := joinBlocks b1039 b1040
  have b1042 : passed 6 47653 := fromEdges (by decide +kernel) b1041
  have b1043 : edgeBlock 6 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b1042
  have b1044 : edgeBlock 6 6011 1 0 := joinBlocks b1030 b1043
  have b1045 : edgeBlock 6 6011 1 2 := by decide +kernel
  have b1046 : edgeBlock 6 6011 2 0 := joinBlocks b1044 b1045
  have b1047 : edgeBlock 6 6011 2 4 := by decide +kernel
  have b1048 : edgeBlock 6 6011 3 0 := joinBlocks b1046 b1047
  have b1049 : edgeBlock 6 6011 3 8 := by decide +kernel
  have b1050 : edgeBlock 6 6011 4 0 := joinBlocks b1048 b1049
  have b1051 : edgeBlock 6 6011 4 16 := by decide +kernel
  have b1052 : edgeBlock 6 6011 5 0 := joinBlocks b1050 b1051
  have b1053 : edgeBlock 6 6011 5 32 := by decide +kernel
  have b1054 : edgeBlock 6 6011 6 0 := joinBlocks b1052 b1053
  have b1055 : edgeBlock 6 6011 6 64 := by decide +kernel
  exact ⟨b1054, b1055⟩

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 8 179 2 0 := by
  have b1056 : edgeBlock 6 6011 7 0 := joinBlocks grp32.1 grp32.2
  have b1057 : edgeBlock 6 6011 7 128 := by decide +kernel
  have b1058 : edgeBlock 6 6011 8 0 := joinBlocks b1056 b1057
  have b1059 : edgeBlock 6 6011 8 256 := by decide +kernel
  have b1060 : edgeBlock 6 6011 9 0 := joinBlocks b1058 b1059
  have b1061 : passed 7 6011 := fromEdges (by decide +kernel) b1060
  have b1062 : edgeBlock 7 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b1061
  have b1063 : edgeBlock 7 1019 1 0 := joinBlocks grp31.2.2.1 b1062
  have b1064 : edgeBlock 7 1019 1 2 := by decide +kernel
  have b1065 : edgeBlock 7 1019 2 0 := joinBlocks b1063 b1064
  have b1066 : edgeBlock 7 1019 2 4 := by decide +kernel
  have b1067 : edgeBlock 7 1019 3 0 := joinBlocks b1065 b1066
  have b1068 : edgeBlock 7 1019 3 8 := by decide +kernel
  have b1069 : edgeBlock 7 1019 4 0 := joinBlocks b1067 b1068
  have b1070 : edgeBlock 7 1019 4 16 := by decide +kernel
  have b1071 : edgeBlock 7 1019 5 0 := joinBlocks b1069 b1070
  have b1072 : edgeBlock 7 1019 5 32 := by decide +kernel
  have b1073 : edgeBlock 7 1019 6 0 := joinBlocks b1071 b1072
  have b1074 : edgeBlock 7 1019 6 64 := by decide +kernel
  have b1075 : edgeBlock 7 1019 7 0 := joinBlocks b1073 b1074
  have b1076 : edgeBlock 7 1019 7 128 := by decide +kernel
  have b1077 : edgeBlock 7 1019 8 0 := joinBlocks b1075 b1076
  have b1078 : edgeBlock 7 1019 8 256 := by decide +kernel
  have b1079 : edgeBlock 7 1019 9 0 := joinBlocks b1077 b1078
  have b1080 : edgeBlock 7 1019 9 512 := by decide +kernel
  have b1081 : edgeBlock 7 1019 10 0 := joinBlocks b1079 b1080
  have b1082 : passed 8 1019 := fromEdges (by decide +kernel) b1081
  have b1083 : edgeBlock 8 179 0 0 := fromChild (p := 1019) (by decide +kernel) b1082
  have b1084 : edgeBlock 8 179 0 1 := by decide +kernel
  have b1085 : edgeBlock 8 179 1 0 := joinBlocks b1083 b1084
  have b1086 : edgeBlock 8 179 1 2 := by decide +kernel
  have b1087 : edgeBlock 8 179 2 0 := joinBlocks b1085 b1086
  exact b1087

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 9 41 4 0 := by
  have b1088 : edgeBlock 8 179 2 4 := by decide +kernel
  have b1089 : edgeBlock 8 179 3 0 := joinBlocks grp33 b1088
  have b1090 : edgeBlock 8 179 2 8 := by decide +kernel
  have b1091 : edgeBlock 8 179 1 12 := by decide +kernel
  have b1092 : edgeBlock 8 179 1 14 := by decide +kernel
  have b1093 : edgeBlock 8 179 2 12 := joinBlocks b1091 b1092
  have b1094 : edgeBlock 8 179 3 8 := joinBlocks b1090 b1093
  have b1095 : edgeBlock 8 179 4 0 := joinBlocks b1089 b1094
  have b1096 : edgeBlock 8 179 4 16 := by decide +kernel
  have b1097 : edgeBlock 8 179 5 0 := joinBlocks b1095 b1096
  have b1098 : edgeBlock 8 179 5 32 := by decide +kernel
  have b1099 : edgeBlock 8 179 6 0 := joinBlocks b1097 b1098
  have b1100 : edgeBlock 8 179 6 64 := by decide +kernel
  have b1101 : edgeBlock 8 179 7 0 := joinBlocks b1099 b1100
  have b1102 : edgeBlock 8 179 7 128 := by decide +kernel
  have b1103 : edgeBlock 8 179 8 0 := joinBlocks b1101 b1102
  have b1104 : edgeBlock 8 179 8 256 := by decide +kernel
  have b1105 : edgeBlock 8 179 9 0 := joinBlocks b1103 b1104
  have b1106 : edgeBlock 8 179 9 512 := by decide +kernel
  have b1107 : edgeBlock 8 179 10 0 := joinBlocks b1105 b1106
  have b1108 : passed 9 179 := fromEdges (by decide +kernel) b1107
  have b1109 : edgeBlock 9 41 0 0 := fromChild (p := 179) (by decide +kernel) b1108
  have b1110 : edgeBlock 9 41 0 1 := by decide +kernel
  have b1111 : edgeBlock 9 41 1 0 := joinBlocks b1109 b1110
  have b1112 : edgeBlock 9 41 1 2 := by decide +kernel
  have b1113 : edgeBlock 9 41 2 0 := joinBlocks b1111 b1112
  have b1114 : edgeBlock 9 41 2 4 := by decide +kernel
  have b1115 : edgeBlock 9 41 3 0 := joinBlocks b1113 b1114
  have b1116 : edgeBlock 9 41 2 8 := by decide +kernel
  have b1117 : edgeBlock 9 41 2 12 := by decide +kernel
  have b1118 : edgeBlock 9 41 3 8 := joinBlocks b1116 b1117
  have b1119 : edgeBlock 9 41 4 0 := joinBlocks b1115 b1118
  exact b1119

set_option maxHeartbeats 0 in
private theorem grp35 : seedBlock 2 8 ∧ edgeBlock 9 43 1 0 ∧ edgeBlock 9 43 1 2 := by
  have b1120 : edgeBlock 9 41 4 16 := by decide +kernel
  have b1121 : edgeBlock 9 41 5 0 := joinBlocks grp34 b1120
  have b1122 : edgeBlock 9 41 5 32 := by decide +kernel
  have b1123 : edgeBlock 9 41 6 0 := joinBlocks b1121 b1122
  have b1124 : edgeBlock 9 41 6 64 := by decide +kernel
  have b1125 : edgeBlock 9 41 7 0 := joinBlocks b1123 b1124
  have b1126 : edgeBlock 9 41 7 128 := by decide +kernel
  have b1127 : edgeBlock 9 41 8 0 := joinBlocks b1125 b1126
  have b1128 : edgeBlock 9 41 8 256 := by decide +kernel
  have b1129 : edgeBlock 9 41 9 0 := joinBlocks b1127 b1128
  have b1130 : edgeBlock 9 41 9 512 := by decide +kernel
  have b1131 : edgeBlock 9 41 10 0 := joinBlocks b1129 b1130
  have b1132 : passed 10 41 := fromEdges (by decide +kernel) b1131
  have b1133 : seedBlock 0 11 := seedFromChild b1132
  have b1134 : seedBlock 1 10 := joinBlocks grp31.2.1 b1133
  have b1135 : seedBlock 2 8 := joinBlocks grp31.1 b1134
  have b1136 : edgeBlock 9 43 1 0 := by decide +kernel
  have b1137 : edgeBlock 9 43 0 2 := by decide +kernel
  have b1138 : edgeBlock 8 311 4 0 := by decide +kernel
  have b1139 : edgeBlock 8 311 4 16 := by decide +kernel
  have b1140 : edgeBlock 8 311 5 0 := joinBlocks b1138 b1139
  have b1141 : edgeBlock 8 311 5 32 := by decide +kernel
  have b1142 : edgeBlock 8 311 6 0 := joinBlocks b1140 b1141
  have b1143 : edgeBlock 8 311 6 64 := by decide +kernel
  have b1144 : edgeBlock 8 311 7 0 := joinBlocks b1142 b1143
  have b1145 : edgeBlock 8 311 7 128 := by decide +kernel
  have b1146 : edgeBlock 8 311 8 0 := joinBlocks b1144 b1145
  have b1147 : edgeBlock 8 311 8 256 := by decide +kernel
  have b1148 : edgeBlock 8 311 9 0 := joinBlocks b1146 b1147
  have b1149 : passed 9 311 := fromEdges (by decide +kernel) b1148
  have b1150 : edgeBlock 9 43 0 3 := fromChild (p := 311) (by decide +kernel) b1149
  have b1151 : edgeBlock 9 43 1 2 := joinBlocks b1137 b1150
  exact ⟨b1135, b1136, b1151⟩

set_option maxHeartbeats 0 in
private theorem grp36 : seedBlock 1 12 ∧ edgeBlock 9 47 0 0 ∧ edgeBlock 8 293 8 0 ∧ edgeBlock 8 293 8 256 := by
  have b1152 : edgeBlock 9 43 2 0 := joinBlocks grp35.2.1 grp35.2.2
  have b1153 : edgeBlock 9 43 1 4 := by decide +kernel
  have b1154 : edgeBlock 9 43 0 6 := by decide +kernel
  have b1155 : edgeBlock 9 43 0 7 := fromChild (p := 563) (by decide +kernel) grp8.1
  have b1156 : edgeBlock 9 43 1 6 := joinBlocks b1154 b1155
  have b1157 : edgeBlock 9 43 2 4 := joinBlocks b1153 b1156
  have b1158 : edgeBlock 9 43 3 0 := joinBlocks b1152 b1157
  have b1159 : edgeBlock 9 43 2 8 := by decide +kernel
  have b1160 : edgeBlock 9 43 2 12 := by decide +kernel
  have b1161 : edgeBlock 9 43 3 8 := joinBlocks b1159 b1160
  have b1162 : edgeBlock 9 43 4 0 := joinBlocks b1158 b1161
  have b1163 : edgeBlock 9 43 4 16 := by decide +kernel
  have b1164 : edgeBlock 9 43 5 0 := joinBlocks b1162 b1163
  have b1165 : edgeBlock 9 43 5 32 := by decide +kernel
  have b1166 : edgeBlock 9 43 6 0 := joinBlocks b1164 b1165
  have b1167 : edgeBlock 9 43 6 64 := by decide +kernel
  have b1168 : edgeBlock 9 43 7 0 := joinBlocks b1166 b1167
  have b1169 : edgeBlock 9 43 7 128 := by decide +kernel
  have b1170 : edgeBlock 9 43 8 0 := joinBlocks b1168 b1169
  have b1171 : edgeBlock 9 43 8 256 := by decide +kernel
  have b1172 : edgeBlock 9 43 9 0 := joinBlocks b1170 b1171
  have b1173 : edgeBlock 9 43 9 512 := by decide +kernel
  have b1174 : edgeBlock 9 43 10 0 := joinBlocks b1172 b1173
  have b1175 : passed 10 43 := fromEdges (by decide +kernel) b1174
  have b1176 : seedBlock 0 12 := seedFromChild b1175
  have b1177 : seedBlock 0 13 := by decide +kernel
  have b1178 : seedBlock 1 12 := joinBlocks b1176 b1177
  have b1179 : edgeBlock 9 47 0 0 := by decide +kernel
  have b1180 : edgeBlock 8 293 7 0 := by decide +kernel
  have b1181 : edgeBlock 8 293 7 128 := by decide +kernel
  have b1182 : edgeBlock 8 293 8 0 := joinBlocks b1180 b1181
  have b1183 : edgeBlock 8 293 8 256 := by decide +kernel
  exact ⟨b1178, b1179, b1182, b1183⟩

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 9 47 6 0 := by
  have b1184 : edgeBlock 8 293 9 0 := joinBlocks grp36.2.2.1 grp36.2.2.2
  have b1185 : passed 9 293 := fromEdges (by decide +kernel) b1184
  have b1186 : edgeBlock 9 47 0 1 := fromChild (p := 293) (by decide +kernel) b1185
  have b1187 : edgeBlock 9 47 1 0 := joinBlocks grp36.2.1 b1186
  have b1188 : edgeBlock 9 47 0 2 := by decide +kernel
  have b1189 : edgeBlock 8 641 2 0 := by decide +kernel
  have b1190 : edgeBlock 8 641 2 4 := by decide +kernel
  have b1191 : edgeBlock 8 641 3 0 := joinBlocks b1189 b1190
  have b1192 : edgeBlock 8 641 3 8 := by decide +kernel
  have b1193 : edgeBlock 8 641 4 0 := joinBlocks b1191 b1192
  have b1194 : edgeBlock 8 641 4 16 := by decide +kernel
  have b1195 : edgeBlock 8 641 5 0 := joinBlocks b1193 b1194
  have b1196 : edgeBlock 8 641 5 32 := by decide +kernel
  have b1197 : edgeBlock 8 641 6 0 := joinBlocks b1195 b1196
  have b1198 : edgeBlock 8 641 6 64 := by decide +kernel
  have b1199 : edgeBlock 8 641 7 0 := joinBlocks b1197 b1198
  have b1200 : edgeBlock 8 641 7 128 := by decide +kernel
  have b1201 : edgeBlock 8 641 8 0 := joinBlocks b1199 b1200
  have b1202 : passed 9 641 := fromEdges (by decide +kernel) b1201
  have b1203 : edgeBlock 9 47 0 3 := fromChild (p := 641) (by decide +kernel) b1202
  have b1204 : edgeBlock 9 47 1 2 := joinBlocks b1188 b1203
  have b1205 : edgeBlock 9 47 2 0 := joinBlocks b1187 b1204
  have b1206 : edgeBlock 9 47 2 4 := by decide +kernel
  have b1207 : edgeBlock 9 47 3 0 := joinBlocks b1205 b1206
  have b1208 : edgeBlock 9 47 2 8 := by decide +kernel
  have b1209 : edgeBlock 9 47 2 12 := by decide +kernel
  have b1210 : edgeBlock 9 47 3 8 := joinBlocks b1208 b1209
  have b1211 : edgeBlock 9 47 4 0 := joinBlocks b1207 b1210
  have b1212 : edgeBlock 9 47 4 16 := by decide +kernel
  have b1213 : edgeBlock 9 47 5 0 := joinBlocks b1211 b1212
  have b1214 : edgeBlock 9 47 5 32 := by decide +kernel
  have b1215 : edgeBlock 9 47 6 0 := joinBlocks b1213 b1214
  exact b1215

set_option maxHeartbeats 0 in
private theorem grp38 : seedBlock 4 0 ∧ seedBlock 1 16 := by
  have b1216 : edgeBlock 9 47 6 64 := by decide +kernel
  have b1217 : edgeBlock 9 47 7 0 := joinBlocks grp37 b1216
  have b1218 : edgeBlock 9 47 7 128 := by decide +kernel
  have b1219 : edgeBlock 9 47 8 0 := joinBlocks b1217 b1218
  have b1220 : edgeBlock 9 47 8 256 := by decide +kernel
  have b1221 : edgeBlock 9 47 9 0 := joinBlocks b1219 b1220
  have b1222 : edgeBlock 9 47 9 512 := by decide +kernel
  have b1223 : edgeBlock 9 47 10 0 := joinBlocks b1221 b1222
  have b1224 : passed 10 47 := fromEdges (by decide +kernel) b1223
  have b1225 : seedBlock 0 14 := seedFromChild b1224
  have b1226 : seedBlock 0 15 := by decide +kernel
  have b1227 : seedBlock 1 14 := joinBlocks b1225 b1226
  have b1228 : seedBlock 2 12 := joinBlocks grp36.1 b1227
  have b1229 : seedBlock 3 8 := joinBlocks grp35.1 b1228
  have b1230 : seedBlock 4 0 := joinBlocks grp26.1 b1229
  have b1231 : seedBlock 0 16 := by decide +kernel
  have b1232 : edgeBlock 9 53 4 0 := by decide +kernel
  have b1233 : edgeBlock 9 53 4 16 := by decide +kernel
  have b1234 : edgeBlock 9 53 5 0 := joinBlocks b1232 b1233
  have b1235 : edgeBlock 9 53 5 32 := by decide +kernel
  have b1236 : edgeBlock 9 53 6 0 := joinBlocks b1234 b1235
  have b1237 : edgeBlock 9 53 6 64 := by decide +kernel
  have b1238 : edgeBlock 9 53 7 0 := joinBlocks b1236 b1237
  have b1239 : edgeBlock 9 53 7 128 := by decide +kernel
  have b1240 : edgeBlock 9 53 8 0 := joinBlocks b1238 b1239
  have b1241 : edgeBlock 9 53 8 256 := by decide +kernel
  have b1242 : edgeBlock 9 53 9 0 := joinBlocks b1240 b1241
  have b1243 : edgeBlock 9 53 9 512 := by decide +kernel
  have b1244 : edgeBlock 9 53 10 0 := joinBlocks b1242 b1243
  have b1245 : passed 10 53 := fromEdges (by decide +kernel) b1244
  have b1246 : seedBlock 0 17 := seedFromChild b1245
  have b1247 : seedBlock 1 16 := joinBlocks b1231 b1246
  exact ⟨b1230, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp39 : seedBlock 2 16 ∧ seedBlock 0 20 ∧ edgeBlock 9 61 0 0 := by
  have b1248 : seedBlock 1 18 := by decide +kernel
  have b1249 : seedBlock 2 16 := joinBlocks grp38.2 b1248
  have b1250 : edgeBlock 9 59 2 0 := by decide +kernel
  have b1251 : edgeBlock 9 59 2 4 := by decide +kernel
  have b1252 : edgeBlock 9 59 3 0 := joinBlocks b1250 b1251
  have b1253 : edgeBlock 9 59 3 8 := by decide +kernel
  have b1254 : edgeBlock 9 59 4 0 := joinBlocks b1252 b1253
  have b1255 : edgeBlock 9 59 4 16 := by decide +kernel
  have b1256 : edgeBlock 9 59 5 0 := joinBlocks b1254 b1255
  have b1257 : edgeBlock 9 59 5 32 := by decide +kernel
  have b1258 : edgeBlock 9 59 6 0 := joinBlocks b1256 b1257
  have b1259 : edgeBlock 9 59 6 64 := by decide +kernel
  have b1260 : edgeBlock 9 59 7 0 := joinBlocks b1258 b1259
  have b1261 : edgeBlock 9 59 7 128 := by decide +kernel
  have b1262 : edgeBlock 9 59 8 0 := joinBlocks b1260 b1261
  have b1263 : edgeBlock 9 59 8 256 := by decide +kernel
  have b1264 : edgeBlock 9 59 9 0 := joinBlocks b1262 b1263
  have b1265 : edgeBlock 9 59 9 512 := by decide +kernel
  have b1266 : edgeBlock 9 59 10 0 := joinBlocks b1264 b1265
  have b1267 : passed 10 59 := fromEdges (by decide +kernel) b1266
  have b1268 : seedBlock 0 20 := seedFromChild b1267
  have b1269 : edgeBlock 8 281 5 0 := by decide +kernel
  have b1270 : edgeBlock 8 281 5 32 := by decide +kernel
  have b1271 : edgeBlock 8 281 6 0 := joinBlocks b1269 b1270
  have b1272 : edgeBlock 8 281 6 64 := by decide +kernel
  have b1273 : edgeBlock 8 281 7 0 := joinBlocks b1271 b1272
  have b1274 : edgeBlock 8 281 7 128 := by decide +kernel
  have b1275 : edgeBlock 8 281 8 0 := joinBlocks b1273 b1274
  have b1276 : edgeBlock 8 281 8 256 := by decide +kernel
  have b1277 : edgeBlock 8 281 9 0 := joinBlocks b1275 b1276
  have b1278 : passed 9 281 := fromEdges (by decide +kernel) b1277
  have b1279 : edgeBlock 9 61 0 0 := fromChild (p := 281) (by decide +kernel) b1278
  exact ⟨b1249, b1268, b1279⟩

set_option maxHeartbeats 0 in
private theorem grp40 : seedBlock 3 16 ∧ edgeBlock 9 67 5 0 ∧ edgeBlock 9 67 5 32 := by
  have b1280 : edgeBlock 9 61 0 1 := by decide +kernel
  have b1281 : edgeBlock 9 61 1 0 := joinBlocks grp39.2.2 b1280
  have b1282 : edgeBlock 9 61 1 2 := by decide +kernel
  have b1283 : edgeBlock 9 61 2 0 := joinBlocks b1281 b1282
  have b1284 : edgeBlock 9 61 2 4 := by decide +kernel
  have b1285 : edgeBlock 9 61 3 0 := joinBlocks b1283 b1284
  have b1286 : edgeBlock 9 61 3 8 := by decide +kernel
  have b1287 : edgeBlock 9 61 4 0 := joinBlocks b1285 b1286
  have b1288 : edgeBlock 9 61 4 16 := by decide +kernel
  have b1289 : edgeBlock 9 61 5 0 := joinBlocks b1287 b1288
  have b1290 : edgeBlock 9 61 5 32 := by decide +kernel
  have b1291 : edgeBlock 9 61 6 0 := joinBlocks b1289 b1290
  have b1292 : edgeBlock 9 61 6 64 := by decide +kernel
  have b1293 : edgeBlock 9 61 7 0 := joinBlocks b1291 b1292
  have b1294 : edgeBlock 9 61 7 128 := by decide +kernel
  have b1295 : edgeBlock 9 61 8 0 := joinBlocks b1293 b1294
  have b1296 : edgeBlock 9 61 8 256 := by decide +kernel
  have b1297 : edgeBlock 9 61 9 0 := joinBlocks b1295 b1296
  have b1298 : edgeBlock 9 61 9 512 := by decide +kernel
  have b1299 : edgeBlock 9 61 10 0 := joinBlocks b1297 b1298
  have b1300 : passed 10 61 := fromEdges (by decide +kernel) b1299
  have b1301 : seedBlock 0 21 := seedFromChild b1300
  have b1302 : seedBlock 1 20 := joinBlocks grp39.2.1 b1301
  have b1303 : seedBlock 1 22 := by decide +kernel
  have b1304 : seedBlock 2 20 := joinBlocks b1302 b1303
  have b1305 : seedBlock 3 16 := joinBlocks grp39.1 b1304
  have b1306 : edgeBlock 9 67 3 0 := by decide +kernel
  have b1307 : edgeBlock 9 67 3 8 := by decide +kernel
  have b1308 : edgeBlock 9 67 4 0 := joinBlocks b1306 b1307
  have b1309 : edgeBlock 9 67 4 16 := by decide +kernel
  have b1310 : edgeBlock 9 67 5 0 := joinBlocks b1308 b1309
  have b1311 : edgeBlock 9 67 5 32 := by decide +kernel
  exact ⟨b1305, b1310, b1311⟩

set_option maxHeartbeats 0 in
private theorem grp41 : seedBlock 1 24 ∧ edgeBlock 9 71 7 0 := by
  have b1312 : edgeBlock 9 67 6 0 := joinBlocks grp40.2.1 grp40.2.2
  have b1313 : edgeBlock 9 67 6 64 := by decide +kernel
  have b1314 : edgeBlock 9 67 7 0 := joinBlocks b1312 b1313
  have b1315 : edgeBlock 9 67 7 128 := by decide +kernel
  have b1316 : edgeBlock 9 67 8 0 := joinBlocks b1314 b1315
  have b1317 : edgeBlock 9 67 8 256 := by decide +kernel
  have b1318 : edgeBlock 9 67 9 0 := joinBlocks b1316 b1317
  have b1319 : passed 10 67 := fromEdges (by decide +kernel) b1318
  have b1320 : seedBlock 0 24 := seedFromChild b1319
  have b1321 : seedBlock 0 25 := by decide +kernel
  have b1322 : seedBlock 1 24 := joinBlocks b1320 b1321
  have b1323 : edgeBlock 8 397 7 0 := by decide +kernel
  have b1324 : edgeBlock 8 397 7 128 := by decide +kernel
  have b1325 : edgeBlock 8 397 8 0 := joinBlocks b1323 b1324
  have b1326 : edgeBlock 8 397 8 256 := by decide +kernel
  have b1327 : edgeBlock 8 397 9 0 := joinBlocks b1325 b1326
  have b1328 : passed 9 397 := fromEdges (by decide +kernel) b1327
  have b1329 : edgeBlock 9 71 0 0 := fromChild (p := 397) (by decide +kernel) b1328
  have b1330 : edgeBlock 9 71 0 1 := by decide +kernel
  have b1331 : edgeBlock 9 71 1 0 := joinBlocks b1329 b1330
  have b1332 : edgeBlock 9 71 1 2 := by decide +kernel
  have b1333 : edgeBlock 9 71 2 0 := joinBlocks b1331 b1332
  have b1334 : edgeBlock 9 71 2 4 := by decide +kernel
  have b1335 : edgeBlock 9 71 3 0 := joinBlocks b1333 b1334
  have b1336 : edgeBlock 9 71 3 8 := by decide +kernel
  have b1337 : edgeBlock 9 71 4 0 := joinBlocks b1335 b1336
  have b1338 : edgeBlock 9 71 4 16 := by decide +kernel
  have b1339 : edgeBlock 9 71 5 0 := joinBlocks b1337 b1338
  have b1340 : edgeBlock 9 71 5 32 := by decide +kernel
  have b1341 : edgeBlock 9 71 6 0 := joinBlocks b1339 b1340
  have b1342 : edgeBlock 9 71 6 64 := by decide +kernel
  have b1343 : edgeBlock 9 71 7 0 := joinBlocks b1341 b1342
  exact ⟨b1322, b1343⟩

set_option maxHeartbeats 0 in
private theorem grp42 : seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 8 419 0 0 ∧ edgeBlock 7 2797 1 0 := by
  have b1344 : edgeBlock 9 71 7 128 := by decide +kernel
  have b1345 : edgeBlock 9 71 8 0 := joinBlocks grp41.2 b1344
  have b1346 : edgeBlock 9 71 8 256 := by decide +kernel
  have b1347 : edgeBlock 9 71 9 0 := joinBlocks b1345 b1346
  have b1348 : passed 10 71 := fromEdges (by decide +kernel) b1347
  have b1349 : seedBlock 0 26 := seedFromChild b1348
  have b1350 : edgeBlock 9 73 3 0 := by decide +kernel
  have b1351 : edgeBlock 9 73 3 8 := by decide +kernel
  have b1352 : edgeBlock 9 73 4 0 := joinBlocks b1350 b1351
  have b1353 : edgeBlock 9 73 4 16 := by decide +kernel
  have b1354 : edgeBlock 9 73 5 0 := joinBlocks b1352 b1353
  have b1355 : edgeBlock 9 73 5 32 := by decide +kernel
  have b1356 : edgeBlock 9 73 6 0 := joinBlocks b1354 b1355
  have b1357 : edgeBlock 9 73 6 64 := by decide +kernel
  have b1358 : edgeBlock 9 73 7 0 := joinBlocks b1356 b1357
  have b1359 : edgeBlock 9 73 7 128 := by decide +kernel
  have b1360 : edgeBlock 9 73 8 0 := joinBlocks b1358 b1359
  have b1361 : edgeBlock 9 73 8 256 := by decide +kernel
  have b1362 : edgeBlock 9 73 9 0 := joinBlocks b1360 b1361
  have b1363 : passed 10 73 := fromEdges (by decide +kernel) b1362
  have b1364 : seedBlock 0 27 := seedFromChild b1363
  have b1365 : seedBlock 1 26 := joinBlocks b1349 b1364
  have b1366 : seedBlock 2 24 := joinBlocks grp41.1 b1365
  have b1367 : seedBlock 1 28 := by decide +kernel
  have b1368 : edgeBlock 8 419 0 0 := by decide +kernel
  have b1369 : edgeBlock 6 8539 7 0 := by decide +kernel
  have b1370 : edgeBlock 6 8539 7 128 := by decide +kernel
  have b1371 : edgeBlock 6 8539 8 0 := joinBlocks b1369 b1370
  have b1372 : passed 7 8539 := fromEdges (by decide +kernel) b1371
  have b1373 : edgeBlock 7 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b1372
  have b1374 : edgeBlock 7 2797 0 1 := by decide +kernel
  have b1375 : edgeBlock 7 2797 1 0 := joinBlocks b1373 b1374
  exact ⟨b1366, b1367, b1368, b1375⟩

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 8 419 8 0 ∧ edgeBlock 8 419 8 256 := by
  have b1376 : edgeBlock 7 2797 1 2 := by decide +kernel
  have b1377 : edgeBlock 7 2797 2 0 := joinBlocks grp42.2.2.2 b1376
  have b1378 : edgeBlock 7 2797 2 4 := by decide +kernel
  have b1379 : edgeBlock 7 2797 3 0 := joinBlocks b1377 b1378
  have b1380 : edgeBlock 7 2797 3 8 := by decide +kernel
  have b1381 : edgeBlock 7 2797 4 0 := joinBlocks b1379 b1380
  have b1382 : edgeBlock 7 2797 4 16 := by decide +kernel
  have b1383 : edgeBlock 7 2797 5 0 := joinBlocks b1381 b1382
  have b1384 : edgeBlock 7 2797 5 32 := by decide +kernel
  have b1385 : edgeBlock 7 2797 6 0 := joinBlocks b1383 b1384
  have b1386 : edgeBlock 7 2797 6 64 := by decide +kernel
  have b1387 : edgeBlock 7 2797 7 0 := joinBlocks b1385 b1386
  have b1388 : edgeBlock 7 2797 7 128 := by decide +kernel
  have b1389 : edgeBlock 7 2797 8 0 := joinBlocks b1387 b1388
  have b1390 : passed 8 2797 := fromEdges (by decide +kernel) b1389
  have b1391 : edgeBlock 8 419 0 1 := fromChild (p := 2797) (by decide +kernel) b1390
  have b1392 : edgeBlock 8 419 1 0 := joinBlocks grp42.2.2.1 b1391
  have b1393 : edgeBlock 8 419 1 2 := by decide +kernel
  have b1394 : edgeBlock 8 419 2 0 := joinBlocks b1392 b1393
  have b1395 : edgeBlock 8 419 2 4 := by decide +kernel
  have b1396 : edgeBlock 8 419 3 0 := joinBlocks b1394 b1395
  have b1397 : edgeBlock 8 419 3 8 := by decide +kernel
  have b1398 : edgeBlock 8 419 4 0 := joinBlocks b1396 b1397
  have b1399 : edgeBlock 8 419 4 16 := by decide +kernel
  have b1400 : edgeBlock 8 419 5 0 := joinBlocks b1398 b1399
  have b1401 : edgeBlock 8 419 5 32 := by decide +kernel
  have b1402 : edgeBlock 8 419 6 0 := joinBlocks b1400 b1401
  have b1403 : edgeBlock 8 419 6 64 := by decide +kernel
  have b1404 : edgeBlock 8 419 7 0 := joinBlocks b1402 b1403
  have b1405 : edgeBlock 8 419 7 128 := by decide +kernel
  have b1406 : edgeBlock 8 419 8 0 := joinBlocks b1404 b1405
  have b1407 : edgeBlock 8 419 8 256 := by decide +kernel
  exact ⟨b1406, b1407⟩

set_option maxHeartbeats 0 in
private theorem grp44 : seedBlock 5 0 ∧ edgeBlock 8 499 5 0 := by
  have b1408 : edgeBlock 8 419 9 0 := joinBlocks grp43.1 grp43.2
  have b1409 : passed 9 419 := fromEdges (by decide +kernel) b1408
  have b1410 : edgeBlock 9 79 0 0 := fromChild (p := 419) (by decide +kernel) b1409
  have b1411 : edgeBlock 9 79 0 1 := by decide +kernel
  have b1412 : edgeBlock 9 79 1 0 := joinBlocks b1410 b1411
  have b1413 : edgeBlock 9 79 1 2 := by decide +kernel
  have b1414 : edgeBlock 9 79 2 0 := joinBlocks b1412 b1413
  have b1415 : edgeBlock 9 79 2 4 := by decide +kernel
  have b1416 : edgeBlock 9 79 3 0 := joinBlocks b1414 b1415
  have b1417 : edgeBlock 9 79 3 8 := by decide +kernel
  have b1418 : edgeBlock 9 79 4 0 := joinBlocks b1416 b1417
  have b1419 : edgeBlock 9 79 4 16 := by decide +kernel
  have b1420 : edgeBlock 9 79 5 0 := joinBlocks b1418 b1419
  have b1421 : edgeBlock 9 79 5 32 := by decide +kernel
  have b1422 : edgeBlock 9 79 6 0 := joinBlocks b1420 b1421
  have b1423 : edgeBlock 9 79 6 64 := by decide +kernel
  have b1424 : edgeBlock 9 79 7 0 := joinBlocks b1422 b1423
  have b1425 : edgeBlock 9 79 7 128 := by decide +kernel
  have b1426 : edgeBlock 9 79 8 0 := joinBlocks b1424 b1425
  have b1427 : edgeBlock 9 79 8 256 := by decide +kernel
  have b1428 : edgeBlock 9 79 9 0 := joinBlocks b1426 b1427
  have b1429 : passed 10 79 := fromEdges (by decide +kernel) b1428
  have b1430 : seedBlock 0 30 := seedFromChild b1429
  have b1431 : seedBlock 0 31 := by decide +kernel
  have b1432 : seedBlock 1 30 := joinBlocks b1430 b1431
  have b1433 : seedBlock 2 28 := joinBlocks grp42.2.1 b1432
  have b1434 : seedBlock 3 24 := joinBlocks grp42.1 b1433
  have b1435 : seedBlock 4 16 := joinBlocks grp40.1 b1434
  have b1436 : seedBlock 5 0 := joinBlocks grp38.1 b1435
  have b1437 : edgeBlock 8 499 4 0 := by decide +kernel
  have b1438 : edgeBlock 8 499 4 16 := by decide +kernel
  have b1439 : edgeBlock 8 499 5 0 := joinBlocks b1437 b1438
  exact ⟨b1436, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp45 : seedBlock 1 32 := by
  have b1440 : edgeBlock 8 499 5 32 := by decide +kernel
  have b1441 : edgeBlock 8 499 6 0 := joinBlocks grp44.2 b1440
  have b1442 : edgeBlock 8 499 6 64 := by decide +kernel
  have b1443 : edgeBlock 8 499 7 0 := joinBlocks b1441 b1442
  have b1444 : edgeBlock 8 499 7 128 := by decide +kernel
  have b1445 : edgeBlock 8 499 8 0 := joinBlocks b1443 b1444
  have b1446 : edgeBlock 8 499 8 256 := by decide +kernel
  have b1447 : edgeBlock 8 499 9 0 := joinBlocks b1445 b1446
  have b1448 : passed 9 499 := fromEdges (by decide +kernel) b1447
  have b1449 : edgeBlock 9 83 0 0 := fromChild (p := 499) (by decide +kernel) b1448
  have b1450 : edgeBlock 9 83 0 1 := by decide +kernel
  have b1451 : edgeBlock 9 83 1 0 := joinBlocks b1449 b1450
  have b1452 : edgeBlock 9 83 1 2 := by decide +kernel
  have b1453 : edgeBlock 9 83 2 0 := joinBlocks b1451 b1452
  have b1454 : edgeBlock 9 83 2 4 := by decide +kernel
  have b1455 : edgeBlock 9 83 3 0 := joinBlocks b1453 b1454
  have b1456 : edgeBlock 9 83 3 8 := by decide +kernel
  have b1457 : edgeBlock 9 83 4 0 := joinBlocks b1455 b1456
  have b1458 : edgeBlock 9 83 4 16 := by decide +kernel
  have b1459 : edgeBlock 9 83 5 0 := joinBlocks b1457 b1458
  have b1460 : edgeBlock 9 83 5 32 := by decide +kernel
  have b1461 : edgeBlock 9 83 6 0 := joinBlocks b1459 b1460
  have b1462 : edgeBlock 9 83 6 64 := by decide +kernel
  have b1463 : edgeBlock 9 83 7 0 := joinBlocks b1461 b1462
  have b1464 : edgeBlock 9 83 7 128 := by decide +kernel
  have b1465 : edgeBlock 9 83 8 0 := joinBlocks b1463 b1464
  have b1466 : edgeBlock 9 83 8 256 := by decide +kernel
  have b1467 : edgeBlock 9 83 9 0 := joinBlocks b1465 b1466
  have b1468 : passed 10 83 := fromEdges (by decide +kernel) b1467
  have b1469 : seedBlock 0 32 := seedFromChild b1468
  have b1470 : seedBlock 0 33 := by decide +kernel
  have b1471 : seedBlock 1 32 := joinBlocks b1469 b1470
  exact b1471

set_option maxHeartbeats 0 in
private theorem grp46 : seedBlock 0 34 ∧ edgeBlock 8 379 9 0 := by
  have b1472 : seedBlock 0 34 := by decide +kernel
  have b1473 : edgeBlock 7 1847 6 0 := by decide +kernel
  have b1474 : edgeBlock 7 1847 6 64 := by decide +kernel
  have b1475 : edgeBlock 7 1847 7 0 := joinBlocks b1473 b1474
  have b1476 : edgeBlock 7 1847 7 128 := by decide +kernel
  have b1477 : edgeBlock 7 1847 8 0 := joinBlocks b1475 b1476
  have b1478 : edgeBlock 7 1847 8 256 := by decide +kernel
  have b1479 : edgeBlock 7 1847 9 0 := joinBlocks b1477 b1478
  have b1480 : passed 8 1847 := fromEdges (by decide +kernel) b1479
  have b1481 : edgeBlock 8 379 0 0 := fromChild (p := 1847) (by decide +kernel) b1480
  have b1482 : edgeBlock 8 379 0 1 := by decide +kernel
  have b1483 : edgeBlock 8 379 1 0 := joinBlocks b1481 b1482
  have b1484 : edgeBlock 8 379 1 2 := by decide +kernel
  have b1485 : edgeBlock 8 379 2 0 := joinBlocks b1483 b1484
  have b1486 : edgeBlock 8 379 1 4 := by decide +kernel
  have b1487 : edgeBlock 8 379 0 6 := by decide +kernel
  have b1488 : edgeBlock 8 379 0 7 := by decide +kernel
  have b1489 : edgeBlock 8 379 1 6 := joinBlocks b1487 b1488
  have b1490 : edgeBlock 8 379 2 4 := joinBlocks b1486 b1489
  have b1491 : edgeBlock 8 379 3 0 := joinBlocks b1485 b1490
  have b1492 : edgeBlock 8 379 3 8 := by decide +kernel
  have b1493 : edgeBlock 8 379 4 0 := joinBlocks b1491 b1492
  have b1494 : edgeBlock 8 379 4 16 := by decide +kernel
  have b1495 : edgeBlock 8 379 5 0 := joinBlocks b1493 b1494
  have b1496 : edgeBlock 8 379 5 32 := by decide +kernel
  have b1497 : edgeBlock 8 379 6 0 := joinBlocks b1495 b1496
  have b1498 : edgeBlock 8 379 6 64 := by decide +kernel
  have b1499 : edgeBlock 8 379 7 0 := joinBlocks b1497 b1498
  have b1500 : edgeBlock 8 379 7 128 := by decide +kernel
  have b1501 : edgeBlock 8 379 8 0 := joinBlocks b1499 b1500
  have b1502 : edgeBlock 8 379 8 256 := by decide +kernel
  have b1503 : edgeBlock 8 379 9 0 := joinBlocks b1501 b1502
  exact ⟨b1472, b1503⟩

set_option maxHeartbeats 0 in
private theorem grp47 : seedBlock 2 32 ∧ seedBlock 1 36 ∧ seedBlock 0 38 ∧ passed 10 97 := by
  have b1504 : passed 9 379 := fromEdges (by decide +kernel) grp46.2
  have b1505 : edgeBlock 9 89 0 0 := fromChild (p := 379) (by decide +kernel) b1504
  have b1506 : edgeBlock 9 89 0 1 := by decide +kernel
  have b1507 : edgeBlock 9 89 1 0 := joinBlocks b1505 b1506
  have b1508 : edgeBlock 9 89 1 2 := by decide +kernel
  have b1509 : edgeBlock 9 89 2 0 := joinBlocks b1507 b1508
  have b1510 : edgeBlock 9 89 2 4 := by decide +kernel
  have b1511 : edgeBlock 9 89 3 0 := joinBlocks b1509 b1510
  have b1512 : edgeBlock 9 89 3 8 := by decide +kernel
  have b1513 : edgeBlock 9 89 4 0 := joinBlocks b1511 b1512
  have b1514 : edgeBlock 9 89 4 16 := by decide +kernel
  have b1515 : edgeBlock 9 89 5 0 := joinBlocks b1513 b1514
  have b1516 : edgeBlock 9 89 5 32 := by decide +kernel
  have b1517 : edgeBlock 9 89 6 0 := joinBlocks b1515 b1516
  have b1518 : edgeBlock 9 89 6 64 := by decide +kernel
  have b1519 : edgeBlock 9 89 7 0 := joinBlocks b1517 b1518
  have b1520 : edgeBlock 9 89 7 128 := by decide +kernel
  have b1521 : edgeBlock 9 89 8 0 := joinBlocks b1519 b1520
  have b1522 : edgeBlock 9 89 8 256 := by decide +kernel
  have b1523 : edgeBlock 9 89 9 0 := joinBlocks b1521 b1522
  have b1524 : passed 10 89 := fromEdges (by decide +kernel) b1523
  have b1525 : seedBlock 0 35 := seedFromChild b1524
  have b1526 : seedBlock 1 34 := joinBlocks grp46.1 b1525
  have b1527 : seedBlock 2 32 := joinBlocks grp45 b1526
  have b1528 : seedBlock 1 36 := by decide +kernel
  have b1529 : seedBlock 0 38 := by decide +kernel
  have b1530 : edgeBlock 9 97 7 0 := by decide +kernel
  have b1531 : edgeBlock 9 97 7 128 := by decide +kernel
  have b1532 : edgeBlock 9 97 8 0 := joinBlocks b1530 b1531
  have b1533 : edgeBlock 9 97 8 256 := by decide +kernel
  have b1534 : edgeBlock 9 97 9 0 := joinBlocks b1532 b1533
  have b1535 : passed 10 97 := fromEdges (by decide +kernel) b1534
  exact ⟨b1527, b1528, b1529, b1535⟩

set_option maxHeartbeats 0 in
private theorem grp48 : seedBlock 3 32 ∧ seedBlock 1 40 ∧ edgeBlock 9 103 0 0 ∧ edgeBlock 8 557 6 0 ∧ edgeBlock 8 557 6 64 := by
  have b1536 : seedBlock 0 39 := seedFromChild grp47.2.2.2
  have b1537 : seedBlock 1 38 := joinBlocks grp47.2.2.1 b1536
  have b1538 : seedBlock 2 36 := joinBlocks grp47.2.1 b1537
  have b1539 : seedBlock 3 32 := joinBlocks grp47.1 b1538
  have b1540 : seedBlock 0 40 := by decide +kernel
  have b1541 : edgeBlock 9 101 3 0 := by decide +kernel
  have b1542 : edgeBlock 9 101 3 8 := by decide +kernel
  have b1543 : edgeBlock 9 101 4 0 := joinBlocks b1541 b1542
  have b1544 : edgeBlock 9 101 4 16 := by decide +kernel
  have b1545 : edgeBlock 9 101 5 0 := joinBlocks b1543 b1544
  have b1546 : edgeBlock 9 101 5 32 := by decide +kernel
  have b1547 : edgeBlock 9 101 6 0 := joinBlocks b1545 b1546
  have b1548 : edgeBlock 9 101 6 64 := by decide +kernel
  have b1549 : edgeBlock 9 101 7 0 := joinBlocks b1547 b1548
  have b1550 : edgeBlock 9 101 7 128 := by decide +kernel
  have b1551 : edgeBlock 9 101 8 0 := joinBlocks b1549 b1550
  have b1552 : edgeBlock 9 101 8 256 := by decide +kernel
  have b1553 : edgeBlock 9 101 9 0 := joinBlocks b1551 b1552
  have b1554 : passed 10 101 := fromEdges (by decide +kernel) b1553
  have b1555 : seedBlock 0 41 := seedFromChild b1554
  have b1556 : seedBlock 1 40 := joinBlocks b1540 b1555
  have b1557 : edgeBlock 9 103 0 0 := by decide +kernel
  have b1558 : edgeBlock 8 557 2 0 := by decide +kernel
  have b1559 : edgeBlock 8 557 2 4 := by decide +kernel
  have b1560 : edgeBlock 8 557 3 0 := joinBlocks b1558 b1559
  have b1561 : edgeBlock 8 557 3 8 := by decide +kernel
  have b1562 : edgeBlock 8 557 4 0 := joinBlocks b1560 b1561
  have b1563 : edgeBlock 8 557 4 16 := by decide +kernel
  have b1564 : edgeBlock 8 557 5 0 := joinBlocks b1562 b1563
  have b1565 : edgeBlock 8 557 5 32 := by decide +kernel
  have b1566 : edgeBlock 8 557 6 0 := joinBlocks b1564 b1565
  have b1567 : edgeBlock 8 557 6 64 := by decide +kernel
  exact ⟨b1539, b1556, b1557, b1566, b1567⟩

set_option maxHeartbeats 0 in
private theorem grp49 : seedBlock 2 40 ∧ edgeBlock 9 107 4 0 := by
  have b1568 : edgeBlock 8 557 7 0 := joinBlocks grp48.2.2.2.1 grp48.2.2.2.2
  have b1569 : edgeBlock 8 557 7 128 := by decide +kernel
  have b1570 : edgeBlock 8 557 8 0 := joinBlocks b1568 b1569
  have b1571 : passed 9 557 := fromEdges (by decide +kernel) b1570
  have b1572 : edgeBlock 9 103 0 1 := fromChild (p := 557) (by decide +kernel) b1571
  have b1573 : edgeBlock 9 103 1 0 := joinBlocks grp48.2.2.1 b1572
  have b1574 : edgeBlock 9 103 1 2 := by decide +kernel
  have b1575 : edgeBlock 9 103 2 0 := joinBlocks b1573 b1574
  have b1576 : edgeBlock 9 103 2 4 := by decide +kernel
  have b1577 : edgeBlock 9 103 3 0 := joinBlocks b1575 b1576
  have b1578 : edgeBlock 9 103 3 8 := by decide +kernel
  have b1579 : edgeBlock 9 103 4 0 := joinBlocks b1577 b1578
  have b1580 : edgeBlock 9 103 4 16 := by decide +kernel
  have b1581 : edgeBlock 9 103 5 0 := joinBlocks b1579 b1580
  have b1582 : edgeBlock 9 103 5 32 := by decide +kernel
  have b1583 : edgeBlock 9 103 6 0 := joinBlocks b1581 b1582
  have b1584 : edgeBlock 9 103 6 64 := by decide +kernel
  have b1585 : edgeBlock 9 103 7 0 := joinBlocks b1583 b1584
  have b1586 : edgeBlock 9 103 7 128 := by decide +kernel
  have b1587 : edgeBlock 9 103 8 0 := joinBlocks b1585 b1586
  have b1588 : edgeBlock 9 103 8 256 := by decide +kernel
  have b1589 : edgeBlock 9 103 9 0 := joinBlocks b1587 b1588
  have b1590 : passed 10 103 := fromEdges (by decide +kernel) b1589
  have b1591 : seedBlock 0 42 := seedFromChild b1590
  have b1592 : seedBlock 0 43 := by decide +kernel
  have b1593 : seedBlock 1 42 := joinBlocks b1591 b1592
  have b1594 : seedBlock 2 40 := joinBlocks grp48.2.1 b1593
  have b1595 : edgeBlock 9 107 2 0 := by decide +kernel
  have b1596 : edgeBlock 9 107 2 4 := by decide +kernel
  have b1597 : edgeBlock 9 107 3 0 := joinBlocks b1595 b1596
  have b1598 : edgeBlock 9 107 3 8 := by decide +kernel
  have b1599 : edgeBlock 9 107 4 0 := joinBlocks b1597 b1598
  exact ⟨b1594, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp50 : seedBlock 1 44 ∧ seedBlock 0 46 ∧ edgeBlock 9 113 8 0 := by
  have b1600 : edgeBlock 9 107 4 16 := by decide +kernel
  have b1601 : edgeBlock 9 107 5 0 := joinBlocks grp49.2 b1600
  have b1602 : edgeBlock 9 107 5 32 := by decide +kernel
  have b1603 : edgeBlock 9 107 6 0 := joinBlocks b1601 b1602
  have b1604 : edgeBlock 9 107 6 64 := by decide +kernel
  have b1605 : edgeBlock 9 107 7 0 := joinBlocks b1603 b1604
  have b1606 : edgeBlock 9 107 7 128 := by decide +kernel
  have b1607 : edgeBlock 9 107 8 0 := joinBlocks b1605 b1606
  have b1608 : edgeBlock 9 107 8 256 := by decide +kernel
  have b1609 : edgeBlock 9 107 9 0 := joinBlocks b1607 b1608
  have b1610 : passed 10 107 := fromEdges (by decide +kernel) b1609
  have b1611 : seedBlock 0 44 := seedFromChild b1610
  have b1612 : edgeBlock 9 109 4 0 := by decide +kernel
  have b1613 : edgeBlock 9 109 4 16 := by decide +kernel
  have b1614 : edgeBlock 9 109 5 0 := joinBlocks b1612 b1613
  have b1615 : edgeBlock 9 109 5 32 := by decide +kernel
  have b1616 : edgeBlock 9 109 6 0 := joinBlocks b1614 b1615
  have b1617 : edgeBlock 9 109 6 64 := by decide +kernel
  have b1618 : edgeBlock 9 109 7 0 := joinBlocks b1616 b1617
  have b1619 : edgeBlock 9 109 7 128 := by decide +kernel
  have b1620 : edgeBlock 9 109 8 0 := joinBlocks b1618 b1619
  have b1621 : edgeBlock 9 109 8 256 := by decide +kernel
  have b1622 : edgeBlock 9 109 9 0 := joinBlocks b1620 b1621
  have b1623 : passed 10 109 := fromEdges (by decide +kernel) b1622
  have b1624 : seedBlock 0 45 := seedFromChild b1623
  have b1625 : seedBlock 1 44 := joinBlocks b1611 b1624
  have b1626 : seedBlock 0 46 := by decide +kernel
  have b1627 : edgeBlock 9 113 6 0 := by decide +kernel
  have b1628 : edgeBlock 9 113 6 64 := by decide +kernel
  have b1629 : edgeBlock 9 113 7 0 := joinBlocks b1627 b1628
  have b1630 : edgeBlock 9 113 7 128 := by decide +kernel
  have b1631 : edgeBlock 9 113 8 0 := joinBlocks b1629 b1630
  exact ⟨b1625, b1626, b1631⟩

set_option maxHeartbeats 0 in
private theorem grp51 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ seedBlock 2 56 ∧ edgeBlock 9 139 3 0 ∧ edgeBlock 9 139 3 8 := by
  have b1632 : edgeBlock 9 113 8 256 := by decide +kernel
  have b1633 : edgeBlock 9 113 9 0 := joinBlocks grp50.2.2 b1632
  have b1634 : passed 10 113 := fromEdges (by decide +kernel) b1633
  have b1635 : seedBlock 0 47 := seedFromChild b1634
  have b1636 : seedBlock 1 46 := joinBlocks grp50.2.1 b1635
  have b1637 : seedBlock 2 44 := joinBlocks grp50.1 b1636
  have b1638 : seedBlock 3 40 := joinBlocks grp49.1 b1637
  have b1639 : seedBlock 4 32 := joinBlocks grp48.1 b1638
  have b1640 : seedBlock 3 48 := by decide +kernel
  have b1641 : edgeBlock 9 131 6 0 := by decide +kernel
  have b1642 : edgeBlock 9 131 6 64 := by decide +kernel
  have b1643 : edgeBlock 9 131 7 0 := joinBlocks b1641 b1642
  have b1644 : edgeBlock 9 131 7 128 := by decide +kernel
  have b1645 : edgeBlock 9 131 8 0 := joinBlocks b1643 b1644
  have b1646 : passed 10 131 := fromEdges (by decide +kernel) b1645
  have b1647 : seedBlock 0 56 := seedFromChild b1646
  have b1648 : seedBlock 0 57 := by decide +kernel
  have b1649 : seedBlock 1 56 := joinBlocks b1647 b1648
  have b1650 : seedBlock 0 58 := by decide +kernel
  have b1651 : edgeBlock 9 137 7 0 := by decide +kernel
  have b1652 : edgeBlock 9 137 7 128 := by decide +kernel
  have b1653 : edgeBlock 9 137 8 0 := joinBlocks b1651 b1652
  have b1654 : passed 10 137 := fromEdges (by decide +kernel) b1653
  have b1655 : seedBlock 0 59 := seedFromChild b1654
  have b1656 : seedBlock 1 58 := joinBlocks b1650 b1655
  have b1657 : seedBlock 2 56 := joinBlocks b1649 b1656
  have b1658 : edgeBlock 9 139 1 0 := by decide +kernel
  have b1659 : edgeBlock 9 139 1 2 := by decide +kernel
  have b1660 : edgeBlock 9 139 2 0 := joinBlocks b1658 b1659
  have b1661 : edgeBlock 9 139 2 4 := by decide +kernel
  have b1662 : edgeBlock 9 139 3 0 := joinBlocks b1660 b1661
  have b1663 : edgeBlock 9 139 3 8 := by decide +kernel
  exact ⟨b1639, b1640, b1657, b1662, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp52 : seedBlock 6 0 ∧ seedBlock 0 64 ∧ edgeBlock 9 149 7 0 ∧ edgeBlock 9 149 7 128 := by
  have b1664 : edgeBlock 9 139 4 0 := joinBlocks grp51.2.2.2.1 grp51.2.2.2.2
  have b1665 : edgeBlock 9 139 4 16 := by decide +kernel
  have b1666 : edgeBlock 9 139 5 0 := joinBlocks b1664 b1665
  have b1667 : edgeBlock 9 139 5 32 := by decide +kernel
  have b1668 : edgeBlock 9 139 6 0 := joinBlocks b1666 b1667
  have b1669 : edgeBlock 9 139 6 64 := by decide +kernel
  have b1670 : edgeBlock 9 139 7 0 := joinBlocks b1668 b1669
  have b1671 : edgeBlock 9 139 7 128 := by decide +kernel
  have b1672 : edgeBlock 9 139 8 0 := joinBlocks b1670 b1671
  have b1673 : passed 10 139 := fromEdges (by decide +kernel) b1672
  have b1674 : seedBlock 0 60 := seedFromChild b1673
  have b1675 : seedBlock 0 61 := by decide +kernel
  have b1676 : seedBlock 1 60 := joinBlocks b1674 b1675
  have b1677 : seedBlock 1 62 := by decide +kernel
  have b1678 : seedBlock 2 60 := joinBlocks b1676 b1677
  have b1679 : seedBlock 3 56 := joinBlocks grp51.2.2.1 b1678
  have b1680 : seedBlock 4 48 := joinBlocks grp51.2.1 b1679
  have b1681 : seedBlock 5 32 := joinBlocks grp51.1 b1680
  have b1682 : seedBlock 6 0 := joinBlocks grp44.1 b1681
  have b1683 : seedBlock 0 64 := by decide +kernel
  have b1684 : edgeBlock 9 149 2 0 := by decide +kernel
  have b1685 : edgeBlock 9 149 2 4 := by decide +kernel
  have b1686 : edgeBlock 9 149 3 0 := joinBlocks b1684 b1685
  have b1687 : edgeBlock 9 149 3 8 := by decide +kernel
  have b1688 : edgeBlock 9 149 4 0 := joinBlocks b1686 b1687
  have b1689 : edgeBlock 9 149 4 16 := by decide +kernel
  have b1690 : edgeBlock 9 149 5 0 := joinBlocks b1688 b1689
  have b1691 : edgeBlock 9 149 5 32 := by decide +kernel
  have b1692 : edgeBlock 9 149 6 0 := joinBlocks b1690 b1691
  have b1693 : edgeBlock 9 149 6 64 := by decide +kernel
  have b1694 : edgeBlock 9 149 7 0 := joinBlocks b1692 b1693
  have b1695 : edgeBlock 9 149 7 128 := by decide +kernel
  exact ⟨b1682, b1683, b1694, b1695⟩

set_option maxHeartbeats 0 in
private theorem grp53 : seedBlock 2 64 ∧ seedBlock 0 68 ∧ edgeBlock 8 547 6 0 := by
  have b1696 : edgeBlock 9 149 8 0 := joinBlocks grp52.2.2.1 grp52.2.2.2
  have b1697 : passed 10 149 := fromEdges (by decide +kernel) b1696
  have b1698 : seedBlock 0 65 := seedFromChild b1697
  have b1699 : seedBlock 1 64 := joinBlocks grp52.2.1 b1698
  have b1700 : edgeBlock 9 151 1 0 := by decide +kernel
  have b1701 : edgeBlock 9 151 1 2 := by decide +kernel
  have b1702 : edgeBlock 9 151 2 0 := joinBlocks b1700 b1701
  have b1703 : edgeBlock 9 151 2 4 := by decide +kernel
  have b1704 : edgeBlock 9 151 3 0 := joinBlocks b1702 b1703
  have b1705 : edgeBlock 9 151 3 8 := by decide +kernel
  have b1706 : edgeBlock 9 151 4 0 := joinBlocks b1704 b1705
  have b1707 : edgeBlock 9 151 4 16 := by decide +kernel
  have b1708 : edgeBlock 9 151 5 0 := joinBlocks b1706 b1707
  have b1709 : edgeBlock 9 151 5 32 := by decide +kernel
  have b1710 : edgeBlock 9 151 6 0 := joinBlocks b1708 b1709
  have b1711 : edgeBlock 9 151 6 64 := by decide +kernel
  have b1712 : edgeBlock 9 151 7 0 := joinBlocks b1710 b1711
  have b1713 : edgeBlock 9 151 7 128 := by decide +kernel
  have b1714 : edgeBlock 9 151 8 0 := joinBlocks b1712 b1713
  have b1715 : passed 10 151 := fromEdges (by decide +kernel) b1714
  have b1716 : seedBlock 0 66 := seedFromChild b1715
  have b1717 : seedBlock 0 67 := by decide +kernel
  have b1718 : seedBlock 1 66 := joinBlocks b1716 b1717
  have b1719 : seedBlock 2 64 := joinBlocks b1699 b1718
  have b1720 : seedBlock 0 68 := by decide +kernel
  have b1721 : edgeBlock 8 547 3 0 := by decide +kernel
  have b1722 : edgeBlock 8 547 3 8 := by decide +kernel
  have b1723 : edgeBlock 8 547 4 0 := joinBlocks b1721 b1722
  have b1724 : edgeBlock 8 547 4 16 := by decide +kernel
  have b1725 : edgeBlock 8 547 5 0 := joinBlocks b1723 b1724
  have b1726 : edgeBlock 8 547 5 32 := by decide +kernel
  have b1727 : edgeBlock 8 547 6 0 := joinBlocks b1725 b1726
  exact ⟨b1719, b1720, b1727⟩

set_option maxHeartbeats 0 in
private theorem grp54 : seedBlock 3 64 ∧ edgeBlock 9 163 4 0 ∧ edgeBlock 9 163 4 16 := by
  have b1728 : edgeBlock 8 547 6 64 := by decide +kernel
  have b1729 : edgeBlock 8 547 7 0 := joinBlocks grp53.2.2 b1728
  have b1730 : edgeBlock 8 547 7 128 := by decide +kernel
  have b1731 : edgeBlock 8 547 8 0 := joinBlocks b1729 b1730
  have b1732 : passed 9 547 := fromEdges (by decide +kernel) b1731
  have b1733 : edgeBlock 9 157 0 0 := fromChild (p := 547) (by decide +kernel) b1732
  have b1734 : edgeBlock 9 157 0 1 := by decide +kernel
  have b1735 : edgeBlock 9 157 1 0 := joinBlocks b1733 b1734
  have b1736 : edgeBlock 9 157 1 2 := by decide +kernel
  have b1737 : edgeBlock 9 157 2 0 := joinBlocks b1735 b1736
  have b1738 : edgeBlock 9 157 2 4 := by decide +kernel
  have b1739 : edgeBlock 9 157 3 0 := joinBlocks b1737 b1738
  have b1740 : edgeBlock 9 157 3 8 := by decide +kernel
  have b1741 : edgeBlock 9 157 4 0 := joinBlocks b1739 b1740
  have b1742 : edgeBlock 9 157 4 16 := by decide +kernel
  have b1743 : edgeBlock 9 157 5 0 := joinBlocks b1741 b1742
  have b1744 : edgeBlock 9 157 5 32 := by decide +kernel
  have b1745 : edgeBlock 9 157 6 0 := joinBlocks b1743 b1744
  have b1746 : edgeBlock 9 157 6 64 := by decide +kernel
  have b1747 : edgeBlock 9 157 7 0 := joinBlocks b1745 b1746
  have b1748 : edgeBlock 9 157 7 128 := by decide +kernel
  have b1749 : edgeBlock 9 157 8 0 := joinBlocks b1747 b1748
  have b1750 : passed 10 157 := fromEdges (by decide +kernel) b1749
  have b1751 : seedBlock 0 69 := seedFromChild b1750
  have b1752 : seedBlock 1 68 := joinBlocks grp53.2.1 b1751
  have b1753 : seedBlock 1 70 := by decide +kernel
  have b1754 : seedBlock 2 68 := joinBlocks b1752 b1753
  have b1755 : seedBlock 3 64 := joinBlocks grp53.1 b1754
  have b1756 : edgeBlock 9 163 3 0 := by decide +kernel
  have b1757 : edgeBlock 9 163 3 8 := by decide +kernel
  have b1758 : edgeBlock 9 163 4 0 := joinBlocks b1756 b1757
  have b1759 : edgeBlock 9 163 4 16 := by decide +kernel
  exact ⟨b1755, b1758, b1759⟩

set_option maxHeartbeats 0 in
private theorem grp55 : seedBlock 4 64 ∧ passed 9 1019 := by
  have b1760 : edgeBlock 9 163 5 0 := joinBlocks grp54.2.1 grp54.2.2
  have b1761 : edgeBlock 9 163 5 32 := by decide +kernel
  have b1762 : edgeBlock 9 163 6 0 := joinBlocks b1760 b1761
  have b1763 : edgeBlock 9 163 6 64 := by decide +kernel
  have b1764 : edgeBlock 9 163 7 0 := joinBlocks b1762 b1763
  have b1765 : edgeBlock 9 163 7 128 := by decide +kernel
  have b1766 : edgeBlock 9 163 8 0 := joinBlocks b1764 b1765
  have b1767 : passed 10 163 := fromEdges (by decide +kernel) b1766
  have b1768 : seedBlock 0 72 := seedFromChild b1767
  have b1769 : seedBlock 0 73 := by decide +kernel
  have b1770 : seedBlock 1 72 := joinBlocks b1768 b1769
  have b1771 : edgeBlock 9 167 4 0 := by decide +kernel
  have b1772 : edgeBlock 9 167 4 16 := by decide +kernel
  have b1773 : edgeBlock 9 167 5 0 := joinBlocks b1771 b1772
  have b1774 : edgeBlock 9 167 5 32 := by decide +kernel
  have b1775 : edgeBlock 9 167 6 0 := joinBlocks b1773 b1774
  have b1776 : edgeBlock 9 167 6 64 := by decide +kernel
  have b1777 : edgeBlock 9 167 7 0 := joinBlocks b1775 b1776
  have b1778 : edgeBlock 9 167 7 128 := by decide +kernel
  have b1779 : edgeBlock 9 167 8 0 := joinBlocks b1777 b1778
  have b1780 : passed 10 167 := fromEdges (by decide +kernel) b1779
  have b1781 : seedBlock 0 74 := seedFromChild b1780
  have b1782 : seedBlock 0 75 := by decide +kernel
  have b1783 : seedBlock 1 74 := joinBlocks b1781 b1782
  have b1784 : seedBlock 2 72 := joinBlocks b1770 b1783
  have b1785 : seedBlock 2 76 := by decide +kernel
  have b1786 : seedBlock 3 72 := joinBlocks b1784 b1785
  have b1787 : seedBlock 4 64 := joinBlocks grp54.1 b1786
  have b1788 : edgeBlock 8 1019 6 0 := by decide +kernel
  have b1789 : edgeBlock 8 1019 6 64 := by decide +kernel
  have b1790 : edgeBlock 8 1019 7 0 := joinBlocks b1788 b1789
  have b1791 : passed 9 1019 := fromEdges (by decide +kernel) b1790
  exact ⟨b1787, b1791⟩

set_option maxHeartbeats 0 in
private theorem grp56 : seedBlock 2 80 ∧ seedBlock 1 84 ∧ seedBlock 0 86 ∧ seedBlock 0 87 := by
  have b1792 : edgeBlock 9 179 0 0 := fromChild (p := 1019) (by decide +kernel) grp55.2
  have b1793 : edgeBlock 9 179 0 1 := by decide +kernel
  have b1794 : edgeBlock 9 179 1 0 := joinBlocks b1792 b1793
  have b1795 : edgeBlock 9 179 1 2 := by decide +kernel
  have b1796 : edgeBlock 9 179 2 0 := joinBlocks b1794 b1795
  have b1797 : edgeBlock 9 179 2 4 := by decide +kernel
  have b1798 : edgeBlock 9 179 3 0 := joinBlocks b1796 b1797
  have b1799 : edgeBlock 9 179 3 8 := by decide +kernel
  have b1800 : edgeBlock 9 179 4 0 := joinBlocks b1798 b1799
  have b1801 : edgeBlock 9 179 4 16 := by decide +kernel
  have b1802 : edgeBlock 9 179 5 0 := joinBlocks b1800 b1801
  have b1803 : edgeBlock 9 179 5 32 := by decide +kernel
  have b1804 : edgeBlock 9 179 6 0 := joinBlocks b1802 b1803
  have b1805 : edgeBlock 9 179 6 64 := by decide +kernel
  have b1806 : edgeBlock 9 179 7 0 := joinBlocks b1804 b1805
  have b1807 : edgeBlock 9 179 7 128 := by decide +kernel
  have b1808 : edgeBlock 9 179 8 0 := joinBlocks b1806 b1807
  have b1809 : passed 10 179 := fromEdges (by decide +kernel) b1808
  have b1810 : seedBlock 0 80 := seedFromChild b1809
  have b1811 : seedBlock 0 81 := by decide +kernel
  have b1812 : seedBlock 1 80 := joinBlocks b1810 b1811
  have b1813 : seedBlock 1 82 := by decide +kernel
  have b1814 : seedBlock 2 80 := joinBlocks b1812 b1813
  have b1815 : seedBlock 1 84 := by decide +kernel
  have b1816 : edgeBlock 9 191 6 0 := by decide +kernel
  have b1817 : edgeBlock 9 191 6 64 := by decide +kernel
  have b1818 : edgeBlock 9 191 7 0 := joinBlocks b1816 b1817
  have b1819 : edgeBlock 9 191 7 128 := by decide +kernel
  have b1820 : edgeBlock 9 191 8 0 := joinBlocks b1818 b1819
  have b1821 : passed 10 191 := fromEdges (by decide +kernel) b1820
  have b1822 : seedBlock 0 86 := seedFromChild b1821
  have b1823 : seedBlock 0 87 := by decide +kernel
  exact ⟨b1814, b1815, b1822, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp57 : seedBlock 7 0 ∧ seedBlock 3 128 := by
  have b1824 : seedBlock 1 86 := joinBlocks grp56.2.2.1 grp56.2.2.2
  have b1825 : seedBlock 2 84 := joinBlocks grp56.2.1 b1824
  have b1826 : seedBlock 3 80 := joinBlocks grp56.1 b1825
  have b1827 : seedBlock 1 88 := by decide +kernel
  have b1828 : seedBlock 1 90 := by decide +kernel
  have b1829 : seedBlock 2 88 := joinBlocks b1827 b1828
  have b1830 : seedBlock 2 92 := by decide +kernel
  have b1831 : seedBlock 3 88 := joinBlocks b1829 b1830
  have b1832 : seedBlock 4 80 := joinBlocks b1826 b1831
  have b1833 : seedBlock 5 64 := joinBlocks grp55.1 b1832
  have b1834 : seedBlock 3 96 := by decide +kernel
  have b1835 : seedBlock 0 104 := by decide +kernel
  have b1836 : seedBlock 0 105 := by decide +kernel
  have b1837 : seedBlock 1 104 := joinBlocks b1835 b1836
  have b1838 : seedBlock 1 106 := by decide +kernel
  have b1839 : seedBlock 2 104 := joinBlocks b1837 b1838
  have b1840 : seedBlock 1 108 := by decide +kernel
  have b1841 : seedBlock 0 110 := by decide +kernel
  have b1842 : seedBlock 0 111 := by decide +kernel
  have b1843 : seedBlock 1 110 := joinBlocks b1841 b1842
  have b1844 : seedBlock 2 108 := joinBlocks b1840 b1843
  have b1845 : seedBlock 3 104 := joinBlocks b1839 b1844
  have b1846 : seedBlock 4 96 := joinBlocks b1834 b1845
  have b1847 : seedBlock 3 112 := by decide +kernel
  have b1848 : seedBlock 3 120 := by decide +kernel
  have b1849 : seedBlock 4 112 := joinBlocks b1847 b1848
  have b1850 : seedBlock 5 96 := joinBlocks b1846 b1849
  have b1851 : seedBlock 6 64 := joinBlocks b1833 b1850
  have b1852 : seedBlock 7 0 := joinBlocks grp52.1 b1851
  have b1853 : seedBlock 2 128 := by decide +kernel
  have b1854 : seedBlock 2 132 := by decide +kernel
  have b1855 : seedBlock 3 128 := joinBlocks b1853 b1854
  exact ⟨b1852, b1855⟩

set_option maxHeartbeats 0 in
private theorem grp58 : seedBlock 6 128 ∧ seedBlock 4 192 ∧ seedBlock 3 208 := by
  have b1856 : seedBlock 3 136 := by decide +kernel
  have b1857 : seedBlock 4 128 := joinBlocks grp57.2 b1856
  have b1858 : seedBlock 1 144 := by decide +kernel
  have b1859 : seedBlock 1 146 := by decide +kernel
  have b1860 : seedBlock 2 144 := joinBlocks b1858 b1859
  have b1861 : seedBlock 2 148 := by decide +kernel
  have b1862 : seedBlock 3 144 := joinBlocks b1860 b1861
  have b1863 : seedBlock 3 152 := by decide +kernel
  have b1864 : seedBlock 4 144 := joinBlocks b1862 b1863
  have b1865 : seedBlock 5 128 := joinBlocks b1857 b1864
  have b1866 : seedBlock 2 160 := by decide +kernel
  have b1867 : seedBlock 1 164 := by decide +kernel
  have b1868 : seedBlock 1 166 := by decide +kernel
  have b1869 : seedBlock 2 164 := joinBlocks b1867 b1868
  have b1870 : seedBlock 3 160 := joinBlocks b1866 b1869
  have b1871 : seedBlock 3 168 := by decide +kernel
  have b1872 : seedBlock 4 160 := joinBlocks b1870 b1871
  have b1873 : seedBlock 2 176 := by decide +kernel
  have b1874 : seedBlock 1 180 := by decide +kernel
  have b1875 : seedBlock 1 182 := by decide +kernel
  have b1876 : seedBlock 2 180 := joinBlocks b1874 b1875
  have b1877 : seedBlock 3 176 := joinBlocks b1873 b1876
  have b1878 : seedBlock 2 184 := by decide +kernel
  have b1879 : seedBlock 2 188 := by decide +kernel
  have b1880 : seedBlock 3 184 := joinBlocks b1878 b1879
  have b1881 : seedBlock 4 176 := joinBlocks b1877 b1880
  have b1882 : seedBlock 5 160 := joinBlocks b1872 b1881
  have b1883 : seedBlock 6 128 := joinBlocks b1865 b1882
  have b1884 : seedBlock 3 192 := by decide +kernel
  have b1885 : seedBlock 3 200 := by decide +kernel
  have b1886 : seedBlock 4 192 := joinBlocks b1884 b1885
  have b1887 : seedBlock 3 208 := by decide +kernel
  exact ⟨b1883, b1886, b1887⟩

set_option maxHeartbeats 0 in
private theorem grp59 : seedBlock 8 0 ∧ seedBlock 7 256 ∧ seedBlock 4 384 ∧ seedBlock 4 400 := by
  have b1888 : seedBlock 3 216 := by decide +kernel
  have b1889 : seedBlock 4 208 := joinBlocks grp58.2.2 b1888
  have b1890 : seedBlock 5 192 := joinBlocks grp58.2.1 b1889
  have b1891 : seedBlock 4 224 := by decide +kernel
  have b1892 : seedBlock 3 240 := by decide +kernel
  have b1893 : seedBlock 3 248 := by decide +kernel
  have b1894 : seedBlock 4 240 := joinBlocks b1892 b1893
  have b1895 : seedBlock 5 224 := joinBlocks b1891 b1894
  have b1896 : seedBlock 6 192 := joinBlocks b1890 b1895
  have b1897 : seedBlock 7 128 := joinBlocks grp58.1 b1896
  have b1898 : seedBlock 8 0 := joinBlocks grp57.1 b1897
  have b1899 : seedBlock 4 256 := by decide +kernel
  have b1900 : seedBlock 3 272 := by decide +kernel
  have b1901 : seedBlock 3 280 := by decide +kernel
  have b1902 : seedBlock 4 272 := joinBlocks b1900 b1901
  have b1903 : seedBlock 5 256 := joinBlocks b1899 b1902
  have b1904 : seedBlock 3 288 := by decide +kernel
  have b1905 : seedBlock 3 296 := by decide +kernel
  have b1906 : seedBlock 4 288 := joinBlocks b1904 b1905
  have b1907 : seedBlock 4 304 := by decide +kernel
  have b1908 : seedBlock 5 288 := joinBlocks b1906 b1907
  have b1909 : seedBlock 6 256 := joinBlocks b1903 b1908
  have b1910 : seedBlock 4 320 := by decide +kernel
  have b1911 : seedBlock 4 336 := by decide +kernel
  have b1912 : seedBlock 5 320 := joinBlocks b1910 b1911
  have b1913 : seedBlock 4 352 := by decide +kernel
  have b1914 : seedBlock 4 368 := by decide +kernel
  have b1915 : seedBlock 5 352 := joinBlocks b1913 b1914
  have b1916 : seedBlock 6 320 := joinBlocks b1912 b1915
  have b1917 : seedBlock 7 256 := joinBlocks b1909 b1916
  have b1918 : seedBlock 4 384 := by decide +kernel
  have b1919 : seedBlock 4 400 := by decide +kernel
  exact ⟨b1898, b1917, b1918, b1919⟩

set_option maxHeartbeats 0 in
private theorem grp60 : seedBlock 10 0 ∧ seedBlock 7 1024 := by
  have b1920 : seedBlock 5 384 := joinBlocks grp59.2.2.1 grp59.2.2.2
  have b1921 : seedBlock 5 416 := by decide +kernel
  have b1922 : seedBlock 6 384 := joinBlocks b1920 b1921
  have b1923 : seedBlock 5 448 := by decide +kernel
  have b1924 : seedBlock 5 480 := by decide +kernel
  have b1925 : seedBlock 6 448 := joinBlocks b1923 b1924
  have b1926 : seedBlock 7 384 := joinBlocks b1922 b1925
  have b1927 : seedBlock 8 256 := joinBlocks grp59.2.1 b1926
  have b1928 : seedBlock 9 0 := joinBlocks grp59.1 b1927
  have b1929 : seedBlock 5 512 := by decide +kernel
  have b1930 : seedBlock 5 544 := by decide +kernel
  have b1931 : seedBlock 6 512 := joinBlocks b1929 b1930
  have b1932 : seedBlock 5 576 := by decide +kernel
  have b1933 : seedBlock 5 608 := by decide +kernel
  have b1934 : seedBlock 6 576 := joinBlocks b1932 b1933
  have b1935 : seedBlock 7 512 := joinBlocks b1931 b1934
  have b1936 : seedBlock 6 640 := by decide +kernel
  have b1937 : seedBlock 5 704 := by decide +kernel
  have b1938 : seedBlock 5 736 := by decide +kernel
  have b1939 : seedBlock 6 704 := joinBlocks b1937 b1938
  have b1940 : seedBlock 7 640 := joinBlocks b1936 b1939
  have b1941 : seedBlock 8 512 := joinBlocks b1935 b1940
  have b1942 : seedBlock 6 768 := by decide +kernel
  have b1943 : seedBlock 6 832 := by decide +kernel
  have b1944 : seedBlock 7 768 := joinBlocks b1942 b1943
  have b1945 : seedBlock 7 896 := by decide +kernel
  have b1946 : seedBlock 8 768 := joinBlocks b1944 b1945
  have b1947 : seedBlock 9 512 := joinBlocks b1941 b1946
  have b1948 : seedBlock 10 0 := joinBlocks b1928 b1947
  have b1949 : seedBlock 6 1024 := by decide +kernel
  have b1950 : seedBlock 6 1088 := by decide +kernel
  have b1951 : seedBlock 7 1024 := joinBlocks b1949 b1950
  exact ⟨b1948, b1951⟩

set_option maxHeartbeats 0 in
private theorem grp61 : seedBlock 12 0 ∧ seedBlock 11 4096 ∧ seedBlock 9 6144 ∧ seedBlock 9 6656 := by
  have b1952 : seedBlock 7 1152 := by decide +kernel
  have b1953 : seedBlock 8 1024 := joinBlocks grp60.2 b1952
  have b1954 : seedBlock 7 1280 := by decide +kernel
  have b1955 : seedBlock 7 1408 := by decide +kernel
  have b1956 : seedBlock 8 1280 := joinBlocks b1954 b1955
  have b1957 : seedBlock 9 1024 := joinBlocks b1953 b1956
  have b1958 : seedBlock 8 1536 := by decide +kernel
  have b1959 : seedBlock 8 1792 := by decide +kernel
  have b1960 : seedBlock 9 1536 := joinBlocks b1958 b1959
  have b1961 : seedBlock 10 1024 := joinBlocks b1957 b1960
  have b1962 : seedBlock 11 0 := joinBlocks grp60.1 b1961
  have b1963 : seedBlock 8 2048 := by decide +kernel
  have b1964 : seedBlock 8 2304 := by decide +kernel
  have b1965 : seedBlock 9 2048 := joinBlocks b1963 b1964
  have b1966 : seedBlock 8 2560 := by decide +kernel
  have b1967 : seedBlock 8 2816 := by decide +kernel
  have b1968 : seedBlock 9 2560 := joinBlocks b1966 b1967
  have b1969 : seedBlock 10 2048 := joinBlocks b1965 b1968
  have b1970 : seedBlock 9 3072 := by decide +kernel
  have b1971 : seedBlock 9 3584 := by decide +kernel
  have b1972 : seedBlock 10 3072 := joinBlocks b1970 b1971
  have b1973 : seedBlock 11 2048 := joinBlocks b1969 b1972
  have b1974 : seedBlock 12 0 := joinBlocks b1962 b1973
  have b1975 : seedBlock 9 4096 := by decide +kernel
  have b1976 : seedBlock 9 4608 := by decide +kernel
  have b1977 : seedBlock 10 4096 := joinBlocks b1975 b1976
  have b1978 : seedBlock 9 5120 := by decide +kernel
  have b1979 : seedBlock 9 5632 := by decide +kernel
  have b1980 : seedBlock 10 5120 := joinBlocks b1978 b1979
  have b1981 : seedBlock 11 4096 := joinBlocks b1977 b1980
  have b1982 : seedBlock 9 6144 := by decide +kernel
  have b1983 : seedBlock 9 6656 := by decide +kernel
  exact ⟨b1974, b1981, b1982, b1983⟩

set_option maxHeartbeats 0 in
private theorem grp62 : seedBlock 13 0 := by
  have b1984 : seedBlock 10 6144 := joinBlocks grp61.2.2.1 grp61.2.2.2
  have b1985 : seedBlock 10 7168 := by decide +kernel
  have b1986 : seedBlock 11 6144 := joinBlocks b1984 b1985
  have b1987 : seedBlock 12 4096 := joinBlocks grp61.2.1 b1986
  have b1988 : seedBlock 13 0 := joinBlocks grp61.1 b1987
  exact b1988

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 10) : passed 10 q :=
  seed_of_blocks grp62 q hp ho lo hi

end A235146Index11

namespace A235146Index11
open A235146Bridge A235146Chain OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 11861710717) : A235145 k ≤ 10 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 11861710716
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse leaf
    (fun n h => A235146WideReverse.reverse_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 34 ≤ 40))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index11Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 11} 11861710717 := by
  refine ⟨A235146RecordOrbits.N11861710717.preperiod, ?_⟩
  intro k hk
  change A235145 k = 11 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega

end A235146Index11
