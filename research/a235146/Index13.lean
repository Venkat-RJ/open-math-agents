import OMAStatements.S_oeis_a235146

/-! The least initial value of preperiod thirteen in OEIS A235145 is 875550578491.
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

namespace N875550578491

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

private theorem step0 : A235027 875550578491 = 948810767315 := by
  exact mapped875550578491

private theorem step1 : A235027 948810767315 = 1287592137025 := by
  change A235027 (5*189762153463) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped189762153463]

private theorem step2 : A235027 1287592137025 = 1013235276725 := by
  change A235027 (5*5*51503685481) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped51503685481]

private theorem step3 : A235027 1013235276725 = 1288011522875 := by
  change A235027 (5*5*7*5789915867) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped5789915867]

private theorem step4 : A235027 1288011522875 = 1239524820625 := by
  change A235027 (5*5*5*7*11*133819379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped133819379]

private theorem step5 : A235027 1239524820625 = 1288011580625 := by
  change A235027 (5*5*5*5*7*13*21793843) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped21793843]

private theorem step6 : A235027 1288011580625 = 1336638996875 := by
  change A235027 (5*5*5*5*7*7*11*3823411) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped3823411]

private theorem step7 : A235027 1336638996875 = 1486678221875 := by
  change A235027 (5*5*5*5*5*7*7*13*671467) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped671467]

private theorem step8 : A235027 1486678221875 = 3267501453125 := by
  change A235027 (5*5*5*5*5*7*7*11*11*80239) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped80239]

private theorem step9 : A235027 3267501453125 = 1959812421875 := by
  change A235027 (5*5*5*5*5*5*7*7*13*13*25253) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped25253]

private theorem step10 : A235027 1959812421875 = 4658709453125 := by
  change A235027 (5*5*5*5*5*5*5*7*7*11*11*4231) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped4231]

private theorem step11 : A235027 4658709453125 = 5153134765625 := by
  change A235027 (5*5*5*5*5*5*5*7*7*13*13*19*379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped19, mapped379]

private theorem step12 : A235027 5153134765625 = 6226923828125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*7*7*11*11*89) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped89]

private theorem step13 : A235027 6226923828125 = 5268935546875 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*7*7*7*11*13*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

private theorem step14 : A235027 5268935546875 = 6226923828125 := by
  change A235027 (5*5*5*5*5*5*5*5*5*5*7*7*7*11*11*13) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13]

theorem preperiod : A235145 875550578491 = 13 := by
  have h0 : A235027^[0] 875550578491 = 875550578491 := rfl
  have h1 : A235027^[1] 875550578491 = 948810767315 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 875550578491 = 1287592137025 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 875550578491 = 1013235276725 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 875550578491 = 1288011522875 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 875550578491 = 1239524820625 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 875550578491 = 1288011580625 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 875550578491 = 1336638996875 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 875550578491 = 1486678221875 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 875550578491 = 3267501453125 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 875550578491 = 1959812421875 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 875550578491 = 4658709453125 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 875550578491 = 5153134765625 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  have h13 : A235027^[13] 875550578491 = 6226923828125 := by
    rw [show 13 = 12+1 by rfl, iterate_succ_apply', h12, step12]
  have h14 : A235027^[14] 875550578491 = 5268935546875 := by
    rw [show 14 = 13+1 by rfl, iterate_succ_apply', h13, step13]
  have h15 : A235027^[15] 875550578491 = 6226923828125 := by
    rw [show 15 = 14+1 by rfl, iterate_succ_apply', h14, step14]
  apply A235146Orbit.exact_preperiod (d := 12)
  · exact h15.trans h13.symm
  · change A235027^[14] 875550578491 ≠ A235027^[12] 875550578491
    rw [h14, h12]
    decide

theorem transformed : A056539 875550578491 = 948810767315 := by decide

end N875550578491

end A235146RecordOrbits

namespace A235146Index13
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

/-- After removing r nonlinear prime-factor steps from a 40-bit input,
the next composite reversal has at most 40-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 875550578490 else (2^(42-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(40-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index13

namespace A235146Index13
open A235146WideReverse

def candidates : List ℕ := [
  108026090093, 113842909343, 140934666253, 178973530811, 210566453543,
  212798546581, 237535678771, 276006503527, 279819208007, 288078613831,
  300800876549, 302457307391, 307127830391, 313333821637, 315148657643,
  337760621791, 340013698399, 343660717007, 343690235453, 350947827473,
  357040580681, 358264676303, 361505599093, 364009721071, 377966726237,
  378833552011, 382420594399, 398514518947, 400338069827, 400397932127,
  404459411767, 434195833459, 442080683333, 442114488197, 453088260437,
  454457845747, 457664000503, 460424455247, 486012579643, 499148457007,
  499211628413, 516214910339, 519301845143, 519821955437, 522333934361,
  530748195521, 536083811129, 544248580853, 551521517311, 553044867547,
  557658418897, 561746564507, 566567719439, 570474866957, 579875912279,
  585803329717, 587007561817, 588013843117, 593402722013, 599633274623,
  600529037327, 601601015959, 601872436733, 604232726413, 606916996951,
  607910841583, 610384304899, 611508271861, 613063509403, 613596739787,
  615352489039, 617511766943, 617811371071, 622854656887, 624926407093,
  627428610131, 629252256163, 631829264743, 636322601107, 641325450331,
  642902744923, 643919990221, 647568158927, 648031774457, 648402354011,
  649430785519, 650148083339, 651410760463, 652123848577, 659421622493,
  671556075779, 673851592261, 692136788647, 703050482747, 705896632127,
  707740594661, 714500396791, 722279444687, 722456493599, 722525240347,
  727718593733, 728430048503, 728753733647, 740062839049, 743706283387,
  749855364871, 751332769727, 756094590767, 756540073483, 779552526211,
  781732560751, 782634262093, 783056508701, 786242162239, 792874056067,
  795204825607, 796341989071, 796517333519, 804090988879, 805419504271,
  806359805299, 812492655067, 813200710561, 814119561529, 814290032461,
  815325907741, 820110294067, 820668068833, 824472147619, 828935353973,
  834752722873, 837303917039, 838778614309, 839515280029, 839578675781,
  839849354251, 841936011079, 842033500169, 845067815363, 846969981197,
  847989919493, 850447197203, 851944088683, 853735573963, 854415235507,
  857401840489, 860158830247, 864675858733, 870494324417, 870988351561,
  872191835677, 872687238751, 874087154771, 874262264039]

def leaf (p : ℕ) : Bool := candidates.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 12 || !possible p || scan A235146WideReverse.reverse leaf 12 p

end A235146Index13

namespace A235146Index13
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(40-2*r)-1)/q - 3)/2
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

theorem seedFromChild {i : ℕ} (child : passed 12 (2*i+19)) : seedBlock 0 i := by
  change scan reverse leaf 12 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(40-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 15 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 12) : passed 12 q := by
  have small : q ≤ 52428 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 15) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Index13

namespace A235146Index13
open A235146Enumeration (of_allBefore)

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 12) :
    cap r < 2^(40-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 12) :
    cap (r+1) = (2^(40-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^40, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 12 →
      scan rev leaf 12 q = true)
    {p : ℕ} (chain : UpChain 12 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 12) (hpbound : p ≤ cap (12-d)) :
      scan rev leaf (12-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 12-(d+1)
      have hrlt : r < 12 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(40-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(40-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 12-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(40-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(40-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index13

/-!
The terminal reverse-search frontier contains 154 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 12`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index13Leaves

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

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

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

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p331 : Nat.Prime 331 := by norm_num

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p359 : Nat.Prime 359 := by norm_num

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p431 : Nat.Prime 431 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p457 : Nat.Prime 457 := by norm_num

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p467 : Nat.Prime 467 := by norm_num

private theorem p479 : Nat.Prime 479 := by norm_num

private theorem p487 : Nat.Prime 487 := by norm_num

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p503 : Nat.Prime 503 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p641 : Nat.Prime 641 := by norm_num

private theorem p653 : Nat.Prime 653 := by norm_num

private theorem p691 : Nat.Prime 691 := by norm_num

private theorem p701 : Nat.Prime 701 := by norm_num

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p719 : Nat.Prime 719 := by norm_num

private theorem p757 : Nat.Prime 757 := by norm_num

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p829 : Nat.Prime 829 := by norm_num

private theorem p911 : Nat.Prime 911 := by norm_num

private theorem p953 : Nat.Prime 953 := by norm_num

private theorem p967 : Nat.Prime 967 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1109 : Nat.Prime 1109 := by norm_num

private theorem p1123 : Nat.Prime 1123 := by norm_num

private theorem p1181 : Nat.Prime 1181 := by norm_num

private theorem p1193 : Nat.Prime 1193 := by norm_num

private theorem p1217 : Nat.Prime 1217 := by norm_num

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p1279 : Nat.Prime 1279 := by norm_num

private theorem p1301 : Nat.Prime 1301 := by norm_num

private theorem p1361 : Nat.Prime 1361 := by norm_num

private theorem p1409 : Nat.Prime 1409 := by norm_num

private theorem p1429 : Nat.Prime 1429 := by norm_num

private theorem p1481 : Nat.Prime 1481 := by norm_num

private theorem p1531 : Nat.Prime 1531 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1607 : Nat.Prime 1607 := by norm_num

private theorem p1627 : Nat.Prime 1627 := by norm_num

private theorem p1637 : Nat.Prime 1637 := by norm_num

private theorem p1741 : Nat.Prime 1741 := by norm_num

private theorem p1747 : Nat.Prime 1747 := by norm_num

private theorem p1789 : Nat.Prime 1789 := by norm_num

private theorem p1811 : Nat.Prime 1811 := by norm_num

private theorem p1823 : Nat.Prime 1823 := by norm_num

private theorem p1901 : Nat.Prime 1901 := by norm_num

private theorem p1987 : Nat.Prime 1987 := by norm_num

private theorem p2083 : Nat.Prime 2083 := by norm_num

private theorem p2269 : Nat.Prime 2269 := by norm_num

private theorem p2281 : Nat.Prime 2281 := by norm_num

private theorem p2351 : Nat.Prime 2351 := by norm_num

private theorem p2357 : Nat.Prime 2357 := by norm_num

private theorem p2383 : Nat.Prime 2383 := by norm_num

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p2621 : Nat.Prime 2621 := by norm_num

private theorem p2647 : Nat.Prime 2647 := by norm_num

private theorem p3137 : Nat.Prime 3137 := by norm_num

private theorem p3259 : Nat.Prime 3259 := by norm_num

private theorem p3301 : Nat.Prime 3301 := by norm_num

private theorem p3329 : Nat.Prime 3329 := by norm_num

private theorem p3539 : Nat.Prime 3539 := by norm_num

private theorem p3677 : Nat.Prime 3677 := by norm_num

private theorem p3881 : Nat.Prime 3881 := by norm_num

private theorem p4073 : Nat.Prime 4073 := by norm_num

private theorem p4139 : Nat.Prime 4139 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4493 : Nat.Prime 4493 := by norm_num

private theorem p4657 : Nat.Prime 4657 := by norm_num

private theorem p4813 : Nat.Prime 4813 := by norm_num

private theorem p4903 : Nat.Prime 4903 := by norm_num

private theorem p4943 : Nat.Prime 4943 := by norm_num

private theorem p4973 : Nat.Prime 4973 := by norm_num

private theorem p5119 : Nat.Prime 5119 := by norm_num

private theorem p5381 : Nat.Prime 5381 := by norm_num

private theorem p5419 : Nat.Prime 5419 := by norm_num

private theorem p5737 : Nat.Prime 5737 := by norm_num

private theorem p5783 : Nat.Prime 5783 := by norm_num

private theorem p5849 : Nat.Prime 5849 := by norm_num

private theorem p6011 : Nat.Prime 6011 := by norm_num

private theorem p6073 : Nat.Prime 6073 := by norm_num

private theorem p6133 : Nat.Prime 6133 := by norm_num

private theorem p6421 : Nat.Prime 6421 := by norm_num

private theorem p6551 : Nat.Prime 6551 := by norm_num

private theorem p7019 : Nat.Prime 7019 := by norm_num

private theorem p7321 : Nat.Prime 7321 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p8863 : Nat.Prime 8863 := by norm_num

private theorem p9011 : Nat.Prime 9011 := by norm_num

private theorem p9941 : Nat.Prime 9941 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p5051 : Nat.Prime 5051 := by norm_num

private theorem p10103 : Nat.Prime 10103 :=
  lucas 10103 5 [2, 5051] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5051 primeNil))

private theorem p10487 : Nat.Prime 10487 :=
  lucas 10487 5 [2, 7, 7, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p107 primeNil))))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p11779 : Nat.Prime 11779 :=
  lucas 11779 2 [2, 3, 13, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p151 primeNil))))

private theorem p14401 : Nat.Prime 14401 :=
  lucas 14401 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 primeNil))))))))))

private theorem p14843 : Nat.Prime 14843 :=
  lucas 14843 2 [2, 41, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p41 (primeCons p181 primeNil)))

private theorem p15289 : Nat.Prime 15289 :=
  lucas 15289 11 [2, 2, 2, 3, 7, 7, 13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p13 primeNil)))))))

private theorem p15889 : Nat.Prime 15889 :=
  lucas 15889 21 [2, 2, 2, 2, 3, 331] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p331 primeNil))))))

private theorem p15937 : Nat.Prime 15937 :=
  lucas 15937 7 [2, 2, 2, 2, 2, 2, 3, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p83 primeNil))))))))

private theorem p2069 : Nat.Prime 2069 := by norm_num

private theorem p16553 : Nat.Prime 16553 :=
  lucas 16553 3 [2, 2, 2, 2069] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2069 primeNil))))

private theorem p2767 : Nat.Prime 2767 := by norm_num

private theorem p16603 : Nat.Prime 16603 :=
  lucas 16603 2 [2, 3, 2767] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2767 primeNil)))

private theorem p619 : Nat.Prime 619 := by norm_num

private theorem p17333 : Nat.Prime 17333 :=
  lucas 17333 2 [2, 2, 7, 619] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p619 primeNil))))

private theorem p17431 : Nat.Prime 17431 :=
  lucas 17431 3 [2, 3, 5, 7, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p83 primeNil)))))

private theorem p17477 : Nat.Prime 17477 :=
  lucas 17477 2 [2, 2, 17, 257] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p257 primeNil))))

private theorem p17911 : Nat.Prime 17911 :=
  lucas 17911 3 [2, 3, 3, 5, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p199 primeNil)))))

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 :=
  lucas 17989 2 [2, 2, 3, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1499 primeNil))))

private theorem p18251 : Nat.Prime 18251 :=
  lucas 18251 2 [2, 5, 5, 5, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p73 primeNil)))))

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p18329 : Nat.Prime 18329 :=
  lucas 18329 3 [2, 2, 2, 29, 79] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p29 (primeCons p79 primeNil)))))

private theorem p19073 : Nat.Prime 19073 :=
  lucas 19073 3 [2, 2, 2, 2, 2, 2, 2, 149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p149 primeNil))))))))

private theorem p1231 : Nat.Prime 1231 := by norm_num

private theorem p19697 : Nat.Prime 19697 :=
  lucas 19697 3 [2, 2, 2, 2, 1231] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1231 primeNil)))))

private theorem p20149 : Nat.Prime 20149 :=
  lucas 20149 2 [2, 2, 3, 23, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p23 (primeCons p73 primeNil)))))

private theorem p1297 : Nat.Prime 1297 := by norm_num

private theorem p20753 : Nat.Prime 20753 :=
  lucas 20753 3 [2, 2, 2, 2, 1297] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1297 primeNil)))))

private theorem p21493 : Nat.Prime 21493 :=
  lucas 21493 2 [2, 2, 3, 3, 3, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p199 primeNil))))))

private theorem p3593 : Nat.Prime 3593 := by norm_num

private theorem p21559 : Nat.Prime 21559 :=
  lucas 21559 15 [2, 3, 3593] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3593 primeNil)))

private theorem p22111 : Nat.Prime 22111 :=
  lucas 22111 6 [2, 3, 5, 11, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p67 primeNil)))))

private theorem p22501 : Nat.Prime 22501 :=
  lucas 22501 2 [2, 2, 3, 3, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p5 primeNil))))))))

private theorem p22777 : Nat.Prime 22777 :=
  lucas 22777 7 [2, 2, 2, 3, 13, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p73 primeNil))))))

private theorem p22807 : Nat.Prime 22807 :=
  lucas 22807 3 [2, 3, 3, 7, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p181 primeNil)))))

private theorem p23827 : Nat.Prime 23827 :=
  lucas 23827 2 [2, 3, 11, 19, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p19 (primeCons p19 primeNil)))))

private theorem p24611 : Nat.Prime 24611 :=
  lucas 24611 13 [2, 5, 23, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p23 (primeCons p107 primeNil))))

private theorem p2141 : Nat.Prime 2141 := by norm_num

private theorem p25693 : Nat.Prime 25693 :=
  lucas 25693 2 [2, 2, 3, 2141] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p2141 primeNil))))

private theorem p26993 : Nat.Prime 26993 :=
  lucas 26993 3 [2, 2, 2, 2, 7, 241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p241 primeNil))))))

private theorem p27691 : Nat.Prime 27691 :=
  lucas 27691 3 [2, 3, 5, 13, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p13 (primeCons p71 primeNil)))))

private theorem p30431 : Nat.Prime 30431 :=
  lucas 30431 11 [2, 5, 17, 179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p17 (primeCons p179 primeNil))))

private theorem p1609 : Nat.Prime 1609 := by norm_num

private theorem p16091 : Nat.Prime 16091 :=
  lucas 16091 6 [2, 5, 1609] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1609 primeNil)))

private theorem p32183 : Nat.Prime 32183 :=
  lucas 32183 5 [2, 16091] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p16091 primeNil))

private theorem p601 : Nat.Prime 601 := by norm_num

private theorem p36061 : Nat.Prime 36061 :=
  lucas 36061 2 [2, 2, 3, 5, 601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p601 primeNil)))))

private theorem p36497 : Nat.Prime 36497 :=
  lucas 36497 3 [2, 2, 2, 2, 2281] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2281 primeNil)))))

private theorem p36697 : Nat.Prime 36697 :=
  lucas 36697 5 [2, 2, 2, 3, 11, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p139 primeNil))))))

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p38447 : Nat.Prime 38447 :=
  lucas 38447 5 [2, 47, 409] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p47 (primeCons p409 primeNil)))

private theorem p39161 : Nat.Prime 39161 :=
  lucas 39161 3 [2, 2, 2, 5, 11, 89] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p11 (primeCons p89 primeNil))))))

private theorem p1571 : Nat.Prime 1571 := by norm_num

private theorem p40847 : Nat.Prime 40847 :=
  lucas 40847 5 [2, 13, 1571] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p1571 primeNil)))

private theorem p3533 : Nat.Prime 3533 := by norm_num

private theorem p42397 : Nat.Prime 42397 :=
  lucas 42397 2 [2, 2, 3, 3533] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3533 primeNil))))

private theorem p42937 : Nat.Prime 42937 :=
  lucas 42937 5 [2, 2, 2, 3, 1789] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1789 primeNil)))))

private theorem p47653 : Nat.Prime 47653 :=
  lucas 47653 13 [2, 2, 3, 11, 19, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p19 (primeCons p19 primeNil))))))

private theorem p49559 : Nat.Prime 49559 :=
  lucas 49559 11 [2, 71, 349] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p71 (primeCons p349 primeNil)))

private theorem p2971 : Nat.Prime 2971 := by norm_num

private theorem p53479 : Nat.Prime 53479 :=
  lucas 53479 3 [2, 3, 3, 2971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p2971 primeNil))))

private theorem p58057 : Nat.Prime 58057 :=
  lucas 58057 7 [2, 2, 2, 3, 41, 59] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p59 primeNil))))))

private theorem p59779 : Nat.Prime 59779 :=
  lucas 59779 10 [2, 3, 3, 3, 3, 3, 3, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p41 primeNil))))))))

private theorem p727 : Nat.Prime 727 := by norm_num

private theorem p78517 : Nat.Prime 78517 :=
  lucas 78517 2 [2, 2, 3, 3, 3, 727] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p727 primeNil))))))

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p79349 : Nat.Prime 79349 :=
  lucas 79349 2 [2, 2, 83, 239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p83 (primeCons p239 primeNil))))

private theorem p80317 : Nat.Prime 80317 :=
  lucas 80317 2 [2, 2, 3, 3, 23, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p97 primeNil))))))

private theorem p81973 : Nat.Prime 81973 :=
  lucas 81973 2 [2, 2, 3, 3, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p23 primeNil))))))))

private theorem p86171 : Nat.Prime 86171 :=
  lucas 86171 7 [2, 5, 7, 1231] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p1231 primeNil))))

private theorem p88069 : Nat.Prime 88069 :=
  lucas 88069 2 [2, 2, 3, 41, 179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p179 primeNil)))))

private theorem p3697 : Nat.Prime 3697 := by norm_num

private theorem p88729 : Nat.Prime 88729 :=
  lucas 88729 17 [2, 2, 2, 3, 3697] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3697 primeNil)))))

private theorem p92269 : Nat.Prime 92269 :=
  lucas 92269 10 [2, 2, 3, 3, 11, 233] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p233 primeNil))))))

private theorem p92413 : Nat.Prime 92413 :=
  lucas 92413 2 [2, 2, 3, 3, 17, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p17 (primeCons p151 primeNil))))))

private theorem p93229 : Nat.Prime 93229 :=
  lucas 93229 6 [2, 2, 3, 17, 457] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p457 primeNil)))))

private theorem p809 : Nat.Prime 809 := by norm_num

private theorem p97081 : Nat.Prime 97081 :=
  lucas 97081 7 [2, 2, 2, 3, 5, 809] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p809 primeNil))))))

private theorem p98389 : Nat.Prime 98389 :=
  lucas 98389 2 [2, 2, 3, 3, 3, 911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p911 primeNil))))))

private theorem p3089 : Nat.Prime 3089 := by norm_num

private theorem p98849 : Nat.Prime 98849 :=
  lucas 98849 3 [2, 2, 2, 2, 2, 3089] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3089 primeNil))))))

private theorem p5171 : Nat.Prime 5171 := by norm_num

private theorem p103421 : Nat.Prime 103421 :=
  lucas 103421 10 [2, 2, 5, 5171] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5171 primeNil))))

private theorem p19183 : Nat.Prime 19183 :=
  lucas 19183 3 [2, 3, 23, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p23 (primeCons p139 primeNil))))

private theorem p115099 : Nat.Prime 115099 :=
  lucas 115099 3 [2, 3, 19183] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p19183 primeNil)))

private theorem p122011 : Nat.Prime 122011 :=
  lucas 122011 2 [2, 3, 5, 7, 7, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p83 primeNil))))))

private theorem p9479 : Nat.Prime 9479 := by norm_num

private theorem p132707 : Nat.Prime 132707 :=
  lucas 132707 2 [2, 7, 9479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p9479 primeNil)))

private theorem p136399 : Nat.Prime 136399 :=
  lucas 136399 7 [2, 3, 127, 179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p127 (primeCons p179 primeNil))))

private theorem p18911 : Nat.Prime 18911 :=
  lucas 18911 14 [2, 5, 31, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p61 primeNil))))

private theorem p151289 : Nat.Prime 151289 :=
  lucas 151289 3 [2, 2, 2, 18911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p18911 primeNil))))

private theorem p154877 : Nat.Prime 154877 :=
  lucas 154877 2 [2, 2, 31, 1249] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p1249 primeNil))))

private theorem p739 : Nat.Prime 739 := by norm_num

private theorem p155191 : Nat.Prime 155191 :=
  lucas 155191 6 [2, 3, 5, 7, 739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p739 primeNil)))))

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p161047 : Nat.Prime 161047 :=
  lucas 161047 5 [2, 3, 3, 23, 389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p389 primeNil)))))

private theorem p883 : Nat.Prime 883 := by norm_num

private theorem p164239 : Nat.Prime 164239 :=
  lucas 164239 3 [2, 3, 31, 883] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p883 primeNil))))

private theorem p165551 : Nat.Prime 165551 :=
  lucas 165551 7 [2, 5, 5, 7, 11, 43] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p11 (primeCons p43 primeNil))))))

private theorem p14653 : Nat.Prime 14653 :=
  lucas 14653 2 [2, 2, 3, 3, 11, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p37 primeNil))))))

private theorem p175837 : Nat.Prime 175837 :=
  lucas 175837 2 [2, 2, 3, 14653] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p14653 primeNil))))

private theorem p17659 : Nat.Prime 17659 :=
  lucas 17659 3 [2, 3, 3, 3, 3, 109] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p109 primeNil))))))

private theorem p176591 : Nat.Prime 176591 :=
  lucas 176591 17 [2, 5, 17659] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p17659 primeNil)))

private theorem p3229 : Nat.Prime 3229 := by norm_num

private theorem p193741 : Nat.Prime 193741 :=
  lucas 193741 2 [2, 2, 3, 5, 3229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p3229 primeNil)))))

private theorem p195817 : Nat.Prime 195817 :=
  lucas 195817 5 [2, 2, 2, 3, 41, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p199 primeNil))))))

private theorem p2473 : Nat.Prime 2473 := by norm_num

private theorem p247301 : Nat.Prime 247301 :=
  lucas 247301 2 [2, 2, 5, 5, 2473] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p2473 primeNil)))))

private theorem p2969 : Nat.Prime 2969 := by norm_num

private theorem p249397 : Nat.Prime 249397 :=
  lucas 249397 2 [2, 2, 3, 7, 2969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p2969 primeNil)))))

private theorem p2087 : Nat.Prime 2087 := by norm_num

private theorem p292181 : Nat.Prime 292181 :=
  lucas 292181 2 [2, 2, 5, 7, 2087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p2087 primeNil)))))

private theorem p293863 : Nat.Prime 293863 :=
  lucas 293863 3 [2, 3, 17, 43, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p43 (primeCons p67 primeNil)))))

private theorem p30241 : Nat.Prime 30241 :=
  lucas 30241 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p7 primeNil))))))))))

private theorem p302411 : Nat.Prime 302411 :=
  lucas 302411 6 [2, 5, 30241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p30241 primeNil)))

private theorem p1129 : Nat.Prime 1129 := by norm_num

private theorem p304831 : Nat.Prime 304831 :=
  lucas 304831 3 [2, 3, 3, 3, 5, 1129] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p1129 primeNil))))))

private theorem p323233 : Nat.Prime 323233 :=
  lucas 323233 5 [2, 2, 2, 2, 2, 3, 7, 13, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p13 (primeCons p37 primeNil)))))))))

private theorem p326737 : Nat.Prime 326737 :=
  lucas 326737 5 [2, 2, 2, 2, 3, 3, 2269] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p2269 primeNil)))))))

private theorem p3209 : Nat.Prime 3209 := by norm_num

private theorem p333737 : Nat.Prime 333737 :=
  lucas 333737 3 [2, 2, 2, 13, 3209] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p3209 primeNil)))))

private theorem p3121 : Nat.Prime 3121 := by norm_num

private theorem p349553 : Nat.Prime 349553 :=
  lucas 349553 3 [2, 2, 2, 2, 7, 3121] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p3121 primeNil))))))

private theorem p541 : Nat.Prime 541 := by norm_num

private theorem p373291 : Nat.Prime 373291 :=
  lucas 373291 2 [2, 3, 5, 23, 541] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p23 (primeCons p541 primeNil)))))

private theorem p23971 : Nat.Prime 23971 :=
  lucas 23971 10 [2, 3, 5, 17, 47] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p17 (primeCons p47 primeNil)))))

private theorem p431479 : Nat.Prime 431479 :=
  lucas 431479 3 [2, 3, 3, 23971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23971 primeNil))))

private theorem p9413 : Nat.Prime 9413 := by norm_num

private theorem p470651 : Nat.Prime 470651 :=
  lucas 470651 6 [2, 5, 5, 9413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p9413 primeNil))))

private theorem p1697 : Nat.Prime 1697 := by norm_num

private theorem p13577 : Nat.Prime 13577 :=
  lucas 13577 3 [2, 2, 2, 1697] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1697 primeNil))))

private theorem p81463 : Nat.Prime 81463 :=
  lucas 81463 5 [2, 3, 13577] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13577 primeNil)))

private theorem p488779 : Nat.Prime 488779 :=
  lucas 488779 2 [2, 3, 81463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p81463 primeNil)))

private theorem p518953 : Nat.Prime 518953 :=
  lucas 518953 5 [2, 2, 2, 3, 7, 3089] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p3089 primeNil))))))

private theorem p3643 : Nat.Prime 3643 := by norm_num

private theorem p87433 : Nat.Prime 87433 :=
  lucas 87433 5 [2, 2, 2, 3, 3643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3643 primeNil)))))

private theorem p524599 : Nat.Prime 524599 :=
  lucas 524599 3 [2, 3, 87433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p87433 primeNil)))

private theorem p525101 : Nat.Prime 525101 :=
  lucas 525101 2 [2, 2, 5, 5, 59, 89] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p59 (primeCons p89 primeNil))))))

private theorem p531173 : Nat.Prime 531173 :=
  lucas 531173 2 [2, 2, 37, 37, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p37 (primeCons p37 (primeCons p97 primeNil)))))

private theorem p941 : Nat.Prime 941 := by norm_num

private theorem p575893 : Nat.Prime 575893 :=
  lucas 575893 5 [2, 2, 3, 3, 17, 941] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p17 (primeCons p941 primeNil))))))

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p617 : Nat.Prime 617 := by norm_num

private theorem p663893 : Nat.Prime 663893 :=
  lucas 663893 2 [2, 2, 269, 617] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p269 (primeCons p617 primeNil))))

private theorem p685393 : Nat.Prime 685393 :=
  lucas 685393 13 [2, 2, 2, 2, 3, 109, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p109 (primeCons p131 primeNil)))))))

private theorem p1733 : Nat.Prime 1733 := by norm_num

private theorem p686269 : Nat.Prime 686269 :=
  lucas 686269 6 [2, 2, 3, 3, 11, 1733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p1733 primeNil))))))

private theorem p698437 : Nat.Prime 698437 :=
  lucas 698437 2 [2, 2, 3, 3, 3, 29, 223] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p223 primeNil)))))))

private theorem p9277 : Nat.Prime 9277 := by norm_num

private theorem p705053 : Nat.Prime 705053 :=
  lucas 705053 2 [2, 2, 19, 9277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p9277 primeNil))))

private theorem p6247 : Nat.Prime 6247 := by norm_num

private theorem p774629 : Nat.Prime 774629 :=
  lucas 774629 2 [2, 2, 31, 6247] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p6247 primeNil))))

private theorem p859051 : Nat.Prime 859051 :=
  lucas 859051 2 [2, 3, 3, 5, 5, 23, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p23 (primeCons p83 primeNil)))))))

private theorem p367 : Nat.Prime 367 := by norm_num

private theorem p938053 : Nat.Prime 938053 :=
  lucas 938053 2 [2, 2, 3, 3, 71, 367] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p71 (primeCons p367 primeNil))))))

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p1063201 : Nat.Prime 1063201 :=
  lucas 1063201 7 [2, 2, 2, 2, 2, 3, 5, 5, 443] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p443 primeNil)))))))))

private theorem p419 : Nat.Prime 419 := by norm_num

private theorem p1065937 : Nat.Prime 1065937 :=
  lucas 1065937 7 [2, 2, 2, 2, 3, 53, 419] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p53 (primeCons p419 primeNil)))))))

private theorem p3491 : Nat.Prime 3491 := by norm_num

private theorem p1068247 : Nat.Prime 1068247 :=
  lucas 1068247 3 [2, 3, 3, 17, 3491] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p17 (primeCons p3491 primeNil)))))

private theorem p3391 : Nat.Prime 3391 := by norm_num

private theorem p1152941 : Nat.Prime 1152941 :=
  lucas 1152941 2 [2, 2, 5, 17, 3391] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p17 (primeCons p3391 primeNil)))))

private theorem p2221 : Nat.Prime 2221 := by norm_num

private theorem p1181573 : Nat.Prime 1181573 :=
  lucas 1181573 2 [2, 2, 7, 19, 2221] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p19 (primeCons p2221 primeNil)))))

private theorem p1301057 : Nat.Prime 1301057 :=
  lucas 1301057 3 [2, 2, 2, 2, 2, 2, 29, 701] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p29 (primeCons p701 primeNil))))))))

private theorem p7207 : Nat.Prime 7207 := by norm_num

private theorem p1326089 : Nat.Prime 1326089 :=
  lucas 1326089 3 [2, 2, 2, 23, 7207] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p7207 primeNil)))))

private theorem p8599 : Nat.Prime 8599 := by norm_num

private theorem p1444633 : Nat.Prime 1444633 :=
  lucas 1444633 5 [2, 2, 2, 3, 7, 8599] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p8599 primeNil))))))

private theorem p42071 : Nat.Prime 42071 :=
  lucas 42071 7 [2, 5, 7, 601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p601 primeNil))))

private theorem p1598699 : Nat.Prime 1598699 :=
  lucas 1598699 2 [2, 19, 42071] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p42071 primeNil)))

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p27539 : Nat.Prime 27539 :=
  lucas 27539 2 [2, 7, 7, 281] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p281 primeNil))))

private theorem p881249 : Nat.Prime 881249 :=
  lucas 881249 3 [2, 2, 2, 2, 2, 27539] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p27539 primeNil))))))

private theorem p1762499 : Nat.Prime 1762499 :=
  lucas 1762499 2 [2, 881249] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p881249 primeNil))

private theorem p15241 : Nat.Prime 15241 :=
  lucas 15241 11 [2, 2, 2, 3, 5, 127] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p127 primeNil))))))

private theorem p883979 : Nat.Prime 883979 :=
  lucas 883979 2 [2, 29, 15241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p29 (primeCons p15241 primeNil)))

private theorem p1767959 : Nat.Prime 1767959 :=
  lucas 1767959 7 [2, 883979] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p883979 primeNil))

private theorem p1061 : Nat.Prime 1061 := by norm_num

private theorem p893363 : Nat.Prime 893363 :=
  lucas 893363 2 [2, 421, 1061] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p421 (primeCons p1061 primeNil)))

private theorem p1786727 : Nat.Prime 1786727 :=
  lucas 1786727 5 [2, 893363] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p893363 primeNil))

private theorem p6841 : Nat.Prime 6841 := by norm_num

private theorem p1915481 : Nat.Prime 1915481 :=
  lucas 1915481 3 [2, 2, 2, 5, 7, 6841] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p6841 primeNil))))))

private theorem p4673 : Nat.Prime 4673 := by norm_num

private theorem p1915931 : Nat.Prime 1915931 :=
  lucas 1915931 2 [2, 5, 41, 4673] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p41 (primeCons p4673 primeNil))))

private theorem p1926721 : Nat.Prime 1926721 :=
  lucas 1926721 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 223] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p223 primeNil)))))))))))

private theorem p74297 : Nat.Prime 74297 :=
  lucas 74297 3 [2, 2, 2, 37, 251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p37 (primeCons p251 primeNil)))))

private theorem p1931723 : Nat.Prime 1931723 :=
  lucas 1931723 2 [2, 13, 74297] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p74297 primeNil)))

private theorem p7867 : Nat.Prime 7867 := by norm_num

private theorem p2249963 : Nat.Prime 2249963 :=
  lucas 2249963 2 [2, 11, 13, 7867] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p13 (primeCons p7867 primeNil))))

private theorem p2460877 : Nat.Prime 2460877 :=
  lucas 2460877 2 [2, 2, 3, 11, 103, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p103 (primeCons p181 primeNil))))))

private theorem p5021 : Nat.Prime 5021 := by norm_num

private theorem p2470333 : Nat.Prime 2470333 :=
  lucas 2470333 2 [2, 2, 3, 41, 5021] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p5021 primeNil)))))

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p708823 : Nat.Prime 708823 :=
  lucas 708823 5 [2, 3, 3, 53, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p53 (primeCons p743 primeNil)))))

private theorem p2835293 : Nat.Prime 2835293 :=
  lucas 2835293 2 [2, 2, 708823] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p708823 primeNil)))

private theorem p2907623 : Nat.Prime 2907623 :=
  lucas 2907623 5 [2, 1181, 1231] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p1181 (primeCons p1231 primeNil)))

private theorem p21727 : Nat.Prime 21727 :=
  lucas 21727 3 [2, 3, 3, 17, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p17 (primeCons p71 primeNil)))))

private theorem p3780499 : Nat.Prime 3780499 :=
  lucas 3780499 2 [2, 3, 29, 21727] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p29 (primeCons p21727 primeNil))))

private theorem p5273 : Nat.Prime 5273 := by norm_num

private theorem p63277 : Nat.Prime 63277 :=
  lucas 63277 2 [2, 2, 3, 5273] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5273 primeNil))))

private theorem p3796621 : Nat.Prime 3796621 :=
  lucas 3796621 6 [2, 2, 3, 5, 63277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p63277 primeNil)))))

private theorem p17317 : Nat.Prime 17317 :=
  lucas 17317 2 [2, 2, 3, 3, 13, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p37 primeNil))))))

private theorem p103903 : Nat.Prime 103903 :=
  lucas 103903 3 [2, 3, 17317] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p17317 primeNil)))

private theorem p4363927 : Nat.Prime 4363927 :=
  lucas 4363927 5 [2, 3, 7, 103903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p103903 primeNil))))

private theorem p2209313 : Nat.Prime 2209313 :=
  lucas 2209313 3 [2, 2, 2, 2, 2, 7, 7, 1409] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p1409 primeNil))))))))

private theorem p4418627 : Nat.Prime 4418627 :=
  lucas 4418627 2 [2, 2209313] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2209313 primeNil))

private theorem p5747701 : Nat.Prime 5747701 :=
  lucas 5747701 2 [2, 2, 3, 5, 5, 7, 7, 17, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p17 (primeCons p23 primeNil)))))))))

private theorem p6538771 : Nat.Prime 6538771 :=
  lucas 6538771 10 [2, 3, 3, 5, 7, 97, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p97 (primeCons p107 primeNil)))))))

private theorem p107713 : Nat.Prime 107713 :=
  lucas 107713 10 [2, 2, 2, 2, 2, 2, 3, 3, 11, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p17 primeNil))))))))))

private theorem p7755337 : Nat.Prime 7755337 :=
  lucas 7755337 10 [2, 2, 2, 3, 3, 107713] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p107713 primeNil))))))

private theorem p3767 : Nat.Prime 3767 := by norm_num

private theorem p7760021 : Nat.Prime 7760021 :=
  lucas 7760021 2 [2, 2, 5, 103, 3767] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p103 (primeCons p3767 primeNil)))))

private theorem p9112091 : Nat.Prime 9112091 :=
  lucas 9112091 2 [2, 5, 13, 29, 2417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p29 (primeCons p2417 primeNil)))))

private theorem p28393 : Nat.Prime 28393 :=
  lucas 28393 15 [2, 2, 2, 3, 7, 13, 13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p13 (primeCons p13 primeNil)))))))

private theorem p9994337 : Nat.Prime 9994337 :=
  lucas 9994337 5 [2, 2, 2, 2, 2, 11, 28393] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p28393 primeNil)))))))

private theorem p1229 : Nat.Prime 1229 := by norm_num

private theorem p22123 : Nat.Prime 22123 :=
  lucas 22123 2 [2, 3, 3, 1229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p1229 primeNil))))

private theorem p132739 : Nat.Prime 132739 :=
  lucas 132739 10 [2, 3, 22123] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p22123 primeNil)))

private theorem p11946511 : Nat.Prime 11946511 :=
  lucas 11946511 12 [2, 3, 3, 5, 132739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p132739 primeNil)))))

private theorem p4079 : Nat.Prime 4079 := by norm_num

private theorem p155003 : Nat.Prime 155003 :=
  lucas 155003 2 [2, 19, 4079] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p4079 primeNil)))

private theorem p14260277 : Nat.Prime 14260277 :=
  lucas 14260277 2 [2, 2, 23, 155003] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p155003 primeNil))))

private theorem p1453 : Nat.Prime 1453 := by norm_num

private theorem p14669489 : Nat.Prime 14669489 :=
  lucas 14669489 3 [2, 2, 2, 2, 631, 1453] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p631 (primeCons p1453 primeNil))))))

private theorem p2333 : Nat.Prime 2333 := by norm_num

private theorem p18155407 : Nat.Prime 18155407 :=
  lucas 18155407 5 [2, 3, 1297, 2333] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p1297 (primeCons p2333 primeNil))))

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p18252859 : Nat.Prime 18252859 :=
  lucas 18252859 2 [2, 3, 13, 241, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p241 (primeCons p971 primeNil)))))

private theorem p160603 : Nat.Prime 160603 :=
  lucas 160603 2 [2, 3, 13, 29, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p29 (primeCons p71 primeNil)))))

private theorem p19914773 : Nat.Prime 19914773 :=
  lucas 19914773 2 [2, 2, 31, 160603] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p160603 primeNil))))

private theorem p12241 : Nat.Prime 12241 :=
  lucas 12241 7 [2, 2, 2, 2, 3, 3, 5, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p17 primeNil))))))))

private theorem p19977313 : Nat.Prime 19977313 :=
  lucas 19977313 5 [2, 2, 2, 2, 2, 3, 17, 12241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p12241 primeNil))))))))

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p26017 : Nat.Prime 26017 :=
  lucas 26017 5 [2, 2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p271 primeNil)))))))

private theorem p24664117 : Nat.Prime 24664117 :=
  lucas 24664117 2 [2, 2, 3, 79, 26017] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p26017 primeNil)))))

private theorem p25034101 : Nat.Prime 25034101 :=
  lucas 25034101 10 [2, 2, 3, 5, 5, 7, 7, 13, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p13 (primeCons p131 primeNil)))))))))

private theorem p6761 : Nat.Prime 6761 := by norm_num

private theorem p13523 : Nat.Prime 13523 :=
  lucas 13523 2 [2, 6761] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p6761 primeNil))

private theorem p25504379 : Nat.Prime 25504379 :=
  lucas 25504379 2 [2, 23, 41, 13523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p23 (primeCons p41 (primeCons p13523 primeNil))))

private theorem p15733 : Nat.Prime 15733 :=
  lucas 15733 6 [2, 2, 3, 3, 19, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p19 (primeCons p23 primeNil))))))

private theorem p377593 : Nat.Prime 377593 :=
  lucas 377593 10 [2, 2, 2, 3, 15733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p15733 primeNil)))))

private theorem p4531117 : Nat.Prime 4531117 :=
  lucas 4531117 2 [2, 2, 3, 377593] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p377593 primeNil))))

private theorem p27186703 : Nat.Prime 27186703 :=
  lucas 27186703 6 [2, 3, 4531117] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p4531117 primeNil)))

private theorem p997 : Nat.Prime 997 := by norm_num

private theorem p28522177 : Nat.Prime 28522177 :=
  lucas 28522177 11 [2, 2, 2, 2, 2, 2, 3, 149, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p149 (primeCons p997 primeNil)))))))))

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

private theorem p1089841 : Nat.Prime 1089841 :=
  lucas 1089841 17 [2, 2, 2, 2, 3, 5, 19, 239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p19 (primeCons p239 primeNil))))))))

private theorem p32695231 : Nat.Prime 32695231 :=
  lucas 32695231 6 [2, 3, 5, 1089841] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p1089841 primeNil))))

private theorem p1091 : Nat.Prime 1091 := by norm_num

private theorem p34913 : Nat.Prime 34913 :=
  lucas 34913 3 [2, 2, 2, 2, 2, 1091] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1091 primeNil))))))

private theorem p49646287 : Nat.Prime 49646287 :=
  lucas 49646287 3 [2, 3, 3, 79, 34913] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p79 (primeCons p34913 primeNil)))))

private theorem p2503 : Nat.Prime 2503 := by norm_num

private theorem p3671 : Nat.Prime 3671 := by norm_num

private theorem p55131079 : Nat.Prime 55131079 :=
  lucas 55131079 6 [2, 3, 2503, 3671] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2503 (primeCons p3671 primeNil))))

private theorem p1087 : Nat.Prime 1087 := by norm_num

private theorem p64802593 : Nat.Prime 64802593 :=
  lucas 64802593 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 23, 1087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p1087 primeNil)))))))))))

private theorem p195413 : Nat.Prime 195413 :=
  lucas 195413 2 [2, 2, 7, 7, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p997 primeNil)))))

private theorem p37910123 : Nat.Prime 37910123 :=
  lucas 37910123 2 [2, 97, 195413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p97 (primeCons p195413 primeNil)))

private theorem p75820247 : Nat.Prime 75820247 :=
  lucas 75820247 5 [2, 37910123] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p37910123 primeNil))

private theorem p2887 : Nat.Prime 2887 := by norm_num

private theorem p4549 : Nat.Prime 4549 := by norm_num

private theorem p78797779 : Nat.Prime 78797779 :=
  lucas 78797779 2 [2, 3, 2887, 4549] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2887 (primeCons p4549 primeNil))))

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p9781 : Nat.Prime 9781 := by norm_num

private theorem p117373 : Nat.Prime 117373 :=
  lucas 117373 2 [2, 2, 3, 9781] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p9781 primeNil))))

private theorem p81456863 : Nat.Prime 81456863 :=
  lucas 81456863 5 [2, 347, 117373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p347 (primeCons p117373 primeNil)))

private theorem p183871 : Nat.Prime 183871 :=
  lucas 183871 7 [2, 3, 3, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p227 primeNil)))))))

private theorem p119883893 : Nat.Prime 119883893 :=
  lucas 119883893 2 [2, 2, 163, 183871] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p163 (primeCons p183871 primeNil))))

private theorem p3253 : Nat.Prime 3253 := by norm_num

private theorem p32531 : Nat.Prime 32531 :=
  lucas 32531 2 [2, 5, 3253] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p3253 primeNil)))

private theorem p160052521 : Nat.Prime 160052521 :=
  lucas 160052521 7 [2, 2, 2, 3, 5, 41, 32531] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p41 (primeCons p32531 primeNil)))))))

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p135019 : Nat.Prime 135019 :=
  lucas 135019 2 [2, 3, 3, 13, 577] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p577 primeNil)))))

private theorem p177414967 : Nat.Prime 177414967 :=
  lucas 177414967 3 [2, 3, 3, 73, 135019] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p73 (primeCons p135019 primeNil)))))

private theorem p527207 : Nat.Prime 527207 :=
  lucas 527207 5 [2, 23, 73, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p23 (primeCons p73 (primeCons p157 primeNil))))

private theorem p292072679 : Nat.Prime 292072679 :=
  lucas 292072679 13 [2, 277, 527207] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p277 (primeCons p527207 primeNil)))

private theorem p9371 : Nat.Prime 9371 := by norm_num

private theorem p18743 : Nat.Prime 18743 :=
  lucas 18743 5 [2, 9371] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p9371 primeNil))

private theorem p314207653 : Nat.Prime 314207653 :=
  lucas 314207653 2 [2, 2, 3, 11, 127, 18743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p127 (primeCons p18743 primeNil))))))

private theorem p4391 : Nat.Prime 4391 := by norm_num

private theorem p245897 : Nat.Prime 245897 :=
  lucas 245897 3 [2, 2, 2, 7, 4391] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p4391 primeNil)))))

private theorem p427860781 : Nat.Prime 427860781 :=
  lucas 427860781 2 [2, 2, 3, 5, 29, 245897] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p29 (primeCons p245897 primeNil))))))

private theorem p3019 : Nat.Prime 3019 := by norm_num

private theorem p36229 : Nat.Prime 36229 :=
  lucas 36229 2 [2, 2, 3, 3019] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3019 primeNil))))

private theorem p518364533 : Nat.Prime 518364533 :=
  lucas 518364533 2 [2, 2, 7, 7, 73, 36229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p73 (primeCons p36229 primeNil))))))

private theorem p1153 : Nat.Prime 1153 := by norm_num

private theorem p613783409 : Nat.Prime 613783409 :=
  lucas 613783409 3 [2, 2, 2, 2, 7, 7, 7, 97, 1153] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p7 (primeCons p97 (primeCons p1153 primeNil)))))))))

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p744646921 : Nat.Prime 744646921 :=
  lucas 744646921 13 [2, 2, 2, 3, 5, 17, 29, 41, 307] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p17 (primeCons p29 (primeCons p41 (primeCons p307 primeNil)))))))))

private theorem p2371 : Nat.Prime 2371 := by norm_num

private theorem p753152893 : Nat.Prime 753152893 :=
  lucas 753152893 2 [2, 2, 3, 103, 257, 2371] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p103 (primeCons p257 (primeCons p2371 primeNil))))))

private theorem p12097 : Nat.Prime 12097 :=
  lucas 12097 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 primeNil))))))))))

private theorem p580341479 : Nat.Prime 580341479 :=
  lucas 580341479 7 [2, 17, 17, 83, 12097] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p17 (primeCons p83 (primeCons p12097 primeNil)))))

private theorem p1160682959 : Nat.Prime 1160682959 :=
  lucas 1160682959 7 [2, 580341479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p580341479 primeNil))

private theorem p55511 : Nat.Prime 55511 :=
  lucas 55511 11 [2, 5, 7, 13, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p13 (primeCons p61 primeNil)))))

private theorem p1269647593 : Nat.Prime 1269647593 :=
  lucas 1269647593 5 [2, 2, 2, 3, 953, 55511] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p953 (primeCons p55511 primeNil))))))

private theorem p18149 : Nat.Prime 18149 :=
  lucas 18149 2 [2, 2, 13, 349] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p349 primeNil))))

private theorem p1919837519 : Nat.Prime 1919837519 :=
  lucas 1919837519 13 [2, 227, 233, 18149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p227 (primeCons p233 (primeCons p18149 primeNil))))

private theorem p2089 : Nat.Prime 2089 := by norm_num

private theorem p38149 : Nat.Prime 38149 :=
  lucas 38149 6 [2, 2, 3, 11, 17, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p17 (primeCons p17 primeNil))))))

private theorem p2390797831 : Nat.Prime 2390797831 :=
  lucas 2390797831 3 [2, 3, 5, 2089, 38149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p2089 (primeCons p38149 primeNil)))))

private theorem p1951 : Nat.Prime 1951 := by norm_num

private theorem p12841 : Nat.Prime 12841 :=
  lucas 12841 21 [2, 2, 2, 3, 5, 107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p107 primeNil))))))

private theorem p77047 : Nat.Prime 77047 :=
  lucas 77047 3 [2, 3, 12841] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p12841 primeNil)))

private theorem p2405099153 : Nat.Prime 2405099153 :=
  lucas 2405099153 3 [2, 2, 2, 2, 1951, 77047] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1951 (primeCons p77047 primeNil))))))

private theorem p128670523 : Nat.Prime 128670523 :=
  lucas 128670523 2 [2, 3, 31, 233, 2969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p233 (primeCons p2969 primeNil)))))

private theorem p2830751507 : Nat.Prime 2830751507 :=
  lucas 2830751507 6 [2, 11, 128670523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p128670523 primeNil)))

private theorem p2053 : Nat.Prime 2053 := by norm_num

private theorem p11719 : Nat.Prime 11719 :=
  lucas 11719 6 [2, 3, 3, 3, 7, 31] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p31 primeNil))))))

private theorem p3031447483 : Nat.Prime 3031447483 :=
  lucas 3031447483 2 [2, 3, 3, 7, 2053, 11719] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p2053 (primeCons p11719 primeNil))))))

private theorem p13241 : Nat.Prime 13241 :=
  lucas 13241 3 [2, 2, 2, 5, 331] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p331 primeNil)))))

private theorem p3430081051 : Nat.Prime 3430081051 :=
  lucas 3430081051 3 [2, 3, 5, 5, 11, 157, 13241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p157 (primeCons p13241 primeNil)))))))

private theorem p284243 : Nat.Prime 284243 :=
  lucas 284243 2 [2, 7, 79, 257] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p79 (primeCons p257 primeNil))))

private theorem p5000971343 : Nat.Prime 5000971343 :=
  lucas 5000971343 5 [2, 19, 463, 284243] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p463 (primeCons p284243 primeNil))))

private theorem p62969 : Nat.Prime 62969 :=
  lucas 62969 3 [2, 2, 2, 17, 463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p463 primeNil)))))

private theorem p58183357 : Nat.Prime 58183357 :=
  lucas 58183357 2 [2, 2, 3, 7, 11, 62969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p11 (primeCons p62969 primeNil))))))

private theorem p5469235559 : Nat.Prime 5469235559 :=
  lucas 5469235559 13 [2, 47, 58183357] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p47 (primeCons p58183357 primeNil)))

private theorem p1213 : Nat.Prime 1213 := by norm_num

private theorem p2179 : Nat.Prime 2179 := by norm_num

private theorem p317175241 : Nat.Prime 317175241 :=
  lucas 317175241 13 [2, 2, 2, 3, 5, 1213, 2179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p1213 (primeCons p2179 primeNil)))))))

private theorem p3171752411 : Nat.Prime 3171752411 :=
  lucas 3171752411 2 [2, 5, 317175241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p317175241 primeNil)))

private theorem p6343504823 : Nat.Prime 6343504823 :=
  lucas 6343504823 5 [2, 3171752411] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3171752411 primeNil))

private theorem p499 : Nat.Prime 499 := by norm_num

private theorem p79601 : Nat.Prime 79601 :=
  lucas 79601 3 [2, 2, 2, 2, 5, 5, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p199 primeNil)))))))

private theorem p6845687 : Nat.Prime 6845687 :=
  lucas 6845687 7 [2, 43, 79601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p43 (primeCons p79601 primeNil)))

private theorem p6831995627 : Nat.Prime 6831995627 :=
  lucas 6831995627 2 [2, 499, 6845687] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p499 (primeCons p6845687 primeNil)))

private theorem p1033 : Nat.Prime 1033 := by norm_num

private theorem p12959 : Nat.Prime 12959 :=
  lucas 12959 7 [2, 11, 19, 31] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p19 (primeCons p31 primeNil))))

private theorem p2088316933 : Nat.Prime 2088316933 :=
  lucas 2088316933 5 [2, 2, 3, 13, 1033, 12959] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p1033 (primeCons p12959 primeNil))))))

private theorem p8353267733 : Nat.Prime 8353267733 :=
  lucas 8353267733 2 [2, 2, 2088316933] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2088316933 primeNil)))

private theorem p3299 : Nat.Prime 3299 := by norm_num

private theorem p30363997 : Nat.Prime 30363997 :=
  lucas 30363997 2 [2, 2, 3, 13, 59, 3299] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p59 (primeCons p3299 primeNil))))))

private theorem p9412839071 : Nat.Prime 9412839071 :=
  lucas 9412839071 22 [2, 5, 31, 30363997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p30363997 primeNil))))

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p10243 : Nat.Prime 10243 :=
  lucas 10243 7 [2, 3, 3, 569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p569 primeNil))))

private theorem p16829 : Nat.Prime 16829 :=
  lucas 16829 2 [2, 2, 7, 601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p601 primeNil))))

private theorem p9653249033 : Nat.Prime 9653249033 :=
  lucas 9653249033 3 [2, 2, 2, 7, 10243, 16829] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p10243 (primeCons p16829 primeNil))))))

private theorem p12923 : Nat.Prime 12923 :=
  lucas 12923 2 [2, 7, 13, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p13 (primeCons p71 primeNil))))

private theorem p25847 : Nat.Prime 25847 :=
  lucas 25847 5 [2, 12923] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p12923 primeNil))

private theorem p24813121 : Nat.Prime 24813121 :=
  lucas 24813121 17 [2, 2, 2, 2, 2, 2, 3, 5, 25847] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p25847 primeNil)))))))))

private theorem p9974874643 : Nat.Prime 9974874643 :=
  lucas 9974874643 13 [2, 3, 67, 24813121] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p67 (primeCons p24813121 primeNil))))

private theorem p52999 : Nat.Prime 52999 :=
  lucas 52999 3 [2, 3, 11, 11, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p11 (primeCons p73 primeNil)))))

private theorem p54133 : Nat.Prime 54133 :=
  lucas 54133 5 [2, 2, 3, 13, 347] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p347 primeNil)))))

private theorem p11475979469 : Nat.Prime 11475979469 :=
  lucas 11475979469 2 [2, 2, 52999, 54133] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p52999 (primeCons p54133 primeNil))))

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p10675589 : Nat.Prime 10675589 :=
  lucas 10675589 2 [2, 2, 7, 11, 11, 23, 137] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p11 (primeCons p11 (primeCons p23 (primeCons p137 primeNil)))))))

private theorem p11743147901 : Nat.Prime 11743147901 :=
  lucas 11743147901 2 [2, 2, 5, 5, 11, 10675589] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p10675589 primeNil))))))

private theorem p16103 : Nat.Prime 16103 :=
  lucas 16103 5 [2, 83, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p83 (primeCons p97 primeNil)))

private theorem p15122166271 : Nat.Prime 15122166271 :=
  lucas 15122166271 7 [2, 3, 5, 23, 1361, 16103] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p23 (primeCons p1361 (primeCons p16103 primeNil))))))

private theorem p16369 : Nat.Prime 16369 :=
  lucas 16369 7 [2, 2, 2, 2, 3, 11, 31] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p31 primeNil)))))))

private theorem p311 : Nat.Prime 311 := by norm_num

private theorem p17417 : Nat.Prime 17417 :=
  lucas 17417 3 [2, 2, 2, 7, 311] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p311 primeNil)))))

private theorem p15395339143 : Nat.Prime 15395339143 :=
  lucas 15395339143 3 [2, 3, 3, 3, 16369, 17417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p16369 (primeCons p17417 primeNil))))))

private theorem p19699 : Nat.Prime 19699 :=
  lucas 19699 7 [2, 3, 7, 7, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p67 primeNil)))))

private theorem p3506423 : Nat.Prime 3506423 :=
  lucas 3506423 5 [2, 89, 19699] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p89 (primeCons p19699 primeNil)))

private theorem p1683083041 : Nat.Prime 1683083041 :=
  lucas 1683083041 7 [2, 2, 2, 2, 2, 3, 5, 3506423] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p3506423 primeNil))))))))

private theorem p16830830411 : Nat.Prime 16830830411 :=
  lucas 16830830411 2 [2, 5, 1683083041] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1683083041 primeNil)))

private theorem p397 : Nat.Prime 397 := by norm_num

private theorem p1523 : Nat.Prime 1523 := by norm_num

private theorem p367615649 : Nat.Prime 367615649 :=
  lucas 367615649 3 [2, 2, 2, 2, 2, 19, 397, 1523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p397 (primeCons p1523 primeNil))))))))

private theorem p2940925193 : Nat.Prime 2940925193 :=
  lucas 2940925193 3 [2, 2, 2, 367615649] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p367615649 primeNil))))

private theorem p17645551159 : Nat.Prime 17645551159 :=
  lucas 17645551159 6 [2, 3, 2940925193] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2940925193 primeNil)))

private theorem p2237 : Nat.Prime 2237 := by norm_num

private theorem p4099 : Nat.Prime 4099 := by norm_num

private theorem p18760721299 : Nat.Prime 18760721299 :=
  lucas 18760721299 2 [2, 3, 11, 31, 2237, 4099] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p31 (primeCons p2237 (primeCons p4099 primeNil))))))

private theorem p4799 : Nat.Prime 4799 := by norm_num

private theorem p38393 : Nat.Prime 38393 :=
  lucas 38393 3 [2, 2, 2, 4799] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p4799 primeNil))))

private theorem p20629710691 : Nat.Prime 20629710691 :=
  lucas 20629710691 2 [2, 3, 5, 17911, 38393] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p17911 (primeCons p38393 primeNil)))))

private theorem p38833 : Nat.Prime 38833 :=
  lucas 38833 5 [2, 2, 2, 2, 3, 809] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p809 primeNil))))))

private theorem p54909863 : Nat.Prime 54909863 :=
  lucas 54909863 5 [2, 7, 101, 38833] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p101 (primeCons p38833 primeNil))))

private theorem p24489798899 : Nat.Prime 24489798899 :=
  lucas 24489798899 2 [2, 223, 54909863] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p223 (primeCons p54909863 primeNil)))

private theorem p751 : Nat.Prime 751 := by norm_num

private theorem p2729 : Nat.Prime 2729 := by norm_num

private theorem p4098959 : Nat.Prime 4098959 :=
  lucas 4098959 7 [2, 751, 2729] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p751 (primeCons p2729 primeNil)))

private theorem p25856233373 : Nat.Prime 25856233373 :=
  lucas 25856233373 2 [2, 2, 19, 83, 4098959] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p83 (primeCons p4098959 primeNil)))))

private theorem p40123 : Nat.Prime 40123 :=
  lucas 40123 2 [2, 3, 3, 3, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p743 primeNil)))))

private theorem p1364183 : Nat.Prime 1364183 :=
  lucas 1364183 5 [2, 17, 40123] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p40123 primeNil)))

private theorem p34363769771 : Nat.Prime 34363769771 :=
  lucas 34363769771 6 [2, 5, 11, 229, 1364183] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p11 (primeCons p229 (primeCons p1364183 primeNil)))))

private theorem p1405241 : Nat.Prime 1405241 :=
  lucas 1405241 3 [2, 2, 2, 5, 19, 43, 43] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p19 (primeCons p43 (primeCons p43 primeNil)))))))

private theorem p34450888357 : Nat.Prime 34450888357 :=
  lucas 34450888357 5 [2, 2, 3, 3, 3, 227, 1405241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p227 (primeCons p1405241 primeNil)))))))

private theorem p8969 : Nat.Prime 8969 := by norm_num

private theorem p17939 : Nat.Prime 17939 :=
  lucas 17939 2 [2, 8969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p8969 primeNil))

private theorem p35879 : Nat.Prime 35879 :=
  lucas 35879 7 [2, 17939] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17939 primeNil))

private theorem p2516840093 : Nat.Prime 2516840093 :=
  lucas 2516840093 2 [2, 2, 13, 19, 71, 35879] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p19 (primeCons p71 (primeCons p35879 primeNil))))))

private theorem p5033680187 : Nat.Prime 5033680187 :=
  lucas 5033680187 2 [2, 2516840093] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2516840093 primeNil))

private theorem p40269441497 : Nat.Prime 40269441497 :=
  lucas 40269441497 3 [2, 2, 2, 5033680187] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5033680187 primeNil))))

private theorem p25601 : Nat.Prime 25601 :=
  lucas 25601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 primeNil))))))))))))

private theorem p51203 : Nat.Prime 51203 :=
  lucas 51203 2 [2, 25601] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p25601 primeNil))

private theorem p30824207 : Nat.Prime 30824207 :=
  lucas 30824207 7 [2, 7, 43, 51203] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p43 (primeCons p51203 primeNil))))

private theorem p44818396979 : Nat.Prime 44818396979 :=
  lucas 44818396979 2 [2, 727, 30824207] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p727 (primeCons p30824207 primeNil)))

private theorem p6829 : Nat.Prime 6829 := by norm_num

private theorem p573637 : Nat.Prime 573637 :=
  lucas 573637 2 [2, 2, 3, 7, 6829] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p6829 primeNil)))))

private theorem p48366777293 : Nat.Prime 48366777293 :=
  lucas 48366777293 2 [2, 2, 107, 197, 573637] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p107 (primeCons p197 (primeCons p573637 primeNil)))))

private theorem p2111 : Nat.Prime 2111 := by norm_num

private theorem p2001229 : Nat.Prime 2001229 :=
  lucas 2001229 2 [2, 2, 3, 79, 2111] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p2111 primeNil)))))

private theorem p48918041677 : Nat.Prime 48918041677 :=
  lucas 48918041677 2 [2, 2, 3, 3, 7, 97, 2001229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p97 (primeCons p2001229 primeNil)))))))

private theorem p1319 : Nat.Prime 1319 := by norm_num

private theorem p69860225623 : Nat.Prime 69860225623 :=
  lucas 69860225623 3 [2, 3, 11, 23, 23, 37, 41, 1319] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p23 (primeCons p23 (primeCons p37 (primeCons p41 (primeCons p1319 primeNil))))))))

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p92051 : Nat.Prime 92051 :=
  lucas 92051 6 [2, 5, 5, 7, 263] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p263 primeNil)))))

private theorem p72197624423 : Nat.Prime 72197624423 :=
  lucas 72197624423 5 [2, 7, 11, 11, 463, 92051] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p11 (primeCons p11 (primeCons p463 (primeCons p92051 primeNil))))))

private theorem p61001 : Nat.Prime 61001 :=
  lucas 61001 3 [2, 2, 2, 5, 5, 5, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p61 primeNil)))))))

private theorem p73249878799 : Nat.Prime 73249878799 :=
  lucas 73249878799 3 [2, 3, 3, 3, 37, 601, 61001] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p37 (primeCons p601 (primeCons p61001 primeNil)))))))

private theorem p34031 : Nat.Prime 34031 :=
  lucas 34031 7 [2, 5, 41, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p41 (primeCons p83 primeNil))))

private theorem p4083721 : Nat.Prime 4083721 :=
  lucas 4083721 7 [2, 2, 2, 3, 5, 34031] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p34031 primeNil))))))

private theorem p236855819 : Nat.Prime 236855819 :=
  lucas 236855819 2 [2, 29, 4083721] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p29 (primeCons p4083721 primeNil)))

private theorem p473711639 : Nat.Prime 473711639 :=
  lucas 473711639 7 [2, 236855819] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p236855819 primeNil))

private theorem p74846438963 : Nat.Prime 74846438963 :=
  lucas 74846438963 2 [2, 79, 473711639] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p79 (primeCons p473711639 primeNil)))

private theorem p1433 : Nat.Prime 1433 := by norm_num

private theorem p6983 : Nat.Prime 6983 := by norm_num

private theorem p4683107053 : Nat.Prime 4683107053 :=
  lucas 4683107053 2 [2, 2, 3, 3, 13, 1433, 6983] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p1433 (primeCons p6983 primeNil)))))))

private theorem p74929712849 : Nat.Prime 74929712849 :=
  lucas 74929712849 3 [2, 2, 2, 2, 4683107053] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p4683107053 primeNil)))))

private theorem p83571090553 : Nat.Prime 83571090553 :=
  lucas 83571090553 7 [2, 2, 2, 3, 3, 3, 251, 307, 5021] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p251 (primeCons p307 (primeCons p5021 primeNil)))))))))

private theorem p1013 : Nat.Prime 1013 := by norm_num

private theorem p34109737 : Nat.Prime 34109737 :=
  lucas 34109737 10 [2, 2, 2, 3, 23, 61, 1013] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p23 (primeCons p61 (primeCons p1013 primeNil)))))))

private theorem p85751878819 : Nat.Prime 85751878819 :=
  lucas 85751878819 3 [2, 3, 419, 34109737] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p419 (primeCons p34109737 primeNil))))

private theorem p3583 : Nat.Prime 3583 := by norm_num

private theorem p21499 : Nat.Prime 21499 :=
  lucas 21499 3 [2, 3, 3583] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3583 primeNil)))

private theorem p563 : Nat.Prime 563 := by norm_num

private theorem p11261 : Nat.Prime 11261 :=
  lucas 11261 2 [2, 2, 5, 563] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p563 primeNil))))

private theorem p1103579 : Nat.Prime 1103579 :=
  lucas 1103579 2 [2, 7, 7, 11261] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p11261 primeNil))))

private theorem p2207159 : Nat.Prime 2207159 :=
  lucas 2207159 11 [2, 1103579] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p1103579 primeNil))

private theorem p94903422683 : Nat.Prime 94903422683 :=
  lucas 94903422683 2 [2, 21499, 2207159] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p21499 (primeCons p2207159 primeNil)))

private theorem p587 : Nat.Prime 587 := by norm_num

private theorem p31699 : Nat.Prime 31699 :=
  lucas 31699 2 [2, 3, 3, 3, 587] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p587 primeNil)))))

private theorem p154291 : Nat.Prime 154291 :=
  lucas 154291 3 [2, 3, 5, 37, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p37 (primeCons p139 primeNil)))))

private theorem p107599148999 : Nat.Prime 107599148999 :=
  lucas 107599148999 11 [2, 11, 31699, 154291] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p31699 (primeCons p154291 primeNil))))

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p7841 : Nat.Prime 7841 := by norm_num

private theorem p107871365669 : Nat.Prime 107871365669 :=
  lucas 107871365669 2 [2, 2, 11, 191, 1637, 7841] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p191 (primeCons p1637 (primeCons p7841 primeNil))))))

private theorem p3221 : Nat.Prime 3221 := by norm_num

private theorem p119789544013 : Nat.Prime 119789544013 :=
  lucas 119789544013 2 [2, 2, 3, 23, 127, 1061, 3221] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p23 (primeCons p127 (primeCons p1061 (primeCons p3221 primeNil)))))))

private theorem p1051 : Nat.Prime 1051 := by norm_num

private theorem p132674782211 : Nat.Prime 132674782211 :=
  lucas 132674782211 2 [2, 5, 29, 67, 73, 89, 1051] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p29 (primeCons p67 (primeCons p73 (primeCons p89 (primeCons p1051 primeNil)))))))

private theorem p293 : Nat.Prime 293 := by norm_num

private theorem p17891 : Nat.Prime 17891 :=
  lucas 17891 2 [2, 5, 1789] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1789 primeNil)))

private theorem p858769 : Nat.Prime 858769 :=
  lucas 858769 11 [2, 2, 2, 2, 3, 17891] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17891 primeNil))))))

private theorem p134364715279 : Nat.Prime 134364715279 :=
  lucas 134364715279 11 [2, 3, 89, 293, 858769] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p89 (primeCons p293 (primeCons p858769 primeNil)))))

private theorem p170167 : Nat.Prime 170167 :=
  lucas 170167 5 [2, 3, 79, 359] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p359 primeNil))))

private theorem p138253540487 : Nat.Prime 138253540487 :=
  lucas 138253540487 5 [2, 271, 1499, 170167] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p271 (primeCons p1499 (primeCons p170167 primeNil))))

private theorem p3511 : Nat.Prime 3511 := by norm_num

private theorem p142553 : Nat.Prime 142553 :=
  lucas 142553 3 [2, 2, 2, 103, 173] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p103 (primeCons p173 primeNil)))))

private theorem p141142010407 : Nat.Prime 141142010407 :=
  lucas 141142010407 13 [2, 3, 47, 3511, 142553] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p47 (primeCons p3511 (primeCons p142553 primeNil)))))

private theorem p7022621 : Nat.Prime 7022621 :=
  lucas 7022621 2 [2, 2, 5, 11, 137, 233] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p11 (primeCons p137 (primeCons p233 primeNil))))))

private theorem p14045243 : Nat.Prime 14045243 :=
  lucas 14045243 2 [2, 7022621] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7022621 primeNil))

private theorem p1769700619 : Nat.Prime 1769700619 :=
  lucas 1769700619 3 [2, 3, 3, 7, 14045243] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p14045243 primeNil)))))

private theorem p148654851997 : Nat.Prime 148654851997 :=
  lucas 148654851997 2 [2, 2, 3, 7, 1769700619] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p1769700619 primeNil)))))

private theorem p574627 : Nat.Prime 574627 :=
  lucas 574627 2 [2, 3, 13, 53, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p53 (primeCons p139 primeNil)))))

private theorem p2761657363 : Nat.Prime 2761657363 :=
  lucas 2761657363 2 [2, 3, 3, 3, 89, 574627] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p89 (primeCons p574627 primeNil))))))

private theorem p149129497603 : Nat.Prime 149129497603 :=
  lucas 149129497603 2 [2, 3, 3, 3, 2761657363] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p2761657363 primeNil)))))

private theorem p661 : Nat.Prime 661 := by norm_num

private theorem p8243 : Nat.Prime 8243 := by norm_num

private theorem p10501583 : Nat.Prime 10501583 :=
  lucas 10501583 5 [2, 7, 7, 13, 8243] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p13 (primeCons p8243 primeNil)))))

private theorem p166597112713 : Nat.Prime 166597112713 :=
  lucas 166597112713 5 [2, 2, 2, 3, 661, 10501583] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p661 (primeCons p10501583 primeNil))))))

private theorem p991 : Nat.Prime 991 := by norm_num

private theorem p1924523 : Nat.Prime 1924523 :=
  lucas 1924523 2 [2, 971, 991] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p971 (primeCons p991 primeNil)))

private theorem p84679013 : Nat.Prime 84679013 :=
  lucas 84679013 2 [2, 2, 11, 1924523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p1924523 primeNil))))

private theorem p169358027 : Nat.Prime 169358027 :=
  lucas 169358027 2 [2, 84679013] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p84679013 primeNil))

private theorem p172745187541 : Nat.Prime 172745187541 :=
  lucas 172745187541 2 [2, 2, 3, 5, 17, 169358027] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p17 (primeCons p169358027 primeNil))))))

private theorem p312241 : Nat.Prime 312241 :=
  lucas 312241 7 [2, 2, 2, 2, 3, 5, 1301] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p1301 primeNil)))))))

private theorem p20607907 : Nat.Prime 20607907 :=
  lucas 20607907 2 [2, 3, 11, 312241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p312241 primeNil))))

private theorem p177557726713 : Nat.Prime 177557726713 :=
  lucas 177557726713 5 [2, 2, 2, 3, 359, 20607907] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p359 (primeCons p20607907 primeNil))))))

private theorem p1583 : Nat.Prime 1583 := by norm_num

private theorem p192674262457 : Nat.Prime 192674262457 :=
  lucas 192674262457 5 [2, 2, 2, 3, 3, 13, 109, 1193, 1583] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p109 (primeCons p1193 (primeCons p1583 primeNil)))))))))

private theorem p1801 : Nat.Prime 1801 := by norm_num

private theorem p104459 : Nat.Prime 104459 :=
  lucas 104459 2 [2, 29, 1801] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p29 (primeCons p1801 primeNil)))

private theorem p835673 : Nat.Prime 835673 :=
  lucas 835673 3 [2, 2, 2, 104459] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p104459 primeNil))))

private theorem p194990923783 : Nat.Prime 194990923783 :=
  lucas 194990923783 3 [2, 3, 3, 3, 29, 149, 835673] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p149 (primeCons p835673 primeNil)))))))

private theorem p310129 : Nat.Prime 310129 :=
  lucas 310129 11 [2, 2, 2, 2, 3, 7, 13, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p13 (primeCons p71 primeNil))))))))

private theorem p200148572989 : Nat.Prime 200148572989 :=
  lucas 200148572989 2 [2, 2, 3, 3, 7, 13, 197, 310129] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p13 (primeCons p197 (primeCons p310129 primeNil))))))))

private theorem p13591 : Nat.Prime 13591 :=
  lucas 13591 3 [2, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p151 primeNil)))))

private theorem p82567 : Nat.Prime 82567 :=
  lucas 82567 3 [2, 3, 3, 3, 11, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p139 primeNil))))))

private theorem p206478929849 : Nat.Prime 206478929849 :=
  lucas 206478929849 3 [2, 2, 2, 23, 13591, 82567] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p13591 (primeCons p82567 primeNil))))))

private theorem p857 : Nat.Prime 857 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p247997 : Nat.Prime 247997 :=
  lucas 247997 2 [2, 2, 7, 17, 521] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p17 (primeCons p521 primeNil)))))

private theorem p209132894137 : Nat.Prime 209132894137 :=
  lucas 209132894137 7 [2, 2, 2, 3, 41, 857, 247997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p41 (primeCons p857 (primeCons p247997 primeNil)))))))

private theorem p2251 : Nat.Prime 2251 := by norm_num

private theorem p351157 : Nat.Prime 351157 :=
  lucas 351157 2 [2, 2, 3, 13, 2251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p2251 primeNil)))))

private theorem p219384633437 : Nat.Prime 219384633437 :=
  lucas 219384633437 2 [2, 2, 313, 499, 351157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p313 (primeCons p499 (primeCons p351157 primeNil)))))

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

private theorem g1_103 : Good 1 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g0_5 (goodCons p23 g0_23 (goodNil 0)))

private theorem g1_157 : Good 1 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g0_5 (goodCons p37 g0_37 (goodNil 0)))

private theorem g1_179 : Good 1 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g0_5 (goodCons p41 g0_41 (goodNil 0)))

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

private theorem g3_5 : Good 3 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 3

private theorem g3_7 : Good 3 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 3

private theorem g3_13 : Good 3 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 3

private theorem g3_4157 : Good 3 4157 :=
  goodFactors [11, 547] (by decide +kernel) (goodCons p11 g2_11 (goodCons p547 g2_547 (goodNil 2)))

private theorem g3_6011 : Good 3 6011 :=
  goodFactors [7, 1019] (by decide +kernel) (goodCons p7 g2_7 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g3_7933 : Good 3 7933 :=
  goodFactors [11, 557] (by decide +kernel) (goodCons p11 g2_11 (goodCons p557 g2_557 (goodNil 2)))

private theorem g3_58057 : Good 3 58057 :=
  goodFactors [37, 1019] (by decide +kernel) (goodCons p37 g2_37 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g4_5 : Good 4 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 4

private theorem g4_7 : Good 4 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 4

private theorem g4_11 : Good 4 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 4

private theorem g4_13 : Good 4 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 4

private theorem g4_17989 : Good 4 17989 :=
  goodFactors [5, 4157] (by decide +kernel) (goodCons p5 g3_5 (goodCons p4157 g3_4157 (goodNil 3)))

private theorem g4_36697 : Good 4 36697 :=
  goodFactors [5, 7933] (by decide +kernel) (goodCons p5 g3_5 (goodCons p7933 g3_7933 (goodNil 3)))

private theorem g4_47653 : Good 4 47653 :=
  goodFactors [7, 6011] (by decide +kernel) (goodCons p7 g3_7 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g4_705053 : Good 4 705053 :=
  goodFactors [13, 58057] (by decide +kernel) (goodCons p13 g3_13 (goodCons p58057 g3_58057 (goodNil 3)))

private theorem g5_5 : Good 5 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 5

private theorem g5_7 : Good 5 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 5

private theorem g5_11 : Good 5 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 5

private theorem g5_19 : Good 5 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g4_5 (goodCons p5 g4_5 (goodNil 4)))

private theorem g5_23 : Good 5 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 5

private theorem g5_37 : Good 5 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 5

private theorem g5_59 : Good 5 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g4_5 (goodCons p11 g4_11 (goodNil 4)))

private theorem g5_109 : Good 5 109 :=
  goodFactors [7, 13] (by decide +kernel) (goodCons p7 g4_7 (goodCons p13 g4_13 (goodNil 4)))

private theorem g5_113 : Good 5 113 :=
  goodBase (base_of_rev_prime p113 ((show revbits 113 = 71 from by decide +kernel).symm ▸ p71)) 5

private theorem g5_163 : Good 5 163 :=
  goodBase (base_of_rev_prime p163 ((show revbits 163 = 197 from by decide +kernel).symm ▸ p197)) 5

private theorem g5_79349 : Good 5 79349 :=
  goodFactors [5, 17989] (by decide +kernel) (goodCons p5 g4_5 (goodCons p17989 g4_17989 (goodNil 4)))

private theorem g5_161047 : Good 5 161047 :=
  goodFactors [5, 47653] (by decide +kernel) (goodCons p5 g4_5 (goodCons p47653 g4_47653 (goodNil 4)))

private theorem g5_193741 : Good 5 193741 :=
  goodFactors [5, 36697] (by decide +kernel) (goodCons p5 g4_5 (goodCons p36697 g4_36697 (goodNil 4)))

private theorem g5_2249963 : Good 5 2249963 :=
  goodFactors [5, 705053] (by decide +kernel) (goodCons p5 g4_5 (goodCons p705053 g4_705053 (goodNil 4)))

private theorem g6_5 : Good 6 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 6

private theorem g6_7 : Good 6 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 6

private theorem g6_11 : Good 6 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 6

private theorem g6_13 : Good 6 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 6

private theorem g6_17 : Good 6 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 6

private theorem g6_43 : Good 6 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 6

private theorem g6_97 : Good 6 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 6

private theorem g6_433 : Good 6 433 :=
  goodBase (base_of_rev_prime p433 ((show revbits 433 = 283 from by decide +kernel).symm ▸ p283)) 6

private theorem g6_457 : Good 6 457 :=
  goodFactors [5, 59] (by decide +kernel) (goodCons p5 g5_5 (goodCons p59 g5_59 (goodNil 5)))

private theorem g6_1901 : Good 6 1901 :=
  goodFactors [7, 11, 19] (by decide +kernel) (goodCons p7 g5_7 (goodCons p11 g5_11 (goodCons p19 g5_19 (goodNil 5))))

private theorem g6_2647 : Good 6 2647 :=
  goodFactors [23, 163] (by decide +kernel) (goodCons p23 g5_23 (goodCons p163 g5_163 (goodNil 5)))

private theorem g6_11779 : Good 6 11779 :=
  goodFactors [109, 113] (by decide +kernel) (goodCons p109 g5_109 (goodCons p113 g5_113 (goodNil 5)))

private theorem g6_524599 : Good 6 524599 :=
  goodFactors [5, 193741] (by decide +kernel) (goodCons p5 g5_5 (goodCons p193741 g5_193741 (goodNil 5)))

private theorem g6_2460877 : Good 6 2460877 :=
  goodFactors [37, 79349] (by decide +kernel) (goodCons p37 g5_37 (goodCons p79349 g5_79349 (goodNil 5)))

private theorem g6_2835293 : Good 6 2835293 :=
  goodFactors [19, 161047] (by decide +kernel) (goodCons p19 g5_19 (goodCons p161047 g5_161047 (goodNil 5)))

private theorem g6_11946511 : Good 6 11946511 :=
  goodFactors [7, 2249963] (by decide +kernel) (goodCons p7 g5_7 (goodCons p2249963 g5_2249963 (goodNil 5)))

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

private theorem g7_37 : Good 7 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 7

private theorem g7_71 : Good 7 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 7

private theorem g7_151 : Good 7 151 :=
  goodBase (base_of_rev_prime p151 ((show revbits 151 = 233 from by decide +kernel).symm ▸ p233)) 7

private theorem g7_251 : Good 7 251 :=
  goodBase (base_of_rev_prime p251 ((show revbits 251 = 223 from by decide +kernel).symm ▸ p223)) 7

private theorem g7_1181 : Good 7 1181 :=
  goodBase (base_of_rev_prime p1181 ((show revbits 1181 = 1481 from by decide +kernel).symm ▸ p1481)) 7

private theorem g7_3539 : Good 7 3539 :=
  goodBase (base_of_rev_prime p3539 ((show revbits 3539 = 3259 from by decide +kernel).symm ▸ p3259)) 7

private theorem g7_4943 : Good 7 4943 :=
  goodFactors [17, 457] (by decide +kernel) (goodCons p17 g6_17 (goodCons p457 g6_457 (goodNil 6)))

private theorem g7_5783 : Good 7 5783 :=
  goodFactors [7, 11, 97] (by decide +kernel) (goodCons p7 g6_7 (goodCons p11 g6_11 (goodCons p97 g6_97 (goodNil 6))))

private theorem g7_6133 : Good 7 6133 :=
  goodFactors [13, 433] (by decide +kernel) (goodCons p13 g6_13 (goodCons p433 g6_433 (goodNil 6)))

private theorem g7_18251 : Good 7 18251 :=
  goodBase (base_of_rev_prime p18251 ((show revbits 18251 = 26993 from by decide +kernel).symm ▸ p26993)) 7

private theorem g7_42397 : Good 7 42397 :=
  goodFactors [5, 5, 1901] (by decide +kernel) (goodCons p5 g6_5 (goodCons p5 g6_5 (goodCons p1901 g6_1901 (goodNil 6))))

private theorem g7_9112091 : Good 7 9112091 :=
  goodFactors [5, 2835293] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2835293 g6_2835293 (goodNil 6)))

private theorem g7_18252859 : Good 7 18252859 :=
  goodFactors [5, 11, 524599] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p524599 g6_524599 (goodNil 6))))

private theorem g7_24664117 : Good 7 24664117 :=
  goodFactors [43, 524599] (by decide +kernel) (goodCons p43 g6_43 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_28522177 : Good 7 28522177 :=
  goodFactors [7, 2460877] (by decide +kernel) (goodCons p7 g6_7 (goodCons p2460877 g6_2460877 (goodNil 6)))

private theorem g7_55131079 : Good 7 55131079 :=
  goodFactors [5, 11946511] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11946511 g6_11946511 (goodNil 6)))

private theorem g7_160052521 : Good 7 160052521 :=
  goodFactors [5, 2647, 11779] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2647 g6_2647 (goodCons p11779 g6_11779 (goodNil 6))))

private theorem g8_5 : Good 8 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 8

private theorem g8_7 : Good 8 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 8

private theorem g8_11 : Good 8 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 8

private theorem g8_13 : Good 8 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 8

private theorem g8_19 : Good 8 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g7_5 (goodCons p5 g7_5 (goodNil 7)))

private theorem g8_23 : Good 8 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 8

private theorem g8_29 : Good 8 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 8

private theorem g8_37 : Good 8 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 8

private theorem g8_41 : Good 8 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 8

private theorem g8_43 : Good 8 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 8

private theorem g8_47 : Good 8 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 8

private theorem g8_59 : Good 8 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g7_5 (goodCons p11 g7_11 (goodNil 7)))

private theorem g8_71 : Good 8 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 8

private theorem g8_89 : Good 8 89 :=
  goodFactors [7, 11] (by decide +kernel) (goodCons p7 g7_7 (goodCons p11 g7_11 (goodNil 7)))

private theorem g8_157 : Good 8 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g7_5 (goodCons p37 g7_37 (goodNil 7)))

private theorem g8_193 : Good 8 193 :=
  goodBase (base_of_rev_prime p193 ((show revbits 193 = 131 from by decide +kernel).symm ▸ p131)) 8

private theorem g8_241 : Good 8 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodNil 7)))

private theorem g8_373 : Good 8 373 :=
  goodBase (base_of_rev_prime p373 ((show revbits 373 = 349 from by decide +kernel).symm ▸ p349)) 8

private theorem g8_829 : Good 8 829 :=
  goodFactors [5, 151] (by decide +kernel) (goodCons p5 g7_5 (goodCons p151 g7_151 (goodNil 7)))

private theorem g8_1361 : Good 8 1361 :=
  goodBase (base_of_rev_prime p1361 ((show revbits 1361 = 1109 from by decide +kernel).symm ▸ p1109)) 8

private theorem g8_1531 : Good 8 1531 :=
  goodBase (base_of_rev_prime p1531 ((show revbits 1531 = 1789 from by decide +kernel).symm ▸ p1789)) 8

private theorem g8_1637 : Good 8 1637 :=
  goodFactors [11, 11, 11] (by decide +kernel) (goodCons p11 g7_11 (goodCons p11 g7_11 (goodCons p11 g7_11 (goodNil 7))))

private theorem g8_2357 : Good 8 2357 :=
  goodFactors [11, 251] (by decide +kernel) (goodCons p11 g7_11 (goodCons p251 g7_251 (goodNil 7)))

private theorem g8_4073 : Good 8 4073 :=
  goodFactors [11, 13, 17] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodCons p17 g7_17 (goodNil 7))))

private theorem g8_20753 : Good 8 20753 :=
  goodBase (base_of_rev_prime p20753 ((show revbits 20753 = 17477 from by decide +kernel).symm ▸ p17477)) 8

private theorem g8_93229 : Good 8 93229 :=
  goodBase (base_of_rev_prime p93229 ((show revbits 93229 = 92269 from by decide +kernel).symm ▸ p92269)) 8

private theorem g8_165551 : Good 8 165551 :=
  goodFactors [71, 3539] (by decide +kernel) (goodCons p71 g7_71 (goodCons p3539 g7_3539 (goodNil 7)))

private theorem g8_49646287 : Good 8 49646287 :=
  goodFactors [7, 9112091] (by decide +kernel) (goodCons p7 g7_7 (goodCons p9112091 g7_9112091 (goodNil 7)))

private theorem g8_75820247 : Good 8 75820247 :=
  goodFactors [5, 24664117] (by decide +kernel) (goodCons p5 g7_5 (goodCons p24664117 g7_24664117 (goodNil 7)))

private theorem g8_119883893 : Good 8 119883893 :=
  goodFactors [5, 18252859] (by decide +kernel) (goodCons p5 g7_5 (goodCons p18252859 g7_18252859 (goodNil 7)))

private theorem g8_177414967 : Good 8 177414967 :=
  goodFactors [7, 5783, 6133] (by decide +kernel) (goodCons p7 g7_7 (goodCons p5783 g7_5783 (goodCons p6133 g7_6133 (goodNil 7))))

private theorem g8_292072679 : Good 8 292072679 :=
  goodFactors [17, 28522177] (by decide +kernel) (goodCons p17 g7_17 (goodCons p28522177 g7_28522177 (goodNil 7)))

private theorem g8_518364533 : Good 8 518364533 :=
  goodFactors [17, 1181, 18251] (by decide +kernel) (goodCons p17 g7_17 (goodCons p1181 g7_1181 (goodCons p18251 g7_18251 (goodNil 7))))

private theorem g8_744646921 : Good 8 744646921 :=
  goodFactors [11, 55131079] (by decide +kernel) (goodCons p11 g7_11 (goodCons p55131079 g7_55131079 (goodNil 7)))

private theorem g8_753152893 : Good 8 753152893 :=
  goodFactors [5, 160052521] (by decide +kernel) (goodCons p5 g7_5 (goodCons p160052521 g7_160052521 (goodNil 7)))

private theorem g8_2405099153 : Good 8 2405099153 :=
  goodFactors [11, 4943, 42397] (by decide +kernel) (goodCons p11 g7_11 (goodCons p4943 g7_4943 (goodCons p42397 g7_42397 (goodNil 7))))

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

private theorem g9_29 : Good 9 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 9

private theorem g9_31 : Good 9 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 9

private theorem g9_37 : Good 9 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 9

private theorem g9_41 : Good 9 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 9

private theorem g9_43 : Good 9 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 9

private theorem g9_47 : Good 9 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 9

private theorem g9_53 : Good 9 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 9

private theorem g9_59 : Good 9 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g8_5 (goodCons p11 g8_11 (goodNil 8)))

private theorem g9_71 : Good 9 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 9

private theorem g9_73 : Good 9 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 9

private theorem g9_83 : Good 9 83 :=
  goodBase (base_of_rev_prime p83 ((show revbits 83 = 101 from by decide +kernel).symm ▸ p101)) 9

private theorem g9_89 : Good 9 89 :=
  goodFactors [7, 11] (by decide +kernel) (goodCons p7 g8_7 (goodCons p11 g8_11 (goodNil 8)))

private theorem g9_97 : Good 9 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 9

private theorem g9_101 : Good 9 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 9

private theorem g9_103 : Good 9 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g8_5 (goodCons p23 g8_23 (goodNil 8)))

private theorem g9_107 : Good 9 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 9

private theorem g9_127 : Good 9 127 :=
  goodBase (base_of_rev_prime p127 ((show revbits 127 = 127 from by decide +kernel).symm ▸ p127)) 9

private theorem g9_131 : Good 9 131 :=
  goodBase (base_of_rev_prime p131 ((show revbits 131 = 193 from by decide +kernel).symm ▸ p193)) 9

private theorem g9_139 : Good 9 139 :=
  goodFactors [11, 19] (by decide +kernel) (goodCons p11 g8_11 (goodCons p19 g8_19 (goodNil 8)))

private theorem g9_149 : Good 9 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g8_13 (goodCons p13 g8_13 (goodNil 8)))

private theorem g9_157 : Good 9 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g8_5 (goodCons p37 g8_37 (goodNil 8)))

private theorem g9_163 : Good 9 163 :=
  goodBase (base_of_rev_prime p163 ((show revbits 163 = 197 from by decide +kernel).symm ▸ p197)) 9

private theorem g9_167 : Good 9 167 :=
  goodBase (base_of_rev_prime p167 ((show revbits 167 = 229 from by decide +kernel).symm ▸ p229)) 9

private theorem g9_227 : Good 9 227 :=
  goodBase (base_of_rev_prime p227 ((show revbits 227 = 199 from by decide +kernel).symm ▸ p199)) 9

private theorem g9_241 : Good 9 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g8_11 (goodCons p13 g8_13 (goodNil 8)))

private theorem g9_277 : Good 9 277 :=
  goodBase (base_of_rev_prime p277 ((show revbits 277 = 337 from by decide +kernel).symm ▸ p337)) 9

private theorem g9_283 : Good 9 283 :=
  goodBase (base_of_rev_prime p283 ((show revbits 283 = 433 from by decide +kernel).symm ▸ p433)) 9

private theorem g9_317 : Good 9 317 :=
  goodFactors [13, 29] (by decide +kernel) (goodCons p13 g8_13 (goodCons p29 g8_29 (goodNil 8)))

private theorem g9_487 : Good 9 487 :=
  goodBase (base_of_rev_prime p487 ((show revbits 487 = 463 from by decide +kernel).symm ▸ p463)) 9

private theorem g9_691 : Good 9 691 :=
  goodBase (base_of_rev_prime p691 ((show revbits 691 = 821 from by decide +kernel).symm ▸ p821)) 9

private theorem g9_953 : Good 9 953 :=
  goodBase (base_of_rev_prime p953 ((show revbits 953 = 631 from by decide +kernel).symm ▸ p631)) 9

private theorem g9_1049 : Good 9 1049 :=
  goodBase (base_of_rev_prime p1049 ((show revbits 1049 = 1217 from by decide +kernel).symm ▸ p1217)) 9

private theorem g9_1279 : Good 9 1279 :=
  goodFactors [13, 157] (by decide +kernel) (goodCons p13 g8_13 (goodCons p157 g8_157 (goodNil 8)))

private theorem g9_1301 : Good 9 1301 :=
  goodFactors [19, 71] (by decide +kernel) (goodCons p19 g8_19 (goodCons p71 g8_71 (goodNil 8)))

private theorem g9_1747 : Good 9 1747 :=
  goodBase (base_of_rev_prime p1747 ((show revbits 1747 = 1627 from by decide +kernel).symm ▸ p1627)) 9

private theorem g9_1789 : Good 9 1789 :=
  goodBase (base_of_rev_prime p1789 ((show revbits 1789 = 1531 from by decide +kernel).symm ▸ p1531)) 9

private theorem g9_2281 : Good 9 2281 :=
  goodBase (base_of_rev_prime p2281 ((show revbits 2281 = 2417 from by decide +kernel).symm ▸ p2417)) 9

private theorem g9_2351 : Good 9 2351 :=
  goodFactors [7, 13, 43] (by decide +kernel) (goodCons p7 g8_7 (goodCons p13 g8_13 (goodCons p43 g8_43 (goodNil 8))))

private theorem g9_4139 : Good 9 4139 :=
  goodFactors [5, 23, 59] (by decide +kernel) (goodCons p5 g8_5 (goodCons p23 g8_23 (goodCons p59 g8_59 (goodNil 8))))

private theorem g9_5119 : Good 9 5119 :=
  goodFactors [5, 1637] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1637 g8_1637 (goodNil 8)))

private theorem g9_5419 : Good 9 5419 :=
  goodFactors [5, 1361] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1361 g8_1361 (goodNil 8)))

private theorem g9_6551 : Good 9 6551 :=
  goodFactors [5, 5, 13, 23] (by decide +kernel) (goodCons p5 g8_5 (goodCons p5 g8_5 (goodCons p13 g8_13 (goodCons p23 g8_23 (goodNil 8)))))

private theorem g9_17911 : Good 9 17911 :=
  goodFactors [37, 829] (by decide +kernel) (goodCons p37 g8_37 (goodCons p829 g8_829 (goodNil 8)))

private theorem g9_22501 : Good 9 22501 :=
  goodBase (base_of_rev_prime p22501 ((show revbits 22501 = 21493 from by decide +kernel).symm ▸ p21493)) 9

private theorem g9_22777 : Good 9 22777 :=
  goodFactors [5, 4073] (by decide +kernel) (goodCons p5 g8_5 (goodCons p4073 g8_4073 (goodNil 8)))

private theorem g9_88069 : Good 9 88069 :=
  goodBase (base_of_rev_prime p88069 ((show revbits 88069 = 81973 from by decide +kernel).symm ▸ p81973)) 9

private theorem g9_98389 : Good 9 98389 :=
  goodFactors [11, 41, 193] (by decide +kernel) (goodCons p11 g8_11 (goodCons p41 g8_41 (goodCons p193 g8_193 (goodNil 8))))

private theorem g9_302411 : Good 9 302411 :=
  goodFactors [13, 89, 373] (by decide +kernel) (goodCons p13 g8_13 (goodCons p89 g8_89 (goodCons p373 g8_373 (goodNil 8))))

private theorem g9_373291 : Good 9 373291 :=
  goodFactors [11, 29, 29, 47] (by decide +kernel) (goodCons p11 g8_11 (goodCons p29 g8_29 (goodCons p29 g8_29 (goodCons p47 g8_47 (goodNil 8)))))

private theorem g9_685393 : Good 9 685393 :=
  goodFactors [241, 2357] (by decide +kernel) (goodCons p241 g8_241 (goodCons p2357 g8_2357 (goodNil 8)))

private theorem g9_1598699 : Good 9 1598699 :=
  goodBase (base_of_rev_prime p1598699 ((show revbits 1598699 = 1762499 from by decide +kernel).symm ▸ p1762499)) 9

private theorem g9_314207653 : Good 9 314207653 :=
  goodFactors [7, 49646287] (by decide +kernel) (goodCons p7 g8_7 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_427860781 : Good 9 427860781 :=
  goodFactors [5, 75820247] (by decide +kernel) (goodCons p5 g8_5 (goodCons p75820247 g8_75820247 (goodNil 8)))

private theorem g9_613783409 : Good 9 613783409 :=
  goodFactors [5, 119883893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p119883893 g8_119883893 (goodNil 8)))

private theorem g9_1160682959 : Good 9 1160682959 :=
  goodFactors [7, 292072679] (by decide +kernel) (goodCons p7 g8_7 (goodCons p292072679 g8_292072679 (goodNil 8)))

private theorem g9_1269647593 : Good 9 1269647593 :=
  goodFactors [5, 1531, 165551] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1531 g8_1531 (goodCons p165551 g8_165551 (goodNil 8))))

private theorem g9_1919837519 : Good 9 1919837519 :=
  goodFactors [41, 49646287] (by decide +kernel) (goodCons p41 g8_41 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_2390797831 : Good 9 2390797831 :=
  goodFactors [5, 753152893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p753152893 g8_753152893 (goodNil 8)))

private theorem g9_2830751507 : Good 9 2830751507 :=
  goodFactors [19, 177414967] (by decide +kernel) (goodCons p19 g8_19 (goodCons p177414967 g8_177414967 (goodNil 8)))

private theorem g9_3031447483 : Good 9 3031447483 :=
  goodFactors [5, 744646921] (by decide +kernel) (goodCons p5 g8_5 (goodCons p744646921 g8_744646921 (goodNil 8)))

private theorem g9_3430081051 : Good 9 3430081051 :=
  goodFactors [7, 518364533] (by decide +kernel) (goodCons p7 g8_7 (goodCons p518364533 g8_518364533 (goodNil 8)))

private theorem g9_9653249033 : Good 9 9653249033 :=
  goodFactors [5, 20753, 93229] (by decide +kernel) (goodCons p5 g8_5 (goodCons p20753 g8_20753 (goodCons p93229 g8_93229 (goodNil 8))))

private theorem g9_11475979469 : Good 9 11475979469 :=
  goodFactors [5, 2405099153] (by decide +kernel) (goodCons p5 g8_5 (goodCons p2405099153 g8_2405099153 (goodNil 8)))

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

private theorem g10_29 : Good 10 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 10

private theorem g10_31 : Good 10 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 10

private theorem g10_37 : Good 10 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 10

private theorem g10_41 : Good 10 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 10

private theorem g10_43 : Good 10 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 10

private theorem g10_47 : Good 10 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 10

private theorem g10_53 : Good 10 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 10

private theorem g10_59 : Good 10 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g9_5 (goodCons p11 g9_11 (goodNil 9)))

private theorem g10_61 : Good 10 61 :=
  goodBase (base_of_rev_prime p61 ((show revbits 61 = 47 from by decide +kernel).symm ▸ p47)) 10

private theorem g10_67 : Good 10 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 10

private theorem g10_73 : Good 10 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 10

private theorem g10_107 : Good 10 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 10

private theorem g10_127 : Good 10 127 :=
  goodBase (base_of_rev_prime p127 ((show revbits 127 = 127 from by decide +kernel).symm ▸ p127)) 10

private theorem g10_151 : Good 10 151 :=
  goodBase (base_of_rev_prime p151 ((show revbits 151 = 233 from by decide +kernel).symm ▸ p233)) 10

private theorem g10_157 : Good 10 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g9_5 (goodCons p37 g9_37 (goodNil 9)))

private theorem g10_173 : Good 10 173 :=
  goodBase (base_of_rev_prime p173 ((show revbits 173 = 181 from by decide +kernel).symm ▸ p181)) 10

private theorem g10_179 : Good 10 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g9_5 (goodCons p41 g9_41 (goodNil 9)))

private theorem g10_181 : Good 10 181 :=
  goodBase (base_of_rev_prime p181 ((show revbits 181 = 173 from by decide +kernel).symm ▸ p173)) 10

private theorem g10_199 : Good 10 199 :=
  goodBase (base_of_rev_prime p199 ((show revbits 199 = 227 from by decide +kernel).symm ▸ p227)) 10

private theorem g10_227 : Good 10 227 :=
  goodBase (base_of_rev_prime p227 ((show revbits 227 = 199 from by decide +kernel).symm ▸ p199)) 10

private theorem g10_229 : Good 10 229 :=
  goodBase (base_of_rev_prime p229 ((show revbits 229 = 167 from by decide +kernel).symm ▸ p167)) 10

private theorem g10_241 : Good 10 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g9_11 (goodCons p13 g9_13 (goodNil 9)))

private theorem g10_257 : Good 10 257 :=
  goodBase (base_of_rev_prime p257 ((show revbits 257 = 257 from by decide +kernel).symm ▸ p257)) 10

private theorem g10_277 : Good 10 277 :=
  goodBase (base_of_rev_prime p277 ((show revbits 277 = 337 from by decide +kernel).symm ▸ p337)) 10

private theorem g10_313 : Good 10 313 :=
  goodBase (base_of_rev_prime p313 ((show revbits 313 = 313 from by decide +kernel).symm ▸ p313)) 10

private theorem g10_331 : Good 10 331 :=
  goodBase (base_of_rev_prime p331 ((show revbits 331 = 421 from by decide +kernel).symm ▸ p421)) 10

private theorem g10_359 : Good 10 359 :=
  goodBase (base_of_rev_prime p359 ((show revbits 359 = 461 from by decide +kernel).symm ▸ p461)) 10

private theorem g10_431 : Good 10 431 :=
  goodBase (base_of_rev_prime p431 ((show revbits 431 = 491 from by decide +kernel).symm ▸ p491)) 10

private theorem g10_467 : Good 10 467 :=
  goodFactors [11, 37] (by decide +kernel) (goodCons p11 g9_11 (goodCons p37 g9_37 (goodNil 9)))

private theorem g10_479 : Good 10 479 :=
  goodBase (base_of_rev_prime p479 ((show revbits 479 = 503 from by decide +kernel).symm ▸ p503)) 10

private theorem g10_641 : Good 10 641 :=
  goodFactors [11, 47] (by decide +kernel) (goodCons p11 g9_11 (goodCons p47 g9_47 (goodNil 9)))

private theorem g10_709 : Good 10 709 :=
  goodBase (base_of_rev_prime p709 ((show revbits 709 = 653 from by decide +kernel).symm ▸ p653)) 10

private theorem g10_719 : Good 10 719 :=
  goodFactors [7, 139] (by decide +kernel) (goodCons p7 g9_7 (goodCons p139 g9_139 (goodNil 9)))

private theorem g10_757 : Good 10 757 :=
  goodBase (base_of_rev_prime p757 ((show revbits 757 = 701 from by decide +kernel).symm ▸ p701)) 10

private theorem g10_761 : Good 10 761 :=
  goodFactors [7, 7, 13] (by decide +kernel) (goodCons p7 g9_7 (goodCons p7 g9_7 (goodCons p13 g9_13 (goodNil 9))))

private theorem g10_967 : Good 10 967 :=
  goodBase (base_of_rev_prime p967 ((show revbits 967 = 911 from by decide +kernel).symm ▸ p911)) 10

private theorem g10_1123 : Good 10 1123 :=
  goodFactors [5, 317] (by decide +kernel) (goodCons p5 g9_5 (goodCons p317 g9_317 (goodNil 9)))

private theorem g10_1181 : Good 10 1181 :=
  goodBase (base_of_rev_prime p1181 ((show revbits 1181 = 1481 from by decide +kernel).symm ▸ p1481)) 10

private theorem g10_1193 : Good 10 1193 :=
  goodBase (base_of_rev_prime p1193 ((show revbits 1193 = 1193 from by decide +kernel).symm ▸ p1193)) 10

private theorem g10_1361 : Good 10 1361 :=
  goodBase (base_of_rev_prime p1361 ((show revbits 1361 = 1109 from by decide +kernel).symm ▸ p1109)) 10

private theorem g10_1429 : Good 10 1429 :=
  goodFactors [23, 59] (by decide +kernel) (goodCons p23 g9_23 (goodCons p59 g9_59 (goodNil 9)))

private theorem g10_1567 : Good 10 1567 :=
  goodBase (base_of_rev_prime p1567 ((show revbits 1567 = 1987 from by decide +kernel).symm ▸ p1987)) 10

private theorem g10_1607 : Good 10 1607 :=
  goodBase (base_of_rev_prime p1607 ((show revbits 1607 = 1811 from by decide +kernel).symm ▸ p1811)) 10

private theorem g10_1741 : Good 10 1741 :=
  goodFactors [5, 7, 41] (by decide +kernel) (goodCons p5 g9_5 (goodCons p7 g9_7 (goodCons p41 g9_41 (goodNil 9))))

private theorem g10_2621 : Good 10 2621 :=
  goodFactors [23, 131] (by decide +kernel) (goodCons p23 g9_23 (goodCons p131 g9_131 (goodNil 9)))

private theorem g10_3301 : Good 10 3301 :=
  goodFactors [5, 5, 107] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p107 g9_107 (goodNil 9))))

private theorem g10_3329 : Good 10 3329 :=
  goodFactors [29, 71] (by decide +kernel) (goodCons p29 g9_29 (goodCons p71 g9_71 (goodNil 9)))

private theorem g10_3677 : Good 10 3677 :=
  goodFactors [19, 157] (by decide +kernel) (goodCons p19 g9_19 (goodCons p157 g9_157 (goodNil 9)))

private theorem g10_3881 : Good 10 3881 :=
  goodBase (base_of_rev_prime p3881 ((show revbits 3881 = 2383 from by decide +kernel).symm ▸ p2383)) 10

private theorem g10_4813 : Good 10 4813 :=
  goodBase (base_of_rev_prime p4813 ((show revbits 4813 = 5737 from by decide +kernel).symm ▸ p5737)) 10

private theorem g10_4903 : Good 10 4903 :=
  goodBase (base_of_rev_prime p4903 ((show revbits 4903 = 7321 from by decide +kernel).symm ▸ p7321)) 10

private theorem g10_5381 : Good 10 5381 :=
  goodFactors [53, 97] (by decide +kernel) (goodCons p53 g9_53 (goodCons p97 g9_97 (goodNil 9)))

private theorem g10_5849 : Good 10 5849 :=
  goodBase (base_of_rev_prime p5849 ((show revbits 5849 = 4973 from by decide +kernel).symm ▸ p4973)) 10

private theorem g10_6073 : Good 10 6073 :=
  goodFactors [31, 163] (by decide +kernel) (goodCons p31 g9_31 (goodCons p163 g9_163 (goodNil 9)))

private theorem g10_6421 : Good 10 6421 :=
  goodFactors [5, 13, 83] (by decide +kernel) (goodCons p5 g9_5 (goodCons p13 g9_13 (goodCons p83 g9_83 (goodNil 9))))

private theorem g10_8863 : Good 10 8863 :=
  goodFactors [7, 43, 53] (by decide +kernel) (goodCons p7 g9_7 (goodCons p43 g9_43 (goodCons p53 g9_53 (goodNil 9))))

private theorem g10_10103 : Good 10 10103 :=
  goodBase (base_of_rev_prime p10103 ((show revbits 10103 = 15289 from by decide +kernel).symm ▸ p15289)) 10

private theorem g10_14843 : Good 10 14843 :=
  goodFactors [11, 1301] (by decide +kernel) (goodCons p11 g9_11 (goodCons p1301 g9_1301 (goodNil 9)))

private theorem g10_15889 : Good 10 15889 :=
  goodFactors [5, 1747] (by decide +kernel) (goodCons p5 g9_5 (goodCons p1747 g9_1747 (goodNil 9)))

private theorem g10_16553 : Good 10 16553 :=
  goodBase (base_of_rev_prime p16553 ((show revbits 16553 = 19073 from by decide +kernel).symm ▸ p19073)) 10

private theorem g10_16603 : Good 10 16603 :=
  goodFactors [17, 17, 97] (by decide +kernel) (goodCons p17 g9_17 (goodCons p17 g9_17 (goodCons p97 g9_97 (goodNil 9))))

private theorem g10_17431 : Good 10 17431 :=
  goodFactors [43, 691] (by decide +kernel) (goodCons p43 g9_43 (goodCons p691 g9_691 (goodNil 9)))

private theorem g10_18329 : Good 10 18329 :=
  goodBase (base_of_rev_prime p18329 ((show revbits 18329 = 19697 from by decide +kernel).symm ▸ p19697)) 10

private theorem g10_20149 : Good 10 20149 :=
  goodFactors [149, 149] (by decide +kernel) (goodCons p149 g9_149 (goodCons p149 g9_149 (goodNil 9)))

private theorem g10_21559 : Good 10 21559 :=
  goodFactors [19, 37, 43] (by decide +kernel) (goodCons p19 g9_19 (goodCons p37 g9_37 (goodCons p43 g9_43 (goodNil 9))))

private theorem g10_22111 : Good 10 22111 :=
  goodFactors [7, 19, 241] (by decide +kernel) (goodCons p7 g9_7 (goodCons p19 g9_19 (goodCons p241 g9_241 (goodNil 9))))

private theorem g10_24611 : Good 10 24611 :=
  goodFactors [11, 2281] (by decide +kernel) (goodCons p11 g9_11 (goodCons p2281 g9_2281 (goodNil 9)))

private theorem g10_32183 : Good 10 32183 :=
  goodBase (base_of_rev_prime p32183 ((show revbits 32183 = 30431 from by decide +kernel).symm ▸ p30431)) 10

private theorem g10_36497 : Good 10 36497 :=
  goodFactors [5, 31, 227] (by decide +kernel) (goodCons p5 g9_5 (goodCons p31 g9_31 (goodCons p227 g9_227 (goodNil 9))))

private theorem g10_40847 : Good 10 40847 :=
  goodFactors [5, 13, 953] (by decide +kernel) (goodCons p5 g9_5 (goodCons p13 g9_13 (goodCons p953 g9_953 (goodNil 9))))

private theorem g10_42937 : Good 10 42937 :=
  goodFactors [83, 487] (by decide +kernel) (goodCons p83 g9_83 (goodCons p487 g9_487 (goodNil 9)))

private theorem g10_53479 : Good 10 53479 :=
  goodFactors [11, 19, 283] (by decide +kernel) (goodCons p11 g9_11 (goodCons p19 g9_19 (goodCons p283 g9_283 (goodNil 9))))

private theorem g10_59779 : Good 10 59779 :=
  goodBase (base_of_rev_prime p59779 ((show revbits 59779 = 49559 from by decide +kernel).symm ▸ p49559)) 10

private theorem g10_86171 : Good 10 86171 :=
  goodFactors [5, 5, 5, 7, 127] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p7 g9_7 (goodCons p127 g9_127 (goodNil 9))))))

private theorem g10_97081 : Good 10 97081 :=
  goodBase (base_of_rev_prime p97081 ((show revbits 97081 = 80317 from by decide +kernel).symm ▸ p80317)) 10

private theorem g10_115099 : Good 10 115099 :=
  goodFactors [17, 6551] (by decide +kernel) (goodCons p17 g9_17 (goodCons p6551 g9_6551 (goodNil 9)))

private theorem g10_155191 : Good 10 155191 :=
  goodFactors [103, 2351] (by decide +kernel) (goodCons p103 g9_103 (goodCons p2351 g9_2351 (goodNil 9)))

private theorem g10_293863 : Good 10 293863 :=
  goodFactors [5, 73, 1301] (by decide +kernel) (goodCons p5 g9_5 (goodCons p73 g9_73 (goodCons p1301 g9_1301 (goodNil 9))))

private theorem g10_304831 : Good 10 304831 :=
  goodBase (base_of_rev_prime p304831 ((show revbits 304831 = 518953 from by decide +kernel).symm ▸ p518953)) 10

private theorem g10_431479 : Good 10 431479 :=
  goodBase (base_of_rev_prime p431479 ((show revbits 431479 = 488779 from by decide +kernel).symm ▸ p488779)) 10

private theorem g10_470651 : Good 10 470651 :=
  goodFactors [89, 5119] (by decide +kernel) (goodCons p89 g9_89 (goodCons p5119 g9_5119 (goodNil 9)))

private theorem g10_575893 : Good 10 575893 :=
  goodFactors [13, 23, 23, 101] (by decide +kernel) (goodCons p13 g9_13 (goodCons p23 g9_23 (goodCons p23 g9_23 (goodCons p101 g9_101 (goodNil 9)))))

private theorem g10_663893 : Good 10 663893 :=
  goodBase (base_of_rev_prime p663893 ((show revbits 663893 = 698437 from by decide +kernel).symm ▸ p698437)) 10

private theorem g10_859051 : Good 10 859051 :=
  goodFactors [5, 167, 1049] (by decide +kernel) (goodCons p5 g9_5 (goodCons p167 g9_167 (goodCons p1049 g9_1049 (goodNil 9))))

private theorem g10_938053 : Good 10 938053 :=
  goodFactors [7, 53, 1789] (by decide +kernel) (goodCons p7 g9_7 (goodCons p53 g9_53 (goodCons p1789 g9_1789 (goodNil 9))))

private theorem g10_1065937 : Good 10 1065937 :=
  goodFactors [13, 88069] (by decide +kernel) (goodCons p13 g9_13 (goodCons p88069 g9_88069 (goodNil 9)))

private theorem g10_1152941 : Good 10 1152941 :=
  goodFactors [5, 5, 11, 5419] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p11 g9_11 (goodCons p5419 g9_5419 (goodNil 9)))))

private theorem g10_1915931 : Good 10 1915931 :=
  goodFactors [5, 277, 1279] (by decide +kernel) (goodCons p5 g9_5 (goodCons p277 g9_277 (goodCons p1279 g9_1279 (goodNil 9))))

private theorem g10_7755337 : Good 10 7755337 :=
  goodFactors [7, 685393] (by decide +kernel) (goodCons p7 g9_7 (goodCons p685393 g9_685393 (goodNil 9)))

private theorem g10_19914773 : Good 10 19914773 :=
  goodFactors [59, 373291] (by decide +kernel) (goodCons p59 g9_59 (goodCons p373291 g9_373291 (goodNil 9)))

private theorem g10_19977313 : Good 10 19977313 :=
  goodFactors [11, 1598699] (by decide +kernel) (goodCons p11 g9_11 (goodCons p1598699 g9_1598699 (goodNil 9)))

private theorem g10_5000971343 : Good 10 5000971343 :=
  goodFactors [7, 1160682959] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1160682959 g9_1160682959 (goodNil 9)))

private theorem g10_5469235559 : Good 10 5469235559 :=
  goodFactors [19, 4139, 98389] (by decide +kernel) (goodCons p19 g9_19 (goodCons p4139 g9_4139 (goodCons p98389 g9_98389 (goodNil 9))))

private theorem g10_6343504823 : Good 10 6343504823 :=
  goodFactors [13, 613783409] (by decide +kernel) (goodCons p13 g9_13 (goodCons p613783409 g9_613783409 (goodNil 9)))

private theorem g10_6831995627 : Good 10 6831995627 :=
  goodFactors [23, 314207653] (by decide +kernel) (goodCons p23 g9_23 (goodCons p314207653 g9_314207653 (goodNil 9)))

private theorem g10_8353267733 : Good 10 8353267733 :=
  goodFactors [11, 22501, 22777] (by decide +kernel) (goodCons p11 g9_11 (goodCons p22501 g9_22501 (goodCons p22777 g9_22777 (goodNil 9))))

private theorem g10_9412839071 : Good 10 9412839071 :=
  goodFactors [7, 2390797831] (by decide +kernel) (goodCons p7 g9_7 (goodCons p2390797831 g9_2390797831 (goodNil 9)))

private theorem g10_9974874643 : Good 10 9974874643 :=
  goodFactors [7, 1919837519] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1919837519 g9_1919837519 (goodNil 9)))

private theorem g10_11743147901 : Good 10 11743147901 :=
  goodFactors [5, 5, 22501, 22777] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p22501 g9_22501 (goodCons p22777 g9_22777 (goodNil 9)))))

private theorem g10_15122166271 : Good 10 15122166271 :=
  goodFactors [5, 3430081051] (by decide +kernel) (goodCons p5 g9_5 (goodCons p3430081051 g9_3430081051 (goodNil 9)))

private theorem g10_15395339143 : Good 10 15395339143 :=
  goodFactors [5, 3031447483] (by decide +kernel) (goodCons p5 g9_5 (goodCons p3031447483 g9_3031447483 (goodNil 9)))

private theorem g10_16830830411 : Good 10 16830830411 :=
  goodFactors [5, 2830751507] (by decide +kernel) (goodCons p5 g9_5 (goodCons p2830751507 g9_2830751507 (goodNil 9)))

private theorem g10_17645551159 : Good 10 17645551159 :=
  goodFactors [5, 5, 1269647593] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p1269647593 g9_1269647593 (goodNil 9))))

private theorem g10_18760721299 : Good 10 18760721299 :=
  goodFactors [5, 17911, 302411] (by decide +kernel) (goodCons p5 g9_5 (goodCons p17911 g9_17911 (goodCons p302411 g9_302411 (goodNil 9))))

private theorem g10_20629710691 : Good 10 20629710691 :=
  goodFactors [23, 1160682959] (by decide +kernel) (goodCons p23 g9_23 (goodCons p1160682959 g9_1160682959 (goodNil 9)))

private theorem g10_24489798899 : Good 10 24489798899 :=
  goodFactors [5, 13, 427860781] (by decide +kernel) (goodCons p5 g9_5 (goodCons p13 g9_13 (goodCons p427860781 g9_427860781 (goodNil 9))))

private theorem g10_25856233373 : Good 10 25856233373 :=
  goodFactors [13, 1919837519] (by decide +kernel) (goodCons p13 g9_13 (goodCons p1919837519 g9_1919837519 (goodNil 9)))

private theorem g10_34363769771 : Good 10 34363769771 :=
  goodFactors [5, 11475979469] (by decide +kernel) (goodCons p5 g9_5 (goodCons p11475979469 g9_11475979469 (goodNil 9)))

private theorem g10_48366777293 : Good 10 48366777293 :=
  goodFactors [5, 9653249033] (by decide +kernel) (goodCons p5 g9_5 (goodCons p9653249033 g9_9653249033 (goodNil 9)))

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

private theorem g11_71 : Good 11 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 11

private theorem g11_1249 : Good 11 1249 :=
  goodFactors [23, 47] (by decide +kernel) (goodCons p23 g10_23 (goodCons p47 g10_47 (goodNil 10)))

private theorem g11_1409 : Good 11 1409 :=
  goodFactors [17, 61] (by decide +kernel) (goodCons p17 g10_17 (goodCons p61 g10_61 (goodNil 10)))

private theorem g11_1823 : Good 11 1823 :=
  goodFactors [11, 181] (by decide +kernel) (goodCons p11 g10_11 (goodCons p181 g10_181 (goodNil 10)))

private theorem g11_2083 : Good 11 2083 :=
  goodBase (base_of_rev_prime p2083 ((show revbits 2083 = 3137 from by decide +kernel).symm ▸ p3137)) 11

private theorem g11_2269 : Good 11 2269 :=
  goodFactors [41, 73] (by decide +kernel) (goodCons p41 g10_41 (goodCons p73 g10_73 (goodNil 10)))

private theorem g11_4493 : Good 11 4493 :=
  goodFactors [13, 19, 23] (by decide +kernel) (goodCons p13 g10_13 (goodCons p19 g10_19 (goodCons p23 g10_23 (goodNil 10))))

private theorem g11_4657 : Good 11 4657 :=
  goodFactors [67, 67] (by decide +kernel) (goodCons p67 g10_67 (goodCons p67 g10_67 (goodNil 10)))

private theorem g11_5419 : Good 11 5419 :=
  goodFactors [5, 1361] (by decide +kernel) (goodCons p5 g10_5 (goodCons p1361 g10_1361 (goodNil 10)))

private theorem g11_7019 : Good 11 7019 :=
  goodFactors [5, 5, 5, 5, 11] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5 g10_5 (goodCons p5 g10_5 (goodCons p5 g10_5 (goodCons p11 g10_11 (goodNil 10))))))

private theorem g11_9011 : Good 11 9011 :=
  goodFactors [5, 2621] (by decide +kernel) (goodCons p5 g10_5 (goodCons p2621 g10_2621 (goodNil 10)))

private theorem g11_9941 : Good 11 9941 :=
  goodFactors [7, 1567] (by decide +kernel) (goodCons p7 g10_7 (goodCons p1567 g10_1567 (goodNil 10)))

private theorem g11_10487 : Good 11 10487 :=
  goodFactors [11, 13, 107] (by decide +kernel) (goodCons p11 g10_11 (goodCons p13 g10_13 (goodCons p107 g10_107 (goodNil 10))))

private theorem g11_14401 : Good 11 14401 :=
  goodFactors [11, 757] (by decide +kernel) (goodCons p11 g10_11 (goodCons p757 g10_757 (goodNil 10)))

private theorem g11_15937 : Good 11 15937 :=
  goodFactors [7, 1193] (by decide +kernel) (goodCons p7 g10_7 (goodCons p1193 g10_1193 (goodNil 10)))

private theorem g11_17333 : Good 11 17333 :=
  goodFactors [23, 967] (by decide +kernel) (goodCons p23 g10_23 (goodCons p967 g10_967 (goodNil 10)))

private theorem g11_22807 : Good 11 22807 :=
  goodFactors [19, 1567] (by decide +kernel) (goodCons p19 g10_19 (goodCons p1567 g10_1567 (goodNil 10)))

private theorem g11_23827 : Good 11 23827 :=
  goodBase (base_of_rev_prime p23827 ((show revbits 23827 = 25693 from by decide +kernel).symm ▸ p25693)) 11

private theorem g11_27691 : Good 11 27691 :=
  goodFactors [23, 1181] (by decide +kernel) (goodCons p23 g10_23 (goodCons p1181 g10_1181 (goodNil 10)))

private theorem g11_36061 : Good 11 36061 :=
  goodFactors [173, 277] (by decide +kernel) (goodCons p173 g10_173 (goodCons p277 g10_277 (goodNil 10)))

private theorem g11_38447 : Good 11 38447 :=
  goodFactors [13, 4813] (by decide +kernel) (goodCons p13 g10_13 (goodCons p4813 g10_4813 (goodNil 10)))

private theorem g11_39161 : Good 11 39161 :=
  goodFactors [13, 13, 241] (by decide +kernel) (goodCons p13 g10_13 (goodCons p13 g10_13 (goodCons p241 g10_241 (goodNil 10))))

private theorem g11_78517 : Good 11 78517 :=
  goodBase (base_of_rev_prime p78517 ((show revbits 78517 = 88729 from by decide +kernel).symm ▸ p88729)) 11

private theorem g11_92413 : Good 11 92413 :=
  goodFactors [227, 431] (by decide +kernel) (goodCons p227 g10_227 (goodCons p431 g10_431 (goodNil 10)))

private theorem g11_98849 : Good 11 98849 :=
  goodFactors [5, 29, 467] (by decide +kernel) (goodCons p5 g10_5 (goodCons p29 g10_29 (goodCons p467 g10_467 (goodNil 10))))

private theorem g11_103421 : Good 11 103421 :=
  goodFactors [5, 41, 479] (by decide +kernel) (goodCons p5 g10_5 (goodCons p41 g10_41 (goodCons p479 g10_479 (goodNil 10))))

private theorem g11_122011 : Good 11 122011 :=
  goodFactors [7, 15889] (by decide +kernel) (goodCons p7 g10_7 (goodCons p15889 g10_15889 (goodNil 10)))

private theorem g11_132707 : Good 11 132707 :=
  goodFactors [11, 59, 313] (by decide +kernel) (goodCons p11 g10_11 (goodCons p59 g10_59 (goodCons p313 g10_313 (goodNil 10))))

private theorem g11_136399 : Good 11 136399 :=
  goodFactors [41, 6073] (by decide +kernel) (goodCons p41 g10_41 (goodCons p6073 g10_6073 (goodNil 10)))

private theorem g11_151289 : Good 11 151289 :=
  goodFactors [11, 14843] (by decide +kernel) (goodCons p11 g10_11 (goodCons p14843 g10_14843 (goodNil 10)))

private theorem g11_164239 : Good 11 164239 :=
  goodBase (base_of_rev_prime p164239 ((show revbits 164239 = 247301 from by decide +kernel).symm ▸ p247301)) 11

private theorem g11_175837 : Good 11 175837 :=
  goodFactors [19, 10103] (by decide +kernel) (goodCons p19 g10_19 (goodCons p10103 g10_10103 (goodNil 10)))

private theorem g11_195817 : Good 11 195817 :=
  goodBase (base_of_rev_prime p195817 ((show revbits 195817 = 154877 from by decide +kernel).symm ▸ p154877)) 11

private theorem g11_249397 : Good 11 249397 :=
  goodBase (base_of_rev_prime p249397 ((show revbits 249397 = 176591 from by decide +kernel).symm ▸ p176591)) 11

private theorem g11_323233 : Good 11 323233 :=
  goodFactors [157, 1741] (by decide +kernel) (goodCons p157 g10_157 (goodCons p1741 g10_1741 (goodNil 10)))

private theorem g11_326737 : Good 11 326737 :=
  goodFactors [7, 11, 3677] (by decide +kernel) (goodCons p7 g10_7 (goodCons p11 g10_11 (goodCons p3677 g10_3677 (goodNil 10))))

private theorem g11_333737 : Good 11 333737 :=
  goodFactors [7, 61, 719] (by decide +kernel) (goodCons p7 g10_7 (goodCons p61 g10_61 (goodCons p719 g10_719 (goodNil 10))))

private theorem g11_349553 : Good 11 349553 :=
  goodBase (base_of_rev_prime p349553 ((show revbits 349553 = 292181 from by decide +kernel).symm ▸ p292181)) 11

private theorem g11_525101 : Good 11 525101 :=
  goodFactors [151, 4903] (by decide +kernel) (goodCons p151 g10_151 (goodCons p4903 g10_4903 (goodNil 10)))

private theorem g11_531173 : Good 11 531173 :=
  goodFactors [31, 22111] (by decide +kernel) (goodCons p31 g10_31 (goodCons p22111 g10_22111 (goodNil 10)))

private theorem g11_774629 : Good 11 774629 :=
  goodBase (base_of_rev_prime p774629 ((show revbits 774629 = 686269 from by decide +kernel).symm ▸ p686269)) 11

private theorem g11_1063201 : Good 11 1063201 :=
  goodFactors [7, 155191] (by decide +kernel) (goodCons p7 g10_7 (goodCons p155191 g10_155191 (goodNil 10)))

private theorem g11_1068247 : Good 11 1068247 :=
  goodBase (base_of_rev_prime p1068247 ((show revbits 1068247 = 1926721 from by decide +kernel).symm ▸ p1926721)) 11

private theorem g11_1181573 : Good 11 1181573 :=
  goodBase (base_of_rev_prime p1181573 ((show revbits 1181573 = 1326089 from by decide +kernel).symm ▸ p1326089)) 11

private theorem g11_1301057 : Good 11 1301057 :=
  goodFactors [53, 20149] (by decide +kernel) (goodCons p53 g10_53 (goodCons p20149 g10_20149 (goodNil 10)))

private theorem g11_1444633 : Good 11 1444633 :=
  goodFactors [19, 41, 1607] (by decide +kernel) (goodCons p19 g10_19 (goodCons p41 g10_41 (goodCons p1607 g10_1607 (goodNil 10))))

private theorem g11_1767959 : Good 11 1767959 :=
  goodFactors [5, 23, 16553] (by decide +kernel) (goodCons p5 g10_5 (goodCons p23 g10_23 (goodCons p16553 g10_16553 (goodNil 10))))

private theorem g11_1786727 : Good 11 1786727 :=
  goodFactors [5, 13, 127, 229] (by decide +kernel) (goodCons p5 g10_5 (goodCons p13 g10_13 (goodCons p127 g10_127 (goodCons p229 g10_229 (goodNil 10)))))

private theorem g11_1915481 : Good 11 1915481 :=
  goodFactors [5, 47, 5381] (by decide +kernel) (goodCons p5 g10_5 (goodCons p47 g10_47 (goodCons p5381 g10_5381 (goodNil 10))))

private theorem g11_1931723 : Good 11 1931723 :=
  goodFactors [29, 59779] (by decide +kernel) (goodCons p29 g10_29 (goodCons p59779 g10_59779 (goodNil 10)))

private theorem g11_2470333 : Good 11 2470333 :=
  goodFactors [7, 11, 53, 761] (by decide +kernel) (goodCons p7 g10_7 (goodCons p11 g10_11 (goodCons p53 g10_53 (goodCons p761 g10_761 (goodNil 10)))))

private theorem g11_2907623 : Good 11 2907623 :=
  goodBase (base_of_rev_prime p2907623 ((show revbits 2907623 = 3796621 from by decide +kernel).symm ▸ p3796621)) 11

private theorem g11_3780499 : Good 11 3780499 :=
  goodFactors [13, 359, 709] (by decide +kernel) (goodCons p13 g10_13 (goodCons p359 g10_359 (goodCons p709 g10_709 (goodNil 10))))

private theorem g11_4363927 : Good 11 4363927 :=
  goodFactors [7, 331, 3301] (by decide +kernel) (goodCons p7 g10_7 (goodCons p331 g10_331 (goodCons p3301 g10_3301 (goodNil 10))))

private theorem g11_4418627 : Good 11 4418627 :=
  goodFactors [7, 17, 53479] (by decide +kernel) (goodCons p7 g10_7 (goodCons p17 g10_17 (goodCons p53479 g10_53479 (goodNil 10))))

private theorem g11_5747701 : Good 11 5747701 :=
  goodFactors [179, 32183] (by decide +kernel) (goodCons p179 g10_179 (goodCons p32183 g10_32183 (goodNil 10)))

private theorem g11_6538771 : Good 11 6538771 :=
  goodFactors [7, 938053] (by decide +kernel) (goodCons p7 g10_7 (goodCons p938053 g10_938053 (goodNil 10)))

private theorem g11_7760021 : Good 11 7760021 :=
  goodFactors [257, 21559] (by decide +kernel) (goodCons p257 g10_257 (goodCons p21559 g10_21559 (goodNil 10)))

private theorem g11_9994337 : Good 11 9994337 :=
  goodFactors [5, 43, 40847] (by decide +kernel) (goodCons p5 g10_5 (goodCons p43 g10_43 (goodCons p40847 g10_40847 (goodNil 10))))

private theorem g11_14260277 : Good 11 14260277 :=
  goodFactors [37, 304831] (by decide +kernel) (goodCons p37 g10_37 (goodCons p304831 g10_304831 (goodNil 10)))

private theorem g11_14669489 : Good 11 14669489 :=
  goodFactors [19, 641, 761] (by decide +kernel) (goodCons p19 g10_19 (goodCons p641 g10_641 (goodCons p761 g10_761 (goodNil 10))))

private theorem g11_18155407 : Good 11 18155407 :=
  goodBase (base_of_rev_prime p18155407 ((show revbits 18155407 = 31703377 from by decide +kernel).symm ▸ p31703377)) 11

private theorem g11_25034101 : Good 11 25034101 :=
  goodFactors [199, 115099] (by decide +kernel) (goodCons p199 g10_199 (goodCons p115099 g10_115099 (goodNil 10)))

private theorem g11_25504379 : Good 11 25504379 :=
  goodFactors [5, 7, 17, 17, 43, 67] (by decide +kernel) (goodCons p5 g10_5 (goodCons p7 g10_7 (goodCons p17 g10_17 (goodCons p17 g10_17 (goodCons p43 g10_43 (goodCons p67 g10_67 (goodNil 10)))))))

private theorem g11_31512307 : Good 11 31512307 :=
  goodBase (base_of_rev_prime p31512307 ((show revbits 31512307 = 27186703 from by decide +kernel).symm ▸ p27186703)) 11

private theorem g11_32695231 : Good 11 32695231 :=
  goodFactors [11, 11, 47, 5849] (by decide +kernel) (goodCons p11 g10_11 (goodCons p11 g10_11 (goodCons p47 g10_47 (goodCons p5849 g10_5849 (goodNil 10)))))

private theorem g11_64802593 : Good 11 64802593 :=
  goodFactors [359, 97081] (by decide +kernel) (goodCons p359 g10_359 (goodCons p97081 g10_97081 (goodNil 10)))

private theorem g11_78797779 : Good 11 78797779 :=
  goodFactors [5, 3329, 6421] (by decide +kernel) (goodCons p5 g10_5 (goodCons p3329 g10_3329 (goodCons p6421 g10_6421 (goodNil 10))))

private theorem g11_81456863 : Good 11 81456863 :=
  goodFactors [17, 7755337] (by decide +kernel) (goodCons p17 g10_17 (goodCons p7755337 g10_7755337 (goodNil 10)))

private theorem g11_34450888357 : Good 11 34450888357 :=
  goodFactors [7, 6343504823] (by decide +kernel) (goodCons p7 g10_7 (goodCons p6343504823 g10_6343504823 (goodNil 10)))

private theorem g11_40269441497 : Good 11 40269441497 :=
  goodFactors [5, 8353267733] (by decide +kernel) (goodCons p5 g10_5 (goodCons p8353267733 g10_8353267733 (goodNil 10)))

private theorem g11_44818396979 : Good 11 44818396979 :=
  goodFactors [11, 5000971343] (by decide +kernel) (goodCons p11 g10_11 (goodCons p5000971343 g10_5000971343 (goodNil 10)))

private theorem g11_48918041677 : Good 11 48918041677 :=
  goodFactors [7, 6831995627] (by decide +kernel) (goodCons p7 g10_7 (goodCons p6831995627 g10_6831995627 (goodNil 10)))

private theorem g11_69860225623 : Good 11 69860225623 :=
  goodFactors [23, 5469235559] (by decide +kernel) (goodCons p23 g10_23 (goodCons p5469235559 g10_5469235559 (goodNil 10)))

private theorem g11_72197624423 : Good 11 72197624423 :=
  goodFactors [5, 42937, 575893] (by decide +kernel) (goodCons p5 g10_5 (goodCons p42937 g10_42937 (goodCons p575893 g10_575893 (goodNil 10))))

private theorem g11_73249878799 : Good 11 73249878799 :=
  goodFactors [5, 25856233373] (by decide +kernel) (goodCons p5 g10_5 (goodCons p25856233373 g10_25856233373 (goodNil 10)))

private theorem g11_74846438963 : Good 11 74846438963 :=
  goodFactors [11, 9974874643] (by decide +kernel) (goodCons p11 g10_11 (goodCons p9974874643 g10_9974874643 (goodNil 10)))

private theorem g11_74929712849 : Good 11 74929712849 :=
  goodFactors [5, 17431, 859051] (by decide +kernel) (goodCons p5 g10_5 (goodCons p17431 g10_17431 (goodCons p859051 g10_859051 (goodNil 10))))

private theorem g11_83571090553 : Good 11 83571090553 :=
  goodFactors [5, 8863, 1915931] (by decide +kernel) (goodCons p5 g10_5 (goodCons p8863 g10_8863 (goodCons p1915931 g10_1915931 (goodNil 10))))

private theorem g11_85751878819 : Good 11 85751878819 :=
  goodFactors [7, 15122166271] (by decide +kernel) (goodCons p7 g10_7 (goodCons p15122166271 g10_15122166271 (goodNil 10)))

private theorem g11_94903422683 : Good 11 94903422683 :=
  goodFactors [7, 16830830411] (by decide +kernel) (goodCons p7 g10_7 (goodCons p16830830411 g10_16830830411 (goodNil 10)))

private theorem g11_107599148999 : Good 11 107599148999 :=
  goodFactors [13, 9412839071] (by decide +kernel) (goodCons p13 g10_13 (goodCons p9412839071 g10_9412839071 (goodNil 10)))

private theorem g11_107871365669 : Good 11 107871365669 :=
  goodFactors [5, 17645551159] (by decide +kernel) (goodCons p5 g10_5 (goodCons p17645551159 g10_17645551159 (goodNil 10)))

private theorem g11_119789544013 : Good 11 119789544013 :=
  goodFactors [5, 16603, 1152941] (by decide +kernel) (goodCons p5 g10_5 (goodCons p16603 g10_16603 (goodCons p1152941 g10_1152941 (goodNil 10))))

private theorem g11_132674782211 : Good 11 132674782211 :=
  goodFactors [5, 20629710691] (by decide +kernel) (goodCons p5 g10_5 (goodCons p20629710691 g10_20629710691 (goodNil 10)))

private theorem g11_134364715279 : Good 11 134364715279 :=
  goodFactors [11, 11743147901] (by decide +kernel) (goodCons p11 g10_11 (goodCons p11743147901 g10_11743147901 (goodNil 10)))

private theorem g11_138253540487 : Good 11 138253540487 :=
  goodFactors [5, 48366777293] (by decide +kernel) (goodCons p5 g10_5 (goodCons p48366777293 g10_48366777293 (goodNil 10)))

private theorem g11_141142010407 : Good 11 141142010407 :=
  goodFactors [31, 18329, 431479] (by decide +kernel) (goodCons p31 g10_31 (goodCons p18329 g10_18329 (goodCons p431479 g10_431479 (goodNil 10))))

private theorem g11_148654851997 : Good 11 148654851997 :=
  goodFactors [5, 5, 7, 3881, 293863] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5 g10_5 (goodCons p7 g10_7 (goodCons p3881 g10_3881 (goodCons p293863 g10_293863 (goodNil 10))))))

private theorem g11_149129497603 : Good 11 149129497603 :=
  goodFactors [11, 18760721299] (by decide +kernel) (goodCons p11 g10_11 (goodCons p18760721299 g10_18760721299 (goodNil 10)))

private theorem g11_166597112713 : Good 11 166597112713 :=
  goodFactors [7, 1123, 19914773] (by decide +kernel) (goodCons p7 g10_7 (goodCons p1123 g10_1123 (goodCons p19914773 g10_19914773 (goodNil 10))))

private theorem g11_172745187541 : Good 11 172745187541 :=
  goodFactors [7, 24611, 1065937] (by decide +kernel) (goodCons p7 g10_7 (goodCons p24611 g10_24611 (goodCons p1065937 g10_1065937 (goodNil 10))))

private theorem g11_177557726713 : Good 11 177557726713 :=
  goodFactors [7, 24489798899] (by decide +kernel) (goodCons p7 g10_7 (goodCons p24489798899 g10_24489798899 (goodNil 10)))

private theorem g11_192674262457 : Good 11 192674262457 :=
  goodFactors [11, 15395339143] (by decide +kernel) (goodCons p11 g10_11 (goodCons p15395339143 g10_15395339143 (goodNil 10)))

private theorem g11_194990923783 : Good 11 194990923783 :=
  goodFactors [7, 34363769771] (by decide +kernel) (goodCons p7 g10_7 (goodCons p34363769771 g10_34363769771 (goodNil 10)))

private theorem g11_200148572989 : Good 11 200148572989 :=
  goodFactors [5, 86171, 470651] (by decide +kernel) (goodCons p5 g10_5 (goodCons p86171 g10_86171 (goodCons p470651 g10_470651 (goodNil 10))))

private theorem g11_206478929849 : Good 11 206478929849 :=
  goodFactors [7, 36497, 663893] (by decide +kernel) (goodCons p7 g10_7 (goodCons p36497 g10_36497 (goodCons p663893 g10_663893 (goodNil 10))))

private theorem g11_209132894137 : Good 11 209132894137 :=
  goodFactors [17, 9974874643] (by decide +kernel) (goodCons p17 g10_17 (goodCons p9974874643 g10_9974874643 (goodNil 10)))

private theorem g11_219384633437 : Good 11 219384633437 :=
  goodFactors [7, 1429, 19977313] (by decide +kernel) (goodCons p7 g10_7 (goodCons p1429 g10_1429 (goodCons p19977313 g10_19977313 (goodNil 10))))

private theorem g12_108026090093 : Good 12 108026090093 :=
  goodFactors [7, 92413, 151289] (by decide +kernel) (goodCons p7 g11_7 (goodCons p92413 g11_92413 (goodCons p151289 g11_151289 (goodNil 11))))

private theorem g12_140934666253 : Good 12 140934666253 :=
  goodFactors [5, 2083, 18155407] (by decide +kernel) (goodCons p5 g11_5 (goodCons p2083 g11_2083 (goodCons p18155407 g11_18155407 (goodNil 11))))

private theorem g12_237535678771 : Good 12 237535678771 :=
  goodFactors [5, 9941, 4418627] (by decide +kernel) (goodCons p5 g11_5 (goodCons p9941 g11_9941 (goodCons p4418627 g11_4418627 (goodNil 11))))

private theorem g12_288078613831 : Good 12 288078613831 :=
  goodFactors [7, 15937, 4363927] (by decide +kernel) (goodCons p7 g11_7 (goodCons p15937 g11_15937 (goodCons p4363927 g11_4363927 (goodNil 11))))

private theorem g12_302457307391 : Good 12 302457307391 :=
  goodFactors [13, 23827, 1767959] (by decide +kernel) (goodCons p13 g11_13 (goodCons p23827 g11_23827 (goodCons p1767959 g11_1767959 (goodNil 11))))

private theorem g12_313333821637 : Good 12 313333821637 :=
  goodFactors [7, 38447, 1301057] (by decide +kernel) (goodCons p7 g11_7 (goodCons p38447 g11_38447 (goodCons p1301057 g11_1301057 (goodNil 11))))

private theorem g12_337760621791 : Good 12 337760621791 :=
  goodFactors [5, 107871365669] (by decide +kernel) (goodCons p5 g11_5 (goodCons p107871365669 g11_107871365669 (goodNil 11)))

private theorem g12_343660717007 : Good 12 343660717007 :=
  goodFactors [13, 40269441497] (by decide +kernel) (goodCons p13 g11_13 (goodCons p40269441497 g11_40269441497 (goodNil 11)))

private theorem g12_343690235453 : Good 12 343690235453 :=
  goodFactors [5, 1249, 64802593] (by decide +kernel) (goodCons p5 g11_5 (goodCons p1249 g11_1249 (goodCons p64802593 g11_64802593 (goodNil 11))))

private theorem g12_357040580681 : Good 12 357040580681 :=
  goodFactors [7, 44818396979] (by decide +kernel) (goodCons p7 g11_7 (goodCons p44818396979 g11_44818396979 (goodNil 11)))

private theorem g12_358264676303 : Good 12 358264676303 :=
  goodFactors [7, 74846438963] (by decide +kernel) (goodCons p7 g11_7 (goodCons p74846438963 g11_74846438963 (goodNil 11)))

private theorem g12_361505599093 : Good 12 361505599093 :=
  goodFactors [5, 74929712849] (by decide +kernel) (goodCons p5 g11_5 (goodCons p74929712849 g11_74929712849 (goodNil 11)))

private theorem g12_400338069827 : Good 12 400338069827 :=
  goodFactors [5, 83571090553] (by decide +kernel) (goodCons p5 g11_5 (goodCons p83571090553 g11_83571090553 (goodNil 11)))

private theorem g12_404459411767 : Good 12 404459411767 :=
  goodFactors [19, 1823, 14669489] (by decide +kernel) (goodCons p19 g11_19 (goodCons p1823 g11_1823 (goodCons p14669489 g11_14669489 (goodNil 11))))

private theorem g12_453088260437 : Good 12 453088260437 :=
  goodFactors [5, 73249878799] (by decide +kernel) (goodCons p5 g11_5 (goodCons p73249878799 g11_73249878799 (goodNil 11)))

private theorem g12_499148457007 : Good 12 499148457007 :=
  goodFactors [5, 36061, 2907623] (by decide +kernel) (goodCons p5 g11_5 (goodCons p36061 g11_36061 (goodCons p2907623 g11_2907623 (goodNil 11))))

private theorem g12_516214910339 : Good 12 516214910339 :=
  goodFactors [11, 2083, 18155407] (by decide +kernel) (goodCons p11 g11_11 (goodCons p2083 g11_2083 (goodCons p18155407 g11_18155407 (goodNil 11))))

private theorem g12_553044867547 : Good 12 553044867547 :=
  goodFactors [11, 85751878819] (by decide +kernel) (goodCons p11 g11_11 (goodCons p85751878819 g11_85751878819 (goodNil 11)))

private theorem g12_557658418897 : Good 12 557658418897 :=
  goodFactors [5, 119789544013] (by decide +kernel) (goodCons p5 g11_5 (goodCons p119789544013 g11_119789544013 (goodNil 11)))

private theorem g12_570474866957 : Good 12 570474866957 :=
  goodFactors [5, 195817, 774629] (by decide +kernel) (goodCons p5 g11_5 (goodCons p195817 g11_195817 (goodCons p774629 g11_774629 (goodNil 11))))

private theorem g12_585803329717 : Good 12 585803329717 :=
  goodFactors [5, 148654851997] (by decide +kernel) (goodCons p5 g11_5 (goodCons p148654851997 g11_148654851997 (goodNil 11)))

private theorem g12_599633274623 : Good 12 599633274623 :=
  goodFactors [5, 219384633437] (by decide +kernel) (goodCons p5 g11_5 (goodCons p219384633437 g11_219384633437 (goodNil 11)))

private theorem g12_601601015959 : Good 12 601601015959 :=
  goodFactors [5, 200148572989] (by decide +kernel) (goodCons p5 g11_5 (goodCons p200148572989 g11_200148572989 (goodNil 11)))

private theorem g12_606916996951 : Good 12 606916996951 :=
  goodFactors [7, 122011, 1181573] (by decide +kernel) (goodCons p7 g11_7 (goodCons p122011 g11_122011 (goodCons p1181573 g11_1181573 (goodNil 11))))

private theorem g12_607910841583 : Good 12 607910841583 :=
  goodFactors [7, 78517, 1931723] (by decide +kernel) (goodCons p7 g11_7 (goodCons p78517 g11_78517 (goodCons p1931723 g11_1931723 (goodNil 11))))

private theorem g12_611508271861 : Good 12 611508271861 :=
  goodFactors [7, 107599148999] (by decide +kernel) (goodCons p7 g11_7 (goodCons p107599148999 g11_107599148999 (goodNil 11)))

private theorem g12_613063509403 : Good 12 613063509403 :=
  goodFactors [5, 175837, 1063201] (by decide +kernel) (goodCons p5 g11_5 (goodCons p175837 g11_175837 (goodCons p1063201 g11_1063201 (goodNil 11))))

private theorem g12_613596739787 : Good 12 613596739787 :=
  goodFactors [5, 7, 10487, 2470333] (by decide +kernel) (goodCons p5 g11_5 (goodCons p7 g11_7 (goodCons p10487 g11_10487 (goodCons p2470333 g11_2470333 (goodNil 11)))))

private theorem g12_624926407093 : Good 12 624926407093 :=
  goodFactors [5, 22807, 6538771] (by decide +kernel) (goodCons p5 g11_5 (goodCons p22807 g11_22807 (goodCons p6538771 g11_6538771 (goodNil 11))))

private theorem g12_627428610131 : Good 12 627428610131 :=
  goodFactors [5, 326737, 531173] (by decide +kernel) (goodCons p5 g11_5 (goodCons p326737 g11_326737 (goodCons p531173 g11_531173 (goodNil 11))))

private theorem g12_631829264743 : Good 12 631829264743 :=
  goodFactors [5, 103421, 1915481] (by decide +kernel) (goodCons p5 g11_5 (goodCons p103421 g11_103421 (goodCons p1915481 g11_1915481 (goodNil 11))))

private theorem g12_636322601107 : Good 12 636322601107 :=
  goodFactors [5, 172745187541] (by decide +kernel) (goodCons p5 g11_5 (goodCons p172745187541 g11_172745187541 (goodNil 11)))

private theorem g12_647568158927 : Good 12 647568158927 :=
  goodFactors [11, 94903422683] (by decide +kernel) (goodCons p11 g11_11 (goodCons p94903422683 g11_94903422683 (goodNil 11)))

private theorem g12_648031774457 : Good 12 648031774457 :=
  goodFactors [17, 40269441497] (by decide +kernel) (goodCons p17 g11_17 (goodCons p40269441497 g11_40269441497 (goodNil 11)))

private theorem g12_648402354011 : Good 12 648402354011 :=
  goodFactors [7, 134364715279] (by decide +kernel) (goodCons p7 g11_7 (goodCons p134364715279 g11_134364715279 (goodNil 11)))

private theorem g12_650148083339 : Good 12 650148083339 :=
  goodFactors [7, 9011, 14260277] (by decide +kernel) (goodCons p7 g11_7 (goodCons p9011 g11_9011 (goodCons p14260277 g11_14260277 (goodNil 11))))

private theorem g12_659421622493 : Good 12 659421622493 :=
  goodFactors [7, 1409, 81456863] (by decide +kernel) (goodCons p7 g11_7 (goodCons p1409 g11_1409 (goodCons p81456863 g11_81456863 (goodNil 11))))

private theorem g12_707740594661 : Good 12 707740594661 :=
  goodFactors [5, 14401, 9994337] (by decide +kernel) (goodCons p5 g11_5 (goodCons p14401 g11_14401 (goodCons p9994337 g11_9994337 (goodNil 11))))

private theorem g12_714500396791 : Good 12 714500396791 :=
  goodFactors [7, 4493, 32695231] (by decide +kernel) (goodCons p7 g11_7 (goodCons p4493 g11_4493 (goodCons p32695231 g11_32695231 (goodNil 11))))

private theorem g12_722279444687 : Good 12 722279444687 :=
  goodFactors [7, 149129497603] (by decide +kernel) (goodCons p7 g11_7 (goodCons p149129497603 g11_149129497603 (goodNil 11)))

private theorem g12_722525240347 : Good 12 722525240347 :=
  goodFactors [7, 132674782211] (by decide +kernel) (goodCons p7 g11_7 (goodCons p132674782211 g11_132674782211 (goodNil 11)))

private theorem g12_728430048503 : Good 12 728430048503 :=
  goodFactors [7, 4657, 31512307] (by decide +kernel) (goodCons p7 g11_7 (goodCons p4657 g11_4657 (goodCons p31512307 g11_31512307 (goodNil 11))))

private theorem g12_756094590767 : Good 12 756094590767 :=
  goodFactors [13, 1249, 64802593] (by decide +kernel) (goodCons p13 g11_13 (goodCons p1249 g11_1249 (goodCons p64802593 g11_64802593 (goodNil 11))))

private theorem g12_756540073483 : Good 12 756540073483 :=
  goodFactors [5, 7019, 25504379] (by decide +kernel) (goodCons p5 g11_5 (goodCons p7019 g11_7019 (goodCons p25504379 g11_25504379 (goodNil 11))))

private theorem g12_779552526211 : Good 12 779552526211 :=
  goodFactors [5, 166597112713] (by decide +kernel) (goodCons p5 g11_5 (goodCons p166597112713 g11_166597112713 (goodNil 11)))

private theorem g12_782634262093 : Good 12 782634262093 :=
  goodFactors [11, 132707, 525101] (by decide +kernel) (goodCons p11 g11_11 (goodCons p132707 g11_132707 (goodCons p525101 g11_525101 (goodNil 11))))

private theorem g12_783056508701 : Good 12 783056508701 :=
  goodFactors [11, 72197624423] (by decide +kernel) (goodCons p11 g11_11 (goodCons p72197624423 g11_72197624423 (goodNil 11)))

private theorem g12_792874056067 : Good 12 792874056067 :=
  goodFactors [17, 48918041677] (by decide +kernel) (goodCons p17 g11_17 (goodCons p48918041677 g11_48918041677 (goodNil 11)))

private theorem g12_795204825607 : Good 12 795204825607 :=
  goodFactors [5, 192674262457] (by decide +kernel) (goodCons p5 g11_5 (goodCons p192674262457 g11_192674262457 (goodNil 11)))

private theorem g12_796341989071 : Good 12 796341989071 :=
  goodFactors [5, 209132894137] (by decide +kernel) (goodCons p5 g11_5 (goodCons p209132894137 g11_209132894137 (goodNil 11)))

private theorem g12_796517333519 : Good 12 796517333519 :=
  goodFactors [5, 206478929849] (by decide +kernel) (goodCons p5 g11_5 (goodCons p206478929849 g11_206478929849 (goodNil 11)))

private theorem g12_805419504271 : Good 12 805419504271 :=
  goodFactors [7, 39161, 3780499] (by decide +kernel) (goodCons p7 g11_7 (goodCons p39161 g11_39161 (goodCons p3780499 g11_3780499 (goodNil 11))))

private theorem g12_806359805299 : Good 12 806359805299 :=
  goodFactors [5, 177557726713] (by decide +kernel) (goodCons p5 g11_5 (goodCons p177557726713 g11_177557726713 (goodNil 11)))

private theorem g12_814119561529 : Good 12 814119561529 :=
  goodFactors [5, 17333, 7760021] (by decide +kernel) (goodCons p5 g11_5 (goodCons p17333 g11_17333 (goodCons p7760021 g11_7760021 (goodNil 11))))

private theorem g12_814290032461 : Good 12 814290032461 :=
  goodFactors [11, 69860225623] (by decide +kernel) (goodCons p11 g11_11 (goodCons p69860225623 g11_69860225623 (goodNil 11)))

private theorem g12_820110294067 : Good 12 820110294067 :=
  goodFactors [5, 164239, 1068247] (by decide +kernel) (goodCons p5 g11_5 (goodCons p164239 g11_164239 (goodCons p1068247 g11_1068247 (goodNil 11))))

private theorem g12_820668068833 : Good 12 820668068833 :=
  goodFactors [5, 333737, 349553] (by decide +kernel) (goodCons p5 g11_5 (goodCons p333737 g11_333737 (goodCons p349553 g11_349553 (goodNil 11))))

private theorem g12_834752722873 : Good 12 834752722873 :=
  goodFactors [5, 5419, 25034101] (by decide +kernel) (goodCons p5 g11_5 (goodCons p5419 g11_5419 (goodCons p25034101 g11_25034101 (goodNil 11))))

private theorem g12_838778614309 : Good 12 838778614309 :=
  goodFactors [5, 141142010407] (by decide +kernel) (goodCons p5 g11_5 (goodCons p141142010407 g11_141142010407 (goodNil 11)))

private theorem g12_839515280029 : Good 12 839515280029 :=
  goodFactors [5, 27691, 5747701] (by decide +kernel) (goodCons p5 g11_5 (goodCons p27691 g11_27691 (goodCons p5747701 g11_5747701 (goodNil 11))))

private theorem g12_839849354251 : Good 12 839849354251 :=
  goodFactors [5, 2269, 78797779] (by decide +kernel) (goodCons p5 g11_5 (goodCons p2269 g11_2269 (goodCons p78797779 g11_78797779 (goodNil 11))))

private theorem g12_841936011079 : Good 12 841936011079 :=
  goodFactors [5, 194990923783] (by decide +kernel) (goodCons p5 g11_5 (goodCons p194990923783 g11_194990923783 (goodNil 11)))

private theorem g12_847989919493 : Good 12 847989919493 :=
  goodFactors [5, 138253540487] (by decide +kernel) (goodCons p5 g11_5 (goodCons p138253540487 g11_138253540487 (goodNil 11)))

private theorem g12_854415235507 : Good 12 854415235507 :=
  goodFactors [5, 98849, 1786727] (by decide +kernel) (goodCons p5 g11_5 (goodCons p98849 g11_98849 (goodCons p1786727 g11_1786727 (goodNil 11))))

private theorem g12_860158830247 : Good 12 860158830247 :=
  goodFactors [5, 136399, 1444633] (by decide +kernel) (goodCons p5 g11_5 (goodCons p136399 g11_136399 (goodCons p1444633 g11_1444633 (goodNil 11))))

private theorem g12_864675858733 : Good 12 864675858733 :=
  goodFactors [29, 1823, 14669489] (by decide +kernel) (goodCons p29 g11_29 (goodCons p1823 g11_1823 (goodCons p14669489 g11_14669489 (goodNil 11))))

private theorem g12_870494324417 : Good 12 870494324417 :=
  goodFactors [7, 249397, 323233] (by decide +kernel) (goodCons p7 g11_7 (goodCons p249397 g11_249397 (goodCons p323233 g11_323233 (goodNil 11))))

private theorem g12_872191835677 : Good 12 872191835677 :=
  goodFactors [23, 34450888357] (by decide +kernel) (goodCons p23 g11_23 (goodCons p34450888357 g11_34450888357 (goodNil 11)))

private theorem g12_874262264039 : Good 12 874262264039 :=
  goodFactors [71, 92413, 151289] (by decide +kernel) (goodCons p71 g11_71 (goodCons p92413 g11_92413 (goodCons p151289 g11_151289 (goodNil 11))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index13.leaf p = true) : Good 12 p := by
  have hmem : p ∈ A235146Index13.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index13.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g12_108026090093
  · have h := (Nat.dvd_prime hp).mp (show 6089 ∣ 113842909343 from ⟨18696487, rfl⟩)
    omega
  · exact g12_140934666253
  · have h := (Nat.dvd_prime hp).mp (show 1741 ∣ 178973530811 from ⟨102799271, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1783 ∣ 210566453543 from ⟨118096721, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 18043 ∣ 212798546581 from ⟨11793967, rfl⟩)
    omega
  · exact g12_237535678771
  · have h := (Nat.dvd_prime hp).mp (show 369407 ∣ 276006503527 from ⟨747161, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 382919 ∣ 279819208007 from ⟨730753, rfl⟩)
    omega
  · exact g12_288078613831
  · have h := (Nat.dvd_prime hp).mp (show 5477 ∣ 300800876549 from ⟨54920737, rfl⟩)
    omega
  · exact g12_302457307391
  · have h := (Nat.dvd_prime hp).mp (show 94253 ∣ 307127830391 from ⟨3258547, rfl⟩)
    omega
  · exact g12_313333821637
  · have h := (Nat.dvd_prime hp).mp (show 2267 ∣ 315148657643 from ⟨139015729, rfl⟩)
    omega
  · exact g12_337760621791
  · have h := (Nat.dvd_prime hp).mp (show 5717 ∣ 340013698399 from ⟨59474147, rfl⟩)
    omega
  · exact g12_343660717007
  · exact g12_343690235453
  · have h := (Nat.dvd_prime hp).mp (show 75659 ∣ 350947827473 from ⟨4638547, rfl⟩)
    omega
  · exact g12_357040580681
  · exact g12_358264676303
  · exact g12_361505599093
  · have h := (Nat.dvd_prime hp).mp (show 327689 ∣ 364009721071 from ⟨1110839, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2069 ∣ 377966726237 from ⟨182680873, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1487 ∣ 378833552011 from ⟨254763653, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 358987 ∣ 382420594399 from ⟨1065277, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3571 ∣ 398514518947 from ⟨111597457, rfl⟩)
    omega
  · exact g12_400338069827
  · have h := (Nat.dvd_prime hp).mp (show 23873 ∣ 400397932127 from ⟨16771999, rfl⟩)
    omega
  · exact g12_404459411767
  · have h := (Nat.dvd_prime hp).mp (show 484751 ∣ 434195833459 from ⟨895709, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 277567 ∣ 442080683333 from ⟨1592699, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 132721 ∣ 442114488197 from ⟨3331157, rfl⟩)
    omega
  · exact g12_453088260437
  · have h := (Nat.dvd_prime hp).mp (show 632371 ∣ 454457845747 from ⟨718657, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6481 ∣ 457664000503 from ⟨70616263, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 23663 ∣ 460424455247 from ⟨19457569, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 11969 ∣ 486012579643 from ⟨40605947, rfl⟩)
    omega
  · exact g12_499148457007
  · have h := (Nat.dvd_prime hp).mp (show 4363 ∣ 499211628413 from ⟨114419351, rfl⟩)
    omega
  · exact g12_516214910339
  · have h := (Nat.dvd_prime hp).mp (show 205949 ∣ 519301845143 from ⟨2521507, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 5099 ∣ 519821955437 from ⟨101945863, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2393 ∣ 522333934361 from ⟨218275777, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 300581 ∣ 530748195521 from ⟨1765741, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2011 ∣ 536083811129 from ⟨266575739, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2791 ∣ 544248580853 from ⟨195001283, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 27197 ∣ 551521517311 from ⟨20278763, rfl⟩)
    omega
  · exact g12_553044867547
  · exact g12_557658418897
  · have h := (Nat.dvd_prime hp).mp (show 189691 ∣ 561746564507 from ⟨2961377, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 492299 ∣ 566567719439 from ⟨1150861, rfl⟩)
    omega
  · exact g12_570474866957
  · have h := (Nat.dvd_prime hp).mp (show 4663 ∣ 579875912279 from ⟨124356833, rfl⟩)
    omega
  · exact g12_585803329717
  · have h := (Nat.dvd_prime hp).mp (show 24223 ∣ 587007561817 from ⟨24233479, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 89449 ∣ 588013843117 from ⟨6573733, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 10151 ∣ 593402722013 from ⟨58457563, rfl⟩)
    omega
  · exact g12_599633274623
  · have h := (Nat.dvd_prime hp).mp (show 19489 ∣ 600529037327 from ⟨30813743, rfl⟩)
    omega
  · exact g12_601601015959
  · have h := (Nat.dvd_prime hp).mp (show 547021 ∣ 601872436733 from ⟨1100273, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 302857 ∣ 604232726413 from ⟨1995109, rfl⟩)
    omega
  · exact g12_606916996951
  · exact g12_607910841583
  · have h := (Nat.dvd_prime hp).mp (show 1583 ∣ 610384304899 from ⟨385587053, rfl⟩)
    omega
  · exact g12_611508271861
  · exact g12_613063509403
  · exact g12_613596739787
  · have h := (Nat.dvd_prime hp).mp (show 1861 ∣ 615352489039 from ⟨330656899, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 17989 ∣ 617511766943 from ⟨34327187, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 24391 ∣ 617811371071 from ⟨25329481, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4813 ∣ 622854656887 from ⟨129410899, rfl⟩)
    omega
  · exact g12_624926407093
  · exact g12_627428610131
  · have h := (Nat.dvd_prime hp).mp (show 2137 ∣ 629252256163 from ⟨294455899, rfl⟩)
    omega
  · exact g12_631829264743
  · exact g12_636322601107
  · have h := (Nat.dvd_prime hp).mp (show 2741 ∣ 641325450331 from ⟨233974991, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 45553 ∣ 642902744923 from ⟨14113291, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1453 ∣ 643919990221 from ⟨443165857, rfl⟩)
    omega
  · exact g12_647568158927
  · exact g12_648031774457
  · exact g12_648402354011
  · have h := (Nat.dvd_prime hp).mp (show 33107 ∣ 649430785519 from ⟨19616117, rfl⟩)
    omega
  · exact g12_650148083339
  · have h := (Nat.dvd_prime hp).mp (show 3319 ∣ 651410760463 from ⟨196267177, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2887 ∣ 652123848577 from ⟨225882871, rfl⟩)
    omega
  · exact g12_659421622493
  · have h := (Nat.dvd_prime hp).mp (show 667021 ∣ 671556075779 from ⟨1006799, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 100417 ∣ 673851592261 from ⟨6710533, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 21277 ∣ 692136788647 from ⟨32529811, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 113341 ∣ 703050482747 from ⟨6202967, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 44119 ∣ 705896632127 from ⟨15999833, rfl⟩)
    omega
  · exact g12_707740594661
  · exact g12_714500396791
  · exact g12_722279444687
  · have h := (Nat.dvd_prime hp).mp (show 1171 ∣ 722456493599 from ⟨616956869, rfl⟩)
    omega
  · exact g12_722525240347
  · have h := (Nat.dvd_prime hp).mp (show 258019 ∣ 727718593733 from ⟨2820407, rfl⟩)
    omega
  · exact g12_728430048503
  · have h := (Nat.dvd_prime hp).mp (show 129229 ∣ 728753733647 from ⟨5639243, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 304033 ∣ 740062839049 from ⟨2434153, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 10391 ∣ 743706283387 from ⟨71572157, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 26203 ∣ 749855364871 from ⟨28617157, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 117851 ∣ 751332769727 from ⟨6375277, rfl⟩)
    omega
  · exact g12_756094590767
  · exact g12_756540073483
  · exact g12_779552526211
  · have h := (Nat.dvd_prime hp).mp (show 70379 ∣ 781732560751 from ⟨11107469, rfl⟩)
    omega
  · exact g12_782634262093
  · exact g12_783056508701
  · have h := (Nat.dvd_prime hp).mp (show 2819 ∣ 786242162239 from ⟨278908181, rfl⟩)
    omega
  · exact g12_792874056067
  · exact g12_795204825607
  · exact g12_796341989071
  · exact g12_796517333519
  · have h := (Nat.dvd_prime hp).mp (show 2039 ∣ 804090988879 from ⟨394355561, rfl⟩)
    omega
  · exact g12_805419504271
  · exact g12_806359805299
  · have h := (Nat.dvd_prime hp).mp (show 3539 ∣ 812492655067 from ⟨229582553, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1021 ∣ 813200710561 from ⟨796474741, rfl⟩)
    omega
  · exact g12_814119561529
  · exact g12_814290032461
  · have h := (Nat.dvd_prime hp).mp (show 3001 ∣ 815325907741 from ⟨271684741, rfl⟩)
    omega
  · exact g12_820110294067
  · exact g12_820668068833
  · have h := (Nat.dvd_prime hp).mp (show 1613 ∣ 824472147619 from ⟨511142063, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6779 ∣ 828935353973 from ⟨122279887, rfl⟩)
    omega
  · exact g12_834752722873
  · have h := (Nat.dvd_prime hp).mp (show 122819 ∣ 837303917039 from ⟨6817381, rfl⟩)
    omega
  · exact g12_838778614309
  · exact g12_839515280029
  · have h := (Nat.dvd_prime hp).mp (show 83009 ∣ 839578675781 from ⟨10114309, rfl⟩)
    omega
  · exact g12_839849354251
  · exact g12_841936011079
  · have h := (Nat.dvd_prime hp).mp (show 23879 ∣ 842033500169 from ⟨35262511, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 50123 ∣ 845067815363 from ⟨16859881, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1931 ∣ 846969981197 from ⟨438617287, rfl⟩)
    omega
  · exact g12_847989919493
  · have h := (Nat.dvd_prime hp).mp (show 51593 ∣ 850447197203 from ⟨16483771, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 112061 ∣ 851944088683 from ⟨7602503, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 325883 ∣ 853735573963 from ⟨2619761, rfl⟩)
    omega
  · exact g12_854415235507
  · have h := (Nat.dvd_prime hp).mp (show 1627 ∣ 857401840489 from ⟨526983307, rfl⟩)
    omega
  · exact g12_860158830247
  · exact g12_864675858733
  · exact g12_870494324417
  · have h := (Nat.dvd_prime hp).mp (show 10513 ∣ 870988351561 from ⟨82848697, rfl⟩)
    omega
  · exact g12_872191835677
  · have h := (Nat.dvd_prime hp).mp (show 115727 ∣ 872687238751 from ⟨7540913, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2753 ∣ 874087154771 from ⟨317503507, rfl⟩)
    omega
  · exact g12_874262264039

end A235146Index13Leaves

namespace A235146Index13

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 11 19 1 0 ∧ edgeBlock 11 19 0 2 ∧ edgeBlock 10 139 0 0 ∧ edgeBlock 9 719 0 0 ∧ edgeBlock 8 4793 2 0 ∧ edgeBlock 8 4793 2 4 := by
  have b0 : edgeBlock 11 19 1 0 := by decide +kernel
  have b1 : edgeBlock 11 19 0 2 := by decide +kernel
  have b2 : edgeBlock 10 139 0 0 := by decide +kernel
  have b3 : edgeBlock 9 719 0 0 := by decide +kernel
  have b4 : edgeBlock 7 23773 9 0 := by decide +kernel
  have b5 : edgeBlock 7 23773 9 512 := by decide +kernel
  have b6 : edgeBlock 7 23773 10 0 := joinBlocks b4 b5
  have b7 : edgeBlock 7 23773 10 1024 := by decide +kernel
  have b8 : edgeBlock 7 23773 11 0 := joinBlocks b6 b7
  have b9 : passed 8 23773 := fromEdges (by decide +kernel) b8
  have b10 : edgeBlock 8 4793 0 0 := fromChild (p := 23773) (by decide +kernel) b9
  have b11 : edgeBlock 8 4793 0 1 := by decide +kernel
  have b12 : edgeBlock 8 4793 1 0 := joinBlocks b10 b11
  have b13 : edgeBlock 8 4793 1 2 := by decide +kernel
  have b14 : edgeBlock 8 4793 2 0 := joinBlocks b12 b13
  have b15 : edgeBlock 8 4793 2 4 := by decide +kernel
  exact ⟨b0, b1, b2, b3, b14, b15⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 8 4793 10 0 ∧ edgeBlock 8 4793 10 1024 := by
  have b16 : edgeBlock 8 4793 3 0 := joinBlocks grp0.2.2.2.2.1 grp0.2.2.2.2.2
  have b17 : edgeBlock 8 4793 3 8 := by decide +kernel
  have b18 : edgeBlock 8 4793 4 0 := joinBlocks b16 b17
  have b19 : edgeBlock 8 4793 4 16 := by decide +kernel
  have b20 : edgeBlock 8 4793 5 0 := joinBlocks b18 b19
  have b21 : edgeBlock 8 4793 5 32 := by decide +kernel
  have b22 : edgeBlock 8 4793 6 0 := joinBlocks b20 b21
  have b23 : edgeBlock 8 4793 6 64 := by decide +kernel
  have b24 : edgeBlock 8 4793 7 0 := joinBlocks b22 b23
  have b25 : edgeBlock 8 4793 7 128 := by decide +kernel
  have b26 : edgeBlock 8 4793 8 0 := joinBlocks b24 b25
  have b27 : edgeBlock 8 4793 8 256 := by decide +kernel
  have b28 : edgeBlock 8 4793 9 0 := joinBlocks b26 b27
  have b29 : edgeBlock 8 4793 9 512 := by decide +kernel
  have b30 : edgeBlock 8 4793 10 0 := joinBlocks b28 b29
  have b31 : edgeBlock 8 4793 10 1024 := by decide +kernel
  exact ⟨b30, b31⟩

set_option maxHeartbeats 0 in
private theorem grp2 : edgeBlock 9 719 7 0 := by
  have b32 : edgeBlock 8 4793 11 0 := joinBlocks grp1.1 grp1.2
  have b33 : passed 9 4793 := fromEdges (by decide +kernel) b32
  have b34 : edgeBlock 9 719 0 1 := fromChild (p := 4793) (by decide +kernel) b33
  have b35 : edgeBlock 9 719 1 0 := joinBlocks grp0.2.2.2.1 b34
  have b36 : edgeBlock 9 719 1 2 := by decide +kernel
  have b37 : edgeBlock 9 719 2 0 := joinBlocks b35 b36
  have b38 : edgeBlock 9 719 2 4 := by decide +kernel
  have b39 : edgeBlock 9 719 3 0 := joinBlocks b37 b38
  have b40 : edgeBlock 9 719 3 8 := by decide +kernel
  have b41 : edgeBlock 9 719 4 0 := joinBlocks b39 b40
  have b42 : edgeBlock 9 719 4 16 := by decide +kernel
  have b43 : edgeBlock 9 719 5 0 := joinBlocks b41 b42
  have b44 : edgeBlock 9 719 5 32 := by decide +kernel
  have b45 : edgeBlock 9 719 6 0 := joinBlocks b43 b44
  have b46 : edgeBlock 9 719 6 64 := by decide +kernel
  have b47 : edgeBlock 9 719 7 0 := joinBlocks b45 b46
  exact b47

set_option maxHeartbeats 0 in
private theorem grp3 : edgeBlock 10 139 1 0 ∧ edgeBlock 10 139 0 2 ∧ edgeBlock 9 1277 4 0 ∧ edgeBlock 9 1277 4 16 := by
  have b48 : edgeBlock 9 719 7 128 := by decide +kernel
  have b49 : edgeBlock 9 719 8 0 := joinBlocks grp2 b48
  have b50 : edgeBlock 9 719 8 256 := by decide +kernel
  have b51 : edgeBlock 9 719 9 0 := joinBlocks b49 b50
  have b52 : edgeBlock 9 719 9 512 := by decide +kernel
  have b53 : edgeBlock 9 719 10 0 := joinBlocks b51 b52
  have b54 : edgeBlock 9 719 10 1024 := by decide +kernel
  have b55 : edgeBlock 9 719 11 0 := joinBlocks b53 b54
  have b56 : edgeBlock 9 719 11 2048 := by decide +kernel
  have b57 : edgeBlock 9 719 12 0 := joinBlocks b55 b56
  have b58 : passed 10 719 := fromEdges (by decide +kernel) b57
  have b59 : edgeBlock 10 139 0 1 := fromChild (p := 719) (by decide +kernel) b58
  have b60 : edgeBlock 10 139 1 0 := joinBlocks grp0.2.2.1 b59
  have b61 : edgeBlock 10 139 0 2 := by decide +kernel
  have b62 : edgeBlock 9 1277 4 0 := by decide +kernel
  have b63 : edgeBlock 9 1277 4 16 := by decide +kernel
  exact ⟨b60, b61, b62, b63⟩

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 10 139 1 2 := by
  have b64 : edgeBlock 9 1277 5 0 := joinBlocks grp3.2.2.1 grp3.2.2.2
  have b65 : edgeBlock 9 1277 5 32 := by decide +kernel
  have b66 : edgeBlock 9 1277 6 0 := joinBlocks b64 b65
  have b67 : edgeBlock 9 1277 6 64 := by decide +kernel
  have b68 : edgeBlock 9 1277 7 0 := joinBlocks b66 b67
  have b69 : edgeBlock 9 1277 7 128 := by decide +kernel
  have b70 : edgeBlock 9 1277 8 0 := joinBlocks b68 b69
  have b71 : edgeBlock 9 1277 8 256 := by decide +kernel
  have b72 : edgeBlock 9 1277 9 0 := joinBlocks b70 b71
  have b73 : edgeBlock 9 1277 9 512 := by decide +kernel
  have b74 : edgeBlock 9 1277 10 0 := joinBlocks b72 b73
  have b75 : edgeBlock 9 1277 10 1024 := by decide +kernel
  have b76 : edgeBlock 9 1277 11 0 := joinBlocks b74 b75
  have b77 : passed 10 1277 := fromEdges (by decide +kernel) b76
  have b78 : edgeBlock 10 139 0 3 := fromChild (p := 1277) (by decide +kernel) b77
  have b79 : edgeBlock 10 139 1 2 := joinBlocks grp3.2.1 b78
  exact b79

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 10 139 2 0 ∧ edgeBlock 10 139 1 4 ∧ edgeBlock 10 139 0 6 ∧ edgeBlock 9 2213 3 0 := by
  have b80 : edgeBlock 10 139 2 0 := joinBlocks grp3.1 grp4
  have b81 : edgeBlock 10 139 1 4 := by decide +kernel
  have b82 : edgeBlock 10 139 0 6 := by decide +kernel
  have b83 : edgeBlock 8 10037 8 0 := by decide +kernel
  have b84 : edgeBlock 8 10037 8 256 := by decide +kernel
  have b85 : edgeBlock 8 10037 9 0 := joinBlocks b83 b84
  have b86 : edgeBlock 8 10037 9 512 := by decide +kernel
  have b87 : edgeBlock 8 10037 10 0 := joinBlocks b85 b86
  have b88 : passed 9 10037 := fromEdges (by decide +kernel) b87
  have b89 : edgeBlock 9 2213 0 0 := fromChild (p := 10037) (by decide +kernel) b88
  have b90 : edgeBlock 9 2213 0 1 := by decide +kernel
  have b91 : edgeBlock 9 2213 1 0 := joinBlocks b89 b90
  have b92 : edgeBlock 9 2213 1 2 := by decide +kernel
  have b93 : edgeBlock 9 2213 2 0 := joinBlocks b91 b92
  have b94 : edgeBlock 9 2213 2 4 := by decide +kernel
  have b95 : edgeBlock 9 2213 3 0 := joinBlocks b93 b94
  exact ⟨b80, b81, b82, b95⟩

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 10 139 0 7 := by
  have b96 : edgeBlock 9 2213 3 8 := by decide +kernel
  have b97 : edgeBlock 9 2213 4 0 := joinBlocks grp5.2.2.2 b96
  have b98 : edgeBlock 9 2213 4 16 := by decide +kernel
  have b99 : edgeBlock 9 2213 5 0 := joinBlocks b97 b98
  have b100 : edgeBlock 9 2213 5 32 := by decide +kernel
  have b101 : edgeBlock 9 2213 6 0 := joinBlocks b99 b100
  have b102 : edgeBlock 9 2213 6 64 := by decide +kernel
  have b103 : edgeBlock 9 2213 7 0 := joinBlocks b101 b102
  have b104 : edgeBlock 9 2213 7 128 := by decide +kernel
  have b105 : edgeBlock 9 2213 8 0 := joinBlocks b103 b104
  have b106 : edgeBlock 9 2213 8 256 := by decide +kernel
  have b107 : edgeBlock 9 2213 9 0 := joinBlocks b105 b106
  have b108 : edgeBlock 9 2213 9 512 := by decide +kernel
  have b109 : edgeBlock 9 2213 10 0 := joinBlocks b107 b108
  have b110 : passed 10 2213 := fromEdges (by decide +kernel) b109
  have b111 : edgeBlock 10 139 0 7 := fromChild (p := 2213) (by decide +kernel) b110
  exact b111

set_option maxHeartbeats 0 in
private theorem grp7 : edgeBlock 10 139 7 0 ∧ edgeBlock 10 139 7 128 := by
  have b112 : edgeBlock 10 139 1 6 := joinBlocks grp5.2.2.1 grp6
  have b113 : edgeBlock 10 139 2 4 := joinBlocks grp5.2.1 b112
  have b114 : edgeBlock 10 139 3 0 := joinBlocks grp5.1 b113
  have b115 : edgeBlock 10 139 3 8 := by decide +kernel
  have b116 : edgeBlock 10 139 4 0 := joinBlocks b114 b115
  have b117 : edgeBlock 10 139 2 16 := by decide +kernel
  have b118 : edgeBlock 10 139 2 20 := by decide +kernel
  have b119 : edgeBlock 10 139 3 16 := joinBlocks b117 b118
  have b120 : edgeBlock 10 139 3 24 := by decide +kernel
  have b121 : edgeBlock 10 139 4 16 := joinBlocks b119 b120
  have b122 : edgeBlock 10 139 5 0 := joinBlocks b116 b121
  have b123 : edgeBlock 10 139 5 32 := by decide +kernel
  have b124 : edgeBlock 10 139 6 0 := joinBlocks b122 b123
  have b125 : edgeBlock 10 139 6 64 := by decide +kernel
  have b126 : edgeBlock 10 139 7 0 := joinBlocks b124 b125
  have b127 : edgeBlock 10 139 7 128 := by decide +kernel
  exact ⟨b126, b127⟩

set_option maxHeartbeats 0 in
private theorem grp8 : edgeBlock 11 19 2 0 ∧ edgeBlock 10 239 0 0 ∧ edgeBlock 9 1163 3 0 ∧ edgeBlock 9 1163 3 8 := by
  have b128 : edgeBlock 10 139 8 0 := joinBlocks grp7.1 grp7.2
  have b129 : edgeBlock 10 139 8 256 := by decide +kernel
  have b130 : edgeBlock 10 139 9 0 := joinBlocks b128 b129
  have b131 : edgeBlock 10 139 9 512 := by decide +kernel
  have b132 : edgeBlock 10 139 10 0 := joinBlocks b130 b131
  have b133 : edgeBlock 10 139 10 1024 := by decide +kernel
  have b134 : edgeBlock 10 139 11 0 := joinBlocks b132 b133
  have b135 : edgeBlock 10 139 11 2048 := by decide +kernel
  have b136 : edgeBlock 10 139 12 0 := joinBlocks b134 b135
  have b137 : passed 11 139 := fromEdges (by decide +kernel) b136
  have b138 : edgeBlock 11 19 0 3 := fromChild (p := 139) (by decide +kernel) b137
  have b139 : edgeBlock 11 19 1 2 := joinBlocks grp0.2.1 b138
  have b140 : edgeBlock 11 19 2 0 := joinBlocks grp0.1 b139
  have b141 : edgeBlock 10 239 0 0 := by decide +kernel
  have b142 : edgeBlock 9 1163 3 0 := by decide +kernel
  have b143 : edgeBlock 9 1163 3 8 := by decide +kernel
  exact ⟨b140, b141, b142, b143⟩

set_option maxHeartbeats 0 in
private theorem grp9 : passed 10 1163 := by
  have b144 : edgeBlock 9 1163 4 0 := joinBlocks grp8.2.2.1 grp8.2.2.2
  have b145 : edgeBlock 9 1163 4 16 := by decide +kernel
  have b146 : edgeBlock 9 1163 5 0 := joinBlocks b144 b145
  have b147 : edgeBlock 9 1163 5 32 := by decide +kernel
  have b148 : edgeBlock 9 1163 6 0 := joinBlocks b146 b147
  have b149 : edgeBlock 9 1163 6 64 := by decide +kernel
  have b150 : edgeBlock 9 1163 7 0 := joinBlocks b148 b149
  have b151 : edgeBlock 9 1163 7 128 := by decide +kernel
  have b152 : edgeBlock 9 1163 8 0 := joinBlocks b150 b151
  have b153 : edgeBlock 9 1163 8 256 := by decide +kernel
  have b154 : edgeBlock 9 1163 9 0 := joinBlocks b152 b153
  have b155 : edgeBlock 9 1163 9 512 := by decide +kernel
  have b156 : edgeBlock 9 1163 10 0 := joinBlocks b154 b155
  have b157 : edgeBlock 9 1163 10 1024 := by decide +kernel
  have b158 : edgeBlock 9 1163 11 0 := joinBlocks b156 b157
  have b159 : passed 10 1163 := fromEdges (by decide +kernel) b158
  exact b159

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 10 239 7 0 := by
  have b160 : edgeBlock 10 239 0 1 := fromChild (p := 1163) (by decide +kernel) grp9
  have b161 : edgeBlock 10 239 1 0 := joinBlocks grp8.2.1 b160
  have b162 : edgeBlock 10 239 1 2 := by decide +kernel
  have b163 : edgeBlock 10 239 2 0 := joinBlocks b161 b162
  have b164 : edgeBlock 10 239 2 4 := by decide +kernel
  have b165 : edgeBlock 10 239 3 0 := joinBlocks b163 b164
  have b166 : edgeBlock 10 239 2 8 := by decide +kernel
  have b167 : edgeBlock 10 239 2 12 := by decide +kernel
  have b168 : edgeBlock 10 239 3 8 := joinBlocks b166 b167
  have b169 : edgeBlock 10 239 4 0 := joinBlocks b165 b168
  have b170 : edgeBlock 10 239 4 16 := by decide +kernel
  have b171 : edgeBlock 10 239 5 0 := joinBlocks b169 b170
  have b172 : edgeBlock 10 239 5 32 := by decide +kernel
  have b173 : edgeBlock 10 239 6 0 := joinBlocks b171 b172
  have b174 : edgeBlock 10 239 6 64 := by decide +kernel
  have b175 : edgeBlock 10 239 7 0 := joinBlocks b173 b174
  exact b175

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 11 19 1 4 ∧ edgeBlock 8 6659 4 0 ∧ edgeBlock 8 6659 4 16 := by
  have b176 : edgeBlock 10 239 7 128 := by decide +kernel
  have b177 : edgeBlock 10 239 8 0 := joinBlocks grp10 b176
  have b178 : edgeBlock 10 239 8 256 := by decide +kernel
  have b179 : edgeBlock 10 239 9 0 := joinBlocks b177 b178
  have b180 : edgeBlock 10 239 9 512 := by decide +kernel
  have b181 : edgeBlock 10 239 10 0 := joinBlocks b179 b180
  have b182 : edgeBlock 10 239 10 1024 := by decide +kernel
  have b183 : edgeBlock 10 239 11 0 := joinBlocks b181 b182
  have b184 : edgeBlock 10 239 11 2048 := by decide +kernel
  have b185 : edgeBlock 10 239 12 0 := joinBlocks b183 b184
  have b186 : passed 11 239 := fromEdges (by decide +kernel) b185
  have b187 : edgeBlock 11 19 0 4 := fromChild (p := 239) (by decide +kernel) b186
  have b188 : edgeBlock 11 19 0 5 := by decide +kernel
  have b189 : edgeBlock 11 19 1 4 := joinBlocks b187 b188
  have b190 : edgeBlock 8 6659 4 0 := by decide +kernel
  have b191 : edgeBlock 8 6659 4 16 := by decide +kernel
  exact ⟨b189, b190, b191⟩

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 9 1231 0 0 ∧ edgeBlock 9 1231 0 1 := by
  have b192 : edgeBlock 8 6659 5 0 := joinBlocks grp11.2.1 grp11.2.2
  have b193 : edgeBlock 8 6659 5 32 := by decide +kernel
  have b194 : edgeBlock 8 6659 6 0 := joinBlocks b192 b193
  have b195 : edgeBlock 8 6659 6 64 := by decide +kernel
  have b196 : edgeBlock 8 6659 7 0 := joinBlocks b194 b195
  have b197 : edgeBlock 8 6659 7 128 := by decide +kernel
  have b198 : edgeBlock 8 6659 8 0 := joinBlocks b196 b197
  have b199 : edgeBlock 8 6659 8 256 := by decide +kernel
  have b200 : edgeBlock 8 6659 9 0 := joinBlocks b198 b199
  have b201 : edgeBlock 8 6659 9 512 := by decide +kernel
  have b202 : edgeBlock 8 6659 10 0 := joinBlocks b200 b201
  have b203 : edgeBlock 8 6659 10 1024 := by decide +kernel
  have b204 : edgeBlock 8 6659 11 0 := joinBlocks b202 b203
  have b205 : passed 9 6659 := fromEdges (by decide +kernel) b204
  have b206 : edgeBlock 9 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b205
  have b207 : edgeBlock 9 1231 0 1 := by decide +kernel
  exact ⟨b206, b207⟩

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 9 1231 8 0 ∧ edgeBlock 9 1231 8 256 := by
  have b208 : edgeBlock 9 1231 1 0 := joinBlocks grp12.1 grp12.2
  have b209 : edgeBlock 9 1231 1 2 := by decide +kernel
  have b210 : edgeBlock 9 1231 2 0 := joinBlocks b208 b209
  have b211 : edgeBlock 9 1231 2 4 := by decide +kernel
  have b212 : edgeBlock 9 1231 3 0 := joinBlocks b210 b211
  have b213 : edgeBlock 9 1231 3 8 := by decide +kernel
  have b214 : edgeBlock 9 1231 4 0 := joinBlocks b212 b213
  have b215 : edgeBlock 9 1231 4 16 := by decide +kernel
  have b216 : edgeBlock 9 1231 5 0 := joinBlocks b214 b215
  have b217 : edgeBlock 9 1231 5 32 := by decide +kernel
  have b218 : edgeBlock 9 1231 6 0 := joinBlocks b216 b217
  have b219 : edgeBlock 9 1231 6 64 := by decide +kernel
  have b220 : edgeBlock 9 1231 7 0 := joinBlocks b218 b219
  have b221 : edgeBlock 9 1231 7 128 := by decide +kernel
  have b222 : edgeBlock 9 1231 8 0 := joinBlocks b220 b221
  have b223 : edgeBlock 9 1231 8 256 := by decide +kernel
  exact ⟨b222, b223⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 10 389 3 0 ∧ edgeBlock 10 389 3 8 := by
  have b224 : edgeBlock 9 1231 9 0 := joinBlocks grp13.1 grp13.2
  have b225 : edgeBlock 9 1231 9 512 := by decide +kernel
  have b226 : edgeBlock 9 1231 10 0 := joinBlocks b224 b225
  have b227 : edgeBlock 9 1231 10 1024 := by decide +kernel
  have b228 : edgeBlock 9 1231 11 0 := joinBlocks b226 b227
  have b229 : passed 10 1231 := fromEdges (by decide +kernel) b228
  have b230 : edgeBlock 10 389 0 0 := fromChild (p := 1231) (by decide +kernel) b229
  have b231 : edgeBlock 10 389 0 1 := by decide +kernel
  have b232 : edgeBlock 10 389 1 0 := joinBlocks b230 b231
  have b233 : edgeBlock 10 389 1 2 := by decide +kernel
  have b234 : edgeBlock 10 389 2 0 := joinBlocks b232 b233
  have b235 : edgeBlock 10 389 1 4 := by decide +kernel
  have b236 : edgeBlock 10 389 1 6 := by decide +kernel
  have b237 : edgeBlock 10 389 2 4 := joinBlocks b235 b236
  have b238 : edgeBlock 10 389 3 0 := joinBlocks b234 b237
  have b239 : edgeBlock 10 389 3 8 := by decide +kernel
  exact ⟨b238, b239⟩

set_option maxHeartbeats 0 in
private theorem grp15 : passed 11 389 := by
  have b240 : edgeBlock 10 389 4 0 := joinBlocks grp14.1 grp14.2
  have b241 : edgeBlock 10 389 4 16 := by decide +kernel
  have b242 : edgeBlock 10 389 5 0 := joinBlocks b240 b241
  have b243 : edgeBlock 10 389 5 32 := by decide +kernel
  have b244 : edgeBlock 10 389 6 0 := joinBlocks b242 b243
  have b245 : edgeBlock 10 389 6 64 := by decide +kernel
  have b246 : edgeBlock 10 389 7 0 := joinBlocks b244 b245
  have b247 : edgeBlock 10 389 7 128 := by decide +kernel
  have b248 : edgeBlock 10 389 8 0 := joinBlocks b246 b247
  have b249 : edgeBlock 10 389 8 256 := by decide +kernel
  have b250 : edgeBlock 10 389 9 0 := joinBlocks b248 b249
  have b251 : edgeBlock 10 389 9 512 := by decide +kernel
  have b252 : edgeBlock 10 389 10 0 := joinBlocks b250 b251
  have b253 : edgeBlock 10 389 10 1024 := by decide +kernel
  have b254 : edgeBlock 10 389 11 0 := joinBlocks b252 b253
  have b255 : passed 11 389 := fromEdges (by decide +kernel) b254
  exact b255

set_option maxHeartbeats 0 in
private theorem grp16 : edgeBlock 11 19 3 0 ∧ edgeBlock 11 19 0 8 ∧ edgeBlock 10 347 0 0 ∧ edgeBlock 9 3049 1 0 := by
  have b256 : edgeBlock 11 19 0 6 := fromChild (p := 389) (by decide +kernel) grp15
  have b257 : edgeBlock 11 19 0 7 := by decide +kernel
  have b258 : edgeBlock 11 19 1 6 := joinBlocks b256 b257
  have b259 : edgeBlock 11 19 2 4 := joinBlocks grp11.1 b258
  have b260 : edgeBlock 11 19 3 0 := joinBlocks grp8.1 b259
  have b261 : edgeBlock 11 19 0 8 := by decide +kernel
  have b262 : edgeBlock 10 347 0 0 := by decide +kernel
  have b263 : edgeBlock 8 11383 8 0 := by decide +kernel
  have b264 : edgeBlock 8 11383 8 256 := by decide +kernel
  have b265 : edgeBlock 8 11383 9 0 := joinBlocks b263 b264
  have b266 : edgeBlock 8 11383 9 512 := by decide +kernel
  have b267 : edgeBlock 8 11383 10 0 := joinBlocks b265 b266
  have b268 : passed 9 11383 := fromEdges (by decide +kernel) b267
  have b269 : edgeBlock 9 3049 0 0 := fromChild (p := 11383) (by decide +kernel) b268
  have b270 : edgeBlock 9 3049 0 1 := by decide +kernel
  have b271 : edgeBlock 9 3049 1 0 := joinBlocks b269 b270
  exact ⟨b260, b261, b262, b271⟩

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 9 3049 9 0 := by
  have b272 : edgeBlock 9 3049 1 2 := by decide +kernel
  have b273 : edgeBlock 9 3049 2 0 := joinBlocks grp16.2.2.2 b272
  have b274 : edgeBlock 9 3049 2 4 := by decide +kernel
  have b275 : edgeBlock 9 3049 3 0 := joinBlocks b273 b274
  have b276 : edgeBlock 9 3049 3 8 := by decide +kernel
  have b277 : edgeBlock 9 3049 4 0 := joinBlocks b275 b276
  have b278 : edgeBlock 9 3049 4 16 := by decide +kernel
  have b279 : edgeBlock 9 3049 5 0 := joinBlocks b277 b278
  have b280 : edgeBlock 9 3049 5 32 := by decide +kernel
  have b281 : edgeBlock 9 3049 6 0 := joinBlocks b279 b280
  have b282 : edgeBlock 9 3049 6 64 := by decide +kernel
  have b283 : edgeBlock 9 3049 7 0 := joinBlocks b281 b282
  have b284 : edgeBlock 9 3049 7 128 := by decide +kernel
  have b285 : edgeBlock 9 3049 8 0 := joinBlocks b283 b284
  have b286 : edgeBlock 9 3049 8 256 := by decide +kernel
  have b287 : edgeBlock 9 3049 9 0 := joinBlocks b285 b286
  exact b287

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 10 347 1 0 ∧ edgeBlock 10 347 0 2 ∧ edgeBlock 9 2423 7 0 ∧ edgeBlock 9 2423 7 128 := by
  have b288 : edgeBlock 9 3049 9 512 := by decide +kernel
  have b289 : edgeBlock 9 3049 10 0 := joinBlocks grp17 b288
  have b290 : passed 10 3049 := fromEdges (by decide +kernel) b289
  have b291 : edgeBlock 10 347 0 1 := fromChild (p := 3049) (by decide +kernel) b290
  have b292 : edgeBlock 10 347 1 0 := joinBlocks grp16.2.2.1 b291
  have b293 : edgeBlock 10 347 0 2 := by decide +kernel
  have b294 : edgeBlock 9 2423 3 0 := by decide +kernel
  have b295 : edgeBlock 9 2423 3 8 := by decide +kernel
  have b296 : edgeBlock 9 2423 4 0 := joinBlocks b294 b295
  have b297 : edgeBlock 9 2423 4 16 := by decide +kernel
  have b298 : edgeBlock 9 2423 5 0 := joinBlocks b296 b297
  have b299 : edgeBlock 9 2423 5 32 := by decide +kernel
  have b300 : edgeBlock 9 2423 6 0 := joinBlocks b298 b299
  have b301 : edgeBlock 9 2423 6 64 := by decide +kernel
  have b302 : edgeBlock 9 2423 7 0 := joinBlocks b300 b301
  have b303 : edgeBlock 9 2423 7 128 := by decide +kernel
  exact ⟨b292, b293, b302, b303⟩

set_option maxHeartbeats 0 in
private theorem grp19 : edgeBlock 10 347 5 0 ∧ edgeBlock 10 347 5 32 := by
  have b304 : edgeBlock 9 2423 8 0 := joinBlocks grp18.2.2.1 grp18.2.2.2
  have b305 : edgeBlock 9 2423 8 256 := by decide +kernel
  have b306 : edgeBlock 9 2423 9 0 := joinBlocks b304 b305
  have b307 : edgeBlock 9 2423 9 512 := by decide +kernel
  have b308 : edgeBlock 9 2423 10 0 := joinBlocks b306 b307
  have b309 : passed 10 2423 := fromEdges (by decide +kernel) b308
  have b310 : edgeBlock 10 347 0 3 := fromChild (p := 2423) (by decide +kernel) b309
  have b311 : edgeBlock 10 347 1 2 := joinBlocks grp18.2.1 b310
  have b312 : edgeBlock 10 347 2 0 := joinBlocks grp18.1 b311
  have b313 : edgeBlock 10 347 2 4 := by decide +kernel
  have b314 : edgeBlock 10 347 3 0 := joinBlocks b312 b313
  have b315 : edgeBlock 10 347 3 8 := by decide +kernel
  have b316 : edgeBlock 10 347 4 0 := joinBlocks b314 b315
  have b317 : edgeBlock 10 347 4 16 := by decide +kernel
  have b318 : edgeBlock 10 347 5 0 := joinBlocks b316 b317
  have b319 : edgeBlock 10 347 5 32 := by decide +kernel
  exact ⟨b318, b319⟩

set_option maxHeartbeats 0 in
private theorem grp20 : passed 11 347 ∧ edgeBlock 11 19 1 8 ∧ edgeBlock 10 439 9 0 ∧ edgeBlock 10 439 9 512 := by
  have b320 : edgeBlock 10 347 6 0 := joinBlocks grp19.1 grp19.2
  have b321 : edgeBlock 10 347 6 64 := by decide +kernel
  have b322 : edgeBlock 10 347 7 0 := joinBlocks b320 b321
  have b323 : edgeBlock 10 347 7 128 := by decide +kernel
  have b324 : edgeBlock 10 347 8 0 := joinBlocks b322 b323
  have b325 : edgeBlock 10 347 8 256 := by decide +kernel
  have b326 : edgeBlock 10 347 9 0 := joinBlocks b324 b325
  have b327 : edgeBlock 10 347 9 512 := by decide +kernel
  have b328 : edgeBlock 10 347 10 0 := joinBlocks b326 b327
  have b329 : edgeBlock 10 347 10 1024 := by decide +kernel
  have b330 : edgeBlock 10 347 11 0 := joinBlocks b328 b329
  have b331 : passed 11 347 := fromEdges (by decide +kernel) b330
  have b332 : edgeBlock 11 19 0 9 := fromChild (p := 347) (by decide +kernel) b331
  have b333 : edgeBlock 11 19 1 8 := joinBlocks grp16.2.1 b332
  have b334 : edgeBlock 10 439 9 0 := by decide +kernel
  have b335 : edgeBlock 10 439 9 512 := by decide +kernel
  exact ⟨b331, b333, b334, b335⟩

set_option maxHeartbeats 0 in
private theorem grp21 : edgeBlock 11 19 2 8 ∧ edgeBlock 11 19 1 12 ∧ edgeBlock 11 19 0 14 ∧ passed 10 2557 := by
  have b336 : edgeBlock 10 439 10 0 := joinBlocks grp20.2.2.1 grp20.2.2.2
  have b337 : edgeBlock 10 439 10 1024 := by decide +kernel
  have b338 : edgeBlock 10 439 11 0 := joinBlocks b336 b337
  have b339 : passed 11 439 := fromEdges (by decide +kernel) b338
  have b340 : edgeBlock 11 19 0 10 := fromChild (p := 439) (by decide +kernel) b339
  have b341 : edgeBlock 11 19 0 11 := by decide +kernel
  have b342 : edgeBlock 11 19 1 10 := joinBlocks b340 b341
  have b343 : edgeBlock 11 19 2 8 := joinBlocks grp20.2.1 b342
  have b344 : edgeBlock 11 19 1 12 := by decide +kernel
  have b345 : edgeBlock 11 19 0 14 := by decide +kernel
  have b346 : edgeBlock 9 2557 8 0 := by decide +kernel
  have b347 : edgeBlock 9 2557 8 256 := by decide +kernel
  have b348 : edgeBlock 9 2557 9 0 := joinBlocks b346 b347
  have b349 : edgeBlock 9 2557 9 512 := by decide +kernel
  have b350 : edgeBlock 9 2557 10 0 := joinBlocks b348 b349
  have b351 : passed 10 2557 := fromEdges (by decide +kernel) b350
  exact ⟨b343, b344, b345, b351⟩

set_option maxHeartbeats 0 in
private theorem grp22 : edgeBlock 10 613 7 0 ∧ edgeBlock 10 613 7 128 := by
  have b352 : edgeBlock 10 613 0 0 := fromChild (p := 2557) (by decide +kernel) grp21.2.2.2
  have b353 : edgeBlock 10 613 0 1 := by decide +kernel
  have b354 : edgeBlock 10 613 1 0 := joinBlocks b352 b353
  have b355 : edgeBlock 10 613 1 2 := by decide +kernel
  have b356 : edgeBlock 10 613 2 0 := joinBlocks b354 b355
  have b357 : edgeBlock 10 613 2 4 := by decide +kernel
  have b358 : edgeBlock 10 613 3 0 := joinBlocks b356 b357
  have b359 : edgeBlock 10 613 3 8 := by decide +kernel
  have b360 : edgeBlock 10 613 4 0 := joinBlocks b358 b359
  have b361 : edgeBlock 10 613 4 16 := by decide +kernel
  have b362 : edgeBlock 10 613 5 0 := joinBlocks b360 b361
  have b363 : edgeBlock 10 613 5 32 := by decide +kernel
  have b364 : edgeBlock 10 613 6 0 := joinBlocks b362 b363
  have b365 : edgeBlock 10 613 6 64 := by decide +kernel
  have b366 : edgeBlock 10 613 7 0 := joinBlocks b364 b365
  have b367 : edgeBlock 10 613 7 128 := by decide +kernel
  exact ⟨b366, b367⟩

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 11 19 4 0 ∧ edgeBlock 11 19 1 16 ∧ edgeBlock 11 19 0 18 ∧ edgeBlock 10 563 3 0 := by
  have b368 : edgeBlock 10 613 8 0 := joinBlocks grp22.1 grp22.2
  have b369 : edgeBlock 10 613 8 256 := by decide +kernel
  have b370 : edgeBlock 10 613 9 0 := joinBlocks b368 b369
  have b371 : edgeBlock 10 613 9 512 := by decide +kernel
  have b372 : edgeBlock 10 613 10 0 := joinBlocks b370 b371
  have b373 : passed 11 613 := fromEdges (by decide +kernel) b372
  have b374 : edgeBlock 11 19 0 15 := fromChild (p := 613) (by decide +kernel) b373
  have b375 : edgeBlock 11 19 1 14 := joinBlocks grp21.2.2.1 b374
  have b376 : edgeBlock 11 19 2 12 := joinBlocks grp21.2.1 b375
  have b377 : edgeBlock 11 19 3 8 := joinBlocks grp21.1 b376
  have b378 : edgeBlock 11 19 4 0 := joinBlocks grp16.1 b377
  have b379 : edgeBlock 11 19 1 16 := by decide +kernel
  have b380 : edgeBlock 11 19 0 18 := by decide +kernel
  have b381 : edgeBlock 10 563 2 0 := by decide +kernel
  have b382 : edgeBlock 10 563 2 4 := by decide +kernel
  have b383 : edgeBlock 10 563 3 0 := joinBlocks b381 b382
  exact ⟨b378, b379, b380, b383⟩

set_option maxHeartbeats 0 in
private theorem grp24 : passed 11 563 ∧ edgeBlock 11 19 0 19 := by
  have b384 : edgeBlock 10 563 3 8 := by decide +kernel
  have b385 : edgeBlock 10 563 4 0 := joinBlocks grp23.2.2.2 b384
  have b386 : edgeBlock 10 563 4 16 := by decide +kernel
  have b387 : edgeBlock 10 563 5 0 := joinBlocks b385 b386
  have b388 : edgeBlock 10 563 5 32 := by decide +kernel
  have b389 : edgeBlock 10 563 6 0 := joinBlocks b387 b388
  have b390 : edgeBlock 10 563 6 64 := by decide +kernel
  have b391 : edgeBlock 10 563 7 0 := joinBlocks b389 b390
  have b392 : edgeBlock 10 563 7 128 := by decide +kernel
  have b393 : edgeBlock 10 563 8 0 := joinBlocks b391 b392
  have b394 : edgeBlock 10 563 8 256 := by decide +kernel
  have b395 : edgeBlock 10 563 9 0 := joinBlocks b393 b394
  have b396 : edgeBlock 10 563 9 512 := by decide +kernel
  have b397 : edgeBlock 10 563 10 0 := joinBlocks b395 b396
  have b398 : passed 11 563 := fromEdges (by decide +kernel) b397
  have b399 : edgeBlock 11 19 0 19 := fromChild (p := 563) (by decide +kernel) b398
  exact ⟨b398, b399⟩

set_option maxHeartbeats 0 in
private theorem grp25 : edgeBlock 11 19 5 0 ∧ edgeBlock 11 19 4 32 ∧ edgeBlock 11 19 2 48 ∧ edgeBlock 11 19 2 52 := by
  have b400 : edgeBlock 11 19 1 18 := joinBlocks grp23.2.2.1 grp24.2
  have b401 : edgeBlock 11 19 2 16 := joinBlocks grp23.2.1 b400
  have b402 : edgeBlock 11 19 2 20 := by decide +kernel
  have b403 : edgeBlock 11 19 3 16 := joinBlocks b401 b402
  have b404 : edgeBlock 11 19 3 24 := by decide +kernel
  have b405 : edgeBlock 11 19 4 16 := joinBlocks b403 b404
  have b406 : edgeBlock 11 19 5 0 := joinBlocks grp23.1 b405
  have b407 : edgeBlock 11 19 2 32 := by decide +kernel
  have b408 : edgeBlock 11 19 2 36 := by decide +kernel
  have b409 : edgeBlock 11 19 3 32 := joinBlocks b407 b408
  have b410 : edgeBlock 11 19 3 40 := by decide +kernel
  have b411 : edgeBlock 11 19 4 32 := joinBlocks b409 b410
  have b412 : edgeBlock 11 19 1 48 := by decide +kernel
  have b413 : edgeBlock 11 19 1 50 := by decide +kernel
  have b414 : edgeBlock 11 19 2 48 := joinBlocks b412 b413
  have b415 : edgeBlock 11 19 2 52 := by decide +kernel
  exact ⟨b406, b411, b414, b415⟩

set_option maxHeartbeats 0 in
private theorem grp26 : edgeBlock 11 19 7 0 ∧ edgeBlock 11 19 7 128 := by
  have b416 : edgeBlock 11 19 3 48 := joinBlocks grp25.2.2.1 grp25.2.2.2
  have b417 : edgeBlock 11 19 3 56 := by decide +kernel
  have b418 : edgeBlock 11 19 4 48 := joinBlocks b416 b417
  have b419 : edgeBlock 11 19 5 32 := joinBlocks grp25.2.1 b418
  have b420 : edgeBlock 11 19 6 0 := joinBlocks grp25.1 b419
  have b421 : edgeBlock 11 19 4 64 := by decide +kernel
  have b422 : edgeBlock 11 19 4 80 := by decide +kernel
  have b423 : edgeBlock 11 19 5 64 := joinBlocks b421 b422
  have b424 : edgeBlock 11 19 5 96 := by decide +kernel
  have b425 : edgeBlock 11 19 6 64 := joinBlocks b423 b424
  have b426 : edgeBlock 11 19 7 0 := joinBlocks b420 b425
  have b427 : edgeBlock 11 19 5 128 := by decide +kernel
  have b428 : edgeBlock 11 19 5 160 := by decide +kernel
  have b429 : edgeBlock 11 19 6 128 := joinBlocks b427 b428
  have b430 : edgeBlock 11 19 6 192 := by decide +kernel
  have b431 : edgeBlock 11 19 7 128 := joinBlocks b429 b430
  exact ⟨b426, b431⟩

set_option maxHeartbeats 0 in
private theorem grp27 : seedBlock 1 0 ∧ edgeBlock 9 769 2 0 := by
  have b432 : edgeBlock 11 19 8 0 := joinBlocks grp26.1 grp26.2
  have b433 : edgeBlock 11 19 8 256 := by decide +kernel
  have b434 : edgeBlock 11 19 9 0 := joinBlocks b432 b433
  have b435 : edgeBlock 11 19 9 512 := by decide +kernel
  have b436 : edgeBlock 11 19 10 0 := joinBlocks b434 b435
  have b437 : edgeBlock 11 19 10 1024 := by decide +kernel
  have b438 : edgeBlock 11 19 11 0 := joinBlocks b436 b437
  have b439 : edgeBlock 11 19 11 2048 := by decide +kernel
  have b440 : edgeBlock 11 19 12 0 := joinBlocks b438 b439
  have b441 : edgeBlock 11 19 12 4096 := by decide +kernel
  have b442 : edgeBlock 11 19 13 0 := joinBlocks b440 b441
  have b443 : passed 12 19 := fromEdges (by decide +kernel) b442
  have b444 : seedBlock 0 0 := seedFromChild b443
  have b445 : seedBlock 0 1 := by decide +kernel
  have b446 : seedBlock 1 0 := joinBlocks b444 b445
  have b447 : edgeBlock 9 769 2 0 := by decide +kernel
  exact ⟨b446, b447⟩

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 9 769 0 4 ∧ edgeBlock 9 769 0 5 := by
  have b448 : edgeBlock 8 11321 4 0 := by decide +kernel
  have b449 : edgeBlock 8 11321 4 16 := by decide +kernel
  have b450 : edgeBlock 8 11321 5 0 := joinBlocks b448 b449
  have b451 : edgeBlock 8 11321 5 32 := by decide +kernel
  have b452 : edgeBlock 8 11321 6 0 := joinBlocks b450 b451
  have b453 : edgeBlock 8 11321 6 64 := by decide +kernel
  have b454 : edgeBlock 8 11321 7 0 := joinBlocks b452 b453
  have b455 : edgeBlock 8 11321 7 128 := by decide +kernel
  have b456 : edgeBlock 8 11321 8 0 := joinBlocks b454 b455
  have b457 : edgeBlock 8 11321 8 256 := by decide +kernel
  have b458 : edgeBlock 8 11321 9 0 := joinBlocks b456 b457
  have b459 : edgeBlock 8 11321 9 512 := by decide +kernel
  have b460 : edgeBlock 8 11321 10 0 := joinBlocks b458 b459
  have b461 : passed 9 11321 := fromEdges (by decide +kernel) b460
  have b462 : edgeBlock 9 769 0 4 := fromChild (p := 11321) (by decide +kernel) b461
  have b463 : edgeBlock 9 769 0 5 := by decide +kernel
  exact ⟨b462, b463⟩

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 9 769 9 0 := by
  have b464 : edgeBlock 9 769 1 4 := joinBlocks grp28.1 grp28.2
  have b465 : edgeBlock 9 769 1 6 := by decide +kernel
  have b466 : edgeBlock 9 769 2 4 := joinBlocks b464 b465
  have b467 : edgeBlock 9 769 3 0 := joinBlocks grp27.2 b466
  have b468 : edgeBlock 9 769 3 8 := by decide +kernel
  have b469 : edgeBlock 9 769 4 0 := joinBlocks b467 b468
  have b470 : edgeBlock 9 769 4 16 := by decide +kernel
  have b471 : edgeBlock 9 769 5 0 := joinBlocks b469 b470
  have b472 : edgeBlock 9 769 5 32 := by decide +kernel
  have b473 : edgeBlock 9 769 6 0 := joinBlocks b471 b472
  have b474 : edgeBlock 9 769 6 64 := by decide +kernel
  have b475 : edgeBlock 9 769 7 0 := joinBlocks b473 b474
  have b476 : edgeBlock 9 769 7 128 := by decide +kernel
  have b477 : edgeBlock 9 769 8 0 := joinBlocks b475 b476
  have b478 : edgeBlock 9 769 8 256 := by decide +kernel
  have b479 : edgeBlock 9 769 9 0 := joinBlocks b477 b478
  exact b479

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 10 103 0 0 ∧ edgeBlock 9 557 1 0 ∧ edgeBlock 9 557 0 2 ∧ edgeBlock 5 524599 9 0 ∧ edgeBlock 5 524599 9 512 := by
  have b480 : edgeBlock 9 769 9 512 := by decide +kernel
  have b481 : edgeBlock 9 769 10 0 := joinBlocks grp29 b480
  have b482 : edgeBlock 9 769 10 1024 := by decide +kernel
  have b483 : edgeBlock 9 769 11 0 := joinBlocks b481 b482
  have b484 : edgeBlock 9 769 11 2048 := by decide +kernel
  have b485 : edgeBlock 9 769 12 0 := joinBlocks b483 b484
  have b486 : passed 10 769 := fromEdges (by decide +kernel) b485
  have b487 : edgeBlock 10 103 0 0 := fromChild (p := 769) (by decide +kernel) b486
  have b488 : edgeBlock 9 557 1 0 := by decide +kernel
  have b489 : edgeBlock 9 557 0 2 := by decide +kernel
  have b490 : edgeBlock 5 524599 7 0 := by decide +kernel
  have b491 : edgeBlock 5 524599 7 128 := by decide +kernel
  have b492 : edgeBlock 5 524599 8 0 := joinBlocks b490 b491
  have b493 : edgeBlock 5 524599 8 256 := by decide +kernel
  have b494 : edgeBlock 5 524599 9 0 := joinBlocks b492 b493
  have b495 : edgeBlock 5 524599 9 512 := by decide +kernel
  exact ⟨b487, b488, b489, b494, b495⟩

set_option maxHeartbeats 0 in
private theorem grp31 : edgeBlock 6 193741 6 0 ∧ edgeBlock 6 193741 6 64 := by
  have b496 : edgeBlock 5 524599 10 0 := joinBlocks grp30.2.2.2.1 grp30.2.2.2.2
  have b497 : passed 6 524599 := fromEdges (by decide +kernel) b496
  have b498 : edgeBlock 6 193741 0 0 := fromChild (p := 524599) (by decide +kernel) b497
  have b499 : edgeBlock 6 193741 0 1 := by decide +kernel
  have b500 : edgeBlock 6 193741 1 0 := joinBlocks b498 b499
  have b501 : edgeBlock 6 193741 1 2 := by decide +kernel
  have b502 : edgeBlock 6 193741 2 0 := joinBlocks b500 b501
  have b503 : edgeBlock 6 193741 2 4 := by decide +kernel
  have b504 : edgeBlock 6 193741 3 0 := joinBlocks b502 b503
  have b505 : edgeBlock 6 193741 3 8 := by decide +kernel
  have b506 : edgeBlock 6 193741 4 0 := joinBlocks b504 b505
  have b507 : edgeBlock 6 193741 4 16 := by decide +kernel
  have b508 : edgeBlock 6 193741 5 0 := joinBlocks b506 b507
  have b509 : edgeBlock 6 193741 5 32 := by decide +kernel
  have b510 : edgeBlock 6 193741 6 0 := joinBlocks b508 b509
  have b511 : edgeBlock 6 193741 6 64 := by decide +kernel
  exact ⟨b510, b511⟩

set_option maxHeartbeats 0 in
private theorem grp32 : edgeBlock 7 36697 3 0 ∧ edgeBlock 7 36697 3 8 := by
  have b512 : edgeBlock 6 193741 7 0 := joinBlocks grp31.1 grp31.2
  have b513 : edgeBlock 6 193741 7 128 := by decide +kernel
  have b514 : edgeBlock 6 193741 8 0 := joinBlocks b512 b513
  have b515 : edgeBlock 6 193741 8 256 := by decide +kernel
  have b516 : edgeBlock 6 193741 9 0 := joinBlocks b514 b515
  have b517 : edgeBlock 6 193741 9 512 := by decide +kernel
  have b518 : edgeBlock 6 193741 10 0 := joinBlocks b516 b517
  have b519 : passed 7 193741 := fromEdges (by decide +kernel) b518
  have b520 : edgeBlock 7 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b519
  have b521 : edgeBlock 7 36697 0 1 := by decide +kernel
  have b522 : edgeBlock 7 36697 1 0 := joinBlocks b520 b521
  have b523 : edgeBlock 7 36697 1 2 := by decide +kernel
  have b524 : edgeBlock 7 36697 2 0 := joinBlocks b522 b523
  have b525 : edgeBlock 7 36697 2 4 := by decide +kernel
  have b526 : edgeBlock 7 36697 3 0 := joinBlocks b524 b525
  have b527 : edgeBlock 7 36697 3 8 := by decide +kernel
  exact ⟨b526, b527⟩

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 8 7933 0 0 ∧ edgeBlock 8 7933 0 1 := by
  have b528 : edgeBlock 7 36697 4 0 := joinBlocks grp32.1 grp32.2
  have b529 : edgeBlock 7 36697 4 16 := by decide +kernel
  have b530 : edgeBlock 7 36697 5 0 := joinBlocks b528 b529
  have b531 : edgeBlock 7 36697 5 32 := by decide +kernel
  have b532 : edgeBlock 7 36697 6 0 := joinBlocks b530 b531
  have b533 : edgeBlock 7 36697 6 64 := by decide +kernel
  have b534 : edgeBlock 7 36697 7 0 := joinBlocks b532 b533
  have b535 : edgeBlock 7 36697 7 128 := by decide +kernel
  have b536 : edgeBlock 7 36697 8 0 := joinBlocks b534 b535
  have b537 : edgeBlock 7 36697 8 256 := by decide +kernel
  have b538 : edgeBlock 7 36697 9 0 := joinBlocks b536 b537
  have b539 : edgeBlock 7 36697 9 512 := by decide +kernel
  have b540 : edgeBlock 7 36697 10 0 := joinBlocks b538 b539
  have b541 : passed 8 36697 := fromEdges (by decide +kernel) b540
  have b542 : edgeBlock 8 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b541
  have b543 : edgeBlock 8 7933 0 1 := by decide +kernel
  exact ⟨b542, b543⟩

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 8 7933 8 0 ∧ edgeBlock 8 7933 8 256 := by
  have b544 : edgeBlock 8 7933 1 0 := joinBlocks grp33.1 grp33.2
  have b545 : edgeBlock 8 7933 1 2 := by decide +kernel
  have b546 : edgeBlock 8 7933 2 0 := joinBlocks b544 b545
  have b547 : edgeBlock 8 7933 2 4 := by decide +kernel
  have b548 : edgeBlock 8 7933 3 0 := joinBlocks b546 b547
  have b549 : edgeBlock 8 7933 3 8 := by decide +kernel
  have b550 : edgeBlock 8 7933 4 0 := joinBlocks b548 b549
  have b551 : edgeBlock 8 7933 4 16 := by decide +kernel
  have b552 : edgeBlock 8 7933 5 0 := joinBlocks b550 b551
  have b553 : edgeBlock 8 7933 5 32 := by decide +kernel
  have b554 : edgeBlock 8 7933 6 0 := joinBlocks b552 b553
  have b555 : edgeBlock 8 7933 6 64 := by decide +kernel
  have b556 : edgeBlock 8 7933 7 0 := joinBlocks b554 b555
  have b557 : edgeBlock 8 7933 7 128 := by decide +kernel
  have b558 : edgeBlock 8 7933 8 0 := joinBlocks b556 b557
  have b559 : edgeBlock 8 7933 8 256 := by decide +kernel
  exact ⟨b558, b559⟩

set_option maxHeartbeats 0 in
private theorem grp35 : edgeBlock 9 557 2 0 ∧ edgeBlock 7 25453 11 0 := by
  have b560 : edgeBlock 8 7933 9 0 := joinBlocks grp34.1 grp34.2
  have b561 : edgeBlock 8 7933 9 512 := by decide +kernel
  have b562 : edgeBlock 8 7933 10 0 := joinBlocks b560 b561
  have b563 : edgeBlock 8 7933 10 1024 := by decide +kernel
  have b564 : edgeBlock 8 7933 11 0 := joinBlocks b562 b563
  have b565 : passed 9 7933 := fromEdges (by decide +kernel) b564
  have b566 : edgeBlock 9 557 0 3 := fromChild (p := 7933) (by decide +kernel) b565
  have b567 : edgeBlock 9 557 1 2 := joinBlocks grp30.2.2.1 b566
  have b568 : edgeBlock 9 557 2 0 := joinBlocks grp30.2.1 b567
  have b569 : edgeBlock 7 25453 8 0 := by decide +kernel
  have b570 : edgeBlock 7 25453 8 256 := by decide +kernel
  have b571 : edgeBlock 7 25453 9 0 := joinBlocks b569 b570
  have b572 : edgeBlock 7 25453 9 512 := by decide +kernel
  have b573 : edgeBlock 7 25453 10 0 := joinBlocks b571 b572
  have b574 : edgeBlock 7 25453 10 1024 := by decide +kernel
  have b575 : edgeBlock 7 25453 11 0 := joinBlocks b573 b574
  exact ⟨b568, b575⟩

set_option maxHeartbeats 0 in
private theorem grp36 : edgeBlock 8 4679 7 0 := by
  have b576 : passed 8 25453 := fromEdges (by decide +kernel) grp35.2
  have b577 : edgeBlock 8 4679 0 0 := fromChild (p := 25453) (by decide +kernel) b576
  have b578 : edgeBlock 8 4679 0 1 := by decide +kernel
  have b579 : edgeBlock 8 4679 1 0 := joinBlocks b577 b578
  have b580 : edgeBlock 8 4679 1 2 := by decide +kernel
  have b581 : edgeBlock 8 4679 2 0 := joinBlocks b579 b580
  have b582 : edgeBlock 8 4679 2 4 := by decide +kernel
  have b583 : edgeBlock 8 4679 3 0 := joinBlocks b581 b582
  have b584 : edgeBlock 8 4679 3 8 := by decide +kernel
  have b585 : edgeBlock 8 4679 4 0 := joinBlocks b583 b584
  have b586 : edgeBlock 8 4679 4 16 := by decide +kernel
  have b587 : edgeBlock 8 4679 5 0 := joinBlocks b585 b586
  have b588 : edgeBlock 8 4679 5 32 := by decide +kernel
  have b589 : edgeBlock 8 4679 6 0 := joinBlocks b587 b588
  have b590 : edgeBlock 8 4679 6 64 := by decide +kernel
  have b591 : edgeBlock 8 4679 7 0 := joinBlocks b589 b590
  exact b591

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 9 557 1 4 ∧ edgeBlock 9 557 0 6 ∧ edgeBlock 8 15013 9 0 := by
  have b592 : edgeBlock 8 4679 7 128 := by decide +kernel
  have b593 : edgeBlock 8 4679 8 0 := joinBlocks grp36 b592
  have b594 : edgeBlock 8 4679 8 256 := by decide +kernel
  have b595 : edgeBlock 8 4679 9 0 := joinBlocks b593 b594
  have b596 : edgeBlock 8 4679 9 512 := by decide +kernel
  have b597 : edgeBlock 8 4679 10 0 := joinBlocks b595 b596
  have b598 : edgeBlock 8 4679 10 1024 := by decide +kernel
  have b599 : edgeBlock 8 4679 11 0 := joinBlocks b597 b598
  have b600 : passed 9 4679 := fromEdges (by decide +kernel) b599
  have b601 : edgeBlock 9 557 0 4 := fromChild (p := 4679) (by decide +kernel) b600
  have b602 : edgeBlock 9 557 0 5 := by decide +kernel
  have b603 : edgeBlock 9 557 1 4 := joinBlocks b601 b602
  have b604 : edgeBlock 9 557 0 6 := by decide +kernel
  have b605 : edgeBlock 8 15013 8 0 := by decide +kernel
  have b606 : edgeBlock 8 15013 8 256 := by decide +kernel
  have b607 : edgeBlock 8 15013 9 0 := joinBlocks b605 b606
  exact ⟨b603, b604, b607⟩

set_option maxHeartbeats 0 in
private theorem grp38 : edgeBlock 9 557 3 0 ∧ edgeBlock 9 557 2 8 ∧ edgeBlock 8 9791 9 0 ∧ edgeBlock 8 9791 9 512 := by
  have b608 : edgeBlock 8 15013 9 512 := by decide +kernel
  have b609 : edgeBlock 8 15013 10 0 := joinBlocks grp37.2.2 b608
  have b610 : passed 9 15013 := fromEdges (by decide +kernel) b609
  have b611 : edgeBlock 9 557 0 7 := fromChild (p := 15013) (by decide +kernel) b610
  have b612 : edgeBlock 9 557 1 6 := joinBlocks grp37.2.1 b611
  have b613 : edgeBlock 9 557 2 4 := joinBlocks grp37.1 b612
  have b614 : edgeBlock 9 557 3 0 := joinBlocks grp35.1 b613
  have b615 : edgeBlock 9 557 1 8 := by decide +kernel
  have b616 : edgeBlock 9 557 1 10 := by decide +kernel
  have b617 : edgeBlock 9 557 2 8 := joinBlocks b615 b616
  have b618 : edgeBlock 8 9791 7 0 := by decide +kernel
  have b619 : edgeBlock 8 9791 7 128 := by decide +kernel
  have b620 : edgeBlock 8 9791 8 0 := joinBlocks b618 b619
  have b621 : edgeBlock 8 9791 8 256 := by decide +kernel
  have b622 : edgeBlock 8 9791 9 0 := joinBlocks b620 b621
  have b623 : edgeBlock 8 9791 9 512 := by decide +kernel
  exact ⟨b614, b617, b622, b623⟩

set_option maxHeartbeats 0 in
private theorem grp39 : edgeBlock 9 557 7 0 ∧ edgeBlock 9 557 7 128 := by
  have b624 : edgeBlock 8 9791 10 0 := joinBlocks grp38.2.2.1 grp38.2.2.2
  have b625 : passed 9 9791 := fromEdges (by decide +kernel) b624
  have b626 : edgeBlock 9 557 0 12 := fromChild (p := 9791) (by decide +kernel) b625
  have b627 : edgeBlock 9 557 0 13 := by decide +kernel
  have b628 : edgeBlock 9 557 1 12 := joinBlocks b626 b627
  have b629 : edgeBlock 9 557 1 14 := by decide +kernel
  have b630 : edgeBlock 9 557 2 12 := joinBlocks b628 b629
  have b631 : edgeBlock 9 557 3 8 := joinBlocks grp38.2.1 b630
  have b632 : edgeBlock 9 557 4 0 := joinBlocks grp38.1 b631
  have b633 : edgeBlock 9 557 4 16 := by decide +kernel
  have b634 : edgeBlock 9 557 5 0 := joinBlocks b632 b633
  have b635 : edgeBlock 9 557 5 32 := by decide +kernel
  have b636 : edgeBlock 9 557 6 0 := joinBlocks b634 b635
  have b637 : edgeBlock 9 557 6 64 := by decide +kernel
  have b638 : edgeBlock 9 557 7 0 := joinBlocks b636 b637
  have b639 : edgeBlock 9 557 7 128 := by decide +kernel
  exact ⟨b638, b639⟩

set_option maxHeartbeats 0 in
private theorem grp40 : edgeBlock 10 103 2 0 ∧ edgeBlock 10 103 1 4 ∧ edgeBlock 10 103 0 6 := by
  have b640 : edgeBlock 9 557 8 0 := joinBlocks grp39.1 grp39.2
  have b641 : edgeBlock 9 557 8 256 := by decide +kernel
  have b642 : edgeBlock 9 557 9 0 := joinBlocks b640 b641
  have b643 : edgeBlock 9 557 9 512 := by decide +kernel
  have b644 : edgeBlock 9 557 10 0 := joinBlocks b642 b643
  have b645 : edgeBlock 9 557 10 1024 := by decide +kernel
  have b646 : edgeBlock 9 557 11 0 := joinBlocks b644 b645
  have b647 : edgeBlock 9 557 11 2048 := by decide +kernel
  have b648 : edgeBlock 9 557 12 0 := joinBlocks b646 b647
  have b649 : passed 10 557 := fromEdges (by decide +kernel) b648
  have b650 : edgeBlock 10 103 0 1 := fromChild (p := 557) (by decide +kernel) b649
  have b651 : edgeBlock 10 103 1 0 := joinBlocks grp30.1 b650
  have b652 : edgeBlock 10 103 1 2 := by decide +kernel
  have b653 : edgeBlock 10 103 2 0 := joinBlocks b651 b652
  have b654 : edgeBlock 10 103 1 4 := by decide +kernel
  have b655 : edgeBlock 10 103 0 6 := by decide +kernel
  exact ⟨b653, b654, b655⟩

set_option maxHeartbeats 0 in
private theorem grp41 : passed 9 6899 := by
  have b656 : edgeBlock 8 6899 4 0 := by decide +kernel
  have b657 : edgeBlock 8 6899 4 16 := by decide +kernel
  have b658 : edgeBlock 8 6899 5 0 := joinBlocks b656 b657
  have b659 : edgeBlock 8 6899 5 32 := by decide +kernel
  have b660 : edgeBlock 8 6899 6 0 := joinBlocks b658 b659
  have b661 : edgeBlock 8 6899 6 64 := by decide +kernel
  have b662 : edgeBlock 8 6899 7 0 := joinBlocks b660 b661
  have b663 : edgeBlock 8 6899 7 128 := by decide +kernel
  have b664 : edgeBlock 8 6899 8 0 := joinBlocks b662 b663
  have b665 : edgeBlock 8 6899 8 256 := by decide +kernel
  have b666 : edgeBlock 8 6899 9 0 := joinBlocks b664 b665
  have b667 : edgeBlock 8 6899 9 512 := by decide +kernel
  have b668 : edgeBlock 8 6899 10 0 := joinBlocks b666 b667
  have b669 : edgeBlock 8 6899 10 1024 := by decide +kernel
  have b670 : edgeBlock 8 6899 11 0 := joinBlocks b668 b669
  have b671 : passed 9 6899 := fromEdges (by decide +kernel) b670
  exact b671

set_option maxHeartbeats 0 in
private theorem grp42 : edgeBlock 9 1327 7 0 ∧ edgeBlock 9 1327 7 128 := by
  have b672 : edgeBlock 9 1327 0 0 := fromChild (p := 6899) (by decide +kernel) grp41
  have b673 : edgeBlock 9 1327 0 1 := by decide +kernel
  have b674 : edgeBlock 9 1327 1 0 := joinBlocks b672 b673
  have b675 : edgeBlock 9 1327 1 2 := by decide +kernel
  have b676 : edgeBlock 9 1327 2 0 := joinBlocks b674 b675
  have b677 : edgeBlock 9 1327 2 4 := by decide +kernel
  have b678 : edgeBlock 9 1327 3 0 := joinBlocks b676 b677
  have b679 : edgeBlock 9 1327 3 8 := by decide +kernel
  have b680 : edgeBlock 9 1327 4 0 := joinBlocks b678 b679
  have b681 : edgeBlock 9 1327 4 16 := by decide +kernel
  have b682 : edgeBlock 9 1327 5 0 := joinBlocks b680 b681
  have b683 : edgeBlock 9 1327 5 32 := by decide +kernel
  have b684 : edgeBlock 9 1327 6 0 := joinBlocks b682 b683
  have b685 : edgeBlock 9 1327 6 64 := by decide +kernel
  have b686 : edgeBlock 9 1327 7 0 := joinBlocks b684 b685
  have b687 : edgeBlock 9 1327 7 128 := by decide +kernel
  exact ⟨b686, b687⟩

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 10 103 3 0 ∧ edgeBlock 10 103 0 8 ∧ edgeBlock 9 2089 10 0 := by
  have b688 : edgeBlock 9 1327 8 0 := joinBlocks grp42.1 grp42.2
  have b689 : edgeBlock 9 1327 8 256 := by decide +kernel
  have b690 : edgeBlock 9 1327 9 0 := joinBlocks b688 b689
  have b691 : edgeBlock 9 1327 9 512 := by decide +kernel
  have b692 : edgeBlock 9 1327 10 0 := joinBlocks b690 b691
  have b693 : edgeBlock 9 1327 10 1024 := by decide +kernel
  have b694 : edgeBlock 9 1327 11 0 := joinBlocks b692 b693
  have b695 : passed 10 1327 := fromEdges (by decide +kernel) b694
  have b696 : edgeBlock 10 103 0 7 := fromChild (p := 1327) (by decide +kernel) b695
  have b697 : edgeBlock 10 103 1 6 := joinBlocks grp40.2.2 b696
  have b698 : edgeBlock 10 103 2 4 := joinBlocks grp40.2.1 b697
  have b699 : edgeBlock 10 103 3 0 := joinBlocks grp40.1 b698
  have b700 : edgeBlock 10 103 0 8 := by decide +kernel
  have b701 : edgeBlock 9 2089 9 0 := by decide +kernel
  have b702 : edgeBlock 9 2089 9 512 := by decide +kernel
  have b703 : edgeBlock 9 2089 10 0 := joinBlocks b701 b702
  exact ⟨b699, b700, b703⟩

set_option maxHeartbeats 0 in
private theorem grp44 : edgeBlock 10 103 4 0 ∧ edgeBlock 8 12959 6 0 ∧ edgeBlock 8 12959 6 64 := by
  have b704 : passed 10 2089 := fromEdges (by decide +kernel) grp43.2.2
  have b705 : edgeBlock 10 103 0 9 := fromChild (p := 2089) (by decide +kernel) b704
  have b706 : edgeBlock 10 103 1 8 := joinBlocks grp43.2.1 b705
  have b707 : edgeBlock 10 103 1 10 := by decide +kernel
  have b708 : edgeBlock 10 103 2 8 := joinBlocks b706 b707
  have b709 : edgeBlock 10 103 2 12 := by decide +kernel
  have b710 : edgeBlock 10 103 3 8 := joinBlocks b708 b709
  have b711 : edgeBlock 10 103 4 0 := joinBlocks grp43.1 b710
  have b712 : edgeBlock 8 12959 3 0 := by decide +kernel
  have b713 : edgeBlock 8 12959 3 8 := by decide +kernel
  have b714 : edgeBlock 8 12959 4 0 := joinBlocks b712 b713
  have b715 : edgeBlock 8 12959 4 16 := by decide +kernel
  have b716 : edgeBlock 8 12959 5 0 := joinBlocks b714 b715
  have b717 : edgeBlock 8 12959 5 32 := by decide +kernel
  have b718 : edgeBlock 8 12959 6 0 := joinBlocks b716 b717
  have b719 : edgeBlock 8 12959 6 64 := by decide +kernel
  exact ⟨b711, b718, b719⟩

set_option maxHeartbeats 0 in
private theorem grp45 : edgeBlock 9 3191 3 0 ∧ edgeBlock 9 3191 3 8 := by
  have b720 : edgeBlock 8 12959 7 0 := joinBlocks grp44.2.1 grp44.2.2
  have b721 : edgeBlock 8 12959 7 128 := by decide +kernel
  have b722 : edgeBlock 8 12959 8 0 := joinBlocks b720 b721
  have b723 : edgeBlock 8 12959 8 256 := by decide +kernel
  have b724 : edgeBlock 8 12959 9 0 := joinBlocks b722 b723
  have b725 : edgeBlock 8 12959 9 512 := by decide +kernel
  have b726 : edgeBlock 8 12959 10 0 := joinBlocks b724 b725
  have b727 : passed 9 12959 := fromEdges (by decide +kernel) b726
  have b728 : edgeBlock 9 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b727
  have b729 : edgeBlock 9 3191 0 1 := by decide +kernel
  have b730 : edgeBlock 9 3191 1 0 := joinBlocks b728 b729
  have b731 : edgeBlock 9 3191 1 2 := by decide +kernel
  have b732 : edgeBlock 9 3191 2 0 := joinBlocks b730 b731
  have b733 : edgeBlock 9 3191 2 4 := by decide +kernel
  have b734 : edgeBlock 9 3191 3 0 := joinBlocks b732 b733
  have b735 : edgeBlock 9 3191 3 8 := by decide +kernel
  exact ⟨b734, b735⟩

set_option maxHeartbeats 0 in
private theorem grp46 : edgeBlock 10 103 0 16 ∧ edgeBlock 10 103 0 17 := by
  have b736 : edgeBlock 9 3191 4 0 := joinBlocks grp45.1 grp45.2
  have b737 : edgeBlock 9 3191 4 16 := by decide +kernel
  have b738 : edgeBlock 9 3191 5 0 := joinBlocks b736 b737
  have b739 : edgeBlock 9 3191 5 32 := by decide +kernel
  have b740 : edgeBlock 9 3191 6 0 := joinBlocks b738 b739
  have b741 : edgeBlock 9 3191 6 64 := by decide +kernel
  have b742 : edgeBlock 9 3191 7 0 := joinBlocks b740 b741
  have b743 : edgeBlock 9 3191 7 128 := by decide +kernel
  have b744 : edgeBlock 9 3191 8 0 := joinBlocks b742 b743
  have b745 : edgeBlock 9 3191 8 256 := by decide +kernel
  have b746 : edgeBlock 9 3191 9 0 := joinBlocks b744 b745
  have b747 : edgeBlock 9 3191 9 512 := by decide +kernel
  have b748 : edgeBlock 9 3191 10 0 := joinBlocks b746 b747
  have b749 : passed 10 3191 := fromEdges (by decide +kernel) b748
  have b750 : edgeBlock 10 103 0 16 := fromChild (p := 3191) (by decide +kernel) b749
  have b751 : edgeBlock 10 103 0 17 := by decide +kernel
  exact ⟨b750, b751⟩

set_option maxHeartbeats 0 in
private theorem grp47 : edgeBlock 10 103 6 0 := by
  have b752 : edgeBlock 10 103 1 16 := joinBlocks grp46.1 grp46.2
  have b753 : edgeBlock 10 103 1 18 := by decide +kernel
  have b754 : edgeBlock 10 103 2 16 := joinBlocks b752 b753
  have b755 : edgeBlock 10 103 2 20 := by decide +kernel
  have b756 : edgeBlock 10 103 3 16 := joinBlocks b754 b755
  have b757 : edgeBlock 10 103 2 24 := by decide +kernel
  have b758 : edgeBlock 10 103 1 28 := by decide +kernel
  have b759 : edgeBlock 10 103 1 30 := by decide +kernel
  have b760 : edgeBlock 10 103 2 28 := joinBlocks b758 b759
  have b761 : edgeBlock 10 103 3 24 := joinBlocks b757 b760
  have b762 : edgeBlock 10 103 4 16 := joinBlocks b756 b761
  have b763 : edgeBlock 10 103 5 0 := joinBlocks grp44.1 b762
  have b764 : edgeBlock 10 103 4 32 := by decide +kernel
  have b765 : edgeBlock 10 103 4 48 := by decide +kernel
  have b766 : edgeBlock 10 103 5 32 := joinBlocks b764 b765
  have b767 : edgeBlock 10 103 6 0 := joinBlocks b763 b766
  exact b767

set_option maxHeartbeats 0 in
private theorem grp48 : edgeBlock 11 23 0 0 := by
  have b768 : edgeBlock 10 103 6 64 := by decide +kernel
  have b769 : edgeBlock 10 103 7 0 := joinBlocks grp47 b768
  have b770 : edgeBlock 10 103 7 128 := by decide +kernel
  have b771 : edgeBlock 10 103 8 0 := joinBlocks b769 b770
  have b772 : edgeBlock 10 103 8 256 := by decide +kernel
  have b773 : edgeBlock 10 103 9 0 := joinBlocks b771 b772
  have b774 : edgeBlock 10 103 9 512 := by decide +kernel
  have b775 : edgeBlock 10 103 10 0 := joinBlocks b773 b774
  have b776 : edgeBlock 10 103 10 1024 := by decide +kernel
  have b777 : edgeBlock 10 103 11 0 := joinBlocks b775 b776
  have b778 : edgeBlock 10 103 11 2048 := by decide +kernel
  have b779 : edgeBlock 10 103 12 0 := joinBlocks b777 b778
  have b780 : edgeBlock 10 103 12 4096 := by decide +kernel
  have b781 : edgeBlock 10 103 13 0 := joinBlocks b779 b780
  have b782 : passed 11 103 := fromEdges (by decide +kernel) b781
  have b783 : edgeBlock 11 23 0 0 := fromChild (p := 103) (by decide +kernel) b782
  exact b783

set_option maxHeartbeats 0 in
private theorem grp49 : edgeBlock 11 23 1 0 ∧ edgeBlock 11 23 0 2 ∧ edgeBlock 9 887 7 0 := by
  have b784 : edgeBlock 11 23 0 1 := by decide +kernel
  have b785 : edgeBlock 11 23 1 0 := joinBlocks grp48 b784
  have b786 : edgeBlock 11 23 0 2 := by decide +kernel
  have b787 : edgeBlock 9 887 1 0 := by decide +kernel
  have b788 : edgeBlock 9 887 1 2 := by decide +kernel
  have b789 : edgeBlock 9 887 2 0 := joinBlocks b787 b788
  have b790 : edgeBlock 9 887 2 4 := by decide +kernel
  have b791 : edgeBlock 9 887 3 0 := joinBlocks b789 b790
  have b792 : edgeBlock 9 887 3 8 := by decide +kernel
  have b793 : edgeBlock 9 887 4 0 := joinBlocks b791 b792
  have b794 : edgeBlock 9 887 4 16 := by decide +kernel
  have b795 : edgeBlock 9 887 5 0 := joinBlocks b793 b794
  have b796 : edgeBlock 9 887 5 32 := by decide +kernel
  have b797 : edgeBlock 9 887 6 0 := joinBlocks b795 b796
  have b798 : edgeBlock 9 887 6 64 := by decide +kernel
  have b799 : edgeBlock 9 887 7 0 := joinBlocks b797 b798
  exact ⟨b785, b786, b799⟩

set_option maxHeartbeats 0 in
private theorem grp50 : edgeBlock 10 191 2 0 := by
  have b800 : edgeBlock 9 887 7 128 := by decide +kernel
  have b801 : edgeBlock 9 887 8 0 := joinBlocks grp49.2.2 b800
  have b802 : edgeBlock 9 887 8 256 := by decide +kernel
  have b803 : edgeBlock 9 887 9 0 := joinBlocks b801 b802
  have b804 : edgeBlock 9 887 9 512 := by decide +kernel
  have b805 : edgeBlock 9 887 10 0 := joinBlocks b803 b804
  have b806 : edgeBlock 9 887 10 1024 := by decide +kernel
  have b807 : edgeBlock 9 887 11 0 := joinBlocks b805 b806
  have b808 : edgeBlock 9 887 11 2048 := by decide +kernel
  have b809 : edgeBlock 9 887 12 0 := joinBlocks b807 b808
  have b810 : passed 10 887 := fromEdges (by decide +kernel) b809
  have b811 : edgeBlock 10 191 0 0 := fromChild (p := 887) (by decide +kernel) b810
  have b812 : edgeBlock 10 191 0 1 := by decide +kernel
  have b813 : edgeBlock 10 191 1 0 := joinBlocks b811 b812
  have b814 : edgeBlock 10 191 1 2 := by decide +kernel
  have b815 : edgeBlock 10 191 2 0 := joinBlocks b813 b814
  exact b815

set_option maxHeartbeats 0 in
private theorem grp51 : edgeBlock 10 191 3 0 ∧ edgeBlock 10 191 2 8 ∧ edgeBlock 10 191 0 12 ∧ edgeBlock 9 4253 7 0 ∧ edgeBlock 9 4253 7 128 := by
  have b816 : edgeBlock 10 191 2 4 := by decide +kernel
  have b817 : edgeBlock 10 191 3 0 := joinBlocks grp50 b816
  have b818 : edgeBlock 10 191 2 8 := by decide +kernel
  have b819 : edgeBlock 10 191 0 12 := by decide +kernel
  have b820 : edgeBlock 9 4253 2 0 := by decide +kernel
  have b821 : edgeBlock 9 4253 2 4 := by decide +kernel
  have b822 : edgeBlock 9 4253 3 0 := joinBlocks b820 b821
  have b823 : edgeBlock 9 4253 3 8 := by decide +kernel
  have b824 : edgeBlock 9 4253 4 0 := joinBlocks b822 b823
  have b825 : edgeBlock 9 4253 4 16 := by decide +kernel
  have b826 : edgeBlock 9 4253 5 0 := joinBlocks b824 b825
  have b827 : edgeBlock 9 4253 5 32 := by decide +kernel
  have b828 : edgeBlock 9 4253 6 0 := joinBlocks b826 b827
  have b829 : edgeBlock 9 4253 6 64 := by decide +kernel
  have b830 : edgeBlock 9 4253 7 0 := joinBlocks b828 b829
  have b831 : edgeBlock 9 4253 7 128 := by decide +kernel
  exact ⟨b817, b818, b819, b830, b831⟩

set_option maxHeartbeats 0 in
private theorem grp52 : edgeBlock 10 191 7 0 := by
  have b832 : edgeBlock 9 4253 8 0 := joinBlocks grp51.2.2.2.1 grp51.2.2.2.2
  have b833 : edgeBlock 9 4253 8 256 := by decide +kernel
  have b834 : edgeBlock 9 4253 9 0 := joinBlocks b832 b833
  have b835 : passed 10 4253 := fromEdges (by decide +kernel) b834
  have b836 : edgeBlock 10 191 0 13 := fromChild (p := 4253) (by decide +kernel) b835
  have b837 : edgeBlock 10 191 1 12 := joinBlocks grp51.2.2.1 b836
  have b838 : edgeBlock 10 191 1 14 := by decide +kernel
  have b839 : edgeBlock 10 191 2 12 := joinBlocks b837 b838
  have b840 : edgeBlock 10 191 3 8 := joinBlocks grp51.2.1 b839
  have b841 : edgeBlock 10 191 4 0 := joinBlocks grp51.1 b840
  have b842 : edgeBlock 10 191 4 16 := by decide +kernel
  have b843 : edgeBlock 10 191 5 0 := joinBlocks b841 b842
  have b844 : edgeBlock 10 191 5 32 := by decide +kernel
  have b845 : edgeBlock 10 191 6 0 := joinBlocks b843 b844
  have b846 : edgeBlock 10 191 6 64 := by decide +kernel
  have b847 : edgeBlock 10 191 7 0 := joinBlocks b845 b846
  exact b847

set_option maxHeartbeats 0 in
private theorem grp53 : edgeBlock 11 23 2 0 ∧ edgeBlock 11 23 1 4 ∧ edgeBlock 11 23 0 6 := by
  have b848 : edgeBlock 10 191 7 128 := by decide +kernel
  have b849 : edgeBlock 10 191 8 0 := joinBlocks grp52 b848
  have b850 : edgeBlock 10 191 8 256 := by decide +kernel
  have b851 : edgeBlock 10 191 9 0 := joinBlocks b849 b850
  have b852 : edgeBlock 10 191 9 512 := by decide +kernel
  have b853 : edgeBlock 10 191 10 0 := joinBlocks b851 b852
  have b854 : edgeBlock 10 191 10 1024 := by decide +kernel
  have b855 : edgeBlock 10 191 11 0 := joinBlocks b853 b854
  have b856 : edgeBlock 10 191 11 2048 := by decide +kernel
  have b857 : edgeBlock 10 191 12 0 := joinBlocks b855 b856
  have b858 : passed 11 191 := fromEdges (by decide +kernel) b857
  have b859 : edgeBlock 11 23 0 3 := fromChild (p := 191) (by decide +kernel) b858
  have b860 : edgeBlock 11 23 1 2 := joinBlocks grp49.2.1 b859
  have b861 : edgeBlock 11 23 2 0 := joinBlocks grp49.1 b860
  have b862 : edgeBlock 11 23 1 4 := by decide +kernel
  have b863 : edgeBlock 11 23 0 6 := by decide +kernel
  exact ⟨b861, b862, b863⟩

set_option maxHeartbeats 0 in
private theorem grp54 : edgeBlock 11 23 3 0 ∧ edgeBlock 11 23 2 8 ∧ edgeBlock 11 23 1 12 ∧ edgeBlock 11 23 0 14 ∧ edgeBlock 9 4019 4 0 := by
  have b864 : edgeBlock 11 23 0 7 := fromChild (p := 347) (by decide +kernel) grp20.1
  have b865 : edgeBlock 11 23 1 6 := joinBlocks grp53.2.2 b864
  have b866 : edgeBlock 11 23 2 4 := joinBlocks grp53.2.1 b865
  have b867 : edgeBlock 11 23 3 0 := joinBlocks grp53.1 b866
  have b868 : edgeBlock 11 23 2 8 := by decide +kernel
  have b869 : edgeBlock 11 23 1 12 := by decide +kernel
  have b870 : edgeBlock 11 23 0 14 := by decide +kernel
  have b871 : edgeBlock 9 4019 0 0 := by decide +kernel
  have b872 : edgeBlock 9 4019 0 1 := by decide +kernel
  have b873 : edgeBlock 9 4019 1 0 := joinBlocks b871 b872
  have b874 : edgeBlock 9 4019 1 2 := by decide +kernel
  have b875 : edgeBlock 9 4019 2 0 := joinBlocks b873 b874
  have b876 : edgeBlock 9 4019 2 4 := by decide +kernel
  have b877 : edgeBlock 9 4019 3 0 := joinBlocks b875 b876
  have b878 : edgeBlock 9 4019 3 8 := by decide +kernel
  have b879 : edgeBlock 9 4019 4 0 := joinBlocks b877 b878
  exact ⟨b867, b868, b869, b870, b879⟩

set_option maxHeartbeats 0 in
private theorem grp55 : edgeBlock 10 659 1 0 := by
  have b880 : edgeBlock 9 4019 4 16 := by decide +kernel
  have b881 : edgeBlock 9 4019 5 0 := joinBlocks grp54.2.2.2.2 b880
  have b882 : edgeBlock 9 4019 5 32 := by decide +kernel
  have b883 : edgeBlock 9 4019 6 0 := joinBlocks b881 b882
  have b884 : edgeBlock 9 4019 6 64 := by decide +kernel
  have b885 : edgeBlock 9 4019 7 0 := joinBlocks b883 b884
  have b886 : edgeBlock 9 4019 7 128 := by decide +kernel
  have b887 : edgeBlock 9 4019 8 0 := joinBlocks b885 b886
  have b888 : edgeBlock 9 4019 8 256 := by decide +kernel
  have b889 : edgeBlock 9 4019 9 0 := joinBlocks b887 b888
  have b890 : edgeBlock 9 4019 9 512 := by decide +kernel
  have b891 : edgeBlock 9 4019 10 0 := joinBlocks b889 b890
  have b892 : passed 10 4019 := fromEdges (by decide +kernel) b891
  have b893 : edgeBlock 10 659 0 0 := fromChild (p := 4019) (by decide +kernel) b892
  have b894 : edgeBlock 10 659 0 1 := by decide +kernel
  have b895 : edgeBlock 10 659 1 0 := joinBlocks b893 b894
  exact b895

set_option maxHeartbeats 0 in
private theorem grp56 : edgeBlock 10 659 9 0 := by
  have b896 : edgeBlock 10 659 1 2 := by decide +kernel
  have b897 : edgeBlock 10 659 2 0 := joinBlocks grp55 b896
  have b898 : edgeBlock 10 659 2 4 := by decide +kernel
  have b899 : edgeBlock 10 659 3 0 := joinBlocks b897 b898
  have b900 : edgeBlock 10 659 3 8 := by decide +kernel
  have b901 : edgeBlock 10 659 4 0 := joinBlocks b899 b900
  have b902 : edgeBlock 10 659 4 16 := by decide +kernel
  have b903 : edgeBlock 10 659 5 0 := joinBlocks b901 b902
  have b904 : edgeBlock 10 659 5 32 := by decide +kernel
  have b905 : edgeBlock 10 659 6 0 := joinBlocks b903 b904
  have b906 : edgeBlock 10 659 6 64 := by decide +kernel
  have b907 : edgeBlock 10 659 7 0 := joinBlocks b905 b906
  have b908 : edgeBlock 10 659 7 128 := by decide +kernel
  have b909 : edgeBlock 10 659 8 0 := joinBlocks b907 b908
  have b910 : edgeBlock 10 659 8 256 := by decide +kernel
  have b911 : edgeBlock 10 659 9 0 := joinBlocks b909 b910
  exact b911

set_option maxHeartbeats 0 in
private theorem grp57 : edgeBlock 11 23 4 0 ∧ edgeBlock 11 23 3 16 ∧ edgeBlock 11 23 3 24 := by
  have b912 : edgeBlock 10 659 9 512 := by decide +kernel
  have b913 : edgeBlock 10 659 10 0 := joinBlocks grp56 b912
  have b914 : passed 11 659 := fromEdges (by decide +kernel) b913
  have b915 : edgeBlock 11 23 0 15 := fromChild (p := 659) (by decide +kernel) b914
  have b916 : edgeBlock 11 23 1 14 := joinBlocks grp54.2.2.2.1 b915
  have b917 : edgeBlock 11 23 2 12 := joinBlocks grp54.2.2.1 b916
  have b918 : edgeBlock 11 23 3 8 := joinBlocks grp54.2.1 b917
  have b919 : edgeBlock 11 23 4 0 := joinBlocks grp54.1 b918
  have b920 : edgeBlock 11 23 1 16 := by decide +kernel
  have b921 : edgeBlock 11 23 0 18 := by decide +kernel
  have b922 : edgeBlock 11 23 0 19 := by decide +kernel
  have b923 : edgeBlock 11 23 1 18 := joinBlocks b921 b922
  have b924 : edgeBlock 11 23 2 16 := joinBlocks b920 b923
  have b925 : edgeBlock 11 23 2 20 := by decide +kernel
  have b926 : edgeBlock 11 23 3 16 := joinBlocks b924 b925
  have b927 : edgeBlock 11 23 3 24 := by decide +kernel
  exact ⟨b919, b926, b927⟩

set_option maxHeartbeats 0 in
private theorem grp58 : edgeBlock 11 23 6 0 ∧ edgeBlock 11 23 5 64 ∧ edgeBlock 11 23 5 96 := by
  have b928 : edgeBlock 11 23 4 16 := joinBlocks grp57.2.1 grp57.2.2
  have b929 : edgeBlock 11 23 5 0 := joinBlocks grp57.1 b928
  have b930 : edgeBlock 11 23 2 32 := by decide +kernel
  have b931 : edgeBlock 11 23 1 36 := by decide +kernel
  have b932 : edgeBlock 11 23 1 38 := by decide +kernel
  have b933 : edgeBlock 11 23 2 36 := joinBlocks b931 b932
  have b934 : edgeBlock 11 23 3 32 := joinBlocks b930 b933
  have b935 : edgeBlock 11 23 3 40 := by decide +kernel
  have b936 : edgeBlock 11 23 4 32 := joinBlocks b934 b935
  have b937 : edgeBlock 11 23 4 48 := by decide +kernel
  have b938 : edgeBlock 11 23 5 32 := joinBlocks b936 b937
  have b939 : edgeBlock 11 23 6 0 := joinBlocks b929 b938
  have b940 : edgeBlock 11 23 4 64 := by decide +kernel
  have b941 : edgeBlock 11 23 4 80 := by decide +kernel
  have b942 : edgeBlock 11 23 5 64 := joinBlocks b940 b941
  have b943 : edgeBlock 11 23 5 96 := by decide +kernel
  exact ⟨b939, b942, b943⟩

set_option maxHeartbeats 0 in
private theorem grp59 : seedBlock 0 2 := by
  have b944 : edgeBlock 11 23 6 64 := joinBlocks grp58.2.1 grp58.2.2
  have b945 : edgeBlock 11 23 7 0 := joinBlocks grp58.1 b944
  have b946 : edgeBlock 11 23 7 128 := by decide +kernel
  have b947 : edgeBlock 11 23 8 0 := joinBlocks b945 b946
  have b948 : edgeBlock 11 23 8 256 := by decide +kernel
  have b949 : edgeBlock 11 23 9 0 := joinBlocks b947 b948
  have b950 : edgeBlock 11 23 9 512 := by decide +kernel
  have b951 : edgeBlock 11 23 10 0 := joinBlocks b949 b950
  have b952 : edgeBlock 11 23 10 1024 := by decide +kernel
  have b953 : edgeBlock 11 23 11 0 := joinBlocks b951 b952
  have b954 : edgeBlock 11 23 11 2048 := by decide +kernel
  have b955 : edgeBlock 11 23 12 0 := joinBlocks b953 b954
  have b956 : edgeBlock 11 23 12 4096 := by decide +kernel
  have b957 : edgeBlock 11 23 13 0 := joinBlocks b955 b956
  have b958 : passed 12 23 := fromEdges (by decide +kernel) b957
  have b959 : seedBlock 0 2 := seedFromChild b958
  exact b959

set_option maxHeartbeats 0 in
private theorem grp60 : seedBlock 2 0 ∧ seedBlock 0 4 ∧ edgeBlock 10 137 1 0 ∧ edgeBlock 10 137 0 2 ∧ edgeBlock 9 1597 10 0 ∧ edgeBlock 9 1597 10 1024 := by
  have b960 : seedBlock 0 3 := by decide +kernel
  have b961 : seedBlock 1 2 := joinBlocks grp59 b960
  have b962 : seedBlock 2 0 := joinBlocks grp27.1 b961
  have b963 : seedBlock 0 4 := by decide +kernel
  have b964 : edgeBlock 10 137 1 0 := by decide +kernel
  have b965 : edgeBlock 10 137 0 2 := by decide +kernel
  have b966 : edgeBlock 9 1597 6 0 := by decide +kernel
  have b967 : edgeBlock 9 1597 6 64 := by decide +kernel
  have b968 : edgeBlock 9 1597 7 0 := joinBlocks b966 b967
  have b969 : edgeBlock 9 1597 7 128 := by decide +kernel
  have b970 : edgeBlock 9 1597 8 0 := joinBlocks b968 b969
  have b971 : edgeBlock 9 1597 8 256 := by decide +kernel
  have b972 : edgeBlock 9 1597 9 0 := joinBlocks b970 b971
  have b973 : edgeBlock 9 1597 9 512 := by decide +kernel
  have b974 : edgeBlock 9 1597 10 0 := joinBlocks b972 b973
  have b975 : edgeBlock 9 1597 10 1024 := by decide +kernel
  exact ⟨b962, b963, b964, b965, b974, b975⟩

set_option maxHeartbeats 0 in
private theorem grp61 : edgeBlock 10 137 3 0 ∧ edgeBlock 10 137 2 8 ∧ passed 10 2591 := by
  have b976 : edgeBlock 9 1597 11 0 := joinBlocks grp60.2.2.2.2.1 grp60.2.2.2.2.2
  have b977 : passed 10 1597 := fromEdges (by decide +kernel) b976
  have b978 : edgeBlock 10 137 0 3 := fromChild (p := 1597) (by decide +kernel) b977
  have b979 : edgeBlock 10 137 1 2 := joinBlocks grp60.2.2.2.1 b978
  have b980 : edgeBlock 10 137 2 0 := joinBlocks grp60.2.2.1 b979
  have b981 : edgeBlock 10 137 2 4 := by decide +kernel
  have b982 : edgeBlock 10 137 3 0 := joinBlocks b980 b981
  have b983 : edgeBlock 10 137 2 8 := by decide +kernel
  have b984 : edgeBlock 9 2591 7 0 := by decide +kernel
  have b985 : edgeBlock 9 2591 7 128 := by decide +kernel
  have b986 : edgeBlock 9 2591 8 0 := joinBlocks b984 b985
  have b987 : edgeBlock 9 2591 8 256 := by decide +kernel
  have b988 : edgeBlock 9 2591 9 0 := joinBlocks b986 b987
  have b989 : edgeBlock 9 2591 9 512 := by decide +kernel
  have b990 : edgeBlock 9 2591 10 0 := joinBlocks b988 b989
  have b991 : passed 10 2591 := fromEdges (by decide +kernel) b990
  exact ⟨b982, b983, b991⟩

set_option maxHeartbeats 0 in
private theorem grp62 : edgeBlock 10 137 5 0 ∧ edgeBlock 10 137 5 32 := by
  have b992 : edgeBlock 10 137 0 12 := fromChild (p := 2591) (by decide +kernel) grp61.2.2
  have b993 : edgeBlock 10 137 0 13 := by decide +kernel
  have b994 : edgeBlock 10 137 1 12 := joinBlocks b992 b993
  have b995 : edgeBlock 10 137 1 14 := by decide +kernel
  have b996 : edgeBlock 10 137 2 12 := joinBlocks b994 b995
  have b997 : edgeBlock 10 137 3 8 := joinBlocks grp61.2.1 b996
  have b998 : edgeBlock 10 137 4 0 := joinBlocks grp61.1 b997
  have b999 : edgeBlock 10 137 2 16 := by decide +kernel
  have b1000 : edgeBlock 10 137 2 20 := by decide +kernel
  have b1001 : edgeBlock 10 137 3 16 := joinBlocks b999 b1000
  have b1002 : edgeBlock 10 137 3 24 := by decide +kernel
  have b1003 : edgeBlock 10 137 4 16 := joinBlocks b1001 b1002
  have b1004 : edgeBlock 10 137 5 0 := joinBlocks b998 b1003
  have b1005 : edgeBlock 10 137 4 32 := by decide +kernel
  have b1006 : edgeBlock 10 137 4 48 := by decide +kernel
  have b1007 : edgeBlock 10 137 5 32 := joinBlocks b1005 b1006
  exact ⟨b1004, b1007⟩

set_option maxHeartbeats 0 in
private theorem grp63 : edgeBlock 11 29 0 0 ∧ edgeBlock 10 211 2 0 := by
  have b1008 : edgeBlock 10 137 6 0 := joinBlocks grp62.1 grp62.2
  have b1009 : edgeBlock 10 137 6 64 := by decide +kernel
  have b1010 : edgeBlock 10 137 7 0 := joinBlocks b1008 b1009
  have b1011 : edgeBlock 10 137 7 128 := by decide +kernel
  have b1012 : edgeBlock 10 137 8 0 := joinBlocks b1010 b1011
  have b1013 : edgeBlock 10 137 8 256 := by decide +kernel
  have b1014 : edgeBlock 10 137 9 0 := joinBlocks b1012 b1013
  have b1015 : edgeBlock 10 137 9 512 := by decide +kernel
  have b1016 : edgeBlock 10 137 10 0 := joinBlocks b1014 b1015
  have b1017 : edgeBlock 10 137 10 1024 := by decide +kernel
  have b1018 : edgeBlock 10 137 11 0 := joinBlocks b1016 b1017
  have b1019 : edgeBlock 10 137 11 2048 := by decide +kernel
  have b1020 : edgeBlock 10 137 12 0 := joinBlocks b1018 b1019
  have b1021 : passed 11 137 := fromEdges (by decide +kernel) b1020
  have b1022 : edgeBlock 11 29 0 0 := fromChild (p := 137) (by decide +kernel) b1021
  have b1023 : edgeBlock 10 211 2 0 := by decide +kernel
  exact ⟨b1022, b1023⟩

set_option maxHeartbeats 0 in
private theorem grp64 : edgeBlock 10 211 8 0 := by
  have b1024 : edgeBlock 10 211 1 4 := by decide +kernel
  have b1025 : edgeBlock 10 211 1 6 := by decide +kernel
  have b1026 : edgeBlock 10 211 2 4 := joinBlocks b1024 b1025
  have b1027 : edgeBlock 10 211 3 0 := joinBlocks grp63.2 b1026
  have b1028 : edgeBlock 10 211 2 8 := by decide +kernel
  have b1029 : edgeBlock 10 211 2 12 := by decide +kernel
  have b1030 : edgeBlock 10 211 3 8 := joinBlocks b1028 b1029
  have b1031 : edgeBlock 10 211 4 0 := joinBlocks b1027 b1030
  have b1032 : edgeBlock 10 211 4 16 := by decide +kernel
  have b1033 : edgeBlock 10 211 5 0 := joinBlocks b1031 b1032
  have b1034 : edgeBlock 10 211 5 32 := by decide +kernel
  have b1035 : edgeBlock 10 211 6 0 := joinBlocks b1033 b1034
  have b1036 : edgeBlock 10 211 6 64 := by decide +kernel
  have b1037 : edgeBlock 10 211 7 0 := joinBlocks b1035 b1036
  have b1038 : edgeBlock 10 211 7 128 := by decide +kernel
  have b1039 : edgeBlock 10 211 8 0 := joinBlocks b1037 b1038
  exact b1039

set_option maxHeartbeats 0 in
private theorem grp65 : edgeBlock 11 29 2 0 ∧ edgeBlock 9 1123 6 0 := by
  have b1040 : edgeBlock 10 211 8 256 := by decide +kernel
  have b1041 : edgeBlock 10 211 9 0 := joinBlocks grp64 b1040
  have b1042 : edgeBlock 10 211 9 512 := by decide +kernel
  have b1043 : edgeBlock 10 211 10 0 := joinBlocks b1041 b1042
  have b1044 : edgeBlock 10 211 10 1024 := by decide +kernel
  have b1045 : edgeBlock 10 211 11 0 := joinBlocks b1043 b1044
  have b1046 : edgeBlock 10 211 11 2048 := by decide +kernel
  have b1047 : edgeBlock 10 211 12 0 := joinBlocks b1045 b1046
  have b1048 : passed 11 211 := fromEdges (by decide +kernel) b1047
  have b1049 : edgeBlock 11 29 0 1 := fromChild (p := 211) (by decide +kernel) b1048
  have b1050 : edgeBlock 11 29 1 0 := joinBlocks grp63.1 b1049
  have b1051 : edgeBlock 11 29 1 2 := by decide +kernel
  have b1052 : edgeBlock 11 29 2 0 := joinBlocks b1050 b1051
  have b1053 : edgeBlock 9 1123 5 0 := by decide +kernel
  have b1054 : edgeBlock 9 1123 5 32 := by decide +kernel
  have b1055 : edgeBlock 9 1123 6 0 := joinBlocks b1053 b1054
  exact ⟨b1052, b1055⟩

set_option maxHeartbeats 0 in
private theorem grp66 : edgeBlock 10 317 2 0 := by
  have b1056 : edgeBlock 9 1123 6 64 := by decide +kernel
  have b1057 : edgeBlock 9 1123 7 0 := joinBlocks grp65.2 b1056
  have b1058 : edgeBlock 9 1123 7 128 := by decide +kernel
  have b1059 : edgeBlock 9 1123 8 0 := joinBlocks b1057 b1058
  have b1060 : edgeBlock 9 1123 8 256 := by decide +kernel
  have b1061 : edgeBlock 9 1123 9 0 := joinBlocks b1059 b1060
  have b1062 : edgeBlock 9 1123 9 512 := by decide +kernel
  have b1063 : edgeBlock 9 1123 10 0 := joinBlocks b1061 b1062
  have b1064 : edgeBlock 9 1123 10 1024 := by decide +kernel
  have b1065 : edgeBlock 9 1123 11 0 := joinBlocks b1063 b1064
  have b1066 : passed 10 1123 := fromEdges (by decide +kernel) b1065
  have b1067 : edgeBlock 10 317 0 0 := fromChild (p := 1123) (by decide +kernel) b1066
  have b1068 : edgeBlock 10 317 0 1 := by decide +kernel
  have b1069 : edgeBlock 10 317 1 0 := joinBlocks b1067 b1068
  have b1070 : edgeBlock 10 317 1 2 := by decide +kernel
  have b1071 : edgeBlock 10 317 2 0 := joinBlocks b1069 b1070
  exact b1071

set_option maxHeartbeats 0 in
private theorem grp67 : edgeBlock 10 317 8 0 := by
  have b1072 : edgeBlock 10 317 1 4 := by decide +kernel
  have b1073 : edgeBlock 10 317 0 6 := by decide +kernel
  have b1074 : edgeBlock 10 317 0 7 := by decide +kernel
  have b1075 : edgeBlock 10 317 1 6 := joinBlocks b1073 b1074
  have b1076 : edgeBlock 10 317 2 4 := joinBlocks b1072 b1075
  have b1077 : edgeBlock 10 317 3 0 := joinBlocks grp66 b1076
  have b1078 : edgeBlock 10 317 3 8 := by decide +kernel
  have b1079 : edgeBlock 10 317 4 0 := joinBlocks b1077 b1078
  have b1080 : edgeBlock 10 317 4 16 := by decide +kernel
  have b1081 : edgeBlock 10 317 5 0 := joinBlocks b1079 b1080
  have b1082 : edgeBlock 10 317 5 32 := by decide +kernel
  have b1083 : edgeBlock 10 317 6 0 := joinBlocks b1081 b1082
  have b1084 : edgeBlock 10 317 6 64 := by decide +kernel
  have b1085 : edgeBlock 10 317 7 0 := joinBlocks b1083 b1084
  have b1086 : edgeBlock 10 317 7 128 := by decide +kernel
  have b1087 : edgeBlock 10 317 8 0 := joinBlocks b1085 b1086
  exact b1087

set_option maxHeartbeats 0 in
private theorem grp68 : edgeBlock 11 29 1 4 ∧ edgeBlock 10 367 6 0 ∧ edgeBlock 10 367 6 64 := by
  have b1088 : edgeBlock 10 317 8 256 := by decide +kernel
  have b1089 : edgeBlock 10 317 9 0 := joinBlocks grp67 b1088
  have b1090 : edgeBlock 10 317 9 512 := by decide +kernel
  have b1091 : edgeBlock 10 317 10 0 := joinBlocks b1089 b1090
  have b1092 : edgeBlock 10 317 10 1024 := by decide +kernel
  have b1093 : edgeBlock 10 317 11 0 := joinBlocks b1091 b1092
  have b1094 : passed 11 317 := fromEdges (by decide +kernel) b1093
  have b1095 : edgeBlock 11 29 0 4 := fromChild (p := 317) (by decide +kernel) b1094
  have b1096 : edgeBlock 11 29 0 5 := by decide +kernel
  have b1097 : edgeBlock 11 29 1 4 := joinBlocks b1095 b1096
  have b1098 : edgeBlock 10 367 4 0 := by decide +kernel
  have b1099 : edgeBlock 10 367 4 16 := by decide +kernel
  have b1100 : edgeBlock 10 367 5 0 := joinBlocks b1098 b1099
  have b1101 : edgeBlock 10 367 5 32 := by decide +kernel
  have b1102 : edgeBlock 10 367 6 0 := joinBlocks b1100 b1101
  have b1103 : edgeBlock 10 367 6 64 := by decide +kernel
  exact ⟨b1097, b1102, b1103⟩

set_option maxHeartbeats 0 in
private theorem grp69 : edgeBlock 11 29 3 0 ∧ edgeBlock 11 29 2 8 := by
  have b1104 : edgeBlock 10 367 7 0 := joinBlocks grp68.2.1 grp68.2.2
  have b1105 : edgeBlock 10 367 7 128 := by decide +kernel
  have b1106 : edgeBlock 10 367 8 0 := joinBlocks b1104 b1105
  have b1107 : edgeBlock 10 367 8 256 := by decide +kernel
  have b1108 : edgeBlock 10 367 9 0 := joinBlocks b1106 b1107
  have b1109 : edgeBlock 10 367 9 512 := by decide +kernel
  have b1110 : edgeBlock 10 367 10 0 := joinBlocks b1108 b1109
  have b1111 : edgeBlock 10 367 10 1024 := by decide +kernel
  have b1112 : edgeBlock 10 367 11 0 := joinBlocks b1110 b1111
  have b1113 : passed 11 367 := fromEdges (by decide +kernel) b1112
  have b1114 : edgeBlock 11 29 0 6 := fromChild (p := 367) (by decide +kernel) b1113
  have b1115 : edgeBlock 11 29 0 7 := by decide +kernel
  have b1116 : edgeBlock 11 29 1 6 := joinBlocks b1114 b1115
  have b1117 : edgeBlock 11 29 2 4 := joinBlocks grp68.1 b1116
  have b1118 : edgeBlock 11 29 3 0 := joinBlocks grp65.1 b1117
  have b1119 : edgeBlock 11 29 2 8 := by decide +kernel
  exact ⟨b1118, b1119⟩

set_option maxHeartbeats 0 in
private theorem grp70 : passed 11 587 := by
  have b1120 : edgeBlock 10 587 3 0 := by decide +kernel
  have b1121 : edgeBlock 10 587 3 8 := by decide +kernel
  have b1122 : edgeBlock 10 587 4 0 := joinBlocks b1120 b1121
  have b1123 : edgeBlock 10 587 4 16 := by decide +kernel
  have b1124 : edgeBlock 10 587 5 0 := joinBlocks b1122 b1123
  have b1125 : edgeBlock 10 587 5 32 := by decide +kernel
  have b1126 : edgeBlock 10 587 6 0 := joinBlocks b1124 b1125
  have b1127 : edgeBlock 10 587 6 64 := by decide +kernel
  have b1128 : edgeBlock 10 587 7 0 := joinBlocks b1126 b1127
  have b1129 : edgeBlock 10 587 7 128 := by decide +kernel
  have b1130 : edgeBlock 10 587 8 0 := joinBlocks b1128 b1129
  have b1131 : edgeBlock 10 587 8 256 := by decide +kernel
  have b1132 : edgeBlock 10 587 9 0 := joinBlocks b1130 b1131
  have b1133 : edgeBlock 10 587 9 512 := by decide +kernel
  have b1134 : edgeBlock 10 587 10 0 := joinBlocks b1132 b1133
  have b1135 : passed 11 587 := fromEdges (by decide +kernel) b1134
  exact b1135

set_option maxHeartbeats 0 in
private theorem grp71 : edgeBlock 11 29 5 0 ∧ edgeBlock 11 29 4 32 := by
  have b1136 : edgeBlock 11 29 0 12 := fromChild (p := 587) (by decide +kernel) grp70
  have b1137 : edgeBlock 11 29 0 13 := by decide +kernel
  have b1138 : edgeBlock 11 29 1 12 := joinBlocks b1136 b1137
  have b1139 : edgeBlock 11 29 1 14 := by decide +kernel
  have b1140 : edgeBlock 11 29 2 12 := joinBlocks b1138 b1139
  have b1141 : edgeBlock 11 29 3 8 := joinBlocks grp69.2 b1140
  have b1142 : edgeBlock 11 29 4 0 := joinBlocks grp69.1 b1141
  have b1143 : edgeBlock 11 29 2 16 := by decide +kernel
  have b1144 : edgeBlock 11 29 2 20 := by decide +kernel
  have b1145 : edgeBlock 11 29 3 16 := joinBlocks b1143 b1144
  have b1146 : edgeBlock 11 29 3 24 := by decide +kernel
  have b1147 : edgeBlock 11 29 4 16 := joinBlocks b1145 b1146
  have b1148 : edgeBlock 11 29 5 0 := joinBlocks b1142 b1147
  have b1149 : edgeBlock 11 29 3 32 := by decide +kernel
  have b1150 : edgeBlock 11 29 3 40 := by decide +kernel
  have b1151 : edgeBlock 11 29 4 32 := joinBlocks b1149 b1150
  exact ⟨b1148, b1151⟩

set_option maxHeartbeats 0 in
private theorem grp72 : edgeBlock 11 29 11 0 ∧ edgeBlock 11 29 11 2048 := by
  have b1152 : edgeBlock 11 29 4 48 := by decide +kernel
  have b1153 : edgeBlock 11 29 5 32 := joinBlocks grp71.2 b1152
  have b1154 : edgeBlock 11 29 6 0 := joinBlocks grp71.1 b1153
  have b1155 : edgeBlock 11 29 5 64 := by decide +kernel
  have b1156 : edgeBlock 11 29 5 96 := by decide +kernel
  have b1157 : edgeBlock 11 29 6 64 := joinBlocks b1155 b1156
  have b1158 : edgeBlock 11 29 7 0 := joinBlocks b1154 b1157
  have b1159 : edgeBlock 11 29 7 128 := by decide +kernel
  have b1160 : edgeBlock 11 29 8 0 := joinBlocks b1158 b1159
  have b1161 : edgeBlock 11 29 8 256 := by decide +kernel
  have b1162 : edgeBlock 11 29 9 0 := joinBlocks b1160 b1161
  have b1163 : edgeBlock 11 29 9 512 := by decide +kernel
  have b1164 : edgeBlock 11 29 10 0 := joinBlocks b1162 b1163
  have b1165 : edgeBlock 11 29 10 1024 := by decide +kernel
  have b1166 : edgeBlock 11 29 11 0 := joinBlocks b1164 b1165
  have b1167 : edgeBlock 11 29 11 2048 := by decide +kernel
  exact ⟨b1166, b1167⟩

set_option maxHeartbeats 0 in
private theorem grp73 : seedBlock 1 4 ∧ edgeBlock 11 31 7 0 ∧ edgeBlock 11 31 7 128 := by
  have b1168 : edgeBlock 11 29 12 0 := joinBlocks grp72.1 grp72.2
  have b1169 : edgeBlock 11 29 12 4096 := by decide +kernel
  have b1170 : edgeBlock 11 29 13 0 := joinBlocks b1168 b1169
  have b1171 : passed 12 29 := fromEdges (by decide +kernel) b1170
  have b1172 : seedBlock 0 5 := seedFromChild b1171
  have b1173 : seedBlock 1 4 := joinBlocks grp60.2.1 b1172
  have b1174 : edgeBlock 11 31 4 0 := by decide +kernel
  have b1175 : edgeBlock 11 31 3 16 := by decide +kernel
  have b1176 : edgeBlock 11 31 3 24 := by decide +kernel
  have b1177 : edgeBlock 11 31 4 16 := joinBlocks b1175 b1176
  have b1178 : edgeBlock 11 31 5 0 := joinBlocks b1174 b1177
  have b1179 : edgeBlock 11 31 5 32 := by decide +kernel
  have b1180 : edgeBlock 11 31 6 0 := joinBlocks b1178 b1179
  have b1181 : edgeBlock 11 31 6 64 := by decide +kernel
  have b1182 : edgeBlock 11 31 7 0 := joinBlocks b1180 b1181
  have b1183 : edgeBlock 11 31 7 128 := by decide +kernel
  exact ⟨b1173, b1182, b1183⟩

set_option maxHeartbeats 0 in
private theorem grp74 : seedBlock 2 4 := by
  have b1184 : edgeBlock 11 31 8 0 := joinBlocks grp73.2.1 grp73.2.2
  have b1185 : edgeBlock 11 31 8 256 := by decide +kernel
  have b1186 : edgeBlock 11 31 9 0 := joinBlocks b1184 b1185
  have b1187 : edgeBlock 11 31 9 512 := by decide +kernel
  have b1188 : edgeBlock 11 31 10 0 := joinBlocks b1186 b1187
  have b1189 : edgeBlock 11 31 10 1024 := by decide +kernel
  have b1190 : edgeBlock 11 31 11 0 := joinBlocks b1188 b1189
  have b1191 : edgeBlock 11 31 11 2048 := by decide +kernel
  have b1192 : edgeBlock 11 31 12 0 := joinBlocks b1190 b1191
  have b1193 : edgeBlock 11 31 12 4096 := by decide +kernel
  have b1194 : edgeBlock 11 31 13 0 := joinBlocks b1192 b1193
  have b1195 : passed 12 31 := fromEdges (by decide +kernel) b1194
  have b1196 : seedBlock 0 6 := seedFromChild b1195
  have b1197 : seedBlock 0 7 := by decide +kernel
  have b1198 : seedBlock 1 6 := joinBlocks b1196 b1197
  have b1199 : seedBlock 2 4 := joinBlocks grp73.1 b1198
  exact b1199

set_option maxHeartbeats 0 in
private theorem grp75 : seedBlock 3 0 ∧ seedBlock 0 8 ∧ edgeBlock 9 547 1 0 ∧ edgeBlock 9 547 0 2 ∧ edgeBlock 6 79349 7 0 ∧ edgeBlock 6 79349 7 128 := by
  have b1200 : seedBlock 3 0 := joinBlocks grp60.1 grp74
  have b1201 : seedBlock 0 8 := by decide +kernel
  have b1202 : edgeBlock 9 547 1 0 := by decide +kernel
  have b1203 : edgeBlock 9 547 0 2 := by decide +kernel
  have b1204 : edgeBlock 6 79349 2 0 := by decide +kernel
  have b1205 : edgeBlock 6 79349 2 4 := by decide +kernel
  have b1206 : edgeBlock 6 79349 3 0 := joinBlocks b1204 b1205
  have b1207 : edgeBlock 6 79349 3 8 := by decide +kernel
  have b1208 : edgeBlock 6 79349 4 0 := joinBlocks b1206 b1207
  have b1209 : edgeBlock 6 79349 4 16 := by decide +kernel
  have b1210 : edgeBlock 6 79349 5 0 := joinBlocks b1208 b1209
  have b1211 : edgeBlock 6 79349 5 32 := by decide +kernel
  have b1212 : edgeBlock 6 79349 6 0 := joinBlocks b1210 b1211
  have b1213 : edgeBlock 6 79349 6 64 := by decide +kernel
  have b1214 : edgeBlock 6 79349 7 0 := joinBlocks b1212 b1213
  have b1215 : edgeBlock 6 79349 7 128 := by decide +kernel
  exact ⟨b1200, b1201, b1202, b1203, b1214, b1215⟩

set_option maxHeartbeats 0 in
private theorem grp76 : edgeBlock 7 17989 2 0 ∧ edgeBlock 7 17989 2 4 := by
  have b1216 : edgeBlock 6 79349 8 0 := joinBlocks grp75.2.2.2.2.1 grp75.2.2.2.2.2
  have b1217 : edgeBlock 6 79349 8 256 := by decide +kernel
  have b1218 : edgeBlock 6 79349 9 0 := joinBlocks b1216 b1217
  have b1219 : edgeBlock 6 79349 9 512 := by decide +kernel
  have b1220 : edgeBlock 6 79349 10 0 := joinBlocks b1218 b1219
  have b1221 : edgeBlock 6 79349 10 1024 := by decide +kernel
  have b1222 : edgeBlock 6 79349 11 0 := joinBlocks b1220 b1221
  have b1223 : passed 7 79349 := fromEdges (by decide +kernel) b1222
  have b1224 : edgeBlock 7 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b1223
  have b1225 : edgeBlock 7 17989 0 1 := by decide +kernel
  have b1226 : edgeBlock 7 17989 1 0 := joinBlocks b1224 b1225
  have b1227 : edgeBlock 7 17989 1 2 := by decide +kernel
  have b1228 : edgeBlock 7 17989 2 0 := joinBlocks b1226 b1227
  have b1229 : edgeBlock 7 17989 1 4 := by decide +kernel
  have b1230 : edgeBlock 7 17989 1 6 := by decide +kernel
  have b1231 : edgeBlock 7 17989 2 4 := joinBlocks b1229 b1230
  exact ⟨b1228, b1231⟩

set_option maxHeartbeats 0 in
private theorem grp77 : edgeBlock 7 17989 10 0 ∧ edgeBlock 7 17989 10 1024 := by
  have b1232 : edgeBlock 7 17989 3 0 := joinBlocks grp76.1 grp76.2
  have b1233 : edgeBlock 7 17989 3 8 := by decide +kernel
  have b1234 : edgeBlock 7 17989 4 0 := joinBlocks b1232 b1233
  have b1235 : edgeBlock 7 17989 4 16 := by decide +kernel
  have b1236 : edgeBlock 7 17989 5 0 := joinBlocks b1234 b1235
  have b1237 : edgeBlock 7 17989 5 32 := by decide +kernel
  have b1238 : edgeBlock 7 17989 6 0 := joinBlocks b1236 b1237
  have b1239 : edgeBlock 7 17989 6 64 := by decide +kernel
  have b1240 : edgeBlock 7 17989 7 0 := joinBlocks b1238 b1239
  have b1241 : edgeBlock 7 17989 7 128 := by decide +kernel
  have b1242 : edgeBlock 7 17989 8 0 := joinBlocks b1240 b1241
  have b1243 : edgeBlock 7 17989 8 256 := by decide +kernel
  have b1244 : edgeBlock 7 17989 9 0 := joinBlocks b1242 b1243
  have b1245 : edgeBlock 7 17989 9 512 := by decide +kernel
  have b1246 : edgeBlock 7 17989 10 0 := joinBlocks b1244 b1245
  have b1247 : edgeBlock 7 17989 10 1024 := by decide +kernel
  exact ⟨b1246, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp78 : edgeBlock 8 4157 5 0 ∧ edgeBlock 8 4157 5 32 := by
  have b1248 : edgeBlock 7 17989 11 0 := joinBlocks grp77.1 grp77.2
  have b1249 : passed 8 17989 := fromEdges (by decide +kernel) b1248
  have b1250 : edgeBlock 8 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b1249
  have b1251 : edgeBlock 8 4157 0 1 := by decide +kernel
  have b1252 : edgeBlock 8 4157 1 0 := joinBlocks b1250 b1251
  have b1253 : edgeBlock 8 4157 1 2 := by decide +kernel
  have b1254 : edgeBlock 8 4157 2 0 := joinBlocks b1252 b1253
  have b1255 : edgeBlock 8 4157 2 4 := by decide +kernel
  have b1256 : edgeBlock 8 4157 3 0 := joinBlocks b1254 b1255
  have b1257 : edgeBlock 8 4157 2 8 := by decide +kernel
  have b1258 : edgeBlock 8 4157 2 12 := by decide +kernel
  have b1259 : edgeBlock 8 4157 3 8 := joinBlocks b1257 b1258
  have b1260 : edgeBlock 8 4157 4 0 := joinBlocks b1256 b1259
  have b1261 : edgeBlock 8 4157 4 16 := by decide +kernel
  have b1262 : edgeBlock 8 4157 5 0 := joinBlocks b1260 b1261
  have b1263 : edgeBlock 8 4157 5 32 := by decide +kernel
  exact ⟨b1262, b1263⟩

set_option maxHeartbeats 0 in
private theorem grp79 : edgeBlock 9 547 2 0 ∧ edgeBlock 9 547 2 4 := by
  have b1264 : edgeBlock 8 4157 6 0 := joinBlocks grp78.1 grp78.2
  have b1265 : edgeBlock 8 4157 6 64 := by decide +kernel
  have b1266 : edgeBlock 8 4157 7 0 := joinBlocks b1264 b1265
  have b1267 : edgeBlock 8 4157 7 128 := by decide +kernel
  have b1268 : edgeBlock 8 4157 8 0 := joinBlocks b1266 b1267
  have b1269 : edgeBlock 8 4157 8 256 := by decide +kernel
  have b1270 : edgeBlock 8 4157 9 0 := joinBlocks b1268 b1269
  have b1271 : edgeBlock 8 4157 9 512 := by decide +kernel
  have b1272 : edgeBlock 8 4157 10 0 := joinBlocks b1270 b1271
  have b1273 : edgeBlock 8 4157 10 1024 := by decide +kernel
  have b1274 : edgeBlock 8 4157 11 0 := joinBlocks b1272 b1273
  have b1275 : passed 9 4157 := fromEdges (by decide +kernel) b1274
  have b1276 : edgeBlock 9 547 0 3 := fromChild (p := 4157) (by decide +kernel) b1275
  have b1277 : edgeBlock 9 547 1 2 := joinBlocks grp75.2.2.2.1 b1276
  have b1278 : edgeBlock 9 547 2 0 := joinBlocks grp75.2.2.1 b1277
  have b1279 : edgeBlock 9 547 2 4 := by decide +kernel
  exact ⟨b1278, b1279⟩

set_option maxHeartbeats 0 in
private theorem grp80 : edgeBlock 9 547 7 0 ∧ edgeBlock 9 547 7 128 := by
  have b1280 : edgeBlock 9 547 3 0 := joinBlocks grp79.1 grp79.2
  have b1281 : edgeBlock 9 547 3 8 := by decide +kernel
  have b1282 : edgeBlock 9 547 4 0 := joinBlocks b1280 b1281
  have b1283 : edgeBlock 9 547 1 16 := by decide +kernel
  have b1284 : edgeBlock 9 547 1 18 := by decide +kernel
  have b1285 : edgeBlock 9 547 2 16 := joinBlocks b1283 b1284
  have b1286 : edgeBlock 9 547 2 20 := by decide +kernel
  have b1287 : edgeBlock 9 547 3 16 := joinBlocks b1285 b1286
  have b1288 : edgeBlock 9 547 3 24 := by decide +kernel
  have b1289 : edgeBlock 9 547 4 16 := joinBlocks b1287 b1288
  have b1290 : edgeBlock 9 547 5 0 := joinBlocks b1282 b1289
  have b1291 : edgeBlock 9 547 5 32 := by decide +kernel
  have b1292 : edgeBlock 9 547 6 0 := joinBlocks b1290 b1291
  have b1293 : edgeBlock 9 547 6 64 := by decide +kernel
  have b1294 : edgeBlock 9 547 7 0 := joinBlocks b1292 b1293
  have b1295 : edgeBlock 9 547 7 128 := by decide +kernel
  exact ⟨b1294, b1295⟩

set_option maxHeartbeats 0 in
private theorem grp81 : edgeBlock 10 157 1 0 ∧ edgeBlock 10 157 0 2 ∧ edgeBlock 8 14969 7 0 ∧ edgeBlock 8 14969 7 128 := by
  have b1296 : edgeBlock 9 547 8 0 := joinBlocks grp80.1 grp80.2
  have b1297 : edgeBlock 9 547 8 256 := by decide +kernel
  have b1298 : edgeBlock 9 547 9 0 := joinBlocks b1296 b1297
  have b1299 : edgeBlock 9 547 9 512 := by decide +kernel
  have b1300 : edgeBlock 9 547 10 0 := joinBlocks b1298 b1299
  have b1301 : edgeBlock 9 547 10 1024 := by decide +kernel
  have b1302 : edgeBlock 9 547 11 0 := joinBlocks b1300 b1301
  have b1303 : edgeBlock 9 547 11 2048 := by decide +kernel
  have b1304 : edgeBlock 9 547 12 0 := joinBlocks b1302 b1303
  have b1305 : passed 10 547 := fromEdges (by decide +kernel) b1304
  have b1306 : edgeBlock 10 157 0 0 := fromChild (p := 547) (by decide +kernel) b1305
  have b1307 : edgeBlock 10 157 0 1 := by decide +kernel
  have b1308 : edgeBlock 10 157 1 0 := joinBlocks b1306 b1307
  have b1309 : edgeBlock 10 157 0 2 := by decide +kernel
  have b1310 : edgeBlock 8 14969 7 0 := by decide +kernel
  have b1311 : edgeBlock 8 14969 7 128 := by decide +kernel
  exact ⟨b1308, b1309, b1310, b1311⟩

set_option maxHeartbeats 0 in
private theorem grp82 : edgeBlock 9 2027 4 0 ∧ edgeBlock 9 2027 4 16 := by
  have b1312 : edgeBlock 8 14969 8 0 := joinBlocks grp81.2.2.1 grp81.2.2.2
  have b1313 : edgeBlock 8 14969 8 256 := by decide +kernel
  have b1314 : edgeBlock 8 14969 9 0 := joinBlocks b1312 b1313
  have b1315 : edgeBlock 8 14969 9 512 := by decide +kernel
  have b1316 : edgeBlock 8 14969 10 0 := joinBlocks b1314 b1315
  have b1317 : passed 9 14969 := fromEdges (by decide +kernel) b1316
  have b1318 : edgeBlock 9 2027 0 0 := fromChild (p := 14969) (by decide +kernel) b1317
  have b1319 : edgeBlock 9 2027 0 1 := by decide +kernel
  have b1320 : edgeBlock 9 2027 1 0 := joinBlocks b1318 b1319
  have b1321 : edgeBlock 9 2027 1 2 := by decide +kernel
  have b1322 : edgeBlock 9 2027 2 0 := joinBlocks b1320 b1321
  have b1323 : edgeBlock 9 2027 2 4 := by decide +kernel
  have b1324 : edgeBlock 9 2027 3 0 := joinBlocks b1322 b1323
  have b1325 : edgeBlock 9 2027 3 8 := by decide +kernel
  have b1326 : edgeBlock 9 2027 4 0 := joinBlocks b1324 b1325
  have b1327 : edgeBlock 9 2027 4 16 := by decide +kernel
  exact ⟨b1326, b1327⟩

set_option maxHeartbeats 0 in
private theorem grp83 : edgeBlock 10 157 1 2 := by
  have b1328 : edgeBlock 9 2027 5 0 := joinBlocks grp82.1 grp82.2
  have b1329 : edgeBlock 9 2027 5 32 := by decide +kernel
  have b1330 : edgeBlock 9 2027 6 0 := joinBlocks b1328 b1329
  have b1331 : edgeBlock 9 2027 6 64 := by decide +kernel
  have b1332 : edgeBlock 9 2027 7 0 := joinBlocks b1330 b1331
  have b1333 : edgeBlock 9 2027 7 128 := by decide +kernel
  have b1334 : edgeBlock 9 2027 8 0 := joinBlocks b1332 b1333
  have b1335 : edgeBlock 9 2027 8 256 := by decide +kernel
  have b1336 : edgeBlock 9 2027 9 0 := joinBlocks b1334 b1335
  have b1337 : edgeBlock 9 2027 9 512 := by decide +kernel
  have b1338 : edgeBlock 9 2027 10 0 := joinBlocks b1336 b1337
  have b1339 : edgeBlock 9 2027 10 1024 := by decide +kernel
  have b1340 : edgeBlock 9 2027 11 0 := joinBlocks b1338 b1339
  have b1341 : passed 10 2027 := fromEdges (by decide +kernel) b1340
  have b1342 : edgeBlock 10 157 0 3 := fromChild (p := 2027) (by decide +kernel) b1341
  have b1343 : edgeBlock 10 157 1 2 := joinBlocks grp81.2.1 b1342
  exact b1343

set_option maxHeartbeats 0 in
private theorem grp84 : edgeBlock 10 157 2 0 ∧ edgeBlock 9 1279 10 0 := by
  have b1344 : edgeBlock 10 157 2 0 := joinBlocks grp81.1 grp83
  have b1345 : edgeBlock 9 1279 3 0 := by decide +kernel
  have b1346 : edgeBlock 9 1279 3 8 := by decide +kernel
  have b1347 : edgeBlock 9 1279 4 0 := joinBlocks b1345 b1346
  have b1348 : edgeBlock 9 1279 4 16 := by decide +kernel
  have b1349 : edgeBlock 9 1279 5 0 := joinBlocks b1347 b1348
  have b1350 : edgeBlock 9 1279 5 32 := by decide +kernel
  have b1351 : edgeBlock 9 1279 6 0 := joinBlocks b1349 b1350
  have b1352 : edgeBlock 9 1279 6 64 := by decide +kernel
  have b1353 : edgeBlock 9 1279 7 0 := joinBlocks b1351 b1352
  have b1354 : edgeBlock 9 1279 7 128 := by decide +kernel
  have b1355 : edgeBlock 9 1279 8 0 := joinBlocks b1353 b1354
  have b1356 : edgeBlock 9 1279 8 256 := by decide +kernel
  have b1357 : edgeBlock 9 1279 9 0 := joinBlocks b1355 b1356
  have b1358 : edgeBlock 9 1279 9 512 := by decide +kernel
  have b1359 : edgeBlock 9 1279 10 0 := joinBlocks b1357 b1358
  exact ⟨b1344, b1359⟩

set_option maxHeartbeats 0 in
private theorem grp85 : edgeBlock 10 157 5 0 ∧ edgeBlock 10 157 5 32 := by
  have b1360 : edgeBlock 9 1279 10 1024 := by decide +kernel
  have b1361 : edgeBlock 9 1279 11 0 := joinBlocks grp84.2 b1360
  have b1362 : passed 10 1279 := fromEdges (by decide +kernel) b1361
  have b1363 : edgeBlock 10 157 0 4 := fromChild (p := 1279) (by decide +kernel) b1362
  have b1364 : edgeBlock 10 157 0 5 := by decide +kernel
  have b1365 : edgeBlock 10 157 1 4 := joinBlocks b1363 b1364
  have b1366 : edgeBlock 10 157 0 6 := by decide +kernel
  have b1367 : edgeBlock 10 157 0 7 := by decide +kernel
  have b1368 : edgeBlock 10 157 1 6 := joinBlocks b1366 b1367
  have b1369 : edgeBlock 10 157 2 4 := joinBlocks b1365 b1368
  have b1370 : edgeBlock 10 157 3 0 := joinBlocks grp84.1 b1369
  have b1371 : edgeBlock 10 157 3 8 := by decide +kernel
  have b1372 : edgeBlock 10 157 4 0 := joinBlocks b1370 b1371
  have b1373 : edgeBlock 10 157 4 16 := by decide +kernel
  have b1374 : edgeBlock 10 157 5 0 := joinBlocks b1372 b1373
  have b1375 : edgeBlock 10 157 5 32 := by decide +kernel
  exact ⟨b1374, b1375⟩

set_option maxHeartbeats 0 in
private theorem grp86 : edgeBlock 11 37 0 0 ∧ edgeBlock 11 37 0 1 := by
  have b1376 : edgeBlock 10 157 6 0 := joinBlocks grp85.1 grp85.2
  have b1377 : edgeBlock 10 157 6 64 := by decide +kernel
  have b1378 : edgeBlock 10 157 7 0 := joinBlocks b1376 b1377
  have b1379 : edgeBlock 10 157 7 128 := by decide +kernel
  have b1380 : edgeBlock 10 157 8 0 := joinBlocks b1378 b1379
  have b1381 : edgeBlock 10 157 8 256 := by decide +kernel
  have b1382 : edgeBlock 10 157 9 0 := joinBlocks b1380 b1381
  have b1383 : edgeBlock 10 157 9 512 := by decide +kernel
  have b1384 : edgeBlock 10 157 10 0 := joinBlocks b1382 b1383
  have b1385 : edgeBlock 10 157 10 1024 := by decide +kernel
  have b1386 : edgeBlock 10 157 11 0 := joinBlocks b1384 b1385
  have b1387 : edgeBlock 10 157 11 2048 := by decide +kernel
  have b1388 : edgeBlock 10 157 12 0 := joinBlocks b1386 b1387
  have b1389 : passed 11 157 := fromEdges (by decide +kernel) b1388
  have b1390 : edgeBlock 11 37 0 0 := fromChild (p := 157) (by decide +kernel) b1389
  have b1391 : edgeBlock 11 37 0 1 := by decide +kernel
  exact ⟨b1390, b1391⟩

set_option maxHeartbeats 0 in
private theorem grp87 : edgeBlock 11 37 1 0 ∧ edgeBlock 11 37 0 2 ∧ passed 11 467 := by
  have b1392 : edgeBlock 11 37 1 0 := joinBlocks grp86.1 grp86.2
  have b1393 : edgeBlock 11 37 0 2 := by decide +kernel
  have b1394 : edgeBlock 10 467 5 0 := by decide +kernel
  have b1395 : edgeBlock 10 467 5 32 := by decide +kernel
  have b1396 : edgeBlock 10 467 6 0 := joinBlocks b1394 b1395
  have b1397 : edgeBlock 10 467 6 64 := by decide +kernel
  have b1398 : edgeBlock 10 467 7 0 := joinBlocks b1396 b1397
  have b1399 : edgeBlock 10 467 7 128 := by decide +kernel
  have b1400 : edgeBlock 10 467 8 0 := joinBlocks b1398 b1399
  have b1401 : edgeBlock 10 467 8 256 := by decide +kernel
  have b1402 : edgeBlock 10 467 9 0 := joinBlocks b1400 b1401
  have b1403 : edgeBlock 10 467 9 512 := by decide +kernel
  have b1404 : edgeBlock 10 467 10 0 := joinBlocks b1402 b1403
  have b1405 : edgeBlock 10 467 10 1024 := by decide +kernel
  have b1406 : edgeBlock 10 467 11 0 := joinBlocks b1404 b1405
  have b1407 : passed 11 467 := fromEdges (by decide +kernel) b1406
  exact ⟨b1392, b1393, b1407⟩

set_option maxHeartbeats 0 in
private theorem grp88 : edgeBlock 11 37 2 0 ∧ edgeBlock 11 37 0 4 := by
  have b1408 : edgeBlock 11 37 0 3 := fromChild (p := 467) (by decide +kernel) grp87.2.2
  have b1409 : edgeBlock 11 37 1 2 := joinBlocks grp87.2.1 b1408
  have b1410 : edgeBlock 11 37 2 0 := joinBlocks grp87.1 b1409
  have b1411 : edgeBlock 10 271 6 0 := by decide +kernel
  have b1412 : edgeBlock 10 271 6 64 := by decide +kernel
  have b1413 : edgeBlock 10 271 7 0 := joinBlocks b1411 b1412
  have b1414 : edgeBlock 10 271 7 128 := by decide +kernel
  have b1415 : edgeBlock 10 271 8 0 := joinBlocks b1413 b1414
  have b1416 : edgeBlock 10 271 8 256 := by decide +kernel
  have b1417 : edgeBlock 10 271 9 0 := joinBlocks b1415 b1416
  have b1418 : edgeBlock 10 271 9 512 := by decide +kernel
  have b1419 : edgeBlock 10 271 10 0 := joinBlocks b1417 b1418
  have b1420 : edgeBlock 10 271 10 1024 := by decide +kernel
  have b1421 : edgeBlock 10 271 11 0 := joinBlocks b1419 b1420
  have b1422 : passed 11 271 := fromEdges (by decide +kernel) b1421
  have b1423 : edgeBlock 11 37 0 4 := fromChild (p := 271) (by decide +kernel) b1422
  exact ⟨b1410, b1423⟩

set_option maxHeartbeats 0 in
private theorem grp89 : edgeBlock 11 37 5 0 ∧ edgeBlock 11 37 5 32 := by
  have b1424 : edgeBlock 11 37 0 5 := by decide +kernel
  have b1425 : edgeBlock 11 37 1 4 := joinBlocks grp88.2 b1424
  have b1426 : edgeBlock 11 37 1 6 := by decide +kernel
  have b1427 : edgeBlock 11 37 2 4 := joinBlocks b1425 b1426
  have b1428 : edgeBlock 11 37 3 0 := joinBlocks grp88.1 b1427
  have b1429 : edgeBlock 11 37 1 8 := by decide +kernel
  have b1430 : edgeBlock 11 37 1 10 := by decide +kernel
  have b1431 : edgeBlock 11 37 2 8 := joinBlocks b1429 b1430
  have b1432 : edgeBlock 11 37 2 12 := by decide +kernel
  have b1433 : edgeBlock 11 37 3 8 := joinBlocks b1431 b1432
  have b1434 : edgeBlock 11 37 4 0 := joinBlocks b1428 b1433
  have b1435 : edgeBlock 11 37 4 16 := by decide +kernel
  have b1436 : edgeBlock 11 37 5 0 := joinBlocks b1434 b1435
  have b1437 : edgeBlock 11 37 4 32 := by decide +kernel
  have b1438 : edgeBlock 11 37 4 48 := by decide +kernel
  have b1439 : edgeBlock 11 37 5 32 := joinBlocks b1437 b1438
  exact ⟨b1436, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp90 : seedBlock 1 8 := by
  have b1440 : edgeBlock 11 37 6 0 := joinBlocks grp89.1 grp89.2
  have b1441 : edgeBlock 11 37 6 64 := by decide +kernel
  have b1442 : edgeBlock 11 37 7 0 := joinBlocks b1440 b1441
  have b1443 : edgeBlock 11 37 7 128 := by decide +kernel
  have b1444 : edgeBlock 11 37 8 0 := joinBlocks b1442 b1443
  have b1445 : edgeBlock 11 37 8 256 := by decide +kernel
  have b1446 : edgeBlock 11 37 9 0 := joinBlocks b1444 b1445
  have b1447 : edgeBlock 11 37 9 512 := by decide +kernel
  have b1448 : edgeBlock 11 37 10 0 := joinBlocks b1446 b1447
  have b1449 : edgeBlock 11 37 10 1024 := by decide +kernel
  have b1450 : edgeBlock 11 37 11 0 := joinBlocks b1448 b1449
  have b1451 : edgeBlock 11 37 11 2048 := by decide +kernel
  have b1452 : edgeBlock 11 37 12 0 := joinBlocks b1450 b1451
  have b1453 : passed 12 37 := fromEdges (by decide +kernel) b1452
  have b1454 : seedBlock 0 9 := seedFromChild b1453
  have b1455 : seedBlock 1 8 := joinBlocks grp75.2.1 b1454
  exact b1455

set_option maxHeartbeats 0 in
private theorem grp91 : seedBlock 0 10 ∧ edgeBlock 9 1019 0 0 ∧ edgeBlock 7 29527 5 0 ∧ edgeBlock 7 29527 5 32 := by
  have b1456 : seedBlock 0 10 := by decide +kernel
  have b1457 : edgeBlock 8 7417 8 0 := by decide +kernel
  have b1458 : edgeBlock 8 7417 8 256 := by decide +kernel
  have b1459 : edgeBlock 8 7417 9 0 := joinBlocks b1457 b1458
  have b1460 : edgeBlock 8 7417 9 512 := by decide +kernel
  have b1461 : edgeBlock 8 7417 10 0 := joinBlocks b1459 b1460
  have b1462 : edgeBlock 8 7417 10 1024 := by decide +kernel
  have b1463 : edgeBlock 8 7417 11 0 := joinBlocks b1461 b1462
  have b1464 : passed 9 7417 := fromEdges (by decide +kernel) b1463
  have b1465 : edgeBlock 9 1019 0 0 := fromChild (p := 7417) (by decide +kernel) b1464
  have b1466 : edgeBlock 7 29527 3 0 := by decide +kernel
  have b1467 : edgeBlock 7 29527 3 8 := by decide +kernel
  have b1468 : edgeBlock 7 29527 4 0 := joinBlocks b1466 b1467
  have b1469 : edgeBlock 7 29527 4 16 := by decide +kernel
  have b1470 : edgeBlock 7 29527 5 0 := joinBlocks b1468 b1469
  have b1471 : edgeBlock 7 29527 5 32 := by decide +kernel
  exact ⟨b1456, b1465, b1470, b1471⟩

set_option maxHeartbeats 0 in
private theorem grp92 : edgeBlock 8 6011 0 0 ∧ edgeBlock 6 161047 9 0 := by
  have b1472 : edgeBlock 7 29527 6 0 := joinBlocks grp91.2.2.1 grp91.2.2.2
  have b1473 : edgeBlock 7 29527 6 64 := by decide +kernel
  have b1474 : edgeBlock 7 29527 7 0 := joinBlocks b1472 b1473
  have b1475 : edgeBlock 7 29527 7 128 := by decide +kernel
  have b1476 : edgeBlock 7 29527 8 0 := joinBlocks b1474 b1475
  have b1477 : edgeBlock 7 29527 8 256 := by decide +kernel
  have b1478 : edgeBlock 7 29527 9 0 := joinBlocks b1476 b1477
  have b1479 : edgeBlock 7 29527 9 512 := by decide +kernel
  have b1480 : edgeBlock 7 29527 10 0 := joinBlocks b1478 b1479
  have b1481 : edgeBlock 7 29527 10 1024 := by decide +kernel
  have b1482 : edgeBlock 7 29527 11 0 := joinBlocks b1480 b1481
  have b1483 : passed 8 29527 := fromEdges (by decide +kernel) b1482
  have b1484 : edgeBlock 8 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b1483
  have b1485 : edgeBlock 6 161047 8 0 := by decide +kernel
  have b1486 : edgeBlock 6 161047 8 256 := by decide +kernel
  have b1487 : edgeBlock 6 161047 9 0 := joinBlocks b1485 b1486
  exact ⟨b1484, b1487⟩

set_option maxHeartbeats 0 in
private theorem grp93 : edgeBlock 7 47653 6 0 := by
  have b1488 : edgeBlock 6 161047 9 512 := by decide +kernel
  have b1489 : edgeBlock 6 161047 10 0 := joinBlocks grp92.2 b1488
  have b1490 : passed 7 161047 := fromEdges (by decide +kernel) b1489
  have b1491 : edgeBlock 7 47653 0 0 := fromChild (p := 161047) (by decide +kernel) b1490
  have b1492 : edgeBlock 7 47653 0 1 := by decide +kernel
  have b1493 : edgeBlock 7 47653 1 0 := joinBlocks b1491 b1492
  have b1494 : edgeBlock 7 47653 1 2 := by decide +kernel
  have b1495 : edgeBlock 7 47653 2 0 := joinBlocks b1493 b1494
  have b1496 : edgeBlock 7 47653 2 4 := by decide +kernel
  have b1497 : edgeBlock 7 47653 3 0 := joinBlocks b1495 b1496
  have b1498 : edgeBlock 7 47653 3 8 := by decide +kernel
  have b1499 : edgeBlock 7 47653 4 0 := joinBlocks b1497 b1498
  have b1500 : edgeBlock 7 47653 4 16 := by decide +kernel
  have b1501 : edgeBlock 7 47653 5 0 := joinBlocks b1499 b1500
  have b1502 : edgeBlock 7 47653 5 32 := by decide +kernel
  have b1503 : edgeBlock 7 47653 6 0 := joinBlocks b1501 b1502
  exact b1503

set_option maxHeartbeats 0 in
private theorem grp94 : edgeBlock 8 6011 3 0 ∧ edgeBlock 8 6011 3 8 := by
  have b1504 : edgeBlock 7 47653 6 64 := by decide +kernel
  have b1505 : edgeBlock 7 47653 7 0 := joinBlocks grp93 b1504
  have b1506 : edgeBlock 7 47653 7 128 := by decide +kernel
  have b1507 : edgeBlock 7 47653 8 0 := joinBlocks b1505 b1506
  have b1508 : edgeBlock 7 47653 8 256 := by decide +kernel
  have b1509 : edgeBlock 7 47653 9 0 := joinBlocks b1507 b1508
  have b1510 : edgeBlock 7 47653 9 512 := by decide +kernel
  have b1511 : edgeBlock 7 47653 10 0 := joinBlocks b1509 b1510
  have b1512 : passed 8 47653 := fromEdges (by decide +kernel) b1511
  have b1513 : edgeBlock 8 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b1512
  have b1514 : edgeBlock 8 6011 1 0 := joinBlocks grp92.1 b1513
  have b1515 : edgeBlock 8 6011 1 2 := by decide +kernel
  have b1516 : edgeBlock 8 6011 2 0 := joinBlocks b1514 b1515
  have b1517 : edgeBlock 8 6011 2 4 := by decide +kernel
  have b1518 : edgeBlock 8 6011 3 0 := joinBlocks b1516 b1517
  have b1519 : edgeBlock 8 6011 3 8 := by decide +kernel
  exact ⟨b1518, b1519⟩

set_option maxHeartbeats 0 in
private theorem grp95 : passed 9 6011 := by
  have b1520 : edgeBlock 8 6011 4 0 := joinBlocks grp94.1 grp94.2
  have b1521 : edgeBlock 8 6011 4 16 := by decide +kernel
  have b1522 : edgeBlock 8 6011 5 0 := joinBlocks b1520 b1521
  have b1523 : edgeBlock 8 6011 5 32 := by decide +kernel
  have b1524 : edgeBlock 8 6011 6 0 := joinBlocks b1522 b1523
  have b1525 : edgeBlock 8 6011 6 64 := by decide +kernel
  have b1526 : edgeBlock 8 6011 7 0 := joinBlocks b1524 b1525
  have b1527 : edgeBlock 8 6011 7 128 := by decide +kernel
  have b1528 : edgeBlock 8 6011 8 0 := joinBlocks b1526 b1527
  have b1529 : edgeBlock 8 6011 8 256 := by decide +kernel
  have b1530 : edgeBlock 8 6011 9 0 := joinBlocks b1528 b1529
  have b1531 : edgeBlock 8 6011 9 512 := by decide +kernel
  have b1532 : edgeBlock 8 6011 10 0 := joinBlocks b1530 b1531
  have b1533 : edgeBlock 8 6011 10 1024 := by decide +kernel
  have b1534 : edgeBlock 8 6011 11 0 := joinBlocks b1532 b1533
  have b1535 : passed 9 6011 := fromEdges (by decide +kernel) b1534
  exact b1535

set_option maxHeartbeats 0 in
private theorem grp96 : edgeBlock 9 1019 8 0 := by
  have b1536 : edgeBlock 9 1019 0 1 := fromChild (p := 6011) (by decide +kernel) grp95
  have b1537 : edgeBlock 9 1019 1 0 := joinBlocks grp91.2.1 b1536
  have b1538 : edgeBlock 9 1019 1 2 := by decide +kernel
  have b1539 : edgeBlock 9 1019 2 0 := joinBlocks b1537 b1538
  have b1540 : edgeBlock 9 1019 2 4 := by decide +kernel
  have b1541 : edgeBlock 9 1019 3 0 := joinBlocks b1539 b1540
  have b1542 : edgeBlock 9 1019 3 8 := by decide +kernel
  have b1543 : edgeBlock 9 1019 4 0 := joinBlocks b1541 b1542
  have b1544 : edgeBlock 9 1019 4 16 := by decide +kernel
  have b1545 : edgeBlock 9 1019 5 0 := joinBlocks b1543 b1544
  have b1546 : edgeBlock 9 1019 5 32 := by decide +kernel
  have b1547 : edgeBlock 9 1019 6 0 := joinBlocks b1545 b1546
  have b1548 : edgeBlock 9 1019 6 64 := by decide +kernel
  have b1549 : edgeBlock 9 1019 7 0 := joinBlocks b1547 b1548
  have b1550 : edgeBlock 9 1019 7 128 := by decide +kernel
  have b1551 : edgeBlock 9 1019 8 0 := joinBlocks b1549 b1550
  exact b1551

set_option maxHeartbeats 0 in
private theorem grp97 : edgeBlock 10 179 3 0 := by
  have b1552 : edgeBlock 9 1019 8 256 := by decide +kernel
  have b1553 : edgeBlock 9 1019 9 0 := joinBlocks grp96 b1552
  have b1554 : edgeBlock 9 1019 9 512 := by decide +kernel
  have b1555 : edgeBlock 9 1019 10 0 := joinBlocks b1553 b1554
  have b1556 : edgeBlock 9 1019 10 1024 := by decide +kernel
  have b1557 : edgeBlock 9 1019 11 0 := joinBlocks b1555 b1556
  have b1558 : edgeBlock 9 1019 11 2048 := by decide +kernel
  have b1559 : edgeBlock 9 1019 12 0 := joinBlocks b1557 b1558
  have b1560 : passed 10 1019 := fromEdges (by decide +kernel) b1559
  have b1561 : edgeBlock 10 179 0 0 := fromChild (p := 1019) (by decide +kernel) b1560
  have b1562 : edgeBlock 10 179 0 1 := by decide +kernel
  have b1563 : edgeBlock 10 179 1 0 := joinBlocks b1561 b1562
  have b1564 : edgeBlock 10 179 1 2 := by decide +kernel
  have b1565 : edgeBlock 10 179 2 0 := joinBlocks b1563 b1564
  have b1566 : edgeBlock 10 179 2 4 := by decide +kernel
  have b1567 : edgeBlock 10 179 3 0 := joinBlocks b1565 b1566
  exact b1567

set_option maxHeartbeats 0 in
private theorem grp98 : edgeBlock 10 179 9 0 := by
  have b1568 : edgeBlock 10 179 2 8 := by decide +kernel
  have b1569 : edgeBlock 10 179 1 12 := by decide +kernel
  have b1570 : edgeBlock 10 179 1 14 := by decide +kernel
  have b1571 : edgeBlock 10 179 2 12 := joinBlocks b1569 b1570
  have b1572 : edgeBlock 10 179 3 8 := joinBlocks b1568 b1571
  have b1573 : edgeBlock 10 179 4 0 := joinBlocks grp97 b1572
  have b1574 : edgeBlock 10 179 4 16 := by decide +kernel
  have b1575 : edgeBlock 10 179 5 0 := joinBlocks b1573 b1574
  have b1576 : edgeBlock 10 179 5 32 := by decide +kernel
  have b1577 : edgeBlock 10 179 6 0 := joinBlocks b1575 b1576
  have b1578 : edgeBlock 10 179 6 64 := by decide +kernel
  have b1579 : edgeBlock 10 179 7 0 := joinBlocks b1577 b1578
  have b1580 : edgeBlock 10 179 7 128 := by decide +kernel
  have b1581 : edgeBlock 10 179 8 0 := joinBlocks b1579 b1580
  have b1582 : edgeBlock 10 179 8 256 := by decide +kernel
  have b1583 : edgeBlock 10 179 9 0 := joinBlocks b1581 b1582
  exact b1583

set_option maxHeartbeats 0 in
private theorem grp99 : edgeBlock 11 41 3 0 ∧ edgeBlock 11 41 2 8 ∧ edgeBlock 11 41 1 12 := by
  have b1584 : edgeBlock 10 179 9 512 := by decide +kernel
  have b1585 : edgeBlock 10 179 10 0 := joinBlocks grp98 b1584
  have b1586 : edgeBlock 10 179 10 1024 := by decide +kernel
  have b1587 : edgeBlock 10 179 11 0 := joinBlocks b1585 b1586
  have b1588 : edgeBlock 10 179 11 2048 := by decide +kernel
  have b1589 : edgeBlock 10 179 12 0 := joinBlocks b1587 b1588
  have b1590 : passed 11 179 := fromEdges (by decide +kernel) b1589
  have b1591 : edgeBlock 11 41 0 0 := fromChild (p := 179) (by decide +kernel) b1590
  have b1592 : edgeBlock 11 41 0 1 := by decide +kernel
  have b1593 : edgeBlock 11 41 1 0 := joinBlocks b1591 b1592
  have b1594 : edgeBlock 11 41 1 2 := by decide +kernel
  have b1595 : edgeBlock 11 41 2 0 := joinBlocks b1593 b1594
  have b1596 : edgeBlock 11 41 2 4 := by decide +kernel
  have b1597 : edgeBlock 11 41 3 0 := joinBlocks b1595 b1596
  have b1598 : edgeBlock 11 41 2 8 := by decide +kernel
  have b1599 : edgeBlock 11 41 1 12 := by decide +kernel
  exact ⟨b1597, b1598, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp100 : edgeBlock 11 41 10 0 := by
  have b1600 : edgeBlock 11 41 1 14 := by decide +kernel
  have b1601 : edgeBlock 11 41 2 12 := joinBlocks grp99.2.2 b1600
  have b1602 : edgeBlock 11 41 3 8 := joinBlocks grp99.2.1 b1601
  have b1603 : edgeBlock 11 41 4 0 := joinBlocks grp99.1 b1602
  have b1604 : edgeBlock 11 41 4 16 := by decide +kernel
  have b1605 : edgeBlock 11 41 5 0 := joinBlocks b1603 b1604
  have b1606 : edgeBlock 11 41 5 32 := by decide +kernel
  have b1607 : edgeBlock 11 41 6 0 := joinBlocks b1605 b1606
  have b1608 : edgeBlock 11 41 6 64 := by decide +kernel
  have b1609 : edgeBlock 11 41 7 0 := joinBlocks b1607 b1608
  have b1610 : edgeBlock 11 41 7 128 := by decide +kernel
  have b1611 : edgeBlock 11 41 8 0 := joinBlocks b1609 b1610
  have b1612 : edgeBlock 11 41 8 256 := by decide +kernel
  have b1613 : edgeBlock 11 41 9 0 := joinBlocks b1611 b1612
  have b1614 : edgeBlock 11 41 9 512 := by decide +kernel
  have b1615 : edgeBlock 11 41 10 0 := joinBlocks b1613 b1614
  exact b1615

set_option maxHeartbeats 0 in
private theorem grp101 : seedBlock 2 8 ∧ edgeBlock 11 43 1 0 ∧ edgeBlock 11 43 0 2 ∧ edgeBlock 10 311 5 0 ∧ edgeBlock 10 311 5 32 := by
  have b1616 : edgeBlock 11 41 10 1024 := by decide +kernel
  have b1617 : edgeBlock 11 41 11 0 := joinBlocks grp100 b1616
  have b1618 : edgeBlock 11 41 11 2048 := by decide +kernel
  have b1619 : edgeBlock 11 41 12 0 := joinBlocks b1617 b1618
  have b1620 : passed 12 41 := fromEdges (by decide +kernel) b1619
  have b1621 : seedBlock 0 11 := seedFromChild b1620
  have b1622 : seedBlock 1 10 := joinBlocks grp91.1 b1621
  have b1623 : seedBlock 2 8 := joinBlocks grp90 b1622
  have b1624 : edgeBlock 11 43 1 0 := by decide +kernel
  have b1625 : edgeBlock 11 43 0 2 := by decide +kernel
  have b1626 : edgeBlock 10 311 3 0 := by decide +kernel
  have b1627 : edgeBlock 10 311 3 8 := by decide +kernel
  have b1628 : edgeBlock 10 311 4 0 := joinBlocks b1626 b1627
  have b1629 : edgeBlock 10 311 4 16 := by decide +kernel
  have b1630 : edgeBlock 10 311 5 0 := joinBlocks b1628 b1629
  have b1631 : edgeBlock 10 311 5 32 := by decide +kernel
  exact ⟨b1623, b1624, b1625, b1630, b1631⟩

set_option maxHeartbeats 0 in
private theorem grp102 : edgeBlock 11 43 2 0 ∧ edgeBlock 11 43 1 4 := by
  have b1632 : edgeBlock 10 311 6 0 := joinBlocks grp101.2.2.2.1 grp101.2.2.2.2
  have b1633 : edgeBlock 10 311 6 64 := by decide +kernel
  have b1634 : edgeBlock 10 311 7 0 := joinBlocks b1632 b1633
  have b1635 : edgeBlock 10 311 7 128 := by decide +kernel
  have b1636 : edgeBlock 10 311 8 0 := joinBlocks b1634 b1635
  have b1637 : edgeBlock 10 311 8 256 := by decide +kernel
  have b1638 : edgeBlock 10 311 9 0 := joinBlocks b1636 b1637
  have b1639 : edgeBlock 10 311 9 512 := by decide +kernel
  have b1640 : edgeBlock 10 311 10 0 := joinBlocks b1638 b1639
  have b1641 : edgeBlock 10 311 10 1024 := by decide +kernel
  have b1642 : edgeBlock 10 311 11 0 := joinBlocks b1640 b1641
  have b1643 : passed 11 311 := fromEdges (by decide +kernel) b1642
  have b1644 : edgeBlock 11 43 0 3 := fromChild (p := 311) (by decide +kernel) b1643
  have b1645 : edgeBlock 11 43 1 2 := joinBlocks grp101.2.2.1 b1644
  have b1646 : edgeBlock 11 43 2 0 := joinBlocks grp101.2.1 b1645
  have b1647 : edgeBlock 11 43 1 4 := by decide +kernel
  exact ⟨b1646, b1647⟩

set_option maxHeartbeats 0 in
private theorem grp103 : edgeBlock 11 43 7 0 ∧ edgeBlock 11 43 7 128 := by
  have b1648 : edgeBlock 11 43 0 6 := by decide +kernel
  have b1649 : edgeBlock 11 43 0 7 := fromChild (p := 563) (by decide +kernel) grp24.1
  have b1650 : edgeBlock 11 43 1 6 := joinBlocks b1648 b1649
  have b1651 : edgeBlock 11 43 2 4 := joinBlocks grp102.2 b1650
  have b1652 : edgeBlock 11 43 3 0 := joinBlocks grp102.1 b1651
  have b1653 : edgeBlock 11 43 2 8 := by decide +kernel
  have b1654 : edgeBlock 11 43 2 12 := by decide +kernel
  have b1655 : edgeBlock 11 43 3 8 := joinBlocks b1653 b1654
  have b1656 : edgeBlock 11 43 4 0 := joinBlocks b1652 b1655
  have b1657 : edgeBlock 11 43 4 16 := by decide +kernel
  have b1658 : edgeBlock 11 43 5 0 := joinBlocks b1656 b1657
  have b1659 : edgeBlock 11 43 5 32 := by decide +kernel
  have b1660 : edgeBlock 11 43 6 0 := joinBlocks b1658 b1659
  have b1661 : edgeBlock 11 43 6 64 := by decide +kernel
  have b1662 : edgeBlock 11 43 7 0 := joinBlocks b1660 b1661
  have b1663 : edgeBlock 11 43 7 128 := by decide +kernel
  exact ⟨b1662, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp104 : seedBlock 1 12 ∧ edgeBlock 11 47 0 0 ∧ edgeBlock 10 293 6 0 ∧ edgeBlock 10 293 6 64 := by
  have b1664 : edgeBlock 11 43 8 0 := joinBlocks grp103.1 grp103.2
  have b1665 : edgeBlock 11 43 8 256 := by decide +kernel
  have b1666 : edgeBlock 11 43 9 0 := joinBlocks b1664 b1665
  have b1667 : edgeBlock 11 43 9 512 := by decide +kernel
  have b1668 : edgeBlock 11 43 10 0 := joinBlocks b1666 b1667
  have b1669 : edgeBlock 11 43 10 1024 := by decide +kernel
  have b1670 : edgeBlock 11 43 11 0 := joinBlocks b1668 b1669
  have b1671 : edgeBlock 11 43 11 2048 := by decide +kernel
  have b1672 : edgeBlock 11 43 12 0 := joinBlocks b1670 b1671
  have b1673 : passed 12 43 := fromEdges (by decide +kernel) b1672
  have b1674 : seedBlock 0 12 := seedFromChild b1673
  have b1675 : seedBlock 0 13 := by decide +kernel
  have b1676 : seedBlock 1 12 := joinBlocks b1674 b1675
  have b1677 : edgeBlock 11 47 0 0 := by decide +kernel
  have b1678 : edgeBlock 10 293 6 0 := by decide +kernel
  have b1679 : edgeBlock 10 293 6 64 := by decide +kernel
  exact ⟨b1676, b1677, b1678, b1679⟩

set_option maxHeartbeats 0 in
private theorem grp105 : edgeBlock 11 47 1 0 ∧ edgeBlock 11 47 0 2 ∧ edgeBlock 9 2579 6 0 := by
  have b1680 : edgeBlock 10 293 7 0 := joinBlocks grp104.2.2.1 grp104.2.2.2
  have b1681 : edgeBlock 10 293 7 128 := by decide +kernel
  have b1682 : edgeBlock 10 293 8 0 := joinBlocks b1680 b1681
  have b1683 : edgeBlock 10 293 8 256 := by decide +kernel
  have b1684 : edgeBlock 10 293 9 0 := joinBlocks b1682 b1683
  have b1685 : edgeBlock 10 293 9 512 := by decide +kernel
  have b1686 : edgeBlock 10 293 10 0 := joinBlocks b1684 b1685
  have b1687 : edgeBlock 10 293 10 1024 := by decide +kernel
  have b1688 : edgeBlock 10 293 11 0 := joinBlocks b1686 b1687
  have b1689 : passed 11 293 := fromEdges (by decide +kernel) b1688
  have b1690 : edgeBlock 11 47 0 1 := fromChild (p := 293) (by decide +kernel) b1689
  have b1691 : edgeBlock 11 47 1 0 := joinBlocks grp104.2.1 b1690
  have b1692 : edgeBlock 11 47 0 2 := by decide +kernel
  have b1693 : edgeBlock 9 2579 5 0 := by decide +kernel
  have b1694 : edgeBlock 9 2579 5 32 := by decide +kernel
  have b1695 : edgeBlock 9 2579 6 0 := joinBlocks b1693 b1694
  exact ⟨b1691, b1692, b1695⟩

set_option maxHeartbeats 0 in
private theorem grp106 : edgeBlock 10 641 3 0 := by
  have b1696 : edgeBlock 9 2579 6 64 := by decide +kernel
  have b1697 : edgeBlock 9 2579 7 0 := joinBlocks grp105.2.2 b1696
  have b1698 : edgeBlock 9 2579 7 128 := by decide +kernel
  have b1699 : edgeBlock 9 2579 8 0 := joinBlocks b1697 b1698
  have b1700 : edgeBlock 9 2579 8 256 := by decide +kernel
  have b1701 : edgeBlock 9 2579 9 0 := joinBlocks b1699 b1700
  have b1702 : edgeBlock 9 2579 9 512 := by decide +kernel
  have b1703 : edgeBlock 9 2579 10 0 := joinBlocks b1701 b1702
  have b1704 : passed 10 2579 := fromEdges (by decide +kernel) b1703
  have b1705 : edgeBlock 10 641 0 0 := fromChild (p := 2579) (by decide +kernel) b1704
  have b1706 : edgeBlock 10 641 0 1 := by decide +kernel
  have b1707 : edgeBlock 10 641 1 0 := joinBlocks b1705 b1706
  have b1708 : edgeBlock 10 641 1 2 := by decide +kernel
  have b1709 : edgeBlock 10 641 2 0 := joinBlocks b1707 b1708
  have b1710 : edgeBlock 10 641 2 4 := by decide +kernel
  have b1711 : edgeBlock 10 641 3 0 := joinBlocks b1709 b1710
  exact b1711

set_option maxHeartbeats 0 in
private theorem grp107 : edgeBlock 11 47 0 3 := by
  have b1712 : edgeBlock 10 641 3 8 := by decide +kernel
  have b1713 : edgeBlock 10 641 4 0 := joinBlocks grp106 b1712
  have b1714 : edgeBlock 10 641 4 16 := by decide +kernel
  have b1715 : edgeBlock 10 641 5 0 := joinBlocks b1713 b1714
  have b1716 : edgeBlock 10 641 5 32 := by decide +kernel
  have b1717 : edgeBlock 10 641 6 0 := joinBlocks b1715 b1716
  have b1718 : edgeBlock 10 641 6 64 := by decide +kernel
  have b1719 : edgeBlock 10 641 7 0 := joinBlocks b1717 b1718
  have b1720 : edgeBlock 10 641 7 128 := by decide +kernel
  have b1721 : edgeBlock 10 641 8 0 := joinBlocks b1719 b1720
  have b1722 : edgeBlock 10 641 8 256 := by decide +kernel
  have b1723 : edgeBlock 10 641 9 0 := joinBlocks b1721 b1722
  have b1724 : edgeBlock 10 641 9 512 := by decide +kernel
  have b1725 : edgeBlock 10 641 10 0 := joinBlocks b1723 b1724
  have b1726 : passed 11 641 := fromEdges (by decide +kernel) b1725
  have b1727 : edgeBlock 11 47 0 3 := fromChild (p := 641) (by decide +kernel) b1726
  exact b1727

set_option maxHeartbeats 0 in
private theorem grp108 : edgeBlock 11 47 8 0 := by
  have b1728 : edgeBlock 11 47 1 2 := joinBlocks grp105.2.1 grp107
  have b1729 : edgeBlock 11 47 2 0 := joinBlocks grp105.1 b1728
  have b1730 : edgeBlock 11 47 2 4 := by decide +kernel
  have b1731 : edgeBlock 11 47 3 0 := joinBlocks b1729 b1730
  have b1732 : edgeBlock 11 47 2 8 := by decide +kernel
  have b1733 : edgeBlock 11 47 2 12 := by decide +kernel
  have b1734 : edgeBlock 11 47 3 8 := joinBlocks b1732 b1733
  have b1735 : edgeBlock 11 47 4 0 := joinBlocks b1731 b1734
  have b1736 : edgeBlock 11 47 4 16 := by decide +kernel
  have b1737 : edgeBlock 11 47 5 0 := joinBlocks b1735 b1736
  have b1738 : edgeBlock 11 47 5 32 := by decide +kernel
  have b1739 : edgeBlock 11 47 6 0 := joinBlocks b1737 b1738
  have b1740 : edgeBlock 11 47 6 64 := by decide +kernel
  have b1741 : edgeBlock 11 47 7 0 := joinBlocks b1739 b1740
  have b1742 : edgeBlock 11 47 7 128 := by decide +kernel
  have b1743 : edgeBlock 11 47 8 0 := joinBlocks b1741 b1742
  exact b1743

set_option maxHeartbeats 0 in
private theorem grp109 : seedBlock 4 0 ∧ seedBlock 0 16 := by
  have b1744 : edgeBlock 11 47 8 256 := by decide +kernel
  have b1745 : edgeBlock 11 47 9 0 := joinBlocks grp108 b1744
  have b1746 : edgeBlock 11 47 9 512 := by decide +kernel
  have b1747 : edgeBlock 11 47 10 0 := joinBlocks b1745 b1746
  have b1748 : edgeBlock 11 47 10 1024 := by decide +kernel
  have b1749 : edgeBlock 11 47 11 0 := joinBlocks b1747 b1748
  have b1750 : edgeBlock 11 47 11 2048 := by decide +kernel
  have b1751 : edgeBlock 11 47 12 0 := joinBlocks b1749 b1750
  have b1752 : passed 12 47 := fromEdges (by decide +kernel) b1751
  have b1753 : seedBlock 0 14 := seedFromChild b1752
  have b1754 : seedBlock 0 15 := by decide +kernel
  have b1755 : seedBlock 1 14 := joinBlocks b1753 b1754
  have b1756 : seedBlock 2 12 := joinBlocks grp104.1 b1755
  have b1757 : seedBlock 3 8 := joinBlocks grp101.1 b1756
  have b1758 : seedBlock 4 0 := joinBlocks grp75.1 b1757
  have b1759 : seedBlock 0 16 := by decide +kernel
  exact ⟨b1758, b1759⟩

set_option maxHeartbeats 0 in
private theorem grp110 : edgeBlock 11 53 7 0 ∧ edgeBlock 11 53 7 128 := by
  have b1760 : edgeBlock 11 53 2 0 := by decide +kernel
  have b1761 : edgeBlock 11 53 1 4 := by decide +kernel
  have b1762 : edgeBlock 11 53 0 6 := by decide +kernel
  have b1763 : edgeBlock 11 53 0 7 := by decide +kernel
  have b1764 : edgeBlock 11 53 1 6 := joinBlocks b1762 b1763
  have b1765 : edgeBlock 11 53 2 4 := joinBlocks b1761 b1764
  have b1766 : edgeBlock 11 53 3 0 := joinBlocks b1760 b1765
  have b1767 : edgeBlock 11 53 3 8 := by decide +kernel
  have b1768 : edgeBlock 11 53 4 0 := joinBlocks b1766 b1767
  have b1769 : edgeBlock 11 53 4 16 := by decide +kernel
  have b1770 : edgeBlock 11 53 5 0 := joinBlocks b1768 b1769
  have b1771 : edgeBlock 11 53 5 32 := by decide +kernel
  have b1772 : edgeBlock 11 53 6 0 := joinBlocks b1770 b1771
  have b1773 : edgeBlock 11 53 6 64 := by decide +kernel
  have b1774 : edgeBlock 11 53 7 0 := joinBlocks b1772 b1773
  have b1775 : edgeBlock 11 53 7 128 := by decide +kernel
  exact ⟨b1774, b1775⟩

set_option maxHeartbeats 0 in
private theorem grp111 : seedBlock 2 16 ∧ edgeBlock 10 457 8 0 ∧ edgeBlock 10 457 8 256 := by
  have b1776 : edgeBlock 11 53 8 0 := joinBlocks grp110.1 grp110.2
  have b1777 : edgeBlock 11 53 8 256 := by decide +kernel
  have b1778 : edgeBlock 11 53 9 0 := joinBlocks b1776 b1777
  have b1779 : edgeBlock 11 53 9 512 := by decide +kernel
  have b1780 : edgeBlock 11 53 10 0 := joinBlocks b1778 b1779
  have b1781 : edgeBlock 11 53 10 1024 := by decide +kernel
  have b1782 : edgeBlock 11 53 11 0 := joinBlocks b1780 b1781
  have b1783 : edgeBlock 11 53 11 2048 := by decide +kernel
  have b1784 : edgeBlock 11 53 12 0 := joinBlocks b1782 b1783
  have b1785 : passed 12 53 := fromEdges (by decide +kernel) b1784
  have b1786 : seedBlock 0 17 := seedFromChild b1785
  have b1787 : seedBlock 1 16 := joinBlocks grp109.2 b1786
  have b1788 : seedBlock 1 18 := by decide +kernel
  have b1789 : seedBlock 2 16 := joinBlocks b1787 b1788
  have b1790 : edgeBlock 10 457 8 0 := by decide +kernel
  have b1791 : edgeBlock 10 457 8 256 := by decide +kernel
  exact ⟨b1789, b1790, b1791⟩

set_option maxHeartbeats 0 in
private theorem grp112 : edgeBlock 11 59 3 0 ∧ edgeBlock 11 59 3 8 := by
  have b1792 : edgeBlock 10 457 9 0 := joinBlocks grp111.2.1 grp111.2.2
  have b1793 : edgeBlock 10 457 9 512 := by decide +kernel
  have b1794 : edgeBlock 10 457 10 0 := joinBlocks b1792 b1793
  have b1795 : edgeBlock 10 457 10 1024 := by decide +kernel
  have b1796 : edgeBlock 10 457 11 0 := joinBlocks b1794 b1795
  have b1797 : passed 11 457 := fromEdges (by decide +kernel) b1796
  have b1798 : edgeBlock 11 59 0 0 := fromChild (p := 457) (by decide +kernel) b1797
  have b1799 : edgeBlock 11 59 0 1 := by decide +kernel
  have b1800 : edgeBlock 11 59 1 0 := joinBlocks b1798 b1799
  have b1801 : edgeBlock 11 59 1 2 := by decide +kernel
  have b1802 : edgeBlock 11 59 2 0 := joinBlocks b1800 b1801
  have b1803 : edgeBlock 11 59 1 4 := by decide +kernel
  have b1804 : edgeBlock 11 59 1 6 := by decide +kernel
  have b1805 : edgeBlock 11 59 2 4 := joinBlocks b1803 b1804
  have b1806 : edgeBlock 11 59 3 0 := joinBlocks b1802 b1805
  have b1807 : edgeBlock 11 59 3 8 := by decide +kernel
  exact ⟨b1806, b1807⟩

set_option maxHeartbeats 0 in
private theorem grp113 : edgeBlock 11 59 11 0 ∧ edgeBlock 11 59 11 2048 := by
  have b1808 : edgeBlock 11 59 4 0 := joinBlocks grp112.1 grp112.2
  have b1809 : edgeBlock 11 59 4 16 := by decide +kernel
  have b1810 : edgeBlock 11 59 5 0 := joinBlocks b1808 b1809
  have b1811 : edgeBlock 11 59 5 32 := by decide +kernel
  have b1812 : edgeBlock 11 59 6 0 := joinBlocks b1810 b1811
  have b1813 : edgeBlock 11 59 6 64 := by decide +kernel
  have b1814 : edgeBlock 11 59 7 0 := joinBlocks b1812 b1813
  have b1815 : edgeBlock 11 59 7 128 := by decide +kernel
  have b1816 : edgeBlock 11 59 8 0 := joinBlocks b1814 b1815
  have b1817 : edgeBlock 11 59 8 256 := by decide +kernel
  have b1818 : edgeBlock 11 59 9 0 := joinBlocks b1816 b1817
  have b1819 : edgeBlock 11 59 9 512 := by decide +kernel
  have b1820 : edgeBlock 11 59 10 0 := joinBlocks b1818 b1819
  have b1821 : edgeBlock 11 59 10 1024 := by decide +kernel
  have b1822 : edgeBlock 11 59 11 0 := joinBlocks b1820 b1821
  have b1823 : edgeBlock 11 59 11 2048 := by decide +kernel
  exact ⟨b1822, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp114 : seedBlock 0 20 ∧ edgeBlock 10 281 10 0 := by
  have b1824 : edgeBlock 11 59 12 0 := joinBlocks grp113.1 grp113.2
  have b1825 : passed 12 59 := fromEdges (by decide +kernel) b1824
  have b1826 : seedBlock 0 20 := seedFromChild b1825
  have b1827 : edgeBlock 10 281 4 0 := by decide +kernel
  have b1828 : edgeBlock 10 281 4 16 := by decide +kernel
  have b1829 : edgeBlock 10 281 5 0 := joinBlocks b1827 b1828
  have b1830 : edgeBlock 10 281 5 32 := by decide +kernel
  have b1831 : edgeBlock 10 281 6 0 := joinBlocks b1829 b1830
  have b1832 : edgeBlock 10 281 6 64 := by decide +kernel
  have b1833 : edgeBlock 10 281 7 0 := joinBlocks b1831 b1832
  have b1834 : edgeBlock 10 281 7 128 := by decide +kernel
  have b1835 : edgeBlock 10 281 8 0 := joinBlocks b1833 b1834
  have b1836 : edgeBlock 10 281 8 256 := by decide +kernel
  have b1837 : edgeBlock 10 281 9 0 := joinBlocks b1835 b1836
  have b1838 : edgeBlock 10 281 9 512 := by decide +kernel
  have b1839 : edgeBlock 10 281 10 0 := joinBlocks b1837 b1838
  exact ⟨b1826, b1839⟩

set_option maxHeartbeats 0 in
private theorem grp115 : edgeBlock 11 61 1 0 ∧ edgeBlock 11 61 0 2 ∧ edgeBlock 11 61 0 3 := by
  have b1840 : edgeBlock 10 281 10 1024 := by decide +kernel
  have b1841 : edgeBlock 10 281 11 0 := joinBlocks grp114.2 b1840
  have b1842 : passed 11 281 := fromEdges (by decide +kernel) b1841
  have b1843 : edgeBlock 11 61 0 0 := fromChild (p := 281) (by decide +kernel) b1842
  have b1844 : edgeBlock 11 61 0 1 := by decide +kernel
  have b1845 : edgeBlock 11 61 1 0 := joinBlocks b1843 b1844
  have b1846 : edgeBlock 11 61 0 2 := by decide +kernel
  have b1847 : edgeBlock 10 997 7 0 := by decide +kernel
  have b1848 : edgeBlock 10 997 7 128 := by decide +kernel
  have b1849 : edgeBlock 10 997 8 0 := joinBlocks b1847 b1848
  have b1850 : edgeBlock 10 997 8 256 := by decide +kernel
  have b1851 : edgeBlock 10 997 9 0 := joinBlocks b1849 b1850
  have b1852 : edgeBlock 10 997 9 512 := by decide +kernel
  have b1853 : edgeBlock 10 997 10 0 := joinBlocks b1851 b1852
  have b1854 : passed 11 997 := fromEdges (by decide +kernel) b1853
  have b1855 : edgeBlock 11 61 0 3 := fromChild (p := 997) (by decide +kernel) b1854
  exact ⟨b1845, b1846, b1855⟩

set_option maxHeartbeats 0 in
private theorem grp116 : edgeBlock 11 61 9 0 := by
  have b1856 : edgeBlock 11 61 1 2 := joinBlocks grp115.2.1 grp115.2.2
  have b1857 : edgeBlock 11 61 2 0 := joinBlocks grp115.1 b1856
  have b1858 : edgeBlock 11 61 2 4 := by decide +kernel
  have b1859 : edgeBlock 11 61 3 0 := joinBlocks b1857 b1858
  have b1860 : edgeBlock 11 61 3 8 := by decide +kernel
  have b1861 : edgeBlock 11 61 4 0 := joinBlocks b1859 b1860
  have b1862 : edgeBlock 11 61 4 16 := by decide +kernel
  have b1863 : edgeBlock 11 61 5 0 := joinBlocks b1861 b1862
  have b1864 : edgeBlock 11 61 5 32 := by decide +kernel
  have b1865 : edgeBlock 11 61 6 0 := joinBlocks b1863 b1864
  have b1866 : edgeBlock 11 61 6 64 := by decide +kernel
  have b1867 : edgeBlock 11 61 7 0 := joinBlocks b1865 b1866
  have b1868 : edgeBlock 11 61 7 128 := by decide +kernel
  have b1869 : edgeBlock 11 61 8 0 := joinBlocks b1867 b1868
  have b1870 : edgeBlock 11 61 8 256 := by decide +kernel
  have b1871 : edgeBlock 11 61 9 0 := joinBlocks b1869 b1870
  exact b1871

set_option maxHeartbeats 0 in
private theorem grp117 : seedBlock 3 16 ∧ edgeBlock 11 67 1 0 ∧ edgeBlock 11 67 0 2 ∧ edgeBlock 10 541 9 0 ∧ edgeBlock 10 541 9 512 := by
  have b1872 : edgeBlock 11 61 9 512 := by decide +kernel
  have b1873 : edgeBlock 11 61 10 0 := joinBlocks grp116 b1872
  have b1874 : edgeBlock 11 61 10 1024 := by decide +kernel
  have b1875 : edgeBlock 11 61 11 0 := joinBlocks b1873 b1874
  have b1876 : edgeBlock 11 61 11 2048 := by decide +kernel
  have b1877 : edgeBlock 11 61 12 0 := joinBlocks b1875 b1876
  have b1878 : passed 12 61 := fromEdges (by decide +kernel) b1877
  have b1879 : seedBlock 0 21 := seedFromChild b1878
  have b1880 : seedBlock 1 20 := joinBlocks grp114.1 b1879
  have b1881 : seedBlock 1 22 := by decide +kernel
  have b1882 : seedBlock 2 20 := joinBlocks b1880 b1881
  have b1883 : seedBlock 3 16 := joinBlocks grp111.1 b1882
  have b1884 : edgeBlock 11 67 1 0 := by decide +kernel
  have b1885 : edgeBlock 11 67 0 2 := by decide +kernel
  have b1886 : edgeBlock 10 541 9 0 := by decide +kernel
  have b1887 : edgeBlock 10 541 9 512 := by decide +kernel
  exact ⟨b1883, b1884, b1885, b1886, b1887⟩

set_option maxHeartbeats 0 in
private theorem grp118 : edgeBlock 11 67 6 0 ∧ edgeBlock 11 67 6 64 := by
  have b1888 : edgeBlock 10 541 10 0 := joinBlocks grp117.2.2.2.1 grp117.2.2.2.2
  have b1889 : passed 11 541 := fromEdges (by decide +kernel) b1888
  have b1890 : edgeBlock 11 67 0 3 := fromChild (p := 541) (by decide +kernel) b1889
  have b1891 : edgeBlock 11 67 1 2 := joinBlocks grp117.2.2.1 b1890
  have b1892 : edgeBlock 11 67 2 0 := joinBlocks grp117.2.1 b1891
  have b1893 : edgeBlock 11 67 2 4 := by decide +kernel
  have b1894 : edgeBlock 11 67 3 0 := joinBlocks b1892 b1893
  have b1895 : edgeBlock 11 67 3 8 := by decide +kernel
  have b1896 : edgeBlock 11 67 4 0 := joinBlocks b1894 b1895
  have b1897 : edgeBlock 11 67 3 16 := by decide +kernel
  have b1898 : edgeBlock 11 67 3 24 := by decide +kernel
  have b1899 : edgeBlock 11 67 4 16 := joinBlocks b1897 b1898
  have b1900 : edgeBlock 11 67 5 0 := joinBlocks b1896 b1899
  have b1901 : edgeBlock 11 67 5 32 := by decide +kernel
  have b1902 : edgeBlock 11 67 6 0 := joinBlocks b1900 b1901
  have b1903 : edgeBlock 11 67 6 64 := by decide +kernel
  exact ⟨b1902, b1903⟩

set_option maxHeartbeats 0 in
private theorem grp119 : seedBlock 1 24 ∧ edgeBlock 10 397 7 0 := by
  have b1904 : edgeBlock 11 67 7 0 := joinBlocks grp118.1 grp118.2
  have b1905 : edgeBlock 11 67 7 128 := by decide +kernel
  have b1906 : edgeBlock 11 67 8 0 := joinBlocks b1904 b1905
  have b1907 : edgeBlock 11 67 8 256 := by decide +kernel
  have b1908 : edgeBlock 11 67 9 0 := joinBlocks b1906 b1907
  have b1909 : edgeBlock 11 67 9 512 := by decide +kernel
  have b1910 : edgeBlock 11 67 10 0 := joinBlocks b1908 b1909
  have b1911 : edgeBlock 11 67 10 1024 := by decide +kernel
  have b1912 : edgeBlock 11 67 11 0 := joinBlocks b1910 b1911
  have b1913 : passed 12 67 := fromEdges (by decide +kernel) b1912
  have b1914 : seedBlock 0 24 := seedFromChild b1913
  have b1915 : seedBlock 0 25 := by decide +kernel
  have b1916 : seedBlock 1 24 := joinBlocks b1914 b1915
  have b1917 : edgeBlock 10 397 6 0 := by decide +kernel
  have b1918 : edgeBlock 10 397 6 64 := by decide +kernel
  have b1919 : edgeBlock 10 397 7 0 := joinBlocks b1917 b1918
  exact ⟨b1916, b1919⟩

set_option maxHeartbeats 0 in
private theorem grp120 : edgeBlock 11 71 3 0 := by
  have b1920 : edgeBlock 10 397 7 128 := by decide +kernel
  have b1921 : edgeBlock 10 397 8 0 := joinBlocks grp119.2 b1920
  have b1922 : edgeBlock 10 397 8 256 := by decide +kernel
  have b1923 : edgeBlock 10 397 9 0 := joinBlocks b1921 b1922
  have b1924 : edgeBlock 10 397 9 512 := by decide +kernel
  have b1925 : edgeBlock 10 397 10 0 := joinBlocks b1923 b1924
  have b1926 : edgeBlock 10 397 10 1024 := by decide +kernel
  have b1927 : edgeBlock 10 397 11 0 := joinBlocks b1925 b1926
  have b1928 : passed 11 397 := fromEdges (by decide +kernel) b1927
  have b1929 : edgeBlock 11 71 0 0 := fromChild (p := 397) (by decide +kernel) b1928
  have b1930 : edgeBlock 11 71 0 1 := by decide +kernel
  have b1931 : edgeBlock 11 71 1 0 := joinBlocks b1929 b1930
  have b1932 : edgeBlock 11 71 1 2 := by decide +kernel
  have b1933 : edgeBlock 11 71 2 0 := joinBlocks b1931 b1932
  have b1934 : edgeBlock 11 71 2 4 := by decide +kernel
  have b1935 : edgeBlock 11 71 3 0 := joinBlocks b1933 b1934
  exact b1935

set_option maxHeartbeats 0 in
private theorem grp121 : edgeBlock 11 71 11 0 := by
  have b1936 : edgeBlock 11 71 3 8 := by decide +kernel
  have b1937 : edgeBlock 11 71 4 0 := joinBlocks grp120 b1936
  have b1938 : edgeBlock 11 71 4 16 := by decide +kernel
  have b1939 : edgeBlock 11 71 5 0 := joinBlocks b1937 b1938
  have b1940 : edgeBlock 11 71 5 32 := by decide +kernel
  have b1941 : edgeBlock 11 71 6 0 := joinBlocks b1939 b1940
  have b1942 : edgeBlock 11 71 6 64 := by decide +kernel
  have b1943 : edgeBlock 11 71 7 0 := joinBlocks b1941 b1942
  have b1944 : edgeBlock 11 71 7 128 := by decide +kernel
  have b1945 : edgeBlock 11 71 8 0 := joinBlocks b1943 b1944
  have b1946 : edgeBlock 11 71 8 256 := by decide +kernel
  have b1947 : edgeBlock 11 71 9 0 := joinBlocks b1945 b1946
  have b1948 : edgeBlock 11 71 9 512 := by decide +kernel
  have b1949 : edgeBlock 11 71 10 0 := joinBlocks b1947 b1948
  have b1950 : edgeBlock 11 71 10 1024 := by decide +kernel
  have b1951 : edgeBlock 11 71 11 0 := joinBlocks b1949 b1950
  exact b1951

set_option maxHeartbeats 0 in
private theorem grp122 : seedBlock 0 26 ∧ edgeBlock 11 73 9 0 ∧ edgeBlock 11 73 9 512 := by
  have b1952 : passed 12 71 := fromEdges (by decide +kernel) grp121
  have b1953 : seedBlock 0 26 := seedFromChild b1952
  have b1954 : edgeBlock 11 73 3 0 := by decide +kernel
  have b1955 : edgeBlock 11 73 3 8 := by decide +kernel
  have b1956 : edgeBlock 11 73 4 0 := joinBlocks b1954 b1955
  have b1957 : edgeBlock 11 73 4 16 := by decide +kernel
  have b1958 : edgeBlock 11 73 5 0 := joinBlocks b1956 b1957
  have b1959 : edgeBlock 11 73 5 32 := by decide +kernel
  have b1960 : edgeBlock 11 73 6 0 := joinBlocks b1958 b1959
  have b1961 : edgeBlock 11 73 6 64 := by decide +kernel
  have b1962 : edgeBlock 11 73 7 0 := joinBlocks b1960 b1961
  have b1963 : edgeBlock 11 73 7 128 := by decide +kernel
  have b1964 : edgeBlock 11 73 8 0 := joinBlocks b1962 b1963
  have b1965 : edgeBlock 11 73 8 256 := by decide +kernel
  have b1966 : edgeBlock 11 73 9 0 := joinBlocks b1964 b1965
  have b1967 : edgeBlock 11 73 9 512 := by decide +kernel
  exact ⟨b1953, b1966, b1967⟩

set_option maxHeartbeats 0 in
private theorem grp123 : seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 10 419 0 0 ∧ edgeBlock 8 8539 9 0 := by
  have b1968 : edgeBlock 11 73 10 0 := joinBlocks grp122.2.1 grp122.2.2
  have b1969 : edgeBlock 11 73 10 1024 := by decide +kernel
  have b1970 : edgeBlock 11 73 11 0 := joinBlocks b1968 b1969
  have b1971 : passed 12 73 := fromEdges (by decide +kernel) b1970
  have b1972 : seedBlock 0 27 := seedFromChild b1971
  have b1973 : seedBlock 1 26 := joinBlocks grp122.1 b1972
  have b1974 : seedBlock 2 24 := joinBlocks grp119.1 b1973
  have b1975 : seedBlock 1 28 := by decide +kernel
  have b1976 : edgeBlock 10 419 0 0 := by decide +kernel
  have b1977 : edgeBlock 8 8539 6 0 := by decide +kernel
  have b1978 : edgeBlock 8 8539 6 64 := by decide +kernel
  have b1979 : edgeBlock 8 8539 7 0 := joinBlocks b1977 b1978
  have b1980 : edgeBlock 8 8539 7 128 := by decide +kernel
  have b1981 : edgeBlock 8 8539 8 0 := joinBlocks b1979 b1980
  have b1982 : edgeBlock 8 8539 8 256 := by decide +kernel
  have b1983 : edgeBlock 8 8539 9 0 := joinBlocks b1981 b1982
  exact ⟨b1974, b1975, b1976, b1983⟩

set_option maxHeartbeats 0 in
private theorem grp124 : edgeBlock 9 2797 6 0 := by
  have b1984 : edgeBlock 8 8539 9 512 := by decide +kernel
  have b1985 : edgeBlock 8 8539 10 0 := joinBlocks grp123.2.2.2 b1984
  have b1986 : passed 9 8539 := fromEdges (by decide +kernel) b1985
  have b1987 : edgeBlock 9 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b1986
  have b1988 : edgeBlock 9 2797 0 1 := by decide +kernel
  have b1989 : edgeBlock 9 2797 1 0 := joinBlocks b1987 b1988
  have b1990 : edgeBlock 9 2797 1 2 := by decide +kernel
  have b1991 : edgeBlock 9 2797 2 0 := joinBlocks b1989 b1990
  have b1992 : edgeBlock 9 2797 2 4 := by decide +kernel
  have b1993 : edgeBlock 9 2797 3 0 := joinBlocks b1991 b1992
  have b1994 : edgeBlock 9 2797 3 8 := by decide +kernel
  have b1995 : edgeBlock 9 2797 4 0 := joinBlocks b1993 b1994
  have b1996 : edgeBlock 9 2797 4 16 := by decide +kernel
  have b1997 : edgeBlock 9 2797 5 0 := joinBlocks b1995 b1996
  have b1998 : edgeBlock 9 2797 5 32 := by decide +kernel
  have b1999 : edgeBlock 9 2797 6 0 := joinBlocks b1997 b1998
  exact b1999

set_option maxHeartbeats 0 in
private theorem grp125 : edgeBlock 10 419 3 0 ∧ edgeBlock 10 419 3 8 := by
  have b2000 : edgeBlock 9 2797 6 64 := by decide +kernel
  have b2001 : edgeBlock 9 2797 7 0 := joinBlocks grp124 b2000
  have b2002 : edgeBlock 9 2797 7 128 := by decide +kernel
  have b2003 : edgeBlock 9 2797 8 0 := joinBlocks b2001 b2002
  have b2004 : edgeBlock 9 2797 8 256 := by decide +kernel
  have b2005 : edgeBlock 9 2797 9 0 := joinBlocks b2003 b2004
  have b2006 : edgeBlock 9 2797 9 512 := by decide +kernel
  have b2007 : edgeBlock 9 2797 10 0 := joinBlocks b2005 b2006
  have b2008 : passed 10 2797 := fromEdges (by decide +kernel) b2007
  have b2009 : edgeBlock 10 419 0 1 := fromChild (p := 2797) (by decide +kernel) b2008
  have b2010 : edgeBlock 10 419 1 0 := joinBlocks grp123.2.2.1 b2009
  have b2011 : edgeBlock 10 419 1 2 := by decide +kernel
  have b2012 : edgeBlock 10 419 2 0 := joinBlocks b2010 b2011
  have b2013 : edgeBlock 10 419 2 4 := by decide +kernel
  have b2014 : edgeBlock 10 419 3 0 := joinBlocks b2012 b2013
  have b2015 : edgeBlock 10 419 3 8 := by decide +kernel
  exact ⟨b2014, b2015⟩

set_option maxHeartbeats 0 in
private theorem grp126 : passed 11 419 := by
  have b2016 : edgeBlock 10 419 4 0 := joinBlocks grp125.1 grp125.2
  have b2017 : edgeBlock 10 419 4 16 := by decide +kernel
  have b2018 : edgeBlock 10 419 5 0 := joinBlocks b2016 b2017
  have b2019 : edgeBlock 10 419 5 32 := by decide +kernel
  have b2020 : edgeBlock 10 419 6 0 := joinBlocks b2018 b2019
  have b2021 : edgeBlock 10 419 6 64 := by decide +kernel
  have b2022 : edgeBlock 10 419 7 0 := joinBlocks b2020 b2021
  have b2023 : edgeBlock 10 419 7 128 := by decide +kernel
  have b2024 : edgeBlock 10 419 8 0 := joinBlocks b2022 b2023
  have b2025 : edgeBlock 10 419 8 256 := by decide +kernel
  have b2026 : edgeBlock 10 419 9 0 := joinBlocks b2024 b2025
  have b2027 : edgeBlock 10 419 9 512 := by decide +kernel
  have b2028 : edgeBlock 10 419 10 0 := joinBlocks b2026 b2027
  have b2029 : edgeBlock 10 419 10 1024 := by decide +kernel
  have b2030 : edgeBlock 10 419 11 0 := joinBlocks b2028 b2029
  have b2031 : passed 11 419 := fromEdges (by decide +kernel) b2030
  exact b2031

set_option maxHeartbeats 0 in
private theorem grp127 : edgeBlock 11 79 7 0 ∧ edgeBlock 11 79 7 128 := by
  have b2032 : edgeBlock 11 79 0 0 := fromChild (p := 419) (by decide +kernel) grp126
  have b2033 : edgeBlock 11 79 0 1 := by decide +kernel
  have b2034 : edgeBlock 11 79 1 0 := joinBlocks b2032 b2033
  have b2035 : edgeBlock 11 79 1 2 := by decide +kernel
  have b2036 : edgeBlock 11 79 2 0 := joinBlocks b2034 b2035
  have b2037 : edgeBlock 11 79 2 4 := by decide +kernel
  have b2038 : edgeBlock 11 79 3 0 := joinBlocks b2036 b2037
  have b2039 : edgeBlock 11 79 3 8 := by decide +kernel
  have b2040 : edgeBlock 11 79 4 0 := joinBlocks b2038 b2039
  have b2041 : edgeBlock 11 79 4 16 := by decide +kernel
  have b2042 : edgeBlock 11 79 5 0 := joinBlocks b2040 b2041
  have b2043 : edgeBlock 11 79 5 32 := by decide +kernel
  have b2044 : edgeBlock 11 79 6 0 := joinBlocks b2042 b2043
  have b2045 : edgeBlock 11 79 6 64 := by decide +kernel
  have b2046 : edgeBlock 11 79 7 0 := joinBlocks b2044 b2045
  have b2047 : edgeBlock 11 79 7 128 := by decide +kernel
  exact ⟨b2046, b2047⟩

set_option maxHeartbeats 0 in
private theorem grp128 : seedBlock 5 0 ∧ edgeBlock 10 499 2 0 := by
  have b2048 : edgeBlock 11 79 8 0 := joinBlocks grp127.1 grp127.2
  have b2049 : edgeBlock 11 79 8 256 := by decide +kernel
  have b2050 : edgeBlock 11 79 9 0 := joinBlocks b2048 b2049
  have b2051 : edgeBlock 11 79 9 512 := by decide +kernel
  have b2052 : edgeBlock 11 79 10 0 := joinBlocks b2050 b2051
  have b2053 : edgeBlock 11 79 10 1024 := by decide +kernel
  have b2054 : edgeBlock 11 79 11 0 := joinBlocks b2052 b2053
  have b2055 : passed 12 79 := fromEdges (by decide +kernel) b2054
  have b2056 : seedBlock 0 30 := seedFromChild b2055
  have b2057 : seedBlock 0 31 := by decide +kernel
  have b2058 : seedBlock 1 30 := joinBlocks b2056 b2057
  have b2059 : seedBlock 2 28 := joinBlocks grp123.2.1 b2058
  have b2060 : seedBlock 3 24 := joinBlocks grp123.1 b2059
  have b2061 : seedBlock 4 16 := joinBlocks grp117.1 b2060
  have b2062 : seedBlock 5 0 := joinBlocks grp109.1 b2061
  have b2063 : edgeBlock 10 499 2 0 := by decide +kernel
  exact ⟨b2062, b2063⟩

set_option maxHeartbeats 0 in
private theorem grp129 : edgeBlock 10 499 10 0 := by
  have b2064 : edgeBlock 10 499 2 4 := by decide +kernel
  have b2065 : edgeBlock 10 499 3 0 := joinBlocks grp128.2 b2064
  have b2066 : edgeBlock 10 499 3 8 := by decide +kernel
  have b2067 : edgeBlock 10 499 4 0 := joinBlocks b2065 b2066
  have b2068 : edgeBlock 10 499 4 16 := by decide +kernel
  have b2069 : edgeBlock 10 499 5 0 := joinBlocks b2067 b2068
  have b2070 : edgeBlock 10 499 5 32 := by decide +kernel
  have b2071 : edgeBlock 10 499 6 0 := joinBlocks b2069 b2070
  have b2072 : edgeBlock 10 499 6 64 := by decide +kernel
  have b2073 : edgeBlock 10 499 7 0 := joinBlocks b2071 b2072
  have b2074 : edgeBlock 10 499 7 128 := by decide +kernel
  have b2075 : edgeBlock 10 499 8 0 := joinBlocks b2073 b2074
  have b2076 : edgeBlock 10 499 8 256 := by decide +kernel
  have b2077 : edgeBlock 10 499 9 0 := joinBlocks b2075 b2076
  have b2078 : edgeBlock 10 499 9 512 := by decide +kernel
  have b2079 : edgeBlock 10 499 10 0 := joinBlocks b2077 b2078
  exact b2079

set_option maxHeartbeats 0 in
private theorem grp130 : edgeBlock 11 83 4 0 := by
  have b2080 : edgeBlock 10 499 10 1024 := by decide +kernel
  have b2081 : edgeBlock 10 499 11 0 := joinBlocks grp129 b2080
  have b2082 : passed 11 499 := fromEdges (by decide +kernel) b2081
  have b2083 : edgeBlock 11 83 0 0 := fromChild (p := 499) (by decide +kernel) b2082
  have b2084 : edgeBlock 11 83 0 1 := by decide +kernel
  have b2085 : edgeBlock 11 83 1 0 := joinBlocks b2083 b2084
  have b2086 : edgeBlock 11 83 1 2 := by decide +kernel
  have b2087 : edgeBlock 11 83 2 0 := joinBlocks b2085 b2086
  have b2088 : edgeBlock 11 83 1 4 := by decide +kernel
  have b2089 : edgeBlock 11 83 1 6 := by decide +kernel
  have b2090 : edgeBlock 11 83 2 4 := joinBlocks b2088 b2089
  have b2091 : edgeBlock 11 83 3 0 := joinBlocks b2087 b2090
  have b2092 : edgeBlock 11 83 2 8 := by decide +kernel
  have b2093 : edgeBlock 11 83 2 12 := by decide +kernel
  have b2094 : edgeBlock 11 83 3 8 := joinBlocks b2092 b2093
  have b2095 : edgeBlock 11 83 4 0 := joinBlocks b2091 b2094
  exact b2095

set_option maxHeartbeats 0 in
private theorem grp131 : seedBlock 0 32 := by
  have b2096 : edgeBlock 11 83 4 16 := by decide +kernel
  have b2097 : edgeBlock 11 83 5 0 := joinBlocks grp130 b2096
  have b2098 : edgeBlock 11 83 5 32 := by decide +kernel
  have b2099 : edgeBlock 11 83 6 0 := joinBlocks b2097 b2098
  have b2100 : edgeBlock 11 83 6 64 := by decide +kernel
  have b2101 : edgeBlock 11 83 7 0 := joinBlocks b2099 b2100
  have b2102 : edgeBlock 11 83 7 128 := by decide +kernel
  have b2103 : edgeBlock 11 83 8 0 := joinBlocks b2101 b2102
  have b2104 : edgeBlock 11 83 8 256 := by decide +kernel
  have b2105 : edgeBlock 11 83 9 0 := joinBlocks b2103 b2104
  have b2106 : edgeBlock 11 83 9 512 := by decide +kernel
  have b2107 : edgeBlock 11 83 10 0 := joinBlocks b2105 b2106
  have b2108 : edgeBlock 11 83 10 1024 := by decide +kernel
  have b2109 : edgeBlock 11 83 11 0 := joinBlocks b2107 b2108
  have b2110 : passed 12 83 := fromEdges (by decide +kernel) b2109
  have b2111 : seedBlock 0 32 := seedFromChild b2110
  exact b2111

set_option maxHeartbeats 0 in
private theorem grp132 : seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 9 1847 7 0 := by
  have b2112 : seedBlock 0 33 := by decide +kernel
  have b2113 : seedBlock 1 32 := joinBlocks grp131 b2112
  have b2114 : seedBlock 0 34 := by decide +kernel
  have b2115 : edgeBlock 9 1847 1 0 := by decide +kernel
  have b2116 : edgeBlock 9 1847 1 2 := by decide +kernel
  have b2117 : edgeBlock 9 1847 2 0 := joinBlocks b2115 b2116
  have b2118 : edgeBlock 9 1847 2 4 := by decide +kernel
  have b2119 : edgeBlock 9 1847 3 0 := joinBlocks b2117 b2118
  have b2120 : edgeBlock 9 1847 3 8 := by decide +kernel
  have b2121 : edgeBlock 9 1847 4 0 := joinBlocks b2119 b2120
  have b2122 : edgeBlock 9 1847 4 16 := by decide +kernel
  have b2123 : edgeBlock 9 1847 5 0 := joinBlocks b2121 b2122
  have b2124 : edgeBlock 9 1847 5 32 := by decide +kernel
  have b2125 : edgeBlock 9 1847 6 0 := joinBlocks b2123 b2124
  have b2126 : edgeBlock 9 1847 6 64 := by decide +kernel
  have b2127 : edgeBlock 9 1847 7 0 := joinBlocks b2125 b2126
  exact ⟨b2113, b2114, b2127⟩

set_option maxHeartbeats 0 in
private theorem grp133 : edgeBlock 10 379 2 0 ∧ edgeBlock 10 379 1 4 ∧ edgeBlock 10 379 0 6 := by
  have b2128 : edgeBlock 9 1847 7 128 := by decide +kernel
  have b2129 : edgeBlock 9 1847 8 0 := joinBlocks grp132.2.2 b2128
  have b2130 : edgeBlock 9 1847 8 256 := by decide +kernel
  have b2131 : edgeBlock 9 1847 9 0 := joinBlocks b2129 b2130
  have b2132 : edgeBlock 9 1847 9 512 := by decide +kernel
  have b2133 : edgeBlock 9 1847 10 0 := joinBlocks b2131 b2132
  have b2134 : edgeBlock 9 1847 10 1024 := by decide +kernel
  have b2135 : edgeBlock 9 1847 11 0 := joinBlocks b2133 b2134
  have b2136 : passed 10 1847 := fromEdges (by decide +kernel) b2135
  have b2137 : edgeBlock 10 379 0 0 := fromChild (p := 1847) (by decide +kernel) b2136
  have b2138 : edgeBlock 10 379 0 1 := by decide +kernel
  have b2139 : edgeBlock 10 379 1 0 := joinBlocks b2137 b2138
  have b2140 : edgeBlock 10 379 1 2 := by decide +kernel
  have b2141 : edgeBlock 10 379 2 0 := joinBlocks b2139 b2140
  have b2142 : edgeBlock 10 379 1 4 := by decide +kernel
  have b2143 : edgeBlock 10 379 0 6 := by decide +kernel
  exact ⟨b2141, b2142, b2143⟩

set_option maxHeartbeats 0 in
private theorem grp134 : edgeBlock 10 379 3 0 := by
  have b2144 : edgeBlock 9 4231 4 0 := by decide +kernel
  have b2145 : edgeBlock 9 4231 4 16 := by decide +kernel
  have b2146 : edgeBlock 9 4231 5 0 := joinBlocks b2144 b2145
  have b2147 : edgeBlock 9 4231 5 32 := by decide +kernel
  have b2148 : edgeBlock 9 4231 6 0 := joinBlocks b2146 b2147
  have b2149 : edgeBlock 9 4231 6 64 := by decide +kernel
  have b2150 : edgeBlock 9 4231 7 0 := joinBlocks b2148 b2149
  have b2151 : edgeBlock 9 4231 7 128 := by decide +kernel
  have b2152 : edgeBlock 9 4231 8 0 := joinBlocks b2150 b2151
  have b2153 : edgeBlock 9 4231 8 256 := by decide +kernel
  have b2154 : edgeBlock 9 4231 9 0 := joinBlocks b2152 b2153
  have b2155 : passed 10 4231 := fromEdges (by decide +kernel) b2154
  have b2156 : edgeBlock 10 379 0 7 := fromChild (p := 4231) (by decide +kernel) b2155
  have b2157 : edgeBlock 10 379 1 6 := joinBlocks grp133.2.2 b2156
  have b2158 : edgeBlock 10 379 2 4 := joinBlocks grp133.2.1 b2157
  have b2159 : edgeBlock 10 379 3 0 := joinBlocks grp133.1 b2158
  exact b2159

set_option maxHeartbeats 0 in
private theorem grp135 : edgeBlock 10 379 11 0 := by
  have b2160 : edgeBlock 10 379 3 8 := by decide +kernel
  have b2161 : edgeBlock 10 379 4 0 := joinBlocks grp134 b2160
  have b2162 : edgeBlock 10 379 4 16 := by decide +kernel
  have b2163 : edgeBlock 10 379 5 0 := joinBlocks b2161 b2162
  have b2164 : edgeBlock 10 379 5 32 := by decide +kernel
  have b2165 : edgeBlock 10 379 6 0 := joinBlocks b2163 b2164
  have b2166 : edgeBlock 10 379 6 64 := by decide +kernel
  have b2167 : edgeBlock 10 379 7 0 := joinBlocks b2165 b2166
  have b2168 : edgeBlock 10 379 7 128 := by decide +kernel
  have b2169 : edgeBlock 10 379 8 0 := joinBlocks b2167 b2168
  have b2170 : edgeBlock 10 379 8 256 := by decide +kernel
  have b2171 : edgeBlock 10 379 9 0 := joinBlocks b2169 b2170
  have b2172 : edgeBlock 10 379 9 512 := by decide +kernel
  have b2173 : edgeBlock 10 379 10 0 := joinBlocks b2171 b2172
  have b2174 : edgeBlock 10 379 10 1024 := by decide +kernel
  have b2175 : edgeBlock 10 379 11 0 := joinBlocks b2173 b2174
  exact b2175

set_option maxHeartbeats 0 in
private theorem grp136 : edgeBlock 11 89 6 0 := by
  have b2176 : passed 11 379 := fromEdges (by decide +kernel) grp135
  have b2177 : edgeBlock 11 89 0 0 := fromChild (p := 379) (by decide +kernel) b2176
  have b2178 : edgeBlock 11 89 0 1 := by decide +kernel
  have b2179 : edgeBlock 11 89 1 0 := joinBlocks b2177 b2178
  have b2180 : edgeBlock 11 89 1 2 := by decide +kernel
  have b2181 : edgeBlock 11 89 2 0 := joinBlocks b2179 b2180
  have b2182 : edgeBlock 11 89 1 4 := by decide +kernel
  have b2183 : edgeBlock 11 89 1 6 := by decide +kernel
  have b2184 : edgeBlock 11 89 2 4 := joinBlocks b2182 b2183
  have b2185 : edgeBlock 11 89 3 0 := joinBlocks b2181 b2184
  have b2186 : edgeBlock 11 89 3 8 := by decide +kernel
  have b2187 : edgeBlock 11 89 4 0 := joinBlocks b2185 b2186
  have b2188 : edgeBlock 11 89 4 16 := by decide +kernel
  have b2189 : edgeBlock 11 89 5 0 := joinBlocks b2187 b2188
  have b2190 : edgeBlock 11 89 5 32 := by decide +kernel
  have b2191 : edgeBlock 11 89 6 0 := joinBlocks b2189 b2190
  exact b2191

set_option maxHeartbeats 0 in
private theorem grp137 : seedBlock 2 32 ∧ seedBlock 1 36 ∧ seedBlock 0 38 := by
  have b2192 : edgeBlock 11 89 6 64 := by decide +kernel
  have b2193 : edgeBlock 11 89 7 0 := joinBlocks grp136 b2192
  have b2194 : edgeBlock 11 89 7 128 := by decide +kernel
  have b2195 : edgeBlock 11 89 8 0 := joinBlocks b2193 b2194
  have b2196 : edgeBlock 11 89 8 256 := by decide +kernel
  have b2197 : edgeBlock 11 89 9 0 := joinBlocks b2195 b2196
  have b2198 : edgeBlock 11 89 9 512 := by decide +kernel
  have b2199 : edgeBlock 11 89 10 0 := joinBlocks b2197 b2198
  have b2200 : edgeBlock 11 89 10 1024 := by decide +kernel
  have b2201 : edgeBlock 11 89 11 0 := joinBlocks b2199 b2200
  have b2202 : passed 12 89 := fromEdges (by decide +kernel) b2201
  have b2203 : seedBlock 0 35 := seedFromChild b2202
  have b2204 : seedBlock 1 34 := joinBlocks grp132.2.1 b2203
  have b2205 : seedBlock 2 32 := joinBlocks grp132.1 b2204
  have b2206 : seedBlock 1 36 := by decide +kernel
  have b2207 : seedBlock 0 38 := by decide +kernel
  exact ⟨b2205, b2206, b2207⟩

set_option maxHeartbeats 0 in
private theorem grp138 : seedBlock 3 32 := by
  have b2208 : edgeBlock 11 97 6 0 := by decide +kernel
  have b2209 : edgeBlock 11 97 6 64 := by decide +kernel
  have b2210 : edgeBlock 11 97 7 0 := joinBlocks b2208 b2209
  have b2211 : edgeBlock 11 97 7 128 := by decide +kernel
  have b2212 : edgeBlock 11 97 8 0 := joinBlocks b2210 b2211
  have b2213 : edgeBlock 11 97 8 256 := by decide +kernel
  have b2214 : edgeBlock 11 97 9 0 := joinBlocks b2212 b2213
  have b2215 : edgeBlock 11 97 9 512 := by decide +kernel
  have b2216 : edgeBlock 11 97 10 0 := joinBlocks b2214 b2215
  have b2217 : edgeBlock 11 97 10 1024 := by decide +kernel
  have b2218 : edgeBlock 11 97 11 0 := joinBlocks b2216 b2217
  have b2219 : passed 12 97 := fromEdges (by decide +kernel) b2218
  have b2220 : seedBlock 0 39 := seedFromChild b2219
  have b2221 : seedBlock 1 38 := joinBlocks grp137.2.2 b2220
  have b2222 : seedBlock 2 36 := joinBlocks grp137.2.1 b2221
  have b2223 : seedBlock 3 32 := joinBlocks grp137.1 b2222
  exact b2223

set_option maxHeartbeats 0 in
private theorem grp139 : seedBlock 0 40 ∧ edgeBlock 11 101 10 0 := by
  have b2224 : seedBlock 0 40 := by decide +kernel
  have b2225 : edgeBlock 11 101 3 0 := by decide +kernel
  have b2226 : edgeBlock 11 101 3 8 := by decide +kernel
  have b2227 : edgeBlock 11 101 4 0 := joinBlocks b2225 b2226
  have b2228 : edgeBlock 11 101 4 16 := by decide +kernel
  have b2229 : edgeBlock 11 101 5 0 := joinBlocks b2227 b2228
  have b2230 : edgeBlock 11 101 5 32 := by decide +kernel
  have b2231 : edgeBlock 11 101 6 0 := joinBlocks b2229 b2230
  have b2232 : edgeBlock 11 101 6 64 := by decide +kernel
  have b2233 : edgeBlock 11 101 7 0 := joinBlocks b2231 b2232
  have b2234 : edgeBlock 11 101 7 128 := by decide +kernel
  have b2235 : edgeBlock 11 101 8 0 := joinBlocks b2233 b2234
  have b2236 : edgeBlock 11 101 8 256 := by decide +kernel
  have b2237 : edgeBlock 11 101 9 0 := joinBlocks b2235 b2236
  have b2238 : edgeBlock 11 101 9 512 := by decide +kernel
  have b2239 : edgeBlock 11 101 10 0 := joinBlocks b2237 b2238
  exact ⟨b2224, b2239⟩

set_option maxHeartbeats 0 in
private theorem grp140 : seedBlock 1 40 ∧ edgeBlock 11 103 0 0 ∧ edgeBlock 10 557 6 0 ∧ edgeBlock 10 557 6 64 := by
  have b2240 : edgeBlock 11 101 10 1024 := by decide +kernel
  have b2241 : edgeBlock 11 101 11 0 := joinBlocks grp139.2 b2240
  have b2242 : passed 12 101 := fromEdges (by decide +kernel) b2241
  have b2243 : seedBlock 0 41 := seedFromChild b2242
  have b2244 : seedBlock 1 40 := joinBlocks grp139.1 b2243
  have b2245 : edgeBlock 11 103 0 0 := by decide +kernel
  have b2246 : edgeBlock 10 557 2 0 := by decide +kernel
  have b2247 : edgeBlock 10 557 2 4 := by decide +kernel
  have b2248 : edgeBlock 10 557 3 0 := joinBlocks b2246 b2247
  have b2249 : edgeBlock 10 557 3 8 := by decide +kernel
  have b2250 : edgeBlock 10 557 4 0 := joinBlocks b2248 b2249
  have b2251 : edgeBlock 10 557 4 16 := by decide +kernel
  have b2252 : edgeBlock 10 557 5 0 := joinBlocks b2250 b2251
  have b2253 : edgeBlock 10 557 5 32 := by decide +kernel
  have b2254 : edgeBlock 10 557 6 0 := joinBlocks b2252 b2253
  have b2255 : edgeBlock 10 557 6 64 := by decide +kernel
  exact ⟨b2244, b2245, b2254, b2255⟩

set_option maxHeartbeats 0 in
private theorem grp141 : edgeBlock 11 103 4 0 := by
  have b2256 : edgeBlock 10 557 7 0 := joinBlocks grp140.2.2.1 grp140.2.2.2
  have b2257 : edgeBlock 10 557 7 128 := by decide +kernel
  have b2258 : edgeBlock 10 557 8 0 := joinBlocks b2256 b2257
  have b2259 : edgeBlock 10 557 8 256 := by decide +kernel
  have b2260 : edgeBlock 10 557 9 0 := joinBlocks b2258 b2259
  have b2261 : edgeBlock 10 557 9 512 := by decide +kernel
  have b2262 : edgeBlock 10 557 10 0 := joinBlocks b2260 b2261
  have b2263 : passed 11 557 := fromEdges (by decide +kernel) b2262
  have b2264 : edgeBlock 11 103 0 1 := fromChild (p := 557) (by decide +kernel) b2263
  have b2265 : edgeBlock 11 103 1 0 := joinBlocks grp140.2.1 b2264
  have b2266 : edgeBlock 11 103 1 2 := by decide +kernel
  have b2267 : edgeBlock 11 103 2 0 := joinBlocks b2265 b2266
  have b2268 : edgeBlock 11 103 2 4 := by decide +kernel
  have b2269 : edgeBlock 11 103 3 0 := joinBlocks b2267 b2268
  have b2270 : edgeBlock 11 103 3 8 := by decide +kernel
  have b2271 : edgeBlock 11 103 4 0 := joinBlocks b2269 b2270
  exact b2271

set_option maxHeartbeats 0 in
private theorem grp142 : seedBlock 0 42 := by
  have b2272 : edgeBlock 11 103 4 16 := by decide +kernel
  have b2273 : edgeBlock 11 103 5 0 := joinBlocks grp141 b2272
  have b2274 : edgeBlock 11 103 5 32 := by decide +kernel
  have b2275 : edgeBlock 11 103 6 0 := joinBlocks b2273 b2274
  have b2276 : edgeBlock 11 103 6 64 := by decide +kernel
  have b2277 : edgeBlock 11 103 7 0 := joinBlocks b2275 b2276
  have b2278 : edgeBlock 11 103 7 128 := by decide +kernel
  have b2279 : edgeBlock 11 103 8 0 := joinBlocks b2277 b2278
  have b2280 : edgeBlock 11 103 8 256 := by decide +kernel
  have b2281 : edgeBlock 11 103 9 0 := joinBlocks b2279 b2280
  have b2282 : edgeBlock 11 103 9 512 := by decide +kernel
  have b2283 : edgeBlock 11 103 10 0 := joinBlocks b2281 b2282
  have b2284 : edgeBlock 11 103 10 1024 := by decide +kernel
  have b2285 : edgeBlock 11 103 11 0 := joinBlocks b2283 b2284
  have b2286 : passed 12 103 := fromEdges (by decide +kernel) b2285
  have b2287 : seedBlock 0 42 := seedFromChild b2286
  exact b2287

set_option maxHeartbeats 0 in
private theorem grp143 : seedBlock 2 40 ∧ edgeBlock 11 107 6 0 := by
  have b2288 : seedBlock 0 43 := by decide +kernel
  have b2289 : seedBlock 1 42 := joinBlocks grp142 b2288
  have b2290 : seedBlock 2 40 := joinBlocks grp140.1 b2289
  have b2291 : edgeBlock 11 107 0 0 := by decide +kernel
  have b2292 : edgeBlock 11 107 0 1 := by decide +kernel
  have b2293 : edgeBlock 11 107 1 0 := joinBlocks b2291 b2292
  have b2294 : edgeBlock 11 107 1 2 := by decide +kernel
  have b2295 : edgeBlock 11 107 2 0 := joinBlocks b2293 b2294
  have b2296 : edgeBlock 11 107 2 4 := by decide +kernel
  have b2297 : edgeBlock 11 107 3 0 := joinBlocks b2295 b2296
  have b2298 : edgeBlock 11 107 3 8 := by decide +kernel
  have b2299 : edgeBlock 11 107 4 0 := joinBlocks b2297 b2298
  have b2300 : edgeBlock 11 107 4 16 := by decide +kernel
  have b2301 : edgeBlock 11 107 5 0 := joinBlocks b2299 b2300
  have b2302 : edgeBlock 11 107 5 32 := by decide +kernel
  have b2303 : edgeBlock 11 107 6 0 := joinBlocks b2301 b2302
  exact ⟨b2290, b2303⟩

set_option maxHeartbeats 0 in
private theorem grp144 : seedBlock 0 44 ∧ edgeBlock 11 109 5 0 ∧ edgeBlock 11 109 5 32 := by
  have b2304 : edgeBlock 11 107 6 64 := by decide +kernel
  have b2305 : edgeBlock 11 107 7 0 := joinBlocks grp143.2 b2304
  have b2306 : edgeBlock 11 107 7 128 := by decide +kernel
  have b2307 : edgeBlock 11 107 8 0 := joinBlocks b2305 b2306
  have b2308 : edgeBlock 11 107 8 256 := by decide +kernel
  have b2309 : edgeBlock 11 107 9 0 := joinBlocks b2307 b2308
  have b2310 : edgeBlock 11 107 9 512 := by decide +kernel
  have b2311 : edgeBlock 11 107 10 0 := joinBlocks b2309 b2310
  have b2312 : edgeBlock 11 107 10 1024 := by decide +kernel
  have b2313 : edgeBlock 11 107 11 0 := joinBlocks b2311 b2312
  have b2314 : passed 12 107 := fromEdges (by decide +kernel) b2313
  have b2315 : seedBlock 0 44 := seedFromChild b2314
  have b2316 : edgeBlock 11 109 4 0 := by decide +kernel
  have b2317 : edgeBlock 11 109 4 16 := by decide +kernel
  have b2318 : edgeBlock 11 109 5 0 := joinBlocks b2316 b2317
  have b2319 : edgeBlock 11 109 5 32 := by decide +kernel
  exact ⟨b2315, b2318, b2319⟩

set_option maxHeartbeats 0 in
private theorem grp145 : seedBlock 1 44 ∧ seedBlock 0 46 ∧ edgeBlock 11 113 5 0 := by
  have b2320 : edgeBlock 11 109 6 0 := joinBlocks grp144.2.1 grp144.2.2
  have b2321 : edgeBlock 11 109 6 64 := by decide +kernel
  have b2322 : edgeBlock 11 109 7 0 := joinBlocks b2320 b2321
  have b2323 : edgeBlock 11 109 7 128 := by decide +kernel
  have b2324 : edgeBlock 11 109 8 0 := joinBlocks b2322 b2323
  have b2325 : edgeBlock 11 109 8 256 := by decide +kernel
  have b2326 : edgeBlock 11 109 9 0 := joinBlocks b2324 b2325
  have b2327 : edgeBlock 11 109 9 512 := by decide +kernel
  have b2328 : edgeBlock 11 109 10 0 := joinBlocks b2326 b2327
  have b2329 : edgeBlock 11 109 10 1024 := by decide +kernel
  have b2330 : edgeBlock 11 109 11 0 := joinBlocks b2328 b2329
  have b2331 : passed 12 109 := fromEdges (by decide +kernel) b2330
  have b2332 : seedBlock 0 45 := seedFromChild b2331
  have b2333 : seedBlock 1 44 := joinBlocks grp144.1 b2332
  have b2334 : seedBlock 0 46 := by decide +kernel
  have b2335 : edgeBlock 11 113 5 0 := by decide +kernel
  exact ⟨b2333, b2334, b2335⟩

set_option maxHeartbeats 0 in
private theorem grp146 : seedBlock 2 44 := by
  have b2336 : edgeBlock 11 113 5 32 := by decide +kernel
  have b2337 : edgeBlock 11 113 6 0 := joinBlocks grp145.2.2 b2336
  have b2338 : edgeBlock 11 113 6 64 := by decide +kernel
  have b2339 : edgeBlock 11 113 7 0 := joinBlocks b2337 b2338
  have b2340 : edgeBlock 11 113 7 128 := by decide +kernel
  have b2341 : edgeBlock 11 113 8 0 := joinBlocks b2339 b2340
  have b2342 : edgeBlock 11 113 8 256 := by decide +kernel
  have b2343 : edgeBlock 11 113 9 0 := joinBlocks b2341 b2342
  have b2344 : edgeBlock 11 113 9 512 := by decide +kernel
  have b2345 : edgeBlock 11 113 10 0 := joinBlocks b2343 b2344
  have b2346 : edgeBlock 11 113 10 1024 := by decide +kernel
  have b2347 : edgeBlock 11 113 11 0 := joinBlocks b2345 b2346
  have b2348 : passed 12 113 := fromEdges (by decide +kernel) b2347
  have b2349 : seedBlock 0 47 := seedFromChild b2348
  have b2350 : seedBlock 1 46 := joinBlocks grp145.2.1 b2349
  have b2351 : seedBlock 2 44 := joinBlocks grp145.1 b2350
  exact b2351

set_option maxHeartbeats 0 in
private theorem grp147 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ edgeBlock 11 131 10 0 := by
  have b2352 : seedBlock 3 40 := joinBlocks grp143.1 grp146
  have b2353 : seedBlock 4 32 := joinBlocks grp138 b2352
  have b2354 : seedBlock 3 48 := by decide +kernel
  have b2355 : edgeBlock 11 131 4 0 := by decide +kernel
  have b2356 : edgeBlock 11 131 4 16 := by decide +kernel
  have b2357 : edgeBlock 11 131 5 0 := joinBlocks b2355 b2356
  have b2358 : edgeBlock 11 131 5 32 := by decide +kernel
  have b2359 : edgeBlock 11 131 6 0 := joinBlocks b2357 b2358
  have b2360 : edgeBlock 11 131 6 64 := by decide +kernel
  have b2361 : edgeBlock 11 131 7 0 := joinBlocks b2359 b2360
  have b2362 : edgeBlock 11 131 7 128 := by decide +kernel
  have b2363 : edgeBlock 11 131 8 0 := joinBlocks b2361 b2362
  have b2364 : edgeBlock 11 131 8 256 := by decide +kernel
  have b2365 : edgeBlock 11 131 9 0 := joinBlocks b2363 b2364
  have b2366 : edgeBlock 11 131 9 512 := by decide +kernel
  have b2367 : edgeBlock 11 131 10 0 := joinBlocks b2365 b2366
  exact ⟨b2353, b2354, b2367⟩

set_option maxHeartbeats 0 in
private theorem grp148 : seedBlock 1 56 ∧ seedBlock 0 58 ∧ seedBlock 0 59 := by
  have b2368 : passed 12 131 := fromEdges (by decide +kernel) grp147.2.2
  have b2369 : seedBlock 0 56 := seedFromChild b2368
  have b2370 : seedBlock 0 57 := by decide +kernel
  have b2371 : seedBlock 1 56 := joinBlocks b2369 b2370
  have b2372 : seedBlock 0 58 := by decide +kernel
  have b2373 : edgeBlock 11 137 6 0 := by decide +kernel
  have b2374 : edgeBlock 11 137 6 64 := by decide +kernel
  have b2375 : edgeBlock 11 137 7 0 := joinBlocks b2373 b2374
  have b2376 : edgeBlock 11 137 7 128 := by decide +kernel
  have b2377 : edgeBlock 11 137 8 0 := joinBlocks b2375 b2376
  have b2378 : edgeBlock 11 137 8 256 := by decide +kernel
  have b2379 : edgeBlock 11 137 9 0 := joinBlocks b2377 b2378
  have b2380 : edgeBlock 11 137 9 512 := by decide +kernel
  have b2381 : edgeBlock 11 137 10 0 := joinBlocks b2379 b2380
  have b2382 : passed 12 137 := fromEdges (by decide +kernel) b2381
  have b2383 : seedBlock 0 59 := seedFromChild b2382
  exact ⟨b2371, b2372, b2383⟩

set_option maxHeartbeats 0 in
private theorem grp149 : seedBlock 2 56 ∧ edgeBlock 11 139 2 0 ∧ edgeBlock 11 139 2 4 := by
  have b2384 : seedBlock 1 58 := joinBlocks grp148.2.1 grp148.2.2
  have b2385 : seedBlock 2 56 := joinBlocks grp148.1 b2384
  have b2386 : edgeBlock 11 139 0 0 := by decide +kernel
  have b2387 : edgeBlock 10 719 7 0 := by decide +kernel
  have b2388 : edgeBlock 10 719 7 128 := by decide +kernel
  have b2389 : edgeBlock 10 719 8 0 := joinBlocks b2387 b2388
  have b2390 : edgeBlock 10 719 8 256 := by decide +kernel
  have b2391 : edgeBlock 10 719 9 0 := joinBlocks b2389 b2390
  have b2392 : edgeBlock 10 719 9 512 := by decide +kernel
  have b2393 : edgeBlock 10 719 10 0 := joinBlocks b2391 b2392
  have b2394 : passed 11 719 := fromEdges (by decide +kernel) b2393
  have b2395 : edgeBlock 11 139 0 1 := fromChild (p := 719) (by decide +kernel) b2394
  have b2396 : edgeBlock 11 139 1 0 := joinBlocks b2386 b2395
  have b2397 : edgeBlock 11 139 1 2 := by decide +kernel
  have b2398 : edgeBlock 11 139 2 0 := joinBlocks b2396 b2397
  have b2399 : edgeBlock 11 139 2 4 := by decide +kernel
  exact ⟨b2385, b2398, b2399⟩

set_option maxHeartbeats 0 in
private theorem grp150 : passed 12 139 := by
  have b2400 : edgeBlock 11 139 3 0 := joinBlocks grp149.2.1 grp149.2.2
  have b2401 : edgeBlock 11 139 3 8 := by decide +kernel
  have b2402 : edgeBlock 11 139 4 0 := joinBlocks b2400 b2401
  have b2403 : edgeBlock 11 139 4 16 := by decide +kernel
  have b2404 : edgeBlock 11 139 5 0 := joinBlocks b2402 b2403
  have b2405 : edgeBlock 11 139 5 32 := by decide +kernel
  have b2406 : edgeBlock 11 139 6 0 := joinBlocks b2404 b2405
  have b2407 : edgeBlock 11 139 6 64 := by decide +kernel
  have b2408 : edgeBlock 11 139 7 0 := joinBlocks b2406 b2407
  have b2409 : edgeBlock 11 139 7 128 := by decide +kernel
  have b2410 : edgeBlock 11 139 8 0 := joinBlocks b2408 b2409
  have b2411 : edgeBlock 11 139 8 256 := by decide +kernel
  have b2412 : edgeBlock 11 139 9 0 := joinBlocks b2410 b2411
  have b2413 : edgeBlock 11 139 9 512 := by decide +kernel
  have b2414 : edgeBlock 11 139 10 0 := joinBlocks b2412 b2413
  have b2415 : passed 12 139 := fromEdges (by decide +kernel) b2414
  exact b2415

set_option maxHeartbeats 0 in
private theorem grp151 : seedBlock 6 0 ∧ seedBlock 0 64 ∧ edgeBlock 11 149 2 0 ∧ edgeBlock 10 1103 6 0 := by
  have b2416 : seedBlock 0 60 := seedFromChild grp150
  have b2417 : seedBlock 0 61 := by decide +kernel
  have b2418 : seedBlock 1 60 := joinBlocks b2416 b2417
  have b2419 : seedBlock 1 62 := by decide +kernel
  have b2420 : seedBlock 2 60 := joinBlocks b2418 b2419
  have b2421 : seedBlock 3 56 := joinBlocks grp149.1 b2420
  have b2422 : seedBlock 4 48 := joinBlocks grp147.2.1 b2421
  have b2423 : seedBlock 5 32 := joinBlocks grp147.1 b2422
  have b2424 : seedBlock 6 0 := joinBlocks grp128.1 b2423
  have b2425 : seedBlock 0 64 := by decide +kernel
  have b2426 : edgeBlock 11 149 2 0 := by decide +kernel
  have b2427 : edgeBlock 10 1103 4 0 := by decide +kernel
  have b2428 : edgeBlock 10 1103 4 16 := by decide +kernel
  have b2429 : edgeBlock 10 1103 5 0 := joinBlocks b2427 b2428
  have b2430 : edgeBlock 10 1103 5 32 := by decide +kernel
  have b2431 : edgeBlock 10 1103 6 0 := joinBlocks b2429 b2430
  exact ⟨b2424, b2425, b2426, b2431⟩

set_option maxHeartbeats 0 in
private theorem grp152 : edgeBlock 11 149 4 0 ∧ edgeBlock 11 149 4 16 := by
  have b2432 : edgeBlock 10 1103 6 64 := by decide +kernel
  have b2433 : edgeBlock 10 1103 7 0 := joinBlocks grp151.2.2.2 b2432
  have b2434 : edgeBlock 10 1103 7 128 := by decide +kernel
  have b2435 : edgeBlock 10 1103 8 0 := joinBlocks b2433 b2434
  have b2436 : edgeBlock 10 1103 8 256 := by decide +kernel
  have b2437 : edgeBlock 10 1103 9 0 := joinBlocks b2435 b2436
  have b2438 : passed 11 1103 := fromEdges (by decide +kernel) b2437
  have b2439 : edgeBlock 11 149 0 4 := fromChild (p := 1103) (by decide +kernel) b2438
  have b2440 : edgeBlock 11 149 0 5 := by decide +kernel
  have b2441 : edgeBlock 11 149 1 4 := joinBlocks b2439 b2440
  have b2442 : edgeBlock 11 149 1 6 := by decide +kernel
  have b2443 : edgeBlock 11 149 2 4 := joinBlocks b2441 b2442
  have b2444 : edgeBlock 11 149 3 0 := joinBlocks grp151.2.2.1 b2443
  have b2445 : edgeBlock 11 149 3 8 := by decide +kernel
  have b2446 : edgeBlock 11 149 4 0 := joinBlocks b2444 b2445
  have b2447 : edgeBlock 11 149 4 16 := by decide +kernel
  exact ⟨b2446, b2447⟩

set_option maxHeartbeats 0 in
private theorem grp153 : seedBlock 1 64 ∧ edgeBlock 10 829 7 0 ∧ edgeBlock 10 829 7 128 := by
  have b2448 : edgeBlock 11 149 5 0 := joinBlocks grp152.1 grp152.2
  have b2449 : edgeBlock 11 149 5 32 := by decide +kernel
  have b2450 : edgeBlock 11 149 6 0 := joinBlocks b2448 b2449
  have b2451 : edgeBlock 11 149 6 64 := by decide +kernel
  have b2452 : edgeBlock 11 149 7 0 := joinBlocks b2450 b2451
  have b2453 : edgeBlock 11 149 7 128 := by decide +kernel
  have b2454 : edgeBlock 11 149 8 0 := joinBlocks b2452 b2453
  have b2455 : edgeBlock 11 149 8 256 := by decide +kernel
  have b2456 : edgeBlock 11 149 9 0 := joinBlocks b2454 b2455
  have b2457 : edgeBlock 11 149 9 512 := by decide +kernel
  have b2458 : edgeBlock 11 149 10 0 := joinBlocks b2456 b2457
  have b2459 : passed 12 149 := fromEdges (by decide +kernel) b2458
  have b2460 : seedBlock 0 65 := seedFromChild b2459
  have b2461 : seedBlock 1 64 := joinBlocks grp151.2.1 b2460
  have b2462 : edgeBlock 10 829 7 0 := by decide +kernel
  have b2463 : edgeBlock 10 829 7 128 := by decide +kernel
  exact ⟨b2461, b2462, b2463⟩

set_option maxHeartbeats 0 in
private theorem grp154 : edgeBlock 11 151 4 0 ∧ edgeBlock 11 151 4 16 := by
  have b2464 : edgeBlock 10 829 8 0 := joinBlocks grp153.2.1 grp153.2.2
  have b2465 : edgeBlock 10 829 8 256 := by decide +kernel
  have b2466 : edgeBlock 10 829 9 0 := joinBlocks b2464 b2465
  have b2467 : edgeBlock 10 829 9 512 := by decide +kernel
  have b2468 : edgeBlock 10 829 10 0 := joinBlocks b2466 b2467
  have b2469 : passed 11 829 := fromEdges (by decide +kernel) b2468
  have b2470 : edgeBlock 11 151 0 0 := fromChild (p := 829) (by decide +kernel) b2469
  have b2471 : edgeBlock 11 151 0 1 := by decide +kernel
  have b2472 : edgeBlock 11 151 1 0 := joinBlocks b2470 b2471
  have b2473 : edgeBlock 11 151 1 2 := by decide +kernel
  have b2474 : edgeBlock 11 151 2 0 := joinBlocks b2472 b2473
  have b2475 : edgeBlock 11 151 2 4 := by decide +kernel
  have b2476 : edgeBlock 11 151 3 0 := joinBlocks b2474 b2475
  have b2477 : edgeBlock 11 151 3 8 := by decide +kernel
  have b2478 : edgeBlock 11 151 4 0 := joinBlocks b2476 b2477
  have b2479 : edgeBlock 11 151 4 16 := by decide +kernel
  exact ⟨b2478, b2479⟩

set_option maxHeartbeats 0 in
private theorem grp155 : seedBlock 2 64 := by
  have b2480 : edgeBlock 11 151 5 0 := joinBlocks grp154.1 grp154.2
  have b2481 : edgeBlock 11 151 5 32 := by decide +kernel
  have b2482 : edgeBlock 11 151 6 0 := joinBlocks b2480 b2481
  have b2483 : edgeBlock 11 151 6 64 := by decide +kernel
  have b2484 : edgeBlock 11 151 7 0 := joinBlocks b2482 b2483
  have b2485 : edgeBlock 11 151 7 128 := by decide +kernel
  have b2486 : edgeBlock 11 151 8 0 := joinBlocks b2484 b2485
  have b2487 : edgeBlock 11 151 8 256 := by decide +kernel
  have b2488 : edgeBlock 11 151 9 0 := joinBlocks b2486 b2487
  have b2489 : edgeBlock 11 151 9 512 := by decide +kernel
  have b2490 : edgeBlock 11 151 10 0 := joinBlocks b2488 b2489
  have b2491 : passed 12 151 := fromEdges (by decide +kernel) b2490
  have b2492 : seedBlock 0 66 := seedFromChild b2491
  have b2493 : seedBlock 0 67 := by decide +kernel
  have b2494 : seedBlock 1 66 := joinBlocks b2492 b2493
  have b2495 : seedBlock 2 64 := joinBlocks grp153.1 b2494
  exact b2495

set_option maxHeartbeats 0 in
private theorem grp156 : seedBlock 0 68 ∧ edgeBlock 10 547 1 0 ∧ edgeBlock 10 547 0 2 ∧ edgeBlock 9 4157 9 0 := by
  have b2496 : seedBlock 0 68 := by decide +kernel
  have b2497 : edgeBlock 10 547 1 0 := by decide +kernel
  have b2498 : edgeBlock 10 547 0 2 := by decide +kernel
  have b2499 : edgeBlock 9 4157 3 0 := by decide +kernel
  have b2500 : edgeBlock 9 4157 3 8 := by decide +kernel
  have b2501 : edgeBlock 9 4157 4 0 := joinBlocks b2499 b2500
  have b2502 : edgeBlock 9 4157 4 16 := by decide +kernel
  have b2503 : edgeBlock 9 4157 5 0 := joinBlocks b2501 b2502
  have b2504 : edgeBlock 9 4157 5 32 := by decide +kernel
  have b2505 : edgeBlock 9 4157 6 0 := joinBlocks b2503 b2504
  have b2506 : edgeBlock 9 4157 6 64 := by decide +kernel
  have b2507 : edgeBlock 9 4157 7 0 := joinBlocks b2505 b2506
  have b2508 : edgeBlock 9 4157 7 128 := by decide +kernel
  have b2509 : edgeBlock 9 4157 8 0 := joinBlocks b2507 b2508
  have b2510 : edgeBlock 9 4157 8 256 := by decide +kernel
  have b2511 : edgeBlock 9 4157 9 0 := joinBlocks b2509 b2510
  exact ⟨b2496, b2497, b2498, b2511⟩

set_option maxHeartbeats 0 in
private theorem grp157 : edgeBlock 10 547 8 0 := by
  have b2512 : passed 10 4157 := fromEdges (by decide +kernel) grp156.2.2.2
  have b2513 : edgeBlock 10 547 0 3 := fromChild (p := 4157) (by decide +kernel) b2512
  have b2514 : edgeBlock 10 547 1 2 := joinBlocks grp156.2.2.1 b2513
  have b2515 : edgeBlock 10 547 2 0 := joinBlocks grp156.2.1 b2514
  have b2516 : edgeBlock 10 547 2 4 := by decide +kernel
  have b2517 : edgeBlock 10 547 3 0 := joinBlocks b2515 b2516
  have b2518 : edgeBlock 10 547 3 8 := by decide +kernel
  have b2519 : edgeBlock 10 547 4 0 := joinBlocks b2517 b2518
  have b2520 : edgeBlock 10 547 4 16 := by decide +kernel
  have b2521 : edgeBlock 10 547 5 0 := joinBlocks b2519 b2520
  have b2522 : edgeBlock 10 547 5 32 := by decide +kernel
  have b2523 : edgeBlock 10 547 6 0 := joinBlocks b2521 b2522
  have b2524 : edgeBlock 10 547 6 64 := by decide +kernel
  have b2525 : edgeBlock 10 547 7 0 := joinBlocks b2523 b2524
  have b2526 : edgeBlock 10 547 7 128 := by decide +kernel
  have b2527 : edgeBlock 10 547 8 0 := joinBlocks b2525 b2526
  exact b2527

set_option maxHeartbeats 0 in
private theorem grp158 : edgeBlock 11 157 5 0 := by
  have b2528 : edgeBlock 10 547 8 256 := by decide +kernel
  have b2529 : edgeBlock 10 547 9 0 := joinBlocks grp157 b2528
  have b2530 : edgeBlock 10 547 9 512 := by decide +kernel
  have b2531 : edgeBlock 10 547 10 0 := joinBlocks b2529 b2530
  have b2532 : passed 11 547 := fromEdges (by decide +kernel) b2531
  have b2533 : edgeBlock 11 157 0 0 := fromChild (p := 547) (by decide +kernel) b2532
  have b2534 : edgeBlock 11 157 0 1 := by decide +kernel
  have b2535 : edgeBlock 11 157 1 0 := joinBlocks b2533 b2534
  have b2536 : edgeBlock 11 157 1 2 := by decide +kernel
  have b2537 : edgeBlock 11 157 2 0 := joinBlocks b2535 b2536
  have b2538 : edgeBlock 11 157 2 4 := by decide +kernel
  have b2539 : edgeBlock 11 157 3 0 := joinBlocks b2537 b2538
  have b2540 : edgeBlock 11 157 3 8 := by decide +kernel
  have b2541 : edgeBlock 11 157 4 0 := joinBlocks b2539 b2540
  have b2542 : edgeBlock 11 157 4 16 := by decide +kernel
  have b2543 : edgeBlock 11 157 5 0 := joinBlocks b2541 b2542
  exact b2543

set_option maxHeartbeats 0 in
private theorem grp159 : seedBlock 3 64 := by
  have b2544 : edgeBlock 11 157 5 32 := by decide +kernel
  have b2545 : edgeBlock 11 157 6 0 := joinBlocks grp158 b2544
  have b2546 : edgeBlock 11 157 6 64 := by decide +kernel
  have b2547 : edgeBlock 11 157 7 0 := joinBlocks b2545 b2546
  have b2548 : edgeBlock 11 157 7 128 := by decide +kernel
  have b2549 : edgeBlock 11 157 8 0 := joinBlocks b2547 b2548
  have b2550 : edgeBlock 11 157 8 256 := by decide +kernel
  have b2551 : edgeBlock 11 157 9 0 := joinBlocks b2549 b2550
  have b2552 : edgeBlock 11 157 9 512 := by decide +kernel
  have b2553 : edgeBlock 11 157 10 0 := joinBlocks b2551 b2552
  have b2554 : passed 12 157 := fromEdges (by decide +kernel) b2553
  have b2555 : seedBlock 0 69 := seedFromChild b2554
  have b2556 : seedBlock 1 68 := joinBlocks grp156.1 b2555
  have b2557 : seedBlock 1 70 := by decide +kernel
  have b2558 : seedBlock 2 68 := joinBlocks b2556 b2557
  have b2559 : seedBlock 3 64 := joinBlocks grp155 b2558
  exact b2559

set_option maxHeartbeats 0 in
private theorem grp160 : edgeBlock 11 163 9 0 ∧ edgeBlock 11 163 9 512 := by
  have b2560 : edgeBlock 11 163 2 0 := by decide +kernel
  have b2561 : edgeBlock 11 163 2 4 := by decide +kernel
  have b2562 : edgeBlock 11 163 3 0 := joinBlocks b2560 b2561
  have b2563 : edgeBlock 11 163 3 8 := by decide +kernel
  have b2564 : edgeBlock 11 163 4 0 := joinBlocks b2562 b2563
  have b2565 : edgeBlock 11 163 4 16 := by decide +kernel
  have b2566 : edgeBlock 11 163 5 0 := joinBlocks b2564 b2565
  have b2567 : edgeBlock 11 163 5 32 := by decide +kernel
  have b2568 : edgeBlock 11 163 6 0 := joinBlocks b2566 b2567
  have b2569 : edgeBlock 11 163 6 64 := by decide +kernel
  have b2570 : edgeBlock 11 163 7 0 := joinBlocks b2568 b2569
  have b2571 : edgeBlock 11 163 7 128 := by decide +kernel
  have b2572 : edgeBlock 11 163 8 0 := joinBlocks b2570 b2571
  have b2573 : edgeBlock 11 163 8 256 := by decide +kernel
  have b2574 : edgeBlock 11 163 9 0 := joinBlocks b2572 b2573
  have b2575 : edgeBlock 11 163 9 512 := by decide +kernel
  exact ⟨b2574, b2575⟩

set_option maxHeartbeats 0 in
private theorem grp161 : seedBlock 1 72 ∧ edgeBlock 11 167 8 0 := by
  have b2576 : edgeBlock 11 163 10 0 := joinBlocks grp160.1 grp160.2
  have b2577 : passed 12 163 := fromEdges (by decide +kernel) b2576
  have b2578 : seedBlock 0 72 := seedFromChild b2577
  have b2579 : seedBlock 0 73 := by decide +kernel
  have b2580 : seedBlock 1 72 := joinBlocks b2578 b2579
  have b2581 : edgeBlock 11 167 3 0 := by decide +kernel
  have b2582 : edgeBlock 11 167 3 8 := by decide +kernel
  have b2583 : edgeBlock 11 167 4 0 := joinBlocks b2581 b2582
  have b2584 : edgeBlock 11 167 4 16 := by decide +kernel
  have b2585 : edgeBlock 11 167 5 0 := joinBlocks b2583 b2584
  have b2586 : edgeBlock 11 167 5 32 := by decide +kernel
  have b2587 : edgeBlock 11 167 6 0 := joinBlocks b2585 b2586
  have b2588 : edgeBlock 11 167 6 64 := by decide +kernel
  have b2589 : edgeBlock 11 167 7 0 := joinBlocks b2587 b2588
  have b2590 : edgeBlock 11 167 7 128 := by decide +kernel
  have b2591 : edgeBlock 11 167 8 0 := joinBlocks b2589 b2590
  exact ⟨b2580, b2591⟩

set_option maxHeartbeats 0 in
private theorem grp162 : seedBlock 4 64 ∧ edgeBlock 10 1019 2 0 ∧ edgeBlock 10 1019 2 4 := by
  have b2592 : edgeBlock 11 167 8 256 := by decide +kernel
  have b2593 : edgeBlock 11 167 9 0 := joinBlocks grp161.2 b2592
  have b2594 : edgeBlock 11 167 9 512 := by decide +kernel
  have b2595 : edgeBlock 11 167 10 0 := joinBlocks b2593 b2594
  have b2596 : passed 12 167 := fromEdges (by decide +kernel) b2595
  have b2597 : seedBlock 0 74 := seedFromChild b2596
  have b2598 : seedBlock 0 75 := by decide +kernel
  have b2599 : seedBlock 1 74 := joinBlocks b2597 b2598
  have b2600 : seedBlock 2 72 := joinBlocks grp161.1 b2599
  have b2601 : seedBlock 2 76 := by decide +kernel
  have b2602 : seedBlock 3 72 := joinBlocks b2600 b2601
  have b2603 : seedBlock 4 64 := joinBlocks grp159 b2602
  have b2604 : edgeBlock 10 1019 1 0 := by decide +kernel
  have b2605 : edgeBlock 10 1019 1 2 := by decide +kernel
  have b2606 : edgeBlock 10 1019 2 0 := joinBlocks b2604 b2605
  have b2607 : edgeBlock 10 1019 2 4 := by decide +kernel
  exact ⟨b2603, b2606, b2607⟩

set_option maxHeartbeats 0 in
private theorem grp163 : passed 11 1019 := by
  have b2608 : edgeBlock 10 1019 3 0 := joinBlocks grp162.2.1 grp162.2.2
  have b2609 : edgeBlock 10 1019 3 8 := by decide +kernel
  have b2610 : edgeBlock 10 1019 4 0 := joinBlocks b2608 b2609
  have b2611 : edgeBlock 10 1019 4 16 := by decide +kernel
  have b2612 : edgeBlock 10 1019 5 0 := joinBlocks b2610 b2611
  have b2613 : edgeBlock 10 1019 5 32 := by decide +kernel
  have b2614 : edgeBlock 10 1019 6 0 := joinBlocks b2612 b2613
  have b2615 : edgeBlock 10 1019 6 64 := by decide +kernel
  have b2616 : edgeBlock 10 1019 7 0 := joinBlocks b2614 b2615
  have b2617 : edgeBlock 10 1019 7 128 := by decide +kernel
  have b2618 : edgeBlock 10 1019 8 0 := joinBlocks b2616 b2617
  have b2619 : edgeBlock 10 1019 8 256 := by decide +kernel
  have b2620 : edgeBlock 10 1019 9 0 := joinBlocks b2618 b2619
  have b2621 : edgeBlock 10 1019 9 512 := by decide +kernel
  have b2622 : edgeBlock 10 1019 10 0 := joinBlocks b2620 b2621
  have b2623 : passed 11 1019 := fromEdges (by decide +kernel) b2622
  exact b2623

set_option maxHeartbeats 0 in
private theorem grp164 : edgeBlock 11 179 7 0 ∧ edgeBlock 11 179 7 128 := by
  have b2624 : edgeBlock 11 179 0 0 := fromChild (p := 1019) (by decide +kernel) grp163
  have b2625 : edgeBlock 11 179 0 1 := by decide +kernel
  have b2626 : edgeBlock 11 179 1 0 := joinBlocks b2624 b2625
  have b2627 : edgeBlock 11 179 1 2 := by decide +kernel
  have b2628 : edgeBlock 11 179 2 0 := joinBlocks b2626 b2627
  have b2629 : edgeBlock 11 179 2 4 := by decide +kernel
  have b2630 : edgeBlock 11 179 3 0 := joinBlocks b2628 b2629
  have b2631 : edgeBlock 11 179 3 8 := by decide +kernel
  have b2632 : edgeBlock 11 179 4 0 := joinBlocks b2630 b2631
  have b2633 : edgeBlock 11 179 4 16 := by decide +kernel
  have b2634 : edgeBlock 11 179 5 0 := joinBlocks b2632 b2633
  have b2635 : edgeBlock 11 179 5 32 := by decide +kernel
  have b2636 : edgeBlock 11 179 6 0 := joinBlocks b2634 b2635
  have b2637 : edgeBlock 11 179 6 64 := by decide +kernel
  have b2638 : edgeBlock 11 179 7 0 := joinBlocks b2636 b2637
  have b2639 : edgeBlock 11 179 7 128 := by decide +kernel
  exact ⟨b2638, b2639⟩

set_option maxHeartbeats 0 in
private theorem grp165 : seedBlock 2 80 ∧ seedBlock 1 84 ∧ edgeBlock 11 191 5 0 ∧ edgeBlock 11 191 5 32 := by
  have b2640 : edgeBlock 11 179 8 0 := joinBlocks grp164.1 grp164.2
  have b2641 : edgeBlock 11 179 8 256 := by decide +kernel
  have b2642 : edgeBlock 11 179 9 0 := joinBlocks b2640 b2641
  have b2643 : edgeBlock 11 179 9 512 := by decide +kernel
  have b2644 : edgeBlock 11 179 10 0 := joinBlocks b2642 b2643
  have b2645 : passed 12 179 := fromEdges (by decide +kernel) b2644
  have b2646 : seedBlock 0 80 := seedFromChild b2645
  have b2647 : seedBlock 0 81 := by decide +kernel
  have b2648 : seedBlock 1 80 := joinBlocks b2646 b2647
  have b2649 : seedBlock 1 82 := by decide +kernel
  have b2650 : seedBlock 2 80 := joinBlocks b2648 b2649
  have b2651 : seedBlock 1 84 := by decide +kernel
  have b2652 : edgeBlock 11 191 4 0 := by decide +kernel
  have b2653 : edgeBlock 11 191 4 16 := by decide +kernel
  have b2654 : edgeBlock 11 191 5 0 := joinBlocks b2652 b2653
  have b2655 : edgeBlock 11 191 5 32 := by decide +kernel
  exact ⟨b2650, b2651, b2654, b2655⟩

set_option maxHeartbeats 0 in
private theorem grp166 : seedBlock 3 80 ∧ seedBlock 1 88 := by
  have b2656 : edgeBlock 11 191 6 0 := joinBlocks grp165.2.2.1 grp165.2.2.2
  have b2657 : edgeBlock 11 191 6 64 := by decide +kernel
  have b2658 : edgeBlock 11 191 7 0 := joinBlocks b2656 b2657
  have b2659 : edgeBlock 11 191 7 128 := by decide +kernel
  have b2660 : edgeBlock 11 191 8 0 := joinBlocks b2658 b2659
  have b2661 : edgeBlock 11 191 8 256 := by decide +kernel
  have b2662 : edgeBlock 11 191 9 0 := joinBlocks b2660 b2661
  have b2663 : edgeBlock 11 191 9 512 := by decide +kernel
  have b2664 : edgeBlock 11 191 10 0 := joinBlocks b2662 b2663
  have b2665 : passed 12 191 := fromEdges (by decide +kernel) b2664
  have b2666 : seedBlock 0 86 := seedFromChild b2665
  have b2667 : seedBlock 0 87 := by decide +kernel
  have b2668 : seedBlock 1 86 := joinBlocks b2666 b2667
  have b2669 : seedBlock 2 84 := joinBlocks grp165.2.1 b2668
  have b2670 : seedBlock 3 80 := joinBlocks grp165.1 b2669
  have b2671 : seedBlock 1 88 := by decide +kernel
  exact ⟨b2670, b2671⟩

set_option maxHeartbeats 0 in
private theorem grp167 : seedBlock 5 64 ∧ seedBlock 3 96 ∧ seedBlock 0 104 ∧ passed 12 229 := by
  have b2672 : seedBlock 1 90 := by decide +kernel
  have b2673 : seedBlock 2 88 := joinBlocks grp166.2 b2672
  have b2674 : seedBlock 2 92 := by decide +kernel
  have b2675 : seedBlock 3 88 := joinBlocks b2673 b2674
  have b2676 : seedBlock 4 80 := joinBlocks grp166.1 b2675
  have b2677 : seedBlock 5 64 := joinBlocks grp162.1 b2676
  have b2678 : seedBlock 2 96 := by decide +kernel
  have b2679 : seedBlock 2 100 := by decide +kernel
  have b2680 : seedBlock 3 96 := joinBlocks b2678 b2679
  have b2681 : seedBlock 0 104 := by decide +kernel
  have b2682 : edgeBlock 11 229 8 0 := by decide +kernel
  have b2683 : edgeBlock 11 229 8 256 := by decide +kernel
  have b2684 : edgeBlock 11 229 9 0 := joinBlocks b2682 b2683
  have b2685 : edgeBlock 11 229 9 512 := by decide +kernel
  have b2686 : edgeBlock 11 229 10 0 := joinBlocks b2684 b2685
  have b2687 : passed 12 229 := fromEdges (by decide +kernel) b2686
  exact ⟨b2677, b2680, b2681, b2687⟩

set_option maxHeartbeats 0 in
private theorem grp168 : seedBlock 1 104 ∧ seedBlock 0 106 ∧ edgeBlock 11 233 10 0 := by
  have b2688 : seedBlock 0 105 := seedFromChild grp167.2.2.2
  have b2689 : seedBlock 1 104 := joinBlocks grp167.2.2.1 b2688
  have b2690 : seedBlock 0 106 := by decide +kernel
  have b2691 : edgeBlock 11 233 4 0 := by decide +kernel
  have b2692 : edgeBlock 11 233 4 16 := by decide +kernel
  have b2693 : edgeBlock 11 233 5 0 := joinBlocks b2691 b2692
  have b2694 : edgeBlock 11 233 5 32 := by decide +kernel
  have b2695 : edgeBlock 11 233 6 0 := joinBlocks b2693 b2694
  have b2696 : edgeBlock 11 233 6 64 := by decide +kernel
  have b2697 : edgeBlock 11 233 7 0 := joinBlocks b2695 b2696
  have b2698 : edgeBlock 11 233 7 128 := by decide +kernel
  have b2699 : edgeBlock 11 233 8 0 := joinBlocks b2697 b2698
  have b2700 : edgeBlock 11 233 8 256 := by decide +kernel
  have b2701 : edgeBlock 11 233 9 0 := joinBlocks b2699 b2700
  have b2702 : edgeBlock 11 233 9 512 := by decide +kernel
  have b2703 : edgeBlock 11 233 10 0 := joinBlocks b2701 b2702
  exact ⟨b2689, b2690, b2703⟩

set_option maxHeartbeats 0 in
private theorem grp169 : seedBlock 4 96 ∧ seedBlock 4 112 := by
  have b2704 : passed 12 233 := fromEdges (by decide +kernel) grp168.2.2
  have b2705 : seedBlock 0 107 := seedFromChild b2704
  have b2706 : seedBlock 1 106 := joinBlocks grp168.2.1 b2705
  have b2707 : seedBlock 2 104 := joinBlocks grp168.1 b2706
  have b2708 : seedBlock 1 108 := by decide +kernel
  have b2709 : seedBlock 0 110 := by decide +kernel
  have b2710 : seedBlock 0 111 := by decide +kernel
  have b2711 : seedBlock 1 110 := joinBlocks b2709 b2710
  have b2712 : seedBlock 2 108 := joinBlocks b2708 b2711
  have b2713 : seedBlock 3 104 := joinBlocks b2707 b2712
  have b2714 : seedBlock 4 96 := joinBlocks grp167.2.1 b2713
  have b2715 : seedBlock 3 112 := by decide +kernel
  have b2716 : seedBlock 2 120 := by decide +kernel
  have b2717 : seedBlock 2 124 := by decide +kernel
  have b2718 : seedBlock 3 120 := joinBlocks b2716 b2717
  have b2719 : seedBlock 4 112 := joinBlocks b2715 b2718
  exact ⟨b2714, b2719⟩

set_option maxHeartbeats 0 in
private theorem grp170 : seedBlock 7 0 ∧ seedBlock 5 128 := by
  have b2720 : seedBlock 5 96 := joinBlocks grp169.1 grp169.2
  have b2721 : seedBlock 6 64 := joinBlocks grp167.1 b2720
  have b2722 : seedBlock 7 0 := joinBlocks grp151.1 b2721
  have b2723 : seedBlock 2 128 := by decide +kernel
  have b2724 : seedBlock 2 132 := by decide +kernel
  have b2725 : seedBlock 3 128 := joinBlocks b2723 b2724
  have b2726 : seedBlock 3 136 := by decide +kernel
  have b2727 : seedBlock 4 128 := joinBlocks b2725 b2726
  have b2728 : seedBlock 1 144 := by decide +kernel
  have b2729 : seedBlock 1 146 := by decide +kernel
  have b2730 : seedBlock 2 144 := joinBlocks b2728 b2729
  have b2731 : seedBlock 2 148 := by decide +kernel
  have b2732 : seedBlock 3 144 := joinBlocks b2730 b2731
  have b2733 : seedBlock 3 152 := by decide +kernel
  have b2734 : seedBlock 4 144 := joinBlocks b2732 b2733
  have b2735 : seedBlock 5 128 := joinBlocks b2727 b2734
  exact ⟨b2722, b2735⟩

set_option maxHeartbeats 0 in
private theorem grp171 : seedBlock 4 160 ∧ seedBlock 3 176 := by
  have b2736 : seedBlock 2 160 := by decide +kernel
  have b2737 : seedBlock 0 164 := by decide +kernel
  have b2738 : seedBlock 0 165 := by decide +kernel
  have b2739 : seedBlock 1 164 := joinBlocks b2737 b2738
  have b2740 : seedBlock 1 166 := by decide +kernel
  have b2741 : seedBlock 2 164 := joinBlocks b2739 b2740
  have b2742 : seedBlock 3 160 := joinBlocks b2736 b2741
  have b2743 : seedBlock 2 168 := by decide +kernel
  have b2744 : seedBlock 2 172 := by decide +kernel
  have b2745 : seedBlock 3 168 := joinBlocks b2743 b2744
  have b2746 : seedBlock 4 160 := joinBlocks b2742 b2745
  have b2747 : seedBlock 2 176 := by decide +kernel
  have b2748 : seedBlock 1 180 := by decide +kernel
  have b2749 : seedBlock 1 182 := by decide +kernel
  have b2750 : seedBlock 2 180 := joinBlocks b2748 b2749
  have b2751 : seedBlock 3 176 := joinBlocks b2747 b2750
  exact ⟨b2746, b2751⟩

set_option maxHeartbeats 0 in
private theorem grp172 : seedBlock 6 128 ∧ seedBlock 5 192 ∧ seedBlock 4 224 := by
  have b2752 : seedBlock 2 184 := by decide +kernel
  have b2753 : seedBlock 2 188 := by decide +kernel
  have b2754 : seedBlock 3 184 := joinBlocks b2752 b2753
  have b2755 : seedBlock 4 176 := joinBlocks grp171.2 b2754
  have b2756 : seedBlock 5 160 := joinBlocks grp171.1 b2755
  have b2757 : seedBlock 6 128 := joinBlocks grp170.2 b2756
  have b2758 : seedBlock 3 192 := by decide +kernel
  have b2759 : seedBlock 2 200 := by decide +kernel
  have b2760 : seedBlock 2 204 := by decide +kernel
  have b2761 : seedBlock 3 200 := joinBlocks b2759 b2760
  have b2762 : seedBlock 4 192 := joinBlocks b2758 b2761
  have b2763 : seedBlock 3 208 := by decide +kernel
  have b2764 : seedBlock 3 216 := by decide +kernel
  have b2765 : seedBlock 4 208 := joinBlocks b2763 b2764
  have b2766 : seedBlock 5 192 := joinBlocks b2762 b2765
  have b2767 : seedBlock 4 224 := by decide +kernel
  exact ⟨b2757, b2766, b2767⟩

set_option maxHeartbeats 0 in
private theorem grp173 : seedBlock 8 0 ∧ seedBlock 5 256 := by
  have b2768 : seedBlock 2 240 := by decide +kernel
  have b2769 : seedBlock 2 244 := by decide +kernel
  have b2770 : seedBlock 3 240 := joinBlocks b2768 b2769
  have b2771 : seedBlock 3 248 := by decide +kernel
  have b2772 : seedBlock 4 240 := joinBlocks b2770 b2771
  have b2773 : seedBlock 5 224 := joinBlocks grp172.2.2 b2772
  have b2774 : seedBlock 6 192 := joinBlocks grp172.2.1 b2773
  have b2775 : seedBlock 7 128 := joinBlocks grp172.1 b2774
  have b2776 : seedBlock 8 0 := joinBlocks grp170.1 b2775
  have b2777 : seedBlock 4 256 := by decide +kernel
  have b2778 : seedBlock 2 272 := by decide +kernel
  have b2779 : seedBlock 2 276 := by decide +kernel
  have b2780 : seedBlock 3 272 := joinBlocks b2778 b2779
  have b2781 : seedBlock 3 280 := by decide +kernel
  have b2782 : seedBlock 4 272 := joinBlocks b2780 b2781
  have b2783 : seedBlock 5 256 := joinBlocks b2777 b2782
  exact ⟨b2776, b2783⟩

set_option maxHeartbeats 0 in
private theorem grp174 : seedBlock 7 256 := by
  have b2784 : seedBlock 3 288 := by decide +kernel
  have b2785 : seedBlock 3 296 := by decide +kernel
  have b2786 : seedBlock 4 288 := joinBlocks b2784 b2785
  have b2787 : seedBlock 3 304 := by decide +kernel
  have b2788 : seedBlock 3 312 := by decide +kernel
  have b2789 : seedBlock 4 304 := joinBlocks b2787 b2788
  have b2790 : seedBlock 5 288 := joinBlocks b2786 b2789
  have b2791 : seedBlock 6 256 := joinBlocks grp173.2 b2790
  have b2792 : seedBlock 4 320 := by decide +kernel
  have b2793 : seedBlock 4 336 := by decide +kernel
  have b2794 : seedBlock 5 320 := joinBlocks b2792 b2793
  have b2795 : seedBlock 4 352 := by decide +kernel
  have b2796 : seedBlock 4 368 := by decide +kernel
  have b2797 : seedBlock 5 352 := joinBlocks b2795 b2796
  have b2798 : seedBlock 6 320 := joinBlocks b2794 b2797
  have b2799 : seedBlock 7 256 := joinBlocks b2791 b2798
  exact b2799

set_option maxHeartbeats 0 in
private theorem grp175 : seedBlock 9 0 ∧ seedBlock 6 512 := by
  have b2800 : seedBlock 4 384 := by decide +kernel
  have b2801 : seedBlock 4 400 := by decide +kernel
  have b2802 : seedBlock 5 384 := joinBlocks b2800 b2801
  have b2803 : seedBlock 5 416 := by decide +kernel
  have b2804 : seedBlock 6 384 := joinBlocks b2802 b2803
  have b2805 : seedBlock 5 448 := by decide +kernel
  have b2806 : seedBlock 4 480 := by decide +kernel
  have b2807 : seedBlock 4 496 := by decide +kernel
  have b2808 : seedBlock 5 480 := joinBlocks b2806 b2807
  have b2809 : seedBlock 6 448 := joinBlocks b2805 b2808
  have b2810 : seedBlock 7 384 := joinBlocks b2804 b2809
  have b2811 : seedBlock 8 256 := joinBlocks grp174 b2810
  have b2812 : seedBlock 9 0 := joinBlocks grp173.1 b2811
  have b2813 : seedBlock 5 512 := by decide +kernel
  have b2814 : seedBlock 5 544 := by decide +kernel
  have b2815 : seedBlock 6 512 := joinBlocks b2813 b2814
  exact ⟨b2812, b2815⟩

set_option maxHeartbeats 0 in
private theorem grp176 : seedBlock 8 512 ∧ seedBlock 6 768 ∧ seedBlock 6 832 := by
  have b2816 : seedBlock 5 576 := by decide +kernel
  have b2817 : seedBlock 5 608 := by decide +kernel
  have b2818 : seedBlock 6 576 := joinBlocks b2816 b2817
  have b2819 : seedBlock 7 512 := joinBlocks grp175.2 b2818
  have b2820 : seedBlock 5 640 := by decide +kernel
  have b2821 : seedBlock 5 672 := by decide +kernel
  have b2822 : seedBlock 6 640 := joinBlocks b2820 b2821
  have b2823 : seedBlock 5 704 := by decide +kernel
  have b2824 : seedBlock 5 736 := by decide +kernel
  have b2825 : seedBlock 6 704 := joinBlocks b2823 b2824
  have b2826 : seedBlock 7 640 := joinBlocks b2822 b2825
  have b2827 : seedBlock 8 512 := joinBlocks b2819 b2826
  have b2828 : seedBlock 5 768 := by decide +kernel
  have b2829 : seedBlock 5 800 := by decide +kernel
  have b2830 : seedBlock 6 768 := joinBlocks b2828 b2829
  have b2831 : seedBlock 6 832 := by decide +kernel
  exact ⟨b2827, b2830, b2831⟩

set_option maxHeartbeats 0 in
private theorem grp177 : seedBlock 10 0 ∧ seedBlock 8 1024 ∧ seedBlock 7 1280 ∧ seedBlock 7 1408 := by
  have b2832 : seedBlock 7 768 := joinBlocks grp176.2.1 grp176.2.2
  have b2833 : seedBlock 6 896 := by decide +kernel
  have b2834 : seedBlock 6 960 := by decide +kernel
  have b2835 : seedBlock 7 896 := joinBlocks b2833 b2834
  have b2836 : seedBlock 8 768 := joinBlocks b2832 b2835
  have b2837 : seedBlock 9 512 := joinBlocks grp176.1 b2836
  have b2838 : seedBlock 10 0 := joinBlocks grp175.1 b2837
  have b2839 : seedBlock 6 1024 := by decide +kernel
  have b2840 : seedBlock 6 1088 := by decide +kernel
  have b2841 : seedBlock 7 1024 := joinBlocks b2839 b2840
  have b2842 : seedBlock 7 1152 := by decide +kernel
  have b2843 : seedBlock 8 1024 := joinBlocks b2841 b2842
  have b2844 : seedBlock 6 1280 := by decide +kernel
  have b2845 : seedBlock 6 1344 := by decide +kernel
  have b2846 : seedBlock 7 1280 := joinBlocks b2844 b2845
  have b2847 : seedBlock 7 1408 := by decide +kernel
  exact ⟨b2838, b2843, b2846, b2847⟩

set_option maxHeartbeats 0 in
private theorem grp178 : seedBlock 11 0 ∧ seedBlock 10 2048 := by
  have b2848 : seedBlock 8 1280 := joinBlocks grp177.2.2.1 grp177.2.2.2
  have b2849 : seedBlock 9 1024 := joinBlocks grp177.2.1 b2848
  have b2850 : seedBlock 7 1536 := by decide +kernel
  have b2851 : seedBlock 7 1664 := by decide +kernel
  have b2852 : seedBlock 8 1536 := joinBlocks b2850 b2851
  have b2853 : seedBlock 8 1792 := by decide +kernel
  have b2854 : seedBlock 9 1536 := joinBlocks b2852 b2853
  have b2855 : seedBlock 10 1024 := joinBlocks b2849 b2854
  have b2856 : seedBlock 11 0 := joinBlocks grp177.1 b2855
  have b2857 : seedBlock 8 2048 := by decide +kernel
  have b2858 : seedBlock 8 2304 := by decide +kernel
  have b2859 : seedBlock 9 2048 := joinBlocks b2857 b2858
  have b2860 : seedBlock 8 2560 := by decide +kernel
  have b2861 : seedBlock 8 2816 := by decide +kernel
  have b2862 : seedBlock 9 2560 := joinBlocks b2860 b2861
  have b2863 : seedBlock 10 2048 := joinBlocks b2859 b2862
  exact ⟨b2856, b2863⟩

set_option maxHeartbeats 0 in
private theorem grp179 : seedBlock 13 0 ∧ seedBlock 11 8192 := by
  have b2864 : seedBlock 9 3072 := by decide +kernel
  have b2865 : seedBlock 9 3584 := by decide +kernel
  have b2866 : seedBlock 10 3072 := joinBlocks b2864 b2865
  have b2867 : seedBlock 11 2048 := joinBlocks grp178.2 b2866
  have b2868 : seedBlock 12 0 := joinBlocks grp178.1 b2867
  have b2869 : seedBlock 9 4096 := by decide +kernel
  have b2870 : seedBlock 9 4608 := by decide +kernel
  have b2871 : seedBlock 10 4096 := joinBlocks b2869 b2870
  have b2872 : seedBlock 10 5120 := by decide +kernel
  have b2873 : seedBlock 11 4096 := joinBlocks b2871 b2872
  have b2874 : seedBlock 10 6144 := by decide +kernel
  have b2875 : seedBlock 10 7168 := by decide +kernel
  have b2876 : seedBlock 11 6144 := joinBlocks b2874 b2875
  have b2877 : seedBlock 12 4096 := joinBlocks b2873 b2876
  have b2878 : seedBlock 13 0 := joinBlocks b2868 b2877
  have b2879 : seedBlock 11 8192 := by decide +kernel
  exact ⟨b2878, b2879⟩

set_option maxHeartbeats 0 in
private theorem grp180 : seedBlock 14 0 ∧ seedBlock 14 16384 := by
  have b2880 : seedBlock 11 10240 := by decide +kernel
  have b2881 : seedBlock 12 8192 := joinBlocks grp179.2 b2880
  have b2882 : seedBlock 11 12288 := by decide +kernel
  have b2883 : seedBlock 11 14336 := by decide +kernel
  have b2884 : seedBlock 12 12288 := joinBlocks b2882 b2883
  have b2885 : seedBlock 13 8192 := joinBlocks b2881 b2884
  have b2886 : seedBlock 14 0 := joinBlocks grp179.1 b2885
  have b2887 : seedBlock 11 16384 := by decide +kernel
  have b2888 : seedBlock 11 18432 := by decide +kernel
  have b2889 : seedBlock 12 16384 := joinBlocks b2887 b2888
  have b2890 : seedBlock 12 20480 := by decide +kernel
  have b2891 : seedBlock 13 16384 := joinBlocks b2889 b2890
  have b2892 : seedBlock 12 24576 := by decide +kernel
  have b2893 : seedBlock 12 28672 := by decide +kernel
  have b2894 : seedBlock 13 24576 := joinBlocks b2892 b2893
  have b2895 : seedBlock 14 16384 := joinBlocks b2891 b2894
  exact ⟨b2886, b2895⟩

set_option maxHeartbeats 0 in
private theorem grp181 : seedBlock 15 0 := by
  have b2896 : seedBlock 15 0 := joinBlocks grp180.1 grp180.2
  exact b2896

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 12) : passed 12 q :=
  seed_of_blocks grp181 q hp ho lo hi

end A235146Index13

namespace A235146Index13
open A235146Bridge A235146Chain OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 875550578491) : A235145 k ≤ 12 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 875550578490
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse leaf
    (fun n h => A235146WideReverse.reverse_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 40 ≤ 40))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index13Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 13} 875550578491 := by
  refine ⟨A235146RecordOrbits.N875550578491.preperiod, ?_⟩
  intro k hk
  change A235145 k = 13 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega

end A235146Index13
