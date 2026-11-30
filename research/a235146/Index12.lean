import OMAStatements.S_oeis_a235146

/-! The least initial value of preperiod twelve in OEIS A235145 is 114971972953.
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

namespace N114971972953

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

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p85667 : Nat.Prime 85667 :=
  lucas 85667 5 [2, 7, 29, 211] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p29 (primeCons p211 primeNil))))

private theorem p20560081 : Nat.Prime 20560081 :=
  lucas 20560081 7 [2, 2, 2, 2, 3, 5, 85667] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p85667 primeNil)))))))

private theorem p114971972953 : Nat.Prime 114971972953 :=
  lucas 114971972953 5 [2, 2, 2, 3, 233, 20560081] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p233 (primeCons p20560081 primeNil))))))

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

private theorem mapped114971972953 : A235027 114971972953 = 83031975019 := by
  rw [A235146Bridge.map_prime p114971972953, if_neg (by decide)]
  decide

private theorem step0 : A235027 114971972953 = 83031975019 := by
  exact mapped114971972953

private theorem step1 : A235027 83031975019 = 89685562715 := by
  change A235027 (7*11861710717) = _
  simp only [A235146Bridge.map_mul, mapped7, mapped11861710717]

private theorem step2 : A235027 89685562715 = 88492948075 := by
  change A235027 (5*7*2562444649) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped2562444649]

private theorem step3 : A235027 88492948075 = 58949298625 := by
  change A235027 (5*5*7*505673989) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped505673989]

private theorem step4 : A235027 58949298625 = 88768064875 := by
  change A235027 (5*5*5*7*67370627) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped67370627]

private theorem step5 : A235027 88768064875 = 69916501375 := by
  change A235027 (5*5*5*7*17*5967601) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped17, mapped5967601]

private theorem step6 : A235027 69916501375 = 91903744625 := by
  change A235027 (5*5*5*7*7*17*671467) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped17, mapped671467]

private theorem step7 : A235027 91903744625 = 170915460625 := by
  change A235027 (5*5*5*7*7*11*17*80239) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped17, mapped80239]

private theorem step8 : A235027 170915460625 = 121152040625 := by
  change A235027 (5*5*5*5*7*7*13*17*25253) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped17, mapped25253]

private theorem step9 : A235027 121152040625 = 243686340625 := by
  change A235027 (5*5*5*5*5*7*7*11*17*4231) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped17, mapped4231]

private theorem step10 : A235027 243686340625 = 318557421875 := by
  change A235027 (5*5*5*5*5*7*7*13*17*19*379) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped13, mapped17, mapped19, mapped379]

private theorem step11 : A235027 318557421875 = 325716015625 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*11*17*89) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped17, mapped89]

private theorem step12 : A235027 325716015625 = 325716015625 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*7*11*13*17) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13, mapped17]

private theorem step13 : A235027 325716015625 = 325716015625 := by
  change A235027 (5*5*5*5*5*5*5*5*7*7*7*11*13*17) = _
  simp only [A235146Bridge.map_mul, mapped5, mapped7, mapped11, mapped13, mapped17]

theorem preperiod : A235145 114971972953 = 12 := by
  have h0 : A235027^[0] 114971972953 = 114971972953 := rfl
  have h1 : A235027^[1] 114971972953 = 83031975019 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', h0, step0]
  have h2 : A235027^[2] 114971972953 = 89685562715 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', h1, step1]
  have h3 : A235027^[3] 114971972953 = 88492948075 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', h2, step2]
  have h4 : A235027^[4] 114971972953 = 58949298625 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', h3, step3]
  have h5 : A235027^[5] 114971972953 = 88768064875 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', h4, step4]
  have h6 : A235027^[6] 114971972953 = 69916501375 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', h5, step5]
  have h7 : A235027^[7] 114971972953 = 91903744625 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', h6, step6]
  have h8 : A235027^[8] 114971972953 = 170915460625 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', h7, step7]
  have h9 : A235027^[9] 114971972953 = 121152040625 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', h8, step8]
  have h10 : A235027^[10] 114971972953 = 243686340625 := by
    rw [show 10 = 9+1 by rfl, iterate_succ_apply', h9, step9]
  have h11 : A235027^[11] 114971972953 = 318557421875 := by
    rw [show 11 = 10+1 by rfl, iterate_succ_apply', h10, step10]
  have h12 : A235027^[12] 114971972953 = 325716015625 := by
    rw [show 12 = 11+1 by rfl, iterate_succ_apply', h11, step11]
  have h13 : A235027^[13] 114971972953 = 325716015625 := by
    rw [show 13 = 12+1 by rfl, iterate_succ_apply', h12, step12]
  have h14 : A235027^[14] 114971972953 = 325716015625 := by
    rw [show 14 = 13+1 by rfl, iterate_succ_apply', h13, step13]
  apply A235146Orbit.exact_preperiod (d := 11)
  · exact h14.trans h12.symm
  · change A235027^[13] 114971972953 ≠ A235027^[11] 114971972953
    rw [h13, h11]
    decide

theorem transformed : A056539 114971972953 = 83031975019 := by decide

end N114971972953

end A235146RecordOrbits

namespace A235146Index12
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

/-- After removing r nonlinear prime-factor steps from a 37-bit input,
the next composite reversal has at most 37-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 114971972952 else (2^(39-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(37-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Index12

namespace A235146Index12
open A235146WideReverse

def candidates : List ℕ := [
  13981070357, 23651784031, 24602037893, 25906382171, 26742478447,
  29829037261, 34450888357, 36349581127, 37817712781, 39572551063,
  40269441497, 42125159093, 43925571007, 44818396979, 48258771167,
  48918041677, 49090754567, 50021738479, 56473465963, 60143305939,
  62105301877, 63428488267, 63780028189, 64884541951, 67194311581,
  68776712611, 69096953879, 69472598323, 69547904599, 69579818423,
  69684578407, 69860225623, 71374521451, 71902981853, 72052876219,
  72150641119, 72197624423, 73249878799, 73807122637, 73809670091,
  73856699933, 74031163477, 74287072637, 74846438963, 74874747809,
  74929712849, 75300326131, 75840739573, 76822617467, 77193081971,
  78399431491, 79751155553, 79754631311, 80613340501, 80855255471,
  80938438657, 81939191911, 82019056747, 83571090553, 84985056953,
  85065252071, 85466406281, 85614526163, 85751878819, 86189402699,
  87607758631, 88668681443, 88772975063, 89448079493, 90802984859,
  92301085007, 92676148597, 93188570317, 93680695853, 94543264787,
  94903422683, 95776629961, 95947949173, 97208699591, 97338690061,
  97805712217, 98839001549, 99138996949, 99905610017, 100047338653,
  100065118081, 100090688899, 100682841869, 100936008631, 101472102323,
  102601878781, 102767341909, 102883225283, 103193511101, 104807049647,
  104808491393, 104851793003, 105733793639, 106751059643, 107599148999,
  107673906917, 107679088021, 107871365669, 107911114579, 108026090093,
  108741418769, 109587912493, 110344534277, 111743185709, 112753727897,
  113106142729, 113842909343, 114001505621, 114772719967]

def leaf (p : ℕ) : Bool := candidates.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 11 || !possible p || scan A235146WideReverse.reverse leaf 11 p

end A235146Index12

namespace A235146Index12
open A235146Enumeration (allBlock of_allBlock)
open A235146WideReverse

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(37-2*r)-1)/q - 3)/2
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

theorem seedFromChild {i : ℕ} (child : passed 11 (2*i+19)) : seedBlock 0 i := by
  change scan reverse leaf 11 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(37-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 14 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 11) : passed 11 q := by
  have small : q ≤ 26214 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 14) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Index12

namespace A235146Index12
open A235146Enumeration (of_allBefore)

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 11) :
    cap r < 2^(37-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 11) :
    cap (r+1) = (2^(37-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^37, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 11 →
      scan rev leaf 11 q = true)
    {p : ℕ} (chain : UpChain 11 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 11) (hpbound : p ≤ cap (11-d)) :
      scan rev leaf (11-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 11-(d+1)
      have hrlt : r < 11 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(37-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(37-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 11-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(37-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(37-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Index12

/-!
The terminal reverse-search frontier contains 114 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 11`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Index12Leaves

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

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p431 : Nat.Prime 431 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p449 : Nat.Prime 449 := by norm_num

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p487 : Nat.Prime 487 := by norm_num

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p619 : Nat.Prime 619 := by norm_num

private theorem p661 : Nat.Prime 661 := by norm_num

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p691 : Nat.Prime 691 := by norm_num

private theorem p821 : Nat.Prime 821 := by norm_num

private theorem p829 : Nat.Prime 829 := by norm_num

private theorem p857 : Nat.Prime 857 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1097 : Nat.Prime 1097 := by norm_num

private theorem p1109 : Nat.Prime 1109 := by norm_num

private theorem p1117 : Nat.Prime 1117 := by norm_num

private theorem p1181 : Nat.Prime 1181 := by norm_num

private theorem p1193 : Nat.Prime 1193 := by norm_num

private theorem p1217 : Nat.Prime 1217 := by norm_num

private theorem p1279 : Nat.Prime 1279 := by norm_num

private theorem p1301 : Nat.Prime 1301 := by norm_num

private theorem p1321 : Nat.Prime 1321 := by norm_num

private theorem p1361 : Nat.Prime 1361 := by norm_num

private theorem p1381 : Nat.Prime 1381 := by norm_num

private theorem p1481 : Nat.Prime 1481 := by norm_num

private theorem p1489 : Nat.Prime 1489 := by norm_num

private theorem p1531 : Nat.Prime 1531 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1619 : Nat.Prime 1619 := by norm_num

private theorem p1789 : Nat.Prime 1789 := by norm_num

private theorem p1867 : Nat.Prime 1867 := by norm_num

private theorem p1873 : Nat.Prime 1873 := by norm_num

private theorem p1879 : Nat.Prime 1879 := by norm_num

private theorem p1987 : Nat.Prime 1987 := by norm_num

private theorem p2131 : Nat.Prime 2131 := by norm_num

private theorem p2179 : Nat.Prime 2179 := by norm_num

private theorem p2203 : Nat.Prime 2203 := by norm_num

private theorem p2347 : Nat.Prime 2347 := by norm_num

private theorem p2383 : Nat.Prime 2383 := by norm_num

private theorem p2551 : Nat.Prime 2551 := by norm_num

private theorem p2647 : Nat.Prime 2647 := by norm_num

private theorem p2657 : Nat.Prime 2657 := by norm_num

private theorem p2791 : Nat.Prime 2791 := by norm_num

private theorem p2843 : Nat.Prime 2843 := by norm_num

private theorem p3089 : Nat.Prime 3089 := by norm_num

private theorem p3187 : Nat.Prime 3187 := by norm_num

private theorem p3259 : Nat.Prime 3259 := by norm_num

private theorem p3299 : Nat.Prime 3299 := by norm_num

private theorem p3469 : Nat.Prime 3469 := by norm_num

private theorem p3539 : Nat.Prime 3539 := by norm_num

private theorem p3701 : Nat.Prime 3701 := by norm_num

private theorem p3833 : Nat.Prime 3833 := by norm_num

private theorem p3881 : Nat.Prime 3881 := by norm_num

private theorem p4027 : Nat.Prime 4027 := by norm_num

private theorem p4073 : Nat.Prime 4073 := by norm_num

private theorem p4139 : Nat.Prime 4139 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4217 : Nat.Prime 4217 := by norm_num

private theorem p4457 : Nat.Prime 4457 := by norm_num

private theorem p4481 : Nat.Prime 4481 := by norm_num

private theorem p4817 : Nat.Prime 4817 := by norm_num

private theorem p5381 : Nat.Prime 5381 := by norm_num

private theorem p5417 : Nat.Prime 5417 := by norm_num

private theorem p5443 : Nat.Prime 5443 := by norm_num

private theorem p5479 : Nat.Prime 5479 := by norm_num

private theorem p5741 : Nat.Prime 5741 := by norm_num

private theorem p5783 : Nat.Prime 5783 := by norm_num

private theorem p5807 : Nat.Prime 5807 := by norm_num

private theorem p6011 : Nat.Prime 6011 := by norm_num

private theorem p6133 : Nat.Prime 6133 := by norm_num

private theorem p6229 : Nat.Prime 6229 := by norm_num

private theorem p6871 : Nat.Prime 6871 := by norm_num

private theorem p6959 : Nat.Prime 6959 := by norm_num

private theorem p6967 : Nat.Prime 6967 := by norm_num

private theorem p7127 : Nat.Prime 7127 := by norm_num

private theorem p7547 : Nat.Prime 7547 := by norm_num

private theorem p7853 : Nat.Prime 7853 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p8287 : Nat.Prime 8287 := by norm_num

private theorem p8863 : Nat.Prime 8863 := by norm_num

private theorem p9511 : Nat.Prime 9511 := by norm_num

private theorem p9587 : Nat.Prime 9587 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p10151 : Nat.Prime 10151 :=
  lucas 10151 7 [2, 5, 5, 7, 29] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p29 primeNil)))))

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p863 : Nat.Prime 863 := by norm_num

private theorem p10357 : Nat.Prime 10357 :=
  lucas 10357 2 [2, 2, 3, 863] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p863 primeNil))))

private theorem p11779 : Nat.Prime 11779 :=
  lucas 11779 2 [2, 3, 13, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p151 primeNil))))

private theorem p5903 : Nat.Prime 5903 := by norm_num

private theorem p11807 : Nat.Prime 11807 :=
  lucas 11807 5 [2, 5903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5903 primeNil))

private theorem p14633 : Nat.Prime 14633 :=
  lucas 14633 3 [2, 2, 2, 31, 59] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p31 (primeCons p59 primeNil)))))

private theorem p7349 : Nat.Prime 7349 := by norm_num

private theorem p14699 : Nat.Prime 14699 :=
  lucas 14699 2 [2, 7349] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7349 primeNil))

private theorem p613 : Nat.Prime 613 := by norm_num

private theorem p14713 : Nat.Prime 14713 :=
  lucas 14713 5 [2, 2, 2, 3, 613] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p613 primeNil)))))

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p14843 : Nat.Prime 14843 :=
  lucas 14843 2 [2, 41, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p41 (primeCons p181 primeNil)))

private theorem p15901 : Nat.Prime 15901 :=
  lucas 15901 10 [2, 2, 3, 5, 5, 53] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p53 primeNil))))))

private theorem p16001 : Nat.Prime 16001 :=
  lucas 16001 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 primeNil))))))))))

private theorem p1693 : Nat.Prime 1693 := by norm_num

private theorem p16931 : Nat.Prime 16931 :=
  lucas 16931 2 [2, 5, 1693] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1693 primeNil)))

private theorem p2903 : Nat.Prime 2903 := by norm_num

private theorem p17419 : Nat.Prime 17419 :=
  lucas 17419 3 [2, 3, 2903] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2903 primeNil)))

private theorem p17431 : Nat.Prime 17431 :=
  lucas 17431 3 [2, 3, 5, 7, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p83 primeNil)))))

private theorem p17909 : Nat.Prime 17909 :=
  lucas 17909 2 [2, 2, 11, 11, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p11 (primeCons p37 primeNil)))))

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 :=
  lucas 17989 2 [2, 2, 3, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1499 primeNil))))

private theorem p18251 : Nat.Prime 18251 :=
  lucas 18251 2 [2, 5, 5, 5, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p73 primeNil)))))

private theorem p21493 : Nat.Prime 21493 :=
  lucas 21493 2 [2, 2, 3, 3, 3, 199] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p199 primeNil))))))

private theorem p21757 : Nat.Prime 21757 :=
  lucas 21757 5 [2, 2, 3, 7, 7, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p37 primeNil))))))

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p22481 : Nat.Prime 22481 :=
  lucas 22481 3 [2, 2, 2, 2, 5, 281] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p281 primeNil))))))

private theorem p22501 : Nat.Prime 22501 :=
  lucas 22501 2 [2, 2, 3, 3, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p5 (primeCons p5 primeNil))))))))

private theorem p22777 : Nat.Prime 22777 :=
  lucas 22777 7 [2, 2, 2, 3, 13, 73] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p73 primeNil))))))

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p23899 : Nat.Prime 23899 :=
  lucas 23899 2 [2, 3, 7, 569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p569 primeNil))))

private theorem p2039 : Nat.Prime 2039 := by norm_num

private theorem p24469 : Nat.Prime 24469 :=
  lucas 24469 14 [2, 2, 3, 2039] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p2039 primeNil))))

private theorem p6131 : Nat.Prime 6131 := by norm_num

private theorem p12263 : Nat.Prime 12263 :=
  lucas 12263 5 [2, 6131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p6131 primeNil))

private theorem p24527 : Nat.Prime 24527 :=
  lucas 24527 5 [2, 12263] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p12263 primeNil))

private theorem p25121 : Nat.Prime 25121 :=
  lucas 25121 3 [2, 2, 2, 2, 2, 5, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p157 primeNil)))))))

private theorem p26641 : Nat.Prime 26641 :=
  lucas 26641 7 [2, 2, 2, 2, 3, 3, 5, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p37 primeNil))))))))

private theorem p26993 : Nat.Prime 26993 :=
  lucas 26993 3 [2, 2, 2, 2, 7, 241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p241 primeNil))))))

private theorem p1747 : Nat.Prime 1747 := by norm_num

private theorem p27953 : Nat.Prime 27953 :=
  lucas 27953 3 [2, 2, 2, 2, 1747] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1747 primeNil)))))

private theorem p2333 : Nat.Prime 2333 := by norm_num

private theorem p27997 : Nat.Prime 27997 :=
  lucas 27997 5 [2, 2, 3, 2333] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p2333 primeNil))))

private theorem p34781 : Nat.Prime 34781 :=
  lucas 34781 2 [2, 2, 5, 37, 47] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p37 (primeCons p47 primeNil)))))

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p36697 : Nat.Prime 36697 :=
  lucas 36697 5 [2, 2, 2, 3, 11, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p139 primeNil))))))

private theorem p42937 : Nat.Prime 42937 :=
  lucas 42937 5 [2, 2, 2, 3, 1789] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p1789 primeNil)))))

private theorem p7901 : Nat.Prime 7901 := by norm_num

private theorem p47407 : Nat.Prime 47407 :=
  lucas 47407 3 [2, 3, 7901] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7901 primeNil)))

private theorem p47653 : Nat.Prime 47653 :=
  lucas 47653 13 [2, 2, 3, 11, 19, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p19 (primeCons p19 primeNil))))))

private theorem p1847 : Nat.Prime 1847 := by norm_num

private theorem p48023 : Nat.Prime 48023 :=
  lucas 48023 5 [2, 13, 1847] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p13 (primeCons p1847 primeNil)))

private theorem p2099 : Nat.Prime 2099 := by norm_num

private theorem p50377 : Nat.Prime 50377 :=
  lucas 50377 5 [2, 2, 2, 3, 2099] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p2099 primeNil)))))

private theorem p50839 : Nat.Prime 50839 :=
  lucas 50839 3 [2, 3, 37, 229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p37 (primeCons p229 primeNil))))

private theorem p29873 : Nat.Prime 29873 :=
  lucas 29873 3 [2, 2, 2, 2, 1867] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1867 primeNil)))))

private theorem p59747 : Nat.Prime 59747 :=
  lucas 59747 2 [2, 29873] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p29873 primeNil))

private theorem p367 : Nat.Prime 367 := by norm_num

private theorem p74869 : Nat.Prime 74869 :=
  lucas 74869 2 [2, 2, 3, 17, 367] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p367 primeNil)))))

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p79349 : Nat.Prime 79349 :=
  lucas 79349 2 [2, 2, 83, 239] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p83 (primeCons p239 primeNil))))

private theorem p40193 : Nat.Prime 40193 :=
  lucas 40193 3 [2, 2, 2, 2, 2, 2, 2, 2, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p157 primeNil)))))))))

private theorem p80387 : Nat.Prime 80387 :=
  lucas 80387 2 [2, 40193] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p40193 primeNil))

private theorem p20749 : Nat.Prime 20749 :=
  lucas 20749 2 [2, 2, 3, 7, 13, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p13 (primeCons p19 primeNil))))))

private theorem p82997 : Nat.Prime 82997 :=
  lucas 82997 2 [2, 2, 20749] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p20749 primeNil)))

private theorem p1087 : Nat.Prime 1087 := by norm_num

private theorem p91309 : Nat.Prime 91309 :=
  lucas 91309 10 [2, 2, 3, 7, 1087] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p1087 primeNil)))))

private theorem p92413 : Nat.Prime 92413 :=
  lucas 92413 2 [2, 2, 3, 3, 17, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p17 (primeCons p151 primeNil))))))

private theorem p911 : Nat.Prime 911 := by norm_num

private theorem p98389 : Nat.Prime 98389 :=
  lucas 98389 2 [2, 2, 3, 3, 3, 911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p911 primeNil))))))

private theorem p13693 : Nat.Prime 13693 :=
  lucas 13693 6 [2, 2, 3, 7, 163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p163 primeNil)))))

private theorem p54773 : Nat.Prime 54773 :=
  lucas 54773 2 [2, 2, 13693] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13693 primeNil)))

private theorem p109547 : Nat.Prime 109547 :=
  lucas 109547 2 [2, 54773] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p54773 primeNil))

private theorem p8219 : Nat.Prime 8219 := by norm_num

private theorem p115067 : Nat.Prime 115067 :=
  lucas 115067 2 [2, 7, 8219] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p8219 primeNil)))

private theorem p5851 : Nat.Prime 5851 := by norm_num

private theorem p58511 : Nat.Prime 58511 :=
  lucas 58511 13 [2, 5, 5851] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5851 primeNil)))

private theorem p117023 : Nat.Prime 117023 :=
  lucas 117023 5 [2, 58511] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p58511 primeNil))

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p127271 : Nat.Prime 127271 :=
  lucas 127271 7 [2, 5, 11, 13, 89] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p11 (primeCons p13 (primeCons p89 primeNil)))))

private theorem p3449 : Nat.Prime 3449 := by norm_num

private theorem p131063 : Nat.Prime 131063 :=
  lucas 131063 5 [2, 19, 3449] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p3449 primeNil)))

private theorem p4969 : Nat.Prime 4969 := by norm_num

private theorem p139133 : Nat.Prime 139133 :=
  lucas 139133 2 [2, 2, 7, 4969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p4969 primeNil))))

private theorem p18911 : Nat.Prime 18911 :=
  lucas 18911 14 [2, 5, 31, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p61 primeNil))))

private theorem p151289 : Nat.Prime 151289 :=
  lucas 151289 3 [2, 2, 2, 18911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p18911 primeNil))))

private theorem p154823 : Nat.Prime 154823 :=
  lucas 154823 5 [2, 199, 389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p199 (primeCons p389 primeNil)))

private theorem p2371 : Nat.Prime 2371 := by norm_num

private theorem p156487 : Nat.Prime 156487 :=
  lucas 156487 3 [2, 3, 11, 2371] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p2371 primeNil))))

private theorem p161047 : Nat.Prime 161047 :=
  lucas 161047 5 [2, 3, 3, 23, 389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p389 primeNil)))))

private theorem p165551 : Nat.Prime 165551 :=
  lucas 165551 7 [2, 5, 5, 7, 11, 43] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p7 (primeCons p11 (primeCons p43 primeNil))))))

private theorem p172433 : Nat.Prime 172433 :=
  lucas 172433 3 [2, 2, 2, 2, 13, 829] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p829 primeNil))))))

private theorem p4967 : Nat.Prime 4967 := by norm_num

private theorem p178813 : Nat.Prime 178813 :=
  lucas 178813 2 [2, 2, 3, 3, 4967] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p4967 primeNil)))))

private theorem p3229 : Nat.Prime 3229 := by norm_num

private theorem p193741 : Nat.Prime 193741 :=
  lucas 193741 2 [2, 2, 3, 5, 3229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p3229 primeNil)))))

private theorem p48733 : Nat.Prime 48733 :=
  lucas 48733 2 [2, 2, 3, 31, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p131 primeNil)))))

private theorem p194933 : Nat.Prime 194933 :=
  lucas 194933 2 [2, 2, 48733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p48733 primeNil)))

private theorem p196177 : Nat.Prime 196177 :=
  lucas 196177 13 [2, 2, 2, 2, 3, 61, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p61 (primeCons p67 primeNil)))))))

private theorem p5387 : Nat.Prime 5387 := by norm_num

private theorem p204707 : Nat.Prime 204707 :=
  lucas 204707 2 [2, 19, 5387] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p5387 primeNil)))

private theorem p213943 : Nat.Prime 213943 :=
  lucas 213943 5 [2, 3, 181, 197] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p181 (primeCons p197 primeNil))))

private theorem p3347 : Nat.Prime 3347 := by norm_num

private theorem p220903 : Nat.Prime 220903 :=
  lucas 220903 3 [2, 3, 11, 3347] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p3347 primeNil))))

private theorem p222361 : Nat.Prime 222361 :=
  lucas 222361 23 [2, 2, 2, 3, 5, 17, 109] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p17 (primeCons p109 primeNil)))))))

private theorem p229739 : Nat.Prime 229739 :=
  lucas 229739 2 [2, 17, 29, 233] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p29 (primeCons p233 primeNil))))

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p29027 : Nat.Prime 29027 :=
  lucas 29027 2 [2, 23, 631] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p23 (primeCons p631 primeNil)))

private theorem p232217 : Nat.Prime 232217 :=
  lucas 232217 3 [2, 2, 2, 29027] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p29027 primeNil))))

private theorem p232681 : Nat.Prime 232681 :=
  lucas 232681 13 [2, 2, 2, 3, 5, 7, 277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p277 primeNil)))))))

private theorem p19739 : Nat.Prime 19739 :=
  lucas 19739 2 [2, 71, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p71 (primeCons p139 primeNil)))

private theorem p276347 : Nat.Prime 276347 :=
  lucas 276347 5 [2, 7, 19739] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p19739 primeNil)))

private theorem p293863 : Nat.Prime 293863 :=
  lucas 293863 3 [2, 3, 17, 43, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p43 (primeCons p67 primeNil)))))

private theorem p337021 : Nat.Prime 337021 :=
  lucas 337021 10 [2, 2, 3, 5, 41, 137] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p41 (primeCons p137 primeNil))))))

private theorem p8971 : Nat.Prime 8971 := by norm_num

private theorem p412667 : Nat.Prime 412667 :=
  lucas 412667 2 [2, 23, 8971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p23 (primeCons p8971 primeNil)))

private theorem p12577 : Nat.Prime 12577 :=
  lucas 12577 10 [2, 2, 2, 2, 2, 3, 131] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p131 primeNil)))))))

private theorem p427619 : Nat.Prime 427619 :=
  lucas 427619 2 [2, 17, 12577] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p12577 primeNil)))

private theorem p1163 : Nat.Prime 1163 := by norm_num

private theorem p434963 : Nat.Prime 434963 :=
  lucas 434963 2 [2, 11, 17, 1163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p17 (primeCons p1163 primeNil))))

private theorem p3643 : Nat.Prime 3643 := by norm_num

private theorem p87433 : Nat.Prime 87433 :=
  lucas 87433 5 [2, 2, 2, 3, 3643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3643 primeNil)))))

private theorem p524599 : Nat.Prime 524599 :=
  lucas 524599 3 [2, 3, 87433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p87433 primeNil)))

private theorem p941 : Nat.Prime 941 := by norm_num

private theorem p575893 : Nat.Prime 575893 :=
  lucas 575893 5 [2, 2, 3, 3, 17, 941] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p17 (primeCons p941 primeNil))))))

private theorem p27271 : Nat.Prime 27271 :=
  lucas 27271 6 [2, 3, 3, 3, 5, 101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p101 primeNil))))))

private theorem p163627 : Nat.Prime 163627 :=
  lucas 163627 2 [2, 3, 27271] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p27271 primeNil)))

private theorem p654509 : Nat.Prime 654509 :=
  lucas 654509 2 [2, 2, 163627] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p163627 primeNil)))

private theorem p742393 : Nat.Prime 742393 :=
  lucas 742393 10 [2, 2, 2, 3, 3, 3, 7, 491] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p491 primeNil))))))))

private theorem p859051 : Nat.Prime 859051 :=
  lucas 859051 2 [2, 3, 3, 5, 5, 23, 83] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p23 (primeCons p83 primeNil)))))))

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p914897 : Nat.Prime 914897 :=
  lucas 914897 3 [2, 2, 2, 2, 211, 271] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p211 (primeCons p271 primeNil))))))

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p1158593 : Nat.Prime 1158593 :=
  lucas 1158593 3 [2, 2, 2, 2, 2, 2, 43, 421] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p43 (primeCons p421 primeNil))))))))

private theorem p797 : Nat.Prime 797 := by norm_num

private theorem p1431413 : Nat.Prime 1431413 :=
  lucas 1431413 2 [2, 2, 449, 797] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p449 (primeCons p797 primeNil))))

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p3023 : Nat.Prime 3023 := by norm_num

private theorem p1910537 : Nat.Prime 1910537 :=
  lucas 1910537 3 [2, 2, 2, 79, 3023] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p79 (primeCons p3023 primeNil)))))

private theorem p4673 : Nat.Prime 4673 := by norm_num

private theorem p1915931 : Nat.Prime 1915931 :=
  lucas 1915931 2 [2, 5, 41, 4673] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p41 (primeCons p4673 primeNil))))

private theorem p2460877 : Nat.Prime 2460877 :=
  lucas 2460877 2 [2, 2, 3, 11, 103, 181] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p103 (primeCons p181 primeNil))))))

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p708823 : Nat.Prime 708823 :=
  lucas 708823 5 [2, 3, 3, 53, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p53 (primeCons p743 primeNil)))))

private theorem p2835293 : Nat.Prime 2835293 :=
  lucas 2835293 2 [2, 2, 708823] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p708823 primeNil)))

private theorem p811 : Nat.Prime 811 := by norm_num

private theorem p1931 : Nat.Prime 1931 := by norm_num

private theorem p3132083 : Nat.Prime 3132083 :=
  lucas 3132083 2 [2, 811, 1931] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p811 (primeCons p1931 primeNil)))

private theorem p7621 : Nat.Prime 7621 := by norm_num

private theorem p3277031 : Nat.Prime 3277031 :=
  lucas 3277031 14 [2, 5, 43, 7621] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p43 (primeCons p7621 primeNil))))

private theorem p3461 : Nat.Prime 3461 := by norm_num

private theorem p3364093 : Nat.Prime 3364093 :=
  lucas 3364093 2 [2, 2, 3, 3, 3, 3, 3, 3461] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3461 primeNil))))))))

private theorem p13421 : Nat.Prime 13421 :=
  lucas 13421 10 [2, 2, 5, 11, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p11 (primeCons p61 primeNil)))))

private theorem p3784723 : Nat.Prime 3784723 :=
  lucas 3784723 13 [2, 3, 47, 13421] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p47 (primeCons p13421 primeNil))))

private theorem p1483 : Nat.Prime 1483 := by norm_num

private theorem p4926527 : Nat.Prime 4926527 :=
  lucas 4926527 5 [2, 11, 151, 1483] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p151 (primeCons p1483 primeNil))))

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p8171 : Nat.Prime 8171 := by norm_num

private theorem p5245783 : Nat.Prime 5245783 :=
  lucas 5245783 5 [2, 3, 107, 8171] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p107 (primeCons p8171 primeNil))))

private theorem p6072673 : Nat.Prime 6072673 :=
  lucas 6072673 7 [2, 2, 2, 2, 2, 3, 17, 61, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p17 (primeCons p61 (primeCons p61 primeNil)))))))))

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p9112091 : Nat.Prime 9112091 :=
  lucas 9112091 2 [2, 5, 13, 29, 2417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p29 (primeCons p2417 primeNil)))))

private theorem p1277 : Nat.Prime 1277 := by norm_num

private theorem p13745629 : Nat.Prime 13745629 :=
  lucas 13745629 2 [2, 2, 3, 3, 13, 23, 1277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p13 (primeCons p23 (primeCons p1277 primeNil)))))))

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p18252859 : Nat.Prime 18252859 :=
  lucas 18252859 2 [2, 3, 13, 241, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p241 (primeCons p971 primeNil)))))

private theorem p5557 : Nat.Prime 5557 := by norm_num

private theorem p21472249 : Nat.Prime 21472249 :=
  lucas 21472249 13 [2, 2, 2, 3, 7, 23, 5557] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p23 (primeCons p5557 primeNil)))))))

private theorem p997 : Nat.Prime 997 := by norm_num

private theorem p28522177 : Nat.Prime 28522177 :=
  lucas 28522177 11 [2, 2, 2, 2, 2, 2, 3, 149, 997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p149 (primeCons p997 primeNil)))))))))

private theorem p1091 : Nat.Prime 1091 := by norm_num

private theorem p34913 : Nat.Prime 34913 :=
  lucas 34913 3 [2, 2, 2, 2, 2, 1091] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p1091 primeNil))))))

private theorem p49646287 : Nat.Prime 49646287 :=
  lucas 49646287 3 [2, 3, 3, 79, 34913] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p79 (primeCons p34913 primeNil)))))

private theorem p53171 : Nat.Prime 53171 :=
  lucas 53171 2 [2, 5, 13, 409] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p13 (primeCons p409 primeNil))))

private theorem p2233183 : Nat.Prime 2233183 :=
  lucas 2233183 17 [2, 3, 7, 53171] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p53171 primeNil))))

private theorem p8932733 : Nat.Prime 8932733 :=
  lucas 8932733 2 [2, 2, 2233183] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2233183 primeNil)))

private theorem p53596399 : Nat.Prime 53596399 :=
  lucas 53596399 3 [2, 3, 8932733] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p8932733 primeNil)))

private theorem p4057 : Nat.Prime 4057 := by norm_num

private theorem p16229 : Nat.Prime 16229 :=
  lucas 16229 2 [2, 2, 4057] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p4057 primeNil)))

private theorem p227207 : Nat.Prime 227207 :=
  lucas 227207 5 [2, 7, 16229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p16229 primeNil)))

private theorem p72706241 : Nat.Prime 72706241 :=
  lucas 72706241 3 [2, 2, 2, 2, 2, 2, 5, 227207] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p227207 primeNil))))))))

private theorem p183871 : Nat.Prime 183871 :=
  lucas 183871 7 [2, 3, 3, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p227 primeNil)))))))

private theorem p119883893 : Nat.Prime 119883893 :=
  lucas 119883893 2 [2, 2, 163, 183871] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p163 (primeCons p183871 primeNil))))

private theorem p197341 : Nat.Prime 197341 :=
  lucas 197341 2 [2, 2, 3, 5, 11, 13, 23] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p11 (primeCons p13 (primeCons p23 primeNil)))))))

private theorem p137349337 : Nat.Prime 137349337 :=
  lucas 137349337 10 [2, 2, 2, 3, 29, 197341] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p29 (primeCons p197341 primeNil))))))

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

private theorem p3019 : Nat.Prime 3019 := by norm_num

private theorem p36229 : Nat.Prime 36229 :=
  lucas 36229 2 [2, 2, 3, 3019] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3019 primeNil))))

private theorem p518364533 : Nat.Prime 518364533 :=
  lucas 518364533 2 [2, 2, 7, 7, 73, 36229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p73 (primeCons p36229 primeNil))))))

private theorem p1153 : Nat.Prime 1153 := by norm_num

private theorem p613783409 : Nat.Prime 613783409 :=
  lucas 613783409 3 [2, 2, 2, 2, 7, 7, 7, 97, 1153] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p7 (primeCons p7 (primeCons p97 (primeCons p1153 primeNil)))))))))

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p753152893 : Nat.Prime 753152893 :=
  lucas 753152893 2 [2, 2, 3, 103, 257, 2371] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p103 (primeCons p257 (primeCons p2371 primeNil))))))

private theorem p65786491 : Nat.Prime 65786491 :=
  lucas 65786491 10 [2, 3, 3, 5, 7, 11, 11, 863] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p11 (primeCons p11 (primeCons p863 primeNil))))))))

private theorem p789437893 : Nat.Prime 789437893 :=
  lucas 789437893 2 [2, 2, 3, 65786491] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p65786491 primeNil))))

private theorem p1787 : Nat.Prime 1787 := by norm_num

private theorem p5243059 : Nat.Prime 5243059 :=
  lucas 5243059 2 [2, 3, 3, 163, 1787] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p163 (primeCons p1787 primeNil)))))

private theorem p220208479 : Nat.Prime 220208479 :=
  lucas 220208479 6 [2, 3, 7, 5243059] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p5243059 primeNil))))

private theorem p880833917 : Nat.Prime 880833917 :=
  lucas 880833917 2 [2, 2, 220208479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p220208479 primeNil)))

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

private theorem p953 : Nat.Prime 953 := by norm_num

private theorem p55511 : Nat.Prime 55511 :=
  lucas 55511 11 [2, 5, 7, 13, 61] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p13 (primeCons p61 primeNil)))))

private theorem p1269647593 : Nat.Prime 1269647593 :=
  lucas 1269647593 5 [2, 2, 2, 3, 953, 55511] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p953 (primeCons p55511 primeNil))))))

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p18149 : Nat.Prime 18149 :=
  lucas 18149 2 [2, 2, 13, 349] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p349 primeNil))))

private theorem p1919837519 : Nat.Prime 1919837519 :=
  lucas 1919837519 13 [2, 227, 233, 18149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p227 (primeCons p233 (primeCons p18149 primeNil))))

private theorem p7451 : Nat.Prime 7451 := by norm_num

private theorem p3889423 : Nat.Prime 3889423 :=
  lucas 3889423 3 [2, 3, 3, 29, 7451] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p7451 primeNil)))))

private theorem p2162519189 : Nat.Prime 2162519189 :=
  lucas 2162519189 2 [2, 2, 139, 3889423] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p139 (primeCons p3889423 primeNil))))

private theorem p2089 : Nat.Prime 2089 := by norm_num

private theorem p38149 : Nat.Prime 38149 :=
  lucas 38149 6 [2, 2, 3, 11, 17, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11 (primeCons p17 (primeCons p17 primeNil))))))

private theorem p2390797831 : Nat.Prime 2390797831 :=
  lucas 2390797831 3 [2, 3, 5, 2089, 38149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p2089 (primeCons p38149 primeNil)))))

private theorem p21587 : Nat.Prime 21587 :=
  lucas 21587 2 [2, 43, 251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p43 (primeCons p251 primeNil)))

private theorem p2603262679 : Nat.Prime 2603262679 :=
  lucas 2603262679 6 [2, 3, 101, 199, 21587] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p101 (primeCons p199 (primeCons p21587 primeNil)))))

private theorem p2969 : Nat.Prime 2969 := by norm_num

private theorem p128670523 : Nat.Prime 128670523 :=
  lucas 128670523 2 [2, 3, 31, 233, 2969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p233 (primeCons p2969 primeNil)))))

private theorem p2830751507 : Nat.Prime 2830751507 :=
  lucas 2830751507 6 [2, 11, 128670523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p128670523 primeNil)))

private theorem p1621 : Nat.Prime 1621 := by norm_num

private theorem p4397 : Nat.Prime 4397 := by norm_num

private theorem p2950800319 : Nat.Prime 2950800319 :=
  lucas 2950800319 6 [2, 3, 3, 23, 1621, 4397] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p23 (primeCons p1621 (primeCons p4397 primeNil))))))

private theorem p331 : Nat.Prime 331 := by norm_num

private theorem p13241 : Nat.Prime 13241 :=
  lucas 13241 3 [2, 2, 2, 5, 331] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p331 primeNil)))))

private theorem p3430081051 : Nat.Prime 3430081051 :=
  lucas 3430081051 3 [2, 3, 5, 5, 11, 157, 13241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p157 (primeCons p13241 primeNil)))))))

private theorem p12289 : Nat.Prime 12289 :=
  lucas 12289 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 primeNil)))))))))))))

private theorem p2261177 : Nat.Prime 2261177 :=
  lucas 2261177 3 [2, 2, 2, 23, 12289] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p23 (primeCons p12289 primeNil)))))

private theorem p3541003183 : Nat.Prime 3541003183 :=
  lucas 3541003183 3 [2, 3, 3, 3, 29, 2261177] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p29 (primeCons p2261177 primeNil))))))

private theorem p24247 : Nat.Prime 24247 :=
  lucas 24247 3 [2, 3, 3, 3, 449] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p449 primeNil)))))

private theorem p96989 : Nat.Prime 96989 :=
  lucas 96989 2 [2, 2, 24247] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p24247 primeNil)))

private theorem p4191088669 : Nat.Prime 4191088669 :=
  lucas 4191088669 2 [2, 2, 3, 13, 277, 96989] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p277 (primeCons p96989 primeNil))))))

private theorem p27947 : Nat.Prime 27947 :=
  lucas 27947 2 [2, 89, 157] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p89 (primeCons p157 primeNil)))

private theorem p167683 : Nat.Prime 167683 :=
  lucas 167683 2 [2, 3, 27947] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p27947 primeNil)))

private theorem p31859771 : Nat.Prime 31859771 :=
  lucas 31859771 2 [2, 5, 19, 167683] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p19 (primeCons p167683 primeNil))))

private theorem p4651526567 : Nat.Prime 4651526567 :=
  lucas 4651526567 5 [2, 73, 31859771] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p73 (primeCons p31859771 primeNil)))

private theorem p509 : Nat.Prime 509 := by norm_num

private theorem p49037 : Nat.Prime 49037 :=
  lucas 49037 2 [2, 2, 13, 23, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p13 (primeCons p23 (primeCons p41 primeNil)))))

private theorem p4792287937 : Nat.Prime 4792287937 :=
  lucas 4792287937 5 [2, 2, 2, 2, 2, 2, 3, 509, 49037] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p509 (primeCons p49037 primeNil)))))))))

private theorem p284243 : Nat.Prime 284243 :=
  lucas 284243 2 [2, 7, 79, 257] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p79 (primeCons p257 primeNil))))

private theorem p5000971343 : Nat.Prime 5000971343 :=
  lucas 5000971343 5 [2, 19, 463, 284243] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p19 (primeCons p463 (primeCons p284243 primeNil))))

private theorem p178831 : Nat.Prime 178831 :=
  lucas 178831 6 [2, 3, 3, 5, 1987] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p5 (primeCons p1987 primeNil)))))

private theorem p5184668353 : Nat.Prime 5184668353 :=
  lucas 5184668353 11 [2, 2, 2, 2, 2, 2, 3, 151, 178831] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p151 (primeCons p178831 primeNil)))))))))

private theorem p62969 : Nat.Prime 62969 :=
  lucas 62969 3 [2, 2, 2, 17, 463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p17 (primeCons p463 primeNil)))))

private theorem p58183357 : Nat.Prime 58183357 :=
  lucas 58183357 2 [2, 2, 3, 7, 11, 62969] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p11 (primeCons p62969 primeNil))))))

private theorem p5469235559 : Nat.Prime 5469235559 :=
  lucas 5469235559 13 [2, 47, 58183357] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p47 (primeCons p58183357 primeNil)))

private theorem p499 : Nat.Prime 499 := by norm_num

private theorem p34141 : Nat.Prime 34141 :=
  lucas 34141 2 [2, 2, 3, 5, 569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p569 primeNil)))))

private theorem p6337525549 : Nat.Prime 6337525549 :=
  lucas 6337525549 2 [2, 2, 3, 31, 499, 34141] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p31 (primeCons p499 (primeCons p34141 primeNil))))))

private theorem p1213 : Nat.Prime 1213 := by norm_num

private theorem p317175241 : Nat.Prime 317175241 :=
  lucas 317175241 13 [2, 2, 2, 3, 5, 1213, 2179] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p1213 (primeCons p2179 primeNil)))))))

private theorem p3171752411 : Nat.Prime 3171752411 :=
  lucas 3171752411 2 [2, 5, 317175241] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p317175241 primeNil)))

private theorem p6343504823 : Nat.Prime 6343504823 :=
  lucas 6343504823 5 [2, 3171752411] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3171752411 primeNil))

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

private theorem p30363997 : Nat.Prime 30363997 :=
  lucas 30363997 2 [2, 2, 3, 13, 59, 3299] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p59 (primeCons p3299 primeNil))))))

private theorem p9412839071 : Nat.Prime 9412839071 :=
  lucas 9412839071 22 [2, 5, 31, 30363997] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p31 (primeCons p30363997 primeNil))))

private theorem p359 : Nat.Prime 359 := by norm_num

private theorem p40927 : Nat.Prime 40927 :=
  lucas 40927 3 [2, 3, 19, 359] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p19 (primeCons p359 primeNil))))

private theorem p245563 : Nat.Prime 245563 :=
  lucas 245563 2 [2, 3, 40927] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p40927 primeNil)))

private theorem p9932041099 : Nat.Prime 9932041099 :=
  lucas 9932041099 2 [2, 3, 3, 3, 7, 107, 245563] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p107 (primeCons p245563 primeNil)))))))

private theorem p12923 : Nat.Prime 12923 :=
  lucas 12923 2 [2, 7, 13, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p13 (primeCons p71 primeNil))))

private theorem p25847 : Nat.Prime 25847 :=
  lucas 25847 5 [2, 12923] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p12923 primeNil))

private theorem p24813121 : Nat.Prime 24813121 :=
  lucas 24813121 17 [2, 2, 2, 2, 2, 2, 3, 5, 25847] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p25847 primeNil)))))))))

private theorem p9974874643 : Nat.Prime 9974874643 :=
  lucas 9974874643 13 [2, 3, 67, 24813121] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p67 (primeCons p24813121 primeNil))))

private theorem p709 : Nat.Prime 709 := by norm_num

private theorem p1459 : Nat.Prime 1459 := by norm_num

private theorem p2539 : Nat.Prime 2539 := by norm_num

private theorem p10505681237 : Nat.Prime 10505681237 :=
  lucas 10505681237 2 [2, 2, 709, 1459, 2539] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p709 (primeCons p1459 (primeCons p2539 primeNil)))))

private theorem p452519 : Nat.Prime 452519 :=
  lucas 452519 11 [2, 11, 67, 307] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p67 (primeCons p307 primeNil))))

private theorem p11498507791 : Nat.Prime 11498507791 :=
  lucas 11498507791 23 [2, 3, 5, 7, 11, 11, 452519] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p11 (primeCons p11 (primeCons p452519 primeNil)))))))

private theorem p607 : Nat.Prime 607 := by norm_num

private theorem p11658043 : Nat.Prime 11658043 :=
  lucas 11658043 3 [2, 3, 3, 11, 97, 607] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p97 (primeCons p607 primeNil))))))

private theorem p2238344257 : Nat.Prime 2238344257 :=
  lucas 2238344257 11 [2, 2, 2, 2, 2, 2, 3, 11658043] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p11658043 primeNil))))))))

private theorem p13430065543 : Nat.Prime 13430065543 :=
  lucas 13430065543 3 [2, 3, 2238344257] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2238344257 primeNil)))

private theorem p2341 : Nat.Prime 2341 := by norm_num

private theorem p12853 : Nat.Prime 12853 :=
  lucas 12853 5 [2, 2, 3, 3, 3, 7, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p17 primeNil)))))))

private theorem p51413 : Nat.Prime 51413 :=
  lucas 51413 2 [2, 2, 12853] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p12853 primeNil)))

private theorem p13720792963 : Nat.Prime 13720792963 :=
  lucas 13720792963 2 [2, 3, 19, 2341, 51413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p19 (primeCons p2341 (primeCons p51413 primeNil)))))

private theorem p33493 : Nat.Prime 33493 :=
  lucas 33493 2 [2, 2, 3, 2791] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p2791 primeNil))))

private theorem p9177083 : Nat.Prime 9177083 :=
  lucas 9177083 2 [2, 137, 33493] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p137 (primeCons p33493 primeNil)))

private theorem p55062499 : Nat.Prime 55062499 :=
  lucas 55062499 3 [2, 3, 9177083] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p9177083 primeNil)))

private theorem p13875749749 : Nat.Prime 13875749749 :=
  lucas 13875749749 2 [2, 2, 3, 3, 7, 55062499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p7 (primeCons p55062499 primeNil))))))

private theorem p16103 : Nat.Prime 16103 :=
  lucas 16103 5 [2, 83, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p83 (primeCons p97 primeNil)))

private theorem p15122166271 : Nat.Prime 15122166271 :=
  lucas 15122166271 7 [2, 3, 5, 23, 1361, 16103] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p23 (primeCons p1361 (primeCons p16103 primeNil))))))

private theorem p6143 : Nat.Prime 6143 := by norm_num

private theorem p8117 : Nat.Prime 8117 := by norm_num

private theorem p1096980083 : Nat.Prime 1096980083 :=
  lucas 1096980083 2 [2, 11, 6143, 8117] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p6143 (primeCons p8117 primeNil))))

private theorem p15357721163 : Nat.Prime 15357721163 :=
  lucas 15357721163 2 [2, 7, 1096980083] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p1096980083 primeNil)))

private theorem p19699 : Nat.Prime 19699 :=
  lucas 19699 7 [2, 3, 7, 7, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p7 (primeCons p67 primeNil)))))

private theorem p3506423 : Nat.Prime 3506423 :=
  lucas 3506423 5 [2, 89, 19699] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p89 (primeCons p19699 primeNil)))

private theorem p1683083041 : Nat.Prime 1683083041 :=
  lucas 1683083041 7 [2, 2, 2, 2, 2, 3, 5, 3506423] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p3506423 primeNil))))))))

private theorem p16830830411 : Nat.Prime 16830830411 :=
  lucas 16830830411 2 [2, 5, 1683083041] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p5 (primeCons p1683083041 primeNil)))

private theorem p2677 : Nat.Prime 2677 := by norm_num

private theorem p12249953 : Nat.Prime 12249953 :=
  lucas 12249953 3 [2, 2, 2, 2, 2, 11, 13, 2677] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p13 (primeCons p2677 primeNil))))))))

private theorem p16904935141 : Nat.Prime 16904935141 :=
  lucas 16904935141 10 [2, 2, 3, 5, 23, 12249953] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p23 (primeCons p12249953 primeNil))))))

private theorem p397 : Nat.Prime 397 := by norm_num

private theorem p1523 : Nat.Prime 1523 := by norm_num

private theorem p367615649 : Nat.Prime 367615649 :=
  lucas 367615649 3 [2, 2, 2, 2, 2, 19, 397, 1523] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p397 (primeCons p1523 primeNil))))))))

private theorem p2940925193 : Nat.Prime 2940925193 :=
  lucas 2940925193 3 [2, 2, 2, 367615649] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p367615649 primeNil))))

private theorem p17645551159 : Nat.Prime 17645551159 :=
  lucas 17645551159 6 [2, 3, 2940925193] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2940925193 primeNil)))

private theorem p230861 : Nat.Prime 230861 :=
  lucas 230861 2 [2, 2, 5, 7, 17, 97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p7 (primeCons p17 (primeCons p97 primeNil))))))

private theorem p536059243 : Nat.Prime 536059243 :=
  lucas 536059243 2 [2, 3, 3, 3, 43, 230861] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p3 (primeCons p43 (primeCons p230861 primeNil))))))

private theorem p18226014263 : Nat.Prime 18226014263 :=
  lucas 18226014263 5 [2, 17, 536059243] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p17 (primeCons p536059243 primeNil)))

private theorem p9049 : Nat.Prime 9049 := by norm_num

private theorem p8361277 : Nat.Prime 8361277 :=
  lucas 8361277 2 [2, 2, 3, 7, 11, 9049] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p11 (primeCons p9049 primeNil))))))

private theorem p18394809401 : Nat.Prime 18394809401 :=
  lucas 18394809401 3 [2, 2, 2, 5, 5, 11, 8361277] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p5 (primeCons p11 (primeCons p8361277 primeNil)))))))

private theorem p1123 : Nat.Prime 1123 := by norm_num

private theorem p5639 : Nat.Prime 5639 := by norm_num

private theorem p8232941 : Nat.Prime 8232941 :=
  lucas 8232941 2 [2, 2, 5, 73, 5639] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p5 (primeCons p73 (primeCons p5639 primeNil)))))

private theorem p18491185487 : Nat.Prime 18491185487 :=
  lucas 18491185487 5 [2, 1123, 8232941] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p1123 (primeCons p8232941 primeNil)))

private theorem p93563 : Nat.Prime 93563 :=
  lucas 93563 5 [2, 7, 41, 163] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p41 (primeCons p163 primeNil))))

private theorem p6736537 : Nat.Prime 6736537 :=
  lucas 6736537 5 [2, 2, 2, 3, 3, 93563] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p93563 primeNil))))))

private theorem p19805418781 : Nat.Prime 19805418781 :=
  lucas 19805418781 6 [2, 2, 3, 5, 7, 7, 6736537] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p7 (primeCons p6736537 primeNil)))))))

private theorem p8951 : Nat.Prime 8951 := by norm_num

private theorem p20469612253 : Nat.Prime 20469612253 :=
  lucas 20469612253 2 [2, 2, 3, 149, 1279, 8951] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p149 (primeCons p1279 (primeCons p8951 primeNil))))))

private theorem p3541 : Nat.Prime 3541 := by norm_num

private theorem p594889 : Nat.Prime 594889 :=
  lucas 594889 23 [2, 2, 2, 3, 7, 3541] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p3541 primeNil))))))

private theorem p24985339 : Nat.Prime 24985339 :=
  lucas 24985339 2 [2, 3, 7, 594889] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p594889 primeNil))))

private theorem p20987684761 : Nat.Prime 20987684761 :=
  lucas 20987684761 11 [2, 2, 2, 3, 5, 7, 24985339] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p5 (primeCons p7 (primeCons p24985339 primeNil)))))))

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p91463 : Nat.Prime 91463 :=
  lucas 91463 5 [2, 7, 47, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p7 (primeCons p47 (primeCons p139 primeNil))))

private theorem p21970510157 : Nat.Prime 21970510157 :=
  lucas 21970510157 3 [2, 2, 7, 23, 373, 91463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p23 (primeCons p373 (primeCons p91463 primeNil))))))

private theorem p751 : Nat.Prime 751 := by norm_num

private theorem p2729 : Nat.Prime 2729 := by norm_num

private theorem p4098959 : Nat.Prime 4098959 :=
  lucas 4098959 7 [2, 751, 2729] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p751 (primeCons p2729 primeNil)))

private theorem p25856233373 : Nat.Prime 25856233373 :=
  lucas 25856233373 2 [2, 2, 19, 83, 4098959] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p19 (primeCons p83 (primeCons p4098959 primeNil)))))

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

private theorem g3_4157 : Good 3 4157 :=
  goodFactors [11, 547] (by decide +kernel) (goodCons p11 g2_11 (goodCons p547 g2_547 (goodNil 2)))

private theorem g3_6011 : Good 3 6011 :=
  goodFactors [7, 1019] (by decide +kernel) (goodCons p7 g2_7 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g3_7933 : Good 3 7933 :=
  goodFactors [11, 557] (by decide +kernel) (goodCons p11 g2_11 (goodCons p557 g2_557 (goodNil 2)))

private theorem g4_5 : Good 4 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 4

private theorem g4_7 : Good 4 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 4

private theorem g4_13 : Good 4 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 4

private theorem g4_23 : Good 4 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 4

private theorem g4_151 : Good 4 151 :=
  goodBase (base_of_rev_prime p151 ((show revbits 151 = 233 from by decide +kernel).symm ▸ p233)) 4

private theorem g4_17989 : Good 4 17989 :=
  goodFactors [5, 4157] (by decide +kernel) (goodCons p5 g3_5 (goodCons p4157 g3_4157 (goodNil 3)))

private theorem g4_36697 : Good 4 36697 :=
  goodFactors [5, 7933] (by decide +kernel) (goodCons p5 g3_5 (goodCons p7933 g3_7933 (goodNil 3)))

private theorem g4_47653 : Good 4 47653 :=
  goodFactors [7, 6011] (by decide +kernel) (goodCons p7 g3_7 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g5_5 : Good 5 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 5

private theorem g5_7 : Good 5 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 5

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

private theorem g5_829 : Good 5 829 :=
  goodFactors [5, 151] (by decide +kernel) (goodCons p5 g4_5 (goodCons p151 g4_151 (goodNil 4)))

private theorem g5_1117 : Good 5 1117 :=
  goodBase (base_of_rev_prime p1117 ((show revbits 1117 = 1489 from by decide +kernel).symm ▸ p1489)) 5

private theorem g5_2203 : Good 5 2203 :=
  goodFactors [23, 151] (by decide +kernel) (goodCons p23 g4_23 (goodCons p151 g4_151 (goodNil 4)))

private theorem g5_79349 : Good 5 79349 :=
  goodFactors [5, 17989] (by decide +kernel) (goodCons p5 g4_5 (goodCons p17989 g4_17989 (goodNil 4)))

private theorem g5_161047 : Good 5 161047 :=
  goodFactors [5, 47653] (by decide +kernel) (goodCons p5 g4_5 (goodCons p47653 g4_47653 (goodNil 4)))

private theorem g5_193741 : Good 5 193741 :=
  goodFactors [5, 36697] (by decide +kernel) (goodCons p5 g4_5 (goodCons p36697 g4_36697 (goodNil 4)))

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

private theorem g6_29 : Good 6 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 6

private theorem g6_97 : Good 6 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 6

private theorem g6_101 : Good 6 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 6

private theorem g6_157 : Good 6 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g5_5 (goodCons p37 g5_37 (goodNil 5)))

private theorem g6_433 : Good 6 433 :=
  goodBase (base_of_rev_prime p433 ((show revbits 433 = 283 from by decide +kernel).symm ▸ p283)) 6

private theorem g6_443 : Good 6 443 :=
  goodBase (base_of_rev_prime p443 ((show revbits 443 = 443 from by decide +kernel).symm ▸ p443)) 6

private theorem g6_1097 : Good 6 1097 :=
  goodFactors [7, 167] (by decide +kernel) (goodCons p7 g5_7 (goodCons p167 g5_167 (goodNil 5)))

private theorem g6_2647 : Good 6 2647 :=
  goodFactors [23, 163] (by decide +kernel) (goodCons p23 g5_23 (goodCons p163 g5_163 (goodNil 5)))

private theorem g6_3299 : Good 6 3299 :=
  goodBase (base_of_rev_prime p3299 ((show revbits 3299 = 3187 from by decide +kernel).symm ▸ p3187)) 6

private theorem g6_4481 : Good 6 4481 :=
  goodFactors [5, 829] (by decide +kernel) (goodCons p5 g5_5 (goodCons p829 g5_829 (goodNil 5)))

private theorem g6_11779 : Good 6 11779 :=
  goodFactors [109, 113] (by decide +kernel) (goodCons p109 g5_109 (goodCons p113 g5_113 (goodNil 5)))

private theorem g6_11807 : Good 6 11807 :=
  goodBase (base_of_rev_prime p11807 ((show revbits 11807 = 15901 from by decide +kernel).symm ▸ p15901)) 6

private theorem g6_524599 : Good 6 524599 :=
  goodFactors [5, 193741] (by decide +kernel) (goodCons p5 g5_5 (goodCons p193741 g5_193741 (goodNil 5)))

private theorem g6_2460877 : Good 6 2460877 :=
  goodFactors [37, 79349] (by decide +kernel) (goodCons p37 g5_37 (goodCons p79349 g5_79349 (goodNil 5)))

private theorem g6_2835293 : Good 6 2835293 :=
  goodFactors [19, 161047] (by decide +kernel) (goodCons p19 g5_19 (goodCons p161047 g5_161047 (goodNil 5)))

private theorem g6_13745629 : Good 6 13745629 :=
  goodFactors [5, 1117, 2203] (by decide +kernel) (goodCons p5 g5_5 (goodCons p1117 g5_1117 (goodCons p2203 g5_2203 (goodNil 5))))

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

private theorem g7_31 : Good 7 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 7

private theorem g7_37 : Good 7 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 7

private theorem g7_41 : Good 7 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 7

private theorem g7_43 : Good 7 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 7

private theorem g7_53 : Good 7 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 7

private theorem g7_59 : Good 7 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodNil 6)))

private theorem g7_61 : Good 7 61 :=
  goodBase (base_of_rev_prime p61 ((show revbits 61 = 47 from by decide +kernel).symm ▸ p47)) 7

private theorem g7_67 : Good 7 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 7

private theorem g7_71 : Good 7 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 7

private theorem g7_137 : Good 7 137 :=
  goodFactors [5, 29] (by decide +kernel) (goodCons p5 g6_5 (goodCons p29 g6_29 (goodNil 6)))

private theorem g7_163 : Good 7 163 :=
  goodBase (base_of_rev_prime p163 ((show revbits 163 = 197 from by decide +kernel).symm ▸ p197)) 7

private theorem g7_197 : Good 7 197 :=
  goodBase (base_of_rev_prime p197 ((show revbits 197 = 163 from by decide +kernel).symm ▸ p163)) 7

private theorem g7_223 : Good 7 223 :=
  goodBase (base_of_rev_prime p223 ((show revbits 223 = 251 from by decide +kernel).symm ▸ p251)) 7

private theorem g7_547 : Good 7 547 :=
  goodFactors [5, 157] (by decide +kernel) (goodCons p5 g6_5 (goodCons p157 g6_157 (goodNil 6)))

private theorem g7_677 : Good 7 677 :=
  goodBase (base_of_rev_prime p677 ((show revbits 677 = 661 from by decide +kernel).symm ▸ p661)) 7

private theorem g7_1181 : Good 7 1181 :=
  goodBase (base_of_rev_prime p1181 ((show revbits 1181 = 1481 from by decide +kernel).symm ▸ p1481)) 7

private theorem g7_1873 : Good 7 1873 :=
  goodFactors [11, 101] (by decide +kernel) (goodCons p11 g6_11 (goodCons p101 g6_101 (goodNil 6)))

private theorem g7_3539 : Good 7 3539 :=
  goodBase (base_of_rev_prime p3539 ((show revbits 3539 = 3259 from by decide +kernel).symm ▸ p3259)) 7

private theorem g7_5783 : Good 7 5783 :=
  goodFactors [7, 11, 97] (by decide +kernel) (goodCons p7 g6_7 (goodCons p11 g6_11 (goodCons p97 g6_97 (goodNil 6))))

private theorem g7_6133 : Good 7 6133 :=
  goodFactors [13, 433] (by decide +kernel) (goodCons p13 g6_13 (goodCons p433 g6_433 (goodNil 6)))

private theorem g7_6871 : Good 7 6871 :=
  goodFactors [17, 443] (by decide +kernel) (goodCons p17 g6_17 (goodCons p443 g6_443 (goodNil 6)))

private theorem g7_18251 : Good 7 18251 :=
  goodBase (base_of_rev_prime p18251 ((show revbits 18251 = 26993 from by decide +kernel).symm ▸ p26993)) 7

private theorem g7_9112091 : Good 7 9112091 :=
  goodFactors [5, 2835293] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2835293 g6_2835293 (goodNil 6)))

private theorem g7_18252859 : Good 7 18252859 :=
  goodFactors [5, 11, 524599] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p524599 g6_524599 (goodNil 6))))

private theorem g7_28522177 : Good 7 28522177 :=
  goodFactors [7, 2460877] (by decide +kernel) (goodCons p7 g6_7 (goodCons p2460877 g6_2460877 (goodNil 6)))

private theorem g7_53596399 : Good 7 53596399 :=
  goodFactors [5, 1097, 11807] (by decide +kernel) (goodCons p5 g6_5 (goodCons p1097 g6_1097 (goodCons p11807 g6_11807 (goodNil 6))))

private theorem g7_72706241 : Good 7 72706241 :=
  goodFactors [5, 13745629] (by decide +kernel) (goodCons p5 g6_5 (goodCons p13745629 g6_13745629 (goodNil 6)))

private theorem g7_137349337 : Good 7 137349337 :=
  goodFactors [11, 3299, 4481] (by decide +kernel) (goodCons p11 g6_11 (goodCons p3299 g6_3299 (goodCons p4481 g6_4481 (goodNil 6))))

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

private theorem g8_17 : Good 8 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 8

private theorem g8_19 : Good 8 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g7_5 (goodCons p5 g7_5 (goodNil 7)))

private theorem g8_23 : Good 8 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 8

private theorem g8_29 : Good 8 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 8

private theorem g8_31 : Good 8 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 8

private theorem g8_37 : Good 8 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 8

private theorem g8_41 : Good 8 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 8

private theorem g8_53 : Good 8 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 8

private theorem g8_59 : Good 8 59 :=
  goodFactors [5, 11] (by decide +kernel) (goodCons p5 g7_5 (goodCons p11 g7_11 (goodNil 7)))

private theorem g8_61 : Good 8 61 :=
  goodBase (base_of_rev_prime p61 ((show revbits 61 = 47 from by decide +kernel).symm ▸ p47)) 8

private theorem g8_67 : Good 8 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 8

private theorem g8_71 : Good 8 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 8

private theorem g8_83 : Good 8 83 :=
  goodBase (base_of_rev_prime p83 ((show revbits 83 = 101 from by decide +kernel).symm ▸ p101)) 8

private theorem g8_97 : Good 8 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 8

private theorem g8_103 : Good 8 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g7_5 (goodCons p23 g7_23 (goodNil 7)))

private theorem g8_149 : Good 8 149 :=
  goodFactors [13, 13] (by decide +kernel) (goodCons p13 g7_13 (goodCons p13 g7_13 (goodNil 7)))

private theorem g8_157 : Good 8 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g7_5 (goodCons p37 g7_37 (goodNil 7)))

private theorem g8_179 : Good 8 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g7_5 (goodCons p41 g7_41 (goodNil 7)))

private theorem g8_193 : Good 8 193 :=
  goodBase (base_of_rev_prime p193 ((show revbits 193 = 131 from by decide +kernel).symm ▸ p131)) 8

private theorem g8_241 : Good 8 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodNil 7)))

private theorem g8_307 : Good 8 307 :=
  goodBase (base_of_rev_prime p307 ((show revbits 307 = 409 from by decide +kernel).symm ▸ p409)) 8

private theorem g8_389 : Good 8 389 :=
  goodFactors [17, 19] (by decide +kernel) (goodCons p17 g7_17 (goodCons p19 g7_19 (goodNil 7)))

private theorem g8_661 : Good 8 661 :=
  goodBase (base_of_rev_prime p661 ((show revbits 661 = 677 from by decide +kernel).symm ▸ p677)) 8

private theorem g8_857 : Good 8 857 :=
  goodBase (base_of_rev_prime p857 ((show revbits 857 = 619 from by decide +kernel).symm ▸ p619)) 8

private theorem g8_1301 : Good 8 1301 :=
  goodFactors [19, 71] (by decide +kernel) (goodCons p19 g7_19 (goodCons p71 g7_71 (goodNil 7)))

private theorem g8_1381 : Good 8 1381 :=
  goodFactors [31, 43] (by decide +kernel) (goodCons p31 g7_31 (goodCons p43 g7_43 (goodNil 7)))

private theorem g8_1531 : Good 8 1531 :=
  goodBase (base_of_rev_prime p1531 ((show revbits 1531 = 1789 from by decide +kernel).symm ▸ p1789)) 8

private theorem g8_2843 : Good 8 2843 :=
  goodBase (base_of_rev_prime p2843 ((show revbits 2843 = 3469 from by decide +kernel).symm ▸ p3469)) 8

private theorem g8_4027 : Good 8 4027 :=
  goodFactors [53, 67] (by decide +kernel) (goodCons p53 g7_53 (goodCons p67 g7_67 (goodNil 7)))

private theorem g8_4073 : Good 8 4073 :=
  goodFactors [11, 13, 17] (by decide +kernel) (goodCons p11 g7_11 (goodCons p13 g7_13 (goodCons p17 g7_17 (goodNil 7))))

private theorem g8_4817 : Good 8 4817 :=
  goodBase (base_of_rev_prime p4817 ((show revbits 4817 = 4457 from by decide +kernel).symm ▸ p4457)) 8

private theorem g8_5479 : Good 8 5479 :=
  goodFactors [11, 11, 61] (by decide +kernel) (goodCons p11 g7_11 (goodCons p11 g7_11 (goodCons p61 g7_61 (goodNil 7))))

private theorem g8_6229 : Good 8 6229 :=
  goodBase (base_of_rev_prime p6229 ((show revbits 6229 = 5443 from by decide +kernel).symm ▸ p5443)) 8

private theorem g8_9587 : Good 8 9587 :=
  goodFactors [5, 5, 23, 23] (by decide +kernel) (goodCons p5 g7_5 (goodCons p5 g7_5 (goodCons p23 g7_23 (goodCons p23 g7_23 (goodNil 7)))))

private theorem g8_14699 : Good 8 14699 :=
  goodFactors [5, 41, 67] (by decide +kernel) (goodCons p5 g7_5 (goodCons p41 g7_41 (goodCons p67 g7_67 (goodNil 7))))

private theorem g8_16931 : Good 8 16931 :=
  goodBase (base_of_rev_prime p16931 ((show revbits 16931 = 25121 from by decide +kernel).symm ▸ p25121)) 8

private theorem g8_17419 : Good 8 17419 :=
  goodBase (base_of_rev_prime p17419 ((show revbits 17419 = 26641 from by decide +kernel).symm ▸ p26641)) 8

private theorem g8_23899 : Good 8 23899 :=
  goodBase (base_of_rev_prime p23899 ((show revbits 23899 = 27997 from by decide +kernel).symm ▸ p27997)) 8

private theorem g8_34781 : Good 8 34781 :=
  goodFactors [7, 6871] (by decide +kernel) (goodCons p7 g7_7 (goodCons p6871 g7_6871 (goodNil 7)))

private theorem g8_74869 : Good 8 74869 :=
  goodFactors [163, 547] (by decide +kernel) (goodCons p163 g7_163 (goodCons p547 g7_547 (goodNil 7)))

private theorem g8_91309 : Good 8 91309 :=
  goodFactors [137, 677] (by decide +kernel) (goodCons p137 g7_137 (goodCons p677 g7_677 (goodNil 7)))

private theorem g8_109547 : Good 8 109547 :=
  goodFactors [59, 1873] (by decide +kernel) (goodCons p59 g7_59 (goodCons p1873 g7_1873 (goodNil 7)))

private theorem g8_165551 : Good 8 165551 :=
  goodFactors [71, 3539] (by decide +kernel) (goodCons p71 g7_71 (goodCons p3539 g7_3539 (goodNil 7)))

private theorem g8_194933 : Good 8 194933 :=
  goodBase (base_of_rev_prime p194933 ((show revbits 194933 = 178813 from by decide +kernel).symm ▸ p178813)) 8

private theorem g8_229739 : Good 8 229739 :=
  goodFactors [5, 197, 223] (by decide +kernel) (goodCons p5 g7_5 (goodCons p197 g7_197 (goodCons p223 g7_223 (goodNil 7))))

private theorem g8_654509 : Good 8 654509 :=
  goodBase (base_of_rev_prime p654509 ((show revbits 654509 = 742393 from by decide +kernel).symm ▸ p742393)) 8

private theorem g8_49646287 : Good 8 49646287 :=
  goodFactors [7, 9112091] (by decide +kernel) (goodCons p7 g7_7 (goodCons p9112091 g7_9112091 (goodNil 7)))

private theorem g8_119883893 : Good 8 119883893 :=
  goodFactors [5, 18252859] (by decide +kernel) (goodCons p5 g7_5 (goodCons p18252859 g7_18252859 (goodNil 7)))

private theorem g8_177414967 : Good 8 177414967 :=
  goodFactors [7, 5783, 6133] (by decide +kernel) (goodCons p7 g7_7 (goodCons p5783 g7_5783 (goodCons p6133 g7_6133 (goodNil 7))))

private theorem g8_292072679 : Good 8 292072679 :=
  goodFactors [17, 28522177] (by decide +kernel) (goodCons p17 g7_17 (goodCons p28522177 g7_28522177 (goodNil 7)))

private theorem g8_304981837 : Good 8 304981837 :=
  goodFactors [7, 53596399] (by decide +kernel) (goodCons p7 g7_7 (goodCons p53596399 g7_53596399 (goodNil 7)))

private theorem g8_518364533 : Good 8 518364533 :=
  goodFactors [17, 1181, 18251] (by decide +kernel) (goodCons p17 g7_17 (goodCons p1181 g7_1181 (goodCons p18251 g7_18251 (goodNil 7))))

private theorem g8_753152893 : Good 8 753152893 :=
  goodFactors [5, 160052521] (by decide +kernel) (goodCons p5 g7_5 (goodCons p160052521 g7_160052521 (goodNil 7)))

private theorem g8_789437893 : Good 8 789437893 :=
  goodFactors [5, 137349337] (by decide +kernel) (goodCons p5 g7_5 (goodCons p137349337 g7_137349337 (goodNil 7)))

private theorem g8_880833917 : Good 8 880833917 :=
  goodFactors [11, 72706241] (by decide +kernel) (goodCons p11 g7_11 (goodCons p72706241 g7_72706241 (goodNil 7)))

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

private theorem g9_37 : Good 9 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 9

private theorem g9_41 : Good 9 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 9

private theorem g9_43 : Good 9 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 9

private theorem g9_53 : Good 9 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 9

private theorem g9_67 : Good 9 67 :=
  goodBase (base_of_rev_prime p67 ((show revbits 67 = 97 from by decide +kernel).symm ▸ p97)) 9

private theorem g9_71 : Good 9 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 9

private theorem g9_73 : Good 9 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 9

private theorem g9_83 : Good 9 83 :=
  goodBase (base_of_rev_prime p83 ((show revbits 83 = 101 from by decide +kernel).symm ▸ p101)) 9

private theorem g9_101 : Good 9 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 9

private theorem g9_103 : Good 9 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g8_5 (goodCons p23 g8_23 (goodNil 8)))

private theorem g9_137 : Good 9 137 :=
  goodFactors [5, 29] (by decide +kernel) (goodCons p5 g8_5 (goodCons p29 g8_29 (goodNil 8)))

private theorem g9_167 : Good 9 167 :=
  goodBase (base_of_rev_prime p167 ((show revbits 167 = 229 from by decide +kernel).symm ▸ p229)) 9

private theorem g9_199 : Good 9 199 :=
  goodBase (base_of_rev_prime p199 ((show revbits 199 = 227 from by decide +kernel).symm ▸ p227)) 9

private theorem g9_227 : Good 9 227 :=
  goodBase (base_of_rev_prime p227 ((show revbits 227 = 199 from by decide +kernel).symm ▸ p199)) 9

private theorem g9_241 : Good 9 241 :=
  goodFactors [11, 13] (by decide +kernel) (goodCons p11 g8_11 (goodCons p13 g8_13 (goodNil 8)))

private theorem g9_269 : Good 9 269 :=
  goodBase (base_of_rev_prime p269 ((show revbits 269 = 353 from by decide +kernel).symm ▸ p353)) 9

private theorem g9_277 : Good 9 277 :=
  goodBase (base_of_rev_prime p277 ((show revbits 277 = 337 from by decide +kernel).symm ▸ p337)) 9

private theorem g9_283 : Good 9 283 :=
  goodBase (base_of_rev_prime p283 ((show revbits 283 = 433 from by decide +kernel).symm ▸ p433)) 9

private theorem g9_307 : Good 9 307 :=
  goodBase (base_of_rev_prime p307 ((show revbits 307 = 409 from by decide +kernel).symm ▸ p409)) 9

private theorem g9_347 : Good 9 347 :=
  goodFactors [19, 23] (by decide +kernel) (goodCons p19 g8_19 (goodCons p23 g8_23 (goodNil 8)))

private theorem g9_353 : Good 9 353 :=
  goodBase (base_of_rev_prime p353 ((show revbits 353 = 269 from by decide +kernel).symm ▸ p269)) 9

private theorem g9_431 : Good 9 431 :=
  goodBase (base_of_rev_prime p431 ((show revbits 431 = 491 from by decide +kernel).symm ▸ p491)) 9

private theorem g9_449 : Good 9 449 :=
  goodBase (base_of_rev_prime p449 ((show revbits 449 = 263 from by decide +kernel).symm ▸ p263)) 9

private theorem g9_487 : Good 9 487 :=
  goodBase (base_of_rev_prime p487 ((show revbits 487 = 463 from by decide +kernel).symm ▸ p463)) 9

private theorem g9_557 : Good 9 557 :=
  goodFactors [7, 103] (by decide +kernel) (goodCons p7 g8_7 (goodCons p103 g8_103 (goodNil 8)))

private theorem g9_691 : Good 9 691 :=
  goodBase (base_of_rev_prime p691 ((show revbits 691 = 821 from by decide +kernel).symm ▸ p821)) 9

private theorem g9_1049 : Good 9 1049 :=
  goodBase (base_of_rev_prime p1049 ((show revbits 1049 = 1217 from by decide +kernel).symm ▸ p1217)) 9

private theorem g9_1193 : Good 9 1193 :=
  goodBase (base_of_rev_prime p1193 ((show revbits 1193 = 1193 from by decide +kernel).symm ▸ p1193)) 9

private theorem g9_1279 : Good 9 1279 :=
  goodFactors [13, 157] (by decide +kernel) (goodCons p13 g8_13 (goodCons p157 g8_157 (goodNil 8)))

private theorem g9_1301 : Good 9 1301 :=
  goodFactors [19, 71] (by decide +kernel) (goodCons p19 g8_19 (goodCons p71 g8_71 (goodNil 8)))

private theorem g9_1321 : Good 9 1321 :=
  goodFactors [29, 41] (by decide +kernel) (goodCons p29 g8_29 (goodCons p41 g8_41 (goodNil 8)))

private theorem g9_1567 : Good 9 1567 :=
  goodBase (base_of_rev_prime p1567 ((show revbits 1567 = 1987 from by decide +kernel).symm ▸ p1987)) 9

private theorem g9_1619 : Good 9 1619 :=
  goodBase (base_of_rev_prime p1619 ((show revbits 1619 = 1619 from by decide +kernel).symm ▸ p1619)) 9

private theorem g9_1867 : Good 9 1867 :=
  goodFactors [7, 241] (by decide +kernel) (goodCons p7 g8_7 (goodCons p241 g8_241 (goodNil 8)))

private theorem g9_1879 : Good 9 1879 :=
  goodBase (base_of_rev_prime p1879 ((show revbits 1879 = 1879 from by decide +kernel).symm ▸ p1879)) 9

private theorem g9_2131 : Good 9 2131 :=
  goodFactors [53, 61] (by decide +kernel) (goodCons p53 g8_53 (goodCons p61 g8_61 (goodNil 8)))

private theorem g9_2347 : Good 9 2347 :=
  goodFactors [19, 179] (by decide +kernel) (goodCons p19 g8_19 (goodCons p179 g8_179 (goodNil 8)))

private theorem g9_2657 : Good 9 2657 :=
  goodFactors [7, 307] (by decide +kernel) (goodCons p7 g8_7 (goodCons p307 g8_307 (goodNil 8)))

private theorem g9_2791 : Good 9 2791 :=
  goodBase (base_of_rev_prime p2791 ((show revbits 2791 = 3701 from by decide +kernel).symm ▸ p3701)) 9

private theorem g9_3833 : Good 9 3833 :=
  goodBase (base_of_rev_prime p3833 ((show revbits 3833 = 2551 from by decide +kernel).symm ▸ p2551)) 9

private theorem g9_4139 : Good 9 4139 :=
  goodFactors [5, 23, 59] (by decide +kernel) (goodCons p5 g8_5 (goodCons p23 g8_23 (goodCons p59 g8_59 (goodNil 8))))

private theorem g9_4217 : Good 9 4217 :=
  goodFactors [13, 389] (by decide +kernel) (goodCons p13 g8_13 (goodCons p389 g8_389 (goodNil 8)))

private theorem g9_5381 : Good 9 5381 :=
  goodFactors [53, 97] (by decide +kernel) (goodCons p53 g8_53 (goodCons p97 g8_97 (goodNil 8)))

private theorem g9_7547 : Good 9 7547 :=
  goodBase (base_of_rev_prime p7547 ((show revbits 7547 = 7127 from by decide +kernel).symm ▸ p7127)) 9

private theorem g9_8287 : Good 9 8287 :=
  goodBase (base_of_rev_prime p8287 ((show revbits 8287 = 16001 from by decide +kernel).symm ▸ p16001)) 9

private theorem g9_10357 : Good 9 10357 :=
  goodFactors [13, 857] (by decide +kernel) (goodCons p13 g8_13 (goodCons p857 g8_857 (goodNil 8)))

private theorem g9_14843 : Good 9 14843 :=
  goodFactors [11, 1301] (by decide +kernel) (goodCons p11 g8_11 (goodCons p1301 g8_1301 (goodNil 8)))

private theorem g9_22501 : Good 9 22501 :=
  goodBase (base_of_rev_prime p22501 ((show revbits 22501 = 21493 from by decide +kernel).symm ▸ p21493)) 9

private theorem g9_22777 : Good 9 22777 :=
  goodFactors [5, 4073] (by decide +kernel) (goodCons p5 g8_5 (goodCons p4073 g8_4073 (goodNil 8)))

private theorem g9_27953 : Good 9 27953 :=
  goodFactors [7, 31, 83] (by decide +kernel) (goodCons p7 g8_7 (goodCons p31 g8_31 (goodCons p83 g8_83 (goodNil 8))))

private theorem g9_47407 : Good 9 47407 :=
  goodFactors [13, 4817] (by decide +kernel) (goodCons p13 g8_13 (goodCons p4817 g8_4817 (goodNil 8)))

private theorem g9_80387 : Good 9 80387 :=
  goodFactors [149, 661] (by decide +kernel) (goodCons p149 g8_149 (goodCons p661 g8_661 (goodNil 8)))

private theorem g9_82997 : Good 9 82997 :=
  goodFactors [31, 2843] (by decide +kernel) (goodCons p31 g8_31 (goodCons p2843 g8_2843 (goodNil 8)))

private theorem g9_98389 : Good 9 98389 :=
  goodFactors [11, 41, 193] (by decide +kernel) (goodCons p11 g8_11 (goodCons p41 g8_41 (goodCons p193 g8_193 (goodNil 8))))

private theorem g9_204707 : Good 9 204707 :=
  goodFactors [37, 5479] (by decide +kernel) (goodCons p37 g8_37 (goodCons p5479 g8_5479 (goodNil 8)))

private theorem g9_213943 : Good 9 213943 :=
  goodFactors [7, 34781] (by decide +kernel) (goodCons p7 g8_7 (goodCons p34781 g8_34781 (goodNil 8)))

private theorem g9_276347 : Good 9 276347 :=
  goodFactors [5, 91309] (by decide +kernel) (goodCons p5 g8_5 (goodCons p91309 g8_91309 (goodNil 8)))

private theorem g9_337021 : Good 9 337021 :=
  goodFactors [23, 16931] (by decide +kernel) (goodCons p23 g8_23 (goodCons p16931 g8_16931 (goodNil 8)))

private theorem g9_427619 : Good 9 427619 :=
  goodFactors [17, 23899] (by decide +kernel) (goodCons p17 g8_17 (goodCons p23899 g8_23899 (goodNil 8)))

private theorem g9_434963 : Good 9 434963 :=
  goodFactors [17, 19, 19, 67] (by decide +kernel) (goodCons p17 g8_17 (goodCons p19 g8_19 (goodCons p19 g8_19 (goodCons p67 g8_67 (goodNil 8)))))

private theorem g9_314207653 : Good 9 314207653 :=
  goodFactors [7, 49646287] (by decide +kernel) (goodCons p7 g8_7 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_613783409 : Good 9 613783409 :=
  goodFactors [5, 119883893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p119883893 g8_119883893 (goodNil 8)))

private theorem g9_1083249581 : Good 9 1083249581 :=
  goodFactors [5, 304981837] (by decide +kernel) (goodCons p5 g8_5 (goodCons p304981837 g8_304981837 (goodNil 8)))

private theorem g9_1160682959 : Good 9 1160682959 :=
  goodFactors [7, 292072679] (by decide +kernel) (goodCons p7 g8_7 (goodCons p292072679 g8_292072679 (goodNil 8)))

private theorem g9_1269647593 : Good 9 1269647593 :=
  goodFactors [5, 1531, 165551] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1531 g8_1531 (goodCons p165551 g8_165551 (goodNil 8))))

private theorem g9_1919837519 : Good 9 1919837519 :=
  goodFactors [41, 49646287] (by decide +kernel) (goodCons p41 g8_41 (goodCons p49646287 g8_49646287 (goodNil 8)))

private theorem g9_2162519189 : Good 9 2162519189 :=
  goodFactors [17, 9587, 17419] (by decide +kernel) (goodCons p17 g8_17 (goodCons p9587 g8_9587 (goodCons p17419 g8_17419 (goodNil 8))))

private theorem g9_2390797831 : Good 9 2390797831 :=
  goodFactors [5, 753152893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p753152893 g8_753152893 (goodNil 8)))

private theorem g9_2603262679 : Good 9 2603262679 :=
  goodFactors [5, 789437893] (by decide +kernel) (goodCons p5 g8_5 (goodCons p789437893 g8_789437893 (goodNil 8)))

private theorem g9_2830751507 : Good 9 2830751507 :=
  goodFactors [19, 177414967] (by decide +kernel) (goodCons p19 g8_19 (goodCons p177414967 g8_177414967 (goodNil 8)))

private theorem g9_2950800319 : Good 9 2950800319 :=
  goodFactors [5, 1301, 654509] (by decide +kernel) (goodCons p5 g8_5 (goodCons p1301 g8_1301 (goodCons p654509 g8_654509 (goodNil 8))))

private theorem g9_3430081051 : Good 9 3430081051 :=
  goodFactors [7, 518364533] (by decide +kernel) (goodCons p7 g8_7 (goodCons p518364533 g8_518364533 (goodNil 8)))

private theorem g9_3541003183 : Good 9 3541003183 :=
  goodFactors [13, 1381, 229739] (by decide +kernel) (goodCons p13 g8_13 (goodCons p1381 g8_1381 (goodCons p229739 g8_229739 (goodNil 8))))

private theorem g9_4191088669 : Good 9 4191088669 :=
  goodFactors [7, 4027, 109547] (by decide +kernel) (goodCons p7 g8_7 (goodCons p4027 g8_4027 (goodCons p109547 g8_109547 (goodNil 8))))

private theorem g9_4651526567 : Good 9 4651526567 :=
  goodFactors [7, 14699, 74869] (by decide +kernel) (goodCons p7 g8_7 (goodCons p14699 g8_14699 (goodCons p74869 g8_74869 (goodNil 8))))

private theorem g9_4792287937 : Good 9 4792287937 :=
  goodFactors [5, 880833917] (by decide +kernel) (goodCons p5 g8_5 (goodCons p880833917 g8_880833917 (goodNil 8)))

private theorem g9_6337525549 : Good 9 6337525549 :=
  goodFactors [5, 6229, 194933] (by decide +kernel) (goodCons p5 g8_5 (goodCons p6229 g8_6229 (goodCons p194933 g8_194933 (goodNil 8))))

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

private theorem g10_1109 : Good 10 1109 :=
  goodBase (base_of_rev_prime p1109 ((show revbits 1109 = 1361 from by decide +kernel).symm ▸ p1361)) 10

private theorem g10_1789 : Good 10 1789 :=
  goodBase (base_of_rev_prime p1789 ((show revbits 1789 = 1531 from by decide +kernel).symm ▸ p1531)) 10

private theorem g10_1867 : Good 10 1867 :=
  goodFactors [7, 241] (by decide +kernel) (goodCons p7 g9_7 (goodCons p241 g9_241 (goodNil 9)))

private theorem g10_3089 : Good 10 3089 :=
  goodBase (base_of_rev_prime p3089 ((show revbits 3089 = 2179 from by decide +kernel).symm ▸ p2179)) 10

private theorem g10_3881 : Good 10 3881 :=
  goodBase (base_of_rev_prime p3881 ((show revbits 3881 = 2383 from by decide +kernel).symm ▸ p2383)) 10

private theorem g10_5417 : Good 10 5417 :=
  goodFactors [67, 71] (by decide +kernel) (goodCons p67 g9_67 (goodCons p71 g9_71 (goodNil 9)))

private theorem g10_5741 : Good 10 5741 :=
  goodFactors [13, 449] (by decide +kernel) (goodCons p13 g9_13 (goodCons p449 g9_449 (goodNil 9)))

private theorem g10_5807 : Good 10 5807 :=
  goodBase (base_of_rev_prime p5807 ((show revbits 5807 = 7853 from by decide +kernel).symm ▸ p7853)) 10

private theorem g10_6959 : Good 10 6959 :=
  goodFactors [5, 1567] (by decide +kernel) (goodCons p5 g9_5 (goodCons p1567 g9_1567 (goodNil 9)))

private theorem g10_6967 : Good 10 6967 :=
  goodFactors [11, 13, 53] (by decide +kernel) (goodCons p11 g9_11 (goodCons p13 g9_13 (goodCons p53 g9_53 (goodNil 9))))

private theorem g10_8863 : Good 10 8863 :=
  goodFactors [7, 43, 53] (by decide +kernel) (goodCons p7 g9_7 (goodCons p43 g9_43 (goodCons p53 g9_53 (goodNil 9))))

private theorem g10_9511 : Good 10 9511 :=
  goodBase (base_of_rev_prime p9511 ((show revbits 9511 = 14633 from by decide +kernel).symm ▸ p14633)) 10

private theorem g10_10151 : Good 10 10151 :=
  goodBase (base_of_rev_prime p10151 ((show revbits 10151 = 14713 from by decide +kernel).symm ▸ p14713)) 10

private theorem g10_17431 : Good 10 17431 :=
  goodFactors [43, 691] (by decide +kernel) (goodCons p43 g9_43 (goodCons p691 g9_691 (goodNil 9)))

private theorem g10_21757 : Good 10 21757 :=
  goodBase (base_of_rev_prime p21757 ((show revbits 21757 = 24469 from by decide +kernel).symm ▸ p24469)) 10

private theorem g10_22481 : Good 10 22481 :=
  goodBase (base_of_rev_prime p22481 ((show revbits 22481 = 17909 from by decide +kernel).symm ▸ p17909)) 10

private theorem g10_24527 : Good 10 24527 :=
  goodFactors [11, 17, 167] (by decide +kernel) (goodCons p11 g9_11 (goodCons p17 g9_17 (goodCons p167 g9_167 (goodNil 9))))

private theorem g10_42937 : Good 10 42937 :=
  goodFactors [83, 487] (by decide +kernel) (goodCons p83 g9_83 (goodCons p487 g9_487 (goodNil 9)))

private theorem g10_48023 : Good 10 48023 :=
  goodFactors [19, 23, 137] (by decide +kernel) (goodCons p19 g9_19 (goodCons p23 g9_23 (goodCons p137 g9_137 (goodNil 9))))

private theorem g10_50377 : Good 10 50377 :=
  goodFactors [7, 5381] (by decide +kernel) (goodCons p7 g9_7 (goodCons p5381 g9_5381 (goodNil 9)))

private theorem g10_50839 : Good 10 50839 :=
  goodBase (base_of_rev_prime p50839 ((show revbits 50839 = 59747 from by decide +kernel).symm ▸ p59747)) 10

private theorem g10_92413 : Good 10 92413 :=
  goodFactors [227, 431] (by decide +kernel) (goodCons p227 g9_227 (goodCons p431 g9_431 (goodNil 9)))

private theorem g10_115067 : Good 10 115067 :=
  goodFactors [11, 10357] (by decide +kernel) (goodCons p11 g9_11 (goodCons p10357 g9_10357 (goodNil 9)))

private theorem g10_117023 : Good 10 117023 :=
  goodBase (base_of_rev_prime p117023 ((show revbits 117023 = 127271 from by decide +kernel).symm ▸ p127271)) 10

private theorem g10_131063 : Good 10 131063 :=
  goodFactors [103, 1193] (by decide +kernel) (goodCons p103 g9_103 (goodCons p1193 g9_1193 (goodNil 9)))

private theorem g10_139133 : Good 10 139133 :=
  goodFactors [283, 691] (by decide +kernel) (goodCons p283 g9_283 (goodCons p691 g9_691 (goodNil 9)))

private theorem g10_151289 : Good 10 151289 :=
  goodFactors [11, 14843] (by decide +kernel) (goodCons p11 g9_11 (goodCons p14843 g9_14843 (goodNil 9)))

private theorem g10_156487 : Good 10 156487 :=
  goodBase (base_of_rev_prime p156487 ((show revbits 156487 = 232217 from by decide +kernel).symm ▸ p232217)) 10

private theorem g10_172433 : Good 10 172433 :=
  goodFactors [53, 2657] (by decide +kernel) (goodCons p53 g9_53 (goodCons p2657 g9_2657 (goodNil 9)))

private theorem g10_196177 : Good 10 196177 :=
  goodFactors [37, 3833] (by decide +kernel) (goodCons p37 g9_37 (goodCons p3833 g9_3833 (goodNil 9)))

private theorem g10_220903 : Good 10 220903 :=
  goodFactors [5, 47407] (by decide +kernel) (goodCons p5 g9_5 (goodCons p47407 g9_47407 (goodNil 9)))

private theorem g10_222361 : Good 10 222361 :=
  goodFactors [11, 53, 269] (by decide +kernel) (goodCons p11 g9_11 (goodCons p53 g9_53 (goodCons p269 g9_269 (goodNil 9))))

private theorem g10_232681 : Good 10 232681 :=
  goodBase (base_of_rev_prime p232681 ((show revbits 232681 = 154823 from by decide +kernel).symm ▸ p154823)) 10

private theorem g10_293863 : Good 10 293863 :=
  goodFactors [5, 73, 1301] (by decide +kernel) (goodCons p5 g9_5 (goodCons p73 g9_73 (goodCons p1301 g9_1301 (goodNil 9))))

private theorem g10_412667 : Good 10 412667 :=
  goodFactors [347, 1321] (by decide +kernel) (goodCons p347 g9_347 (goodCons p1321 g9_1321 (goodNil 9)))

private theorem g10_575893 : Good 10 575893 :=
  goodFactors [13, 23, 23, 101] (by decide +kernel) (goodCons p13 g9_13 (goodCons p23 g9_23 (goodCons p23 g9_23 (goodCons p101 g9_101 (goodNil 9)))))

private theorem g10_859051 : Good 10 859051 :=
  goodFactors [5, 167, 1049] (by decide +kernel) (goodCons p5 g9_5 (goodCons p167 g9_167 (goodCons p1049 g9_1049 (goodNil 9))))

private theorem g10_914897 : Good 10 914897 :=
  goodFactors [5, 41, 2791] (by decide +kernel) (goodCons p5 g9_5 (goodCons p41 g9_41 (goodCons p2791 g9_2791 (goodNil 9))))

private theorem g10_1158593 : Good 10 1158593 :=
  goodFactors [13, 82997] (by decide +kernel) (goodCons p13 g9_13 (goodCons p82997 g9_82997 (goodNil 9)))

private theorem g10_1431413 : Good 10 1431413 :=
  goodFactors [7, 204707] (by decide +kernel) (goodCons p7 g9_7 (goodCons p204707 g9_204707 (goodNil 9)))

private theorem g10_1910537 : Good 10 1910537 :=
  goodFactors [557, 2131] (by decide +kernel) (goodCons p557 g9_557 (goodCons p2131 g9_2131 (goodNil 9)))

private theorem g10_1915931 : Good 10 1915931 :=
  goodFactors [5, 277, 1279] (by decide +kernel) (goodCons p5 g9_5 (goodCons p277 g9_277 (goodCons p1279 g9_1279 (goodNil 9))))

private theorem g10_3132083 : Good 10 3132083 :=
  goodBase (base_of_rev_prime p3132083 ((show revbits 3132083 = 3364093 from by decide +kernel).symm ▸ p3364093)) 10

private theorem g10_3784723 : Good 10 3784723 :=
  goodBase (base_of_rev_prime p3784723 ((show revbits 3784723 = 3277031 from by decide +kernel).symm ▸ p3277031)) 10

private theorem g10_4926527 : Good 10 4926527 :=
  goodFactors [19, 434963] (by decide +kernel) (goodCons p19 g9_19 (goodCons p434963 g9_434963 (goodNil 9)))

private theorem g10_5245783 : Good 10 5245783 :=
  goodFactors [71, 307, 353] (by decide +kernel) (goodCons p71 g9_71 (goodCons p307 g9_307 (goodCons p353 g9_353 (goodNil 9))))

private theorem g10_6072673 : Good 10 6072673 :=
  goodFactors [1879, 2347] (by decide +kernel) (goodCons p1879 g9_1879 (goodCons p2347 g9_2347 (goodNil 9)))

private theorem g10_21472249 : Good 10 21472249 :=
  goodFactors [5, 13, 199, 1619] (by decide +kernel) (goodCons p5 g9_5 (goodCons p13 g9_13 (goodCons p199 g9_199 (goodCons p1619 g9_1619 (goodNil 9)))))

private theorem g10_5000971343 : Good 10 5000971343 :=
  goodFactors [7, 1160682959] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1160682959 g9_1160682959 (goodNil 9)))

private theorem g10_5184668353 : Good 10 5184668353 :=
  goodFactors [7, 1867, 337021] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1867 g9_1867 (goodCons p337021 g9_337021 (goodNil 9))))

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

private theorem g10_9932041099 : Good 10 9932041099 :=
  goodFactors [13, 1083249581] (by decide +kernel) (goodCons p13 g9_13 (goodCons p1083249581 g9_1083249581 (goodNil 9)))

private theorem g10_9974874643 : Good 10 9974874643 :=
  goodFactors [7, 1919837519] (by decide +kernel) (goodCons p7 g9_7 (goodCons p1919837519 g9_1919837519 (goodNil 9)))

private theorem g10_10505681237 : Good 10 10505681237 :=
  goodFactors [5, 8287, 276347] (by decide +kernel) (goodCons p5 g9_5 (goodCons p8287 g9_8287 (goodCons p276347 g9_276347 (goodNil 9))))

private theorem g10_11498507791 : Good 10 11498507791 :=
  goodFactors [5, 7547, 427619] (by decide +kernel) (goodCons p5 g9_5 (goodCons p7547 g9_7547 (goodCons p427619 g9_427619 (goodNil 9))))

private theorem g10_13430065543 : Good 10 13430065543 :=
  goodFactors [7, 2162519189] (by decide +kernel) (goodCons p7 g9_7 (goodCons p2162519189 g9_2162519189 (goodNil 9)))

private theorem g10_13720792963 : Good 10 13720792963 :=
  goodFactors [5, 2603262679] (by decide +kernel) (goodCons p5 g9_5 (goodCons p2603262679 g9_2603262679 (goodNil 9)))

private theorem g10_13875749749 : Good 10 13875749749 :=
  goodFactors [13, 4217, 213943] (by decide +kernel) (goodCons p13 g9_13 (goodCons p4217 g9_4217 (goodCons p213943 g9_213943 (goodNil 9))))

private theorem g10_15122166271 : Good 10 15122166271 :=
  goodFactors [5, 3430081051] (by decide +kernel) (goodCons p5 g9_5 (goodCons p3430081051 g9_3430081051 (goodNil 9)))

private theorem g10_15357721163 : Good 10 15357721163 :=
  goodFactors [23, 613783409] (by decide +kernel) (goodCons p23 g9_23 (goodCons p613783409 g9_613783409 (goodNil 9)))

private theorem g10_16830830411 : Good 10 16830830411 :=
  goodFactors [5, 2830751507] (by decide +kernel) (goodCons p5 g9_5 (goodCons p2830751507 g9_2830751507 (goodNil 9)))

private theorem g10_16904935141 : Good 10 16904935141 :=
  goodFactors [5, 27953, 80387] (by decide +kernel) (goodCons p5 g9_5 (goodCons p27953 g9_27953 (goodCons p80387 g9_80387 (goodNil 9))))

private theorem g10_17645551159 : Good 10 17645551159 :=
  goodFactors [5, 5, 1269647593] (by decide +kernel) (goodCons p5 g9_5 (goodCons p5 g9_5 (goodCons p1269647593 g9_1269647593 (goodNil 9))))

private theorem g10_18226014263 : Good 10 18226014263 :=
  goodFactors [5, 6337525549] (by decide +kernel) (goodCons p5 g9_5 (goodCons p6337525549 g9_6337525549 (goodNil 9)))

private theorem g10_18394809401 : Good 10 18394809401 :=
  goodFactors [5, 4191088669] (by decide +kernel) (goodCons p5 g9_5 (goodCons p4191088669 g9_4191088669 (goodNil 9)))

private theorem g10_18491185487 : Good 10 18491185487 :=
  goodFactors [7, 4651526567] (by decide +kernel) (goodCons p7 g9_7 (goodCons p4651526567 g9_4651526567 (goodNil 9)))

private theorem g10_19805418781 : Good 10 19805418781 :=
  goodFactors [7, 3541003183] (by decide +kernel) (goodCons p7 g9_7 (goodCons p3541003183 g9_3541003183 (goodNil 9)))

private theorem g10_20469612253 : Good 10 20469612253 :=
  goodFactors [41, 613783409] (by decide +kernel) (goodCons p41 g9_41 (goodCons p613783409 g9_613783409 (goodNil 9)))

private theorem g10_20987684761 : Good 10 20987684761 :=
  goodFactors [7, 2950800319] (by decide +kernel) (goodCons p7 g9_7 (goodCons p2950800319 g9_2950800319 (goodNil 9)))

private theorem g10_21970510157 : Good 10 21970510157 :=
  goodFactors [5, 4792287937] (by decide +kernel) (goodCons p5 g9_5 (goodCons p4792287937 g9_4792287937 (goodNil 9)))

private theorem g10_25856233373 : Good 10 25856233373 :=
  goodFactors [13, 1919837519] (by decide +kernel) (goodCons p13 g9_13 (goodCons p1919837519 g9_1919837519 (goodNil 9)))

private theorem g11_24602037893 : Good 11 24602037893 :=
  goodFactors [19, 3881, 293863] (by decide +kernel) (goodCons p19 g10_19 (goodCons p3881 g10_3881 (goodCons p293863 g10_293863 (goodNil 10))))

private theorem g11_29829037261 : Good 11 29829037261 :=
  goodFactors [5, 24527, 196177] (by decide +kernel) (goodCons p5 g10_5 (goodCons p24527 g10_24527 (goodCons p196177 g10_196177 (goodNil 10))))

private theorem g11_34450888357 : Good 11 34450888357 :=
  goodFactors [7, 6343504823] (by decide +kernel) (goodCons p7 g10_7 (goodCons p6343504823 g10_6343504823 (goodNil 10)))

private theorem g11_36349581127 : Good 11 36349581127 :=
  goodFactors [7, 9511, 914897] (by decide +kernel) (goodCons p7 g10_7 (goodCons p9511 g10_9511 (goodCons p914897 g10_914897 (goodNil 10))))

private theorem g11_40269441497 : Good 11 40269441497 :=
  goodFactors [5, 8353267733] (by decide +kernel) (goodCons p5 g10_5 (goodCons p8353267733 g10_8353267733 (goodNil 10)))

private theorem g11_44818396979 : Good 11 44818396979 :=
  goodFactors [11, 5000971343] (by decide +kernel) (goodCons p11 g10_11 (goodCons p5000971343 g10_5000971343 (goodNil 10)))

private theorem g11_48258771167 : Good 11 48258771167 :=
  goodFactors [13, 5184668353] (by decide +kernel) (goodCons p13 g10_13 (goodCons p5184668353 g10_5184668353 (goodNil 10)))

private theorem g11_48918041677 : Good 11 48918041677 :=
  goodFactors [7, 6831995627] (by decide +kernel) (goodCons p7 g10_7 (goodCons p6831995627 g10_6831995627 (goodNil 10)))

private theorem g11_49090754567 : Good 11 49090754567 :=
  goodFactors [11, 5469235559] (by decide +kernel) (goodCons p11 g10_11 (goodCons p5469235559 g10_5469235559 (goodNil 10)))

private theorem g11_56473465963 : Good 11 56473465963 :=
  goodFactors [5, 11498507791] (by decide +kernel) (goodCons p5 g10_5 (goodCons p11498507791 g10_11498507791 (goodNil 10)))

private theorem g11_62105301877 : Good 11 62105301877 :=
  goodFactors [5, 1789, 5245783] (by decide +kernel) (goodCons p5 g10_5 (goodCons p1789 g10_1789 (goodCons p5245783 g10_5245783 (goodNil 10))))

private theorem g11_63428488267 : Good 11 63428488267 :=
  goodFactors [5, 5, 10151, 222361] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5 g10_5 (goodCons p10151 g10_10151 (goodCons p222361 g10_222361 (goodNil 10)))))

private theorem g11_63780028189 : Good 11 63780028189 :=
  goodFactors [5, 9932041099] (by decide +kernel) (goodCons p5 g10_5 (goodCons p9932041099 g10_9932041099 (goodNil 10)))

private theorem g11_64884541951 : Good 11 64884541951 :=
  goodFactors [5, 13720792963] (by decide +kernel) (goodCons p5 g10_5 (goodCons p13720792963 g10_13720792963 (goodNil 10)))

private theorem g11_67194311581 : Good 11 67194311581 :=
  goodFactors [5, 9974874643] (by decide +kernel) (goodCons p5 g10_5 (goodCons p9974874643 g10_9974874643 (goodNil 10)))

private theorem g11_69472598323 : Good 11 69472598323 :=
  goodFactors [5, 21970510157] (by decide +kernel) (goodCons p5 g10_5 (goodCons p21970510157 g10_21970510157 (goodNil 10)))

private theorem g11_69579818423 : Good 11 69579818423 :=
  goodFactors [7, 18226014263] (by decide +kernel) (goodCons p7 g10_7 (goodCons p18226014263 g10_18226014263 (goodNil 10)))

private theorem g11_69860225623 : Good 11 69860225623 :=
  goodFactors [23, 5469235559] (by decide +kernel) (goodCons p23 g10_23 (goodCons p5469235559 g10_5469235559 (goodNil 10)))

private theorem g11_72052876219 : Good 11 72052876219 :=
  goodFactors [5, 1109, 21472249] (by decide +kernel) (goodCons p5 g10_5 (goodCons p1109 g10_1109 (goodCons p21472249 g10_21472249 (goodNil 10))))

private theorem g11_72197624423 : Good 11 72197624423 :=
  goodFactors [5, 42937, 575893] (by decide +kernel) (goodCons p5 g10_5 (goodCons p42937 g10_42937 (goodCons p575893 g10_575893 (goodNil 10))))

private theorem g11_73249878799 : Good 11 73249878799 :=
  goodFactors [5, 25856233373] (by decide +kernel) (goodCons p5 g10_5 (goodCons p25856233373 g10_25856233373 (goodNil 10)))

private theorem g11_73856699933 : Good 11 73856699933 :=
  goodFactors [5, 19805418781] (by decide +kernel) (goodCons p5 g10_5 (goodCons p19805418781 g10_19805418781 (goodNil 10)))

private theorem g11_74031163477 : Good 11 74031163477 :=
  goodFactors [19, 21757, 220903] (by decide +kernel) (goodCons p19 g10_19 (goodCons p21757 g10_21757 (goodCons p220903 g10_220903 (goodNil 10))))

private theorem g11_74287072637 : Good 11 74287072637 :=
  goodFactors [5, 20469612253] (by decide +kernel) (goodCons p5 g10_5 (goodCons p20469612253 g10_20469612253 (goodNil 10)))

private theorem g11_74846438963 : Good 11 74846438963 :=
  goodFactors [11, 9974874643] (by decide +kernel) (goodCons p11 g10_11 (goodCons p9974874643 g10_9974874643 (goodNil 10)))

private theorem g11_74929712849 : Good 11 74929712849 :=
  goodFactors [5, 17431, 859051] (by decide +kernel) (goodCons p5 g10_5 (goodCons p17431 g10_17431 (goodCons p859051 g10_859051 (goodNil 10))))

private theorem g11_75840739573 : Good 11 75840739573 :=
  goodFactors [7, 13430065543] (by decide +kernel) (goodCons p7 g10_7 (goodCons p13430065543 g10_13430065543 (goodNil 10)))

private theorem g11_76822617467 : Good 11 76822617467 :=
  goodFactors [13, 1867, 4926527] (by decide +kernel) (goodCons p13 g10_13 (goodCons p1867 g10_1867 (goodCons p4926527 g10_4926527 (goodNil 10))))

private theorem g11_79754631311 : Good 11 79754631311 :=
  goodFactors [7, 18491185487] (by decide +kernel) (goodCons p7 g10_7 (goodCons p18491185487 g10_18491185487 (goodNil 10)))

private theorem g11_80855255471 : Good 11 80855255471 :=
  goodFactors [5, 6967, 3784723] (by decide +kernel) (goodCons p5 g10_5 (goodCons p6967 g10_6967 (goodCons p3784723 g10_3784723 (goodNil 10))))

private theorem g11_83571090553 : Good 11 83571090553 :=
  goodFactors [5, 8863, 1915931] (by decide +kernel) (goodCons p5 g10_5 (goodCons p8863 g10_8863 (goodCons p1915931 g10_1915931 (goodNil 10))))

private theorem g11_84985056953 : Good 11 84985056953 :=
  goodFactors [5, 16904935141] (by decide +kernel) (goodCons p5 g10_5 (goodCons p16904935141 g10_16904935141 (goodNil 10)))

private theorem g11_85065252071 : Good 11 85065252071 :=
  goodFactors [5, 11, 10151, 222361] (by decide +kernel) (goodCons p5 g10_5 (goodCons p11 g10_11 (goodCons p10151 g10_10151 (goodCons p222361 g10_222361 (goodNil 10)))))

private theorem g11_85466406281 : Good 11 85466406281 :=
  goodFactors [5, 7, 5417, 412667] (by decide +kernel) (goodCons p5 g10_5 (goodCons p7 g10_7 (goodCons p5417 g10_5417 (goodCons p412667 g10_412667 (goodNil 10)))))

private theorem g11_85751878819 : Good 11 85751878819 :=
  goodFactors [7, 15122166271] (by decide +kernel) (goodCons p7 g10_7 (goodCons p15122166271 g10_15122166271 (goodNil 10)))

private theorem g11_86189402699 : Good 11 86189402699 :=
  goodFactors [13, 50377, 172433] (by decide +kernel) (goodCons p13 g10_13 (goodCons p50377 g10_50377 (goodCons p172433 g10_172433 (goodNil 10))))

private theorem g11_87607758631 : Good 11 87607758631 :=
  goodFactors [11, 48023, 232681] (by decide +kernel) (goodCons p11 g10_11 (goodCons p48023 g10_48023 (goodCons p232681 g10_232681 (goodNil 10))))

private theorem g11_92301085007 : Good 11 92301085007 :=
  goodFactors [5, 22481, 1158593] (by decide +kernel) (goodCons p5 g10_5 (goodCons p22481 g10_22481 (goodCons p1158593 g10_1158593 (goodNil 10))))

private theorem g11_92676148597 : Good 11 92676148597 :=
  goodFactors [5, 3089, 6072673] (by decide +kernel) (goodCons p5 g10_5 (goodCons p3089 g10_3089 (goodCons p6072673 g10_6072673 (goodNil 10))))

private theorem g11_94543264787 : Good 11 94543264787 :=
  goodFactors [7, 15357721163] (by decide +kernel) (goodCons p7 g10_7 (goodCons p15357721163 g10_15357721163 (goodNil 10)))

private theorem g11_94903422683 : Good 11 94903422683 :=
  goodFactors [7, 16830830411] (by decide +kernel) (goodCons p7 g10_7 (goodCons p16830830411 g10_16830830411 (goodNil 10)))

private theorem g11_97208699591 : Good 11 97208699591 :=
  goodFactors [11, 5807, 1910537] (by decide +kernel) (goodCons p11 g10_11 (goodCons p5807 g10_5807 (goodCons p1910537 g10_1910537 (goodNil 10))))

private theorem g11_99138996949 : Good 11 99138996949 :=
  goodFactors [5, 18394809401] (by decide +kernel) (goodCons p5 g10_5 (goodCons p18394809401 g10_18394809401 (goodNil 10)))

private theorem g11_100047338653 : Good 11 100047338653 :=
  goodFactors [17, 50839, 115067] (by decide +kernel) (goodCons p17 g10_17 (goodCons p50839 g10_50839 (goodCons p115067 g10_115067 (goodNil 10))))

private theorem g11_100065118081 : Good 11 100065118081 :=
  goodFactors [7, 6959, 1431413] (by decide +kernel) (goodCons p7 g10_7 (goodCons p6959 g10_6959 (goodCons p1431413 g10_1431413 (goodNil 10))))

private theorem g11_100936008631 : Good 11 100936008631 :=
  goodFactors [7, 131063, 139133] (by decide +kernel) (goodCons p7 g10_7 (goodCons p131063 g10_131063 (goodCons p139133 g10_139133 (goodNil 10))))

private theorem g11_102767341909 : Good 11 102767341909 :=
  goodFactors [5, 117023, 156487] (by decide +kernel) (goodCons p5 g10_5 (goodCons p117023 g10_117023 (goodCons p156487 g10_156487 (goodNil 10))))

private theorem g11_102883225283 : Good 11 102883225283 :=
  goodFactors [5, 20987684761] (by decide +kernel) (goodCons p5 g10_5 (goodCons p20987684761 g10_20987684761 (goodNil 10)))

private theorem g11_107599148999 : Good 11 107599148999 :=
  goodFactors [13, 9412839071] (by decide +kernel) (goodCons p13 g10_13 (goodCons p9412839071 g10_9412839071 (goodNil 10)))

private theorem g11_107673906917 : Good 11 107673906917 :=
  goodFactors [5, 5741, 3132083] (by decide +kernel) (goodCons p5 g10_5 (goodCons p5741 g10_5741 (goodCons p3132083 g10_3132083 (goodNil 10))))

private theorem g11_107871365669 : Good 11 107871365669 :=
  goodFactors [5, 17645551159] (by decide +kernel) (goodCons p5 g10_5 (goodCons p17645551159 g10_17645551159 (goodNil 10)))

private theorem g11_108026090093 : Good 11 108026090093 :=
  goodFactors [7, 92413, 151289] (by decide +kernel) (goodCons p7 g10_7 (goodCons p92413 g10_92413 (goodCons p151289 g10_151289 (goodNil 10))))

private theorem g11_108741418769 : Good 11 108741418769 :=
  goodFactors [7, 10505681237] (by decide +kernel) (goodCons p7 g10_7 (goodCons p10505681237 g10_10505681237 (goodNil 10)))

private theorem g11_109587912493 : Good 11 109587912493 :=
  goodFactors [7, 13875749749] (by decide +kernel) (goodCons p7 g10_7 (goodCons p13875749749 g10_13875749749 (goodNil 10)))

private theorem g11_114001505621 : Good 11 114001505621 :=
  goodFactors [41, 5417, 412667] (by decide +kernel) (goodCons p41 g10_41 (goodCons p5417 g10_5417 (goodCons p412667 g10_412667 (goodNil 10))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Index12.leaf p = true) : Good 11 p := by
  have hmem : p ∈ A235146Index12.candidates := List.contains_iff_mem.mp h
  simp only [A235146Index12.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (Nat.dvd_prime hp).mp (show 92413 ∣ 13981070357 from ⟨151289, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1097 ∣ 23651784031 from ⟨21560423, rfl⟩)
    omega
  · exact g11_24602037893
  · have h := (Nat.dvd_prime hp).mp (show 10487 ∣ 25906382171 from ⟨2470333, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1823 ∣ 26742478447 from ⟨14669489, rfl⟩)
    omega
  · exact g11_29829037261
  · exact g11_34450888357
  · exact g11_36349581127
  · have h := (Nat.dvd_prime hp).mp (show 2083 ∣ 37817712781 from ⟨18155407, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3593 ∣ 39572551063 from ⟨11013791, rfl⟩)
    omega
  · exact g11_40269441497
  · have h := (Nat.dvd_prime hp).mp (show 23827 ∣ 42125159093 from ⟨1767959, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 9941 ∣ 43925571007 from ⟨4418627, rfl⟩)
    omega
  · exact g11_44818396979
  · exact g11_48258771167
  · exact g11_48918041677
  · exact g11_49090754567
  · have h := (Nat.dvd_prime hp).mp (show 38447 ∣ 50021738479 from ⟨1301057, rfl⟩)
    omega
  · exact g11_56473465963
  · have h := (Nat.dvd_prime hp).mp (show 25741 ∣ 60143305939 from ⟨2336479, rfl⟩)
    omega
  · exact g11_62105301877
  · exact g11_63428488267
  · exact g11_63780028189
  · exact g11_64884541951
  · exact g11_67194311581
  · have h := (Nat.dvd_prime hp).mp (show 4993 ∣ 68776712611 from ⟨13774627, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 10667 ∣ 69096953879 from ⟨6477637, rfl⟩)
    omega
  · exact g11_69472598323
  · have h := (Nat.dvd_prime hp).mp (show 15937 ∣ 69547904599 from ⟨4363927, rfl⟩)
    omega
  · exact g11_69579818423
  · have h := (Nat.dvd_prime hp).mp (show 132707 ∣ 69684578407 from ⟨525101, rfl⟩)
    omega
  · exact g11_69860225623
  · have h := (Nat.dvd_prime hp).mp (show 1061 ∣ 71374521451 from ⟨67270991, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 19813 ∣ 71902981853 from ⟨3629081, rfl⟩)
    omega
  · exact g11_72052876219
  · have h := (Nat.dvd_prime hp).mp (show 25189 ∣ 72150641119 from ⟨2864371, rfl⟩)
    omega
  · exact g11_72197624423
  · exact g11_73249878799
  · have h := (Nat.dvd_prime hp).mp (show 4973 ∣ 73807122637 from ⟨14841569, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3301 ∣ 73809670091 from ⟨22359791, rfl⟩)
    omega
  · exact g11_73856699933
  · exact g11_74031163477
  · exact g11_74287072637
  · exact g11_74846438963
  · have h := (Nat.dvd_prime hp).mp (show 94079 ∣ 74874747809 from ⟨795871, rfl⟩)
    omega
  · exact g11_74929712849
  · have h := (Nat.dvd_prime hp).mp (show 4583 ∣ 75300326131 from ⟨16430357, rfl⟩)
    omega
  · exact g11_75840739573
  · exact g11_76822617467
  · have h := (Nat.dvd_prime hp).mp (show 72883 ∣ 77193081971 from ⟨1059137, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3727 ∣ 78399431491 from ⟨21035533, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4637 ∣ 79751155553 from ⟨17198869, rfl⟩)
    omega
  · exact g11_79754631311
  · have h := (Nat.dvd_prime hp).mp (show 249397 ∣ 80613340501 from ⟨323233, rfl⟩)
    omega
  · exact g11_80855255471
  · have h := (Nat.dvd_prime hp).mp (show 1249 ∣ 80938438657 from ⟨64802593, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3023 ∣ 81939191911 from ⟨27105257, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 208213 ∣ 82019056747 from ⟨393919, rfl⟩)
    omega
  · exact g11_83571090553
  · exact g11_84985056953
  · exact g11_85065252071
  · exact g11_85466406281
  · have h := (Nat.dvd_prime hp).mp (show 28181 ∣ 85614526163 from ⟨3038023, rfl⟩)
    omega
  · exact g11_85751878819
  · exact g11_86189402699
  · exact g11_87607758631
  · have h := (Nat.dvd_prime hp).mp (show 58337 ∣ 88668681443 from ⟨1519939, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1049 ∣ 88772975063 from ⟨84626287, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 18691 ∣ 89448079493 from ⟨4785623, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 9619 ∣ 90802984859 from ⟨9439961, rfl⟩)
    omega
  · exact g11_92301085007
  · exact g11_92676148597
  · have h := (Nat.dvd_prime hp).mp (show 2927 ∣ 93188570317 from ⟨31837571, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 99907 ∣ 93680695853 from ⟨937679, rfl⟩)
    omega
  · exact g11_94543264787
  · exact g11_94903422683
  · have h := (Nat.dvd_prime hp).mp (show 1009 ∣ 95776629961 from ⟨94922329, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 170383 ∣ 95947949173 from ⟨563131, rfl⟩)
    omega
  · exact g11_97208699591
  · have h := (Nat.dvd_prime hp).mp (show 3209 ∣ 97338690061 from ⟨30333029, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1277 ∣ 97805712217 from ⟨76590221, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 255181 ∣ 98839001549 from ⟨387329, rfl⟩)
    omega
  · exact g11_99138996949
  · have h := (Nat.dvd_prime hp).mp (show 79631 ∣ 99905610017 from ⟨1254607, rfl⟩)
    omega
  · exact g11_100047338653
  · exact g11_100065118081
  · have h := (Nat.dvd_prime hp).mp (show 101111 ∣ 100090688899 from ⟨989909, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 3637 ∣ 100682841869 from ⟨27682937, rfl⟩)
    omega
  · exact g11_100936008631
  · have h := (Nat.dvd_prime hp).mp (show 2741 ∣ 101472102323 from ⟨37020103, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 64717 ∣ 102601878781 from ⟨1585393, rfl⟩)
    omega
  · exact g11_102767341909
  · exact g11_102883225283
  · have h := (Nat.dvd_prime hp).mp (show 20177 ∣ 103193511101 from ⟨5114413, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 9829 ∣ 104807049647 from ⟨10663043, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 32749 ∣ 104808491393 from ⟨3200357, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 36061 ∣ 104851793003 from ⟨2907623, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 53959 ∣ 105733793639 from ⟨1959521, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 16301 ∣ 106751059643 from ⟨6548743, rfl⟩)
    omega
  · exact g11_107599148999
  · exact g11_107673906917
  · have h := (Nat.dvd_prime hp).mp (show 5351 ∣ 107679088021 from ⟨20123171, rfl⟩)
    omega
  · exact g11_107871365669
  · have h := (Nat.dvd_prime hp).mp (show 69593 ∣ 107911114579 from ⟨1550603, rfl⟩)
    omega
  · exact g11_108026090093
  · exact g11_108741418769
  · exact g11_109587912493
  · have h := (Nat.dvd_prime hp).mp (show 2789 ∣ 110344534277 from ⟨39564193, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1427 ∣ 111743185709 from ⟨78306367, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 64747 ∣ 112753727897 from ⟨1741451, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2281 ∣ 113106142729 from ⟨49586209, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6089 ∣ 113842909343 from ⟨18696487, rfl⟩)
    omega
  · exact g11_114001505621
  · have h := (Nat.dvd_prime hp).mp (show 1409 ∣ 114772719967 from ⟨81456863, rfl⟩)
    omega

end A235146Index12Leaves

namespace A235146Index12

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 10 19 1 0 ∧ edgeBlock 10 19 0 2 ∧ edgeBlock 9 139 0 0 ∧ edgeBlock 8 719 0 0 ∧ edgeBlock 7 4793 1 0 ∧ edgeBlock 7 4793 0 2 ∧ edgeBlock 6 53171 5 0 ∧ edgeBlock 6 53171 5 32 := by
  have b0 : edgeBlock 10 19 1 0 := by decide +kernel
  have b1 : edgeBlock 10 19 0 2 := by decide +kernel
  have b2 : edgeBlock 9 139 0 0 := by decide +kernel
  have b3 : edgeBlock 8 719 0 0 := by decide +kernel
  have b4 : edgeBlock 6 23773 4 0 := by decide +kernel
  have b5 : edgeBlock 6 23773 4 16 := by decide +kernel
  have b6 : edgeBlock 6 23773 5 0 := joinBlocks b4 b5
  have b7 : edgeBlock 6 23773 5 32 := by decide +kernel
  have b8 : edgeBlock 6 23773 6 0 := joinBlocks b6 b7
  have b9 : edgeBlock 6 23773 6 64 := by decide +kernel
  have b10 : edgeBlock 6 23773 7 0 := joinBlocks b8 b9
  have b11 : edgeBlock 6 23773 7 128 := by decide +kernel
  have b12 : edgeBlock 6 23773 8 0 := joinBlocks b10 b11
  have b13 : edgeBlock 6 23773 8 256 := by decide +kernel
  have b14 : edgeBlock 6 23773 9 0 := joinBlocks b12 b13
  have b15 : edgeBlock 6 23773 9 512 := by decide +kernel
  have b16 : edgeBlock 6 23773 10 0 := joinBlocks b14 b15
  have b17 : passed 7 23773 := fromEdges (by decide +kernel) b16
  have b18 : edgeBlock 7 4793 0 0 := fromChild (p := 23773) (by decide +kernel) b17
  have b19 : edgeBlock 7 4793 0 1 := by decide +kernel
  have b20 : edgeBlock 7 4793 1 0 := joinBlocks b18 b19
  have b21 : edgeBlock 7 4793 0 2 := by decide +kernel
  have b22 : edgeBlock 6 53171 2 0 := by decide +kernel
  have b23 : edgeBlock 6 53171 1 4 := by decide +kernel
  have b24 : edgeBlock 6 53171 1 6 := by decide +kernel
  have b25 : edgeBlock 6 53171 2 4 := joinBlocks b23 b24
  have b26 : edgeBlock 6 53171 3 0 := joinBlocks b22 b25
  have b27 : edgeBlock 6 53171 3 8 := by decide +kernel
  have b28 : edgeBlock 6 53171 4 0 := joinBlocks b26 b27
  have b29 : edgeBlock 6 53171 4 16 := by decide +kernel
  have b30 : edgeBlock 6 53171 5 0 := joinBlocks b28 b29
  have b31 : edgeBlock 6 53171 5 32 := by decide +kernel
  exact ⟨b0, b1, b2, b3, b20, b21, b30, b31⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 7 4793 8 0 ∧ edgeBlock 7 4793 8 256 := by
  have b32 : edgeBlock 6 53171 6 0 := joinBlocks grp0.2.2.2.2.2.2.1 grp0.2.2.2.2.2.2.2
  have b33 : edgeBlock 6 53171 6 64 := by decide +kernel
  have b34 : edgeBlock 6 53171 7 0 := joinBlocks b32 b33
  have b35 : edgeBlock 6 53171 7 128 := by decide +kernel
  have b36 : edgeBlock 6 53171 8 0 := joinBlocks b34 b35
  have b37 : edgeBlock 6 53171 8 256 := by decide +kernel
  have b38 : edgeBlock 6 53171 9 0 := joinBlocks b36 b37
  have b39 : passed 7 53171 := fromEdges (by decide +kernel) b38
  have b40 : edgeBlock 7 4793 0 3 := fromChild (p := 53171) (by decide +kernel) b39
  have b41 : edgeBlock 7 4793 1 2 := joinBlocks grp0.2.2.2.2.2.1 b40
  have b42 : edgeBlock 7 4793 2 0 := joinBlocks grp0.2.2.2.2.1 b41
  have b43 : edgeBlock 6 42703 8 0 := by decide +kernel
  have b44 : edgeBlock 6 42703 8 256 := by decide +kernel
  have b45 : edgeBlock 6 42703 9 0 := joinBlocks b43 b44
  have b46 : passed 7 42703 := fromEdges (by decide +kernel) b45
  have b47 : edgeBlock 7 4793 0 4 := fromChild (p := 42703) (by decide +kernel) b46
  have b48 : edgeBlock 7 4793 0 5 := by decide +kernel
  have b49 : edgeBlock 7 4793 1 4 := joinBlocks b47 b48
  have b50 : edgeBlock 7 4793 1 6 := by decide +kernel
  have b51 : edgeBlock 7 4793 2 4 := joinBlocks b49 b50
  have b52 : edgeBlock 7 4793 3 0 := joinBlocks b42 b51
  have b53 : edgeBlock 7 4793 3 8 := by decide +kernel
  have b54 : edgeBlock 7 4793 4 0 := joinBlocks b52 b53
  have b55 : edgeBlock 7 4793 4 16 := by decide +kernel
  have b56 : edgeBlock 7 4793 5 0 := joinBlocks b54 b55
  have b57 : edgeBlock 7 4793 5 32 := by decide +kernel
  have b58 : edgeBlock 7 4793 6 0 := joinBlocks b56 b57
  have b59 : edgeBlock 7 4793 6 64 := by decide +kernel
  have b60 : edgeBlock 7 4793 7 0 := joinBlocks b58 b59
  have b61 : edgeBlock 7 4793 7 128 := by decide +kernel
  have b62 : edgeBlock 7 4793 8 0 := joinBlocks b60 b61
  have b63 : edgeBlock 7 4793 8 256 := by decide +kernel
  exact ⟨b62, b63⟩

set_option maxHeartbeats 0 in
private theorem grp2 : edgeBlock 8 719 11 0 := by
  have b64 : edgeBlock 7 4793 9 0 := joinBlocks grp1.1 grp1.2
  have b65 : edgeBlock 7 4793 9 512 := by decide +kernel
  have b66 : edgeBlock 7 4793 10 0 := joinBlocks b64 b65
  have b67 : passed 8 4793 := fromEdges (by decide +kernel) b66
  have b68 : edgeBlock 8 719 0 1 := fromChild (p := 4793) (by decide +kernel) b67
  have b69 : edgeBlock 8 719 1 0 := joinBlocks grp0.2.2.2.1 b68
  have b70 : edgeBlock 8 719 1 2 := by decide +kernel
  have b71 : edgeBlock 8 719 2 0 := joinBlocks b69 b70
  have b72 : edgeBlock 8 719 2 4 := by decide +kernel
  have b73 : edgeBlock 8 719 3 0 := joinBlocks b71 b72
  have b74 : edgeBlock 8 719 3 8 := by decide +kernel
  have b75 : edgeBlock 8 719 4 0 := joinBlocks b73 b74
  have b76 : edgeBlock 8 719 2 16 := by decide +kernel
  have b77 : edgeBlock 8 719 2 20 := by decide +kernel
  have b78 : edgeBlock 8 719 3 16 := joinBlocks b76 b77
  have b79 : edgeBlock 8 719 3 24 := by decide +kernel
  have b80 : edgeBlock 8 719 4 16 := joinBlocks b78 b79
  have b81 : edgeBlock 8 719 5 0 := joinBlocks b75 b80
  have b82 : edgeBlock 8 719 5 32 := by decide +kernel
  have b83 : edgeBlock 8 719 6 0 := joinBlocks b81 b82
  have b84 : edgeBlock 8 719 5 64 := by decide +kernel
  have b85 : edgeBlock 8 719 5 96 := by decide +kernel
  have b86 : edgeBlock 8 719 6 64 := joinBlocks b84 b85
  have b87 : edgeBlock 8 719 7 0 := joinBlocks b83 b86
  have b88 : edgeBlock 8 719 7 128 := by decide +kernel
  have b89 : edgeBlock 8 719 8 0 := joinBlocks b87 b88
  have b90 : edgeBlock 8 719 8 256 := by decide +kernel
  have b91 : edgeBlock 8 719 9 0 := joinBlocks b89 b90
  have b92 : edgeBlock 8 719 9 512 := by decide +kernel
  have b93 : edgeBlock 8 719 10 0 := joinBlocks b91 b92
  have b94 : edgeBlock 8 719 10 1024 := by decide +kernel
  have b95 : edgeBlock 8 719 11 0 := joinBlocks b93 b94
  exact b95

set_option maxHeartbeats 0 in
private theorem grp3 : edgeBlock 9 139 2 0 ∧ edgeBlock 9 139 1 4 ∧ edgeBlock 9 139 0 6 ∧ edgeBlock 7 10037 0 0 := by
  have b96 : passed 9 719 := fromEdges (by decide +kernel) grp2
  have b97 : edgeBlock 9 139 0 1 := fromChild (p := 719) (by decide +kernel) b96
  have b98 : edgeBlock 9 139 1 0 := joinBlocks grp0.2.2.1 b97
  have b99 : edgeBlock 9 139 0 2 := by decide +kernel
  have b100 : edgeBlock 8 1277 2 0 := by decide +kernel
  have b101 : edgeBlock 8 1277 2 4 := by decide +kernel
  have b102 : edgeBlock 8 1277 3 0 := joinBlocks b100 b101
  have b103 : edgeBlock 8 1277 3 8 := by decide +kernel
  have b104 : edgeBlock 8 1277 4 0 := joinBlocks b102 b103
  have b105 : edgeBlock 8 1277 4 16 := by decide +kernel
  have b106 : edgeBlock 8 1277 5 0 := joinBlocks b104 b105
  have b107 : edgeBlock 8 1277 5 32 := by decide +kernel
  have b108 : edgeBlock 8 1277 6 0 := joinBlocks b106 b107
  have b109 : edgeBlock 8 1277 6 64 := by decide +kernel
  have b110 : edgeBlock 8 1277 7 0 := joinBlocks b108 b109
  have b111 : edgeBlock 8 1277 7 128 := by decide +kernel
  have b112 : edgeBlock 8 1277 8 0 := joinBlocks b110 b111
  have b113 : edgeBlock 8 1277 8 256 := by decide +kernel
  have b114 : edgeBlock 8 1277 9 0 := joinBlocks b112 b113
  have b115 : edgeBlock 8 1277 9 512 := by decide +kernel
  have b116 : edgeBlock 8 1277 10 0 := joinBlocks b114 b115
  have b117 : passed 9 1277 := fromEdges (by decide +kernel) b116
  have b118 : edgeBlock 9 139 0 3 := fromChild (p := 1277) (by decide +kernel) b117
  have b119 : edgeBlock 9 139 1 2 := joinBlocks b99 b118
  have b120 : edgeBlock 9 139 2 0 := joinBlocks b98 b119
  have b121 : edgeBlock 9 139 1 4 := by decide +kernel
  have b122 : edgeBlock 9 139 0 6 := by decide +kernel
  have b123 : edgeBlock 6 36899 8 0 := by decide +kernel
  have b124 : edgeBlock 6 36899 8 256 := by decide +kernel
  have b125 : edgeBlock 6 36899 9 0 := joinBlocks b123 b124
  have b126 : passed 7 36899 := fromEdges (by decide +kernel) b125
  have b127 : edgeBlock 7 10037 0 0 := fromChild (p := 36899) (by decide +kernel) b126
  exact ⟨b120, b121, b122, b127⟩

set_option maxHeartbeats 0 in
private theorem grp4 : edgeBlock 8 2213 2 0 ∧ edgeBlock 8 2213 0 4 ∧ edgeBlock 8 2213 0 5 := by
  have b128 : edgeBlock 7 10037 0 1 := by decide +kernel
  have b129 : edgeBlock 7 10037 1 0 := joinBlocks grp3.2.2.2 b128
  have b130 : edgeBlock 7 10037 1 2 := by decide +kernel
  have b131 : edgeBlock 7 10037 2 0 := joinBlocks b129 b130
  have b132 : edgeBlock 7 10037 2 4 := by decide +kernel
  have b133 : edgeBlock 7 10037 3 0 := joinBlocks b131 b132
  have b134 : edgeBlock 7 10037 3 8 := by decide +kernel
  have b135 : edgeBlock 7 10037 4 0 := joinBlocks b133 b134
  have b136 : edgeBlock 7 10037 4 16 := by decide +kernel
  have b137 : edgeBlock 7 10037 5 0 := joinBlocks b135 b136
  have b138 : edgeBlock 7 10037 5 32 := by decide +kernel
  have b139 : edgeBlock 7 10037 6 0 := joinBlocks b137 b138
  have b140 : edgeBlock 7 10037 6 64 := by decide +kernel
  have b141 : edgeBlock 7 10037 7 0 := joinBlocks b139 b140
  have b142 : edgeBlock 7 10037 7 128 := by decide +kernel
  have b143 : edgeBlock 7 10037 8 0 := joinBlocks b141 b142
  have b144 : edgeBlock 7 10037 8 256 := by decide +kernel
  have b145 : edgeBlock 7 10037 9 0 := joinBlocks b143 b144
  have b146 : passed 8 10037 := fromEdges (by decide +kernel) b145
  have b147 : edgeBlock 8 2213 0 0 := fromChild (p := 10037) (by decide +kernel) b146
  have b148 : edgeBlock 8 2213 0 1 := by decide +kernel
  have b149 : edgeBlock 8 2213 1 0 := joinBlocks b147 b148
  have b150 : edgeBlock 8 2213 1 2 := by decide +kernel
  have b151 : edgeBlock 8 2213 2 0 := joinBlocks b149 b150
  have b152 : edgeBlock 7 17159 6 0 := by decide +kernel
  have b153 : edgeBlock 7 17159 6 64 := by decide +kernel
  have b154 : edgeBlock 7 17159 7 0 := joinBlocks b152 b153
  have b155 : edgeBlock 7 17159 7 128 := by decide +kernel
  have b156 : edgeBlock 7 17159 8 0 := joinBlocks b154 b155
  have b157 : passed 8 17159 := fromEdges (by decide +kernel) b156
  have b158 : edgeBlock 8 2213 0 4 := fromChild (p := 17159) (by decide +kernel) b157
  have b159 : edgeBlock 8 2213 0 5 := by decide +kernel
  exact ⟨b151, b158, b159⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 9 139 4 0 ∧ edgeBlock 9 139 2 16 ∧ edgeBlock 9 139 0 20 ∧ edgeBlock 8 5171 6 0 := by
  have b160 : edgeBlock 8 2213 1 4 := joinBlocks grp4.2.1 grp4.2.2
  have b161 : edgeBlock 8 2213 1 6 := by decide +kernel
  have b162 : edgeBlock 8 2213 2 4 := joinBlocks b160 b161
  have b163 : edgeBlock 8 2213 3 0 := joinBlocks grp4.1 b162
  have b164 : edgeBlock 8 2213 3 8 := by decide +kernel
  have b165 : edgeBlock 8 2213 4 0 := joinBlocks b163 b164
  have b166 : edgeBlock 8 2213 4 16 := by decide +kernel
  have b167 : edgeBlock 8 2213 5 0 := joinBlocks b165 b166
  have b168 : edgeBlock 8 2213 5 32 := by decide +kernel
  have b169 : edgeBlock 8 2213 6 0 := joinBlocks b167 b168
  have b170 : edgeBlock 8 2213 6 64 := by decide +kernel
  have b171 : edgeBlock 8 2213 7 0 := joinBlocks b169 b170
  have b172 : edgeBlock 8 2213 7 128 := by decide +kernel
  have b173 : edgeBlock 8 2213 8 0 := joinBlocks b171 b172
  have b174 : edgeBlock 8 2213 8 256 := by decide +kernel
  have b175 : edgeBlock 8 2213 9 0 := joinBlocks b173 b174
  have b176 : passed 9 2213 := fromEdges (by decide +kernel) b175
  have b177 : edgeBlock 9 139 0 7 := fromChild (p := 2213) (by decide +kernel) b176
  have b178 : edgeBlock 9 139 1 6 := joinBlocks grp3.2.2.1 b177
  have b179 : edgeBlock 9 139 2 4 := joinBlocks grp3.2.1 b178
  have b180 : edgeBlock 9 139 3 0 := joinBlocks grp3.1 b179
  have b181 : edgeBlock 9 139 3 8 := by decide +kernel
  have b182 : edgeBlock 9 139 4 0 := joinBlocks b180 b181
  have b183 : edgeBlock 9 139 1 16 := by decide +kernel
  have b184 : edgeBlock 9 139 0 18 := by decide +kernel
  have b185 : edgeBlock 9 139 0 19 := by decide +kernel
  have b186 : edgeBlock 9 139 1 18 := joinBlocks b184 b185
  have b187 : edgeBlock 9 139 2 16 := joinBlocks b183 b186
  have b188 : edgeBlock 9 139 0 20 := by decide +kernel
  have b189 : edgeBlock 8 5171 5 0 := by decide +kernel
  have b190 : edgeBlock 8 5171 5 32 := by decide +kernel
  have b191 : edgeBlock 8 5171 6 0 := joinBlocks b189 b190
  exact ⟨b182, b187, b188, b191⟩

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 9 139 3 16 ∧ edgeBlock 9 139 1 24 ∧ edgeBlock 9 139 1 26 := by
  have b192 : edgeBlock 8 5171 6 64 := by decide +kernel
  have b193 : edgeBlock 8 5171 7 0 := joinBlocks grp5.2.2.2 b192
  have b194 : edgeBlock 8 5171 7 128 := by decide +kernel
  have b195 : edgeBlock 8 5171 8 0 := joinBlocks b193 b194
  have b196 : passed 9 5171 := fromEdges (by decide +kernel) b195
  have b197 : edgeBlock 9 139 0 21 := fromChild (p := 5171) (by decide +kernel) b196
  have b198 : edgeBlock 9 139 1 20 := joinBlocks grp5.2.2.1 b197
  have b199 : edgeBlock 9 139 1 22 := by decide +kernel
  have b200 : edgeBlock 9 139 2 20 := joinBlocks b198 b199
  have b201 : edgeBlock 9 139 3 16 := joinBlocks grp5.2.1 b200
  have b202 : edgeBlock 9 139 0 24 := by decide +kernel
  have b203 : edgeBlock 8 6007 0 0 := by decide +kernel
  have b204 : edgeBlock 8 6007 0 1 := by decide +kernel
  have b205 : edgeBlock 8 6007 1 0 := joinBlocks b203 b204
  have b206 : edgeBlock 8 6007 1 2 := by decide +kernel
  have b207 : edgeBlock 8 6007 2 0 := joinBlocks b205 b206
  have b208 : edgeBlock 8 6007 2 4 := by decide +kernel
  have b209 : edgeBlock 8 6007 3 0 := joinBlocks b207 b208
  have b210 : edgeBlock 8 6007 3 8 := by decide +kernel
  have b211 : edgeBlock 8 6007 4 0 := joinBlocks b209 b210
  have b212 : edgeBlock 8 6007 4 16 := by decide +kernel
  have b213 : edgeBlock 8 6007 5 0 := joinBlocks b211 b212
  have b214 : edgeBlock 8 6007 5 32 := by decide +kernel
  have b215 : edgeBlock 8 6007 6 0 := joinBlocks b213 b214
  have b216 : edgeBlock 8 6007 6 64 := by decide +kernel
  have b217 : edgeBlock 8 6007 7 0 := joinBlocks b215 b216
  have b218 : edgeBlock 8 6007 7 128 := by decide +kernel
  have b219 : edgeBlock 8 6007 8 0 := joinBlocks b217 b218
  have b220 : passed 9 6007 := fromEdges (by decide +kernel) b219
  have b221 : edgeBlock 9 139 0 25 := fromChild (p := 6007) (by decide +kernel) b220
  have b222 : edgeBlock 9 139 1 24 := joinBlocks b202 b221
  have b223 : edgeBlock 9 139 1 26 := by decide +kernel
  exact ⟨b201, b222, b223⟩

set_option maxHeartbeats 0 in
private theorem grp7 : edgeBlock 10 19 2 0 ∧ edgeBlock 9 239 0 0 ∧ edgeBlock 8 1163 1 0 ∧ edgeBlock 8 1163 0 2 ∧ edgeBlock 7 10211 7 0 ∧ edgeBlock 7 10211 7 128 := by
  have b224 : edgeBlock 9 139 2 24 := joinBlocks grp6.2.1 grp6.2.2
  have b225 : edgeBlock 9 139 2 28 := by decide +kernel
  have b226 : edgeBlock 9 139 3 24 := joinBlocks b224 b225
  have b227 : edgeBlock 9 139 4 16 := joinBlocks grp6.1 b226
  have b228 : edgeBlock 9 139 5 0 := joinBlocks grp5.1 b227
  have b229 : edgeBlock 9 139 3 32 := by decide +kernel
  have b230 : edgeBlock 9 139 3 40 := by decide +kernel
  have b231 : edgeBlock 9 139 4 32 := joinBlocks b229 b230
  have b232 : edgeBlock 9 139 4 48 := by decide +kernel
  have b233 : edgeBlock 9 139 5 32 := joinBlocks b231 b232
  have b234 : edgeBlock 9 139 6 0 := joinBlocks b228 b233
  have b235 : edgeBlock 9 139 6 64 := by decide +kernel
  have b236 : edgeBlock 9 139 7 0 := joinBlocks b234 b235
  have b237 : edgeBlock 9 139 7 128 := by decide +kernel
  have b238 : edgeBlock 9 139 8 0 := joinBlocks b236 b237
  have b239 : edgeBlock 9 139 8 256 := by decide +kernel
  have b240 : edgeBlock 9 139 9 0 := joinBlocks b238 b239
  have b241 : edgeBlock 9 139 9 512 := by decide +kernel
  have b242 : edgeBlock 9 139 10 0 := joinBlocks b240 b241
  have b243 : edgeBlock 9 139 9 1024 := by decide +kernel
  have b244 : edgeBlock 9 139 9 1536 := by decide +kernel
  have b245 : edgeBlock 9 139 10 1024 := joinBlocks b243 b244
  have b246 : edgeBlock 9 139 11 0 := joinBlocks b242 b245
  have b247 : passed 10 139 := fromEdges (by decide +kernel) b246
  have b248 : edgeBlock 10 19 0 3 := fromChild (p := 139) (by decide +kernel) b247
  have b249 : edgeBlock 10 19 1 2 := joinBlocks grp0.2.1 b248
  have b250 : edgeBlock 10 19 2 0 := joinBlocks grp0.1 b249
  have b251 : edgeBlock 9 239 0 0 := by decide +kernel
  have b252 : edgeBlock 8 1163 1 0 := by decide +kernel
  have b253 : edgeBlock 8 1163 0 2 := by decide +kernel
  have b254 : edgeBlock 7 10211 7 0 := by decide +kernel
  have b255 : edgeBlock 7 10211 7 128 := by decide +kernel
  exact ⟨b250, b251, b252, b253, b254, b255⟩

set_option maxHeartbeats 0 in
private theorem grp8 : edgeBlock 8 1163 4 0 ∧ edgeBlock 8 1163 3 16 := by
  have b256 : edgeBlock 7 10211 8 0 := joinBlocks grp7.2.2.2.2.1 grp7.2.2.2.2.2
  have b257 : edgeBlock 7 10211 8 256 := by decide +kernel
  have b258 : edgeBlock 7 10211 9 0 := joinBlocks b256 b257
  have b259 : passed 8 10211 := fromEdges (by decide +kernel) b258
  have b260 : edgeBlock 8 1163 0 3 := fromChild (p := 10211) (by decide +kernel) b259
  have b261 : edgeBlock 8 1163 1 2 := joinBlocks grp7.2.2.2.1 b260
  have b262 : edgeBlock 8 1163 2 0 := joinBlocks grp7.2.2.1 b261
  have b263 : edgeBlock 8 1163 2 4 := by decide +kernel
  have b264 : edgeBlock 8 1163 3 0 := joinBlocks b262 b263
  have b265 : edgeBlock 8 1163 1 8 := by decide +kernel
  have b266 : edgeBlock 7 25799 3 0 := by decide +kernel
  have b267 : edgeBlock 7 25799 3 8 := by decide +kernel
  have b268 : edgeBlock 7 25799 4 0 := joinBlocks b266 b267
  have b269 : edgeBlock 7 25799 4 16 := by decide +kernel
  have b270 : edgeBlock 7 25799 5 0 := joinBlocks b268 b269
  have b271 : edgeBlock 7 25799 5 32 := by decide +kernel
  have b272 : edgeBlock 7 25799 6 0 := joinBlocks b270 b271
  have b273 : edgeBlock 7 25799 6 64 := by decide +kernel
  have b274 : edgeBlock 7 25799 7 0 := joinBlocks b272 b273
  have b275 : edgeBlock 7 25799 7 128 := by decide +kernel
  have b276 : edgeBlock 7 25799 8 0 := joinBlocks b274 b275
  have b277 : passed 8 25799 := fromEdges (by decide +kernel) b276
  have b278 : edgeBlock 8 1163 0 10 := fromChild (p := 25799) (by decide +kernel) b277
  have b279 : edgeBlock 8 1163 0 11 := by decide +kernel
  have b280 : edgeBlock 8 1163 1 10 := joinBlocks b278 b279
  have b281 : edgeBlock 8 1163 2 8 := joinBlocks b265 b280
  have b282 : edgeBlock 8 1163 2 12 := by decide +kernel
  have b283 : edgeBlock 8 1163 3 8 := joinBlocks b281 b282
  have b284 : edgeBlock 8 1163 4 0 := joinBlocks b264 b283
  have b285 : edgeBlock 8 1163 2 16 := by decide +kernel
  have b286 : edgeBlock 8 1163 2 20 := by decide +kernel
  have b287 : edgeBlock 8 1163 3 16 := joinBlocks b285 b286
  exact ⟨b284, b287⟩

set_option maxHeartbeats 0 in
private theorem grp9 : edgeBlock 9 239 4 0 ∧ edgeBlock 9 239 3 16 ∧ edgeBlock 9 239 3 24 := by
  have b288 : edgeBlock 8 1163 3 24 := by decide +kernel
  have b289 : edgeBlock 8 1163 4 16 := joinBlocks grp8.2 b288
  have b290 : edgeBlock 8 1163 5 0 := joinBlocks grp8.1 b289
  have b291 : edgeBlock 8 1163 5 32 := by decide +kernel
  have b292 : edgeBlock 8 1163 6 0 := joinBlocks b290 b291
  have b293 : edgeBlock 8 1163 6 64 := by decide +kernel
  have b294 : edgeBlock 8 1163 7 0 := joinBlocks b292 b293
  have b295 : edgeBlock 8 1163 7 128 := by decide +kernel
  have b296 : edgeBlock 8 1163 8 0 := joinBlocks b294 b295
  have b297 : edgeBlock 8 1163 8 256 := by decide +kernel
  have b298 : edgeBlock 8 1163 9 0 := joinBlocks b296 b297
  have b299 : edgeBlock 8 1163 9 512 := by decide +kernel
  have b300 : edgeBlock 8 1163 10 0 := joinBlocks b298 b299
  have b301 : passed 9 1163 := fromEdges (by decide +kernel) b300
  have b302 : edgeBlock 9 239 0 1 := fromChild (p := 1163) (by decide +kernel) b301
  have b303 : edgeBlock 9 239 1 0 := joinBlocks grp7.2.1 b302
  have b304 : edgeBlock 9 239 1 2 := by decide +kernel
  have b305 : edgeBlock 9 239 2 0 := joinBlocks b303 b304
  have b306 : edgeBlock 9 239 2 4 := by decide +kernel
  have b307 : edgeBlock 9 239 3 0 := joinBlocks b305 b306
  have b308 : edgeBlock 9 239 1 8 := by decide +kernel
  have b309 : edgeBlock 9 239 1 10 := by decide +kernel
  have b310 : edgeBlock 9 239 2 8 := joinBlocks b308 b309
  have b311 : edgeBlock 9 239 0 12 := by decide +kernel
  have b312 : edgeBlock 9 239 0 13 := by decide +kernel
  have b313 : edgeBlock 9 239 1 12 := joinBlocks b311 b312
  have b314 : edgeBlock 9 239 1 14 := by decide +kernel
  have b315 : edgeBlock 9 239 2 12 := joinBlocks b313 b314
  have b316 : edgeBlock 9 239 3 8 := joinBlocks b310 b315
  have b317 : edgeBlock 9 239 4 0 := joinBlocks b307 b316
  have b318 : edgeBlock 9 239 3 16 := by decide +kernel
  have b319 : edgeBlock 9 239 3 24 := by decide +kernel
  exact ⟨b317, b318, b319⟩

set_option maxHeartbeats 0 in
private theorem grp10 : edgeBlock 10 19 1 4 ∧ edgeBlock 7 6659 4 0 ∧ edgeBlock 7 6659 4 16 := by
  have b320 : edgeBlock 9 239 4 16 := joinBlocks grp9.2.1 grp9.2.2
  have b321 : edgeBlock 9 239 5 0 := joinBlocks grp9.1 b320
  have b322 : edgeBlock 9 239 5 32 := by decide +kernel
  have b323 : edgeBlock 9 239 6 0 := joinBlocks b321 b322
  have b324 : edgeBlock 9 239 6 64 := by decide +kernel
  have b325 : edgeBlock 9 239 7 0 := joinBlocks b323 b324
  have b326 : edgeBlock 9 239 7 128 := by decide +kernel
  have b327 : edgeBlock 9 239 8 0 := joinBlocks b325 b326
  have b328 : edgeBlock 9 239 8 256 := by decide +kernel
  have b329 : edgeBlock 9 239 9 0 := joinBlocks b327 b328
  have b330 : edgeBlock 9 239 9 512 := by decide +kernel
  have b331 : edgeBlock 9 239 10 0 := joinBlocks b329 b330
  have b332 : edgeBlock 9 239 10 1024 := by decide +kernel
  have b333 : edgeBlock 9 239 11 0 := joinBlocks b331 b332
  have b334 : passed 10 239 := fromEdges (by decide +kernel) b333
  have b335 : edgeBlock 10 19 0 4 := fromChild (p := 239) (by decide +kernel) b334
  have b336 : edgeBlock 10 19 0 5 := by decide +kernel
  have b337 : edgeBlock 10 19 1 4 := joinBlocks b335 b336
  have b338 : edgeBlock 7 6659 0 0 := by decide +kernel
  have b339 : edgeBlock 6 43117 8 0 := by decide +kernel
  have b340 : edgeBlock 6 43117 8 256 := by decide +kernel
  have b341 : edgeBlock 6 43117 9 0 := joinBlocks b339 b340
  have b342 : passed 7 43117 := fromEdges (by decide +kernel) b341
  have b343 : edgeBlock 7 6659 0 1 := fromChild (p := 43117) (by decide +kernel) b342
  have b344 : edgeBlock 7 6659 1 0 := joinBlocks b338 b343
  have b345 : edgeBlock 7 6659 1 2 := by decide +kernel
  have b346 : edgeBlock 7 6659 2 0 := joinBlocks b344 b345
  have b347 : edgeBlock 7 6659 2 4 := by decide +kernel
  have b348 : edgeBlock 7 6659 3 0 := joinBlocks b346 b347
  have b349 : edgeBlock 7 6659 3 8 := by decide +kernel
  have b350 : edgeBlock 7 6659 4 0 := joinBlocks b348 b349
  have b351 : edgeBlock 7 6659 4 16 := by decide +kernel
  exact ⟨b337, b350, b351⟩

set_option maxHeartbeats 0 in
private theorem grp11 : edgeBlock 8 1231 9 0 ∧ edgeBlock 8 1231 9 512 := by
  have b352 : edgeBlock 7 6659 5 0 := joinBlocks grp10.2.1 grp10.2.2
  have b353 : edgeBlock 7 6659 5 32 := by decide +kernel
  have b354 : edgeBlock 7 6659 6 0 := joinBlocks b352 b353
  have b355 : edgeBlock 7 6659 6 64 := by decide +kernel
  have b356 : edgeBlock 7 6659 7 0 := joinBlocks b354 b355
  have b357 : edgeBlock 7 6659 7 128 := by decide +kernel
  have b358 : edgeBlock 7 6659 8 0 := joinBlocks b356 b357
  have b359 : edgeBlock 7 6659 8 256 := by decide +kernel
  have b360 : edgeBlock 7 6659 9 0 := joinBlocks b358 b359
  have b361 : edgeBlock 7 6659 9 512 := by decide +kernel
  have b362 : edgeBlock 7 6659 10 0 := joinBlocks b360 b361
  have b363 : passed 8 6659 := fromEdges (by decide +kernel) b362
  have b364 : edgeBlock 8 1231 0 0 := fromChild (p := 6659) (by decide +kernel) b363
  have b365 : edgeBlock 8 1231 0 1 := by decide +kernel
  have b366 : edgeBlock 8 1231 1 0 := joinBlocks b364 b365
  have b367 : edgeBlock 8 1231 1 2 := by decide +kernel
  have b368 : edgeBlock 8 1231 2 0 := joinBlocks b366 b367
  have b369 : edgeBlock 8 1231 2 4 := by decide +kernel
  have b370 : edgeBlock 8 1231 3 0 := joinBlocks b368 b369
  have b371 : edgeBlock 8 1231 3 8 := by decide +kernel
  have b372 : edgeBlock 8 1231 4 0 := joinBlocks b370 b371
  have b373 : edgeBlock 8 1231 4 16 := by decide +kernel
  have b374 : edgeBlock 8 1231 5 0 := joinBlocks b372 b373
  have b375 : edgeBlock 8 1231 5 32 := by decide +kernel
  have b376 : edgeBlock 8 1231 6 0 := joinBlocks b374 b375
  have b377 : edgeBlock 8 1231 6 64 := by decide +kernel
  have b378 : edgeBlock 8 1231 7 0 := joinBlocks b376 b377
  have b379 : edgeBlock 8 1231 7 128 := by decide +kernel
  have b380 : edgeBlock 8 1231 8 0 := joinBlocks b378 b379
  have b381 : edgeBlock 8 1231 8 256 := by decide +kernel
  have b382 : edgeBlock 8 1231 9 0 := joinBlocks b380 b381
  have b383 : edgeBlock 8 1231 9 512 := by decide +kernel
  exact ⟨b382, b383⟩

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 9 389 9 0 ∧ edgeBlock 9 389 9 512 := by
  have b384 : edgeBlock 8 1231 10 0 := joinBlocks grp11.1 grp11.2
  have b385 : passed 9 1231 := fromEdges (by decide +kernel) b384
  have b386 : edgeBlock 9 389 0 0 := fromChild (p := 1231) (by decide +kernel) b385
  have b387 : edgeBlock 9 389 0 1 := by decide +kernel
  have b388 : edgeBlock 9 389 1 0 := joinBlocks b386 b387
  have b389 : edgeBlock 9 389 1 2 := by decide +kernel
  have b390 : edgeBlock 9 389 2 0 := joinBlocks b388 b389
  have b391 : edgeBlock 8 4217 6 0 := by decide +kernel
  have b392 : edgeBlock 8 4217 6 64 := by decide +kernel
  have b393 : edgeBlock 8 4217 7 0 := joinBlocks b391 b392
  have b394 : edgeBlock 8 4217 7 128 := by decide +kernel
  have b395 : edgeBlock 8 4217 8 0 := joinBlocks b393 b394
  have b396 : passed 9 4217 := fromEdges (by decide +kernel) b395
  have b397 : edgeBlock 9 389 0 4 := fromChild (p := 4217) (by decide +kernel) b396
  have b398 : edgeBlock 9 389 0 5 := by decide +kernel
  have b399 : edgeBlock 9 389 1 4 := joinBlocks b397 b398
  have b400 : edgeBlock 9 389 1 6 := by decide +kernel
  have b401 : edgeBlock 9 389 2 4 := joinBlocks b399 b400
  have b402 : edgeBlock 9 389 3 0 := joinBlocks b390 b401
  have b403 : edgeBlock 9 389 3 8 := by decide +kernel
  have b404 : edgeBlock 9 389 4 0 := joinBlocks b402 b403
  have b405 : edgeBlock 9 389 4 16 := by decide +kernel
  have b406 : edgeBlock 9 389 5 0 := joinBlocks b404 b405
  have b407 : edgeBlock 9 389 5 32 := by decide +kernel
  have b408 : edgeBlock 9 389 6 0 := joinBlocks b406 b407
  have b409 : edgeBlock 9 389 6 64 := by decide +kernel
  have b410 : edgeBlock 9 389 7 0 := joinBlocks b408 b409
  have b411 : edgeBlock 9 389 7 128 := by decide +kernel
  have b412 : edgeBlock 9 389 8 0 := joinBlocks b410 b411
  have b413 : edgeBlock 9 389 8 256 := by decide +kernel
  have b414 : edgeBlock 9 389 9 0 := joinBlocks b412 b413
  have b415 : edgeBlock 9 389 9 512 := by decide +kernel
  exact ⟨b414, b415⟩

set_option maxHeartbeats 0 in
private theorem grp13 : edgeBlock 10 19 3 0 ∧ edgeBlock 10 19 0 8 ∧ edgeBlock 9 347 0 0 ∧ edgeBlock 7 11383 9 0 := by
  have b416 : edgeBlock 9 389 10 0 := joinBlocks grp12.1 grp12.2
  have b417 : passed 10 389 := fromEdges (by decide +kernel) b416
  have b418 : edgeBlock 10 19 0 6 := fromChild (p := 389) (by decide +kernel) b417
  have b419 : edgeBlock 10 19 0 7 := by decide +kernel
  have b420 : edgeBlock 10 19 1 6 := joinBlocks b418 b419
  have b421 : edgeBlock 10 19 2 4 := joinBlocks grp10.1 b420
  have b422 : edgeBlock 10 19 3 0 := joinBlocks grp7.1 b421
  have b423 : edgeBlock 10 19 0 8 := by decide +kernel
  have b424 : edgeBlock 9 347 0 0 := by decide +kernel
  have b425 : edgeBlock 7 11383 0 0 := by decide +kernel
  have b426 : edgeBlock 6 67033 7 0 := by decide +kernel
  have b427 : edgeBlock 6 67033 7 128 := by decide +kernel
  have b428 : edgeBlock 6 67033 8 0 := joinBlocks b426 b427
  have b429 : passed 7 67033 := fromEdges (by decide +kernel) b428
  have b430 : edgeBlock 7 11383 0 1 := fromChild (p := 67033) (by decide +kernel) b429
  have b431 : edgeBlock 7 11383 1 0 := joinBlocks b425 b430
  have b432 : edgeBlock 7 11383 1 2 := by decide +kernel
  have b433 : edgeBlock 7 11383 2 0 := joinBlocks b431 b432
  have b434 : edgeBlock 7 11383 2 4 := by decide +kernel
  have b435 : edgeBlock 7 11383 3 0 := joinBlocks b433 b434
  have b436 : edgeBlock 7 11383 3 8 := by decide +kernel
  have b437 : edgeBlock 7 11383 4 0 := joinBlocks b435 b436
  have b438 : edgeBlock 7 11383 4 16 := by decide +kernel
  have b439 : edgeBlock 7 11383 5 0 := joinBlocks b437 b438
  have b440 : edgeBlock 7 11383 5 32 := by decide +kernel
  have b441 : edgeBlock 7 11383 6 0 := joinBlocks b439 b440
  have b442 : edgeBlock 7 11383 6 64 := by decide +kernel
  have b443 : edgeBlock 7 11383 7 0 := joinBlocks b441 b442
  have b444 : edgeBlock 7 11383 7 128 := by decide +kernel
  have b445 : edgeBlock 7 11383 8 0 := joinBlocks b443 b444
  have b446 : edgeBlock 7 11383 8 256 := by decide +kernel
  have b447 : edgeBlock 7 11383 9 0 := joinBlocks b445 b446
  exact ⟨b422, b423, b424, b447⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 9 347 1 0 ∧ edgeBlock 9 347 0 2 ∧ edgeBlock 8 2423 2 0 ∧ edgeBlock 8 2423 2 4 := by
  have b448 : passed 8 11383 := fromEdges (by decide +kernel) grp13.2.2.2
  have b449 : edgeBlock 8 3049 0 0 := fromChild (p := 11383) (by decide +kernel) b448
  have b450 : edgeBlock 8 3049 0 1 := by decide +kernel
  have b451 : edgeBlock 8 3049 1 0 := joinBlocks b449 b450
  have b452 : edgeBlock 8 3049 1 2 := by decide +kernel
  have b453 : edgeBlock 8 3049 2 0 := joinBlocks b451 b452
  have b454 : edgeBlock 8 3049 1 4 := by decide +kernel
  have b455 : edgeBlock 8 3049 0 6 := by decide +kernel
  have b456 : edgeBlock 8 3049 0 7 := by decide +kernel
  have b457 : edgeBlock 8 3049 1 6 := joinBlocks b455 b456
  have b458 : edgeBlock 8 3049 2 4 := joinBlocks b454 b457
  have b459 : edgeBlock 8 3049 3 0 := joinBlocks b453 b458
  have b460 : edgeBlock 8 3049 3 8 := by decide +kernel
  have b461 : edgeBlock 8 3049 4 0 := joinBlocks b459 b460
  have b462 : edgeBlock 8 3049 4 16 := by decide +kernel
  have b463 : edgeBlock 8 3049 5 0 := joinBlocks b461 b462
  have b464 : edgeBlock 8 3049 5 32 := by decide +kernel
  have b465 : edgeBlock 8 3049 6 0 := joinBlocks b463 b464
  have b466 : edgeBlock 8 3049 6 64 := by decide +kernel
  have b467 : edgeBlock 8 3049 7 0 := joinBlocks b465 b466
  have b468 : edgeBlock 8 3049 7 128 := by decide +kernel
  have b469 : edgeBlock 8 3049 8 0 := joinBlocks b467 b468
  have b470 : edgeBlock 8 3049 8 256 := by decide +kernel
  have b471 : edgeBlock 8 3049 9 0 := joinBlocks b469 b470
  have b472 : passed 9 3049 := fromEdges (by decide +kernel) b471
  have b473 : edgeBlock 9 347 0 1 := fromChild (p := 3049) (by decide +kernel) b472
  have b474 : edgeBlock 9 347 1 0 := joinBlocks grp13.2.2.1 b473
  have b475 : edgeBlock 9 347 0 2 := by decide +kernel
  have b476 : edgeBlock 8 2423 1 0 := by decide +kernel
  have b477 : edgeBlock 8 2423 1 2 := by decide +kernel
  have b478 : edgeBlock 8 2423 2 0 := joinBlocks b476 b477
  have b479 : edgeBlock 8 2423 2 4 := by decide +kernel
  exact ⟨b474, b475, b478, b479⟩

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 9 347 9 0 ∧ edgeBlock 9 347 9 512 := by
  have b480 : edgeBlock 8 2423 3 0 := joinBlocks grp14.2.2.1 grp14.2.2.2
  have b481 : edgeBlock 8 2423 3 8 := by decide +kernel
  have b482 : edgeBlock 8 2423 4 0 := joinBlocks b480 b481
  have b483 : edgeBlock 8 2423 4 16 := by decide +kernel
  have b484 : edgeBlock 8 2423 5 0 := joinBlocks b482 b483
  have b485 : edgeBlock 8 2423 5 32 := by decide +kernel
  have b486 : edgeBlock 8 2423 6 0 := joinBlocks b484 b485
  have b487 : edgeBlock 8 2423 6 64 := by decide +kernel
  have b488 : edgeBlock 8 2423 7 0 := joinBlocks b486 b487
  have b489 : edgeBlock 8 2423 7 128 := by decide +kernel
  have b490 : edgeBlock 8 2423 8 0 := joinBlocks b488 b489
  have b491 : edgeBlock 8 2423 8 256 := by decide +kernel
  have b492 : edgeBlock 8 2423 9 0 := joinBlocks b490 b491
  have b493 : passed 9 2423 := fromEdges (by decide +kernel) b492
  have b494 : edgeBlock 9 347 0 3 := fromChild (p := 2423) (by decide +kernel) b493
  have b495 : edgeBlock 9 347 1 2 := joinBlocks grp14.2.1 b494
  have b496 : edgeBlock 9 347 2 0 := joinBlocks grp14.1 b495
  have b497 : edgeBlock 9 347 2 4 := by decide +kernel
  have b498 : edgeBlock 9 347 3 0 := joinBlocks b496 b497
  have b499 : edgeBlock 9 347 3 8 := by decide +kernel
  have b500 : edgeBlock 9 347 4 0 := joinBlocks b498 b499
  have b501 : edgeBlock 9 347 4 16 := by decide +kernel
  have b502 : edgeBlock 9 347 5 0 := joinBlocks b500 b501
  have b503 : edgeBlock 9 347 5 32 := by decide +kernel
  have b504 : edgeBlock 9 347 6 0 := joinBlocks b502 b503
  have b505 : edgeBlock 9 347 6 64 := by decide +kernel
  have b506 : edgeBlock 9 347 7 0 := joinBlocks b504 b505
  have b507 : edgeBlock 9 347 7 128 := by decide +kernel
  have b508 : edgeBlock 9 347 8 0 := joinBlocks b506 b507
  have b509 : edgeBlock 9 347 8 256 := by decide +kernel
  have b510 : edgeBlock 9 347 9 0 := joinBlocks b508 b509
  have b511 : edgeBlock 9 347 9 512 := by decide +kernel
  exact ⟨b510, b511⟩

set_option maxHeartbeats 0 in
private theorem grp16 : passed 10 347 ∧ edgeBlock 10 19 2 8 ∧ edgeBlock 10 19 1 12 ∧ edgeBlock 10 19 0 14 ∧ edgeBlock 8 2557 2 0 ∧ edgeBlock 8 2557 2 4 := by
  have b512 : edgeBlock 9 347 10 0 := joinBlocks grp15.1 grp15.2
  have b513 : passed 10 347 := fromEdges (by decide +kernel) b512
  have b514 : edgeBlock 10 19 0 9 := fromChild (p := 347) (by decide +kernel) b513
  have b515 : edgeBlock 10 19 1 8 := joinBlocks grp13.2.1 b514
  have b516 : edgeBlock 9 439 5 0 := by decide +kernel
  have b517 : edgeBlock 9 439 5 32 := by decide +kernel
  have b518 : edgeBlock 9 439 6 0 := joinBlocks b516 b517
  have b519 : edgeBlock 9 439 6 64 := by decide +kernel
  have b520 : edgeBlock 9 439 7 0 := joinBlocks b518 b519
  have b521 : edgeBlock 9 439 7 128 := by decide +kernel
  have b522 : edgeBlock 9 439 8 0 := joinBlocks b520 b521
  have b523 : edgeBlock 9 439 8 256 := by decide +kernel
  have b524 : edgeBlock 9 439 9 0 := joinBlocks b522 b523
  have b525 : edgeBlock 9 439 9 512 := by decide +kernel
  have b526 : edgeBlock 9 439 10 0 := joinBlocks b524 b525
  have b527 : passed 10 439 := fromEdges (by decide +kernel) b526
  have b528 : edgeBlock 10 19 0 10 := fromChild (p := 439) (by decide +kernel) b527
  have b529 : edgeBlock 10 19 0 11 := by decide +kernel
  have b530 : edgeBlock 10 19 1 10 := joinBlocks b528 b529
  have b531 : edgeBlock 10 19 2 8 := joinBlocks b515 b530
  have b532 : edgeBlock 10 19 1 12 := by decide +kernel
  have b533 : edgeBlock 10 19 0 14 := by decide +kernel
  have b534 : edgeBlock 7 9187 8 0 := by decide +kernel
  have b535 : edgeBlock 7 9187 8 256 := by decide +kernel
  have b536 : edgeBlock 7 9187 9 0 := joinBlocks b534 b535
  have b537 : passed 8 9187 := fromEdges (by decide +kernel) b536
  have b538 : edgeBlock 8 2557 0 0 := fromChild (p := 9187) (by decide +kernel) b537
  have b539 : edgeBlock 8 2557 0 1 := by decide +kernel
  have b540 : edgeBlock 8 2557 1 0 := joinBlocks b538 b539
  have b541 : edgeBlock 8 2557 1 2 := by decide +kernel
  have b542 : edgeBlock 8 2557 2 0 := joinBlocks b540 b541
  have b543 : edgeBlock 8 2557 2 4 := by decide +kernel
  exact ⟨b513, b531, b532, b533, b542, b543⟩

set_option maxHeartbeats 0 in
private theorem grp17 : edgeBlock 9 613 8 0 ∧ edgeBlock 9 613 8 256 := by
  have b544 : edgeBlock 8 2557 3 0 := joinBlocks grp16.2.2.2.2.1 grp16.2.2.2.2.2
  have b545 : edgeBlock 8 2557 3 8 := by decide +kernel
  have b546 : edgeBlock 8 2557 4 0 := joinBlocks b544 b545
  have b547 : edgeBlock 8 2557 4 16 := by decide +kernel
  have b548 : edgeBlock 8 2557 5 0 := joinBlocks b546 b547
  have b549 : edgeBlock 8 2557 5 32 := by decide +kernel
  have b550 : edgeBlock 8 2557 6 0 := joinBlocks b548 b549
  have b551 : edgeBlock 8 2557 6 64 := by decide +kernel
  have b552 : edgeBlock 8 2557 7 0 := joinBlocks b550 b551
  have b553 : edgeBlock 8 2557 7 128 := by decide +kernel
  have b554 : edgeBlock 8 2557 8 0 := joinBlocks b552 b553
  have b555 : edgeBlock 8 2557 8 256 := by decide +kernel
  have b556 : edgeBlock 8 2557 9 0 := joinBlocks b554 b555
  have b557 : passed 9 2557 := fromEdges (by decide +kernel) b556
  have b558 : edgeBlock 9 613 0 0 := fromChild (p := 2557) (by decide +kernel) b557
  have b559 : edgeBlock 9 613 0 1 := by decide +kernel
  have b560 : edgeBlock 9 613 1 0 := joinBlocks b558 b559
  have b561 : edgeBlock 9 613 1 2 := by decide +kernel
  have b562 : edgeBlock 9 613 2 0 := joinBlocks b560 b561
  have b563 : edgeBlock 9 613 2 4 := by decide +kernel
  have b564 : edgeBlock 9 613 3 0 := joinBlocks b562 b563
  have b565 : edgeBlock 9 613 3 8 := by decide +kernel
  have b566 : edgeBlock 9 613 4 0 := joinBlocks b564 b565
  have b567 : edgeBlock 9 613 4 16 := by decide +kernel
  have b568 : edgeBlock 9 613 5 0 := joinBlocks b566 b567
  have b569 : edgeBlock 9 613 5 32 := by decide +kernel
  have b570 : edgeBlock 9 613 6 0 := joinBlocks b568 b569
  have b571 : edgeBlock 9 613 6 64 := by decide +kernel
  have b572 : edgeBlock 9 613 7 0 := joinBlocks b570 b571
  have b573 : edgeBlock 9 613 7 128 := by decide +kernel
  have b574 : edgeBlock 9 613 8 0 := joinBlocks b572 b573
  have b575 : edgeBlock 9 613 8 256 := by decide +kernel
  exact ⟨b574, b575⟩

set_option maxHeartbeats 0 in
private theorem grp18 : edgeBlock 10 19 4 0 ∧ passed 10 1013 ∧ edgeBlock 10 19 1 16 ∧ edgeBlock 10 19 0 18 ∧ edgeBlock 9 563 1 0 := by
  have b576 : edgeBlock 9 613 9 0 := joinBlocks grp17.1 grp17.2
  have b577 : passed 10 613 := fromEdges (by decide +kernel) b576
  have b578 : edgeBlock 10 19 0 15 := fromChild (p := 613) (by decide +kernel) b577
  have b579 : edgeBlock 10 19 1 14 := joinBlocks grp16.2.2.2.1 b578
  have b580 : edgeBlock 10 19 2 12 := joinBlocks grp16.2.2.1 b579
  have b581 : edgeBlock 10 19 3 8 := joinBlocks grp16.2.1 b580
  have b582 : edgeBlock 10 19 4 0 := joinBlocks grp13.1 b581
  have b583 : edgeBlock 9 1013 4 0 := by decide +kernel
  have b584 : edgeBlock 9 1013 4 16 := by decide +kernel
  have b585 : edgeBlock 9 1013 5 0 := joinBlocks b583 b584
  have b586 : edgeBlock 9 1013 5 32 := by decide +kernel
  have b587 : edgeBlock 9 1013 6 0 := joinBlocks b585 b586
  have b588 : edgeBlock 9 1013 6 64 := by decide +kernel
  have b589 : edgeBlock 9 1013 7 0 := joinBlocks b587 b588
  have b590 : edgeBlock 9 1013 7 128 := by decide +kernel
  have b591 : edgeBlock 9 1013 8 0 := joinBlocks b589 b590
  have b592 : edgeBlock 9 1013 8 256 := by decide +kernel
  have b593 : edgeBlock 9 1013 9 0 := joinBlocks b591 b592
  have b594 : passed 10 1013 := fromEdges (by decide +kernel) b593
  have b595 : edgeBlock 10 19 0 16 := fromChild (p := 1013) (by decide +kernel) b594
  have b596 : edgeBlock 10 19 0 17 := by decide +kernel
  have b597 : edgeBlock 10 19 1 16 := joinBlocks b595 b596
  have b598 : edgeBlock 10 19 0 18 := by decide +kernel
  have b599 : edgeBlock 9 563 0 0 := by decide +kernel
  have b600 : edgeBlock 8 2671 7 0 := by decide +kernel
  have b601 : edgeBlock 8 2671 7 128 := by decide +kernel
  have b602 : edgeBlock 8 2671 8 0 := joinBlocks b600 b601
  have b603 : edgeBlock 8 2671 8 256 := by decide +kernel
  have b604 : edgeBlock 8 2671 9 0 := joinBlocks b602 b603
  have b605 : passed 9 2671 := fromEdges (by decide +kernel) b604
  have b606 : edgeBlock 9 563 0 1 := fromChild (p := 2671) (by decide +kernel) b605
  have b607 : edgeBlock 9 563 1 0 := joinBlocks b599 b606
  exact ⟨b582, b594, b597, b598, b607⟩

set_option maxHeartbeats 0 in
private theorem grp19 : passed 10 563 ∧ edgeBlock 10 19 3 16 ∧ passed 10 991 ∧ edgeBlock 10 19 1 24 ∧ edgeBlock 10 19 1 26 := by
  have b608 : edgeBlock 9 563 1 2 := by decide +kernel
  have b609 : edgeBlock 9 563 2 0 := joinBlocks grp18.2.2.2.2 b608
  have b610 : edgeBlock 9 563 2 4 := by decide +kernel
  have b611 : edgeBlock 9 563 3 0 := joinBlocks b609 b610
  have b612 : edgeBlock 9 563 3 8 := by decide +kernel
  have b613 : edgeBlock 9 563 4 0 := joinBlocks b611 b612
  have b614 : edgeBlock 9 563 4 16 := by decide +kernel
  have b615 : edgeBlock 9 563 5 0 := joinBlocks b613 b614
  have b616 : edgeBlock 9 563 5 32 := by decide +kernel
  have b617 : edgeBlock 9 563 6 0 := joinBlocks b615 b616
  have b618 : edgeBlock 9 563 6 64 := by decide +kernel
  have b619 : edgeBlock 9 563 7 0 := joinBlocks b617 b618
  have b620 : edgeBlock 9 563 7 128 := by decide +kernel
  have b621 : edgeBlock 9 563 8 0 := joinBlocks b619 b620
  have b622 : edgeBlock 9 563 8 256 := by decide +kernel
  have b623 : edgeBlock 9 563 9 0 := joinBlocks b621 b622
  have b624 : passed 10 563 := fromEdges (by decide +kernel) b623
  have b625 : edgeBlock 10 19 0 19 := fromChild (p := 563) (by decide +kernel) b624
  have b626 : edgeBlock 10 19 1 18 := joinBlocks grp18.2.2.2.1 b625
  have b627 : edgeBlock 10 19 2 16 := joinBlocks grp18.2.2.1 b626
  have b628 : edgeBlock 10 19 2 20 := by decide +kernel
  have b629 : edgeBlock 10 19 3 16 := joinBlocks b627 b628
  have b630 : edgeBlock 9 991 7 0 := by decide +kernel
  have b631 : edgeBlock 9 991 7 128 := by decide +kernel
  have b632 : edgeBlock 9 991 8 0 := joinBlocks b630 b631
  have b633 : edgeBlock 9 991 8 256 := by decide +kernel
  have b634 : edgeBlock 9 991 9 0 := joinBlocks b632 b633
  have b635 : passed 10 991 := fromEdges (by decide +kernel) b634
  have b636 : edgeBlock 10 19 0 24 := fromChild (p := 991) (by decide +kernel) b635
  have b637 : edgeBlock 10 19 0 25 := by decide +kernel
  have b638 : edgeBlock 10 19 1 24 := joinBlocks b636 b637
  have b639 : edgeBlock 10 19 1 26 := by decide +kernel
  exact ⟨b624, b629, b635, b638, b639⟩

set_option maxHeartbeats 0 in
private theorem grp20 : edgeBlock 10 19 5 0 ∧ passed 10 1187 ∧ edgeBlock 10 19 4 32 ∧ edgeBlock 10 19 1 48 ∧ edgeBlock 10 19 0 50 ∧ edgeBlock 9 1151 6 0 ∧ edgeBlock 9 1151 6 64 := by
  have b640 : edgeBlock 10 19 2 24 := joinBlocks grp19.2.2.2.1 grp19.2.2.2.2
  have b641 : edgeBlock 10 19 2 28 := by decide +kernel
  have b642 : edgeBlock 10 19 3 24 := joinBlocks b640 b641
  have b643 : edgeBlock 10 19 4 16 := joinBlocks grp19.2.1 b642
  have b644 : edgeBlock 10 19 5 0 := joinBlocks grp18.1 b643
  have b645 : edgeBlock 10 19 2 32 := by decide +kernel
  have b646 : edgeBlock 10 19 1 36 := by decide +kernel
  have b647 : edgeBlock 10 19 0 38 := by decide +kernel
  have b648 : edgeBlock 9 1187 5 0 := by decide +kernel
  have b649 : edgeBlock 9 1187 5 32 := by decide +kernel
  have b650 : edgeBlock 9 1187 6 0 := joinBlocks b648 b649
  have b651 : edgeBlock 9 1187 6 64 := by decide +kernel
  have b652 : edgeBlock 9 1187 7 0 := joinBlocks b650 b651
  have b653 : edgeBlock 9 1187 7 128 := by decide +kernel
  have b654 : edgeBlock 9 1187 8 0 := joinBlocks b652 b653
  have b655 : passed 10 1187 := fromEdges (by decide +kernel) b654
  have b656 : edgeBlock 10 19 0 39 := fromChild (p := 1187) (by decide +kernel) b655
  have b657 : edgeBlock 10 19 1 38 := joinBlocks b647 b656
  have b658 : edgeBlock 10 19 2 36 := joinBlocks b646 b657
  have b659 : edgeBlock 10 19 3 32 := joinBlocks b645 b658
  have b660 : edgeBlock 10 19 3 40 := by decide +kernel
  have b661 : edgeBlock 10 19 4 32 := joinBlocks b659 b660
  have b662 : edgeBlock 10 19 0 48 := by decide +kernel
  have b663 : edgeBlock 10 19 0 49 := by decide +kernel
  have b664 : edgeBlock 10 19 1 48 := joinBlocks b662 b663
  have b665 : edgeBlock 10 19 0 50 := by decide +kernel
  have b666 : edgeBlock 9 1151 4 0 := by decide +kernel
  have b667 : edgeBlock 9 1151 4 16 := by decide +kernel
  have b668 : edgeBlock 9 1151 5 0 := joinBlocks b666 b667
  have b669 : edgeBlock 9 1151 5 32 := by decide +kernel
  have b670 : edgeBlock 9 1151 6 0 := joinBlocks b668 b669
  have b671 : edgeBlock 9 1151 6 64 := by decide +kernel
  exact ⟨b644, b655, b661, b664, b665, b670, b671⟩

set_option maxHeartbeats 0 in
private theorem grp21 : passed 10 1151 ∧ edgeBlock 10 19 8 0 ∧ edgeBlock 10 19 7 256 := by
  have b672 : edgeBlock 9 1151 7 0 := joinBlocks grp20.2.2.2.2.2.1 grp20.2.2.2.2.2.2
  have b673 : edgeBlock 9 1151 7 128 := by decide +kernel
  have b674 : edgeBlock 9 1151 8 0 := joinBlocks b672 b673
  have b675 : passed 10 1151 := fromEdges (by decide +kernel) b674
  have b676 : edgeBlock 10 19 0 51 := fromChild (p := 1151) (by decide +kernel) b675
  have b677 : edgeBlock 10 19 1 50 := joinBlocks grp20.2.2.2.2.1 b676
  have b678 : edgeBlock 10 19 2 48 := joinBlocks grp20.2.2.2.1 b677
  have b679 : edgeBlock 10 19 2 52 := by decide +kernel
  have b680 : edgeBlock 10 19 3 48 := joinBlocks b678 b679
  have b681 : edgeBlock 10 19 3 56 := by decide +kernel
  have b682 : edgeBlock 10 19 4 48 := joinBlocks b680 b681
  have b683 : edgeBlock 10 19 5 32 := joinBlocks grp20.2.2.1 b682
  have b684 : edgeBlock 10 19 6 0 := joinBlocks grp20.1 b683
  have b685 : edgeBlock 10 19 4 64 := by decide +kernel
  have b686 : edgeBlock 10 19 3 80 := by decide +kernel
  have b687 : edgeBlock 10 19 3 88 := by decide +kernel
  have b688 : edgeBlock 10 19 4 80 := joinBlocks b686 b687
  have b689 : edgeBlock 10 19 5 64 := joinBlocks b685 b688
  have b690 : edgeBlock 10 19 5 96 := by decide +kernel
  have b691 : edgeBlock 10 19 6 64 := joinBlocks b689 b690
  have b692 : edgeBlock 10 19 7 0 := joinBlocks b684 b691
  have b693 : edgeBlock 10 19 5 128 := by decide +kernel
  have b694 : edgeBlock 10 19 4 160 := by decide +kernel
  have b695 : edgeBlock 10 19 4 176 := by decide +kernel
  have b696 : edgeBlock 10 19 5 160 := joinBlocks b694 b695
  have b697 : edgeBlock 10 19 6 128 := joinBlocks b693 b696
  have b698 : edgeBlock 10 19 5 192 := by decide +kernel
  have b699 : edgeBlock 10 19 5 224 := by decide +kernel
  have b700 : edgeBlock 10 19 6 192 := joinBlocks b698 b699
  have b701 : edgeBlock 10 19 7 128 := joinBlocks b697 b700
  have b702 : edgeBlock 10 19 8 0 := joinBlocks b692 b701
  have b703 : edgeBlock 10 19 7 256 := by decide +kernel
  exact ⟨b675, b702, b703⟩

set_option maxHeartbeats 0 in
private theorem grp22 : seedBlock 1 0 ∧ edgeBlock 8 769 2 0 ∧ edgeBlock 7 11321 5 0 ∧ edgeBlock 7 11321 5 32 := by
  have b704 : edgeBlock 10 19 7 384 := by decide +kernel
  have b705 : edgeBlock 10 19 8 256 := joinBlocks grp21.2.2 b704
  have b706 : edgeBlock 10 19 9 0 := joinBlocks grp21.2.1 b705
  have b707 : edgeBlock 10 19 7 512 := by decide +kernel
  have b708 : edgeBlock 10 19 7 640 := by decide +kernel
  have b709 : edgeBlock 10 19 8 512 := joinBlocks b707 b708
  have b710 : edgeBlock 10 19 8 768 := by decide +kernel
  have b711 : edgeBlock 10 19 9 512 := joinBlocks b709 b710
  have b712 : edgeBlock 10 19 10 0 := joinBlocks b706 b711
  have b713 : edgeBlock 10 19 9 1024 := by decide +kernel
  have b714 : edgeBlock 10 19 9 1536 := by decide +kernel
  have b715 : edgeBlock 10 19 10 1024 := joinBlocks b713 b714
  have b716 : edgeBlock 10 19 11 0 := joinBlocks b712 b715
  have b717 : edgeBlock 10 19 9 2048 := by decide +kernel
  have b718 : edgeBlock 10 19 9 2560 := by decide +kernel
  have b719 : edgeBlock 10 19 10 2048 := joinBlocks b717 b718
  have b720 : edgeBlock 10 19 10 3072 := by decide +kernel
  have b721 : edgeBlock 10 19 11 2048 := joinBlocks b719 b720
  have b722 : edgeBlock 10 19 12 0 := joinBlocks b716 b721
  have b723 : passed 11 19 := fromEdges (by decide +kernel) b722
  have b724 : seedBlock 0 0 := seedFromChild b723
  have b725 : seedBlock 0 1 := by decide +kernel
  have b726 : seedBlock 1 0 := joinBlocks b724 b725
  have b727 : edgeBlock 8 769 2 0 := by decide +kernel
  have b728 : edgeBlock 7 11321 2 0 := by decide +kernel
  have b729 : edgeBlock 7 11321 2 4 := by decide +kernel
  have b730 : edgeBlock 7 11321 3 0 := joinBlocks b728 b729
  have b731 : edgeBlock 7 11321 3 8 := by decide +kernel
  have b732 : edgeBlock 7 11321 4 0 := joinBlocks b730 b731
  have b733 : edgeBlock 7 11321 4 16 := by decide +kernel
  have b734 : edgeBlock 7 11321 5 0 := joinBlocks b732 b733
  have b735 : edgeBlock 7 11321 5 32 := by decide +kernel
  exact ⟨b726, b727, b734, b735⟩

set_option maxHeartbeats 0 in
private theorem grp23 : edgeBlock 9 103 0 0 := by
  have b736 : edgeBlock 7 11321 6 0 := joinBlocks grp22.2.2.1 grp22.2.2.2
  have b737 : edgeBlock 7 11321 6 64 := by decide +kernel
  have b738 : edgeBlock 7 11321 7 0 := joinBlocks b736 b737
  have b739 : edgeBlock 7 11321 7 128 := by decide +kernel
  have b740 : edgeBlock 7 11321 8 0 := joinBlocks b738 b739
  have b741 : edgeBlock 7 11321 8 256 := by decide +kernel
  have b742 : edgeBlock 7 11321 9 0 := joinBlocks b740 b741
  have b743 : passed 8 11321 := fromEdges (by decide +kernel) b742
  have b744 : edgeBlock 8 769 0 4 := fromChild (p := 11321) (by decide +kernel) b743
  have b745 : edgeBlock 8 769 0 5 := by decide +kernel
  have b746 : edgeBlock 8 769 1 4 := joinBlocks b744 b745
  have b747 : edgeBlock 8 769 1 6 := by decide +kernel
  have b748 : edgeBlock 8 769 2 4 := joinBlocks b746 b747
  have b749 : edgeBlock 8 769 3 0 := joinBlocks grp22.2.1 b748
  have b750 : edgeBlock 8 769 3 8 := by decide +kernel
  have b751 : edgeBlock 8 769 4 0 := joinBlocks b749 b750
  have b752 : edgeBlock 8 769 4 16 := by decide +kernel
  have b753 : edgeBlock 8 769 5 0 := joinBlocks b751 b752
  have b754 : edgeBlock 8 769 5 32 := by decide +kernel
  have b755 : edgeBlock 8 769 6 0 := joinBlocks b753 b754
  have b756 : edgeBlock 8 769 6 64 := by decide +kernel
  have b757 : edgeBlock 8 769 7 0 := joinBlocks b755 b756
  have b758 : edgeBlock 8 769 7 128 := by decide +kernel
  have b759 : edgeBlock 8 769 8 0 := joinBlocks b757 b758
  have b760 : edgeBlock 8 769 8 256 := by decide +kernel
  have b761 : edgeBlock 8 769 9 0 := joinBlocks b759 b760
  have b762 : edgeBlock 8 769 9 512 := by decide +kernel
  have b763 : edgeBlock 8 769 10 0 := joinBlocks b761 b762
  have b764 : edgeBlock 8 769 10 1024 := by decide +kernel
  have b765 : edgeBlock 8 769 11 0 := joinBlocks b763 b764
  have b766 : passed 9 769 := fromEdges (by decide +kernel) b765
  have b767 : edgeBlock 9 103 0 0 := fromChild (p := 769) (by decide +kernel) b766
  exact b767

set_option maxHeartbeats 0 in
private theorem grp24 : edgeBlock 8 557 1 0 ∧ edgeBlock 8 557 0 2 ∧ edgeBlock 5 193741 8 0 ∧ edgeBlock 5 193741 8 256 := by
  have b768 : edgeBlock 8 557 1 0 := by decide +kernel
  have b769 : edgeBlock 8 557 0 2 := by decide +kernel
  have b770 : edgeBlock 4 524599 4 0 := by decide +kernel
  have b771 : edgeBlock 4 524599 4 16 := by decide +kernel
  have b772 : edgeBlock 4 524599 5 0 := joinBlocks b770 b771
  have b773 : edgeBlock 4 524599 5 32 := by decide +kernel
  have b774 : edgeBlock 4 524599 6 0 := joinBlocks b772 b773
  have b775 : edgeBlock 4 524599 6 64 := by decide +kernel
  have b776 : edgeBlock 4 524599 7 0 := joinBlocks b774 b775
  have b777 : edgeBlock 4 524599 7 128 := by decide +kernel
  have b778 : edgeBlock 4 524599 8 0 := joinBlocks b776 b777
  have b779 : edgeBlock 4 524599 8 256 := by decide +kernel
  have b780 : edgeBlock 4 524599 9 0 := joinBlocks b778 b779
  have b781 : passed 5 524599 := fromEdges (by decide +kernel) b780
  have b782 : edgeBlock 5 193741 0 0 := fromChild (p := 524599) (by decide +kernel) b781
  have b783 : edgeBlock 5 193741 0 1 := by decide +kernel
  have b784 : edgeBlock 5 193741 1 0 := joinBlocks b782 b783
  have b785 : edgeBlock 5 193741 1 2 := by decide +kernel
  have b786 : edgeBlock 5 193741 2 0 := joinBlocks b784 b785
  have b787 : edgeBlock 5 193741 2 4 := by decide +kernel
  have b788 : edgeBlock 5 193741 3 0 := joinBlocks b786 b787
  have b789 : edgeBlock 5 193741 3 8 := by decide +kernel
  have b790 : edgeBlock 5 193741 4 0 := joinBlocks b788 b789
  have b791 : edgeBlock 5 193741 4 16 := by decide +kernel
  have b792 : edgeBlock 5 193741 5 0 := joinBlocks b790 b791
  have b793 : edgeBlock 5 193741 5 32 := by decide +kernel
  have b794 : edgeBlock 5 193741 6 0 := joinBlocks b792 b793
  have b795 : edgeBlock 5 193741 6 64 := by decide +kernel
  have b796 : edgeBlock 5 193741 7 0 := joinBlocks b794 b795
  have b797 : edgeBlock 5 193741 7 128 := by decide +kernel
  have b798 : edgeBlock 5 193741 8 0 := joinBlocks b796 b797
  have b799 : edgeBlock 5 193741 8 256 := by decide +kernel
  exact ⟨b768, b769, b798, b799⟩

set_option maxHeartbeats 0 in
private theorem grp25 : edgeBlock 7 7933 3 0 ∧ edgeBlock 7 7933 2 8 := by
  have b800 : edgeBlock 5 193741 9 0 := joinBlocks grp24.2.2.1 grp24.2.2.2
  have b801 : passed 6 193741 := fromEdges (by decide +kernel) b800
  have b802 : edgeBlock 6 36697 0 0 := fromChild (p := 193741) (by decide +kernel) b801
  have b803 : edgeBlock 6 36697 0 1 := by decide +kernel
  have b804 : edgeBlock 6 36697 1 0 := joinBlocks b802 b803
  have b805 : edgeBlock 6 36697 1 2 := by decide +kernel
  have b806 : edgeBlock 6 36697 2 0 := joinBlocks b804 b805
  have b807 : edgeBlock 6 36697 1 4 := by decide +kernel
  have b808 : edgeBlock 6 36697 1 6 := by decide +kernel
  have b809 : edgeBlock 6 36697 2 4 := joinBlocks b807 b808
  have b810 : edgeBlock 6 36697 3 0 := joinBlocks b806 b809
  have b811 : edgeBlock 6 36697 3 8 := by decide +kernel
  have b812 : edgeBlock 6 36697 4 0 := joinBlocks b810 b811
  have b813 : edgeBlock 6 36697 4 16 := by decide +kernel
  have b814 : edgeBlock 6 36697 5 0 := joinBlocks b812 b813
  have b815 : edgeBlock 6 36697 5 32 := by decide +kernel
  have b816 : edgeBlock 6 36697 6 0 := joinBlocks b814 b815
  have b817 : edgeBlock 6 36697 6 64 := by decide +kernel
  have b818 : edgeBlock 6 36697 7 0 := joinBlocks b816 b817
  have b819 : edgeBlock 6 36697 7 128 := by decide +kernel
  have b820 : edgeBlock 6 36697 8 0 := joinBlocks b818 b819
  have b821 : edgeBlock 6 36697 8 256 := by decide +kernel
  have b822 : edgeBlock 6 36697 9 0 := joinBlocks b820 b821
  have b823 : passed 7 36697 := fromEdges (by decide +kernel) b822
  have b824 : edgeBlock 7 7933 0 0 := fromChild (p := 36697) (by decide +kernel) b823
  have b825 : edgeBlock 7 7933 0 1 := by decide +kernel
  have b826 : edgeBlock 7 7933 1 0 := joinBlocks b824 b825
  have b827 : edgeBlock 7 7933 1 2 := by decide +kernel
  have b828 : edgeBlock 7 7933 2 0 := joinBlocks b826 b827
  have b829 : edgeBlock 7 7933 2 4 := by decide +kernel
  have b830 : edgeBlock 7 7933 3 0 := joinBlocks b828 b829
  have b831 : edgeBlock 7 7933 2 8 := by decide +kernel
  exact ⟨b830, b831⟩

set_option maxHeartbeats 0 in
private theorem grp26 : edgeBlock 8 557 2 0 ∧ edgeBlock 6 25453 10 0 := by
  have b832 : edgeBlock 7 7933 2 12 := by decide +kernel
  have b833 : edgeBlock 7 7933 3 8 := joinBlocks grp25.2 b832
  have b834 : edgeBlock 7 7933 4 0 := joinBlocks grp25.1 b833
  have b835 : edgeBlock 7 7933 4 16 := by decide +kernel
  have b836 : edgeBlock 7 7933 5 0 := joinBlocks b834 b835
  have b837 : edgeBlock 7 7933 5 32 := by decide +kernel
  have b838 : edgeBlock 7 7933 6 0 := joinBlocks b836 b837
  have b839 : edgeBlock 7 7933 6 64 := by decide +kernel
  have b840 : edgeBlock 7 7933 7 0 := joinBlocks b838 b839
  have b841 : edgeBlock 7 7933 7 128 := by decide +kernel
  have b842 : edgeBlock 7 7933 8 0 := joinBlocks b840 b841
  have b843 : edgeBlock 7 7933 8 256 := by decide +kernel
  have b844 : edgeBlock 7 7933 9 0 := joinBlocks b842 b843
  have b845 : edgeBlock 7 7933 9 512 := by decide +kernel
  have b846 : edgeBlock 7 7933 10 0 := joinBlocks b844 b845
  have b847 : passed 8 7933 := fromEdges (by decide +kernel) b846
  have b848 : edgeBlock 8 557 0 3 := fromChild (p := 7933) (by decide +kernel) b847
  have b849 : edgeBlock 8 557 1 2 := joinBlocks grp24.2.1 b848
  have b850 : edgeBlock 8 557 2 0 := joinBlocks grp24.1 b849
  have b851 : edgeBlock 6 25453 4 0 := by decide +kernel
  have b852 : edgeBlock 6 25453 4 16 := by decide +kernel
  have b853 : edgeBlock 6 25453 5 0 := joinBlocks b851 b852
  have b854 : edgeBlock 6 25453 5 32 := by decide +kernel
  have b855 : edgeBlock 6 25453 6 0 := joinBlocks b853 b854
  have b856 : edgeBlock 6 25453 6 64 := by decide +kernel
  have b857 : edgeBlock 6 25453 7 0 := joinBlocks b855 b856
  have b858 : edgeBlock 6 25453 7 128 := by decide +kernel
  have b859 : edgeBlock 6 25453 8 0 := joinBlocks b857 b858
  have b860 : edgeBlock 6 25453 8 256 := by decide +kernel
  have b861 : edgeBlock 6 25453 9 0 := joinBlocks b859 b860
  have b862 : edgeBlock 6 25453 9 512 := by decide +kernel
  have b863 : edgeBlock 6 25453 10 0 := joinBlocks b861 b862
  exact ⟨b850, b863⟩

set_option maxHeartbeats 0 in
private theorem grp27 : edgeBlock 8 557 1 4 ∧ edgeBlock 8 557 0 6 ∧ edgeBlock 7 15013 4 0 := by
  have b864 : passed 7 25453 := fromEdges (by decide +kernel) grp26.2
  have b865 : edgeBlock 7 4679 0 0 := fromChild (p := 25453) (by decide +kernel) b864
  have b866 : edgeBlock 7 4679 0 1 := by decide +kernel
  have b867 : edgeBlock 7 4679 1 0 := joinBlocks b865 b866
  have b868 : edgeBlock 7 4679 1 2 := by decide +kernel
  have b869 : edgeBlock 7 4679 2 0 := joinBlocks b867 b868
  have b870 : edgeBlock 7 4679 2 4 := by decide +kernel
  have b871 : edgeBlock 7 4679 3 0 := joinBlocks b869 b870
  have b872 : edgeBlock 7 4679 3 8 := by decide +kernel
  have b873 : edgeBlock 7 4679 4 0 := joinBlocks b871 b872
  have b874 : edgeBlock 7 4679 4 16 := by decide +kernel
  have b875 : edgeBlock 7 4679 5 0 := joinBlocks b873 b874
  have b876 : edgeBlock 7 4679 5 32 := by decide +kernel
  have b877 : edgeBlock 7 4679 6 0 := joinBlocks b875 b876
  have b878 : edgeBlock 7 4679 6 64 := by decide +kernel
  have b879 : edgeBlock 7 4679 7 0 := joinBlocks b877 b878
  have b880 : edgeBlock 7 4679 7 128 := by decide +kernel
  have b881 : edgeBlock 7 4679 8 0 := joinBlocks b879 b880
  have b882 : edgeBlock 7 4679 8 256 := by decide +kernel
  have b883 : edgeBlock 7 4679 9 0 := joinBlocks b881 b882
  have b884 : edgeBlock 7 4679 9 512 := by decide +kernel
  have b885 : edgeBlock 7 4679 10 0 := joinBlocks b883 b884
  have b886 : passed 8 4679 := fromEdges (by decide +kernel) b885
  have b887 : edgeBlock 8 557 0 4 := fromChild (p := 4679) (by decide +kernel) b886
  have b888 : edgeBlock 8 557 0 5 := by decide +kernel
  have b889 : edgeBlock 8 557 1 4 := joinBlocks b887 b888
  have b890 : edgeBlock 8 557 0 6 := by decide +kernel
  have b891 : edgeBlock 7 15013 2 0 := by decide +kernel
  have b892 : edgeBlock 7 15013 2 4 := by decide +kernel
  have b893 : edgeBlock 7 15013 3 0 := joinBlocks b891 b892
  have b894 : edgeBlock 7 15013 3 8 := by decide +kernel
  have b895 : edgeBlock 7 15013 4 0 := joinBlocks b893 b894
  exact ⟨b889, b890, b895⟩

set_option maxHeartbeats 0 in
private theorem grp28 : edgeBlock 8 557 3 0 ∧ edgeBlock 8 557 2 8 := by
  have b896 : edgeBlock 7 15013 4 16 := by decide +kernel
  have b897 : edgeBlock 7 15013 5 0 := joinBlocks grp27.2.2 b896
  have b898 : edgeBlock 7 15013 5 32 := by decide +kernel
  have b899 : edgeBlock 7 15013 6 0 := joinBlocks b897 b898
  have b900 : edgeBlock 7 15013 6 64 := by decide +kernel
  have b901 : edgeBlock 7 15013 7 0 := joinBlocks b899 b900
  have b902 : edgeBlock 7 15013 7 128 := by decide +kernel
  have b903 : edgeBlock 7 15013 8 0 := joinBlocks b901 b902
  have b904 : edgeBlock 7 15013 8 256 := by decide +kernel
  have b905 : edgeBlock 7 15013 9 0 := joinBlocks b903 b904
  have b906 : passed 8 15013 := fromEdges (by decide +kernel) b905
  have b907 : edgeBlock 8 557 0 7 := fromChild (p := 15013) (by decide +kernel) b906
  have b908 : edgeBlock 8 557 1 6 := joinBlocks grp27.2.1 b907
  have b909 : edgeBlock 8 557 2 4 := joinBlocks grp27.1 b908
  have b910 : edgeBlock 8 557 3 0 := joinBlocks grp26.1 b909
  have b911 : edgeBlock 8 557 0 8 := by decide +kernel
  have b912 : edgeBlock 7 13331 7 0 := by decide +kernel
  have b913 : edgeBlock 7 13331 7 128 := by decide +kernel
  have b914 : edgeBlock 7 13331 8 0 := joinBlocks b912 b913
  have b915 : edgeBlock 7 13331 8 256 := by decide +kernel
  have b916 : edgeBlock 7 13331 9 0 := joinBlocks b914 b915
  have b917 : passed 8 13331 := fromEdges (by decide +kernel) b916
  have b918 : edgeBlock 8 557 0 9 := fromChild (p := 13331) (by decide +kernel) b917
  have b919 : edgeBlock 8 557 1 8 := joinBlocks b911 b918
  have b920 : edgeBlock 7 10651 8 0 := by decide +kernel
  have b921 : edgeBlock 7 10651 8 256 := by decide +kernel
  have b922 : edgeBlock 7 10651 9 0 := joinBlocks b920 b921
  have b923 : passed 8 10651 := fromEdges (by decide +kernel) b922
  have b924 : edgeBlock 8 557 0 10 := fromChild (p := 10651) (by decide +kernel) b923
  have b925 : edgeBlock 8 557 0 11 := by decide +kernel
  have b926 : edgeBlock 8 557 1 10 := joinBlocks b924 b925
  have b927 : edgeBlock 8 557 2 8 := joinBlocks b919 b926
  exact ⟨b910, b927⟩

set_option maxHeartbeats 0 in
private theorem grp29 : edgeBlock 8 557 7 0 ∧ edgeBlock 8 557 7 128 := by
  have b928 : edgeBlock 7 9791 3 0 := by decide +kernel
  have b929 : edgeBlock 7 9791 3 8 := by decide +kernel
  have b930 : edgeBlock 7 9791 4 0 := joinBlocks b928 b929
  have b931 : edgeBlock 7 9791 4 16 := by decide +kernel
  have b932 : edgeBlock 7 9791 5 0 := joinBlocks b930 b931
  have b933 : edgeBlock 7 9791 5 32 := by decide +kernel
  have b934 : edgeBlock 7 9791 6 0 := joinBlocks b932 b933
  have b935 : edgeBlock 7 9791 6 64 := by decide +kernel
  have b936 : edgeBlock 7 9791 7 0 := joinBlocks b934 b935
  have b937 : edgeBlock 7 9791 7 128 := by decide +kernel
  have b938 : edgeBlock 7 9791 8 0 := joinBlocks b936 b937
  have b939 : edgeBlock 7 9791 8 256 := by decide +kernel
  have b940 : edgeBlock 7 9791 9 0 := joinBlocks b938 b939
  have b941 : passed 8 9791 := fromEdges (by decide +kernel) b940
  have b942 : edgeBlock 8 557 0 12 := fromChild (p := 9791) (by decide +kernel) b941
  have b943 : edgeBlock 8 557 0 13 := by decide +kernel
  have b944 : edgeBlock 8 557 1 12 := joinBlocks b942 b943
  have b945 : edgeBlock 8 557 1 14 := by decide +kernel
  have b946 : edgeBlock 8 557 2 12 := joinBlocks b944 b945
  have b947 : edgeBlock 8 557 3 8 := joinBlocks grp28.2 b946
  have b948 : edgeBlock 8 557 4 0 := joinBlocks grp28.1 b947
  have b949 : edgeBlock 8 557 4 16 := by decide +kernel
  have b950 : edgeBlock 8 557 5 0 := joinBlocks b948 b949
  have b951 : edgeBlock 8 557 3 32 := by decide +kernel
  have b952 : edgeBlock 8 557 3 40 := by decide +kernel
  have b953 : edgeBlock 8 557 4 32 := joinBlocks b951 b952
  have b954 : edgeBlock 8 557 4 48 := by decide +kernel
  have b955 : edgeBlock 8 557 5 32 := joinBlocks b953 b954
  have b956 : edgeBlock 8 557 6 0 := joinBlocks b950 b955
  have b957 : edgeBlock 8 557 6 64 := by decide +kernel
  have b958 : edgeBlock 8 557 7 0 := joinBlocks b956 b957
  have b959 : edgeBlock 8 557 7 128 := by decide +kernel
  exact ⟨b958, b959⟩

set_option maxHeartbeats 0 in
private theorem grp30 : edgeBlock 9 103 2 0 ∧ edgeBlock 9 103 1 4 ∧ edgeBlock 9 103 0 6 ∧ edgeBlock 7 6899 7 0 ∧ edgeBlock 7 6899 7 128 := by
  have b960 : edgeBlock 8 557 8 0 := joinBlocks grp29.1 grp29.2
  have b961 : edgeBlock 8 557 8 256 := by decide +kernel
  have b962 : edgeBlock 8 557 9 0 := joinBlocks b960 b961
  have b963 : edgeBlock 8 557 9 512 := by decide +kernel
  have b964 : edgeBlock 8 557 10 0 := joinBlocks b962 b963
  have b965 : edgeBlock 8 557 9 1024 := by decide +kernel
  have b966 : edgeBlock 8 557 9 1536 := by decide +kernel
  have b967 : edgeBlock 8 557 10 1024 := joinBlocks b965 b966
  have b968 : edgeBlock 8 557 11 0 := joinBlocks b964 b967
  have b969 : passed 9 557 := fromEdges (by decide +kernel) b968
  have b970 : edgeBlock 9 103 0 1 := fromChild (p := 557) (by decide +kernel) b969
  have b971 : edgeBlock 9 103 1 0 := joinBlocks grp23 b970
  have b972 : edgeBlock 9 103 1 2 := by decide +kernel
  have b973 : edgeBlock 9 103 2 0 := joinBlocks b971 b972
  have b974 : edgeBlock 9 103 1 4 := by decide +kernel
  have b975 : edgeBlock 9 103 0 6 := by decide +kernel
  have b976 : edgeBlock 7 6899 2 0 := by decide +kernel
  have b977 : edgeBlock 7 6899 1 4 := by decide +kernel
  have b978 : edgeBlock 7 6899 0 6 := by decide +kernel
  have b979 : edgeBlock 7 6899 0 7 := by decide +kernel
  have b980 : edgeBlock 7 6899 1 6 := joinBlocks b978 b979
  have b981 : edgeBlock 7 6899 2 4 := joinBlocks b977 b980
  have b982 : edgeBlock 7 6899 3 0 := joinBlocks b976 b981
  have b983 : edgeBlock 7 6899 3 8 := by decide +kernel
  have b984 : edgeBlock 7 6899 4 0 := joinBlocks b982 b983
  have b985 : edgeBlock 7 6899 4 16 := by decide +kernel
  have b986 : edgeBlock 7 6899 5 0 := joinBlocks b984 b985
  have b987 : edgeBlock 7 6899 5 32 := by decide +kernel
  have b988 : edgeBlock 7 6899 6 0 := joinBlocks b986 b987
  have b989 : edgeBlock 7 6899 6 64 := by decide +kernel
  have b990 : edgeBlock 7 6899 7 0 := joinBlocks b988 b989
  have b991 : edgeBlock 7 6899 7 128 := by decide +kernel
  exact ⟨b973, b974, b975, b990, b991⟩

set_option maxHeartbeats 0 in
private theorem grp31 : edgeBlock 9 103 3 0 := by
  have b992 : edgeBlock 7 6899 8 0 := joinBlocks grp30.2.2.2.1 grp30.2.2.2.2
  have b993 : edgeBlock 7 6899 8 256 := by decide +kernel
  have b994 : edgeBlock 7 6899 9 0 := joinBlocks b992 b993
  have b995 : edgeBlock 7 6899 9 512 := by decide +kernel
  have b996 : edgeBlock 7 6899 10 0 := joinBlocks b994 b995
  have b997 : passed 8 6899 := fromEdges (by decide +kernel) b996
  have b998 : edgeBlock 8 1327 0 0 := fromChild (p := 6899) (by decide +kernel) b997
  have b999 : edgeBlock 8 1327 0 1 := by decide +kernel
  have b1000 : edgeBlock 8 1327 1 0 := joinBlocks b998 b999
  have b1001 : edgeBlock 8 1327 1 2 := by decide +kernel
  have b1002 : edgeBlock 8 1327 2 0 := joinBlocks b1000 b1001
  have b1003 : edgeBlock 8 1327 2 4 := by decide +kernel
  have b1004 : edgeBlock 8 1327 3 0 := joinBlocks b1002 b1003
  have b1005 : edgeBlock 8 1327 3 8 := by decide +kernel
  have b1006 : edgeBlock 8 1327 4 0 := joinBlocks b1004 b1005
  have b1007 : edgeBlock 8 1327 4 16 := by decide +kernel
  have b1008 : edgeBlock 8 1327 5 0 := joinBlocks b1006 b1007
  have b1009 : edgeBlock 8 1327 5 32 := by decide +kernel
  have b1010 : edgeBlock 8 1327 6 0 := joinBlocks b1008 b1009
  have b1011 : edgeBlock 8 1327 6 64 := by decide +kernel
  have b1012 : edgeBlock 8 1327 7 0 := joinBlocks b1010 b1011
  have b1013 : edgeBlock 8 1327 7 128 := by decide +kernel
  have b1014 : edgeBlock 8 1327 8 0 := joinBlocks b1012 b1013
  have b1015 : edgeBlock 8 1327 8 256 := by decide +kernel
  have b1016 : edgeBlock 8 1327 9 0 := joinBlocks b1014 b1015
  have b1017 : edgeBlock 8 1327 9 512 := by decide +kernel
  have b1018 : edgeBlock 8 1327 10 0 := joinBlocks b1016 b1017
  have b1019 : passed 9 1327 := fromEdges (by decide +kernel) b1018
  have b1020 : edgeBlock 9 103 0 7 := fromChild (p := 1327) (by decide +kernel) b1019
  have b1021 : edgeBlock 9 103 1 6 := joinBlocks grp30.2.2.1 b1020
  have b1022 : edgeBlock 9 103 2 4 := joinBlocks grp30.2.1 b1021
  have b1023 : edgeBlock 9 103 3 0 := joinBlocks grp30.1 b1022
  exact b1023

set_option maxHeartbeats 0 in
private theorem grp32 : edgeBlock 9 103 4 0 ∧ edgeBlock 6 55487 8 0 ∧ edgeBlock 6 55487 8 256 := by
  have b1024 : edgeBlock 9 103 0 8 := by decide +kernel
  have b1025 : edgeBlock 8 2089 4 0 := by decide +kernel
  have b1026 : edgeBlock 8 2089 4 16 := by decide +kernel
  have b1027 : edgeBlock 8 2089 5 0 := joinBlocks b1025 b1026
  have b1028 : edgeBlock 8 2089 5 32 := by decide +kernel
  have b1029 : edgeBlock 8 2089 6 0 := joinBlocks b1027 b1028
  have b1030 : edgeBlock 8 2089 6 64 := by decide +kernel
  have b1031 : edgeBlock 8 2089 7 0 := joinBlocks b1029 b1030
  have b1032 : edgeBlock 8 2089 7 128 := by decide +kernel
  have b1033 : edgeBlock 8 2089 8 0 := joinBlocks b1031 b1032
  have b1034 : edgeBlock 8 2089 8 256 := by decide +kernel
  have b1035 : edgeBlock 8 2089 9 0 := joinBlocks b1033 b1034
  have b1036 : passed 9 2089 := fromEdges (by decide +kernel) b1035
  have b1037 : edgeBlock 9 103 0 9 := fromChild (p := 2089) (by decide +kernel) b1036
  have b1038 : edgeBlock 9 103 1 8 := joinBlocks b1024 b1037
  have b1039 : edgeBlock 9 103 1 10 := by decide +kernel
  have b1040 : edgeBlock 9 103 2 8 := joinBlocks b1038 b1039
  have b1041 : edgeBlock 9 103 0 12 := by decide +kernel
  have b1042 : edgeBlock 8 2531 7 0 := by decide +kernel
  have b1043 : edgeBlock 8 2531 7 128 := by decide +kernel
  have b1044 : edgeBlock 8 2531 8 0 := joinBlocks b1042 b1043
  have b1045 : edgeBlock 8 2531 8 256 := by decide +kernel
  have b1046 : edgeBlock 8 2531 9 0 := joinBlocks b1044 b1045
  have b1047 : passed 9 2531 := fromEdges (by decide +kernel) b1046
  have b1048 : edgeBlock 9 103 0 13 := fromChild (p := 2531) (by decide +kernel) b1047
  have b1049 : edgeBlock 9 103 1 12 := joinBlocks b1041 b1048
  have b1050 : edgeBlock 9 103 1 14 := by decide +kernel
  have b1051 : edgeBlock 9 103 2 12 := joinBlocks b1049 b1050
  have b1052 : edgeBlock 9 103 3 8 := joinBlocks b1040 b1051
  have b1053 : edgeBlock 9 103 4 0 := joinBlocks grp31 b1052
  have b1054 : edgeBlock 6 55487 8 0 := by decide +kernel
  have b1055 : edgeBlock 6 55487 8 256 := by decide +kernel
  exact ⟨b1053, b1054, b1055⟩

set_option maxHeartbeats 0 in
private theorem grp33 : edgeBlock 8 3191 4 0 ∧ edgeBlock 8 3191 4 16 := by
  have b1056 : edgeBlock 6 55487 9 0 := joinBlocks grp32.2.1 grp32.2.2
  have b1057 : passed 7 55487 := fromEdges (by decide +kernel) b1056
  have b1058 : edgeBlock 7 12959 0 0 := fromChild (p := 55487) (by decide +kernel) b1057
  have b1059 : edgeBlock 7 12959 0 1 := by decide +kernel
  have b1060 : edgeBlock 7 12959 1 0 := joinBlocks b1058 b1059
  have b1061 : edgeBlock 7 12959 1 2 := by decide +kernel
  have b1062 : edgeBlock 7 12959 2 0 := joinBlocks b1060 b1061
  have b1063 : edgeBlock 7 12959 2 4 := by decide +kernel
  have b1064 : edgeBlock 7 12959 3 0 := joinBlocks b1062 b1063
  have b1065 : edgeBlock 7 12959 3 8 := by decide +kernel
  have b1066 : edgeBlock 7 12959 4 0 := joinBlocks b1064 b1065
  have b1067 : edgeBlock 7 12959 4 16 := by decide +kernel
  have b1068 : edgeBlock 7 12959 5 0 := joinBlocks b1066 b1067
  have b1069 : edgeBlock 7 12959 5 32 := by decide +kernel
  have b1070 : edgeBlock 7 12959 6 0 := joinBlocks b1068 b1069
  have b1071 : edgeBlock 7 12959 6 64 := by decide +kernel
  have b1072 : edgeBlock 7 12959 7 0 := joinBlocks b1070 b1071
  have b1073 : edgeBlock 7 12959 7 128 := by decide +kernel
  have b1074 : edgeBlock 7 12959 8 0 := joinBlocks b1072 b1073
  have b1075 : edgeBlock 7 12959 8 256 := by decide +kernel
  have b1076 : edgeBlock 7 12959 9 0 := joinBlocks b1074 b1075
  have b1077 : passed 8 12959 := fromEdges (by decide +kernel) b1076
  have b1078 : edgeBlock 8 3191 0 0 := fromChild (p := 12959) (by decide +kernel) b1077
  have b1079 : edgeBlock 8 3191 0 1 := by decide +kernel
  have b1080 : edgeBlock 8 3191 1 0 := joinBlocks b1078 b1079
  have b1081 : edgeBlock 8 3191 1 2 := by decide +kernel
  have b1082 : edgeBlock 8 3191 2 0 := joinBlocks b1080 b1081
  have b1083 : edgeBlock 8 3191 2 4 := by decide +kernel
  have b1084 : edgeBlock 8 3191 3 0 := joinBlocks b1082 b1083
  have b1085 : edgeBlock 8 3191 3 8 := by decide +kernel
  have b1086 : edgeBlock 8 3191 4 0 := joinBlocks b1084 b1085
  have b1087 : edgeBlock 8 3191 4 16 := by decide +kernel
  exact ⟨b1086, b1087⟩

set_option maxHeartbeats 0 in
private theorem grp34 : edgeBlock 9 103 3 16 ∧ edgeBlock 9 103 2 24 ∧ edgeBlock 8 6691 2 0 ∧ edgeBlock 8 6691 2 4 := by
  have b1088 : edgeBlock 8 3191 5 0 := joinBlocks grp33.1 grp33.2
  have b1089 : edgeBlock 8 3191 5 32 := by decide +kernel
  have b1090 : edgeBlock 8 3191 6 0 := joinBlocks b1088 b1089
  have b1091 : edgeBlock 8 3191 6 64 := by decide +kernel
  have b1092 : edgeBlock 8 3191 7 0 := joinBlocks b1090 b1091
  have b1093 : edgeBlock 8 3191 7 128 := by decide +kernel
  have b1094 : edgeBlock 8 3191 8 0 := joinBlocks b1092 b1093
  have b1095 : edgeBlock 8 3191 8 256 := by decide +kernel
  have b1096 : edgeBlock 8 3191 9 0 := joinBlocks b1094 b1095
  have b1097 : passed 9 3191 := fromEdges (by decide +kernel) b1096
  have b1098 : edgeBlock 9 103 0 16 := fromChild (p := 3191) (by decide +kernel) b1097
  have b1099 : edgeBlock 9 103 0 17 := by decide +kernel
  have b1100 : edgeBlock 9 103 1 16 := joinBlocks b1098 b1099
  have b1101 : edgeBlock 9 103 1 18 := by decide +kernel
  have b1102 : edgeBlock 9 103 2 16 := joinBlocks b1100 b1101
  have b1103 : edgeBlock 9 103 2 20 := by decide +kernel
  have b1104 : edgeBlock 9 103 3 16 := joinBlocks b1102 b1103
  have b1105 : edgeBlock 9 103 2 24 := by decide +kernel
  have b1106 : edgeBlock 8 6691 0 0 := by decide +kernel
  have b1107 : edgeBlock 7 44909 4 0 := by decide +kernel
  have b1108 : edgeBlock 7 44909 4 16 := by decide +kernel
  have b1109 : edgeBlock 7 44909 5 0 := joinBlocks b1107 b1108
  have b1110 : edgeBlock 7 44909 5 32 := by decide +kernel
  have b1111 : edgeBlock 7 44909 6 0 := joinBlocks b1109 b1110
  have b1112 : edgeBlock 7 44909 6 64 := by decide +kernel
  have b1113 : edgeBlock 7 44909 7 0 := joinBlocks b1111 b1112
  have b1114 : passed 8 44909 := fromEdges (by decide +kernel) b1113
  have b1115 : edgeBlock 8 6691 0 1 := fromChild (p := 44909) (by decide +kernel) b1114
  have b1116 : edgeBlock 8 6691 1 0 := joinBlocks b1106 b1115
  have b1117 : edgeBlock 8 6691 1 2 := by decide +kernel
  have b1118 : edgeBlock 8 6691 2 0 := joinBlocks b1116 b1117
  have b1119 : edgeBlock 8 6691 2 4 := by decide +kernel
  exact ⟨b1104, b1105, b1118, b1119⟩

set_option maxHeartbeats 0 in
private theorem grp35 : edgeBlock 9 103 7 0 := by
  have b1120 : edgeBlock 8 6691 3 0 := joinBlocks grp34.2.2.1 grp34.2.2.2
  have b1121 : edgeBlock 8 6691 3 8 := by decide +kernel
  have b1122 : edgeBlock 8 6691 4 0 := joinBlocks b1120 b1121
  have b1123 : edgeBlock 8 6691 4 16 := by decide +kernel
  have b1124 : edgeBlock 8 6691 5 0 := joinBlocks b1122 b1123
  have b1125 : edgeBlock 8 6691 5 32 := by decide +kernel
  have b1126 : edgeBlock 8 6691 6 0 := joinBlocks b1124 b1125
  have b1127 : edgeBlock 8 6691 6 64 := by decide +kernel
  have b1128 : edgeBlock 8 6691 7 0 := joinBlocks b1126 b1127
  have b1129 : edgeBlock 8 6691 7 128 := by decide +kernel
  have b1130 : edgeBlock 8 6691 8 0 := joinBlocks b1128 b1129
  have b1131 : passed 9 6691 := fromEdges (by decide +kernel) b1130
  have b1132 : edgeBlock 9 103 0 28 := fromChild (p := 6691) (by decide +kernel) b1131
  have b1133 : edgeBlock 9 103 0 29 := by decide +kernel
  have b1134 : edgeBlock 9 103 1 28 := joinBlocks b1132 b1133
  have b1135 : edgeBlock 9 103 1 30 := by decide +kernel
  have b1136 : edgeBlock 9 103 2 28 := joinBlocks b1134 b1135
  have b1137 : edgeBlock 9 103 3 24 := joinBlocks grp34.2.1 b1136
  have b1138 : edgeBlock 9 103 4 16 := joinBlocks grp34.1 b1137
  have b1139 : edgeBlock 9 103 5 0 := joinBlocks grp32.1 b1138
  have b1140 : edgeBlock 9 103 2 32 := by decide +kernel
  have b1141 : edgeBlock 9 103 2 36 := by decide +kernel
  have b1142 : edgeBlock 9 103 3 32 := joinBlocks b1140 b1141
  have b1143 : edgeBlock 9 103 3 40 := by decide +kernel
  have b1144 : edgeBlock 9 103 4 32 := joinBlocks b1142 b1143
  have b1145 : edgeBlock 9 103 4 48 := by decide +kernel
  have b1146 : edgeBlock 9 103 5 32 := joinBlocks b1144 b1145
  have b1147 : edgeBlock 9 103 6 0 := joinBlocks b1139 b1146
  have b1148 : edgeBlock 9 103 5 64 := by decide +kernel
  have b1149 : edgeBlock 9 103 5 96 := by decide +kernel
  have b1150 : edgeBlock 9 103 6 64 := joinBlocks b1148 b1149
  have b1151 : edgeBlock 9 103 7 0 := joinBlocks b1147 b1150
  exact b1151

set_option maxHeartbeats 0 in
private theorem grp36 : edgeBlock 10 23 1 0 ∧ edgeBlock 10 23 0 2 ∧ edgeBlock 7 6481 10 0 := by
  have b1152 : edgeBlock 9 103 6 128 := by decide +kernel
  have b1153 : edgeBlock 9 103 6 192 := by decide +kernel
  have b1154 : edgeBlock 9 103 7 128 := joinBlocks b1152 b1153
  have b1155 : edgeBlock 9 103 8 0 := joinBlocks grp35 b1154
  have b1156 : edgeBlock 9 103 7 256 := by decide +kernel
  have b1157 : edgeBlock 9 103 7 384 := by decide +kernel
  have b1158 : edgeBlock 9 103 8 256 := joinBlocks b1156 b1157
  have b1159 : edgeBlock 9 103 9 0 := joinBlocks b1155 b1158
  have b1160 : edgeBlock 9 103 8 512 := by decide +kernel
  have b1161 : edgeBlock 9 103 8 768 := by decide +kernel
  have b1162 : edgeBlock 9 103 9 512 := joinBlocks b1160 b1161
  have b1163 : edgeBlock 9 103 10 0 := joinBlocks b1159 b1162
  have b1164 : edgeBlock 9 103 9 1024 := by decide +kernel
  have b1165 : edgeBlock 9 103 9 1536 := by decide +kernel
  have b1166 : edgeBlock 9 103 10 1024 := joinBlocks b1164 b1165
  have b1167 : edgeBlock 9 103 11 0 := joinBlocks b1163 b1166
  have b1168 : edgeBlock 9 103 10 2048 := by decide +kernel
  have b1169 : edgeBlock 9 103 10 3072 := by decide +kernel
  have b1170 : edgeBlock 9 103 11 2048 := joinBlocks b1168 b1169
  have b1171 : edgeBlock 9 103 12 0 := joinBlocks b1167 b1170
  have b1172 : passed 10 103 := fromEdges (by decide +kernel) b1171
  have b1173 : edgeBlock 10 23 0 0 := fromChild (p := 103) (by decide +kernel) b1172
  have b1174 : edgeBlock 10 23 0 1 := by decide +kernel
  have b1175 : edgeBlock 10 23 1 0 := joinBlocks b1173 b1174
  have b1176 : edgeBlock 10 23 0 2 := by decide +kernel
  have b1177 : edgeBlock 7 6481 7 0 := by decide +kernel
  have b1178 : edgeBlock 7 6481 7 128 := by decide +kernel
  have b1179 : edgeBlock 7 6481 8 0 := joinBlocks b1177 b1178
  have b1180 : edgeBlock 7 6481 8 256 := by decide +kernel
  have b1181 : edgeBlock 7 6481 9 0 := joinBlocks b1179 b1180
  have b1182 : edgeBlock 7 6481 9 512 := by decide +kernel
  have b1183 : edgeBlock 7 6481 10 0 := joinBlocks b1181 b1182
  exact ⟨b1175, b1176, b1183⟩

set_option maxHeartbeats 0 in
private theorem grp37 : edgeBlock 8 887 6 0 := by
  have b1184 : passed 8 6481 := fromEdges (by decide +kernel) grp36.2.2
  have b1185 : edgeBlock 8 887 0 0 := fromChild (p := 6481) (by decide +kernel) b1184
  have b1186 : edgeBlock 8 887 0 1 := by decide +kernel
  have b1187 : edgeBlock 8 887 1 0 := joinBlocks b1185 b1186
  have b1188 : edgeBlock 8 887 1 2 := by decide +kernel
  have b1189 : edgeBlock 8 887 2 0 := joinBlocks b1187 b1188
  have b1190 : edgeBlock 8 887 2 4 := by decide +kernel
  have b1191 : edgeBlock 8 887 3 0 := joinBlocks b1189 b1190
  have b1192 : edgeBlock 8 887 0 8 := by decide +kernel
  have b1193 : edgeBlock 7 18169 3 0 := by decide +kernel
  have b1194 : edgeBlock 7 18169 3 8 := by decide +kernel
  have b1195 : edgeBlock 7 18169 4 0 := joinBlocks b1193 b1194
  have b1196 : edgeBlock 7 18169 4 16 := by decide +kernel
  have b1197 : edgeBlock 7 18169 5 0 := joinBlocks b1195 b1196
  have b1198 : edgeBlock 7 18169 5 32 := by decide +kernel
  have b1199 : edgeBlock 7 18169 6 0 := joinBlocks b1197 b1198
  have b1200 : edgeBlock 7 18169 6 64 := by decide +kernel
  have b1201 : edgeBlock 7 18169 7 0 := joinBlocks b1199 b1200
  have b1202 : edgeBlock 7 18169 7 128 := by decide +kernel
  have b1203 : edgeBlock 7 18169 8 0 := joinBlocks b1201 b1202
  have b1204 : passed 8 18169 := fromEdges (by decide +kernel) b1203
  have b1205 : edgeBlock 8 887 0 9 := fromChild (p := 18169) (by decide +kernel) b1204
  have b1206 : edgeBlock 8 887 1 8 := joinBlocks b1192 b1205
  have b1207 : edgeBlock 8 887 1 10 := by decide +kernel
  have b1208 : edgeBlock 8 887 2 8 := joinBlocks b1206 b1207
  have b1209 : edgeBlock 8 887 2 12 := by decide +kernel
  have b1210 : edgeBlock 8 887 3 8 := joinBlocks b1208 b1209
  have b1211 : edgeBlock 8 887 4 0 := joinBlocks b1191 b1210
  have b1212 : edgeBlock 8 887 4 16 := by decide +kernel
  have b1213 : edgeBlock 8 887 5 0 := joinBlocks b1211 b1212
  have b1214 : edgeBlock 8 887 5 32 := by decide +kernel
  have b1215 : edgeBlock 8 887 6 0 := joinBlocks b1213 b1214
  exact b1215

set_option maxHeartbeats 0 in
private theorem grp38 : edgeBlock 9 191 2 0 ∧ edgeBlock 9 191 1 4 ∧ edgeBlock 9 191 1 6 := by
  have b1216 : edgeBlock 8 887 6 64 := by decide +kernel
  have b1217 : edgeBlock 8 887 7 0 := joinBlocks grp37 b1216
  have b1218 : edgeBlock 8 887 7 128 := by decide +kernel
  have b1219 : edgeBlock 8 887 8 0 := joinBlocks b1217 b1218
  have b1220 : edgeBlock 8 887 8 256 := by decide +kernel
  have b1221 : edgeBlock 8 887 9 0 := joinBlocks b1219 b1220
  have b1222 : edgeBlock 8 887 9 512 := by decide +kernel
  have b1223 : edgeBlock 8 887 10 0 := joinBlocks b1221 b1222
  have b1224 : edgeBlock 8 887 10 1024 := by decide +kernel
  have b1225 : edgeBlock 8 887 11 0 := joinBlocks b1223 b1224
  have b1226 : passed 9 887 := fromEdges (by decide +kernel) b1225
  have b1227 : edgeBlock 9 191 0 0 := fromChild (p := 887) (by decide +kernel) b1226
  have b1228 : edgeBlock 9 191 0 1 := by decide +kernel
  have b1229 : edgeBlock 9 191 1 0 := joinBlocks b1227 b1228
  have b1230 : edgeBlock 9 191 0 2 := by decide +kernel
  have b1231 : edgeBlock 8 2753 8 0 := by decide +kernel
  have b1232 : edgeBlock 8 2753 8 256 := by decide +kernel
  have b1233 : edgeBlock 8 2753 9 0 := joinBlocks b1231 b1232
  have b1234 : passed 9 2753 := fromEdges (by decide +kernel) b1233
  have b1235 : edgeBlock 9 191 0 3 := fromChild (p := 2753) (by decide +kernel) b1234
  have b1236 : edgeBlock 9 191 1 2 := joinBlocks b1230 b1235
  have b1237 : edgeBlock 9 191 2 0 := joinBlocks b1229 b1236
  have b1238 : edgeBlock 9 191 1 4 := by decide +kernel
  have b1239 : edgeBlock 9 191 0 6 := by decide +kernel
  have b1240 : edgeBlock 8 2887 7 0 := by decide +kernel
  have b1241 : edgeBlock 8 2887 7 128 := by decide +kernel
  have b1242 : edgeBlock 8 2887 8 0 := joinBlocks b1240 b1241
  have b1243 : edgeBlock 8 2887 8 256 := by decide +kernel
  have b1244 : edgeBlock 8 2887 9 0 := joinBlocks b1242 b1243
  have b1245 : passed 9 2887 := fromEdges (by decide +kernel) b1244
  have b1246 : edgeBlock 9 191 0 7 := fromChild (p := 2887) (by decide +kernel) b1245
  have b1247 : edgeBlock 9 191 1 6 := joinBlocks b1239 b1246
  exact ⟨b1237, b1238, b1247⟩

set_option maxHeartbeats 0 in
private theorem grp39 : edgeBlock 9 191 4 0 := by
  have b1248 : edgeBlock 9 191 2 4 := joinBlocks grp38.2.1 grp38.2.2
  have b1249 : edgeBlock 9 191 3 0 := joinBlocks grp38.1 b1248
  have b1250 : edgeBlock 9 191 2 8 := by decide +kernel
  have b1251 : edgeBlock 9 191 0 12 := by decide +kernel
  have b1252 : edgeBlock 7 17509 7 0 := by decide +kernel
  have b1253 : edgeBlock 7 17509 7 128 := by decide +kernel
  have b1254 : edgeBlock 7 17509 8 0 := joinBlocks b1252 b1253
  have b1255 : passed 8 17509 := fromEdges (by decide +kernel) b1254
  have b1256 : edgeBlock 8 4253 0 0 := fromChild (p := 17509) (by decide +kernel) b1255
  have b1257 : edgeBlock 8 4253 0 1 := by decide +kernel
  have b1258 : edgeBlock 8 4253 1 0 := joinBlocks b1256 b1257
  have b1259 : edgeBlock 8 4253 1 2 := by decide +kernel
  have b1260 : edgeBlock 8 4253 2 0 := joinBlocks b1258 b1259
  have b1261 : edgeBlock 8 4253 2 4 := by decide +kernel
  have b1262 : edgeBlock 8 4253 3 0 := joinBlocks b1260 b1261
  have b1263 : edgeBlock 8 4253 3 8 := by decide +kernel
  have b1264 : edgeBlock 8 4253 4 0 := joinBlocks b1262 b1263
  have b1265 : edgeBlock 8 4253 4 16 := by decide +kernel
  have b1266 : edgeBlock 8 4253 5 0 := joinBlocks b1264 b1265
  have b1267 : edgeBlock 8 4253 5 32 := by decide +kernel
  have b1268 : edgeBlock 8 4253 6 0 := joinBlocks b1266 b1267
  have b1269 : edgeBlock 8 4253 6 64 := by decide +kernel
  have b1270 : edgeBlock 8 4253 7 0 := joinBlocks b1268 b1269
  have b1271 : edgeBlock 8 4253 7 128 := by decide +kernel
  have b1272 : edgeBlock 8 4253 8 0 := joinBlocks b1270 b1271
  have b1273 : passed 9 4253 := fromEdges (by decide +kernel) b1272
  have b1274 : edgeBlock 9 191 0 13 := fromChild (p := 4253) (by decide +kernel) b1273
  have b1275 : edgeBlock 9 191 1 12 := joinBlocks b1251 b1274
  have b1276 : edgeBlock 9 191 1 14 := by decide +kernel
  have b1277 : edgeBlock 9 191 2 12 := joinBlocks b1275 b1276
  have b1278 : edgeBlock 9 191 3 8 := joinBlocks b1250 b1277
  have b1279 : edgeBlock 9 191 4 0 := joinBlocks b1249 b1278
  exact b1279

set_option maxHeartbeats 0 in
private theorem grp40 : edgeBlock 10 23 3 0 ∧ edgeBlock 10 23 2 8 ∧ edgeBlock 10 23 1 12 ∧ edgeBlock 10 23 0 14 ∧ edgeBlock 8 4019 0 0 ∧ edgeBlock 7 21467 0 0 ∧ edgeBlock 7 21467 0 1 := by
  have b1280 : edgeBlock 9 191 3 16 := by decide +kernel
  have b1281 : edgeBlock 9 191 3 24 := by decide +kernel
  have b1282 : edgeBlock 9 191 4 16 := joinBlocks b1280 b1281
  have b1283 : edgeBlock 9 191 5 0 := joinBlocks grp39 b1282
  have b1284 : edgeBlock 9 191 5 32 := by decide +kernel
  have b1285 : edgeBlock 9 191 6 0 := joinBlocks b1283 b1284
  have b1286 : edgeBlock 9 191 6 64 := by decide +kernel
  have b1287 : edgeBlock 9 191 7 0 := joinBlocks b1285 b1286
  have b1288 : edgeBlock 9 191 7 128 := by decide +kernel
  have b1289 : edgeBlock 9 191 8 0 := joinBlocks b1287 b1288
  have b1290 : edgeBlock 9 191 8 256 := by decide +kernel
  have b1291 : edgeBlock 9 191 9 0 := joinBlocks b1289 b1290
  have b1292 : edgeBlock 9 191 9 512 := by decide +kernel
  have b1293 : edgeBlock 9 191 10 0 := joinBlocks b1291 b1292
  have b1294 : edgeBlock 9 191 10 1024 := by decide +kernel
  have b1295 : edgeBlock 9 191 11 0 := joinBlocks b1293 b1294
  have b1296 : passed 10 191 := fromEdges (by decide +kernel) b1295
  have b1297 : edgeBlock 10 23 0 3 := fromChild (p := 191) (by decide +kernel) b1296
  have b1298 : edgeBlock 10 23 1 2 := joinBlocks grp36.2.1 b1297
  have b1299 : edgeBlock 10 23 2 0 := joinBlocks grp36.1 b1298
  have b1300 : edgeBlock 10 23 1 4 := by decide +kernel
  have b1301 : edgeBlock 10 23 0 6 := by decide +kernel
  have b1302 : edgeBlock 10 23 0 7 := fromChild (p := 347) (by decide +kernel) grp16.1
  have b1303 : edgeBlock 10 23 1 6 := joinBlocks b1301 b1302
  have b1304 : edgeBlock 10 23 2 4 := joinBlocks b1300 b1303
  have b1305 : edgeBlock 10 23 3 0 := joinBlocks b1299 b1304
  have b1306 : edgeBlock 10 23 2 8 := by decide +kernel
  have b1307 : edgeBlock 10 23 1 12 := by decide +kernel
  have b1308 : edgeBlock 10 23 0 14 := by decide +kernel
  have b1309 : edgeBlock 8 4019 0 0 := by decide +kernel
  have b1310 : edgeBlock 7 21467 0 0 := by decide +kernel
  have b1311 : edgeBlock 7 21467 0 1 := by decide +kernel
  exact ⟨b1305, b1306, b1307, b1308, b1309, b1310, b1311⟩

set_option maxHeartbeats 0 in
private theorem grp41 : edgeBlock 8 4019 8 0 := by
  have b1312 : edgeBlock 7 21467 1 0 := joinBlocks grp40.2.2.2.2.2.1 grp40.2.2.2.2.2.2
  have b1313 : edgeBlock 7 21467 1 2 := by decide +kernel
  have b1314 : edgeBlock 7 21467 2 0 := joinBlocks b1312 b1313
  have b1315 : edgeBlock 7 21467 2 4 := by decide +kernel
  have b1316 : edgeBlock 7 21467 3 0 := joinBlocks b1314 b1315
  have b1317 : edgeBlock 7 21467 3 8 := by decide +kernel
  have b1318 : edgeBlock 7 21467 4 0 := joinBlocks b1316 b1317
  have b1319 : edgeBlock 7 21467 4 16 := by decide +kernel
  have b1320 : edgeBlock 7 21467 5 0 := joinBlocks b1318 b1319
  have b1321 : edgeBlock 7 21467 5 32 := by decide +kernel
  have b1322 : edgeBlock 7 21467 6 0 := joinBlocks b1320 b1321
  have b1323 : edgeBlock 7 21467 6 64 := by decide +kernel
  have b1324 : edgeBlock 7 21467 7 0 := joinBlocks b1322 b1323
  have b1325 : edgeBlock 7 21467 7 128 := by decide +kernel
  have b1326 : edgeBlock 7 21467 8 0 := joinBlocks b1324 b1325
  have b1327 : passed 8 21467 := fromEdges (by decide +kernel) b1326
  have b1328 : edgeBlock 8 4019 0 1 := fromChild (p := 21467) (by decide +kernel) b1327
  have b1329 : edgeBlock 8 4019 1 0 := joinBlocks grp40.2.2.2.2.1 b1328
  have b1330 : edgeBlock 8 4019 1 2 := by decide +kernel
  have b1331 : edgeBlock 8 4019 2 0 := joinBlocks b1329 b1330
  have b1332 : edgeBlock 8 4019 2 4 := by decide +kernel
  have b1333 : edgeBlock 8 4019 3 0 := joinBlocks b1331 b1332
  have b1334 : edgeBlock 8 4019 3 8 := by decide +kernel
  have b1335 : edgeBlock 8 4019 4 0 := joinBlocks b1333 b1334
  have b1336 : edgeBlock 8 4019 4 16 := by decide +kernel
  have b1337 : edgeBlock 8 4019 5 0 := joinBlocks b1335 b1336
  have b1338 : edgeBlock 8 4019 5 32 := by decide +kernel
  have b1339 : edgeBlock 8 4019 6 0 := joinBlocks b1337 b1338
  have b1340 : edgeBlock 8 4019 6 64 := by decide +kernel
  have b1341 : edgeBlock 8 4019 7 0 := joinBlocks b1339 b1340
  have b1342 : edgeBlock 8 4019 7 128 := by decide +kernel
  have b1343 : edgeBlock 8 4019 8 0 := joinBlocks b1341 b1342
  exact b1343

set_option maxHeartbeats 0 in
private theorem grp42 : edgeBlock 9 659 8 0 := by
  have b1344 : edgeBlock 8 4019 8 256 := by decide +kernel
  have b1345 : edgeBlock 8 4019 9 0 := joinBlocks grp41 b1344
  have b1346 : passed 9 4019 := fromEdges (by decide +kernel) b1345
  have b1347 : edgeBlock 9 659 0 0 := fromChild (p := 4019) (by decide +kernel) b1346
  have b1348 : edgeBlock 9 659 0 1 := by decide +kernel
  have b1349 : edgeBlock 9 659 1 0 := joinBlocks b1347 b1348
  have b1350 : edgeBlock 9 659 0 2 := by decide +kernel
  have b1351 : edgeBlock 8 4423 4 0 := by decide +kernel
  have b1352 : edgeBlock 8 4423 4 16 := by decide +kernel
  have b1353 : edgeBlock 8 4423 5 0 := joinBlocks b1351 b1352
  have b1354 : edgeBlock 8 4423 5 32 := by decide +kernel
  have b1355 : edgeBlock 8 4423 6 0 := joinBlocks b1353 b1354
  have b1356 : edgeBlock 8 4423 6 64 := by decide +kernel
  have b1357 : edgeBlock 8 4423 7 0 := joinBlocks b1355 b1356
  have b1358 : edgeBlock 8 4423 7 128 := by decide +kernel
  have b1359 : edgeBlock 8 4423 8 0 := joinBlocks b1357 b1358
  have b1360 : passed 9 4423 := fromEdges (by decide +kernel) b1359
  have b1361 : edgeBlock 9 659 0 3 := fromChild (p := 4423) (by decide +kernel) b1360
  have b1362 : edgeBlock 9 659 1 2 := joinBlocks b1350 b1361
  have b1363 : edgeBlock 9 659 2 0 := joinBlocks b1349 b1362
  have b1364 : edgeBlock 9 659 2 4 := by decide +kernel
  have b1365 : edgeBlock 9 659 3 0 := joinBlocks b1363 b1364
  have b1366 : edgeBlock 9 659 3 8 := by decide +kernel
  have b1367 : edgeBlock 9 659 4 0 := joinBlocks b1365 b1366
  have b1368 : edgeBlock 9 659 4 16 := by decide +kernel
  have b1369 : edgeBlock 9 659 5 0 := joinBlocks b1367 b1368
  have b1370 : edgeBlock 9 659 5 32 := by decide +kernel
  have b1371 : edgeBlock 9 659 6 0 := joinBlocks b1369 b1370
  have b1372 : edgeBlock 9 659 6 64 := by decide +kernel
  have b1373 : edgeBlock 9 659 7 0 := joinBlocks b1371 b1372
  have b1374 : edgeBlock 9 659 7 128 := by decide +kernel
  have b1375 : edgeBlock 9 659 8 0 := joinBlocks b1373 b1374
  exact b1375

set_option maxHeartbeats 0 in
private theorem grp43 : edgeBlock 10 23 4 0 ∧ passed 10 983 ∧ passed 10 751 ∧ edgeBlock 10 23 3 16 ∧ edgeBlock 10 23 2 24 := by
  have b1376 : edgeBlock 9 659 8 256 := by decide +kernel
  have b1377 : edgeBlock 9 659 9 0 := joinBlocks grp42 b1376
  have b1378 : passed 10 659 := fromEdges (by decide +kernel) b1377
  have b1379 : edgeBlock 10 23 0 15 := fromChild (p := 659) (by decide +kernel) b1378
  have b1380 : edgeBlock 10 23 1 14 := joinBlocks grp40.2.2.2.1 b1379
  have b1381 : edgeBlock 10 23 2 12 := joinBlocks grp40.2.2.1 b1380
  have b1382 : edgeBlock 10 23 3 8 := joinBlocks grp40.2.1 b1381
  have b1383 : edgeBlock 10 23 4 0 := joinBlocks grp40.1 b1382
  have b1384 : edgeBlock 10 23 1 16 := by decide +kernel
  have b1385 : edgeBlock 9 983 7 0 := by decide +kernel
  have b1386 : edgeBlock 9 983 7 128 := by decide +kernel
  have b1387 : edgeBlock 9 983 8 0 := joinBlocks b1385 b1386
  have b1388 : edgeBlock 9 983 8 256 := by decide +kernel
  have b1389 : edgeBlock 9 983 9 0 := joinBlocks b1387 b1388
  have b1390 : passed 10 983 := fromEdges (by decide +kernel) b1389
  have b1391 : edgeBlock 10 23 0 18 := fromChild (p := 983) (by decide +kernel) b1390
  have b1392 : edgeBlock 9 751 5 0 := by decide +kernel
  have b1393 : edgeBlock 9 751 5 32 := by decide +kernel
  have b1394 : edgeBlock 9 751 6 0 := joinBlocks b1392 b1393
  have b1395 : edgeBlock 9 751 6 64 := by decide +kernel
  have b1396 : edgeBlock 9 751 7 0 := joinBlocks b1394 b1395
  have b1397 : edgeBlock 9 751 7 128 := by decide +kernel
  have b1398 : edgeBlock 9 751 8 0 := joinBlocks b1396 b1397
  have b1399 : edgeBlock 9 751 8 256 := by decide +kernel
  have b1400 : edgeBlock 9 751 9 0 := joinBlocks b1398 b1399
  have b1401 : passed 10 751 := fromEdges (by decide +kernel) b1400
  have b1402 : edgeBlock 10 23 0 19 := fromChild (p := 751) (by decide +kernel) b1401
  have b1403 : edgeBlock 10 23 1 18 := joinBlocks b1391 b1402
  have b1404 : edgeBlock 10 23 2 16 := joinBlocks b1384 b1403
  have b1405 : edgeBlock 10 23 2 20 := by decide +kernel
  have b1406 : edgeBlock 10 23 3 16 := joinBlocks b1404 b1405
  have b1407 : edgeBlock 10 23 2 24 := by decide +kernel
  exact ⟨b1383, b1390, b1401, b1406, b1407⟩

set_option maxHeartbeats 0 in
private theorem grp44 : edgeBlock 10 23 5 0 ∧ passed 10 1223 ∧ passed 10 1399 ∧ edgeBlock 10 23 3 32 ∧ edgeBlock 9 1583 0 0 := by
  have b1408 : edgeBlock 10 23 2 28 := by decide +kernel
  have b1409 : edgeBlock 10 23 3 24 := joinBlocks grp43.2.2.2.2 b1408
  have b1410 : edgeBlock 10 23 4 16 := joinBlocks grp43.2.2.2.1 b1409
  have b1411 : edgeBlock 10 23 5 0 := joinBlocks grp43.1 b1410
  have b1412 : edgeBlock 10 23 2 32 := by decide +kernel
  have b1413 : edgeBlock 10 23 0 36 := by decide +kernel
  have b1414 : edgeBlock 9 1223 7 0 := by decide +kernel
  have b1415 : edgeBlock 9 1223 7 128 := by decide +kernel
  have b1416 : edgeBlock 9 1223 8 0 := joinBlocks b1414 b1415
  have b1417 : passed 10 1223 := fromEdges (by decide +kernel) b1416
  have b1418 : edgeBlock 10 23 0 37 := fromChild (p := 1223) (by decide +kernel) b1417
  have b1419 : edgeBlock 10 23 1 36 := joinBlocks b1413 b1418
  have b1420 : edgeBlock 10 23 0 38 := by decide +kernel
  have b1421 : edgeBlock 9 1399 2 0 := by decide +kernel
  have b1422 : edgeBlock 9 1399 2 4 := by decide +kernel
  have b1423 : edgeBlock 9 1399 3 0 := joinBlocks b1421 b1422
  have b1424 : edgeBlock 9 1399 3 8 := by decide +kernel
  have b1425 : edgeBlock 9 1399 4 0 := joinBlocks b1423 b1424
  have b1426 : edgeBlock 9 1399 4 16 := by decide +kernel
  have b1427 : edgeBlock 9 1399 5 0 := joinBlocks b1425 b1426
  have b1428 : edgeBlock 9 1399 5 32 := by decide +kernel
  have b1429 : edgeBlock 9 1399 6 0 := joinBlocks b1427 b1428
  have b1430 : edgeBlock 9 1399 6 64 := by decide +kernel
  have b1431 : edgeBlock 9 1399 7 0 := joinBlocks b1429 b1430
  have b1432 : edgeBlock 9 1399 7 128 := by decide +kernel
  have b1433 : edgeBlock 9 1399 8 0 := joinBlocks b1431 b1432
  have b1434 : passed 10 1399 := fromEdges (by decide +kernel) b1433
  have b1435 : edgeBlock 10 23 0 39 := fromChild (p := 1399) (by decide +kernel) b1434
  have b1436 : edgeBlock 10 23 1 38 := joinBlocks b1420 b1435
  have b1437 : edgeBlock 10 23 2 36 := joinBlocks b1419 b1436
  have b1438 : edgeBlock 10 23 3 32 := joinBlocks b1412 b1437
  have b1439 : edgeBlock 9 1583 0 0 := by decide +kernel
  exact ⟨b1411, b1417, b1434, b1438, b1439⟩

set_option maxHeartbeats 0 in
private theorem grp45 : edgeBlock 10 23 4 32 ∧ edgeBlock 10 23 3 48 := by
  have b1440 : edgeBlock 8 9397 5 0 := by decide +kernel
  have b1441 : edgeBlock 8 9397 5 32 := by decide +kernel
  have b1442 : edgeBlock 8 9397 6 0 := joinBlocks b1440 b1441
  have b1443 : edgeBlock 8 9397 6 64 := by decide +kernel
  have b1444 : edgeBlock 8 9397 7 0 := joinBlocks b1442 b1443
  have b1445 : passed 9 9397 := fromEdges (by decide +kernel) b1444
  have b1446 : edgeBlock 9 1583 0 1 := fromChild (p := 9397) (by decide +kernel) b1445
  have b1447 : edgeBlock 9 1583 1 0 := joinBlocks grp44.2.2.2.2 b1446
  have b1448 : edgeBlock 9 1583 1 2 := by decide +kernel
  have b1449 : edgeBlock 9 1583 2 0 := joinBlocks b1447 b1448
  have b1450 : edgeBlock 9 1583 2 4 := by decide +kernel
  have b1451 : edgeBlock 9 1583 3 0 := joinBlocks b1449 b1450
  have b1452 : edgeBlock 9 1583 3 8 := by decide +kernel
  have b1453 : edgeBlock 9 1583 4 0 := joinBlocks b1451 b1452
  have b1454 : edgeBlock 9 1583 4 16 := by decide +kernel
  have b1455 : edgeBlock 9 1583 5 0 := joinBlocks b1453 b1454
  have b1456 : edgeBlock 9 1583 5 32 := by decide +kernel
  have b1457 : edgeBlock 9 1583 6 0 := joinBlocks b1455 b1456
  have b1458 : edgeBlock 9 1583 6 64 := by decide +kernel
  have b1459 : edgeBlock 9 1583 7 0 := joinBlocks b1457 b1458
  have b1460 : edgeBlock 9 1583 7 128 := by decide +kernel
  have b1461 : edgeBlock 9 1583 8 0 := joinBlocks b1459 b1460
  have b1462 : passed 10 1583 := fromEdges (by decide +kernel) b1461
  have b1463 : edgeBlock 10 23 0 40 := fromChild (p := 1583) (by decide +kernel) b1462
  have b1464 : edgeBlock 10 23 0 41 := by decide +kernel
  have b1465 : edgeBlock 10 23 1 40 := joinBlocks b1463 b1464
  have b1466 : edgeBlock 10 23 1 42 := by decide +kernel
  have b1467 : edgeBlock 10 23 2 40 := joinBlocks b1465 b1466
  have b1468 : edgeBlock 10 23 2 44 := by decide +kernel
  have b1469 : edgeBlock 10 23 3 40 := joinBlocks b1467 b1468
  have b1470 : edgeBlock 10 23 4 32 := joinBlocks grp44.2.2.2.1 b1469
  have b1471 : edgeBlock 10 23 3 48 := by decide +kernel
  exact ⟨b1470, b1471⟩

set_option maxHeartbeats 0 in
private theorem grp46 : edgeBlock 10 23 11 0 := by
  have b1472 : edgeBlock 10 23 3 56 := by decide +kernel
  have b1473 : edgeBlock 10 23 4 48 := joinBlocks grp45.2 b1472
  have b1474 : edgeBlock 10 23 5 32 := joinBlocks grp45.1 b1473
  have b1475 : edgeBlock 10 23 6 0 := joinBlocks grp44.1 b1474
  have b1476 : edgeBlock 10 23 3 64 := by decide +kernel
  have b1477 : edgeBlock 10 23 2 72 := by decide +kernel
  have b1478 : edgeBlock 10 23 2 76 := by decide +kernel
  have b1479 : edgeBlock 10 23 3 72 := joinBlocks b1477 b1478
  have b1480 : edgeBlock 10 23 4 64 := joinBlocks b1476 b1479
  have b1481 : edgeBlock 10 23 4 80 := by decide +kernel
  have b1482 : edgeBlock 10 23 5 64 := joinBlocks b1480 b1481
  have b1483 : edgeBlock 10 23 5 96 := by decide +kernel
  have b1484 : edgeBlock 10 23 6 64 := joinBlocks b1482 b1483
  have b1485 : edgeBlock 10 23 7 0 := joinBlocks b1475 b1484
  have b1486 : edgeBlock 10 23 5 128 := by decide +kernel
  have b1487 : edgeBlock 10 23 5 160 := by decide +kernel
  have b1488 : edgeBlock 10 23 6 128 := joinBlocks b1486 b1487
  have b1489 : edgeBlock 10 23 6 192 := by decide +kernel
  have b1490 : edgeBlock 10 23 7 128 := joinBlocks b1488 b1489
  have b1491 : edgeBlock 10 23 8 0 := joinBlocks b1485 b1490
  have b1492 : edgeBlock 10 23 7 256 := by decide +kernel
  have b1493 : edgeBlock 10 23 7 384 := by decide +kernel
  have b1494 : edgeBlock 10 23 8 256 := joinBlocks b1492 b1493
  have b1495 : edgeBlock 10 23 9 0 := joinBlocks b1491 b1494
  have b1496 : edgeBlock 10 23 8 512 := by decide +kernel
  have b1497 : edgeBlock 10 23 8 768 := by decide +kernel
  have b1498 : edgeBlock 10 23 9 512 := joinBlocks b1496 b1497
  have b1499 : edgeBlock 10 23 10 0 := joinBlocks b1495 b1498
  have b1500 : edgeBlock 10 23 9 1024 := by decide +kernel
  have b1501 : edgeBlock 10 23 9 1536 := by decide +kernel
  have b1502 : edgeBlock 10 23 10 1024 := joinBlocks b1500 b1501
  have b1503 : edgeBlock 10 23 11 0 := joinBlocks b1499 b1502
  exact b1503

set_option maxHeartbeats 0 in
private theorem grp47 : seedBlock 2 0 ∧ seedBlock 0 4 ∧ edgeBlock 9 137 2 0 ∧ edgeBlock 9 137 1 4 := by
  have b1504 : edgeBlock 10 23 9 2048 := by decide +kernel
  have b1505 : edgeBlock 10 23 9 2560 := by decide +kernel
  have b1506 : edgeBlock 10 23 10 2048 := joinBlocks b1504 b1505
  have b1507 : edgeBlock 10 23 10 3072 := by decide +kernel
  have b1508 : edgeBlock 10 23 11 2048 := joinBlocks b1506 b1507
  have b1509 : edgeBlock 10 23 12 0 := joinBlocks grp46 b1508
  have b1510 : passed 11 23 := fromEdges (by decide +kernel) b1509
  have b1511 : seedBlock 0 2 := seedFromChild b1510
  have b1512 : seedBlock 0 3 := by decide +kernel
  have b1513 : seedBlock 1 2 := joinBlocks b1511 b1512
  have b1514 : seedBlock 2 0 := joinBlocks grp22.1 b1513
  have b1515 : seedBlock 0 4 := by decide +kernel
  have b1516 : edgeBlock 9 137 1 0 := by decide +kernel
  have b1517 : edgeBlock 9 137 0 2 := by decide +kernel
  have b1518 : edgeBlock 8 1597 4 0 := by decide +kernel
  have b1519 : edgeBlock 8 1597 4 16 := by decide +kernel
  have b1520 : edgeBlock 8 1597 5 0 := joinBlocks b1518 b1519
  have b1521 : edgeBlock 8 1597 5 32 := by decide +kernel
  have b1522 : edgeBlock 8 1597 6 0 := joinBlocks b1520 b1521
  have b1523 : edgeBlock 8 1597 6 64 := by decide +kernel
  have b1524 : edgeBlock 8 1597 7 0 := joinBlocks b1522 b1523
  have b1525 : edgeBlock 8 1597 7 128 := by decide +kernel
  have b1526 : edgeBlock 8 1597 8 0 := joinBlocks b1524 b1525
  have b1527 : edgeBlock 8 1597 8 256 := by decide +kernel
  have b1528 : edgeBlock 8 1597 9 0 := joinBlocks b1526 b1527
  have b1529 : edgeBlock 8 1597 9 512 := by decide +kernel
  have b1530 : edgeBlock 8 1597 10 0 := joinBlocks b1528 b1529
  have b1531 : passed 9 1597 := fromEdges (by decide +kernel) b1530
  have b1532 : edgeBlock 9 137 0 3 := fromChild (p := 1597) (by decide +kernel) b1531
  have b1533 : edgeBlock 9 137 1 2 := joinBlocks b1517 b1532
  have b1534 : edgeBlock 9 137 2 0 := joinBlocks b1516 b1533
  have b1535 : edgeBlock 9 137 1 4 := by decide +kernel
  exact ⟨b1514, b1515, b1534, b1535⟩

set_option maxHeartbeats 0 in
private theorem grp48 : edgeBlock 9 137 3 0 ∧ edgeBlock 9 137 2 8 ∧ passed 9 2591 := by
  have b1536 : edgeBlock 8 2441 7 0 := by decide +kernel
  have b1537 : edgeBlock 8 2441 7 128 := by decide +kernel
  have b1538 : edgeBlock 8 2441 8 0 := joinBlocks b1536 b1537
  have b1539 : edgeBlock 8 2441 8 256 := by decide +kernel
  have b1540 : edgeBlock 8 2441 9 0 := joinBlocks b1538 b1539
  have b1541 : passed 9 2441 := fromEdges (by decide +kernel) b1540
  have b1542 : edgeBlock 9 137 0 6 := fromChild (p := 2441) (by decide +kernel) b1541
  have b1543 : edgeBlock 9 137 0 7 := by decide +kernel
  have b1544 : edgeBlock 9 137 1 6 := joinBlocks b1542 b1543
  have b1545 : edgeBlock 9 137 2 4 := joinBlocks grp47.2.2.2 b1544
  have b1546 : edgeBlock 9 137 3 0 := joinBlocks grp47.2.2.1 b1545
  have b1547 : edgeBlock 9 137 2 8 := by decide +kernel
  have b1548 : edgeBlock 8 2591 0 0 := by decide +kernel
  have b1549 : edgeBlock 8 2591 0 1 := by decide +kernel
  have b1550 : edgeBlock 8 2591 1 0 := joinBlocks b1548 b1549
  have b1551 : edgeBlock 8 2591 1 2 := by decide +kernel
  have b1552 : edgeBlock 8 2591 2 0 := joinBlocks b1550 b1551
  have b1553 : edgeBlock 8 2591 2 4 := by decide +kernel
  have b1554 : edgeBlock 8 2591 3 0 := joinBlocks b1552 b1553
  have b1555 : edgeBlock 8 2591 3 8 := by decide +kernel
  have b1556 : edgeBlock 8 2591 4 0 := joinBlocks b1554 b1555
  have b1557 : edgeBlock 8 2591 4 16 := by decide +kernel
  have b1558 : edgeBlock 8 2591 5 0 := joinBlocks b1556 b1557
  have b1559 : edgeBlock 8 2591 5 32 := by decide +kernel
  have b1560 : edgeBlock 8 2591 6 0 := joinBlocks b1558 b1559
  have b1561 : edgeBlock 8 2591 6 64 := by decide +kernel
  have b1562 : edgeBlock 8 2591 7 0 := joinBlocks b1560 b1561
  have b1563 : edgeBlock 8 2591 7 128 := by decide +kernel
  have b1564 : edgeBlock 8 2591 8 0 := joinBlocks b1562 b1563
  have b1565 : edgeBlock 8 2591 8 256 := by decide +kernel
  have b1566 : edgeBlock 8 2591 9 0 := joinBlocks b1564 b1565
  have b1567 : passed 9 2591 := fromEdges (by decide +kernel) b1566
  exact ⟨b1546, b1547, b1567⟩

set_option maxHeartbeats 0 in
private theorem grp49 : edgeBlock 9 137 4 0 ∧ edgeBlock 9 137 2 16 ∧ edgeBlock 9 137 1 20 ∧ edgeBlock 9 137 1 22 := by
  have b1568 : edgeBlock 9 137 0 12 := fromChild (p := 2591) (by decide +kernel) grp48.2.2
  have b1569 : edgeBlock 9 137 0 13 := by decide +kernel
  have b1570 : edgeBlock 9 137 1 12 := joinBlocks b1568 b1569
  have b1571 : edgeBlock 9 137 1 14 := by decide +kernel
  have b1572 : edgeBlock 9 137 2 12 := joinBlocks b1570 b1571
  have b1573 : edgeBlock 9 137 3 8 := joinBlocks grp48.2.1 b1572
  have b1574 : edgeBlock 9 137 4 0 := joinBlocks grp48.1 b1573
  have b1575 : edgeBlock 9 137 1 16 := by decide +kernel
  have b1576 : edgeBlock 9 137 0 18 := by decide +kernel
  have b1577 : edgeBlock 8 6173 4 0 := by decide +kernel
  have b1578 : edgeBlock 8 6173 4 16 := by decide +kernel
  have b1579 : edgeBlock 8 6173 5 0 := joinBlocks b1577 b1578
  have b1580 : edgeBlock 8 6173 5 32 := by decide +kernel
  have b1581 : edgeBlock 8 6173 6 0 := joinBlocks b1579 b1580
  have b1582 : edgeBlock 8 6173 6 64 := by decide +kernel
  have b1583 : edgeBlock 8 6173 7 0 := joinBlocks b1581 b1582
  have b1584 : edgeBlock 8 6173 7 128 := by decide +kernel
  have b1585 : edgeBlock 8 6173 8 0 := joinBlocks b1583 b1584
  have b1586 : passed 9 6173 := fromEdges (by decide +kernel) b1585
  have b1587 : edgeBlock 9 137 0 19 := fromChild (p := 6173) (by decide +kernel) b1586
  have b1588 : edgeBlock 9 137 1 18 := joinBlocks b1576 b1587
  have b1589 : edgeBlock 9 137 2 16 := joinBlocks b1575 b1588
  have b1590 : edgeBlock 9 137 1 20 := by decide +kernel
  have b1591 : edgeBlock 8 5003 6 0 := by decide +kernel
  have b1592 : edgeBlock 8 5003 6 64 := by decide +kernel
  have b1593 : edgeBlock 8 5003 7 0 := joinBlocks b1591 b1592
  have b1594 : edgeBlock 8 5003 7 128 := by decide +kernel
  have b1595 : edgeBlock 8 5003 8 0 := joinBlocks b1593 b1594
  have b1596 : passed 9 5003 := fromEdges (by decide +kernel) b1595
  have b1597 : edgeBlock 9 137 0 22 := fromChild (p := 5003) (by decide +kernel) b1596
  have b1598 : edgeBlock 9 137 0 23 := by decide +kernel
  have b1599 : edgeBlock 9 137 1 22 := joinBlocks b1597 b1598
  exact ⟨b1574, b1589, b1590, b1599⟩

set_option maxHeartbeats 0 in
private theorem grp50 : edgeBlock 10 29 0 0 ∧ edgeBlock 9 211 2 0 ∧ edgeBlock 8 3797 5 0 ∧ edgeBlock 8 3797 5 32 := by
  have b1600 : edgeBlock 9 137 2 20 := joinBlocks grp49.2.2.1 grp49.2.2.2
  have b1601 : edgeBlock 9 137 3 16 := joinBlocks grp49.2.1 b1600
  have b1602 : edgeBlock 9 137 3 24 := by decide +kernel
  have b1603 : edgeBlock 9 137 4 16 := joinBlocks b1601 b1602
  have b1604 : edgeBlock 9 137 5 0 := joinBlocks grp49.1 b1603
  have b1605 : edgeBlock 9 137 2 32 := by decide +kernel
  have b1606 : edgeBlock 9 137 2 36 := by decide +kernel
  have b1607 : edgeBlock 9 137 3 32 := joinBlocks b1605 b1606
  have b1608 : edgeBlock 9 137 3 40 := by decide +kernel
  have b1609 : edgeBlock 9 137 4 32 := joinBlocks b1607 b1608
  have b1610 : edgeBlock 9 137 4 48 := by decide +kernel
  have b1611 : edgeBlock 9 137 5 32 := joinBlocks b1609 b1610
  have b1612 : edgeBlock 9 137 6 0 := joinBlocks b1604 b1611
  have b1613 : edgeBlock 9 137 5 64 := by decide +kernel
  have b1614 : edgeBlock 9 137 5 96 := by decide +kernel
  have b1615 : edgeBlock 9 137 6 64 := joinBlocks b1613 b1614
  have b1616 : edgeBlock 9 137 7 0 := joinBlocks b1612 b1615
  have b1617 : edgeBlock 9 137 7 128 := by decide +kernel
  have b1618 : edgeBlock 9 137 8 0 := joinBlocks b1616 b1617
  have b1619 : edgeBlock 9 137 8 256 := by decide +kernel
  have b1620 : edgeBlock 9 137 9 0 := joinBlocks b1618 b1619
  have b1621 : edgeBlock 9 137 9 512 := by decide +kernel
  have b1622 : edgeBlock 9 137 10 0 := joinBlocks b1620 b1621
  have b1623 : edgeBlock 9 137 9 1024 := by decide +kernel
  have b1624 : edgeBlock 9 137 9 1536 := by decide +kernel
  have b1625 : edgeBlock 9 137 10 1024 := joinBlocks b1623 b1624
  have b1626 : edgeBlock 9 137 11 0 := joinBlocks b1622 b1625
  have b1627 : passed 10 137 := fromEdges (by decide +kernel) b1626
  have b1628 : edgeBlock 10 29 0 0 := fromChild (p := 137) (by decide +kernel) b1627
  have b1629 : edgeBlock 9 211 2 0 := by decide +kernel
  have b1630 : edgeBlock 8 3797 5 0 := by decide +kernel
  have b1631 : edgeBlock 8 3797 5 32 := by decide +kernel
  exact ⟨b1628, b1629, b1630, b1631⟩

set_option maxHeartbeats 0 in
private theorem grp51 : edgeBlock 9 211 3 0 ∧ edgeBlock 9 211 2 8 ∧ edgeBlock 9 211 1 12 ∧ edgeBlock 9 211 0 14 ∧ edgeBlock 8 4967 6 0 := by
  have b1632 : edgeBlock 8 3797 6 0 := joinBlocks grp50.2.2.1 grp50.2.2.2
  have b1633 : edgeBlock 8 3797 6 64 := by decide +kernel
  have b1634 : edgeBlock 8 3797 7 0 := joinBlocks b1632 b1633
  have b1635 : edgeBlock 8 3797 7 128 := by decide +kernel
  have b1636 : edgeBlock 8 3797 8 0 := joinBlocks b1634 b1635
  have b1637 : edgeBlock 8 3797 8 256 := by decide +kernel
  have b1638 : edgeBlock 8 3797 9 0 := joinBlocks b1636 b1637
  have b1639 : passed 9 3797 := fromEdges (by decide +kernel) b1638
  have b1640 : edgeBlock 9 211 0 4 := fromChild (p := 3797) (by decide +kernel) b1639
  have b1641 : edgeBlock 9 211 0 5 := by decide +kernel
  have b1642 : edgeBlock 9 211 1 4 := joinBlocks b1640 b1641
  have b1643 : edgeBlock 9 211 0 6 := by decide +kernel
  have b1644 : edgeBlock 8 2399 7 0 := by decide +kernel
  have b1645 : edgeBlock 8 2399 7 128 := by decide +kernel
  have b1646 : edgeBlock 8 2399 8 0 := joinBlocks b1644 b1645
  have b1647 : edgeBlock 8 2399 8 256 := by decide +kernel
  have b1648 : edgeBlock 8 2399 9 0 := joinBlocks b1646 b1647
  have b1649 : passed 9 2399 := fromEdges (by decide +kernel) b1648
  have b1650 : edgeBlock 9 211 0 7 := fromChild (p := 2399) (by decide +kernel) b1649
  have b1651 : edgeBlock 9 211 1 6 := joinBlocks b1643 b1650
  have b1652 : edgeBlock 9 211 2 4 := joinBlocks b1642 b1651
  have b1653 : edgeBlock 9 211 3 0 := joinBlocks grp50.2.1 b1652
  have b1654 : edgeBlock 9 211 2 8 := by decide +kernel
  have b1655 : edgeBlock 9 211 1 12 := by decide +kernel
  have b1656 : edgeBlock 9 211 0 14 := by decide +kernel
  have b1657 : edgeBlock 8 4967 3 0 := by decide +kernel
  have b1658 : edgeBlock 8 4967 3 8 := by decide +kernel
  have b1659 : edgeBlock 8 4967 4 0 := joinBlocks b1657 b1658
  have b1660 : edgeBlock 8 4967 4 16 := by decide +kernel
  have b1661 : edgeBlock 8 4967 5 0 := joinBlocks b1659 b1660
  have b1662 : edgeBlock 8 4967 5 32 := by decide +kernel
  have b1663 : edgeBlock 8 4967 6 0 := joinBlocks b1661 b1662
  exact ⟨b1653, b1654, b1655, b1656, b1663⟩

set_option maxHeartbeats 0 in
private theorem grp52 : edgeBlock 10 29 2 0 ∧ edgeBlock 8 1123 4 0 := by
  have b1664 : edgeBlock 8 4967 6 64 := by decide +kernel
  have b1665 : edgeBlock 8 4967 7 0 := joinBlocks grp51.2.2.2.2 b1664
  have b1666 : edgeBlock 8 4967 7 128 := by decide +kernel
  have b1667 : edgeBlock 8 4967 8 0 := joinBlocks b1665 b1666
  have b1668 : passed 9 4967 := fromEdges (by decide +kernel) b1667
  have b1669 : edgeBlock 9 211 0 15 := fromChild (p := 4967) (by decide +kernel) b1668
  have b1670 : edgeBlock 9 211 1 14 := joinBlocks grp51.2.2.2.1 b1669
  have b1671 : edgeBlock 9 211 2 12 := joinBlocks grp51.2.2.1 b1670
  have b1672 : edgeBlock 9 211 3 8 := joinBlocks grp51.2.1 b1671
  have b1673 : edgeBlock 9 211 4 0 := joinBlocks grp51.1 b1672
  have b1674 : edgeBlock 9 211 4 16 := by decide +kernel
  have b1675 : edgeBlock 9 211 5 0 := joinBlocks b1673 b1674
  have b1676 : edgeBlock 9 211 5 32 := by decide +kernel
  have b1677 : edgeBlock 9 211 6 0 := joinBlocks b1675 b1676
  have b1678 : edgeBlock 9 211 6 64 := by decide +kernel
  have b1679 : edgeBlock 9 211 7 0 := joinBlocks b1677 b1678
  have b1680 : edgeBlock 9 211 7 128 := by decide +kernel
  have b1681 : edgeBlock 9 211 8 0 := joinBlocks b1679 b1680
  have b1682 : edgeBlock 9 211 8 256 := by decide +kernel
  have b1683 : edgeBlock 9 211 9 0 := joinBlocks b1681 b1682
  have b1684 : edgeBlock 9 211 9 512 := by decide +kernel
  have b1685 : edgeBlock 9 211 10 0 := joinBlocks b1683 b1684
  have b1686 : edgeBlock 9 211 10 1024 := by decide +kernel
  have b1687 : edgeBlock 9 211 11 0 := joinBlocks b1685 b1686
  have b1688 : passed 10 211 := fromEdges (by decide +kernel) b1687
  have b1689 : edgeBlock 10 29 0 1 := fromChild (p := 211) (by decide +kernel) b1688
  have b1690 : edgeBlock 10 29 1 0 := joinBlocks grp50.1 b1689
  have b1691 : edgeBlock 10 29 1 2 := by decide +kernel
  have b1692 : edgeBlock 10 29 2 0 := joinBlocks b1690 b1691
  have b1693 : edgeBlock 8 1123 3 0 := by decide +kernel
  have b1694 : edgeBlock 8 1123 3 8 := by decide +kernel
  have b1695 : edgeBlock 8 1123 4 0 := joinBlocks b1693 b1694
  exact ⟨b1692, b1695⟩

set_option maxHeartbeats 0 in
private theorem grp53 : edgeBlock 9 317 2 0 ∧ edgeBlock 9 317 1 4 ∧ edgeBlock 8 5653 4 0 := by
  have b1696 : edgeBlock 8 1123 4 16 := by decide +kernel
  have b1697 : edgeBlock 8 1123 5 0 := joinBlocks grp52.2 b1696
  have b1698 : edgeBlock 8 1123 5 32 := by decide +kernel
  have b1699 : edgeBlock 8 1123 6 0 := joinBlocks b1697 b1698
  have b1700 : edgeBlock 8 1123 6 64 := by decide +kernel
  have b1701 : edgeBlock 8 1123 7 0 := joinBlocks b1699 b1700
  have b1702 : edgeBlock 8 1123 7 128 := by decide +kernel
  have b1703 : edgeBlock 8 1123 8 0 := joinBlocks b1701 b1702
  have b1704 : edgeBlock 8 1123 8 256 := by decide +kernel
  have b1705 : edgeBlock 8 1123 9 0 := joinBlocks b1703 b1704
  have b1706 : edgeBlock 8 1123 9 512 := by decide +kernel
  have b1707 : edgeBlock 8 1123 10 0 := joinBlocks b1705 b1706
  have b1708 : passed 9 1123 := fromEdges (by decide +kernel) b1707
  have b1709 : edgeBlock 9 317 0 0 := fromChild (p := 1123) (by decide +kernel) b1708
  have b1710 : edgeBlock 9 317 0 1 := by decide +kernel
  have b1711 : edgeBlock 9 317 1 0 := joinBlocks b1709 b1710
  have b1712 : edgeBlock 9 317 1 2 := by decide +kernel
  have b1713 : edgeBlock 9 317 2 0 := joinBlocks b1711 b1712
  have b1714 : edgeBlock 9 317 1 4 := by decide +kernel
  have b1715 : edgeBlock 7 19259 7 0 := by decide +kernel
  have b1716 : edgeBlock 7 19259 7 128 := by decide +kernel
  have b1717 : edgeBlock 7 19259 8 0 := joinBlocks b1715 b1716
  have b1718 : passed 8 19259 := fromEdges (by decide +kernel) b1717
  have b1719 : edgeBlock 8 5653 0 0 := fromChild (p := 19259) (by decide +kernel) b1718
  have b1720 : edgeBlock 8 5653 0 1 := by decide +kernel
  have b1721 : edgeBlock 8 5653 1 0 := joinBlocks b1719 b1720
  have b1722 : edgeBlock 8 5653 1 2 := by decide +kernel
  have b1723 : edgeBlock 8 5653 2 0 := joinBlocks b1721 b1722
  have b1724 : edgeBlock 8 5653 2 4 := by decide +kernel
  have b1725 : edgeBlock 8 5653 3 0 := joinBlocks b1723 b1724
  have b1726 : edgeBlock 8 5653 3 8 := by decide +kernel
  have b1727 : edgeBlock 8 5653 4 0 := joinBlocks b1725 b1726
  exact ⟨b1713, b1714, b1727⟩

set_option maxHeartbeats 0 in
private theorem grp54 : edgeBlock 10 29 1 4 := by
  have b1728 : edgeBlock 8 5653 4 16 := by decide +kernel
  have b1729 : edgeBlock 8 5653 5 0 := joinBlocks grp53.2.2 b1728
  have b1730 : edgeBlock 8 5653 5 32 := by decide +kernel
  have b1731 : edgeBlock 8 5653 6 0 := joinBlocks b1729 b1730
  have b1732 : edgeBlock 8 5653 6 64 := by decide +kernel
  have b1733 : edgeBlock 8 5653 7 0 := joinBlocks b1731 b1732
  have b1734 : edgeBlock 8 5653 7 128 := by decide +kernel
  have b1735 : edgeBlock 8 5653 8 0 := joinBlocks b1733 b1734
  have b1736 : passed 9 5653 := fromEdges (by decide +kernel) b1735
  have b1737 : edgeBlock 9 317 0 6 := fromChild (p := 5653) (by decide +kernel) b1736
  have b1738 : edgeBlock 9 317 0 7 := by decide +kernel
  have b1739 : edgeBlock 9 317 1 6 := joinBlocks b1737 b1738
  have b1740 : edgeBlock 9 317 2 4 := joinBlocks grp53.2.1 b1739
  have b1741 : edgeBlock 9 317 3 0 := joinBlocks grp53.1 b1740
  have b1742 : edgeBlock 9 317 3 8 := by decide +kernel
  have b1743 : edgeBlock 9 317 4 0 := joinBlocks b1741 b1742
  have b1744 : edgeBlock 9 317 4 16 := by decide +kernel
  have b1745 : edgeBlock 9 317 5 0 := joinBlocks b1743 b1744
  have b1746 : edgeBlock 9 317 5 32 := by decide +kernel
  have b1747 : edgeBlock 9 317 6 0 := joinBlocks b1745 b1746
  have b1748 : edgeBlock 9 317 6 64 := by decide +kernel
  have b1749 : edgeBlock 9 317 7 0 := joinBlocks b1747 b1748
  have b1750 : edgeBlock 9 317 7 128 := by decide +kernel
  have b1751 : edgeBlock 9 317 8 0 := joinBlocks b1749 b1750
  have b1752 : edgeBlock 9 317 8 256 := by decide +kernel
  have b1753 : edgeBlock 9 317 9 0 := joinBlocks b1751 b1752
  have b1754 : edgeBlock 9 317 9 512 := by decide +kernel
  have b1755 : edgeBlock 9 317 10 0 := joinBlocks b1753 b1754
  have b1756 : passed 10 317 := fromEdges (by decide +kernel) b1755
  have b1757 : edgeBlock 10 29 0 4 := fromChild (p := 317) (by decide +kernel) b1756
  have b1758 : edgeBlock 10 29 0 5 := by decide +kernel
  have b1759 : edgeBlock 10 29 1 4 := joinBlocks b1757 b1758
  exact b1759

set_option maxHeartbeats 0 in
private theorem grp55 : edgeBlock 10 29 2 4 := by
  have b1760 : edgeBlock 9 367 0 0 := by decide +kernel
  have b1761 : edgeBlock 8 2309 7 0 := by decide +kernel
  have b1762 : edgeBlock 8 2309 7 128 := by decide +kernel
  have b1763 : edgeBlock 8 2309 8 0 := joinBlocks b1761 b1762
  have b1764 : edgeBlock 8 2309 8 256 := by decide +kernel
  have b1765 : edgeBlock 8 2309 9 0 := joinBlocks b1763 b1764
  have b1766 : passed 9 2309 := fromEdges (by decide +kernel) b1765
  have b1767 : edgeBlock 9 367 0 1 := fromChild (p := 2309) (by decide +kernel) b1766
  have b1768 : edgeBlock 9 367 1 0 := joinBlocks b1760 b1767
  have b1769 : edgeBlock 9 367 1 2 := by decide +kernel
  have b1770 : edgeBlock 9 367 2 0 := joinBlocks b1768 b1769
  have b1771 : edgeBlock 9 367 2 4 := by decide +kernel
  have b1772 : edgeBlock 9 367 3 0 := joinBlocks b1770 b1771
  have b1773 : edgeBlock 9 367 3 8 := by decide +kernel
  have b1774 : edgeBlock 9 367 4 0 := joinBlocks b1772 b1773
  have b1775 : edgeBlock 9 367 4 16 := by decide +kernel
  have b1776 : edgeBlock 9 367 5 0 := joinBlocks b1774 b1775
  have b1777 : edgeBlock 9 367 5 32 := by decide +kernel
  have b1778 : edgeBlock 9 367 6 0 := joinBlocks b1776 b1777
  have b1779 : edgeBlock 9 367 6 64 := by decide +kernel
  have b1780 : edgeBlock 9 367 7 0 := joinBlocks b1778 b1779
  have b1781 : edgeBlock 9 367 7 128 := by decide +kernel
  have b1782 : edgeBlock 9 367 8 0 := joinBlocks b1780 b1781
  have b1783 : edgeBlock 9 367 8 256 := by decide +kernel
  have b1784 : edgeBlock 9 367 9 0 := joinBlocks b1782 b1783
  have b1785 : edgeBlock 9 367 9 512 := by decide +kernel
  have b1786 : edgeBlock 9 367 10 0 := joinBlocks b1784 b1785
  have b1787 : passed 10 367 := fromEdges (by decide +kernel) b1786
  have b1788 : edgeBlock 10 29 0 6 := fromChild (p := 367) (by decide +kernel) b1787
  have b1789 : edgeBlock 10 29 0 7 := by decide +kernel
  have b1790 : edgeBlock 10 29 1 6 := joinBlocks b1788 b1789
  have b1791 : edgeBlock 10 29 2 4 := joinBlocks grp54 b1790
  exact b1791

set_option maxHeartbeats 0 in
private theorem grp56 : edgeBlock 10 29 4 0 ∧ edgeBlock 10 29 1 16 ∧ passed 10 1321 := by
  have b1792 : edgeBlock 10 29 3 0 := joinBlocks grp52.1 grp55
  have b1793 : edgeBlock 10 29 2 8 := by decide +kernel
  have b1794 : edgeBlock 9 587 1 0 := by decide +kernel
  have b1795 : edgeBlock 9 587 1 2 := by decide +kernel
  have b1796 : edgeBlock 9 587 2 0 := joinBlocks b1794 b1795
  have b1797 : edgeBlock 9 587 2 4 := by decide +kernel
  have b1798 : edgeBlock 9 587 3 0 := joinBlocks b1796 b1797
  have b1799 : edgeBlock 9 587 3 8 := by decide +kernel
  have b1800 : edgeBlock 9 587 4 0 := joinBlocks b1798 b1799
  have b1801 : edgeBlock 9 587 4 16 := by decide +kernel
  have b1802 : edgeBlock 9 587 5 0 := joinBlocks b1800 b1801
  have b1803 : edgeBlock 9 587 5 32 := by decide +kernel
  have b1804 : edgeBlock 9 587 6 0 := joinBlocks b1802 b1803
  have b1805 : edgeBlock 9 587 6 64 := by decide +kernel
  have b1806 : edgeBlock 9 587 7 0 := joinBlocks b1804 b1805
  have b1807 : edgeBlock 9 587 7 128 := by decide +kernel
  have b1808 : edgeBlock 9 587 8 0 := joinBlocks b1806 b1807
  have b1809 : edgeBlock 9 587 8 256 := by decide +kernel
  have b1810 : edgeBlock 9 587 9 0 := joinBlocks b1808 b1809
  have b1811 : passed 10 587 := fromEdges (by decide +kernel) b1810
  have b1812 : edgeBlock 10 29 0 12 := fromChild (p := 587) (by decide +kernel) b1811
  have b1813 : edgeBlock 10 29 0 13 := by decide +kernel
  have b1814 : edgeBlock 10 29 1 12 := joinBlocks b1812 b1813
  have b1815 : edgeBlock 10 29 1 14 := by decide +kernel
  have b1816 : edgeBlock 10 29 2 12 := joinBlocks b1814 b1815
  have b1817 : edgeBlock 10 29 3 8 := joinBlocks b1793 b1816
  have b1818 : edgeBlock 10 29 4 0 := joinBlocks b1792 b1817
  have b1819 : edgeBlock 10 29 1 16 := by decide +kernel
  have b1820 : edgeBlock 9 1321 7 0 := by decide +kernel
  have b1821 : edgeBlock 9 1321 7 128 := by decide +kernel
  have b1822 : edgeBlock 9 1321 8 0 := joinBlocks b1820 b1821
  have b1823 : passed 10 1321 := fromEdges (by decide +kernel) b1822
  exact ⟨b1818, b1819, b1823⟩

set_option maxHeartbeats 0 in
private theorem grp57 : passed 10 1621 ∧ edgeBlock 10 29 5 0 ∧ edgeBlock 10 29 3 32 := by
  have b1824 : edgeBlock 10 29 0 18 := fromChild (p := 1321) (by decide +kernel) grp56.2.2
  have b1825 : edgeBlock 10 29 0 19 := by decide +kernel
  have b1826 : edgeBlock 10 29 1 18 := joinBlocks b1824 b1825
  have b1827 : edgeBlock 10 29 2 16 := joinBlocks grp56.2.1 b1826
  have b1828 : edgeBlock 10 29 0 20 := by decide +kernel
  have b1829 : edgeBlock 9 1621 0 0 := by decide +kernel
  have b1830 : edgeBlock 9 1621 0 1 := by decide +kernel
  have b1831 : edgeBlock 9 1621 1 0 := joinBlocks b1829 b1830
  have b1832 : edgeBlock 9 1621 1 2 := by decide +kernel
  have b1833 : edgeBlock 9 1621 2 0 := joinBlocks b1831 b1832
  have b1834 : edgeBlock 9 1621 2 4 := by decide +kernel
  have b1835 : edgeBlock 9 1621 3 0 := joinBlocks b1833 b1834
  have b1836 : edgeBlock 9 1621 3 8 := by decide +kernel
  have b1837 : edgeBlock 9 1621 4 0 := joinBlocks b1835 b1836
  have b1838 : edgeBlock 9 1621 4 16 := by decide +kernel
  have b1839 : edgeBlock 9 1621 5 0 := joinBlocks b1837 b1838
  have b1840 : edgeBlock 9 1621 5 32 := by decide +kernel
  have b1841 : edgeBlock 9 1621 6 0 := joinBlocks b1839 b1840
  have b1842 : edgeBlock 9 1621 6 64 := by decide +kernel
  have b1843 : edgeBlock 9 1621 7 0 := joinBlocks b1841 b1842
  have b1844 : edgeBlock 9 1621 7 128 := by decide +kernel
  have b1845 : edgeBlock 9 1621 8 0 := joinBlocks b1843 b1844
  have b1846 : passed 10 1621 := fromEdges (by decide +kernel) b1845
  have b1847 : edgeBlock 10 29 0 21 := fromChild (p := 1621) (by decide +kernel) b1846
  have b1848 : edgeBlock 10 29 1 20 := joinBlocks b1828 b1847
  have b1849 : edgeBlock 10 29 1 22 := by decide +kernel
  have b1850 : edgeBlock 10 29 2 20 := joinBlocks b1848 b1849
  have b1851 : edgeBlock 10 29 3 16 := joinBlocks b1827 b1850
  have b1852 : edgeBlock 10 29 3 24 := by decide +kernel
  have b1853 : edgeBlock 10 29 4 16 := joinBlocks b1851 b1852
  have b1854 : edgeBlock 10 29 5 0 := joinBlocks grp56.1 b1853
  have b1855 : edgeBlock 10 29 3 32 := by decide +kernel
  exact ⟨b1846, b1854, b1855⟩

set_option maxHeartbeats 0 in
private theorem grp58 : edgeBlock 10 29 11 0 ∧ edgeBlock 10 29 10 2048 := by
  have b1856 : edgeBlock 10 29 1 40 := by decide +kernel
  have b1857 : edgeBlock 10 29 1 42 := by decide +kernel
  have b1858 : edgeBlock 10 29 2 40 := joinBlocks b1856 b1857
  have b1859 : edgeBlock 10 29 2 44 := by decide +kernel
  have b1860 : edgeBlock 10 29 3 40 := joinBlocks b1858 b1859
  have b1861 : edgeBlock 10 29 4 32 := joinBlocks grp57.2.2 b1860
  have b1862 : edgeBlock 10 29 4 48 := by decide +kernel
  have b1863 : edgeBlock 10 29 5 32 := joinBlocks b1861 b1862
  have b1864 : edgeBlock 10 29 6 0 := joinBlocks grp57.2.1 b1863
  have b1865 : edgeBlock 10 29 4 64 := by decide +kernel
  have b1866 : edgeBlock 10 29 4 80 := by decide +kernel
  have b1867 : edgeBlock 10 29 5 64 := joinBlocks b1865 b1866
  have b1868 : edgeBlock 10 29 4 96 := by decide +kernel
  have b1869 : edgeBlock 10 29 4 112 := by decide +kernel
  have b1870 : edgeBlock 10 29 5 96 := joinBlocks b1868 b1869
  have b1871 : edgeBlock 10 29 6 64 := joinBlocks b1867 b1870
  have b1872 : edgeBlock 10 29 7 0 := joinBlocks b1864 b1871
  have b1873 : edgeBlock 10 29 7 128 := by decide +kernel
  have b1874 : edgeBlock 10 29 8 0 := joinBlocks b1872 b1873
  have b1875 : edgeBlock 10 29 7 256 := by decide +kernel
  have b1876 : edgeBlock 10 29 7 384 := by decide +kernel
  have b1877 : edgeBlock 10 29 8 256 := joinBlocks b1875 b1876
  have b1878 : edgeBlock 10 29 9 0 := joinBlocks b1874 b1877
  have b1879 : edgeBlock 10 29 8 512 := by decide +kernel
  have b1880 : edgeBlock 10 29 8 768 := by decide +kernel
  have b1881 : edgeBlock 10 29 9 512 := joinBlocks b1879 b1880
  have b1882 : edgeBlock 10 29 10 0 := joinBlocks b1878 b1881
  have b1883 : edgeBlock 10 29 9 1024 := by decide +kernel
  have b1884 : edgeBlock 10 29 9 1536 := by decide +kernel
  have b1885 : edgeBlock 10 29 10 1024 := joinBlocks b1883 b1884
  have b1886 : edgeBlock 10 29 11 0 := joinBlocks b1882 b1885
  have b1887 : edgeBlock 10 29 10 2048 := by decide +kernel
  exact ⟨b1886, b1887⟩

set_option maxHeartbeats 0 in
private theorem grp59 : seedBlock 1 4 ∧ passed 10 1381 ∧ edgeBlock 10 31 6 0 ∧ edgeBlock 10 31 6 64 := by
  have b1888 : edgeBlock 10 29 10 3072 := by decide +kernel
  have b1889 : edgeBlock 10 29 11 2048 := joinBlocks grp58.2 b1888
  have b1890 : edgeBlock 10 29 12 0 := joinBlocks grp58.1 b1889
  have b1891 : passed 11 29 := fromEdges (by decide +kernel) b1890
  have b1892 : seedBlock 0 5 := seedFromChild b1891
  have b1893 : seedBlock 1 4 := joinBlocks grp47.2.1 b1892
  have b1894 : edgeBlock 10 31 4 0 := by decide +kernel
  have b1895 : edgeBlock 10 31 1 16 := by decide +kernel
  have b1896 : edgeBlock 10 31 0 18 := by decide +kernel
  have b1897 : edgeBlock 9 1381 6 0 := by decide +kernel
  have b1898 : edgeBlock 9 1381 6 64 := by decide +kernel
  have b1899 : edgeBlock 9 1381 7 0 := joinBlocks b1897 b1898
  have b1900 : edgeBlock 9 1381 7 128 := by decide +kernel
  have b1901 : edgeBlock 9 1381 8 0 := joinBlocks b1899 b1900
  have b1902 : passed 10 1381 := fromEdges (by decide +kernel) b1901
  have b1903 : edgeBlock 10 31 0 19 := fromChild (p := 1381) (by decide +kernel) b1902
  have b1904 : edgeBlock 10 31 1 18 := joinBlocks b1896 b1903
  have b1905 : edgeBlock 10 31 2 16 := joinBlocks b1895 b1904
  have b1906 : edgeBlock 10 31 2 20 := by decide +kernel
  have b1907 : edgeBlock 10 31 3 16 := joinBlocks b1905 b1906
  have b1908 : edgeBlock 10 31 3 24 := by decide +kernel
  have b1909 : edgeBlock 10 31 4 16 := joinBlocks b1907 b1908
  have b1910 : edgeBlock 10 31 5 0 := joinBlocks b1894 b1909
  have b1911 : edgeBlock 10 31 4 32 := by decide +kernel
  have b1912 : edgeBlock 10 31 3 48 := by decide +kernel
  have b1913 : edgeBlock 10 31 3 56 := by decide +kernel
  have b1914 : edgeBlock 10 31 4 48 := joinBlocks b1912 b1913
  have b1915 : edgeBlock 10 31 5 32 := joinBlocks b1911 b1914
  have b1916 : edgeBlock 10 31 6 0 := joinBlocks b1910 b1915
  have b1917 : edgeBlock 10 31 5 64 := by decide +kernel
  have b1918 : edgeBlock 10 31 5 96 := by decide +kernel
  have b1919 : edgeBlock 10 31 6 64 := joinBlocks b1917 b1918
  exact ⟨b1893, b1902, b1916, b1919⟩

set_option maxHeartbeats 0 in
private theorem grp60 : seedBlock 3 0 ∧ seedBlock 0 8 ∧ edgeBlock 8 547 1 0 ∧ edgeBlock 8 547 0 2 ∧ edgeBlock 5 79349 0 0 ∧ edgeBlock 4 842209 9 0 := by
  have b1920 : edgeBlock 10 31 7 0 := joinBlocks grp59.2.2.1 grp59.2.2.2
  have b1921 : edgeBlock 10 31 7 128 := by decide +kernel
  have b1922 : edgeBlock 10 31 8 0 := joinBlocks b1920 b1921
  have b1923 : edgeBlock 10 31 8 256 := by decide +kernel
  have b1924 : edgeBlock 10 31 9 0 := joinBlocks b1922 b1923
  have b1925 : edgeBlock 10 31 9 512 := by decide +kernel
  have b1926 : edgeBlock 10 31 10 0 := joinBlocks b1924 b1925
  have b1927 : edgeBlock 10 31 9 1024 := by decide +kernel
  have b1928 : edgeBlock 10 31 9 1536 := by decide +kernel
  have b1929 : edgeBlock 10 31 10 1024 := joinBlocks b1927 b1928
  have b1930 : edgeBlock 10 31 11 0 := joinBlocks b1926 b1929
  have b1931 : edgeBlock 10 31 10 2048 := by decide +kernel
  have b1932 : edgeBlock 10 31 10 3072 := by decide +kernel
  have b1933 : edgeBlock 10 31 11 2048 := joinBlocks b1931 b1932
  have b1934 : edgeBlock 10 31 12 0 := joinBlocks b1930 b1933
  have b1935 : passed 11 31 := fromEdges (by decide +kernel) b1934
  have b1936 : seedBlock 0 6 := seedFromChild b1935
  have b1937 : seedBlock 0 7 := by decide +kernel
  have b1938 : seedBlock 1 6 := joinBlocks b1936 b1937
  have b1939 : seedBlock 2 4 := joinBlocks grp59.1 b1938
  have b1940 : seedBlock 3 0 := joinBlocks grp47.1 b1939
  have b1941 : seedBlock 0 8 := by decide +kernel
  have b1942 : edgeBlock 8 547 1 0 := by decide +kernel
  have b1943 : edgeBlock 8 547 0 2 := by decide +kernel
  have b1944 : edgeBlock 5 79349 0 0 := by decide +kernel
  have b1945 : edgeBlock 4 842209 6 0 := by decide +kernel
  have b1946 : edgeBlock 4 842209 6 64 := by decide +kernel
  have b1947 : edgeBlock 4 842209 7 0 := joinBlocks b1945 b1946
  have b1948 : edgeBlock 4 842209 7 128 := by decide +kernel
  have b1949 : edgeBlock 4 842209 8 0 := joinBlocks b1947 b1948
  have b1950 : edgeBlock 4 842209 8 256 := by decide +kernel
  have b1951 : edgeBlock 4 842209 9 0 := joinBlocks b1949 b1950
  exact ⟨b1940, b1941, b1942, b1943, b1944, b1951⟩

set_option maxHeartbeats 0 in
private theorem grp61 : edgeBlock 6 17989 2 0 ∧ edgeBlock 5 132647 8 0 := by
  have b1952 : passed 5 842209 := fromEdges (by decide +kernel) grp60.2.2.2.2.2
  have b1953 : edgeBlock 5 79349 0 1 := fromChild (p := 842209) (by decide +kernel) b1952
  have b1954 : edgeBlock 5 79349 1 0 := joinBlocks grp60.2.2.2.2.1 b1953
  have b1955 : edgeBlock 5 79349 1 2 := by decide +kernel
  have b1956 : edgeBlock 5 79349 2 0 := joinBlocks b1954 b1955
  have b1957 : edgeBlock 5 79349 2 4 := by decide +kernel
  have b1958 : edgeBlock 5 79349 3 0 := joinBlocks b1956 b1957
  have b1959 : edgeBlock 5 79349 3 8 := by decide +kernel
  have b1960 : edgeBlock 5 79349 4 0 := joinBlocks b1958 b1959
  have b1961 : edgeBlock 5 79349 4 16 := by decide +kernel
  have b1962 : edgeBlock 5 79349 5 0 := joinBlocks b1960 b1961
  have b1963 : edgeBlock 5 79349 5 32 := by decide +kernel
  have b1964 : edgeBlock 5 79349 6 0 := joinBlocks b1962 b1963
  have b1965 : edgeBlock 5 79349 6 64 := by decide +kernel
  have b1966 : edgeBlock 5 79349 7 0 := joinBlocks b1964 b1965
  have b1967 : edgeBlock 5 79349 7 128 := by decide +kernel
  have b1968 : edgeBlock 5 79349 8 0 := joinBlocks b1966 b1967
  have b1969 : edgeBlock 5 79349 8 256 := by decide +kernel
  have b1970 : edgeBlock 5 79349 9 0 := joinBlocks b1968 b1969
  have b1971 : edgeBlock 5 79349 9 512 := by decide +kernel
  have b1972 : edgeBlock 5 79349 10 0 := joinBlocks b1970 b1971
  have b1973 : passed 6 79349 := fromEdges (by decide +kernel) b1972
  have b1974 : edgeBlock 6 17989 0 0 := fromChild (p := 79349) (by decide +kernel) b1973
  have b1975 : edgeBlock 6 17989 0 1 := by decide +kernel
  have b1976 : edgeBlock 6 17989 1 0 := joinBlocks b1974 b1975
  have b1977 : edgeBlock 6 17989 1 2 := by decide +kernel
  have b1978 : edgeBlock 6 17989 2 0 := joinBlocks b1976 b1977
  have b1979 : edgeBlock 5 132647 6 0 := by decide +kernel
  have b1980 : edgeBlock 5 132647 6 64 := by decide +kernel
  have b1981 : edgeBlock 5 132647 7 0 := joinBlocks b1979 b1980
  have b1982 : edgeBlock 5 132647 7 128 := by decide +kernel
  have b1983 : edgeBlock 5 132647 8 0 := joinBlocks b1981 b1982
  exact ⟨b1978, b1983⟩

set_option maxHeartbeats 0 in
private theorem grp62 : edgeBlock 7 4157 0 0 ∧ edgeBlock 7 4157 0 1 := by
  have b1984 : edgeBlock 5 132647 8 256 := by decide +kernel
  have b1985 : edgeBlock 5 132647 9 0 := joinBlocks grp61.2 b1984
  have b1986 : passed 6 132647 := fromEdges (by decide +kernel) b1985
  have b1987 : edgeBlock 6 17989 0 4 := fromChild (p := 132647) (by decide +kernel) b1986
  have b1988 : edgeBlock 6 17989 0 5 := by decide +kernel
  have b1989 : edgeBlock 6 17989 1 4 := joinBlocks b1987 b1988
  have b1990 : edgeBlock 6 17989 0 6 := by decide +kernel
  have b1991 : edgeBlock 6 17989 0 7 := by decide +kernel
  have b1992 : edgeBlock 6 17989 1 6 := joinBlocks b1990 b1991
  have b1993 : edgeBlock 6 17989 2 4 := joinBlocks b1989 b1992
  have b1994 : edgeBlock 6 17989 3 0 := joinBlocks grp61.1 b1993
  have b1995 : edgeBlock 6 17989 3 8 := by decide +kernel
  have b1996 : edgeBlock 6 17989 4 0 := joinBlocks b1994 b1995
  have b1997 : edgeBlock 6 17989 2 16 := by decide +kernel
  have b1998 : edgeBlock 6 17989 2 20 := by decide +kernel
  have b1999 : edgeBlock 6 17989 3 16 := joinBlocks b1997 b1998
  have b2000 : edgeBlock 6 17989 3 24 := by decide +kernel
  have b2001 : edgeBlock 6 17989 4 16 := joinBlocks b1999 b2000
  have b2002 : edgeBlock 6 17989 5 0 := joinBlocks b1996 b2001
  have b2003 : edgeBlock 6 17989 5 32 := by decide +kernel
  have b2004 : edgeBlock 6 17989 6 0 := joinBlocks b2002 b2003
  have b2005 : edgeBlock 6 17989 6 64 := by decide +kernel
  have b2006 : edgeBlock 6 17989 7 0 := joinBlocks b2004 b2005
  have b2007 : edgeBlock 6 17989 7 128 := by decide +kernel
  have b2008 : edgeBlock 6 17989 8 0 := joinBlocks b2006 b2007
  have b2009 : edgeBlock 6 17989 8 256 := by decide +kernel
  have b2010 : edgeBlock 6 17989 9 0 := joinBlocks b2008 b2009
  have b2011 : edgeBlock 6 17989 9 512 := by decide +kernel
  have b2012 : edgeBlock 6 17989 10 0 := joinBlocks b2010 b2011
  have b2013 : passed 7 17989 := fromEdges (by decide +kernel) b2012
  have b2014 : edgeBlock 7 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b2013
  have b2015 : edgeBlock 7 4157 0 1 := by decide +kernel
  exact ⟨b2014, b2015⟩

set_option maxHeartbeats 0 in
private theorem grp63 : edgeBlock 7 4157 6 0 ∧ edgeBlock 7 4157 6 64 := by
  have b2016 : edgeBlock 7 4157 1 0 := joinBlocks grp62.1 grp62.2
  have b2017 : edgeBlock 7 4157 1 2 := by decide +kernel
  have b2018 : edgeBlock 7 4157 2 0 := joinBlocks b2016 b2017
  have b2019 : edgeBlock 7 4157 2 4 := by decide +kernel
  have b2020 : edgeBlock 7 4157 3 0 := joinBlocks b2018 b2019
  have b2021 : edgeBlock 7 4157 1 8 := by decide +kernel
  have b2022 : edgeBlock 6 89939 2 0 := by decide +kernel
  have b2023 : edgeBlock 6 89939 2 4 := by decide +kernel
  have b2024 : edgeBlock 6 89939 3 0 := joinBlocks b2022 b2023
  have b2025 : edgeBlock 6 89939 3 8 := by decide +kernel
  have b2026 : edgeBlock 6 89939 4 0 := joinBlocks b2024 b2025
  have b2027 : edgeBlock 6 89939 4 16 := by decide +kernel
  have b2028 : edgeBlock 6 89939 5 0 := joinBlocks b2026 b2027
  have b2029 : edgeBlock 6 89939 5 32 := by decide +kernel
  have b2030 : edgeBlock 6 89939 6 0 := joinBlocks b2028 b2029
  have b2031 : edgeBlock 6 89939 6 64 := by decide +kernel
  have b2032 : edgeBlock 6 89939 7 0 := joinBlocks b2030 b2031
  have b2033 : edgeBlock 6 89939 7 128 := by decide +kernel
  have b2034 : edgeBlock 6 89939 8 0 := joinBlocks b2032 b2033
  have b2035 : passed 7 89939 := fromEdges (by decide +kernel) b2034
  have b2036 : edgeBlock 7 4157 0 10 := fromChild (p := 89939) (by decide +kernel) b2035
  have b2037 : edgeBlock 7 4157 0 11 := by decide +kernel
  have b2038 : edgeBlock 7 4157 1 10 := joinBlocks b2036 b2037
  have b2039 : edgeBlock 7 4157 2 8 := joinBlocks b2021 b2038
  have b2040 : edgeBlock 7 4157 2 12 := by decide +kernel
  have b2041 : edgeBlock 7 4157 3 8 := joinBlocks b2039 b2040
  have b2042 : edgeBlock 7 4157 4 0 := joinBlocks b2020 b2041
  have b2043 : edgeBlock 7 4157 4 16 := by decide +kernel
  have b2044 : edgeBlock 7 4157 5 0 := joinBlocks b2042 b2043
  have b2045 : edgeBlock 7 4157 5 32 := by decide +kernel
  have b2046 : edgeBlock 7 4157 6 0 := joinBlocks b2044 b2045
  have b2047 : edgeBlock 7 4157 6 64 := by decide +kernel
  exact ⟨b2046, b2047⟩

set_option maxHeartbeats 0 in
private theorem grp64 : edgeBlock 8 547 4 0 ∧ edgeBlock 8 547 1 16 ∧ edgeBlock 8 547 0 18 ∧ edgeBlock 6 68501 7 0 := by
  have b2048 : edgeBlock 7 4157 7 0 := joinBlocks grp63.1 grp63.2
  have b2049 : edgeBlock 7 4157 7 128 := by decide +kernel
  have b2050 : edgeBlock 7 4157 8 0 := joinBlocks b2048 b2049
  have b2051 : edgeBlock 7 4157 8 256 := by decide +kernel
  have b2052 : edgeBlock 7 4157 9 0 := joinBlocks b2050 b2051
  have b2053 : edgeBlock 7 4157 9 512 := by decide +kernel
  have b2054 : edgeBlock 7 4157 10 0 := joinBlocks b2052 b2053
  have b2055 : passed 8 4157 := fromEdges (by decide +kernel) b2054
  have b2056 : edgeBlock 8 547 0 3 := fromChild (p := 4157) (by decide +kernel) b2055
  have b2057 : edgeBlock 8 547 1 2 := joinBlocks grp60.2.2.2.1 b2056
  have b2058 : edgeBlock 8 547 2 0 := joinBlocks grp60.2.2.1 b2057
  have b2059 : edgeBlock 8 547 2 4 := by decide +kernel
  have b2060 : edgeBlock 8 547 3 0 := joinBlocks b2058 b2059
  have b2061 : edgeBlock 8 547 0 8 := by decide +kernel
  have b2062 : edgeBlock 7 10531 7 0 := by decide +kernel
  have b2063 : edgeBlock 7 10531 7 128 := by decide +kernel
  have b2064 : edgeBlock 7 10531 8 0 := joinBlocks b2062 b2063
  have b2065 : edgeBlock 7 10531 8 256 := by decide +kernel
  have b2066 : edgeBlock 7 10531 9 0 := joinBlocks b2064 b2065
  have b2067 : passed 8 10531 := fromEdges (by decide +kernel) b2066
  have b2068 : edgeBlock 8 547 0 9 := fromChild (p := 10531) (by decide +kernel) b2067
  have b2069 : edgeBlock 8 547 1 8 := joinBlocks b2061 b2068
  have b2070 : edgeBlock 8 547 1 10 := by decide +kernel
  have b2071 : edgeBlock 8 547 2 8 := joinBlocks b2069 b2070
  have b2072 : edgeBlock 8 547 2 12 := by decide +kernel
  have b2073 : edgeBlock 8 547 3 8 := joinBlocks b2071 b2072
  have b2074 : edgeBlock 8 547 4 0 := joinBlocks b2060 b2073
  have b2075 : edgeBlock 8 547 1 16 := by decide +kernel
  have b2076 : edgeBlock 8 547 0 18 := by decide +kernel
  have b2077 : edgeBlock 6 68501 6 0 := by decide +kernel
  have b2078 : edgeBlock 6 68501 6 64 := by decide +kernel
  have b2079 : edgeBlock 6 68501 7 0 := joinBlocks b2077 b2078
  exact ⟨b2074, b2075, b2076, b2079⟩

set_option maxHeartbeats 0 in
private theorem grp65 : edgeBlock 8 547 6 0 ∧ edgeBlock 8 547 6 64 := by
  have b2080 : edgeBlock 6 68501 7 128 := by decide +kernel
  have b2081 : edgeBlock 6 68501 8 0 := joinBlocks grp64.2.2.2 b2080
  have b2082 : passed 7 68501 := fromEdges (by decide +kernel) b2081
  have b2083 : edgeBlock 7 17389 0 0 := fromChild (p := 68501) (by decide +kernel) b2082
  have b2084 : edgeBlock 7 17389 0 1 := by decide +kernel
  have b2085 : edgeBlock 7 17389 1 0 := joinBlocks b2083 b2084
  have b2086 : edgeBlock 7 17389 1 2 := by decide +kernel
  have b2087 : edgeBlock 7 17389 2 0 := joinBlocks b2085 b2086
  have b2088 : edgeBlock 7 17389 2 4 := by decide +kernel
  have b2089 : edgeBlock 7 17389 3 0 := joinBlocks b2087 b2088
  have b2090 : edgeBlock 7 17389 3 8 := by decide +kernel
  have b2091 : edgeBlock 7 17389 4 0 := joinBlocks b2089 b2090
  have b2092 : edgeBlock 7 17389 4 16 := by decide +kernel
  have b2093 : edgeBlock 7 17389 5 0 := joinBlocks b2091 b2092
  have b2094 : edgeBlock 7 17389 5 32 := by decide +kernel
  have b2095 : edgeBlock 7 17389 6 0 := joinBlocks b2093 b2094
  have b2096 : edgeBlock 7 17389 6 64 := by decide +kernel
  have b2097 : edgeBlock 7 17389 7 0 := joinBlocks b2095 b2096
  have b2098 : edgeBlock 7 17389 7 128 := by decide +kernel
  have b2099 : edgeBlock 7 17389 8 0 := joinBlocks b2097 b2098
  have b2100 : passed 8 17389 := fromEdges (by decide +kernel) b2099
  have b2101 : edgeBlock 8 547 0 19 := fromChild (p := 17389) (by decide +kernel) b2100
  have b2102 : edgeBlock 8 547 1 18 := joinBlocks grp64.2.2.1 b2101
  have b2103 : edgeBlock 8 547 2 16 := joinBlocks grp64.2.1 b2102
  have b2104 : edgeBlock 8 547 2 20 := by decide +kernel
  have b2105 : edgeBlock 8 547 3 16 := joinBlocks b2103 b2104
  have b2106 : edgeBlock 8 547 3 24 := by decide +kernel
  have b2107 : edgeBlock 8 547 4 16 := joinBlocks b2105 b2106
  have b2108 : edgeBlock 8 547 5 0 := joinBlocks grp64.1 b2107
  have b2109 : edgeBlock 8 547 5 32 := by decide +kernel
  have b2110 : edgeBlock 8 547 6 0 := joinBlocks b2108 b2109
  have b2111 : edgeBlock 8 547 6 64 := by decide +kernel
  exact ⟨b2110, b2111⟩

set_option maxHeartbeats 0 in
private theorem grp66 : edgeBlock 9 157 1 0 ∧ edgeBlock 9 157 0 2 ∧ passed 8 14969 := by
  have b2112 : edgeBlock 8 547 7 0 := joinBlocks grp65.1 grp65.2
  have b2113 : edgeBlock 8 547 7 128 := by decide +kernel
  have b2114 : edgeBlock 8 547 8 0 := joinBlocks b2112 b2113
  have b2115 : edgeBlock 8 547 8 256 := by decide +kernel
  have b2116 : edgeBlock 8 547 9 0 := joinBlocks b2114 b2115
  have b2117 : edgeBlock 8 547 9 512 := by decide +kernel
  have b2118 : edgeBlock 8 547 10 0 := joinBlocks b2116 b2117
  have b2119 : edgeBlock 8 547 9 1024 := by decide +kernel
  have b2120 : edgeBlock 8 547 9 1536 := by decide +kernel
  have b2121 : edgeBlock 8 547 10 1024 := joinBlocks b2119 b2120
  have b2122 : edgeBlock 8 547 11 0 := joinBlocks b2118 b2121
  have b2123 : passed 9 547 := fromEdges (by decide +kernel) b2122
  have b2124 : edgeBlock 9 157 0 0 := fromChild (p := 547) (by decide +kernel) b2123
  have b2125 : edgeBlock 9 157 0 1 := by decide +kernel
  have b2126 : edgeBlock 9 157 1 0 := joinBlocks b2124 b2125
  have b2127 : edgeBlock 9 157 0 2 := by decide +kernel
  have b2128 : edgeBlock 7 14969 2 0 := by decide +kernel
  have b2129 : edgeBlock 7 14969 2 4 := by decide +kernel
  have b2130 : edgeBlock 7 14969 3 0 := joinBlocks b2128 b2129
  have b2131 : edgeBlock 7 14969 3 8 := by decide +kernel
  have b2132 : edgeBlock 7 14969 4 0 := joinBlocks b2130 b2131
  have b2133 : edgeBlock 7 14969 4 16 := by decide +kernel
  have b2134 : edgeBlock 7 14969 5 0 := joinBlocks b2132 b2133
  have b2135 : edgeBlock 7 14969 5 32 := by decide +kernel
  have b2136 : edgeBlock 7 14969 6 0 := joinBlocks b2134 b2135
  have b2137 : edgeBlock 7 14969 6 64 := by decide +kernel
  have b2138 : edgeBlock 7 14969 7 0 := joinBlocks b2136 b2137
  have b2139 : edgeBlock 7 14969 7 128 := by decide +kernel
  have b2140 : edgeBlock 7 14969 8 0 := joinBlocks b2138 b2139
  have b2141 : edgeBlock 7 14969 8 256 := by decide +kernel
  have b2142 : edgeBlock 7 14969 9 0 := joinBlocks b2140 b2141
  have b2143 : passed 8 14969 := fromEdges (by decide +kernel) b2142
  exact ⟨b2126, b2127, b2143⟩

set_option maxHeartbeats 0 in
private theorem grp67 : edgeBlock 9 157 2 0 ∧ edgeBlock 8 1279 1 0 := by
  have b2144 : edgeBlock 8 2027 0 0 := fromChild (p := 14969) (by decide +kernel) grp66.2.2
  have b2145 : edgeBlock 8 2027 0 1 := by decide +kernel
  have b2146 : edgeBlock 8 2027 1 0 := joinBlocks b2144 b2145
  have b2147 : edgeBlock 8 2027 1 2 := by decide +kernel
  have b2148 : edgeBlock 8 2027 2 0 := joinBlocks b2146 b2147
  have b2149 : edgeBlock 8 2027 2 4 := by decide +kernel
  have b2150 : edgeBlock 8 2027 3 0 := joinBlocks b2148 b2149
  have b2151 : edgeBlock 8 2027 3 8 := by decide +kernel
  have b2152 : edgeBlock 8 2027 4 0 := joinBlocks b2150 b2151
  have b2153 : edgeBlock 8 2027 4 16 := by decide +kernel
  have b2154 : edgeBlock 8 2027 5 0 := joinBlocks b2152 b2153
  have b2155 : edgeBlock 8 2027 5 32 := by decide +kernel
  have b2156 : edgeBlock 8 2027 6 0 := joinBlocks b2154 b2155
  have b2157 : edgeBlock 8 2027 6 64 := by decide +kernel
  have b2158 : edgeBlock 8 2027 7 0 := joinBlocks b2156 b2157
  have b2159 : edgeBlock 8 2027 7 128 := by decide +kernel
  have b2160 : edgeBlock 8 2027 8 0 := joinBlocks b2158 b2159
  have b2161 : edgeBlock 8 2027 8 256 := by decide +kernel
  have b2162 : edgeBlock 8 2027 9 0 := joinBlocks b2160 b2161
  have b2163 : edgeBlock 8 2027 9 512 := by decide +kernel
  have b2164 : edgeBlock 8 2027 10 0 := joinBlocks b2162 b2163
  have b2165 : passed 9 2027 := fromEdges (by decide +kernel) b2164
  have b2166 : edgeBlock 9 157 0 3 := fromChild (p := 2027) (by decide +kernel) b2165
  have b2167 : edgeBlock 9 157 1 2 := joinBlocks grp66.2.1 b2166
  have b2168 : edgeBlock 9 157 2 0 := joinBlocks grp66.1 b2167
  have b2169 : edgeBlock 8 1279 0 0 := by decide +kernel
  have b2170 : edgeBlock 7 10193 8 0 := by decide +kernel
  have b2171 : edgeBlock 7 10193 8 256 := by decide +kernel
  have b2172 : edgeBlock 7 10193 9 0 := joinBlocks b2170 b2171
  have b2173 : passed 8 10193 := fromEdges (by decide +kernel) b2172
  have b2174 : edgeBlock 8 1279 0 1 := fromChild (p := 10193) (by decide +kernel) b2173
  have b2175 : edgeBlock 8 1279 1 0 := joinBlocks b2169 b2174
  exact ⟨b2168, b2175⟩

set_option maxHeartbeats 0 in
private theorem grp68 : edgeBlock 9 157 1 4 ∧ passed 9 2917 := by
  have b2176 : edgeBlock 8 1279 1 2 := by decide +kernel
  have b2177 : edgeBlock 8 1279 2 0 := joinBlocks grp67.2 b2176
  have b2178 : edgeBlock 8 1279 2 4 := by decide +kernel
  have b2179 : edgeBlock 8 1279 3 0 := joinBlocks b2177 b2178
  have b2180 : edgeBlock 8 1279 3 8 := by decide +kernel
  have b2181 : edgeBlock 8 1279 4 0 := joinBlocks b2179 b2180
  have b2182 : edgeBlock 8 1279 4 16 := by decide +kernel
  have b2183 : edgeBlock 8 1279 5 0 := joinBlocks b2181 b2182
  have b2184 : edgeBlock 8 1279 5 32 := by decide +kernel
  have b2185 : edgeBlock 8 1279 6 0 := joinBlocks b2183 b2184
  have b2186 : edgeBlock 8 1279 6 64 := by decide +kernel
  have b2187 : edgeBlock 8 1279 7 0 := joinBlocks b2185 b2186
  have b2188 : edgeBlock 8 1279 7 128 := by decide +kernel
  have b2189 : edgeBlock 8 1279 8 0 := joinBlocks b2187 b2188
  have b2190 : edgeBlock 8 1279 8 256 := by decide +kernel
  have b2191 : edgeBlock 8 1279 9 0 := joinBlocks b2189 b2190
  have b2192 : edgeBlock 8 1279 9 512 := by decide +kernel
  have b2193 : edgeBlock 8 1279 10 0 := joinBlocks b2191 b2192
  have b2194 : passed 9 1279 := fromEdges (by decide +kernel) b2193
  have b2195 : edgeBlock 9 157 0 4 := fromChild (p := 1279) (by decide +kernel) b2194
  have b2196 : edgeBlock 9 157 0 5 := by decide +kernel
  have b2197 : edgeBlock 9 157 1 4 := joinBlocks b2195 b2196
  have b2198 : edgeBlock 8 2917 5 0 := by decide +kernel
  have b2199 : edgeBlock 8 2917 5 32 := by decide +kernel
  have b2200 : edgeBlock 8 2917 6 0 := joinBlocks b2198 b2199
  have b2201 : edgeBlock 8 2917 6 64 := by decide +kernel
  have b2202 : edgeBlock 8 2917 7 0 := joinBlocks b2200 b2201
  have b2203 : edgeBlock 8 2917 7 128 := by decide +kernel
  have b2204 : edgeBlock 8 2917 8 0 := joinBlocks b2202 b2203
  have b2205 : edgeBlock 8 2917 8 256 := by decide +kernel
  have b2206 : edgeBlock 8 2917 9 0 := joinBlocks b2204 b2205
  have b2207 : passed 9 2917 := fromEdges (by decide +kernel) b2206
  exact ⟨b2197, b2207⟩

set_option maxHeartbeats 0 in
private theorem grp69 : edgeBlock 10 37 1 0 ∧ edgeBlock 10 37 0 2 ∧ edgeBlock 9 467 1 0 ∧ edgeBlock 9 467 0 2 ∧ edgeBlock 8 4357 3 0 ∧ edgeBlock 8 4357 3 8 := by
  have b2208 : edgeBlock 9 157 0 6 := fromChild (p := 2917) (by decide +kernel) grp68.2
  have b2209 : edgeBlock 9 157 0 7 := by decide +kernel
  have b2210 : edgeBlock 9 157 1 6 := joinBlocks b2208 b2209
  have b2211 : edgeBlock 9 157 2 4 := joinBlocks grp68.1 b2210
  have b2212 : edgeBlock 9 157 3 0 := joinBlocks grp67.1 b2211
  have b2213 : edgeBlock 9 157 2 8 := by decide +kernel
  have b2214 : edgeBlock 9 157 2 12 := by decide +kernel
  have b2215 : edgeBlock 9 157 3 8 := joinBlocks b2213 b2214
  have b2216 : edgeBlock 9 157 4 0 := joinBlocks b2212 b2215
  have b2217 : edgeBlock 9 157 4 16 := by decide +kernel
  have b2218 : edgeBlock 9 157 5 0 := joinBlocks b2216 b2217
  have b2219 : edgeBlock 9 157 5 32 := by decide +kernel
  have b2220 : edgeBlock 9 157 6 0 := joinBlocks b2218 b2219
  have b2221 : edgeBlock 9 157 6 64 := by decide +kernel
  have b2222 : edgeBlock 9 157 7 0 := joinBlocks b2220 b2221
  have b2223 : edgeBlock 9 157 7 128 := by decide +kernel
  have b2224 : edgeBlock 9 157 8 0 := joinBlocks b2222 b2223
  have b2225 : edgeBlock 9 157 8 256 := by decide +kernel
  have b2226 : edgeBlock 9 157 9 0 := joinBlocks b2224 b2225
  have b2227 : edgeBlock 9 157 9 512 := by decide +kernel
  have b2228 : edgeBlock 9 157 10 0 := joinBlocks b2226 b2227
  have b2229 : edgeBlock 9 157 10 1024 := by decide +kernel
  have b2230 : edgeBlock 9 157 11 0 := joinBlocks b2228 b2229
  have b2231 : passed 10 157 := fromEdges (by decide +kernel) b2230
  have b2232 : edgeBlock 10 37 0 0 := fromChild (p := 157) (by decide +kernel) b2231
  have b2233 : edgeBlock 10 37 0 1 := by decide +kernel
  have b2234 : edgeBlock 10 37 1 0 := joinBlocks b2232 b2233
  have b2235 : edgeBlock 10 37 0 2 := by decide +kernel
  have b2236 : edgeBlock 9 467 1 0 := by decide +kernel
  have b2237 : edgeBlock 9 467 0 2 := by decide +kernel
  have b2238 : edgeBlock 8 4357 3 0 := by decide +kernel
  have b2239 : edgeBlock 8 4357 3 8 := by decide +kernel
  exact ⟨b2234, b2235, b2236, b2237, b2238, b2239⟩

set_option maxHeartbeats 0 in
private theorem grp70 : edgeBlock 10 37 1 2 := by
  have b2240 : edgeBlock 8 4357 4 0 := joinBlocks grp69.2.2.2.2.1 grp69.2.2.2.2.2
  have b2241 : edgeBlock 8 4357 4 16 := by decide +kernel
  have b2242 : edgeBlock 8 4357 5 0 := joinBlocks b2240 b2241
  have b2243 : edgeBlock 8 4357 5 32 := by decide +kernel
  have b2244 : edgeBlock 8 4357 6 0 := joinBlocks b2242 b2243
  have b2245 : edgeBlock 8 4357 6 64 := by decide +kernel
  have b2246 : edgeBlock 8 4357 7 0 := joinBlocks b2244 b2245
  have b2247 : edgeBlock 8 4357 7 128 := by decide +kernel
  have b2248 : edgeBlock 8 4357 8 0 := joinBlocks b2246 b2247
  have b2249 : passed 9 4357 := fromEdges (by decide +kernel) b2248
  have b2250 : edgeBlock 9 467 0 3 := fromChild (p := 4357) (by decide +kernel) b2249
  have b2251 : edgeBlock 9 467 1 2 := joinBlocks grp69.2.2.2.1 b2250
  have b2252 : edgeBlock 9 467 2 0 := joinBlocks grp69.2.2.1 b2251
  have b2253 : edgeBlock 9 467 2 4 := by decide +kernel
  have b2254 : edgeBlock 9 467 3 0 := joinBlocks b2252 b2253
  have b2255 : edgeBlock 9 467 3 8 := by decide +kernel
  have b2256 : edgeBlock 9 467 4 0 := joinBlocks b2254 b2255
  have b2257 : edgeBlock 9 467 4 16 := by decide +kernel
  have b2258 : edgeBlock 9 467 5 0 := joinBlocks b2256 b2257
  have b2259 : edgeBlock 9 467 5 32 := by decide +kernel
  have b2260 : edgeBlock 9 467 6 0 := joinBlocks b2258 b2259
  have b2261 : edgeBlock 9 467 6 64 := by decide +kernel
  have b2262 : edgeBlock 9 467 7 0 := joinBlocks b2260 b2261
  have b2263 : edgeBlock 9 467 7 128 := by decide +kernel
  have b2264 : edgeBlock 9 467 8 0 := joinBlocks b2262 b2263
  have b2265 : edgeBlock 9 467 8 256 := by decide +kernel
  have b2266 : edgeBlock 9 467 9 0 := joinBlocks b2264 b2265
  have b2267 : edgeBlock 9 467 9 512 := by decide +kernel
  have b2268 : edgeBlock 9 467 10 0 := joinBlocks b2266 b2267
  have b2269 : passed 10 467 := fromEdges (by decide +kernel) b2268
  have b2270 : edgeBlock 10 37 0 3 := fromChild (p := 467) (by decide +kernel) b2269
  have b2271 : edgeBlock 10 37 1 2 := joinBlocks grp69.2.1 b2270
  exact b2271

set_option maxHeartbeats 0 in
private theorem grp71 : edgeBlock 10 37 3 0 ∧ edgeBlock 10 37 1 8 ∧ edgeBlock 9 743 7 0 ∧ edgeBlock 9 743 7 128 := by
  have b2272 : edgeBlock 10 37 2 0 := joinBlocks grp69.1 grp70
  have b2273 : edgeBlock 9 271 4 0 := by decide +kernel
  have b2274 : edgeBlock 9 271 4 16 := by decide +kernel
  have b2275 : edgeBlock 9 271 5 0 := joinBlocks b2273 b2274
  have b2276 : edgeBlock 9 271 5 32 := by decide +kernel
  have b2277 : edgeBlock 9 271 6 0 := joinBlocks b2275 b2276
  have b2278 : edgeBlock 9 271 6 64 := by decide +kernel
  have b2279 : edgeBlock 9 271 7 0 := joinBlocks b2277 b2278
  have b2280 : edgeBlock 9 271 7 128 := by decide +kernel
  have b2281 : edgeBlock 9 271 8 0 := joinBlocks b2279 b2280
  have b2282 : edgeBlock 9 271 8 256 := by decide +kernel
  have b2283 : edgeBlock 9 271 9 0 := joinBlocks b2281 b2282
  have b2284 : edgeBlock 9 271 9 512 := by decide +kernel
  have b2285 : edgeBlock 9 271 10 0 := joinBlocks b2283 b2284
  have b2286 : passed 10 271 := fromEdges (by decide +kernel) b2285
  have b2287 : edgeBlock 10 37 0 4 := fromChild (p := 271) (by decide +kernel) b2286
  have b2288 : edgeBlock 10 37 0 5 := by decide +kernel
  have b2289 : edgeBlock 10 37 1 4 := joinBlocks b2287 b2288
  have b2290 : edgeBlock 10 37 0 6 := by decide +kernel
  have b2291 : edgeBlock 10 37 0 7 := fromChild (p := 1013) (by decide +kernel) grp18.2.1
  have b2292 : edgeBlock 10 37 1 6 := joinBlocks b2290 b2291
  have b2293 : edgeBlock 10 37 2 4 := joinBlocks b2289 b2292
  have b2294 : edgeBlock 10 37 3 0 := joinBlocks b2272 b2293
  have b2295 : edgeBlock 10 37 1 8 := by decide +kernel
  have b2296 : edgeBlock 9 743 4 0 := by decide +kernel
  have b2297 : edgeBlock 9 743 4 16 := by decide +kernel
  have b2298 : edgeBlock 9 743 5 0 := joinBlocks b2296 b2297
  have b2299 : edgeBlock 9 743 5 32 := by decide +kernel
  have b2300 : edgeBlock 9 743 6 0 := joinBlocks b2298 b2299
  have b2301 : edgeBlock 9 743 6 64 := by decide +kernel
  have b2302 : edgeBlock 9 743 7 0 := joinBlocks b2300 b2301
  have b2303 : edgeBlock 9 743 7 128 := by decide +kernel
  exact ⟨b2294, b2295, b2302, b2303⟩

set_option maxHeartbeats 0 in
private theorem grp72 : edgeBlock 10 37 10 0 ∧ edgeBlock 10 37 9 1024 := by
  have b2304 : edgeBlock 9 743 8 0 := joinBlocks grp71.2.2.1 grp71.2.2.2
  have b2305 : edgeBlock 9 743 8 256 := by decide +kernel
  have b2306 : edgeBlock 9 743 9 0 := joinBlocks b2304 b2305
  have b2307 : passed 10 743 := fromEdges (by decide +kernel) b2306
  have b2308 : edgeBlock 10 37 0 10 := fromChild (p := 743) (by decide +kernel) b2307
  have b2309 : edgeBlock 10 37 0 11 := by decide +kernel
  have b2310 : edgeBlock 10 37 1 10 := joinBlocks b2308 b2309
  have b2311 : edgeBlock 10 37 2 8 := joinBlocks grp71.2.1 b2310
  have b2312 : edgeBlock 10 37 2 12 := by decide +kernel
  have b2313 : edgeBlock 10 37 3 8 := joinBlocks b2311 b2312
  have b2314 : edgeBlock 10 37 4 0 := joinBlocks grp71.1 b2313
  have b2315 : edgeBlock 10 37 4 16 := by decide +kernel
  have b2316 : edgeBlock 10 37 5 0 := joinBlocks b2314 b2315
  have b2317 : edgeBlock 10 37 3 32 := by decide +kernel
  have b2318 : edgeBlock 10 37 3 40 := by decide +kernel
  have b2319 : edgeBlock 10 37 4 32 := joinBlocks b2317 b2318
  have b2320 : edgeBlock 10 37 2 48 := by decide +kernel
  have b2321 : edgeBlock 10 37 2 52 := by decide +kernel
  have b2322 : edgeBlock 10 37 3 48 := joinBlocks b2320 b2321
  have b2323 : edgeBlock 10 37 3 56 := by decide +kernel
  have b2324 : edgeBlock 10 37 4 48 := joinBlocks b2322 b2323
  have b2325 : edgeBlock 10 37 5 32 := joinBlocks b2319 b2324
  have b2326 : edgeBlock 10 37 6 0 := joinBlocks b2316 b2325
  have b2327 : edgeBlock 10 37 6 64 := by decide +kernel
  have b2328 : edgeBlock 10 37 7 0 := joinBlocks b2326 b2327
  have b2329 : edgeBlock 10 37 7 128 := by decide +kernel
  have b2330 : edgeBlock 10 37 8 0 := joinBlocks b2328 b2329
  have b2331 : edgeBlock 10 37 8 256 := by decide +kernel
  have b2332 : edgeBlock 10 37 9 0 := joinBlocks b2330 b2331
  have b2333 : edgeBlock 10 37 9 512 := by decide +kernel
  have b2334 : edgeBlock 10 37 10 0 := joinBlocks b2332 b2333
  have b2335 : edgeBlock 10 37 9 1024 := by decide +kernel
  exact ⟨b2334, b2335⟩

set_option maxHeartbeats 0 in
private theorem grp73 : seedBlock 1 8 ∧ seedBlock 0 10 ∧ edgeBlock 8 1019 0 0 ∧ edgeBlock 6 29527 5 0 ∧ edgeBlock 6 29527 5 32 := by
  have b2336 : edgeBlock 10 37 9 1536 := by decide +kernel
  have b2337 : edgeBlock 10 37 10 1024 := joinBlocks grp72.2 b2336
  have b2338 : edgeBlock 10 37 11 0 := joinBlocks grp72.1 b2337
  have b2339 : passed 11 37 := fromEdges (by decide +kernel) b2338
  have b2340 : seedBlock 0 9 := seedFromChild b2339
  have b2341 : seedBlock 1 8 := joinBlocks grp60.2.1 b2340
  have b2342 : seedBlock 0 10 := by decide +kernel
  have b2343 : edgeBlock 7 7417 4 0 := by decide +kernel
  have b2344 : edgeBlock 7 7417 4 16 := by decide +kernel
  have b2345 : edgeBlock 7 7417 5 0 := joinBlocks b2343 b2344
  have b2346 : edgeBlock 7 7417 5 32 := by decide +kernel
  have b2347 : edgeBlock 7 7417 6 0 := joinBlocks b2345 b2346
  have b2348 : edgeBlock 7 7417 6 64 := by decide +kernel
  have b2349 : edgeBlock 7 7417 7 0 := joinBlocks b2347 b2348
  have b2350 : edgeBlock 7 7417 7 128 := by decide +kernel
  have b2351 : edgeBlock 7 7417 8 0 := joinBlocks b2349 b2350
  have b2352 : edgeBlock 7 7417 8 256 := by decide +kernel
  have b2353 : edgeBlock 7 7417 9 0 := joinBlocks b2351 b2352
  have b2354 : edgeBlock 7 7417 9 512 := by decide +kernel
  have b2355 : edgeBlock 7 7417 10 0 := joinBlocks b2353 b2354
  have b2356 : passed 8 7417 := fromEdges (by decide +kernel) b2355
  have b2357 : edgeBlock 8 1019 0 0 := fromChild (p := 7417) (by decide +kernel) b2356
  have b2358 : edgeBlock 6 29527 1 0 := by decide +kernel
  have b2359 : edgeBlock 6 29527 1 2 := by decide +kernel
  have b2360 : edgeBlock 6 29527 2 0 := joinBlocks b2358 b2359
  have b2361 : edgeBlock 6 29527 2 4 := by decide +kernel
  have b2362 : edgeBlock 6 29527 3 0 := joinBlocks b2360 b2361
  have b2363 : edgeBlock 6 29527 3 8 := by decide +kernel
  have b2364 : edgeBlock 6 29527 4 0 := joinBlocks b2362 b2363
  have b2365 : edgeBlock 6 29527 4 16 := by decide +kernel
  have b2366 : edgeBlock 6 29527 5 0 := joinBlocks b2364 b2365
  have b2367 : edgeBlock 6 29527 5 32 := by decide +kernel
  exact ⟨b2341, b2342, b2357, b2366, b2367⟩

set_option maxHeartbeats 0 in
private theorem grp74 : edgeBlock 7 6011 0 0 ∧ edgeBlock 6 47653 1 0 := by
  have b2368 : edgeBlock 6 29527 6 0 := joinBlocks grp73.2.2.2.1 grp73.2.2.2.2
  have b2369 : edgeBlock 6 29527 6 64 := by decide +kernel
  have b2370 : edgeBlock 6 29527 7 0 := joinBlocks b2368 b2369
  have b2371 : edgeBlock 6 29527 7 128 := by decide +kernel
  have b2372 : edgeBlock 6 29527 8 0 := joinBlocks b2370 b2371
  have b2373 : edgeBlock 6 29527 8 256 := by decide +kernel
  have b2374 : edgeBlock 6 29527 9 0 := joinBlocks b2372 b2373
  have b2375 : edgeBlock 6 29527 9 512 := by decide +kernel
  have b2376 : edgeBlock 6 29527 10 0 := joinBlocks b2374 b2375
  have b2377 : passed 7 29527 := fromEdges (by decide +kernel) b2376
  have b2378 : edgeBlock 7 6011 0 0 := fromChild (p := 29527) (by decide +kernel) b2377
  have b2379 : edgeBlock 5 161047 2 0 := by decide +kernel
  have b2380 : edgeBlock 5 161047 1 4 := by decide +kernel
  have b2381 : edgeBlock 5 161047 1 6 := by decide +kernel
  have b2382 : edgeBlock 5 161047 2 4 := joinBlocks b2380 b2381
  have b2383 : edgeBlock 5 161047 3 0 := joinBlocks b2379 b2382
  have b2384 : edgeBlock 5 161047 3 8 := by decide +kernel
  have b2385 : edgeBlock 5 161047 4 0 := joinBlocks b2383 b2384
  have b2386 : edgeBlock 5 161047 4 16 := by decide +kernel
  have b2387 : edgeBlock 5 161047 5 0 := joinBlocks b2385 b2386
  have b2388 : edgeBlock 5 161047 5 32 := by decide +kernel
  have b2389 : edgeBlock 5 161047 6 0 := joinBlocks b2387 b2388
  have b2390 : edgeBlock 5 161047 6 64 := by decide +kernel
  have b2391 : edgeBlock 5 161047 7 0 := joinBlocks b2389 b2390
  have b2392 : edgeBlock 5 161047 7 128 := by decide +kernel
  have b2393 : edgeBlock 5 161047 8 0 := joinBlocks b2391 b2392
  have b2394 : edgeBlock 5 161047 8 256 := by decide +kernel
  have b2395 : edgeBlock 5 161047 9 0 := joinBlocks b2393 b2394
  have b2396 : passed 6 161047 := fromEdges (by decide +kernel) b2395
  have b2397 : edgeBlock 6 47653 0 0 := fromChild (p := 161047) (by decide +kernel) b2396
  have b2398 : edgeBlock 6 47653 0 1 := by decide +kernel
  have b2399 : edgeBlock 6 47653 1 0 := joinBlocks b2397 b2398
  exact ⟨b2378, b2399⟩

set_option maxHeartbeats 0 in
private theorem grp75 : edgeBlock 7 6011 7 0 ∧ edgeBlock 7 6011 7 128 := by
  have b2400 : edgeBlock 6 47653 1 2 := by decide +kernel
  have b2401 : edgeBlock 6 47653 2 0 := joinBlocks grp74.2 b2400
  have b2402 : edgeBlock 6 47653 2 4 := by decide +kernel
  have b2403 : edgeBlock 6 47653 3 0 := joinBlocks b2401 b2402
  have b2404 : edgeBlock 6 47653 3 8 := by decide +kernel
  have b2405 : edgeBlock 6 47653 4 0 := joinBlocks b2403 b2404
  have b2406 : edgeBlock 6 47653 4 16 := by decide +kernel
  have b2407 : edgeBlock 6 47653 5 0 := joinBlocks b2405 b2406
  have b2408 : edgeBlock 6 47653 5 32 := by decide +kernel
  have b2409 : edgeBlock 6 47653 6 0 := joinBlocks b2407 b2408
  have b2410 : edgeBlock 6 47653 6 64 := by decide +kernel
  have b2411 : edgeBlock 6 47653 7 0 := joinBlocks b2409 b2410
  have b2412 : edgeBlock 6 47653 7 128 := by decide +kernel
  have b2413 : edgeBlock 6 47653 8 0 := joinBlocks b2411 b2412
  have b2414 : edgeBlock 6 47653 8 256 := by decide +kernel
  have b2415 : edgeBlock 6 47653 9 0 := joinBlocks b2413 b2414
  have b2416 : passed 7 47653 := fromEdges (by decide +kernel) b2415
  have b2417 : edgeBlock 7 6011 0 1 := fromChild (p := 47653) (by decide +kernel) b2416
  have b2418 : edgeBlock 7 6011 1 0 := joinBlocks grp74.1 b2417
  have b2419 : edgeBlock 7 6011 1 2 := by decide +kernel
  have b2420 : edgeBlock 7 6011 2 0 := joinBlocks b2418 b2419
  have b2421 : edgeBlock 7 6011 2 4 := by decide +kernel
  have b2422 : edgeBlock 7 6011 3 0 := joinBlocks b2420 b2421
  have b2423 : edgeBlock 7 6011 3 8 := by decide +kernel
  have b2424 : edgeBlock 7 6011 4 0 := joinBlocks b2422 b2423
  have b2425 : edgeBlock 7 6011 4 16 := by decide +kernel
  have b2426 : edgeBlock 7 6011 5 0 := joinBlocks b2424 b2425
  have b2427 : edgeBlock 7 6011 5 32 := by decide +kernel
  have b2428 : edgeBlock 7 6011 6 0 := joinBlocks b2426 b2427
  have b2429 : edgeBlock 7 6011 6 64 := by decide +kernel
  have b2430 : edgeBlock 7 6011 7 0 := joinBlocks b2428 b2429
  have b2431 : edgeBlock 7 6011 7 128 := by decide +kernel
  exact ⟨b2430, b2431⟩

set_option maxHeartbeats 0 in
private theorem grp76 : edgeBlock 8 1019 6 0 := by
  have b2432 : edgeBlock 7 6011 8 0 := joinBlocks grp75.1 grp75.2
  have b2433 : edgeBlock 7 6011 8 256 := by decide +kernel
  have b2434 : edgeBlock 7 6011 9 0 := joinBlocks b2432 b2433
  have b2435 : edgeBlock 7 6011 9 512 := by decide +kernel
  have b2436 : edgeBlock 7 6011 10 0 := joinBlocks b2434 b2435
  have b2437 : passed 8 6011 := fromEdges (by decide +kernel) b2436
  have b2438 : edgeBlock 8 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b2437
  have b2439 : edgeBlock 8 1019 1 0 := joinBlocks grp73.2.2.1 b2438
  have b2440 : edgeBlock 8 1019 0 2 := by decide +kernel
  have b2441 : edgeBlock 7 9461 4 0 := by decide +kernel
  have b2442 : edgeBlock 7 9461 4 16 := by decide +kernel
  have b2443 : edgeBlock 7 9461 5 0 := joinBlocks b2441 b2442
  have b2444 : edgeBlock 7 9461 5 32 := by decide +kernel
  have b2445 : edgeBlock 7 9461 6 0 := joinBlocks b2443 b2444
  have b2446 : edgeBlock 7 9461 6 64 := by decide +kernel
  have b2447 : edgeBlock 7 9461 7 0 := joinBlocks b2445 b2446
  have b2448 : edgeBlock 7 9461 7 128 := by decide +kernel
  have b2449 : edgeBlock 7 9461 8 0 := joinBlocks b2447 b2448
  have b2450 : edgeBlock 7 9461 8 256 := by decide +kernel
  have b2451 : edgeBlock 7 9461 9 0 := joinBlocks b2449 b2450
  have b2452 : passed 8 9461 := fromEdges (by decide +kernel) b2451
  have b2453 : edgeBlock 8 1019 0 3 := fromChild (p := 9461) (by decide +kernel) b2452
  have b2454 : edgeBlock 8 1019 1 2 := joinBlocks b2440 b2453
  have b2455 : edgeBlock 8 1019 2 0 := joinBlocks b2439 b2454
  have b2456 : edgeBlock 8 1019 2 4 := by decide +kernel
  have b2457 : edgeBlock 8 1019 3 0 := joinBlocks b2455 b2456
  have b2458 : edgeBlock 8 1019 3 8 := by decide +kernel
  have b2459 : edgeBlock 8 1019 4 0 := joinBlocks b2457 b2458
  have b2460 : edgeBlock 8 1019 4 16 := by decide +kernel
  have b2461 : edgeBlock 8 1019 5 0 := joinBlocks b2459 b2460
  have b2462 : edgeBlock 8 1019 5 32 := by decide +kernel
  have b2463 : edgeBlock 8 1019 6 0 := joinBlocks b2461 b2462
  exact b2463

set_option maxHeartbeats 0 in
private theorem grp77 : edgeBlock 9 179 2 0 ∧ edgeBlock 9 179 1 4 ∧ edgeBlock 9 179 0 6 ∧ passed 9 2347 := by
  have b2464 : edgeBlock 8 1019 6 64 := by decide +kernel
  have b2465 : edgeBlock 8 1019 7 0 := joinBlocks grp76 b2464
  have b2466 : edgeBlock 8 1019 7 128 := by decide +kernel
  have b2467 : edgeBlock 8 1019 8 0 := joinBlocks b2465 b2466
  have b2468 : edgeBlock 8 1019 8 256 := by decide +kernel
  have b2469 : edgeBlock 8 1019 9 0 := joinBlocks b2467 b2468
  have b2470 : edgeBlock 8 1019 9 512 := by decide +kernel
  have b2471 : edgeBlock 8 1019 10 0 := joinBlocks b2469 b2470
  have b2472 : edgeBlock 8 1019 10 1024 := by decide +kernel
  have b2473 : edgeBlock 8 1019 11 0 := joinBlocks b2471 b2472
  have b2474 : passed 9 1019 := fromEdges (by decide +kernel) b2473
  have b2475 : edgeBlock 9 179 0 0 := fromChild (p := 1019) (by decide +kernel) b2474
  have b2476 : edgeBlock 9 179 0 1 := by decide +kernel
  have b2477 : edgeBlock 9 179 1 0 := joinBlocks b2475 b2476
  have b2478 : edgeBlock 9 179 1 2 := by decide +kernel
  have b2479 : edgeBlock 9 179 2 0 := joinBlocks b2477 b2478
  have b2480 : edgeBlock 9 179 1 4 := by decide +kernel
  have b2481 : edgeBlock 9 179 0 6 := by decide +kernel
  have b2482 : edgeBlock 8 2347 3 0 := by decide +kernel
  have b2483 : edgeBlock 8 2347 3 8 := by decide +kernel
  have b2484 : edgeBlock 8 2347 4 0 := joinBlocks b2482 b2483
  have b2485 : edgeBlock 8 2347 4 16 := by decide +kernel
  have b2486 : edgeBlock 8 2347 5 0 := joinBlocks b2484 b2485
  have b2487 : edgeBlock 8 2347 5 32 := by decide +kernel
  have b2488 : edgeBlock 8 2347 6 0 := joinBlocks b2486 b2487
  have b2489 : edgeBlock 8 2347 6 64 := by decide +kernel
  have b2490 : edgeBlock 8 2347 7 0 := joinBlocks b2488 b2489
  have b2491 : edgeBlock 8 2347 7 128 := by decide +kernel
  have b2492 : edgeBlock 8 2347 8 0 := joinBlocks b2490 b2491
  have b2493 : edgeBlock 8 2347 8 256 := by decide +kernel
  have b2494 : edgeBlock 8 2347 9 0 := joinBlocks b2492 b2493
  have b2495 : passed 9 2347 := fromEdges (by decide +kernel) b2494
  exact ⟨b2479, b2480, b2481, b2495⟩

set_option maxHeartbeats 0 in
private theorem grp78 : edgeBlock 9 179 6 0 := by
  have b2496 : edgeBlock 9 179 0 7 := fromChild (p := 2347) (by decide +kernel) grp77.2.2.2
  have b2497 : edgeBlock 9 179 1 6 := joinBlocks grp77.2.2.1 b2496
  have b2498 : edgeBlock 9 179 2 4 := joinBlocks grp77.2.1 b2497
  have b2499 : edgeBlock 9 179 3 0 := joinBlocks grp77.1 b2498
  have b2500 : edgeBlock 9 179 2 8 := by decide +kernel
  have b2501 : edgeBlock 9 179 1 12 := by decide +kernel
  have b2502 : edgeBlock 9 179 0 14 := by decide +kernel
  have b2503 : edgeBlock 8 5059 2 0 := by decide +kernel
  have b2504 : edgeBlock 8 5059 2 4 := by decide +kernel
  have b2505 : edgeBlock 8 5059 3 0 := joinBlocks b2503 b2504
  have b2506 : edgeBlock 8 5059 3 8 := by decide +kernel
  have b2507 : edgeBlock 8 5059 4 0 := joinBlocks b2505 b2506
  have b2508 : edgeBlock 8 5059 4 16 := by decide +kernel
  have b2509 : edgeBlock 8 5059 5 0 := joinBlocks b2507 b2508
  have b2510 : edgeBlock 8 5059 5 32 := by decide +kernel
  have b2511 : edgeBlock 8 5059 6 0 := joinBlocks b2509 b2510
  have b2512 : edgeBlock 8 5059 6 64 := by decide +kernel
  have b2513 : edgeBlock 8 5059 7 0 := joinBlocks b2511 b2512
  have b2514 : edgeBlock 8 5059 7 128 := by decide +kernel
  have b2515 : edgeBlock 8 5059 8 0 := joinBlocks b2513 b2514
  have b2516 : passed 9 5059 := fromEdges (by decide +kernel) b2515
  have b2517 : edgeBlock 9 179 0 15 := fromChild (p := 5059) (by decide +kernel) b2516
  have b2518 : edgeBlock 9 179 1 14 := joinBlocks b2502 b2517
  have b2519 : edgeBlock 9 179 2 12 := joinBlocks b2501 b2518
  have b2520 : edgeBlock 9 179 3 8 := joinBlocks b2500 b2519
  have b2521 : edgeBlock 9 179 4 0 := joinBlocks b2499 b2520
  have b2522 : edgeBlock 9 179 3 16 := by decide +kernel
  have b2523 : edgeBlock 9 179 3 24 := by decide +kernel
  have b2524 : edgeBlock 9 179 4 16 := joinBlocks b2522 b2523
  have b2525 : edgeBlock 9 179 5 0 := joinBlocks b2521 b2524
  have b2526 : edgeBlock 9 179 5 32 := by decide +kernel
  have b2527 : edgeBlock 9 179 6 0 := joinBlocks b2525 b2526
  exact b2527

set_option maxHeartbeats 0 in
private theorem grp79 : edgeBlock 10 41 3 0 ∧ edgeBlock 10 41 2 8 ∧ edgeBlock 10 41 0 12 := by
  have b2528 : edgeBlock 9 179 6 64 := by decide +kernel
  have b2529 : edgeBlock 9 179 7 0 := joinBlocks grp78 b2528
  have b2530 : edgeBlock 9 179 7 128 := by decide +kernel
  have b2531 : edgeBlock 9 179 8 0 := joinBlocks b2529 b2530
  have b2532 : edgeBlock 9 179 8 256 := by decide +kernel
  have b2533 : edgeBlock 9 179 9 0 := joinBlocks b2531 b2532
  have b2534 : edgeBlock 9 179 9 512 := by decide +kernel
  have b2535 : edgeBlock 9 179 10 0 := joinBlocks b2533 b2534
  have b2536 : edgeBlock 9 179 10 1024 := by decide +kernel
  have b2537 : edgeBlock 9 179 11 0 := joinBlocks b2535 b2536
  have b2538 : passed 10 179 := fromEdges (by decide +kernel) b2537
  have b2539 : edgeBlock 10 41 0 0 := fromChild (p := 179) (by decide +kernel) b2538
  have b2540 : edgeBlock 10 41 0 1 := by decide +kernel
  have b2541 : edgeBlock 10 41 1 0 := joinBlocks b2539 b2540
  have b2542 : edgeBlock 10 41 1 2 := by decide +kernel
  have b2543 : edgeBlock 10 41 2 0 := joinBlocks b2541 b2542
  have b2544 : edgeBlock 9 673 8 0 := by decide +kernel
  have b2545 : edgeBlock 9 673 8 256 := by decide +kernel
  have b2546 : edgeBlock 9 673 9 0 := joinBlocks b2544 b2545
  have b2547 : passed 10 673 := fromEdges (by decide +kernel) b2546
  have b2548 : edgeBlock 10 41 0 4 := fromChild (p := 673) (by decide +kernel) b2547
  have b2549 : edgeBlock 10 41 0 5 := by decide +kernel
  have b2550 : edgeBlock 10 41 1 4 := joinBlocks b2548 b2549
  have b2551 : edgeBlock 10 41 1 6 := by decide +kernel
  have b2552 : edgeBlock 10 41 2 4 := joinBlocks b2550 b2551
  have b2553 : edgeBlock 10 41 3 0 := joinBlocks b2543 b2552
  have b2554 : edgeBlock 10 41 0 8 := by decide +kernel
  have b2555 : edgeBlock 10 41 0 9 := fromChild (p := 983) (by decide +kernel) grp43.2.1
  have b2556 : edgeBlock 10 41 1 8 := joinBlocks b2554 b2555
  have b2557 : edgeBlock 10 41 1 10 := by decide +kernel
  have b2558 : edgeBlock 10 41 2 8 := joinBlocks b2556 b2557
  have b2559 : edgeBlock 10 41 0 12 := fromChild (p := 1321) (by decide +kernel) grp56.2.2
  exact ⟨b2553, b2558, b2559⟩

set_option maxHeartbeats 0 in
private theorem grp80 : seedBlock 2 8 ∧ edgeBlock 10 43 1 0 ∧ edgeBlock 10 43 0 2 := by
  have b2560 : edgeBlock 10 41 0 13 := by decide +kernel
  have b2561 : edgeBlock 10 41 1 12 := joinBlocks grp79.2.2 b2560
  have b2562 : edgeBlock 10 41 1 14 := by decide +kernel
  have b2563 : edgeBlock 10 41 2 12 := joinBlocks b2561 b2562
  have b2564 : edgeBlock 10 41 3 8 := joinBlocks grp79.2.1 b2563
  have b2565 : edgeBlock 10 41 4 0 := joinBlocks grp79.1 b2564
  have b2566 : edgeBlock 10 41 4 16 := by decide +kernel
  have b2567 : edgeBlock 10 41 5 0 := joinBlocks b2565 b2566
  have b2568 : edgeBlock 10 41 3 32 := by decide +kernel
  have b2569 : edgeBlock 10 41 3 40 := by decide +kernel
  have b2570 : edgeBlock 10 41 4 32 := joinBlocks b2568 b2569
  have b2571 : edgeBlock 10 41 4 48 := by decide +kernel
  have b2572 : edgeBlock 10 41 5 32 := joinBlocks b2570 b2571
  have b2573 : edgeBlock 10 41 6 0 := joinBlocks b2567 b2572
  have b2574 : edgeBlock 10 41 5 64 := by decide +kernel
  have b2575 : edgeBlock 10 41 5 96 := by decide +kernel
  have b2576 : edgeBlock 10 41 6 64 := joinBlocks b2574 b2575
  have b2577 : edgeBlock 10 41 7 0 := joinBlocks b2573 b2576
  have b2578 : edgeBlock 10 41 7 128 := by decide +kernel
  have b2579 : edgeBlock 10 41 8 0 := joinBlocks b2577 b2578
  have b2580 : edgeBlock 10 41 8 256 := by decide +kernel
  have b2581 : edgeBlock 10 41 9 0 := joinBlocks b2579 b2580
  have b2582 : edgeBlock 10 41 9 512 := by decide +kernel
  have b2583 : edgeBlock 10 41 10 0 := joinBlocks b2581 b2582
  have b2584 : edgeBlock 10 41 10 1024 := by decide +kernel
  have b2585 : edgeBlock 10 41 11 0 := joinBlocks b2583 b2584
  have b2586 : passed 11 41 := fromEdges (by decide +kernel) b2585
  have b2587 : seedBlock 0 11 := seedFromChild b2586
  have b2588 : seedBlock 1 10 := joinBlocks grp73.2.1 b2587
  have b2589 : seedBlock 2 8 := joinBlocks grp73.1 b2588
  have b2590 : edgeBlock 10 43 1 0 := by decide +kernel
  have b2591 : edgeBlock 10 43 0 2 := by decide +kernel
  exact ⟨b2589, b2590, b2591⟩

set_option maxHeartbeats 0 in
private theorem grp81 : edgeBlock 10 43 2 0 ∧ edgeBlock 10 43 1 4 ∧ edgeBlock 9 877 7 0 ∧ edgeBlock 9 877 7 128 := by
  have b2592 : edgeBlock 9 311 2 0 := by decide +kernel
  have b2593 : edgeBlock 9 311 1 4 := by decide +kernel
  have b2594 : edgeBlock 9 311 1 6 := by decide +kernel
  have b2595 : edgeBlock 9 311 2 4 := joinBlocks b2593 b2594
  have b2596 : edgeBlock 9 311 3 0 := joinBlocks b2592 b2595
  have b2597 : edgeBlock 9 311 3 8 := by decide +kernel
  have b2598 : edgeBlock 9 311 4 0 := joinBlocks b2596 b2597
  have b2599 : edgeBlock 9 311 4 16 := by decide +kernel
  have b2600 : edgeBlock 9 311 5 0 := joinBlocks b2598 b2599
  have b2601 : edgeBlock 9 311 5 32 := by decide +kernel
  have b2602 : edgeBlock 9 311 6 0 := joinBlocks b2600 b2601
  have b2603 : edgeBlock 9 311 6 64 := by decide +kernel
  have b2604 : edgeBlock 9 311 7 0 := joinBlocks b2602 b2603
  have b2605 : edgeBlock 9 311 7 128 := by decide +kernel
  have b2606 : edgeBlock 9 311 8 0 := joinBlocks b2604 b2605
  have b2607 : edgeBlock 9 311 8 256 := by decide +kernel
  have b2608 : edgeBlock 9 311 9 0 := joinBlocks b2606 b2607
  have b2609 : edgeBlock 9 311 9 512 := by decide +kernel
  have b2610 : edgeBlock 9 311 10 0 := joinBlocks b2608 b2609
  have b2611 : passed 10 311 := fromEdges (by decide +kernel) b2610
  have b2612 : edgeBlock 10 43 0 3 := fromChild (p := 311) (by decide +kernel) b2611
  have b2613 : edgeBlock 10 43 1 2 := joinBlocks grp80.2.2 b2612
  have b2614 : edgeBlock 10 43 2 0 := joinBlocks grp80.2.1 b2613
  have b2615 : edgeBlock 10 43 1 4 := by decide +kernel
  have b2616 : edgeBlock 9 877 4 0 := by decide +kernel
  have b2617 : edgeBlock 9 877 4 16 := by decide +kernel
  have b2618 : edgeBlock 9 877 5 0 := joinBlocks b2616 b2617
  have b2619 : edgeBlock 9 877 5 32 := by decide +kernel
  have b2620 : edgeBlock 9 877 6 0 := joinBlocks b2618 b2619
  have b2621 : edgeBlock 9 877 6 64 := by decide +kernel
  have b2622 : edgeBlock 9 877 7 0 := joinBlocks b2620 b2621
  have b2623 : edgeBlock 9 877 7 128 := by decide +kernel
  exact ⟨b2614, b2615, b2622, b2623⟩

set_option maxHeartbeats 0 in
private theorem grp82 : edgeBlock 10 43 6 0 ∧ edgeBlock 10 43 6 64 := by
  have b2624 : edgeBlock 9 877 8 0 := joinBlocks grp81.2.2.1 grp81.2.2.2
  have b2625 : edgeBlock 9 877 8 256 := by decide +kernel
  have b2626 : edgeBlock 9 877 9 0 := joinBlocks b2624 b2625
  have b2627 : passed 10 877 := fromEdges (by decide +kernel) b2626
  have b2628 : edgeBlock 10 43 0 6 := fromChild (p := 877) (by decide +kernel) b2627
  have b2629 : edgeBlock 10 43 0 7 := fromChild (p := 563) (by decide +kernel) grp19.1
  have b2630 : edgeBlock 10 43 1 6 := joinBlocks b2628 b2629
  have b2631 : edgeBlock 10 43 2 4 := joinBlocks grp81.2.1 b2630
  have b2632 : edgeBlock 10 43 3 0 := joinBlocks grp81.1 b2631
  have b2633 : edgeBlock 10 43 0 8 := by decide +kernel
  have b2634 : edgeBlock 10 43 0 9 := fromChild (p := 751) (by decide +kernel) grp43.2.2.1
  have b2635 : edgeBlock 10 43 1 8 := joinBlocks b2633 b2634
  have b2636 : edgeBlock 10 43 1 10 := by decide +kernel
  have b2637 : edgeBlock 10 43 2 8 := joinBlocks b2635 b2636
  have b2638 : edgeBlock 10 43 0 12 := by decide +kernel
  have b2639 : edgeBlock 10 43 0 13 := fromChild (p := 1381) (by decide +kernel) grp59.2.1
  have b2640 : edgeBlock 10 43 1 12 := joinBlocks b2638 b2639
  have b2641 : edgeBlock 10 43 1 14 := by decide +kernel
  have b2642 : edgeBlock 10 43 2 12 := joinBlocks b2640 b2641
  have b2643 : edgeBlock 10 43 3 8 := joinBlocks b2637 b2642
  have b2644 : edgeBlock 10 43 4 0 := joinBlocks b2632 b2643
  have b2645 : edgeBlock 10 43 4 16 := by decide +kernel
  have b2646 : edgeBlock 10 43 5 0 := joinBlocks b2644 b2645
  have b2647 : edgeBlock 10 43 4 32 := by decide +kernel
  have b2648 : edgeBlock 10 43 4 48 := by decide +kernel
  have b2649 : edgeBlock 10 43 5 32 := joinBlocks b2647 b2648
  have b2650 : edgeBlock 10 43 6 0 := joinBlocks b2646 b2649
  have b2651 : edgeBlock 10 43 4 64 := by decide +kernel
  have b2652 : edgeBlock 10 43 4 80 := by decide +kernel
  have b2653 : edgeBlock 10 43 5 64 := joinBlocks b2651 b2652
  have b2654 : edgeBlock 10 43 5 96 := by decide +kernel
  have b2655 : edgeBlock 10 43 6 64 := joinBlocks b2653 b2654
  exact ⟨b2650, b2655⟩

set_option maxHeartbeats 0 in
private theorem grp83 : seedBlock 1 12 ∧ edgeBlock 10 47 1 0 ∧ edgeBlock 10 47 0 2 ∧ edgeBlock 8 2579 2 0 := by
  have b2656 : edgeBlock 10 43 7 0 := joinBlocks grp82.1 grp82.2
  have b2657 : edgeBlock 10 43 7 128 := by decide +kernel
  have b2658 : edgeBlock 10 43 8 0 := joinBlocks b2656 b2657
  have b2659 : edgeBlock 10 43 8 256 := by decide +kernel
  have b2660 : edgeBlock 10 43 9 0 := joinBlocks b2658 b2659
  have b2661 : edgeBlock 10 43 9 512 := by decide +kernel
  have b2662 : edgeBlock 10 43 10 0 := joinBlocks b2660 b2661
  have b2663 : edgeBlock 10 43 10 1024 := by decide +kernel
  have b2664 : edgeBlock 10 43 11 0 := joinBlocks b2662 b2663
  have b2665 : passed 11 43 := fromEdges (by decide +kernel) b2664
  have b2666 : seedBlock 0 12 := seedFromChild b2665
  have b2667 : seedBlock 0 13 := by decide +kernel
  have b2668 : seedBlock 1 12 := joinBlocks b2666 b2667
  have b2669 : edgeBlock 10 47 0 0 := by decide +kernel
  have b2670 : edgeBlock 9 293 4 0 := by decide +kernel
  have b2671 : edgeBlock 9 293 4 16 := by decide +kernel
  have b2672 : edgeBlock 9 293 5 0 := joinBlocks b2670 b2671
  have b2673 : edgeBlock 9 293 5 32 := by decide +kernel
  have b2674 : edgeBlock 9 293 6 0 := joinBlocks b2672 b2673
  have b2675 : edgeBlock 9 293 6 64 := by decide +kernel
  have b2676 : edgeBlock 9 293 7 0 := joinBlocks b2674 b2675
  have b2677 : edgeBlock 9 293 7 128 := by decide +kernel
  have b2678 : edgeBlock 9 293 8 0 := joinBlocks b2676 b2677
  have b2679 : edgeBlock 9 293 8 256 := by decide +kernel
  have b2680 : edgeBlock 9 293 9 0 := joinBlocks b2678 b2679
  have b2681 : edgeBlock 9 293 9 512 := by decide +kernel
  have b2682 : edgeBlock 9 293 10 0 := joinBlocks b2680 b2681
  have b2683 : passed 10 293 := fromEdges (by decide +kernel) b2682
  have b2684 : edgeBlock 10 47 0 1 := fromChild (p := 293) (by decide +kernel) b2683
  have b2685 : edgeBlock 10 47 1 0 := joinBlocks b2669 b2684
  have b2686 : edgeBlock 10 47 0 2 := by decide +kernel
  have b2687 : edgeBlock 8 2579 2 0 := by decide +kernel
  exact ⟨b2668, b2685, b2686, b2687⟩

set_option maxHeartbeats 0 in
private theorem grp84 : edgeBlock 9 641 8 0 := by
  have b2688 : edgeBlock 8 2579 2 4 := by decide +kernel
  have b2689 : edgeBlock 8 2579 3 0 := joinBlocks grp83.2.2.2 b2688
  have b2690 : edgeBlock 8 2579 3 8 := by decide +kernel
  have b2691 : edgeBlock 8 2579 4 0 := joinBlocks b2689 b2690
  have b2692 : edgeBlock 8 2579 4 16 := by decide +kernel
  have b2693 : edgeBlock 8 2579 5 0 := joinBlocks b2691 b2692
  have b2694 : edgeBlock 8 2579 5 32 := by decide +kernel
  have b2695 : edgeBlock 8 2579 6 0 := joinBlocks b2693 b2694
  have b2696 : edgeBlock 8 2579 6 64 := by decide +kernel
  have b2697 : edgeBlock 8 2579 7 0 := joinBlocks b2695 b2696
  have b2698 : edgeBlock 8 2579 7 128 := by decide +kernel
  have b2699 : edgeBlock 8 2579 8 0 := joinBlocks b2697 b2698
  have b2700 : edgeBlock 8 2579 8 256 := by decide +kernel
  have b2701 : edgeBlock 8 2579 9 0 := joinBlocks b2699 b2700
  have b2702 : passed 9 2579 := fromEdges (by decide +kernel) b2701
  have b2703 : edgeBlock 9 641 0 0 := fromChild (p := 2579) (by decide +kernel) b2702
  have b2704 : edgeBlock 9 641 0 1 := by decide +kernel
  have b2705 : edgeBlock 9 641 1 0 := joinBlocks b2703 b2704
  have b2706 : edgeBlock 9 641 1 2 := by decide +kernel
  have b2707 : edgeBlock 9 641 2 0 := joinBlocks b2705 b2706
  have b2708 : edgeBlock 9 641 2 4 := by decide +kernel
  have b2709 : edgeBlock 9 641 3 0 := joinBlocks b2707 b2708
  have b2710 : edgeBlock 9 641 3 8 := by decide +kernel
  have b2711 : edgeBlock 9 641 4 0 := joinBlocks b2709 b2710
  have b2712 : edgeBlock 9 641 4 16 := by decide +kernel
  have b2713 : edgeBlock 9 641 5 0 := joinBlocks b2711 b2712
  have b2714 : edgeBlock 9 641 5 32 := by decide +kernel
  have b2715 : edgeBlock 9 641 6 0 := joinBlocks b2713 b2714
  have b2716 : edgeBlock 9 641 6 64 := by decide +kernel
  have b2717 : edgeBlock 9 641 7 0 := joinBlocks b2715 b2716
  have b2718 : edgeBlock 9 641 7 128 := by decide +kernel
  have b2719 : edgeBlock 9 641 8 0 := joinBlocks b2717 b2718
  exact b2719

set_option maxHeartbeats 0 in
private theorem grp85 : edgeBlock 10 47 7 0 := by
  have b2720 : edgeBlock 9 641 8 256 := by decide +kernel
  have b2721 : edgeBlock 9 641 9 0 := joinBlocks grp84 b2720
  have b2722 : passed 10 641 := fromEdges (by decide +kernel) b2721
  have b2723 : edgeBlock 10 47 0 3 := fromChild (p := 641) (by decide +kernel) b2722
  have b2724 : edgeBlock 10 47 1 2 := joinBlocks grp83.2.2.1 b2723
  have b2725 : edgeBlock 10 47 2 0 := joinBlocks grp83.2.1 b2724
  have b2726 : edgeBlock 10 47 2 4 := by decide +kernel
  have b2727 : edgeBlock 10 47 3 0 := joinBlocks b2725 b2726
  have b2728 : edgeBlock 10 47 2 8 := by decide +kernel
  have b2729 : edgeBlock 10 47 0 12 := fromChild (p := 1621) (by decide +kernel) grp57.1
  have b2730 : edgeBlock 10 47 0 13 := by decide +kernel
  have b2731 : edgeBlock 10 47 1 12 := joinBlocks b2729 b2730
  have b2732 : edgeBlock 10 47 1 14 := by decide +kernel
  have b2733 : edgeBlock 10 47 2 12 := joinBlocks b2731 b2732
  have b2734 : edgeBlock 10 47 3 8 := joinBlocks b2728 b2733
  have b2735 : edgeBlock 10 47 4 0 := joinBlocks b2727 b2734
  have b2736 : edgeBlock 10 47 3 16 := by decide +kernel
  have b2737 : edgeBlock 10 47 2 24 := by decide +kernel
  have b2738 : edgeBlock 10 47 2 28 := by decide +kernel
  have b2739 : edgeBlock 10 47 3 24 := joinBlocks b2737 b2738
  have b2740 : edgeBlock 10 47 4 16 := joinBlocks b2736 b2739
  have b2741 : edgeBlock 10 47 5 0 := joinBlocks b2735 b2740
  have b2742 : edgeBlock 10 47 3 32 := by decide +kernel
  have b2743 : edgeBlock 10 47 3 40 := by decide +kernel
  have b2744 : edgeBlock 10 47 4 32 := joinBlocks b2742 b2743
  have b2745 : edgeBlock 10 47 4 48 := by decide +kernel
  have b2746 : edgeBlock 10 47 5 32 := joinBlocks b2744 b2745
  have b2747 : edgeBlock 10 47 6 0 := joinBlocks b2741 b2746
  have b2748 : edgeBlock 10 47 5 64 := by decide +kernel
  have b2749 : edgeBlock 10 47 5 96 := by decide +kernel
  have b2750 : edgeBlock 10 47 6 64 := joinBlocks b2748 b2749
  have b2751 : edgeBlock 10 47 7 0 := joinBlocks b2747 b2750
  exact b2751

set_option maxHeartbeats 0 in
private theorem grp86 : seedBlock 4 0 ∧ seedBlock 0 16 ∧ edgeBlock 10 53 4 0 ∧ edgeBlock 10 53 3 16 := by
  have b2752 : edgeBlock 10 47 7 128 := by decide +kernel
  have b2753 : edgeBlock 10 47 8 0 := joinBlocks grp85 b2752
  have b2754 : edgeBlock 10 47 8 256 := by decide +kernel
  have b2755 : edgeBlock 10 47 9 0 := joinBlocks b2753 b2754
  have b2756 : edgeBlock 10 47 9 512 := by decide +kernel
  have b2757 : edgeBlock 10 47 10 0 := joinBlocks b2755 b2756
  have b2758 : edgeBlock 10 47 10 1024 := by decide +kernel
  have b2759 : edgeBlock 10 47 11 0 := joinBlocks b2757 b2758
  have b2760 : passed 11 47 := fromEdges (by decide +kernel) b2759
  have b2761 : seedBlock 0 14 := seedFromChild b2760
  have b2762 : seedBlock 0 15 := by decide +kernel
  have b2763 : seedBlock 1 14 := joinBlocks b2761 b2762
  have b2764 : seedBlock 2 12 := joinBlocks grp83.1 b2763
  have b2765 : seedBlock 3 8 := joinBlocks grp80.1 b2764
  have b2766 : seedBlock 4 0 := joinBlocks grp60.1 b2765
  have b2767 : seedBlock 0 16 := by decide +kernel
  have b2768 : edgeBlock 10 53 2 0 := by decide +kernel
  have b2769 : edgeBlock 10 53 1 4 := by decide +kernel
  have b2770 : edgeBlock 9 647 7 0 := by decide +kernel
  have b2771 : edgeBlock 9 647 7 128 := by decide +kernel
  have b2772 : edgeBlock 9 647 8 0 := joinBlocks b2770 b2771
  have b2773 : edgeBlock 9 647 8 256 := by decide +kernel
  have b2774 : edgeBlock 9 647 9 0 := joinBlocks b2772 b2773
  have b2775 : passed 10 647 := fromEdges (by decide +kernel) b2774
  have b2776 : edgeBlock 10 53 0 6 := fromChild (p := 647) (by decide +kernel) b2775
  have b2777 : edgeBlock 10 53 0 7 := fromChild (p := 991) (by decide +kernel) grp19.2.2.1
  have b2778 : edgeBlock 10 53 1 6 := joinBlocks b2776 b2777
  have b2779 : edgeBlock 10 53 2 4 := joinBlocks b2769 b2778
  have b2780 : edgeBlock 10 53 3 0 := joinBlocks b2768 b2779
  have b2781 : edgeBlock 10 53 3 8 := by decide +kernel
  have b2782 : edgeBlock 10 53 4 0 := joinBlocks b2780 b2781
  have b2783 : edgeBlock 10 53 3 16 := by decide +kernel
  exact ⟨b2766, b2767, b2782, b2783⟩

set_option maxHeartbeats 0 in
private theorem grp87 : seedBlock 2 16 ∧ edgeBlock 9 457 8 0 ∧ edgeBlock 9 457 8 256 := by
  have b2784 : edgeBlock 10 53 2 24 := by decide +kernel
  have b2785 : edgeBlock 10 53 2 28 := by decide +kernel
  have b2786 : edgeBlock 10 53 3 24 := joinBlocks b2784 b2785
  have b2787 : edgeBlock 10 53 4 16 := joinBlocks grp86.2.2.2 b2786
  have b2788 : edgeBlock 10 53 5 0 := joinBlocks grp86.2.2.1 b2787
  have b2789 : edgeBlock 10 53 5 32 := by decide +kernel
  have b2790 : edgeBlock 10 53 6 0 := joinBlocks b2788 b2789
  have b2791 : edgeBlock 10 53 6 64 := by decide +kernel
  have b2792 : edgeBlock 10 53 7 0 := joinBlocks b2790 b2791
  have b2793 : edgeBlock 10 53 7 128 := by decide +kernel
  have b2794 : edgeBlock 10 53 8 0 := joinBlocks b2792 b2793
  have b2795 : edgeBlock 10 53 8 256 := by decide +kernel
  have b2796 : edgeBlock 10 53 9 0 := joinBlocks b2794 b2795
  have b2797 : edgeBlock 10 53 9 512 := by decide +kernel
  have b2798 : edgeBlock 10 53 10 0 := joinBlocks b2796 b2797
  have b2799 : edgeBlock 10 53 10 1024 := by decide +kernel
  have b2800 : edgeBlock 10 53 11 0 := joinBlocks b2798 b2799
  have b2801 : passed 11 53 := fromEdges (by decide +kernel) b2800
  have b2802 : seedBlock 0 17 := seedFromChild b2801
  have b2803 : seedBlock 1 16 := joinBlocks grp86.2.1 b2802
  have b2804 : seedBlock 1 18 := by decide +kernel
  have b2805 : seedBlock 2 16 := joinBlocks b2803 b2804
  have b2806 : edgeBlock 9 457 4 0 := by decide +kernel
  have b2807 : edgeBlock 9 457 4 16 := by decide +kernel
  have b2808 : edgeBlock 9 457 5 0 := joinBlocks b2806 b2807
  have b2809 : edgeBlock 9 457 5 32 := by decide +kernel
  have b2810 : edgeBlock 9 457 6 0 := joinBlocks b2808 b2809
  have b2811 : edgeBlock 9 457 6 64 := by decide +kernel
  have b2812 : edgeBlock 9 457 7 0 := joinBlocks b2810 b2811
  have b2813 : edgeBlock 9 457 7 128 := by decide +kernel
  have b2814 : edgeBlock 9 457 8 0 := joinBlocks b2812 b2813
  have b2815 : edgeBlock 9 457 8 256 := by decide +kernel
  exact ⟨b2805, b2814, b2815⟩

set_option maxHeartbeats 0 in
private theorem grp88 : edgeBlock 10 59 5 0 ∧ edgeBlock 10 59 5 32 := by
  have b2816 : edgeBlock 9 457 9 0 := joinBlocks grp87.2.1 grp87.2.2
  have b2817 : edgeBlock 9 457 9 512 := by decide +kernel
  have b2818 : edgeBlock 9 457 10 0 := joinBlocks b2816 b2817
  have b2819 : passed 10 457 := fromEdges (by decide +kernel) b2818
  have b2820 : edgeBlock 10 59 0 0 := fromChild (p := 457) (by decide +kernel) b2819
  have b2821 : edgeBlock 10 59 0 1 := by decide +kernel
  have b2822 : edgeBlock 10 59 1 0 := joinBlocks b2820 b2821
  have b2823 : edgeBlock 10 59 1 2 := by decide +kernel
  have b2824 : edgeBlock 10 59 2 0 := joinBlocks b2822 b2823
  have b2825 : edgeBlock 9 1021 6 0 := by decide +kernel
  have b2826 : edgeBlock 9 1021 6 64 := by decide +kernel
  have b2827 : edgeBlock 9 1021 7 0 := joinBlocks b2825 b2826
  have b2828 : edgeBlock 9 1021 7 128 := by decide +kernel
  have b2829 : edgeBlock 9 1021 8 0 := joinBlocks b2827 b2828
  have b2830 : passed 10 1021 := fromEdges (by decide +kernel) b2829
  have b2831 : edgeBlock 10 59 0 4 := fromChild (p := 1021) (by decide +kernel) b2830
  have b2832 : edgeBlock 10 59 0 5 := by decide +kernel
  have b2833 : edgeBlock 10 59 1 4 := joinBlocks b2831 b2832
  have b2834 : edgeBlock 10 59 1 6 := by decide +kernel
  have b2835 : edgeBlock 10 59 2 4 := joinBlocks b2833 b2834
  have b2836 : edgeBlock 10 59 3 0 := joinBlocks b2824 b2835
  have b2837 : edgeBlock 10 59 2 8 := by decide +kernel
  have b2838 : edgeBlock 10 59 2 12 := by decide +kernel
  have b2839 : edgeBlock 10 59 3 8 := joinBlocks b2837 b2838
  have b2840 : edgeBlock 10 59 4 0 := joinBlocks b2836 b2839
  have b2841 : edgeBlock 10 59 3 16 := by decide +kernel
  have b2842 : edgeBlock 10 59 2 24 := by decide +kernel
  have b2843 : edgeBlock 10 59 2 28 := by decide +kernel
  have b2844 : edgeBlock 10 59 3 24 := joinBlocks b2842 b2843
  have b2845 : edgeBlock 10 59 4 16 := joinBlocks b2841 b2844
  have b2846 : edgeBlock 10 59 5 0 := joinBlocks b2840 b2845
  have b2847 : edgeBlock 10 59 5 32 := by decide +kernel
  exact ⟨b2846, b2847⟩

set_option maxHeartbeats 0 in
private theorem grp89 : seedBlock 0 20 ∧ edgeBlock 10 61 0 0 := by
  have b2848 : edgeBlock 10 59 6 0 := joinBlocks grp88.1 grp88.2
  have b2849 : edgeBlock 10 59 6 64 := by decide +kernel
  have b2850 : edgeBlock 10 59 7 0 := joinBlocks b2848 b2849
  have b2851 : edgeBlock 10 59 7 128 := by decide +kernel
  have b2852 : edgeBlock 10 59 8 0 := joinBlocks b2850 b2851
  have b2853 : edgeBlock 10 59 8 256 := by decide +kernel
  have b2854 : edgeBlock 10 59 9 0 := joinBlocks b2852 b2853
  have b2855 : edgeBlock 10 59 9 512 := by decide +kernel
  have b2856 : edgeBlock 10 59 10 0 := joinBlocks b2854 b2855
  have b2857 : edgeBlock 10 59 10 1024 := by decide +kernel
  have b2858 : edgeBlock 10 59 11 0 := joinBlocks b2856 b2857
  have b2859 : passed 11 59 := fromEdges (by decide +kernel) b2858
  have b2860 : seedBlock 0 20 := seedFromChild b2859
  have b2861 : edgeBlock 9 281 2 0 := by decide +kernel
  have b2862 : edgeBlock 9 281 2 4 := by decide +kernel
  have b2863 : edgeBlock 9 281 3 0 := joinBlocks b2861 b2862
  have b2864 : edgeBlock 9 281 3 8 := by decide +kernel
  have b2865 : edgeBlock 9 281 4 0 := joinBlocks b2863 b2864
  have b2866 : edgeBlock 9 281 4 16 := by decide +kernel
  have b2867 : edgeBlock 9 281 5 0 := joinBlocks b2865 b2866
  have b2868 : edgeBlock 9 281 5 32 := by decide +kernel
  have b2869 : edgeBlock 9 281 6 0 := joinBlocks b2867 b2868
  have b2870 : edgeBlock 9 281 6 64 := by decide +kernel
  have b2871 : edgeBlock 9 281 7 0 := joinBlocks b2869 b2870
  have b2872 : edgeBlock 9 281 7 128 := by decide +kernel
  have b2873 : edgeBlock 9 281 8 0 := joinBlocks b2871 b2872
  have b2874 : edgeBlock 9 281 8 256 := by decide +kernel
  have b2875 : edgeBlock 9 281 9 0 := joinBlocks b2873 b2874
  have b2876 : edgeBlock 9 281 9 512 := by decide +kernel
  have b2877 : edgeBlock 9 281 10 0 := joinBlocks b2875 b2876
  have b2878 : passed 10 281 := fromEdges (by decide +kernel) b2877
  have b2879 : edgeBlock 10 61 0 0 := fromChild (p := 281) (by decide +kernel) b2878
  exact ⟨b2860, b2879⟩

set_option maxHeartbeats 0 in
private theorem grp90 : edgeBlock 10 61 2 0 ∧ edgeBlock 10 61 1 4 ∧ edgeBlock 9 1409 2 0 := by
  have b2880 : edgeBlock 10 61 0 1 := by decide +kernel
  have b2881 : edgeBlock 10 61 1 0 := joinBlocks grp89.2 b2880
  have b2882 : edgeBlock 10 61 0 2 := by decide +kernel
  have b2883 : edgeBlock 8 5081 7 0 := by decide +kernel
  have b2884 : edgeBlock 8 5081 7 128 := by decide +kernel
  have b2885 : edgeBlock 8 5081 8 0 := joinBlocks b2883 b2884
  have b2886 : passed 9 5081 := fromEdges (by decide +kernel) b2885
  have b2887 : edgeBlock 9 997 0 0 := fromChild (p := 5081) (by decide +kernel) b2886
  have b2888 : edgeBlock 9 997 0 1 := by decide +kernel
  have b2889 : edgeBlock 9 997 1 0 := joinBlocks b2887 b2888
  have b2890 : edgeBlock 9 997 1 2 := by decide +kernel
  have b2891 : edgeBlock 9 997 2 0 := joinBlocks b2889 b2890
  have b2892 : edgeBlock 9 997 2 4 := by decide +kernel
  have b2893 : edgeBlock 9 997 3 0 := joinBlocks b2891 b2892
  have b2894 : edgeBlock 9 997 3 8 := by decide +kernel
  have b2895 : edgeBlock 9 997 4 0 := joinBlocks b2893 b2894
  have b2896 : edgeBlock 9 997 4 16 := by decide +kernel
  have b2897 : edgeBlock 9 997 5 0 := joinBlocks b2895 b2896
  have b2898 : edgeBlock 9 997 5 32 := by decide +kernel
  have b2899 : edgeBlock 9 997 6 0 := joinBlocks b2897 b2898
  have b2900 : edgeBlock 9 997 6 64 := by decide +kernel
  have b2901 : edgeBlock 9 997 7 0 := joinBlocks b2899 b2900
  have b2902 : edgeBlock 9 997 7 128 := by decide +kernel
  have b2903 : edgeBlock 9 997 8 0 := joinBlocks b2901 b2902
  have b2904 : edgeBlock 9 997 8 256 := by decide +kernel
  have b2905 : edgeBlock 9 997 9 0 := joinBlocks b2903 b2904
  have b2906 : passed 10 997 := fromEdges (by decide +kernel) b2905
  have b2907 : edgeBlock 10 61 0 3 := fromChild (p := 997) (by decide +kernel) b2906
  have b2908 : edgeBlock 10 61 1 2 := joinBlocks b2882 b2907
  have b2909 : edgeBlock 10 61 2 0 := joinBlocks b2881 b2908
  have b2910 : edgeBlock 10 61 1 4 := by decide +kernel
  have b2911 : edgeBlock 9 1409 2 0 := by decide +kernel
  exact ⟨b2909, b2910, b2911⟩

set_option maxHeartbeats 0 in
private theorem grp91 : edgeBlock 10 61 7 0 := by
  have b2912 : edgeBlock 9 1409 2 4 := by decide +kernel
  have b2913 : edgeBlock 9 1409 3 0 := joinBlocks grp90.2.2 b2912
  have b2914 : edgeBlock 9 1409 3 8 := by decide +kernel
  have b2915 : edgeBlock 9 1409 4 0 := joinBlocks b2913 b2914
  have b2916 : edgeBlock 9 1409 4 16 := by decide +kernel
  have b2917 : edgeBlock 9 1409 5 0 := joinBlocks b2915 b2916
  have b2918 : edgeBlock 9 1409 5 32 := by decide +kernel
  have b2919 : edgeBlock 9 1409 6 0 := joinBlocks b2917 b2918
  have b2920 : edgeBlock 9 1409 6 64 := by decide +kernel
  have b2921 : edgeBlock 9 1409 7 0 := joinBlocks b2919 b2920
  have b2922 : edgeBlock 9 1409 7 128 := by decide +kernel
  have b2923 : edgeBlock 9 1409 8 0 := joinBlocks b2921 b2922
  have b2924 : passed 10 1409 := fromEdges (by decide +kernel) b2923
  have b2925 : edgeBlock 10 61 0 6 := fromChild (p := 1409) (by decide +kernel) b2924
  have b2926 : edgeBlock 10 61 0 7 := by decide +kernel
  have b2927 : edgeBlock 10 61 1 6 := joinBlocks b2925 b2926
  have b2928 : edgeBlock 10 61 2 4 := joinBlocks grp90.2.1 b2927
  have b2929 : edgeBlock 10 61 3 0 := joinBlocks grp90.1 b2928
  have b2930 : edgeBlock 10 61 3 8 := by decide +kernel
  have b2931 : edgeBlock 10 61 4 0 := joinBlocks b2929 b2930
  have b2932 : edgeBlock 10 61 3 16 := by decide +kernel
  have b2933 : edgeBlock 10 61 3 24 := by decide +kernel
  have b2934 : edgeBlock 10 61 4 16 := joinBlocks b2932 b2933
  have b2935 : edgeBlock 10 61 5 0 := joinBlocks b2931 b2934
  have b2936 : edgeBlock 10 61 4 32 := by decide +kernel
  have b2937 : edgeBlock 10 61 3 48 := by decide +kernel
  have b2938 : edgeBlock 10 61 3 56 := by decide +kernel
  have b2939 : edgeBlock 10 61 4 48 := joinBlocks b2937 b2938
  have b2940 : edgeBlock 10 61 5 32 := joinBlocks b2936 b2939
  have b2941 : edgeBlock 10 61 6 0 := joinBlocks b2935 b2940
  have b2942 : edgeBlock 10 61 6 64 := by decide +kernel
  have b2943 : edgeBlock 10 61 7 0 := joinBlocks b2941 b2942
  exact b2943

set_option maxHeartbeats 0 in
private theorem grp92 : seedBlock 3 16 ∧ edgeBlock 10 67 3 0 ∧ edgeBlock 10 67 2 8 := by
  have b2944 : edgeBlock 10 61 7 128 := by decide +kernel
  have b2945 : edgeBlock 10 61 8 0 := joinBlocks grp91 b2944
  have b2946 : edgeBlock 10 61 8 256 := by decide +kernel
  have b2947 : edgeBlock 10 61 9 0 := joinBlocks b2945 b2946
  have b2948 : edgeBlock 10 61 9 512 := by decide +kernel
  have b2949 : edgeBlock 10 61 10 0 := joinBlocks b2947 b2948
  have b2950 : edgeBlock 10 61 10 1024 := by decide +kernel
  have b2951 : edgeBlock 10 61 11 0 := joinBlocks b2949 b2950
  have b2952 : passed 11 61 := fromEdges (by decide +kernel) b2951
  have b2953 : seedBlock 0 21 := seedFromChild b2952
  have b2954 : seedBlock 1 20 := joinBlocks grp89.1 b2953
  have b2955 : seedBlock 1 22 := by decide +kernel
  have b2956 : seedBlock 2 20 := joinBlocks b2954 b2955
  have b2957 : seedBlock 3 16 := joinBlocks grp87.1 b2956
  have b2958 : edgeBlock 10 67 1 0 := by decide +kernel
  have b2959 : edgeBlock 10 67 0 2 := by decide +kernel
  have b2960 : edgeBlock 9 541 5 0 := by decide +kernel
  have b2961 : edgeBlock 9 541 5 32 := by decide +kernel
  have b2962 : edgeBlock 9 541 6 0 := joinBlocks b2960 b2961
  have b2963 : edgeBlock 9 541 6 64 := by decide +kernel
  have b2964 : edgeBlock 9 541 7 0 := joinBlocks b2962 b2963
  have b2965 : edgeBlock 9 541 7 128 := by decide +kernel
  have b2966 : edgeBlock 9 541 8 0 := joinBlocks b2964 b2965
  have b2967 : edgeBlock 9 541 8 256 := by decide +kernel
  have b2968 : edgeBlock 9 541 9 0 := joinBlocks b2966 b2967
  have b2969 : passed 10 541 := fromEdges (by decide +kernel) b2968
  have b2970 : edgeBlock 10 67 0 3 := fromChild (p := 541) (by decide +kernel) b2969
  have b2971 : edgeBlock 10 67 1 2 := joinBlocks b2959 b2970
  have b2972 : edgeBlock 10 67 2 0 := joinBlocks b2958 b2971
  have b2973 : edgeBlock 10 67 2 4 := by decide +kernel
  have b2974 : edgeBlock 10 67 3 0 := joinBlocks b2972 b2973
  have b2975 : edgeBlock 10 67 2 8 := by decide +kernel
  exact ⟨b2957, b2974, b2975⟩

set_option maxHeartbeats 0 in
private theorem grp93 : seedBlock 1 24 ∧ edgeBlock 9 397 6 0 := by
  have b2976 : edgeBlock 10 67 2 12 := by decide +kernel
  have b2977 : edgeBlock 10 67 3 8 := joinBlocks grp92.2.2 b2976
  have b2978 : edgeBlock 10 67 4 0 := joinBlocks grp92.2.1 b2977
  have b2979 : edgeBlock 10 67 3 16 := by decide +kernel
  have b2980 : edgeBlock 10 67 1 24 := by decide +kernel
  have b2981 : edgeBlock 10 67 1 26 := by decide +kernel
  have b2982 : edgeBlock 10 67 2 24 := joinBlocks b2980 b2981
  have b2983 : edgeBlock 10 67 2 28 := by decide +kernel
  have b2984 : edgeBlock 10 67 3 24 := joinBlocks b2982 b2983
  have b2985 : edgeBlock 10 67 4 16 := joinBlocks b2979 b2984
  have b2986 : edgeBlock 10 67 5 0 := joinBlocks b2978 b2985
  have b2987 : edgeBlock 10 67 5 32 := by decide +kernel
  have b2988 : edgeBlock 10 67 6 0 := joinBlocks b2986 b2987
  have b2989 : edgeBlock 10 67 6 64 := by decide +kernel
  have b2990 : edgeBlock 10 67 7 0 := joinBlocks b2988 b2989
  have b2991 : edgeBlock 10 67 7 128 := by decide +kernel
  have b2992 : edgeBlock 10 67 8 0 := joinBlocks b2990 b2991
  have b2993 : edgeBlock 10 67 8 256 := by decide +kernel
  have b2994 : edgeBlock 10 67 9 0 := joinBlocks b2992 b2993
  have b2995 : edgeBlock 10 67 9 512 := by decide +kernel
  have b2996 : edgeBlock 10 67 10 0 := joinBlocks b2994 b2995
  have b2997 : passed 11 67 := fromEdges (by decide +kernel) b2996
  have b2998 : seedBlock 0 24 := seedFromChild b2997
  have b2999 : seedBlock 0 25 := by decide +kernel
  have b3000 : seedBlock 1 24 := joinBlocks b2998 b2999
  have b3001 : edgeBlock 9 397 3 0 := by decide +kernel
  have b3002 : edgeBlock 9 397 3 8 := by decide +kernel
  have b3003 : edgeBlock 9 397 4 0 := joinBlocks b3001 b3002
  have b3004 : edgeBlock 9 397 4 16 := by decide +kernel
  have b3005 : edgeBlock 9 397 5 0 := joinBlocks b3003 b3004
  have b3006 : edgeBlock 9 397 5 32 := by decide +kernel
  have b3007 : edgeBlock 9 397 6 0 := joinBlocks b3005 b3006
  exact ⟨b3000, b3007⟩

set_option maxHeartbeats 0 in
private theorem grp94 : seedBlock 0 26 := by
  have b3008 : edgeBlock 9 397 6 64 := by decide +kernel
  have b3009 : edgeBlock 9 397 7 0 := joinBlocks grp93.2 b3008
  have b3010 : edgeBlock 9 397 7 128 := by decide +kernel
  have b3011 : edgeBlock 9 397 8 0 := joinBlocks b3009 b3010
  have b3012 : edgeBlock 9 397 8 256 := by decide +kernel
  have b3013 : edgeBlock 9 397 9 0 := joinBlocks b3011 b3012
  have b3014 : edgeBlock 9 397 9 512 := by decide +kernel
  have b3015 : edgeBlock 9 397 10 0 := joinBlocks b3013 b3014
  have b3016 : passed 10 397 := fromEdges (by decide +kernel) b3015
  have b3017 : edgeBlock 10 71 0 0 := fromChild (p := 397) (by decide +kernel) b3016
  have b3018 : edgeBlock 10 71 0 1 := by decide +kernel
  have b3019 : edgeBlock 10 71 1 0 := joinBlocks b3017 b3018
  have b3020 : edgeBlock 10 71 1 2 := by decide +kernel
  have b3021 : edgeBlock 10 71 2 0 := joinBlocks b3019 b3020
  have b3022 : edgeBlock 10 71 2 4 := by decide +kernel
  have b3023 : edgeBlock 10 71 3 0 := joinBlocks b3021 b3022
  have b3024 : edgeBlock 10 71 3 8 := by decide +kernel
  have b3025 : edgeBlock 10 71 4 0 := joinBlocks b3023 b3024
  have b3026 : edgeBlock 10 71 4 16 := by decide +kernel
  have b3027 : edgeBlock 10 71 5 0 := joinBlocks b3025 b3026
  have b3028 : edgeBlock 10 71 5 32 := by decide +kernel
  have b3029 : edgeBlock 10 71 6 0 := joinBlocks b3027 b3028
  have b3030 : edgeBlock 10 71 6 64 := by decide +kernel
  have b3031 : edgeBlock 10 71 7 0 := joinBlocks b3029 b3030
  have b3032 : edgeBlock 10 71 7 128 := by decide +kernel
  have b3033 : edgeBlock 10 71 8 0 := joinBlocks b3031 b3032
  have b3034 : edgeBlock 10 71 8 256 := by decide +kernel
  have b3035 : edgeBlock 10 71 9 0 := joinBlocks b3033 b3034
  have b3036 : edgeBlock 10 71 9 512 := by decide +kernel
  have b3037 : edgeBlock 10 71 10 0 := joinBlocks b3035 b3036
  have b3038 : passed 11 71 := fromEdges (by decide +kernel) b3037
  have b3039 : seedBlock 0 26 := seedFromChild b3038
  exact b3039

set_option maxHeartbeats 0 in
private theorem grp95 : edgeBlock 10 73 7 0 ∧ edgeBlock 10 73 7 128 := by
  have b3040 : edgeBlock 10 73 1 0 := by decide +kernel
  have b3041 : edgeBlock 10 73 0 2 := by decide +kernel
  have b3042 : edgeBlock 9 787 4 0 := by decide +kernel
  have b3043 : edgeBlock 9 787 4 16 := by decide +kernel
  have b3044 : edgeBlock 9 787 5 0 := joinBlocks b3042 b3043
  have b3045 : edgeBlock 9 787 5 32 := by decide +kernel
  have b3046 : edgeBlock 9 787 6 0 := joinBlocks b3044 b3045
  have b3047 : edgeBlock 9 787 6 64 := by decide +kernel
  have b3048 : edgeBlock 9 787 7 0 := joinBlocks b3046 b3047
  have b3049 : edgeBlock 9 787 7 128 := by decide +kernel
  have b3050 : edgeBlock 9 787 8 0 := joinBlocks b3048 b3049
  have b3051 : edgeBlock 9 787 8 256 := by decide +kernel
  have b3052 : edgeBlock 9 787 9 0 := joinBlocks b3050 b3051
  have b3053 : passed 10 787 := fromEdges (by decide +kernel) b3052
  have b3054 : edgeBlock 10 73 0 3 := fromChild (p := 787) (by decide +kernel) b3053
  have b3055 : edgeBlock 10 73 1 2 := joinBlocks b3041 b3054
  have b3056 : edgeBlock 10 73 2 0 := joinBlocks b3040 b3055
  have b3057 : edgeBlock 10 73 2 4 := by decide +kernel
  have b3058 : edgeBlock 10 73 3 0 := joinBlocks b3056 b3057
  have b3059 : edgeBlock 10 73 1 8 := by decide +kernel
  have b3060 : edgeBlock 10 73 1 10 := by decide +kernel
  have b3061 : edgeBlock 10 73 2 8 := joinBlocks b3059 b3060
  have b3062 : edgeBlock 10 73 2 12 := by decide +kernel
  have b3063 : edgeBlock 10 73 3 8 := joinBlocks b3061 b3062
  have b3064 : edgeBlock 10 73 4 0 := joinBlocks b3058 b3063
  have b3065 : edgeBlock 10 73 4 16 := by decide +kernel
  have b3066 : edgeBlock 10 73 5 0 := joinBlocks b3064 b3065
  have b3067 : edgeBlock 10 73 5 32 := by decide +kernel
  have b3068 : edgeBlock 10 73 6 0 := joinBlocks b3066 b3067
  have b3069 : edgeBlock 10 73 6 64 := by decide +kernel
  have b3070 : edgeBlock 10 73 7 0 := joinBlocks b3068 b3069
  have b3071 : edgeBlock 10 73 7 128 := by decide +kernel
  exact ⟨b3070, b3071⟩

set_option maxHeartbeats 0 in
private theorem grp96 : seedBlock 2 24 ∧ seedBlock 1 28 ∧ edgeBlock 9 419 0 0 ∧ edgeBlock 8 2797 2 0 := by
  have b3072 : edgeBlock 10 73 8 0 := joinBlocks grp95.1 grp95.2
  have b3073 : edgeBlock 10 73 8 256 := by decide +kernel
  have b3074 : edgeBlock 10 73 9 0 := joinBlocks b3072 b3073
  have b3075 : edgeBlock 10 73 9 512 := by decide +kernel
  have b3076 : edgeBlock 10 73 10 0 := joinBlocks b3074 b3075
  have b3077 : passed 11 73 := fromEdges (by decide +kernel) b3076
  have b3078 : seedBlock 0 27 := seedFromChild b3077
  have b3079 : seedBlock 1 26 := joinBlocks grp94 b3078
  have b3080 : seedBlock 2 24 := joinBlocks grp93.1 b3079
  have b3081 : seedBlock 1 28 := by decide +kernel
  have b3082 : edgeBlock 9 419 0 0 := by decide +kernel
  have b3083 : edgeBlock 7 8539 2 0 := by decide +kernel
  have b3084 : edgeBlock 7 8539 2 4 := by decide +kernel
  have b3085 : edgeBlock 7 8539 3 0 := joinBlocks b3083 b3084
  have b3086 : edgeBlock 7 8539 3 8 := by decide +kernel
  have b3087 : edgeBlock 7 8539 4 0 := joinBlocks b3085 b3086
  have b3088 : edgeBlock 7 8539 4 16 := by decide +kernel
  have b3089 : edgeBlock 7 8539 5 0 := joinBlocks b3087 b3088
  have b3090 : edgeBlock 7 8539 5 32 := by decide +kernel
  have b3091 : edgeBlock 7 8539 6 0 := joinBlocks b3089 b3090
  have b3092 : edgeBlock 7 8539 6 64 := by decide +kernel
  have b3093 : edgeBlock 7 8539 7 0 := joinBlocks b3091 b3092
  have b3094 : edgeBlock 7 8539 7 128 := by decide +kernel
  have b3095 : edgeBlock 7 8539 8 0 := joinBlocks b3093 b3094
  have b3096 : edgeBlock 7 8539 8 256 := by decide +kernel
  have b3097 : edgeBlock 7 8539 9 0 := joinBlocks b3095 b3096
  have b3098 : passed 8 8539 := fromEdges (by decide +kernel) b3097
  have b3099 : edgeBlock 8 2797 0 0 := fromChild (p := 8539) (by decide +kernel) b3098
  have b3100 : edgeBlock 8 2797 0 1 := by decide +kernel
  have b3101 : edgeBlock 8 2797 1 0 := joinBlocks b3099 b3100
  have b3102 : edgeBlock 8 2797 1 2 := by decide +kernel
  have b3103 : edgeBlock 8 2797 2 0 := joinBlocks b3101 b3102
  exact ⟨b3080, b3081, b3082, b3103⟩

set_option maxHeartbeats 0 in
private theorem grp97 : edgeBlock 9 419 8 0 ∧ edgeBlock 9 419 8 256 := by
  have b3104 : edgeBlock 8 2797 2 4 := by decide +kernel
  have b3105 : edgeBlock 8 2797 3 0 := joinBlocks grp96.2.2.2 b3104
  have b3106 : edgeBlock 8 2797 3 8 := by decide +kernel
  have b3107 : edgeBlock 8 2797 4 0 := joinBlocks b3105 b3106
  have b3108 : edgeBlock 8 2797 4 16 := by decide +kernel
  have b3109 : edgeBlock 8 2797 5 0 := joinBlocks b3107 b3108
  have b3110 : edgeBlock 8 2797 5 32 := by decide +kernel
  have b3111 : edgeBlock 8 2797 6 0 := joinBlocks b3109 b3110
  have b3112 : edgeBlock 8 2797 6 64 := by decide +kernel
  have b3113 : edgeBlock 8 2797 7 0 := joinBlocks b3111 b3112
  have b3114 : edgeBlock 8 2797 7 128 := by decide +kernel
  have b3115 : edgeBlock 8 2797 8 0 := joinBlocks b3113 b3114
  have b3116 : edgeBlock 8 2797 8 256 := by decide +kernel
  have b3117 : edgeBlock 8 2797 9 0 := joinBlocks b3115 b3116
  have b3118 : passed 9 2797 := fromEdges (by decide +kernel) b3117
  have b3119 : edgeBlock 9 419 0 1 := fromChild (p := 2797) (by decide +kernel) b3118
  have b3120 : edgeBlock 9 419 1 0 := joinBlocks grp96.2.2.1 b3119
  have b3121 : edgeBlock 9 419 1 2 := by decide +kernel
  have b3122 : edgeBlock 9 419 2 0 := joinBlocks b3120 b3121
  have b3123 : edgeBlock 9 419 2 4 := by decide +kernel
  have b3124 : edgeBlock 9 419 3 0 := joinBlocks b3122 b3123
  have b3125 : edgeBlock 9 419 3 8 := by decide +kernel
  have b3126 : edgeBlock 9 419 4 0 := joinBlocks b3124 b3125
  have b3127 : edgeBlock 9 419 4 16 := by decide +kernel
  have b3128 : edgeBlock 9 419 5 0 := joinBlocks b3126 b3127
  have b3129 : edgeBlock 9 419 5 32 := by decide +kernel
  have b3130 : edgeBlock 9 419 6 0 := joinBlocks b3128 b3129
  have b3131 : edgeBlock 9 419 6 64 := by decide +kernel
  have b3132 : edgeBlock 9 419 7 0 := joinBlocks b3130 b3131
  have b3133 : edgeBlock 9 419 7 128 := by decide +kernel
  have b3134 : edgeBlock 9 419 8 0 := joinBlocks b3132 b3133
  have b3135 : edgeBlock 9 419 8 256 := by decide +kernel
  exact ⟨b3134, b3135⟩

set_option maxHeartbeats 0 in
private theorem grp98 : edgeBlock 10 79 4 0 ∧ edgeBlock 10 79 4 16 := by
  have b3136 : edgeBlock 9 419 9 0 := joinBlocks grp97.1 grp97.2
  have b3137 : edgeBlock 9 419 9 512 := by decide +kernel
  have b3138 : edgeBlock 9 419 10 0 := joinBlocks b3136 b3137
  have b3139 : passed 10 419 := fromEdges (by decide +kernel) b3138
  have b3140 : edgeBlock 10 79 0 0 := fromChild (p := 419) (by decide +kernel) b3139
  have b3141 : edgeBlock 9 593 4 0 := by decide +kernel
  have b3142 : edgeBlock 9 593 4 16 := by decide +kernel
  have b3143 : edgeBlock 9 593 5 0 := joinBlocks b3141 b3142
  have b3144 : edgeBlock 9 593 5 32 := by decide +kernel
  have b3145 : edgeBlock 9 593 6 0 := joinBlocks b3143 b3144
  have b3146 : edgeBlock 9 593 6 64 := by decide +kernel
  have b3147 : edgeBlock 9 593 7 0 := joinBlocks b3145 b3146
  have b3148 : edgeBlock 9 593 7 128 := by decide +kernel
  have b3149 : edgeBlock 9 593 8 0 := joinBlocks b3147 b3148
  have b3150 : edgeBlock 9 593 8 256 := by decide +kernel
  have b3151 : edgeBlock 9 593 9 0 := joinBlocks b3149 b3150
  have b3152 : passed 10 593 := fromEdges (by decide +kernel) b3151
  have b3153 : edgeBlock 10 79 0 1 := fromChild (p := 593) (by decide +kernel) b3152
  have b3154 : edgeBlock 10 79 1 0 := joinBlocks b3140 b3153
  have b3155 : edgeBlock 10 79 1 2 := by decide +kernel
  have b3156 : edgeBlock 10 79 2 0 := joinBlocks b3154 b3155
  have b3157 : edgeBlock 10 79 2 4 := by decide +kernel
  have b3158 : edgeBlock 10 79 3 0 := joinBlocks b3156 b3157
  have b3159 : edgeBlock 10 79 0 8 := by decide +kernel
  have b3160 : edgeBlock 10 79 0 9 := fromChild (p := 1223) (by decide +kernel) grp44.2.1
  have b3161 : edgeBlock 10 79 1 8 := joinBlocks b3159 b3160
  have b3162 : edgeBlock 10 79 1 10 := by decide +kernel
  have b3163 : edgeBlock 10 79 2 8 := joinBlocks b3161 b3162
  have b3164 : edgeBlock 10 79 2 12 := by decide +kernel
  have b3165 : edgeBlock 10 79 3 8 := joinBlocks b3163 b3164
  have b3166 : edgeBlock 10 79 4 0 := joinBlocks b3158 b3165
  have b3167 : edgeBlock 10 79 4 16 := by decide +kernel
  exact ⟨b3166, b3167⟩

set_option maxHeartbeats 0 in
private theorem grp99 : seedBlock 5 0 ∧ edgeBlock 9 499 7 0 := by
  have b3168 : edgeBlock 10 79 5 0 := joinBlocks grp98.1 grp98.2
  have b3169 : edgeBlock 10 79 5 32 := by decide +kernel
  have b3170 : edgeBlock 10 79 6 0 := joinBlocks b3168 b3169
  have b3171 : edgeBlock 10 79 6 64 := by decide +kernel
  have b3172 : edgeBlock 10 79 7 0 := joinBlocks b3170 b3171
  have b3173 : edgeBlock 10 79 7 128 := by decide +kernel
  have b3174 : edgeBlock 10 79 8 0 := joinBlocks b3172 b3173
  have b3175 : edgeBlock 10 79 8 256 := by decide +kernel
  have b3176 : edgeBlock 10 79 9 0 := joinBlocks b3174 b3175
  have b3177 : edgeBlock 10 79 9 512 := by decide +kernel
  have b3178 : edgeBlock 10 79 10 0 := joinBlocks b3176 b3177
  have b3179 : passed 11 79 := fromEdges (by decide +kernel) b3178
  have b3180 : seedBlock 0 30 := seedFromChild b3179
  have b3181 : seedBlock 0 31 := by decide +kernel
  have b3182 : seedBlock 1 30 := joinBlocks b3180 b3181
  have b3183 : seedBlock 2 28 := joinBlocks grp96.2.1 b3182
  have b3184 : seedBlock 3 24 := joinBlocks grp96.1 b3183
  have b3185 : seedBlock 4 16 := joinBlocks grp92.1 b3184
  have b3186 : seedBlock 5 0 := joinBlocks grp86.1 b3185
  have b3187 : edgeBlock 9 499 2 0 := by decide +kernel
  have b3188 : edgeBlock 9 499 1 4 := by decide +kernel
  have b3189 : edgeBlock 9 499 1 6 := by decide +kernel
  have b3190 : edgeBlock 9 499 2 4 := joinBlocks b3188 b3189
  have b3191 : edgeBlock 9 499 3 0 := joinBlocks b3187 b3190
  have b3192 : edgeBlock 9 499 3 8 := by decide +kernel
  have b3193 : edgeBlock 9 499 4 0 := joinBlocks b3191 b3192
  have b3194 : edgeBlock 9 499 4 16 := by decide +kernel
  have b3195 : edgeBlock 9 499 5 0 := joinBlocks b3193 b3194
  have b3196 : edgeBlock 9 499 5 32 := by decide +kernel
  have b3197 : edgeBlock 9 499 6 0 := joinBlocks b3195 b3196
  have b3198 : edgeBlock 9 499 6 64 := by decide +kernel
  have b3199 : edgeBlock 9 499 7 0 := joinBlocks b3197 b3198
  exact ⟨b3186, b3199⟩

set_option maxHeartbeats 0 in
private theorem grp100 : edgeBlock 10 83 7 0 := by
  have b3200 : edgeBlock 9 499 7 128 := by decide +kernel
  have b3201 : edgeBlock 9 499 8 0 := joinBlocks grp99.2 b3200
  have b3202 : edgeBlock 9 499 8 256 := by decide +kernel
  have b3203 : edgeBlock 9 499 9 0 := joinBlocks b3201 b3202
  have b3204 : edgeBlock 9 499 9 512 := by decide +kernel
  have b3205 : edgeBlock 9 499 10 0 := joinBlocks b3203 b3204
  have b3206 : passed 10 499 := fromEdges (by decide +kernel) b3205
  have b3207 : edgeBlock 10 83 0 0 := fromChild (p := 499) (by decide +kernel) b3206
  have b3208 : edgeBlock 10 83 0 1 := by decide +kernel
  have b3209 : edgeBlock 10 83 1 0 := joinBlocks b3207 b3208
  have b3210 : edgeBlock 10 83 1 2 := by decide +kernel
  have b3211 : edgeBlock 10 83 2 0 := joinBlocks b3209 b3210
  have b3212 : edgeBlock 10 83 1 4 := by decide +kernel
  have b3213 : edgeBlock 10 83 0 6 := by decide +kernel
  have b3214 : edgeBlock 10 83 0 7 := fromChild (p := 1187) (by decide +kernel) grp20.2.1
  have b3215 : edgeBlock 10 83 1 6 := joinBlocks b3213 b3214
  have b3216 : edgeBlock 10 83 2 4 := joinBlocks b3212 b3215
  have b3217 : edgeBlock 10 83 3 0 := joinBlocks b3211 b3216
  have b3218 : edgeBlock 10 83 0 8 := by decide +kernel
  have b3219 : edgeBlock 10 83 0 9 := fromChild (p := 1399) (by decide +kernel) grp44.2.2.1
  have b3220 : edgeBlock 10 83 1 8 := joinBlocks b3218 b3219
  have b3221 : edgeBlock 10 83 1 10 := by decide +kernel
  have b3222 : edgeBlock 10 83 2 8 := joinBlocks b3220 b3221
  have b3223 : edgeBlock 10 83 2 12 := by decide +kernel
  have b3224 : edgeBlock 10 83 3 8 := joinBlocks b3222 b3223
  have b3225 : edgeBlock 10 83 4 0 := joinBlocks b3217 b3224
  have b3226 : edgeBlock 10 83 4 16 := by decide +kernel
  have b3227 : edgeBlock 10 83 5 0 := joinBlocks b3225 b3226
  have b3228 : edgeBlock 10 83 5 32 := by decide +kernel
  have b3229 : edgeBlock 10 83 6 0 := joinBlocks b3227 b3228
  have b3230 : edgeBlock 10 83 6 64 := by decide +kernel
  have b3231 : edgeBlock 10 83 7 0 := joinBlocks b3229 b3230
  exact b3231

set_option maxHeartbeats 0 in
private theorem grp101 : seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 8 1847 1 0 := by
  have b3232 : edgeBlock 10 83 7 128 := by decide +kernel
  have b3233 : edgeBlock 10 83 8 0 := joinBlocks grp100 b3232
  have b3234 : edgeBlock 10 83 8 256 := by decide +kernel
  have b3235 : edgeBlock 10 83 9 0 := joinBlocks b3233 b3234
  have b3236 : edgeBlock 10 83 9 512 := by decide +kernel
  have b3237 : edgeBlock 10 83 10 0 := joinBlocks b3235 b3236
  have b3238 : passed 11 83 := fromEdges (by decide +kernel) b3237
  have b3239 : seedBlock 0 32 := seedFromChild b3238
  have b3240 : seedBlock 0 33 := by decide +kernel
  have b3241 : seedBlock 1 32 := joinBlocks b3239 b3240
  have b3242 : seedBlock 0 34 := by decide +kernel
  have b3243 : edgeBlock 7 12809 2 0 := by decide +kernel
  have b3244 : edgeBlock 7 12809 1 4 := by decide +kernel
  have b3245 : edgeBlock 7 12809 1 6 := by decide +kernel
  have b3246 : edgeBlock 7 12809 2 4 := joinBlocks b3244 b3245
  have b3247 : edgeBlock 7 12809 3 0 := joinBlocks b3243 b3246
  have b3248 : edgeBlock 7 12809 3 8 := by decide +kernel
  have b3249 : edgeBlock 7 12809 4 0 := joinBlocks b3247 b3248
  have b3250 : edgeBlock 7 12809 4 16 := by decide +kernel
  have b3251 : edgeBlock 7 12809 5 0 := joinBlocks b3249 b3250
  have b3252 : edgeBlock 7 12809 5 32 := by decide +kernel
  have b3253 : edgeBlock 7 12809 6 0 := joinBlocks b3251 b3252
  have b3254 : edgeBlock 7 12809 6 64 := by decide +kernel
  have b3255 : edgeBlock 7 12809 7 0 := joinBlocks b3253 b3254
  have b3256 : edgeBlock 7 12809 7 128 := by decide +kernel
  have b3257 : edgeBlock 7 12809 8 0 := joinBlocks b3255 b3256
  have b3258 : edgeBlock 7 12809 8 256 := by decide +kernel
  have b3259 : edgeBlock 7 12809 9 0 := joinBlocks b3257 b3258
  have b3260 : passed 8 12809 := fromEdges (by decide +kernel) b3259
  have b3261 : edgeBlock 8 1847 0 0 := fromChild (p := 12809) (by decide +kernel) b3260
  have b3262 : edgeBlock 8 1847 0 1 := by decide +kernel
  have b3263 : edgeBlock 8 1847 1 0 := joinBlocks b3261 b3262
  exact ⟨b3241, b3242, b3263⟩

set_option maxHeartbeats 0 in
private theorem grp102 : edgeBlock 9 379 2 0 ∧ edgeBlock 9 379 1 4 ∧ edgeBlock 9 379 0 6 ∧ edgeBlock 7 25253 0 0 ∧ edgeBlock 7 25253 0 1 := by
  have b3264 : edgeBlock 8 1847 1 2 := by decide +kernel
  have b3265 : edgeBlock 8 1847 2 0 := joinBlocks grp101.2.2 b3264
  have b3266 : edgeBlock 8 1847 2 4 := by decide +kernel
  have b3267 : edgeBlock 8 1847 3 0 := joinBlocks b3265 b3266
  have b3268 : edgeBlock 8 1847 3 8 := by decide +kernel
  have b3269 : edgeBlock 8 1847 4 0 := joinBlocks b3267 b3268
  have b3270 : edgeBlock 8 1847 4 16 := by decide +kernel
  have b3271 : edgeBlock 8 1847 5 0 := joinBlocks b3269 b3270
  have b3272 : edgeBlock 8 1847 5 32 := by decide +kernel
  have b3273 : edgeBlock 8 1847 6 0 := joinBlocks b3271 b3272
  have b3274 : edgeBlock 8 1847 6 64 := by decide +kernel
  have b3275 : edgeBlock 8 1847 7 0 := joinBlocks b3273 b3274
  have b3276 : edgeBlock 8 1847 7 128 := by decide +kernel
  have b3277 : edgeBlock 8 1847 8 0 := joinBlocks b3275 b3276
  have b3278 : edgeBlock 8 1847 8 256 := by decide +kernel
  have b3279 : edgeBlock 8 1847 9 0 := joinBlocks b3277 b3278
  have b3280 : edgeBlock 8 1847 9 512 := by decide +kernel
  have b3281 : edgeBlock 8 1847 10 0 := joinBlocks b3279 b3280
  have b3282 : passed 9 1847 := fromEdges (by decide +kernel) b3281
  have b3283 : edgeBlock 9 379 0 0 := fromChild (p := 1847) (by decide +kernel) b3282
  have b3284 : edgeBlock 9 379 0 1 := by decide +kernel
  have b3285 : edgeBlock 9 379 1 0 := joinBlocks b3283 b3284
  have b3286 : edgeBlock 9 379 1 2 := by decide +kernel
  have b3287 : edgeBlock 9 379 2 0 := joinBlocks b3285 b3286
  have b3288 : edgeBlock 9 379 1 4 := by decide +kernel
  have b3289 : edgeBlock 9 379 0 6 := by decide +kernel
  have b3290 : edgeBlock 6 80239 7 0 := by decide +kernel
  have b3291 : edgeBlock 6 80239 7 128 := by decide +kernel
  have b3292 : edgeBlock 6 80239 8 0 := joinBlocks b3290 b3291
  have b3293 : passed 7 80239 := fromEdges (by decide +kernel) b3292
  have b3294 : edgeBlock 7 25253 0 0 := fromChild (p := 80239) (by decide +kernel) b3293
  have b3295 : edgeBlock 7 25253 0 1 := by decide +kernel
  exact ⟨b3287, b3288, b3289, b3294, b3295⟩

set_option maxHeartbeats 0 in
private theorem grp103 : edgeBlock 8 4231 7 0 ∧ edgeBlock 8 4231 7 128 := by
  have b3296 : edgeBlock 7 25253 1 0 := joinBlocks grp102.2.2.2.1 grp102.2.2.2.2
  have b3297 : edgeBlock 7 25253 1 2 := by decide +kernel
  have b3298 : edgeBlock 7 25253 2 0 := joinBlocks b3296 b3297
  have b3299 : edgeBlock 7 25253 2 4 := by decide +kernel
  have b3300 : edgeBlock 7 25253 3 0 := joinBlocks b3298 b3299
  have b3301 : edgeBlock 7 25253 3 8 := by decide +kernel
  have b3302 : edgeBlock 7 25253 4 0 := joinBlocks b3300 b3301
  have b3303 : edgeBlock 7 25253 4 16 := by decide +kernel
  have b3304 : edgeBlock 7 25253 5 0 := joinBlocks b3302 b3303
  have b3305 : edgeBlock 7 25253 5 32 := by decide +kernel
  have b3306 : edgeBlock 7 25253 6 0 := joinBlocks b3304 b3305
  have b3307 : edgeBlock 7 25253 6 64 := by decide +kernel
  have b3308 : edgeBlock 7 25253 7 0 := joinBlocks b3306 b3307
  have b3309 : edgeBlock 7 25253 7 128 := by decide +kernel
  have b3310 : edgeBlock 7 25253 8 0 := joinBlocks b3308 b3309
  have b3311 : passed 8 25253 := fromEdges (by decide +kernel) b3310
  have b3312 : edgeBlock 8 4231 0 0 := fromChild (p := 25253) (by decide +kernel) b3311
  have b3313 : edgeBlock 8 4231 0 1 := by decide +kernel
  have b3314 : edgeBlock 8 4231 1 0 := joinBlocks b3312 b3313
  have b3315 : edgeBlock 8 4231 1 2 := by decide +kernel
  have b3316 : edgeBlock 8 4231 2 0 := joinBlocks b3314 b3315
  have b3317 : edgeBlock 8 4231 2 4 := by decide +kernel
  have b3318 : edgeBlock 8 4231 3 0 := joinBlocks b3316 b3317
  have b3319 : edgeBlock 8 4231 3 8 := by decide +kernel
  have b3320 : edgeBlock 8 4231 4 0 := joinBlocks b3318 b3319
  have b3321 : edgeBlock 8 4231 4 16 := by decide +kernel
  have b3322 : edgeBlock 8 4231 5 0 := joinBlocks b3320 b3321
  have b3323 : edgeBlock 8 4231 5 32 := by decide +kernel
  have b3324 : edgeBlock 8 4231 6 0 := joinBlocks b3322 b3323
  have b3325 : edgeBlock 8 4231 6 64 := by decide +kernel
  have b3326 : edgeBlock 8 4231 7 0 := joinBlocks b3324 b3325
  have b3327 : edgeBlock 8 4231 7 128 := by decide +kernel
  exact ⟨b3326, b3327⟩

set_option maxHeartbeats 0 in
private theorem grp104 : edgeBlock 10 89 2 0 ∧ passed 10 1289 := by
  have b3328 : edgeBlock 8 4231 8 0 := joinBlocks grp103.1 grp103.2
  have b3329 : passed 9 4231 := fromEdges (by decide +kernel) b3328
  have b3330 : edgeBlock 9 379 0 7 := fromChild (p := 4231) (by decide +kernel) b3329
  have b3331 : edgeBlock 9 379 1 6 := joinBlocks grp102.2.2.1 b3330
  have b3332 : edgeBlock 9 379 2 4 := joinBlocks grp102.2.1 b3331
  have b3333 : edgeBlock 9 379 3 0 := joinBlocks grp102.1 b3332
  have b3334 : edgeBlock 9 379 3 8 := by decide +kernel
  have b3335 : edgeBlock 9 379 4 0 := joinBlocks b3333 b3334
  have b3336 : edgeBlock 9 379 4 16 := by decide +kernel
  have b3337 : edgeBlock 9 379 5 0 := joinBlocks b3335 b3336
  have b3338 : edgeBlock 9 379 5 32 := by decide +kernel
  have b3339 : edgeBlock 9 379 6 0 := joinBlocks b3337 b3338
  have b3340 : edgeBlock 9 379 6 64 := by decide +kernel
  have b3341 : edgeBlock 9 379 7 0 := joinBlocks b3339 b3340
  have b3342 : edgeBlock 9 379 7 128 := by decide +kernel
  have b3343 : edgeBlock 9 379 8 0 := joinBlocks b3341 b3342
  have b3344 : edgeBlock 9 379 8 256 := by decide +kernel
  have b3345 : edgeBlock 9 379 9 0 := joinBlocks b3343 b3344
  have b3346 : edgeBlock 9 379 9 512 := by decide +kernel
  have b3347 : edgeBlock 9 379 10 0 := joinBlocks b3345 b3346
  have b3348 : passed 10 379 := fromEdges (by decide +kernel) b3347
  have b3349 : edgeBlock 10 89 0 0 := fromChild (p := 379) (by decide +kernel) b3348
  have b3350 : edgeBlock 10 89 0 1 := by decide +kernel
  have b3351 : edgeBlock 10 89 1 0 := joinBlocks b3349 b3350
  have b3352 : edgeBlock 10 89 1 2 := by decide +kernel
  have b3353 : edgeBlock 10 89 2 0 := joinBlocks b3351 b3352
  have b3354 : edgeBlock 9 1289 6 0 := by decide +kernel
  have b3355 : edgeBlock 9 1289 6 64 := by decide +kernel
  have b3356 : edgeBlock 9 1289 7 0 := joinBlocks b3354 b3355
  have b3357 : edgeBlock 9 1289 7 128 := by decide +kernel
  have b3358 : edgeBlock 9 1289 8 0 := joinBlocks b3356 b3357
  have b3359 : passed 10 1289 := fromEdges (by decide +kernel) b3358
  exact ⟨b3353, b3359⟩

set_option maxHeartbeats 0 in
private theorem grp105 : seedBlock 2 32 ∧ seedBlock 1 36 ∧ seedBlock 0 38 ∧ edgeBlock 10 97 5 0 ∧ edgeBlock 10 97 5 32 := by
  have b3360 : edgeBlock 10 89 0 4 := fromChild (p := 1289) (by decide +kernel) grp104.2
  have b3361 : edgeBlock 10 89 0 5 := by decide +kernel
  have b3362 : edgeBlock 10 89 1 4 := joinBlocks b3360 b3361
  have b3363 : edgeBlock 10 89 1 6 := by decide +kernel
  have b3364 : edgeBlock 10 89 2 4 := joinBlocks b3362 b3363
  have b3365 : edgeBlock 10 89 3 0 := joinBlocks grp104.1 b3364
  have b3366 : edgeBlock 10 89 3 8 := by decide +kernel
  have b3367 : edgeBlock 10 89 4 0 := joinBlocks b3365 b3366
  have b3368 : edgeBlock 10 89 4 16 := by decide +kernel
  have b3369 : edgeBlock 10 89 5 0 := joinBlocks b3367 b3368
  have b3370 : edgeBlock 10 89 5 32 := by decide +kernel
  have b3371 : edgeBlock 10 89 6 0 := joinBlocks b3369 b3370
  have b3372 : edgeBlock 10 89 6 64 := by decide +kernel
  have b3373 : edgeBlock 10 89 7 0 := joinBlocks b3371 b3372
  have b3374 : edgeBlock 10 89 7 128 := by decide +kernel
  have b3375 : edgeBlock 10 89 8 0 := joinBlocks b3373 b3374
  have b3376 : edgeBlock 10 89 8 256 := by decide +kernel
  have b3377 : edgeBlock 10 89 9 0 := joinBlocks b3375 b3376
  have b3378 : edgeBlock 10 89 9 512 := by decide +kernel
  have b3379 : edgeBlock 10 89 10 0 := joinBlocks b3377 b3378
  have b3380 : passed 11 89 := fromEdges (by decide +kernel) b3379
  have b3381 : seedBlock 0 35 := seedFromChild b3380
  have b3382 : seedBlock 1 34 := joinBlocks grp101.2.1 b3381
  have b3383 : seedBlock 2 32 := joinBlocks grp101.1 b3382
  have b3384 : seedBlock 1 36 := by decide +kernel
  have b3385 : seedBlock 0 38 := by decide +kernel
  have b3386 : edgeBlock 10 97 3 0 := by decide +kernel
  have b3387 : edgeBlock 10 97 3 8 := by decide +kernel
  have b3388 : edgeBlock 10 97 4 0 := joinBlocks b3386 b3387
  have b3389 : edgeBlock 10 97 4 16 := by decide +kernel
  have b3390 : edgeBlock 10 97 5 0 := joinBlocks b3388 b3389
  have b3391 : edgeBlock 10 97 5 32 := by decide +kernel
  exact ⟨b3383, b3384, b3385, b3390, b3391⟩

set_option maxHeartbeats 0 in
private theorem grp106 : seedBlock 3 32 ∧ seedBlock 0 40 ∧ edgeBlock 10 101 9 0 := by
  have b3392 : edgeBlock 10 97 6 0 := joinBlocks grp105.2.2.2.1 grp105.2.2.2.2
  have b3393 : edgeBlock 10 97 6 64 := by decide +kernel
  have b3394 : edgeBlock 10 97 7 0 := joinBlocks b3392 b3393
  have b3395 : edgeBlock 10 97 7 128 := by decide +kernel
  have b3396 : edgeBlock 10 97 8 0 := joinBlocks b3394 b3395
  have b3397 : edgeBlock 10 97 8 256 := by decide +kernel
  have b3398 : edgeBlock 10 97 9 0 := joinBlocks b3396 b3397
  have b3399 : edgeBlock 10 97 9 512 := by decide +kernel
  have b3400 : edgeBlock 10 97 10 0 := joinBlocks b3398 b3399
  have b3401 : passed 11 97 := fromEdges (by decide +kernel) b3400
  have b3402 : seedBlock 0 39 := seedFromChild b3401
  have b3403 : seedBlock 1 38 := joinBlocks grp105.2.2.1 b3402
  have b3404 : seedBlock 2 36 := joinBlocks grp105.2.1 b3403
  have b3405 : seedBlock 3 32 := joinBlocks grp105.1 b3404
  have b3406 : seedBlock 0 40 := by decide +kernel
  have b3407 : edgeBlock 10 101 2 0 := by decide +kernel
  have b3408 : edgeBlock 10 101 1 4 := by decide +kernel
  have b3409 : edgeBlock 10 101 1 6 := by decide +kernel
  have b3410 : edgeBlock 10 101 2 4 := joinBlocks b3408 b3409
  have b3411 : edgeBlock 10 101 3 0 := joinBlocks b3407 b3410
  have b3412 : edgeBlock 10 101 3 8 := by decide +kernel
  have b3413 : edgeBlock 10 101 4 0 := joinBlocks b3411 b3412
  have b3414 : edgeBlock 10 101 4 16 := by decide +kernel
  have b3415 : edgeBlock 10 101 5 0 := joinBlocks b3413 b3414
  have b3416 : edgeBlock 10 101 5 32 := by decide +kernel
  have b3417 : edgeBlock 10 101 6 0 := joinBlocks b3415 b3416
  have b3418 : edgeBlock 10 101 6 64 := by decide +kernel
  have b3419 : edgeBlock 10 101 7 0 := joinBlocks b3417 b3418
  have b3420 : edgeBlock 10 101 7 128 := by decide +kernel
  have b3421 : edgeBlock 10 101 8 0 := joinBlocks b3419 b3420
  have b3422 : edgeBlock 10 101 8 256 := by decide +kernel
  have b3423 : edgeBlock 10 101 9 0 := joinBlocks b3421 b3422
  exact ⟨b3405, b3406, b3423⟩

set_option maxHeartbeats 0 in
private theorem grp107 : seedBlock 1 40 ∧ edgeBlock 10 103 0 0 ∧ edgeBlock 9 557 2 0 ∧ edgeBlock 9 557 2 4 := by
  have b3424 : edgeBlock 10 101 9 512 := by decide +kernel
  have b3425 : edgeBlock 10 101 10 0 := joinBlocks grp106.2.2 b3424
  have b3426 : passed 11 101 := fromEdges (by decide +kernel) b3425
  have b3427 : seedBlock 0 41 := seedFromChild b3426
  have b3428 : seedBlock 1 40 := joinBlocks grp106.2.1 b3427
  have b3429 : edgeBlock 9 769 7 0 := by decide +kernel
  have b3430 : edgeBlock 9 769 7 128 := by decide +kernel
  have b3431 : edgeBlock 9 769 8 0 := joinBlocks b3429 b3430
  have b3432 : edgeBlock 9 769 8 256 := by decide +kernel
  have b3433 : edgeBlock 9 769 9 0 := joinBlocks b3431 b3432
  have b3434 : passed 10 769 := fromEdges (by decide +kernel) b3433
  have b3435 : edgeBlock 10 103 0 0 := fromChild (p := 769) (by decide +kernel) b3434
  have b3436 : edgeBlock 9 557 1 0 := by decide +kernel
  have b3437 : edgeBlock 9 557 0 2 := by decide +kernel
  have b3438 : edgeBlock 8 7933 3 0 := by decide +kernel
  have b3439 : edgeBlock 8 7933 3 8 := by decide +kernel
  have b3440 : edgeBlock 8 7933 4 0 := joinBlocks b3438 b3439
  have b3441 : edgeBlock 8 7933 4 16 := by decide +kernel
  have b3442 : edgeBlock 8 7933 5 0 := joinBlocks b3440 b3441
  have b3443 : edgeBlock 8 7933 5 32 := by decide +kernel
  have b3444 : edgeBlock 8 7933 6 0 := joinBlocks b3442 b3443
  have b3445 : edgeBlock 8 7933 6 64 := by decide +kernel
  have b3446 : edgeBlock 8 7933 7 0 := joinBlocks b3444 b3445
  have b3447 : edgeBlock 8 7933 7 128 := by decide +kernel
  have b3448 : edgeBlock 8 7933 8 0 := joinBlocks b3446 b3447
  have b3449 : passed 9 7933 := fromEdges (by decide +kernel) b3448
  have b3450 : edgeBlock 9 557 0 3 := fromChild (p := 7933) (by decide +kernel) b3449
  have b3451 : edgeBlock 9 557 1 2 := joinBlocks b3437 b3450
  have b3452 : edgeBlock 9 557 2 0 := joinBlocks b3436 b3451
  have b3453 : edgeBlock 9 557 1 4 := by decide +kernel
  have b3454 : edgeBlock 9 557 1 6 := by decide +kernel
  have b3455 : edgeBlock 9 557 2 4 := joinBlocks b3453 b3454
  exact ⟨b3428, b3435, b3452, b3455⟩

set_option maxHeartbeats 0 in
private theorem grp108 : edgeBlock 10 103 9 0 := by
  have b3456 : edgeBlock 9 557 3 0 := joinBlocks grp107.2.2.1 grp107.2.2.2
  have b3457 : edgeBlock 9 557 3 8 := by decide +kernel
  have b3458 : edgeBlock 9 557 4 0 := joinBlocks b3456 b3457
  have b3459 : edgeBlock 9 557 4 16 := by decide +kernel
  have b3460 : edgeBlock 9 557 5 0 := joinBlocks b3458 b3459
  have b3461 : edgeBlock 9 557 5 32 := by decide +kernel
  have b3462 : edgeBlock 9 557 6 0 := joinBlocks b3460 b3461
  have b3463 : edgeBlock 9 557 6 64 := by decide +kernel
  have b3464 : edgeBlock 9 557 7 0 := joinBlocks b3462 b3463
  have b3465 : edgeBlock 9 557 7 128 := by decide +kernel
  have b3466 : edgeBlock 9 557 8 0 := joinBlocks b3464 b3465
  have b3467 : edgeBlock 9 557 8 256 := by decide +kernel
  have b3468 : edgeBlock 9 557 9 0 := joinBlocks b3466 b3467
  have b3469 : passed 10 557 := fromEdges (by decide +kernel) b3468
  have b3470 : edgeBlock 10 103 0 1 := fromChild (p := 557) (by decide +kernel) b3469
  have b3471 : edgeBlock 10 103 1 0 := joinBlocks grp107.2.1 b3470
  have b3472 : edgeBlock 10 103 1 2 := by decide +kernel
  have b3473 : edgeBlock 10 103 2 0 := joinBlocks b3471 b3472
  have b3474 : edgeBlock 10 103 2 4 := by decide +kernel
  have b3475 : edgeBlock 10 103 3 0 := joinBlocks b3473 b3474
  have b3476 : edgeBlock 10 103 3 8 := by decide +kernel
  have b3477 : edgeBlock 10 103 4 0 := joinBlocks b3475 b3476
  have b3478 : edgeBlock 10 103 4 16 := by decide +kernel
  have b3479 : edgeBlock 10 103 5 0 := joinBlocks b3477 b3478
  have b3480 : edgeBlock 10 103 5 32 := by decide +kernel
  have b3481 : edgeBlock 10 103 6 0 := joinBlocks b3479 b3480
  have b3482 : edgeBlock 10 103 6 64 := by decide +kernel
  have b3483 : edgeBlock 10 103 7 0 := joinBlocks b3481 b3482
  have b3484 : edgeBlock 10 103 7 128 := by decide +kernel
  have b3485 : edgeBlock 10 103 8 0 := joinBlocks b3483 b3484
  have b3486 : edgeBlock 10 103 8 256 := by decide +kernel
  have b3487 : edgeBlock 10 103 9 0 := joinBlocks b3485 b3486
  exact b3487

set_option maxHeartbeats 0 in
private theorem grp109 : seedBlock 2 40 ∧ edgeBlock 10 107 4 0 := by
  have b3488 : edgeBlock 10 103 9 512 := by decide +kernel
  have b3489 : edgeBlock 10 103 10 0 := joinBlocks grp108 b3488
  have b3490 : passed 11 103 := fromEdges (by decide +kernel) b3489
  have b3491 : seedBlock 0 42 := seedFromChild b3490
  have b3492 : seedBlock 0 43 := by decide +kernel
  have b3493 : seedBlock 1 42 := joinBlocks b3491 b3492
  have b3494 : seedBlock 2 40 := joinBlocks grp107.1 b3493
  have b3495 : edgeBlock 10 107 0 0 := by decide +kernel
  have b3496 : edgeBlock 9 733 4 0 := by decide +kernel
  have b3497 : edgeBlock 9 733 4 16 := by decide +kernel
  have b3498 : edgeBlock 9 733 5 0 := joinBlocks b3496 b3497
  have b3499 : edgeBlock 9 733 5 32 := by decide +kernel
  have b3500 : edgeBlock 9 733 6 0 := joinBlocks b3498 b3499
  have b3501 : edgeBlock 9 733 6 64 := by decide +kernel
  have b3502 : edgeBlock 9 733 7 0 := joinBlocks b3500 b3501
  have b3503 : edgeBlock 9 733 7 128 := by decide +kernel
  have b3504 : edgeBlock 9 733 8 0 := joinBlocks b3502 b3503
  have b3505 : edgeBlock 9 733 8 256 := by decide +kernel
  have b3506 : edgeBlock 9 733 9 0 := joinBlocks b3504 b3505
  have b3507 : passed 10 733 := fromEdges (by decide +kernel) b3506
  have b3508 : edgeBlock 10 107 0 1 := fromChild (p := 733) (by decide +kernel) b3507
  have b3509 : edgeBlock 10 107 1 0 := joinBlocks b3495 b3508
  have b3510 : edgeBlock 10 107 1 2 := by decide +kernel
  have b3511 : edgeBlock 10 107 2 0 := joinBlocks b3509 b3510
  have b3512 : edgeBlock 10 107 1 4 := by decide +kernel
  have b3513 : edgeBlock 10 107 0 6 := by decide +kernel
  have b3514 : edgeBlock 10 107 0 7 := fromChild (p := 1151) (by decide +kernel) grp21.1
  have b3515 : edgeBlock 10 107 1 6 := joinBlocks b3513 b3514
  have b3516 : edgeBlock 10 107 2 4 := joinBlocks b3512 b3515
  have b3517 : edgeBlock 10 107 3 0 := joinBlocks b3511 b3516
  have b3518 : edgeBlock 10 107 3 8 := by decide +kernel
  have b3519 : edgeBlock 10 107 4 0 := joinBlocks b3517 b3518
  exact ⟨b3494, b3519⟩

set_option maxHeartbeats 0 in
private theorem grp110 : seedBlock 0 44 ∧ edgeBlock 10 109 5 0 ∧ edgeBlock 10 109 5 32 := by
  have b3520 : edgeBlock 10 107 4 16 := by decide +kernel
  have b3521 : edgeBlock 10 107 5 0 := joinBlocks grp109.2 b3520
  have b3522 : edgeBlock 10 107 5 32 := by decide +kernel
  have b3523 : edgeBlock 10 107 6 0 := joinBlocks b3521 b3522
  have b3524 : edgeBlock 10 107 6 64 := by decide +kernel
  have b3525 : edgeBlock 10 107 7 0 := joinBlocks b3523 b3524
  have b3526 : edgeBlock 10 107 7 128 := by decide +kernel
  have b3527 : edgeBlock 10 107 8 0 := joinBlocks b3525 b3526
  have b3528 : edgeBlock 10 107 8 256 := by decide +kernel
  have b3529 : edgeBlock 10 107 9 0 := joinBlocks b3527 b3528
  have b3530 : edgeBlock 10 107 9 512 := by decide +kernel
  have b3531 : edgeBlock 10 107 10 0 := joinBlocks b3529 b3530
  have b3532 : passed 11 107 := fromEdges (by decide +kernel) b3531
  have b3533 : seedBlock 0 44 := seedFromChild b3532
  have b3534 : edgeBlock 10 109 2 0 := by decide +kernel
  have b3535 : edgeBlock 10 109 1 4 := by decide +kernel
  have b3536 : edgeBlock 9 1511 6 0 := by decide +kernel
  have b3537 : edgeBlock 9 1511 6 64 := by decide +kernel
  have b3538 : edgeBlock 9 1511 7 0 := joinBlocks b3536 b3537
  have b3539 : edgeBlock 9 1511 7 128 := by decide +kernel
  have b3540 : edgeBlock 9 1511 8 0 := joinBlocks b3538 b3539
  have b3541 : passed 10 1511 := fromEdges (by decide +kernel) b3540
  have b3542 : edgeBlock 10 109 0 6 := fromChild (p := 1511) (by decide +kernel) b3541
  have b3543 : edgeBlock 10 109 0 7 := by decide +kernel
  have b3544 : edgeBlock 10 109 1 6 := joinBlocks b3542 b3543
  have b3545 : edgeBlock 10 109 2 4 := joinBlocks b3535 b3544
  have b3546 : edgeBlock 10 109 3 0 := joinBlocks b3534 b3545
  have b3547 : edgeBlock 10 109 3 8 := by decide +kernel
  have b3548 : edgeBlock 10 109 4 0 := joinBlocks b3546 b3547
  have b3549 : edgeBlock 10 109 4 16 := by decide +kernel
  have b3550 : edgeBlock 10 109 5 0 := joinBlocks b3548 b3549
  have b3551 : edgeBlock 10 109 5 32 := by decide +kernel
  exact ⟨b3533, b3550, b3551⟩

set_option maxHeartbeats 0 in
private theorem grp111 : seedBlock 1 44 ∧ seedBlock 0 46 ∧ seedBlock 0 47 := by
  have b3552 : edgeBlock 10 109 6 0 := joinBlocks grp110.2.1 grp110.2.2
  have b3553 : edgeBlock 10 109 6 64 := by decide +kernel
  have b3554 : edgeBlock 10 109 7 0 := joinBlocks b3552 b3553
  have b3555 : edgeBlock 10 109 7 128 := by decide +kernel
  have b3556 : edgeBlock 10 109 8 0 := joinBlocks b3554 b3555
  have b3557 : edgeBlock 10 109 8 256 := by decide +kernel
  have b3558 : edgeBlock 10 109 9 0 := joinBlocks b3556 b3557
  have b3559 : edgeBlock 10 109 9 512 := by decide +kernel
  have b3560 : edgeBlock 10 109 10 0 := joinBlocks b3558 b3559
  have b3561 : passed 11 109 := fromEdges (by decide +kernel) b3560
  have b3562 : seedBlock 0 45 := seedFromChild b3561
  have b3563 : seedBlock 1 44 := joinBlocks grp110.1 b3562
  have b3564 : seedBlock 0 46 := by decide +kernel
  have b3565 : edgeBlock 10 113 2 0 := by decide +kernel
  have b3566 : edgeBlock 10 113 2 4 := by decide +kernel
  have b3567 : edgeBlock 10 113 3 0 := joinBlocks b3565 b3566
  have b3568 : edgeBlock 10 113 3 8 := by decide +kernel
  have b3569 : edgeBlock 10 113 4 0 := joinBlocks b3567 b3568
  have b3570 : edgeBlock 10 113 4 16 := by decide +kernel
  have b3571 : edgeBlock 10 113 5 0 := joinBlocks b3569 b3570
  have b3572 : edgeBlock 10 113 5 32 := by decide +kernel
  have b3573 : edgeBlock 10 113 6 0 := joinBlocks b3571 b3572
  have b3574 : edgeBlock 10 113 6 64 := by decide +kernel
  have b3575 : edgeBlock 10 113 7 0 := joinBlocks b3573 b3574
  have b3576 : edgeBlock 10 113 7 128 := by decide +kernel
  have b3577 : edgeBlock 10 113 8 0 := joinBlocks b3575 b3576
  have b3578 : edgeBlock 10 113 8 256 := by decide +kernel
  have b3579 : edgeBlock 10 113 9 0 := joinBlocks b3577 b3578
  have b3580 : edgeBlock 10 113 9 512 := by decide +kernel
  have b3581 : edgeBlock 10 113 10 0 := joinBlocks b3579 b3580
  have b3582 : passed 11 113 := fromEdges (by decide +kernel) b3581
  have b3583 : seedBlock 0 47 := seedFromChild b3582
  exact ⟨b3563, b3564, b3583⟩

set_option maxHeartbeats 0 in
private theorem grp112 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ seedBlock 1 56 ∧ seedBlock 0 58 ∧ edgeBlock 10 137 6 0 := by
  have b3584 : seedBlock 1 46 := joinBlocks grp111.2.1 grp111.2.2
  have b3585 : seedBlock 2 44 := joinBlocks grp111.1 b3584
  have b3586 : seedBlock 3 40 := joinBlocks grp109.1 b3585
  have b3587 : seedBlock 4 32 := joinBlocks grp106.1 b3586
  have b3588 : seedBlock 3 48 := by decide +kernel
  have b3589 : edgeBlock 10 131 2 0 := by decide +kernel
  have b3590 : edgeBlock 10 131 2 4 := by decide +kernel
  have b3591 : edgeBlock 10 131 3 0 := joinBlocks b3589 b3590
  have b3592 : edgeBlock 10 131 3 8 := by decide +kernel
  have b3593 : edgeBlock 10 131 4 0 := joinBlocks b3591 b3592
  have b3594 : edgeBlock 10 131 4 16 := by decide +kernel
  have b3595 : edgeBlock 10 131 5 0 := joinBlocks b3593 b3594
  have b3596 : edgeBlock 10 131 5 32 := by decide +kernel
  have b3597 : edgeBlock 10 131 6 0 := joinBlocks b3595 b3596
  have b3598 : edgeBlock 10 131 6 64 := by decide +kernel
  have b3599 : edgeBlock 10 131 7 0 := joinBlocks b3597 b3598
  have b3600 : edgeBlock 10 131 7 128 := by decide +kernel
  have b3601 : edgeBlock 10 131 8 0 := joinBlocks b3599 b3600
  have b3602 : edgeBlock 10 131 8 256 := by decide +kernel
  have b3603 : edgeBlock 10 131 9 0 := joinBlocks b3601 b3602
  have b3604 : passed 11 131 := fromEdges (by decide +kernel) b3603
  have b3605 : seedBlock 0 56 := seedFromChild b3604
  have b3606 : seedBlock 0 57 := by decide +kernel
  have b3607 : seedBlock 1 56 := joinBlocks b3605 b3606
  have b3608 : seedBlock 0 58 := by decide +kernel
  have b3609 : edgeBlock 10 137 3 0 := by decide +kernel
  have b3610 : edgeBlock 10 137 3 8 := by decide +kernel
  have b3611 : edgeBlock 10 137 4 0 := joinBlocks b3609 b3610
  have b3612 : edgeBlock 10 137 4 16 := by decide +kernel
  have b3613 : edgeBlock 10 137 5 0 := joinBlocks b3611 b3612
  have b3614 : edgeBlock 10 137 5 32 := by decide +kernel
  have b3615 : edgeBlock 10 137 6 0 := joinBlocks b3613 b3614
  exact ⟨b3587, b3588, b3607, b3608, b3615⟩

set_option maxHeartbeats 0 in
private theorem grp113 : seedBlock 2 56 ∧ edgeBlock 10 139 0 0 ∧ edgeBlock 9 719 7 0 := by
  have b3616 : edgeBlock 10 137 6 64 := by decide +kernel
  have b3617 : edgeBlock 10 137 7 0 := joinBlocks grp112.2.2.2.2 b3616
  have b3618 : edgeBlock 10 137 7 128 := by decide +kernel
  have b3619 : edgeBlock 10 137 8 0 := joinBlocks b3617 b3618
  have b3620 : edgeBlock 10 137 8 256 := by decide +kernel
  have b3621 : edgeBlock 10 137 9 0 := joinBlocks b3619 b3620
  have b3622 : passed 11 137 := fromEdges (by decide +kernel) b3621
  have b3623 : seedBlock 0 59 := seedFromChild b3622
  have b3624 : seedBlock 1 58 := joinBlocks grp112.2.2.2.1 b3623
  have b3625 : seedBlock 2 56 := joinBlocks grp112.2.2.1 b3624
  have b3626 : edgeBlock 10 139 0 0 := by decide +kernel
  have b3627 : edgeBlock 9 719 0 0 := by decide +kernel
  have b3628 : edgeBlock 8 4793 6 0 := by decide +kernel
  have b3629 : edgeBlock 8 4793 6 64 := by decide +kernel
  have b3630 : edgeBlock 8 4793 7 0 := joinBlocks b3628 b3629
  have b3631 : edgeBlock 8 4793 7 128 := by decide +kernel
  have b3632 : edgeBlock 8 4793 8 0 := joinBlocks b3630 b3631
  have b3633 : passed 9 4793 := fromEdges (by decide +kernel) b3632
  have b3634 : edgeBlock 9 719 0 1 := fromChild (p := 4793) (by decide +kernel) b3633
  have b3635 : edgeBlock 9 719 1 0 := joinBlocks b3627 b3634
  have b3636 : edgeBlock 9 719 1 2 := by decide +kernel
  have b3637 : edgeBlock 9 719 2 0 := joinBlocks b3635 b3636
  have b3638 : edgeBlock 9 719 2 4 := by decide +kernel
  have b3639 : edgeBlock 9 719 3 0 := joinBlocks b3637 b3638
  have b3640 : edgeBlock 9 719 3 8 := by decide +kernel
  have b3641 : edgeBlock 9 719 4 0 := joinBlocks b3639 b3640
  have b3642 : edgeBlock 9 719 4 16 := by decide +kernel
  have b3643 : edgeBlock 9 719 5 0 := joinBlocks b3641 b3642
  have b3644 : edgeBlock 9 719 5 32 := by decide +kernel
  have b3645 : edgeBlock 9 719 6 0 := joinBlocks b3643 b3644
  have b3646 : edgeBlock 9 719 6 64 := by decide +kernel
  have b3647 : edgeBlock 9 719 7 0 := joinBlocks b3645 b3646
  exact ⟨b3625, b3626, b3647⟩

set_option maxHeartbeats 0 in
private theorem grp114 : seedBlock 5 32 := by
  have b3648 : edgeBlock 9 719 7 128 := by decide +kernel
  have b3649 : edgeBlock 9 719 8 0 := joinBlocks grp113.2.2 b3648
  have b3650 : edgeBlock 9 719 8 256 := by decide +kernel
  have b3651 : edgeBlock 9 719 9 0 := joinBlocks b3649 b3650
  have b3652 : passed 10 719 := fromEdges (by decide +kernel) b3651
  have b3653 : edgeBlock 10 139 0 1 := fromChild (p := 719) (by decide +kernel) b3652
  have b3654 : edgeBlock 10 139 1 0 := joinBlocks grp113.2.1 b3653
  have b3655 : edgeBlock 10 139 1 2 := by decide +kernel
  have b3656 : edgeBlock 10 139 2 0 := joinBlocks b3654 b3655
  have b3657 : edgeBlock 10 139 2 4 := by decide +kernel
  have b3658 : edgeBlock 10 139 3 0 := joinBlocks b3656 b3657
  have b3659 : edgeBlock 10 139 3 8 := by decide +kernel
  have b3660 : edgeBlock 10 139 4 0 := joinBlocks b3658 b3659
  have b3661 : edgeBlock 10 139 4 16 := by decide +kernel
  have b3662 : edgeBlock 10 139 5 0 := joinBlocks b3660 b3661
  have b3663 : edgeBlock 10 139 5 32 := by decide +kernel
  have b3664 : edgeBlock 10 139 6 0 := joinBlocks b3662 b3663
  have b3665 : edgeBlock 10 139 6 64 := by decide +kernel
  have b3666 : edgeBlock 10 139 7 0 := joinBlocks b3664 b3665
  have b3667 : edgeBlock 10 139 7 128 := by decide +kernel
  have b3668 : edgeBlock 10 139 8 0 := joinBlocks b3666 b3667
  have b3669 : edgeBlock 10 139 8 256 := by decide +kernel
  have b3670 : edgeBlock 10 139 9 0 := joinBlocks b3668 b3669
  have b3671 : passed 11 139 := fromEdges (by decide +kernel) b3670
  have b3672 : seedBlock 0 60 := seedFromChild b3671
  have b3673 : seedBlock 0 61 := by decide +kernel
  have b3674 : seedBlock 1 60 := joinBlocks b3672 b3673
  have b3675 : seedBlock 1 62 := by decide +kernel
  have b3676 : seedBlock 2 60 := joinBlocks b3674 b3675
  have b3677 : seedBlock 3 56 := joinBlocks grp113.1 b3676
  have b3678 : seedBlock 4 48 := joinBlocks grp112.2.1 b3677
  have b3679 : seedBlock 5 32 := joinBlocks grp112.1 b3678
  exact b3679

set_option maxHeartbeats 0 in
private theorem grp115 : seedBlock 6 0 ∧ seedBlock 0 64 ∧ edgeBlock 10 149 2 0 ∧ edgeBlock 10 149 2 4 := by
  have b3680 : seedBlock 6 0 := joinBlocks grp99.1 grp114
  have b3681 : seedBlock 0 64 := by decide +kernel
  have b3682 : edgeBlock 10 149 2 0 := by decide +kernel
  have b3683 : edgeBlock 8 6709 6 0 := by decide +kernel
  have b3684 : edgeBlock 8 6709 6 64 := by decide +kernel
  have b3685 : edgeBlock 8 6709 7 0 := joinBlocks b3683 b3684
  have b3686 : edgeBlock 8 6709 7 128 := by decide +kernel
  have b3687 : edgeBlock 8 6709 8 0 := joinBlocks b3685 b3686
  have b3688 : passed 9 6709 := fromEdges (by decide +kernel) b3687
  have b3689 : edgeBlock 9 1103 0 0 := fromChild (p := 6709) (by decide +kernel) b3688
  have b3690 : edgeBlock 9 1103 0 1 := by decide +kernel
  have b3691 : edgeBlock 9 1103 1 0 := joinBlocks b3689 b3690
  have b3692 : edgeBlock 9 1103 1 2 := by decide +kernel
  have b3693 : edgeBlock 9 1103 2 0 := joinBlocks b3691 b3692
  have b3694 : edgeBlock 9 1103 2 4 := by decide +kernel
  have b3695 : edgeBlock 9 1103 3 0 := joinBlocks b3693 b3694
  have b3696 : edgeBlock 9 1103 3 8 := by decide +kernel
  have b3697 : edgeBlock 9 1103 4 0 := joinBlocks b3695 b3696
  have b3698 : edgeBlock 9 1103 4 16 := by decide +kernel
  have b3699 : edgeBlock 9 1103 5 0 := joinBlocks b3697 b3698
  have b3700 : edgeBlock 9 1103 5 32 := by decide +kernel
  have b3701 : edgeBlock 9 1103 6 0 := joinBlocks b3699 b3700
  have b3702 : edgeBlock 9 1103 6 64 := by decide +kernel
  have b3703 : edgeBlock 9 1103 7 0 := joinBlocks b3701 b3702
  have b3704 : edgeBlock 9 1103 7 128 := by decide +kernel
  have b3705 : edgeBlock 9 1103 8 0 := joinBlocks b3703 b3704
  have b3706 : passed 10 1103 := fromEdges (by decide +kernel) b3705
  have b3707 : edgeBlock 10 149 0 4 := fromChild (p := 1103) (by decide +kernel) b3706
  have b3708 : edgeBlock 10 149 0 5 := by decide +kernel
  have b3709 : edgeBlock 10 149 1 4 := joinBlocks b3707 b3708
  have b3710 : edgeBlock 10 149 1 6 := by decide +kernel
  have b3711 : edgeBlock 10 149 2 4 := joinBlocks b3709 b3710
  exact ⟨b3680, b3681, b3682, b3711⟩

set_option maxHeartbeats 0 in
private theorem grp116 : seedBlock 1 64 ∧ passed 10 829 := by
  have b3712 : edgeBlock 10 149 3 0 := joinBlocks grp115.2.2.1 grp115.2.2.2
  have b3713 : edgeBlock 10 149 3 8 := by decide +kernel
  have b3714 : edgeBlock 10 149 4 0 := joinBlocks b3712 b3713
  have b3715 : edgeBlock 10 149 4 16 := by decide +kernel
  have b3716 : edgeBlock 10 149 5 0 := joinBlocks b3714 b3715
  have b3717 : edgeBlock 10 149 5 32 := by decide +kernel
  have b3718 : edgeBlock 10 149 6 0 := joinBlocks b3716 b3717
  have b3719 : edgeBlock 10 149 6 64 := by decide +kernel
  have b3720 : edgeBlock 10 149 7 0 := joinBlocks b3718 b3719
  have b3721 : edgeBlock 10 149 7 128 := by decide +kernel
  have b3722 : edgeBlock 10 149 8 0 := joinBlocks b3720 b3721
  have b3723 : edgeBlock 10 149 8 256 := by decide +kernel
  have b3724 : edgeBlock 10 149 9 0 := joinBlocks b3722 b3723
  have b3725 : passed 11 149 := fromEdges (by decide +kernel) b3724
  have b3726 : seedBlock 0 65 := seedFromChild b3725
  have b3727 : seedBlock 1 64 := joinBlocks grp115.2.1 b3726
  have b3728 : edgeBlock 9 829 2 0 := by decide +kernel
  have b3729 : edgeBlock 9 829 2 4 := by decide +kernel
  have b3730 : edgeBlock 9 829 3 0 := joinBlocks b3728 b3729
  have b3731 : edgeBlock 9 829 3 8 := by decide +kernel
  have b3732 : edgeBlock 9 829 4 0 := joinBlocks b3730 b3731
  have b3733 : edgeBlock 9 829 4 16 := by decide +kernel
  have b3734 : edgeBlock 9 829 5 0 := joinBlocks b3732 b3733
  have b3735 : edgeBlock 9 829 5 32 := by decide +kernel
  have b3736 : edgeBlock 9 829 6 0 := joinBlocks b3734 b3735
  have b3737 : edgeBlock 9 829 6 64 := by decide +kernel
  have b3738 : edgeBlock 9 829 7 0 := joinBlocks b3736 b3737
  have b3739 : edgeBlock 9 829 7 128 := by decide +kernel
  have b3740 : edgeBlock 9 829 8 0 := joinBlocks b3738 b3739
  have b3741 : edgeBlock 9 829 8 256 := by decide +kernel
  have b3742 : edgeBlock 9 829 9 0 := joinBlocks b3740 b3741
  have b3743 : passed 10 829 := fromEdges (by decide +kernel) b3742
  exact ⟨b3727, b3743⟩

set_option maxHeartbeats 0 in
private theorem grp117 : seedBlock 2 64 := by
  have b3744 : edgeBlock 10 151 0 0 := fromChild (p := 829) (by decide +kernel) grp116.2
  have b3745 : edgeBlock 10 151 0 1 := by decide +kernel
  have b3746 : edgeBlock 10 151 1 0 := joinBlocks b3744 b3745
  have b3747 : edgeBlock 10 151 0 2 := by decide +kernel
  have b3748 : edgeBlock 9 1523 6 0 := by decide +kernel
  have b3749 : edgeBlock 9 1523 6 64 := by decide +kernel
  have b3750 : edgeBlock 9 1523 7 0 := joinBlocks b3748 b3749
  have b3751 : edgeBlock 9 1523 7 128 := by decide +kernel
  have b3752 : edgeBlock 9 1523 8 0 := joinBlocks b3750 b3751
  have b3753 : passed 10 1523 := fromEdges (by decide +kernel) b3752
  have b3754 : edgeBlock 10 151 0 3 := fromChild (p := 1523) (by decide +kernel) b3753
  have b3755 : edgeBlock 10 151 1 2 := joinBlocks b3747 b3754
  have b3756 : edgeBlock 10 151 2 0 := joinBlocks b3746 b3755
  have b3757 : edgeBlock 10 151 2 4 := by decide +kernel
  have b3758 : edgeBlock 10 151 3 0 := joinBlocks b3756 b3757
  have b3759 : edgeBlock 10 151 3 8 := by decide +kernel
  have b3760 : edgeBlock 10 151 4 0 := joinBlocks b3758 b3759
  have b3761 : edgeBlock 10 151 4 16 := by decide +kernel
  have b3762 : edgeBlock 10 151 5 0 := joinBlocks b3760 b3761
  have b3763 : edgeBlock 10 151 5 32 := by decide +kernel
  have b3764 : edgeBlock 10 151 6 0 := joinBlocks b3762 b3763
  have b3765 : edgeBlock 10 151 6 64 := by decide +kernel
  have b3766 : edgeBlock 10 151 7 0 := joinBlocks b3764 b3765
  have b3767 : edgeBlock 10 151 7 128 := by decide +kernel
  have b3768 : edgeBlock 10 151 8 0 := joinBlocks b3766 b3767
  have b3769 : edgeBlock 10 151 8 256 := by decide +kernel
  have b3770 : edgeBlock 10 151 9 0 := joinBlocks b3768 b3769
  have b3771 : passed 11 151 := fromEdges (by decide +kernel) b3770
  have b3772 : seedBlock 0 66 := seedFromChild b3771
  have b3773 : seedBlock 0 67 := by decide +kernel
  have b3774 : seedBlock 1 66 := joinBlocks b3772 b3773
  have b3775 : seedBlock 2 64 := joinBlocks grp116.1 b3774
  exact b3775

set_option maxHeartbeats 0 in
private theorem grp118 : seedBlock 0 68 ∧ edgeBlock 9 547 1 0 ∧ edgeBlock 9 547 0 2 ∧ edgeBlock 8 4157 7 0 := by
  have b3776 : seedBlock 0 68 := by decide +kernel
  have b3777 : edgeBlock 9 547 1 0 := by decide +kernel
  have b3778 : edgeBlock 9 547 0 2 := by decide +kernel
  have b3779 : edgeBlock 7 17989 2 0 := by decide +kernel
  have b3780 : edgeBlock 7 17989 2 4 := by decide +kernel
  have b3781 : edgeBlock 7 17989 3 0 := joinBlocks b3779 b3780
  have b3782 : edgeBlock 7 17989 3 8 := by decide +kernel
  have b3783 : edgeBlock 7 17989 4 0 := joinBlocks b3781 b3782
  have b3784 : edgeBlock 7 17989 4 16 := by decide +kernel
  have b3785 : edgeBlock 7 17989 5 0 := joinBlocks b3783 b3784
  have b3786 : edgeBlock 7 17989 5 32 := by decide +kernel
  have b3787 : edgeBlock 7 17989 6 0 := joinBlocks b3785 b3786
  have b3788 : edgeBlock 7 17989 6 64 := by decide +kernel
  have b3789 : edgeBlock 7 17989 7 0 := joinBlocks b3787 b3788
  have b3790 : edgeBlock 7 17989 7 128 := by decide +kernel
  have b3791 : edgeBlock 7 17989 8 0 := joinBlocks b3789 b3790
  have b3792 : passed 8 17989 := fromEdges (by decide +kernel) b3791
  have b3793 : edgeBlock 8 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b3792
  have b3794 : edgeBlock 8 4157 0 1 := by decide +kernel
  have b3795 : edgeBlock 8 4157 1 0 := joinBlocks b3793 b3794
  have b3796 : edgeBlock 8 4157 1 2 := by decide +kernel
  have b3797 : edgeBlock 8 4157 2 0 := joinBlocks b3795 b3796
  have b3798 : edgeBlock 8 4157 2 4 := by decide +kernel
  have b3799 : edgeBlock 8 4157 3 0 := joinBlocks b3797 b3798
  have b3800 : edgeBlock 8 4157 3 8 := by decide +kernel
  have b3801 : edgeBlock 8 4157 4 0 := joinBlocks b3799 b3800
  have b3802 : edgeBlock 8 4157 4 16 := by decide +kernel
  have b3803 : edgeBlock 8 4157 5 0 := joinBlocks b3801 b3802
  have b3804 : edgeBlock 8 4157 5 32 := by decide +kernel
  have b3805 : edgeBlock 8 4157 6 0 := joinBlocks b3803 b3804
  have b3806 : edgeBlock 8 4157 6 64 := by decide +kernel
  have b3807 : edgeBlock 8 4157 7 0 := joinBlocks b3805 b3806
  exact ⟨b3776, b3777, b3778, b3807⟩

set_option maxHeartbeats 0 in
private theorem grp119 : edgeBlock 10 157 4 0 := by
  have b3808 : edgeBlock 8 4157 7 128 := by decide +kernel
  have b3809 : edgeBlock 8 4157 8 0 := joinBlocks grp118.2.2.2 b3808
  have b3810 : passed 9 4157 := fromEdges (by decide +kernel) b3809
  have b3811 : edgeBlock 9 547 0 3 := fromChild (p := 4157) (by decide +kernel) b3810
  have b3812 : edgeBlock 9 547 1 2 := joinBlocks grp118.2.2.1 b3811
  have b3813 : edgeBlock 9 547 2 0 := joinBlocks grp118.2.1 b3812
  have b3814 : edgeBlock 9 547 2 4 := by decide +kernel
  have b3815 : edgeBlock 9 547 3 0 := joinBlocks b3813 b3814
  have b3816 : edgeBlock 9 547 3 8 := by decide +kernel
  have b3817 : edgeBlock 9 547 4 0 := joinBlocks b3815 b3816
  have b3818 : edgeBlock 9 547 4 16 := by decide +kernel
  have b3819 : edgeBlock 9 547 5 0 := joinBlocks b3817 b3818
  have b3820 : edgeBlock 9 547 5 32 := by decide +kernel
  have b3821 : edgeBlock 9 547 6 0 := joinBlocks b3819 b3820
  have b3822 : edgeBlock 9 547 6 64 := by decide +kernel
  have b3823 : edgeBlock 9 547 7 0 := joinBlocks b3821 b3822
  have b3824 : edgeBlock 9 547 7 128 := by decide +kernel
  have b3825 : edgeBlock 9 547 8 0 := joinBlocks b3823 b3824
  have b3826 : edgeBlock 9 547 8 256 := by decide +kernel
  have b3827 : edgeBlock 9 547 9 0 := joinBlocks b3825 b3826
  have b3828 : passed 10 547 := fromEdges (by decide +kernel) b3827
  have b3829 : edgeBlock 10 157 0 0 := fromChild (p := 547) (by decide +kernel) b3828
  have b3830 : edgeBlock 10 157 0 1 := by decide +kernel
  have b3831 : edgeBlock 10 157 1 0 := joinBlocks b3829 b3830
  have b3832 : edgeBlock 10 157 1 2 := by decide +kernel
  have b3833 : edgeBlock 10 157 2 0 := joinBlocks b3831 b3832
  have b3834 : edgeBlock 10 157 1 4 := by decide +kernel
  have b3835 : edgeBlock 10 157 1 6 := by decide +kernel
  have b3836 : edgeBlock 10 157 2 4 := joinBlocks b3834 b3835
  have b3837 : edgeBlock 10 157 3 0 := joinBlocks b3833 b3836
  have b3838 : edgeBlock 10 157 3 8 := by decide +kernel
  have b3839 : edgeBlock 10 157 4 0 := joinBlocks b3837 b3838
  exact b3839

set_option maxHeartbeats 0 in
private theorem grp120 : seedBlock 3 64 ∧ edgeBlock 10 163 2 0 ∧ edgeBlock 10 163 2 4 := by
  have b3840 : edgeBlock 10 157 4 16 := by decide +kernel
  have b3841 : edgeBlock 10 157 5 0 := joinBlocks grp119 b3840
  have b3842 : edgeBlock 10 157 5 32 := by decide +kernel
  have b3843 : edgeBlock 10 157 6 0 := joinBlocks b3841 b3842
  have b3844 : edgeBlock 10 157 6 64 := by decide +kernel
  have b3845 : edgeBlock 10 157 7 0 := joinBlocks b3843 b3844
  have b3846 : edgeBlock 10 157 7 128 := by decide +kernel
  have b3847 : edgeBlock 10 157 8 0 := joinBlocks b3845 b3846
  have b3848 : edgeBlock 10 157 8 256 := by decide +kernel
  have b3849 : edgeBlock 10 157 9 0 := joinBlocks b3847 b3848
  have b3850 : passed 11 157 := fromEdges (by decide +kernel) b3849
  have b3851 : seedBlock 0 69 := seedFromChild b3850
  have b3852 : seedBlock 1 68 := joinBlocks grp118.1 b3851
  have b3853 : seedBlock 1 70 := by decide +kernel
  have b3854 : seedBlock 2 68 := joinBlocks b3852 b3853
  have b3855 : seedBlock 3 64 := joinBlocks grp117 b3854
  have b3856 : edgeBlock 10 163 1 0 := by decide +kernel
  have b3857 : edgeBlock 10 163 0 2 := by decide +kernel
  have b3858 : edgeBlock 9 1031 4 0 := by decide +kernel
  have b3859 : edgeBlock 9 1031 4 16 := by decide +kernel
  have b3860 : edgeBlock 9 1031 5 0 := joinBlocks b3858 b3859
  have b3861 : edgeBlock 9 1031 5 32 := by decide +kernel
  have b3862 : edgeBlock 9 1031 6 0 := joinBlocks b3860 b3861
  have b3863 : edgeBlock 9 1031 6 64 := by decide +kernel
  have b3864 : edgeBlock 9 1031 7 0 := joinBlocks b3862 b3863
  have b3865 : edgeBlock 9 1031 7 128 := by decide +kernel
  have b3866 : edgeBlock 9 1031 8 0 := joinBlocks b3864 b3865
  have b3867 : passed 10 1031 := fromEdges (by decide +kernel) b3866
  have b3868 : edgeBlock 10 163 0 3 := fromChild (p := 1031) (by decide +kernel) b3867
  have b3869 : edgeBlock 10 163 1 2 := joinBlocks b3857 b3868
  have b3870 : edgeBlock 10 163 2 0 := joinBlocks b3856 b3869
  have b3871 : edgeBlock 10 163 2 4 := by decide +kernel
  exact ⟨b3855, b3870, b3871⟩

set_option maxHeartbeats 0 in
private theorem grp121 : seedBlock 1 72 ∧ edgeBlock 10 167 8 0 := by
  have b3872 : edgeBlock 10 163 3 0 := joinBlocks grp120.2.1 grp120.2.2
  have b3873 : edgeBlock 10 163 3 8 := by decide +kernel
  have b3874 : edgeBlock 10 163 4 0 := joinBlocks b3872 b3873
  have b3875 : edgeBlock 10 163 4 16 := by decide +kernel
  have b3876 : edgeBlock 10 163 5 0 := joinBlocks b3874 b3875
  have b3877 : edgeBlock 10 163 5 32 := by decide +kernel
  have b3878 : edgeBlock 10 163 6 0 := joinBlocks b3876 b3877
  have b3879 : edgeBlock 10 163 6 64 := by decide +kernel
  have b3880 : edgeBlock 10 163 7 0 := joinBlocks b3878 b3879
  have b3881 : edgeBlock 10 163 7 128 := by decide +kernel
  have b3882 : edgeBlock 10 163 8 0 := joinBlocks b3880 b3881
  have b3883 : edgeBlock 10 163 8 256 := by decide +kernel
  have b3884 : edgeBlock 10 163 9 0 := joinBlocks b3882 b3883
  have b3885 : passed 11 163 := fromEdges (by decide +kernel) b3884
  have b3886 : seedBlock 0 72 := seedFromChild b3885
  have b3887 : seedBlock 0 73 := by decide +kernel
  have b3888 : seedBlock 1 72 := joinBlocks b3886 b3887
  have b3889 : edgeBlock 10 167 1 0 := by decide +kernel
  have b3890 : edgeBlock 10 167 1 2 := by decide +kernel
  have b3891 : edgeBlock 10 167 2 0 := joinBlocks b3889 b3890
  have b3892 : edgeBlock 10 167 2 4 := by decide +kernel
  have b3893 : edgeBlock 10 167 3 0 := joinBlocks b3891 b3892
  have b3894 : edgeBlock 10 167 3 8 := by decide +kernel
  have b3895 : edgeBlock 10 167 4 0 := joinBlocks b3893 b3894
  have b3896 : edgeBlock 10 167 4 16 := by decide +kernel
  have b3897 : edgeBlock 10 167 5 0 := joinBlocks b3895 b3896
  have b3898 : edgeBlock 10 167 5 32 := by decide +kernel
  have b3899 : edgeBlock 10 167 6 0 := joinBlocks b3897 b3898
  have b3900 : edgeBlock 10 167 6 64 := by decide +kernel
  have b3901 : edgeBlock 10 167 7 0 := joinBlocks b3899 b3900
  have b3902 : edgeBlock 10 167 7 128 := by decide +kernel
  have b3903 : edgeBlock 10 167 8 0 := joinBlocks b3901 b3902
  exact ⟨b3888, b3903⟩

set_option maxHeartbeats 0 in
private theorem grp122 : seedBlock 4 64 ∧ edgeBlock 9 1019 0 0 ∧ edgeBlock 8 6011 5 0 := by
  have b3904 : edgeBlock 10 167 8 256 := by decide +kernel
  have b3905 : edgeBlock 10 167 9 0 := joinBlocks grp121.2 b3904
  have b3906 : passed 11 167 := fromEdges (by decide +kernel) b3905
  have b3907 : seedBlock 0 74 := seedFromChild b3906
  have b3908 : seedBlock 0 75 := by decide +kernel
  have b3909 : seedBlock 1 74 := joinBlocks b3907 b3908
  have b3910 : seedBlock 2 72 := joinBlocks grp121.1 b3909
  have b3911 : seedBlock 0 76 := by decide +kernel
  have b3912 : edgeBlock 10 173 7 0 := by decide +kernel
  have b3913 : edgeBlock 10 173 7 128 := by decide +kernel
  have b3914 : edgeBlock 10 173 8 0 := joinBlocks b3912 b3913
  have b3915 : edgeBlock 10 173 8 256 := by decide +kernel
  have b3916 : edgeBlock 10 173 9 0 := joinBlocks b3914 b3915
  have b3917 : passed 11 173 := fromEdges (by decide +kernel) b3916
  have b3918 : seedBlock 0 77 := seedFromChild b3917
  have b3919 : seedBlock 1 76 := joinBlocks b3911 b3918
  have b3920 : seedBlock 1 78 := by decide +kernel
  have b3921 : seedBlock 2 76 := joinBlocks b3919 b3920
  have b3922 : seedBlock 3 72 := joinBlocks b3910 b3921
  have b3923 : seedBlock 4 64 := joinBlocks grp120.1 b3922
  have b3924 : edgeBlock 9 1019 0 0 := by decide +kernel
  have b3925 : edgeBlock 8 6011 0 0 := by decide +kernel
  have b3926 : edgeBlock 8 6011 0 1 := by decide +kernel
  have b3927 : edgeBlock 8 6011 1 0 := joinBlocks b3925 b3926
  have b3928 : edgeBlock 8 6011 1 2 := by decide +kernel
  have b3929 : edgeBlock 8 6011 2 0 := joinBlocks b3927 b3928
  have b3930 : edgeBlock 8 6011 2 4 := by decide +kernel
  have b3931 : edgeBlock 8 6011 3 0 := joinBlocks b3929 b3930
  have b3932 : edgeBlock 8 6011 3 8 := by decide +kernel
  have b3933 : edgeBlock 8 6011 4 0 := joinBlocks b3931 b3932
  have b3934 : edgeBlock 8 6011 4 16 := by decide +kernel
  have b3935 : edgeBlock 8 6011 5 0 := joinBlocks b3933 b3934
  exact ⟨b3923, b3924, b3935⟩

set_option maxHeartbeats 0 in
private theorem grp123 : edgeBlock 10 179 3 0 ∧ edgeBlock 10 179 3 8 := by
  have b3936 : edgeBlock 8 6011 5 32 := by decide +kernel
  have b3937 : edgeBlock 8 6011 6 0 := joinBlocks grp122.2.2 b3936
  have b3938 : edgeBlock 8 6011 6 64 := by decide +kernel
  have b3939 : edgeBlock 8 6011 7 0 := joinBlocks b3937 b3938
  have b3940 : edgeBlock 8 6011 7 128 := by decide +kernel
  have b3941 : edgeBlock 8 6011 8 0 := joinBlocks b3939 b3940
  have b3942 : passed 9 6011 := fromEdges (by decide +kernel) b3941
  have b3943 : edgeBlock 9 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b3942
  have b3944 : edgeBlock 9 1019 1 0 := joinBlocks grp122.2.1 b3943
  have b3945 : edgeBlock 9 1019 1 2 := by decide +kernel
  have b3946 : edgeBlock 9 1019 2 0 := joinBlocks b3944 b3945
  have b3947 : edgeBlock 9 1019 2 4 := by decide +kernel
  have b3948 : edgeBlock 9 1019 3 0 := joinBlocks b3946 b3947
  have b3949 : edgeBlock 9 1019 3 8 := by decide +kernel
  have b3950 : edgeBlock 9 1019 4 0 := joinBlocks b3948 b3949
  have b3951 : edgeBlock 9 1019 4 16 := by decide +kernel
  have b3952 : edgeBlock 9 1019 5 0 := joinBlocks b3950 b3951
  have b3953 : edgeBlock 9 1019 5 32 := by decide +kernel
  have b3954 : edgeBlock 9 1019 6 0 := joinBlocks b3952 b3953
  have b3955 : edgeBlock 9 1019 6 64 := by decide +kernel
  have b3956 : edgeBlock 9 1019 7 0 := joinBlocks b3954 b3955
  have b3957 : edgeBlock 9 1019 7 128 := by decide +kernel
  have b3958 : edgeBlock 9 1019 8 0 := joinBlocks b3956 b3957
  have b3959 : passed 10 1019 := fromEdges (by decide +kernel) b3958
  have b3960 : edgeBlock 10 179 0 0 := fromChild (p := 1019) (by decide +kernel) b3959
  have b3961 : edgeBlock 10 179 0 1 := by decide +kernel
  have b3962 : edgeBlock 10 179 1 0 := joinBlocks b3960 b3961
  have b3963 : edgeBlock 10 179 1 2 := by decide +kernel
  have b3964 : edgeBlock 10 179 2 0 := joinBlocks b3962 b3963
  have b3965 : edgeBlock 10 179 2 4 := by decide +kernel
  have b3966 : edgeBlock 10 179 3 0 := joinBlocks b3964 b3965
  have b3967 : edgeBlock 10 179 3 8 := by decide +kernel
  exact ⟨b3966, b3967⟩

set_option maxHeartbeats 0 in
private theorem grp124 : seedBlock 1 80 ∧ seedBlock 1 82 := by
  have b3968 : edgeBlock 10 179 4 0 := joinBlocks grp123.1 grp123.2
  have b3969 : edgeBlock 10 179 4 16 := by decide +kernel
  have b3970 : edgeBlock 10 179 5 0 := joinBlocks b3968 b3969
  have b3971 : edgeBlock 10 179 5 32 := by decide +kernel
  have b3972 : edgeBlock 10 179 6 0 := joinBlocks b3970 b3971
  have b3973 : edgeBlock 10 179 6 64 := by decide +kernel
  have b3974 : edgeBlock 10 179 7 0 := joinBlocks b3972 b3973
  have b3975 : edgeBlock 10 179 7 128 := by decide +kernel
  have b3976 : edgeBlock 10 179 8 0 := joinBlocks b3974 b3975
  have b3977 : edgeBlock 10 179 8 256 := by decide +kernel
  have b3978 : edgeBlock 10 179 9 0 := joinBlocks b3976 b3977
  have b3979 : passed 11 179 := fromEdges (by decide +kernel) b3978
  have b3980 : seedBlock 0 80 := seedFromChild b3979
  have b3981 : edgeBlock 10 181 2 0 := by decide +kernel
  have b3982 : edgeBlock 10 181 2 4 := by decide +kernel
  have b3983 : edgeBlock 10 181 3 0 := joinBlocks b3981 b3982
  have b3984 : edgeBlock 10 181 3 8 := by decide +kernel
  have b3985 : edgeBlock 10 181 4 0 := joinBlocks b3983 b3984
  have b3986 : edgeBlock 10 181 4 16 := by decide +kernel
  have b3987 : edgeBlock 10 181 5 0 := joinBlocks b3985 b3986
  have b3988 : edgeBlock 10 181 5 32 := by decide +kernel
  have b3989 : edgeBlock 10 181 6 0 := joinBlocks b3987 b3988
  have b3990 : edgeBlock 10 181 6 64 := by decide +kernel
  have b3991 : edgeBlock 10 181 7 0 := joinBlocks b3989 b3990
  have b3992 : edgeBlock 10 181 7 128 := by decide +kernel
  have b3993 : edgeBlock 10 181 8 0 := joinBlocks b3991 b3992
  have b3994 : edgeBlock 10 181 8 256 := by decide +kernel
  have b3995 : edgeBlock 10 181 9 0 := joinBlocks b3993 b3994
  have b3996 : passed 11 181 := fromEdges (by decide +kernel) b3995
  have b3997 : seedBlock 0 81 := seedFromChild b3996
  have b3998 : seedBlock 1 80 := joinBlocks b3980 b3997
  have b3999 : seedBlock 1 82 := by decide +kernel
  exact ⟨b3998, b3999⟩

set_option maxHeartbeats 0 in
private theorem grp125 : seedBlock 2 80 ∧ seedBlock 1 84 ∧ seedBlock 0 86 ∧ edgeBlock 10 193 8 0 := by
  have b4000 : seedBlock 2 80 := joinBlocks grp124.1 grp124.2
  have b4001 : seedBlock 1 84 := by decide +kernel
  have b4002 : edgeBlock 9 887 7 0 := by decide +kernel
  have b4003 : edgeBlock 9 887 7 128 := by decide +kernel
  have b4004 : edgeBlock 9 887 8 0 := joinBlocks b4002 b4003
  have b4005 : edgeBlock 9 887 8 256 := by decide +kernel
  have b4006 : edgeBlock 9 887 9 0 := joinBlocks b4004 b4005
  have b4007 : passed 10 887 := fromEdges (by decide +kernel) b4006
  have b4008 : edgeBlock 10 191 0 0 := fromChild (p := 887) (by decide +kernel) b4007
  have b4009 : edgeBlock 10 191 0 1 := by decide +kernel
  have b4010 : edgeBlock 10 191 1 0 := joinBlocks b4008 b4009
  have b4011 : edgeBlock 10 191 1 2 := by decide +kernel
  have b4012 : edgeBlock 10 191 2 0 := joinBlocks b4010 b4011
  have b4013 : edgeBlock 10 191 2 4 := by decide +kernel
  have b4014 : edgeBlock 10 191 3 0 := joinBlocks b4012 b4013
  have b4015 : edgeBlock 10 191 3 8 := by decide +kernel
  have b4016 : edgeBlock 10 191 4 0 := joinBlocks b4014 b4015
  have b4017 : edgeBlock 10 191 4 16 := by decide +kernel
  have b4018 : edgeBlock 10 191 5 0 := joinBlocks b4016 b4017
  have b4019 : edgeBlock 10 191 5 32 := by decide +kernel
  have b4020 : edgeBlock 10 191 6 0 := joinBlocks b4018 b4019
  have b4021 : edgeBlock 10 191 6 64 := by decide +kernel
  have b4022 : edgeBlock 10 191 7 0 := joinBlocks b4020 b4021
  have b4023 : edgeBlock 10 191 7 128 := by decide +kernel
  have b4024 : edgeBlock 10 191 8 0 := joinBlocks b4022 b4023
  have b4025 : edgeBlock 10 191 8 256 := by decide +kernel
  have b4026 : edgeBlock 10 191 9 0 := joinBlocks b4024 b4025
  have b4027 : passed 11 191 := fromEdges (by decide +kernel) b4026
  have b4028 : seedBlock 0 86 := seedFromChild b4027
  have b4029 : edgeBlock 10 193 7 0 := by decide +kernel
  have b4030 : edgeBlock 10 193 7 128 := by decide +kernel
  have b4031 : edgeBlock 10 193 8 0 := joinBlocks b4029 b4030
  exact ⟨b4000, b4001, b4028, b4031⟩

set_option maxHeartbeats 0 in
private theorem grp126 : seedBlock 3 80 ∧ seedBlock 1 88 ∧ edgeBlock 10 199 7 0 ∧ edgeBlock 10 199 7 128 := by
  have b4032 : edgeBlock 10 193 8 256 := by decide +kernel
  have b4033 : edgeBlock 10 193 9 0 := joinBlocks grp125.2.2.2 b4032
  have b4034 : passed 11 193 := fromEdges (by decide +kernel) b4033
  have b4035 : seedBlock 0 87 := seedFromChild b4034
  have b4036 : seedBlock 1 86 := joinBlocks grp125.2.2.1 b4035
  have b4037 : seedBlock 2 84 := joinBlocks grp125.2.1 b4036
  have b4038 : seedBlock 3 80 := joinBlocks grp125.1 b4037
  have b4039 : seedBlock 0 88 := by decide +kernel
  have b4040 : edgeBlock 10 197 4 0 := by decide +kernel
  have b4041 : edgeBlock 10 197 4 16 := by decide +kernel
  have b4042 : edgeBlock 10 197 5 0 := joinBlocks b4040 b4041
  have b4043 : edgeBlock 10 197 5 32 := by decide +kernel
  have b4044 : edgeBlock 10 197 6 0 := joinBlocks b4042 b4043
  have b4045 : edgeBlock 10 197 6 64 := by decide +kernel
  have b4046 : edgeBlock 10 197 7 0 := joinBlocks b4044 b4045
  have b4047 : edgeBlock 10 197 7 128 := by decide +kernel
  have b4048 : edgeBlock 10 197 8 0 := joinBlocks b4046 b4047
  have b4049 : edgeBlock 10 197 8 256 := by decide +kernel
  have b4050 : edgeBlock 10 197 9 0 := joinBlocks b4048 b4049
  have b4051 : passed 11 197 := fromEdges (by decide +kernel) b4050
  have b4052 : seedBlock 0 89 := seedFromChild b4051
  have b4053 : seedBlock 1 88 := joinBlocks b4039 b4052
  have b4054 : edgeBlock 10 199 3 0 := by decide +kernel
  have b4055 : edgeBlock 10 199 3 8 := by decide +kernel
  have b4056 : edgeBlock 10 199 4 0 := joinBlocks b4054 b4055
  have b4057 : edgeBlock 10 199 4 16 := by decide +kernel
  have b4058 : edgeBlock 10 199 5 0 := joinBlocks b4056 b4057
  have b4059 : edgeBlock 10 199 5 32 := by decide +kernel
  have b4060 : edgeBlock 10 199 6 0 := joinBlocks b4058 b4059
  have b4061 : edgeBlock 10 199 6 64 := by decide +kernel
  have b4062 : edgeBlock 10 199 7 0 := joinBlocks b4060 b4061
  have b4063 : edgeBlock 10 199 7 128 := by decide +kernel
  exact ⟨b4038, b4053, b4062, b4063⟩

set_option maxHeartbeats 0 in
private theorem grp127 : seedBlock 5 64 ∧ seedBlock 3 96 ∧ seedBlock 0 104 := by
  have b4064 : edgeBlock 10 199 8 0 := joinBlocks grp126.2.2.1 grp126.2.2.2
  have b4065 : edgeBlock 10 199 8 256 := by decide +kernel
  have b4066 : edgeBlock 10 199 9 0 := joinBlocks b4064 b4065
  have b4067 : passed 11 199 := fromEdges (by decide +kernel) b4066
  have b4068 : seedBlock 0 90 := seedFromChild b4067
  have b4069 : seedBlock 0 91 := by decide +kernel
  have b4070 : seedBlock 1 90 := joinBlocks b4068 b4069
  have b4071 : seedBlock 2 88 := joinBlocks grp126.2.1 b4070
  have b4072 : seedBlock 2 92 := by decide +kernel
  have b4073 : seedBlock 3 88 := joinBlocks b4071 b4072
  have b4074 : seedBlock 4 80 := joinBlocks grp126.1 b4073
  have b4075 : seedBlock 5 64 := joinBlocks grp122.1 b4074
  have b4076 : edgeBlock 10 211 4 0 := by decide +kernel
  have b4077 : edgeBlock 10 211 4 16 := by decide +kernel
  have b4078 : edgeBlock 10 211 5 0 := joinBlocks b4076 b4077
  have b4079 : edgeBlock 10 211 5 32 := by decide +kernel
  have b4080 : edgeBlock 10 211 6 0 := joinBlocks b4078 b4079
  have b4081 : edgeBlock 10 211 6 64 := by decide +kernel
  have b4082 : edgeBlock 10 211 7 0 := joinBlocks b4080 b4081
  have b4083 : edgeBlock 10 211 7 128 := by decide +kernel
  have b4084 : edgeBlock 10 211 8 0 := joinBlocks b4082 b4083
  have b4085 : edgeBlock 10 211 8 256 := by decide +kernel
  have b4086 : edgeBlock 10 211 9 0 := joinBlocks b4084 b4085
  have b4087 : passed 11 211 := fromEdges (by decide +kernel) b4086
  have b4088 : seedBlock 0 96 := seedFromChild b4087
  have b4089 : seedBlock 0 97 := by decide +kernel
  have b4090 : seedBlock 1 96 := joinBlocks b4088 b4089
  have b4091 : seedBlock 1 98 := by decide +kernel
  have b4092 : seedBlock 2 96 := joinBlocks b4090 b4091
  have b4093 : seedBlock 2 100 := by decide +kernel
  have b4094 : seedBlock 3 96 := joinBlocks b4092 b4093
  have b4095 : seedBlock 0 104 := by decide +kernel
  exact ⟨b4075, b4094, b4095⟩

set_option maxHeartbeats 0 in
private theorem grp128 : seedBlock 1 104 ∧ seedBlock 0 106 ∧ edgeBlock 10 233 6 0 := by
  have b4096 : edgeBlock 10 229 2 0 := by decide +kernel
  have b4097 : edgeBlock 10 229 1 4 := by decide +kernel
  have b4098 : edgeBlock 10 229 1 6 := by decide +kernel
  have b4099 : edgeBlock 10 229 2 4 := joinBlocks b4097 b4098
  have b4100 : edgeBlock 10 229 3 0 := joinBlocks b4096 b4099
  have b4101 : edgeBlock 10 229 3 8 := by decide +kernel
  have b4102 : edgeBlock 10 229 4 0 := joinBlocks b4100 b4101
  have b4103 : edgeBlock 10 229 4 16 := by decide +kernel
  have b4104 : edgeBlock 10 229 5 0 := joinBlocks b4102 b4103
  have b4105 : edgeBlock 10 229 5 32 := by decide +kernel
  have b4106 : edgeBlock 10 229 6 0 := joinBlocks b4104 b4105
  have b4107 : edgeBlock 10 229 6 64 := by decide +kernel
  have b4108 : edgeBlock 10 229 7 0 := joinBlocks b4106 b4107
  have b4109 : edgeBlock 10 229 7 128 := by decide +kernel
  have b4110 : edgeBlock 10 229 8 0 := joinBlocks b4108 b4109
  have b4111 : edgeBlock 10 229 8 256 := by decide +kernel
  have b4112 : edgeBlock 10 229 9 0 := joinBlocks b4110 b4111
  have b4113 : passed 11 229 := fromEdges (by decide +kernel) b4112
  have b4114 : seedBlock 0 105 := seedFromChild b4113
  have b4115 : seedBlock 1 104 := joinBlocks grp127.2.2 b4114
  have b4116 : seedBlock 0 106 := by decide +kernel
  have b4117 : edgeBlock 10 233 2 0 := by decide +kernel
  have b4118 : edgeBlock 10 233 1 4 := by decide +kernel
  have b4119 : edgeBlock 10 233 1 6 := by decide +kernel
  have b4120 : edgeBlock 10 233 2 4 := joinBlocks b4118 b4119
  have b4121 : edgeBlock 10 233 3 0 := joinBlocks b4117 b4120
  have b4122 : edgeBlock 10 233 3 8 := by decide +kernel
  have b4123 : edgeBlock 10 233 4 0 := joinBlocks b4121 b4122
  have b4124 : edgeBlock 10 233 4 16 := by decide +kernel
  have b4125 : edgeBlock 10 233 5 0 := joinBlocks b4123 b4124
  have b4126 : edgeBlock 10 233 5 32 := by decide +kernel
  have b4127 : edgeBlock 10 233 6 0 := joinBlocks b4125 b4126
  exact ⟨b4115, b4116, b4127⟩

set_option maxHeartbeats 0 in
private theorem grp129 : seedBlock 2 104 ∧ seedBlock 1 108 ∧ seedBlock 0 110 ∧ edgeBlock 10 241 7 0 ∧ edgeBlock 10 241 7 128 := by
  have b4128 : edgeBlock 10 233 6 64 := by decide +kernel
  have b4129 : edgeBlock 10 233 7 0 := joinBlocks grp128.2.2 b4128
  have b4130 : edgeBlock 10 233 7 128 := by decide +kernel
  have b4131 : edgeBlock 10 233 8 0 := joinBlocks b4129 b4130
  have b4132 : edgeBlock 10 233 8 256 := by decide +kernel
  have b4133 : edgeBlock 10 233 9 0 := joinBlocks b4131 b4132
  have b4134 : passed 11 233 := fromEdges (by decide +kernel) b4133
  have b4135 : seedBlock 0 107 := seedFromChild b4134
  have b4136 : seedBlock 1 106 := joinBlocks grp128.2.1 b4135
  have b4137 : seedBlock 2 104 := joinBlocks grp128.1 b4136
  have b4138 : seedBlock 1 108 := by decide +kernel
  have b4139 : edgeBlock 10 239 3 0 := by decide +kernel
  have b4140 : edgeBlock 10 239 3 8 := by decide +kernel
  have b4141 : edgeBlock 10 239 4 0 := joinBlocks b4139 b4140
  have b4142 : edgeBlock 10 239 4 16 := by decide +kernel
  have b4143 : edgeBlock 10 239 5 0 := joinBlocks b4141 b4142
  have b4144 : edgeBlock 10 239 5 32 := by decide +kernel
  have b4145 : edgeBlock 10 239 6 0 := joinBlocks b4143 b4144
  have b4146 : edgeBlock 10 239 6 64 := by decide +kernel
  have b4147 : edgeBlock 10 239 7 0 := joinBlocks b4145 b4146
  have b4148 : edgeBlock 10 239 7 128 := by decide +kernel
  have b4149 : edgeBlock 10 239 8 0 := joinBlocks b4147 b4148
  have b4150 : edgeBlock 10 239 8 256 := by decide +kernel
  have b4151 : edgeBlock 10 239 9 0 := joinBlocks b4149 b4150
  have b4152 : passed 11 239 := fromEdges (by decide +kernel) b4151
  have b4153 : seedBlock 0 110 := seedFromChild b4152
  have b4154 : edgeBlock 10 241 5 0 := by decide +kernel
  have b4155 : edgeBlock 10 241 5 32 := by decide +kernel
  have b4156 : edgeBlock 10 241 6 0 := joinBlocks b4154 b4155
  have b4157 : edgeBlock 10 241 6 64 := by decide +kernel
  have b4158 : edgeBlock 10 241 7 0 := joinBlocks b4156 b4157
  have b4159 : edgeBlock 10 241 7 128 := by decide +kernel
  exact ⟨b4137, b4138, b4153, b4158, b4159⟩

set_option maxHeartbeats 0 in
private theorem grp130 : seedBlock 4 96 ∧ seedBlock 3 112 ∧ seedBlock 1 120 ∧ seedBlock 0 122 := by
  have b4160 : edgeBlock 10 241 8 0 := joinBlocks grp129.2.2.2.1 grp129.2.2.2.2
  have b4161 : edgeBlock 10 241 8 256 := by decide +kernel
  have b4162 : edgeBlock 10 241 9 0 := joinBlocks b4160 b4161
  have b4163 : passed 11 241 := fromEdges (by decide +kernel) b4162
  have b4164 : seedBlock 0 111 := seedFromChild b4163
  have b4165 : seedBlock 1 110 := joinBlocks grp129.2.2.1 b4164
  have b4166 : seedBlock 2 108 := joinBlocks grp129.2.1 b4165
  have b4167 : seedBlock 3 104 := joinBlocks grp129.1 b4166
  have b4168 : seedBlock 4 96 := joinBlocks grp127.2.1 b4167
  have b4169 : seedBlock 2 112 := by decide +kernel
  have b4170 : edgeBlock 10 251 5 0 := by decide +kernel
  have b4171 : edgeBlock 10 251 5 32 := by decide +kernel
  have b4172 : edgeBlock 10 251 6 0 := joinBlocks b4170 b4171
  have b4173 : edgeBlock 10 251 6 64 := by decide +kernel
  have b4174 : edgeBlock 10 251 7 0 := joinBlocks b4172 b4173
  have b4175 : edgeBlock 10 251 7 128 := by decide +kernel
  have b4176 : edgeBlock 10 251 8 0 := joinBlocks b4174 b4175
  have b4177 : edgeBlock 10 251 8 256 := by decide +kernel
  have b4178 : edgeBlock 10 251 9 0 := joinBlocks b4176 b4177
  have b4179 : passed 11 251 := fromEdges (by decide +kernel) b4178
  have b4180 : seedBlock 0 116 := seedFromChild b4179
  have b4181 : seedBlock 0 117 := by decide +kernel
  have b4182 : seedBlock 1 116 := joinBlocks b4180 b4181
  have b4183 : seedBlock 1 118 := by decide +kernel
  have b4184 : seedBlock 2 116 := joinBlocks b4182 b4183
  have b4185 : seedBlock 3 112 := joinBlocks b4169 b4184
  have b4186 : seedBlock 1 120 := by decide +kernel
  have b4187 : edgeBlock 10 263 7 0 := by decide +kernel
  have b4188 : edgeBlock 10 263 7 128 := by decide +kernel
  have b4189 : edgeBlock 10 263 8 0 := joinBlocks b4187 b4188
  have b4190 : passed 11 263 := fromEdges (by decide +kernel) b4189
  have b4191 : seedBlock 0 122 := seedFromChild b4190
  exact ⟨b4168, b4185, b4186, b4191⟩

set_option maxHeartbeats 0 in
private theorem grp131 : seedBlock 7 0 ∧ seedBlock 4 128 ∧ edgeBlock 10 307 4 0 ∧ edgeBlock 10 307 4 16 := by
  have b4192 : seedBlock 0 123 := by decide +kernel
  have b4193 : seedBlock 1 122 := joinBlocks grp130.2.2.2 b4192
  have b4194 : seedBlock 2 120 := joinBlocks grp130.2.2.1 b4193
  have b4195 : seedBlock 1 124 := by decide +kernel
  have b4196 : seedBlock 1 126 := by decide +kernel
  have b4197 : seedBlock 2 124 := joinBlocks b4195 b4196
  have b4198 : seedBlock 3 120 := joinBlocks b4194 b4197
  have b4199 : seedBlock 4 112 := joinBlocks grp130.2.1 b4198
  have b4200 : seedBlock 5 96 := joinBlocks grp130.1 b4199
  have b4201 : seedBlock 6 64 := joinBlocks grp127.1 b4200
  have b4202 : seedBlock 7 0 := joinBlocks grp115.1 b4201
  have b4203 : seedBlock 1 128 := by decide +kernel
  have b4204 : seedBlock 1 130 := by decide +kernel
  have b4205 : seedBlock 2 128 := joinBlocks b4203 b4204
  have b4206 : edgeBlock 10 283 6 0 := by decide +kernel
  have b4207 : edgeBlock 10 283 6 64 := by decide +kernel
  have b4208 : edgeBlock 10 283 7 0 := joinBlocks b4206 b4207
  have b4209 : edgeBlock 10 283 7 128 := by decide +kernel
  have b4210 : edgeBlock 10 283 8 0 := joinBlocks b4208 b4209
  have b4211 : passed 11 283 := fromEdges (by decide +kernel) b4210
  have b4212 : seedBlock 0 132 := seedFromChild b4211
  have b4213 : seedBlock 0 133 := by decide +kernel
  have b4214 : seedBlock 1 132 := joinBlocks b4212 b4213
  have b4215 : seedBlock 1 134 := by decide +kernel
  have b4216 : seedBlock 2 132 := joinBlocks b4214 b4215
  have b4217 : seedBlock 3 128 := joinBlocks b4205 b4216
  have b4218 : seedBlock 3 136 := by decide +kernel
  have b4219 : seedBlock 4 128 := joinBlocks b4217 b4218
  have b4220 : edgeBlock 10 307 3 0 := by decide +kernel
  have b4221 : edgeBlock 10 307 3 8 := by decide +kernel
  have b4222 : edgeBlock 10 307 4 0 := joinBlocks b4220 b4221
  have b4223 : edgeBlock 10 307 4 16 := by decide +kernel
  exact ⟨b4202, b4219, b4222, b4223⟩

set_option maxHeartbeats 0 in
private theorem grp132 : seedBlock 2 144 ∧ seedBlock 1 148 := by
  have b4224 : edgeBlock 10 307 5 0 := joinBlocks grp131.2.2.1 grp131.2.2.2
  have b4225 : edgeBlock 10 307 5 32 := by decide +kernel
  have b4226 : edgeBlock 10 307 6 0 := joinBlocks b4224 b4225
  have b4227 : edgeBlock 10 307 6 64 := by decide +kernel
  have b4228 : edgeBlock 10 307 7 0 := joinBlocks b4226 b4227
  have b4229 : edgeBlock 10 307 7 128 := by decide +kernel
  have b4230 : edgeBlock 10 307 8 0 := joinBlocks b4228 b4229
  have b4231 : passed 11 307 := fromEdges (by decide +kernel) b4230
  have b4232 : seedBlock 0 144 := seedFromChild b4231
  have b4233 : seedBlock 0 145 := by decide +kernel
  have b4234 : seedBlock 1 144 := joinBlocks b4232 b4233
  have b4235 : seedBlock 0 146 := by decide +kernel
  have b4236 : edgeBlock 10 313 7 0 := by decide +kernel
  have b4237 : edgeBlock 10 313 7 128 := by decide +kernel
  have b4238 : edgeBlock 10 313 8 0 := joinBlocks b4236 b4237
  have b4239 : passed 11 313 := fromEdges (by decide +kernel) b4238
  have b4240 : seedBlock 0 147 := seedFromChild b4239
  have b4241 : seedBlock 1 146 := joinBlocks b4235 b4240
  have b4242 : seedBlock 2 144 := joinBlocks b4234 b4241
  have b4243 : seedBlock 0 148 := by decide +kernel
  have b4244 : edgeBlock 10 317 4 0 := by decide +kernel
  have b4245 : edgeBlock 10 317 4 16 := by decide +kernel
  have b4246 : edgeBlock 10 317 5 0 := joinBlocks b4244 b4245
  have b4247 : edgeBlock 10 317 5 32 := by decide +kernel
  have b4248 : edgeBlock 10 317 6 0 := joinBlocks b4246 b4247
  have b4249 : edgeBlock 10 317 6 64 := by decide +kernel
  have b4250 : edgeBlock 10 317 7 0 := joinBlocks b4248 b4249
  have b4251 : edgeBlock 10 317 7 128 := by decide +kernel
  have b4252 : edgeBlock 10 317 8 0 := joinBlocks b4250 b4251
  have b4253 : passed 11 317 := fromEdges (by decide +kernel) b4252
  have b4254 : seedBlock 0 149 := seedFromChild b4253
  have b4255 : seedBlock 1 148 := joinBlocks b4243 b4254
  exact ⟨b4242, b4255⟩

set_option maxHeartbeats 0 in
private theorem grp133 : seedBlock 5 128 ∧ seedBlock 2 160 ∧ seedBlock 2 164 := by
  have b4256 : seedBlock 1 150 := by decide +kernel
  have b4257 : seedBlock 2 148 := joinBlocks grp132.2 b4256
  have b4258 : seedBlock 3 144 := joinBlocks grp132.1 b4257
  have b4259 : seedBlock 2 152 := by decide +kernel
  have b4260 : seedBlock 1 156 := by decide +kernel
  have b4261 : seedBlock 1 158 := by decide +kernel
  have b4262 : seedBlock 2 156 := joinBlocks b4260 b4261
  have b4263 : seedBlock 3 152 := joinBlocks b4259 b4262
  have b4264 : seedBlock 4 144 := joinBlocks b4258 b4263
  have b4265 : seedBlock 5 128 := joinBlocks grp131.2.1 b4264
  have b4266 : seedBlock 2 160 := by decide +kernel
  have b4267 : edgeBlock 10 347 1 0 := by decide +kernel
  have b4268 : edgeBlock 10 347 1 2 := by decide +kernel
  have b4269 : edgeBlock 10 347 2 0 := joinBlocks b4267 b4268
  have b4270 : edgeBlock 10 347 2 4 := by decide +kernel
  have b4271 : edgeBlock 10 347 3 0 := joinBlocks b4269 b4270
  have b4272 : edgeBlock 10 347 3 8 := by decide +kernel
  have b4273 : edgeBlock 10 347 4 0 := joinBlocks b4271 b4272
  have b4274 : edgeBlock 10 347 4 16 := by decide +kernel
  have b4275 : edgeBlock 10 347 5 0 := joinBlocks b4273 b4274
  have b4276 : edgeBlock 10 347 5 32 := by decide +kernel
  have b4277 : edgeBlock 10 347 6 0 := joinBlocks b4275 b4276
  have b4278 : edgeBlock 10 347 6 64 := by decide +kernel
  have b4279 : edgeBlock 10 347 7 0 := joinBlocks b4277 b4278
  have b4280 : edgeBlock 10 347 7 128 := by decide +kernel
  have b4281 : edgeBlock 10 347 8 0 := joinBlocks b4279 b4280
  have b4282 : passed 11 347 := fromEdges (by decide +kernel) b4281
  have b4283 : seedBlock 0 164 := seedFromChild b4282
  have b4284 : seedBlock 0 165 := by decide +kernel
  have b4285 : seedBlock 1 164 := joinBlocks b4283 b4284
  have b4286 : seedBlock 1 166 := by decide +kernel
  have b4287 : seedBlock 2 164 := joinBlocks b4285 b4286
  exact ⟨b4265, b4266, b4287⟩

set_option maxHeartbeats 0 in
private theorem grp134 : seedBlock 4 160 ∧ seedBlock 2 176 ∧ edgeBlock 10 379 4 0 ∧ edgeBlock 10 379 4 16 := by
  have b4288 : seedBlock 3 160 := joinBlocks grp133.2.1 grp133.2.2
  have b4289 : seedBlock 1 168 := by decide +kernel
  have b4290 : edgeBlock 10 359 1 0 := by decide +kernel
  have b4291 : edgeBlock 10 359 1 2 := by decide +kernel
  have b4292 : edgeBlock 10 359 2 0 := joinBlocks b4290 b4291
  have b4293 : edgeBlock 10 359 2 4 := by decide +kernel
  have b4294 : edgeBlock 10 359 3 0 := joinBlocks b4292 b4293
  have b4295 : edgeBlock 10 359 3 8 := by decide +kernel
  have b4296 : edgeBlock 10 359 4 0 := joinBlocks b4294 b4295
  have b4297 : edgeBlock 10 359 4 16 := by decide +kernel
  have b4298 : edgeBlock 10 359 5 0 := joinBlocks b4296 b4297
  have b4299 : edgeBlock 10 359 5 32 := by decide +kernel
  have b4300 : edgeBlock 10 359 6 0 := joinBlocks b4298 b4299
  have b4301 : edgeBlock 10 359 6 64 := by decide +kernel
  have b4302 : edgeBlock 10 359 7 0 := joinBlocks b4300 b4301
  have b4303 : edgeBlock 10 359 7 128 := by decide +kernel
  have b4304 : edgeBlock 10 359 8 0 := joinBlocks b4302 b4303
  have b4305 : passed 11 359 := fromEdges (by decide +kernel) b4304
  have b4306 : seedBlock 0 170 := seedFromChild b4305
  have b4307 : seedBlock 0 171 := by decide +kernel
  have b4308 : seedBlock 1 170 := joinBlocks b4306 b4307
  have b4309 : seedBlock 2 168 := joinBlocks b4289 b4308
  have b4310 : seedBlock 2 172 := by decide +kernel
  have b4311 : seedBlock 3 168 := joinBlocks b4309 b4310
  have b4312 : seedBlock 4 160 := joinBlocks b4288 b4311
  have b4313 : seedBlock 2 176 := by decide +kernel
  have b4314 : edgeBlock 10 379 2 0 := by decide +kernel
  have b4315 : edgeBlock 10 379 2 4 := by decide +kernel
  have b4316 : edgeBlock 10 379 3 0 := joinBlocks b4314 b4315
  have b4317 : edgeBlock 10 379 3 8 := by decide +kernel
  have b4318 : edgeBlock 10 379 4 0 := joinBlocks b4316 b4317
  have b4319 : edgeBlock 10 379 4 16 := by decide +kernel
  exact ⟨b4312, b4313, b4318, b4319⟩

set_option maxHeartbeats 0 in
private theorem grp135 : seedBlock 3 176 ∧ seedBlock 0 184 ∧ edgeBlock 10 389 1 0 := by
  have b4320 : edgeBlock 10 379 5 0 := joinBlocks grp134.2.2.1 grp134.2.2.2
  have b4321 : edgeBlock 10 379 5 32 := by decide +kernel
  have b4322 : edgeBlock 10 379 6 0 := joinBlocks b4320 b4321
  have b4323 : edgeBlock 10 379 6 64 := by decide +kernel
  have b4324 : edgeBlock 10 379 7 0 := joinBlocks b4322 b4323
  have b4325 : edgeBlock 10 379 7 128 := by decide +kernel
  have b4326 : edgeBlock 10 379 8 0 := joinBlocks b4324 b4325
  have b4327 : passed 11 379 := fromEdges (by decide +kernel) b4326
  have b4328 : seedBlock 0 180 := seedFromChild b4327
  have b4329 : seedBlock 0 181 := by decide +kernel
  have b4330 : seedBlock 1 180 := joinBlocks b4328 b4329
  have b4331 : edgeBlock 10 383 6 0 := by decide +kernel
  have b4332 : edgeBlock 10 383 6 64 := by decide +kernel
  have b4333 : edgeBlock 10 383 7 0 := joinBlocks b4331 b4332
  have b4334 : edgeBlock 10 383 7 128 := by decide +kernel
  have b4335 : edgeBlock 10 383 8 0 := joinBlocks b4333 b4334
  have b4336 : passed 11 383 := fromEdges (by decide +kernel) b4335
  have b4337 : seedBlock 0 182 := seedFromChild b4336
  have b4338 : seedBlock 0 183 := by decide +kernel
  have b4339 : seedBlock 1 182 := joinBlocks b4337 b4338
  have b4340 : seedBlock 2 180 := joinBlocks b4330 b4339
  have b4341 : seedBlock 3 176 := joinBlocks grp134.2.1 b4340
  have b4342 : seedBlock 0 184 := by decide +kernel
  have b4343 : edgeBlock 9 1231 6 0 := by decide +kernel
  have b4344 : edgeBlock 9 1231 6 64 := by decide +kernel
  have b4345 : edgeBlock 9 1231 7 0 := joinBlocks b4343 b4344
  have b4346 : edgeBlock 9 1231 7 128 := by decide +kernel
  have b4347 : edgeBlock 9 1231 8 0 := joinBlocks b4345 b4346
  have b4348 : passed 10 1231 := fromEdges (by decide +kernel) b4347
  have b4349 : edgeBlock 10 389 0 0 := fromChild (p := 1231) (by decide +kernel) b4348
  have b4350 : edgeBlock 10 389 0 1 := by decide +kernel
  have b4351 : edgeBlock 10 389 1 0 := joinBlocks b4349 b4350
  exact ⟨b4341, b4342, b4351⟩

set_option maxHeartbeats 0 in
private theorem grp136 : seedBlock 6 128 ∧ seedBlock 3 192 ∧ edgeBlock 10 419 7 0 := by
  have b4352 : edgeBlock 10 389 1 2 := by decide +kernel
  have b4353 : edgeBlock 10 389 2 0 := joinBlocks grp135.2.2 b4352
  have b4354 : edgeBlock 10 389 2 4 := by decide +kernel
  have b4355 : edgeBlock 10 389 3 0 := joinBlocks b4353 b4354
  have b4356 : edgeBlock 10 389 3 8 := by decide +kernel
  have b4357 : edgeBlock 10 389 4 0 := joinBlocks b4355 b4356
  have b4358 : edgeBlock 10 389 4 16 := by decide +kernel
  have b4359 : edgeBlock 10 389 5 0 := joinBlocks b4357 b4358
  have b4360 : edgeBlock 10 389 5 32 := by decide +kernel
  have b4361 : edgeBlock 10 389 6 0 := joinBlocks b4359 b4360
  have b4362 : edgeBlock 10 389 6 64 := by decide +kernel
  have b4363 : edgeBlock 10 389 7 0 := joinBlocks b4361 b4362
  have b4364 : edgeBlock 10 389 7 128 := by decide +kernel
  have b4365 : edgeBlock 10 389 8 0 := joinBlocks b4363 b4364
  have b4366 : passed 11 389 := fromEdges (by decide +kernel) b4365
  have b4367 : seedBlock 0 185 := seedFromChild b4366
  have b4368 : seedBlock 1 184 := joinBlocks grp135.2.1 b4367
  have b4369 : seedBlock 1 186 := by decide +kernel
  have b4370 : seedBlock 2 184 := joinBlocks b4368 b4369
  have b4371 : seedBlock 2 188 := by decide +kernel
  have b4372 : seedBlock 3 184 := joinBlocks b4370 b4371
  have b4373 : seedBlock 4 176 := joinBlocks grp135.1 b4372
  have b4374 : seedBlock 5 160 := joinBlocks grp134.1 b4373
  have b4375 : seedBlock 6 128 := joinBlocks grp133.1 b4374
  have b4376 : seedBlock 3 192 := by decide +kernel
  have b4377 : edgeBlock 10 419 4 0 := by decide +kernel
  have b4378 : edgeBlock 10 419 4 16 := by decide +kernel
  have b4379 : edgeBlock 10 419 5 0 := joinBlocks b4377 b4378
  have b4380 : edgeBlock 10 419 5 32 := by decide +kernel
  have b4381 : edgeBlock 10 419 6 0 := joinBlocks b4379 b4380
  have b4382 : edgeBlock 10 419 6 64 := by decide +kernel
  have b4383 : edgeBlock 10 419 7 0 := joinBlocks b4381 b4382
  exact ⟨b4375, b4376, b4383⟩

set_option maxHeartbeats 0 in
private theorem grp137 : seedBlock 5 192 ∧ seedBlock 5 224 := by
  have b4384 : edgeBlock 10 419 7 128 := by decide +kernel
  have b4385 : edgeBlock 10 419 8 0 := joinBlocks grp136.2.2 b4384
  have b4386 : passed 11 419 := fromEdges (by decide +kernel) b4385
  have b4387 : seedBlock 0 200 := seedFromChild b4386
  have b4388 : seedBlock 0 201 := by decide +kernel
  have b4389 : seedBlock 1 200 := joinBlocks b4387 b4388
  have b4390 : seedBlock 1 202 := by decide +kernel
  have b4391 : seedBlock 2 200 := joinBlocks b4389 b4390
  have b4392 : seedBlock 2 204 := by decide +kernel
  have b4393 : seedBlock 3 200 := joinBlocks b4391 b4392
  have b4394 : seedBlock 4 192 := joinBlocks grp136.2.1 b4393
  have b4395 : seedBlock 2 208 := by decide +kernel
  have b4396 : seedBlock 1 212 := by decide +kernel
  have b4397 : seedBlock 1 214 := by decide +kernel
  have b4398 : seedBlock 2 212 := joinBlocks b4396 b4397
  have b4399 : seedBlock 3 208 := joinBlocks b4395 b4398
  have b4400 : seedBlock 2 216 := by decide +kernel
  have b4401 : seedBlock 2 220 := by decide +kernel
  have b4402 : seedBlock 3 216 := joinBlocks b4400 b4401
  have b4403 : seedBlock 4 208 := joinBlocks b4399 b4402
  have b4404 : seedBlock 5 192 := joinBlocks b4394 b4403
  have b4405 : seedBlock 3 224 := by decide +kernel
  have b4406 : seedBlock 3 232 := by decide +kernel
  have b4407 : seedBlock 4 224 := joinBlocks b4405 b4406
  have b4408 : seedBlock 1 240 := by decide +kernel
  have b4409 : seedBlock 1 242 := by decide +kernel
  have b4410 : seedBlock 2 240 := joinBlocks b4408 b4409
  have b4411 : seedBlock 2 244 := by decide +kernel
  have b4412 : seedBlock 3 240 := joinBlocks b4410 b4411
  have b4413 : seedBlock 3 248 := by decide +kernel
  have b4414 : seedBlock 4 240 := joinBlocks b4412 b4413
  have b4415 : seedBlock 5 224 := joinBlocks b4407 b4414
  exact ⟨b4404, b4415⟩

set_option maxHeartbeats 0 in
private theorem grp138 : seedBlock 8 0 ∧ seedBlock 5 256 ∧ seedBlock 3 288 ∧ seedBlock 3 296 := by
  have b4416 : seedBlock 6 192 := joinBlocks grp137.1 grp137.2
  have b4417 : seedBlock 7 128 := joinBlocks grp136.1 b4416
  have b4418 : seedBlock 8 0 := joinBlocks grp131.1 b4417
  have b4419 : seedBlock 3 256 := by decide +kernel
  have b4420 : seedBlock 2 264 := by decide +kernel
  have b4421 : seedBlock 2 268 := by decide +kernel
  have b4422 : seedBlock 3 264 := joinBlocks b4420 b4421
  have b4423 : seedBlock 4 256 := joinBlocks b4419 b4422
  have b4424 : seedBlock 1 272 := by decide +kernel
  have b4425 : seedBlock 1 274 := by decide +kernel
  have b4426 : seedBlock 2 272 := joinBlocks b4424 b4425
  have b4427 : seedBlock 2 276 := by decide +kernel
  have b4428 : seedBlock 3 272 := joinBlocks b4426 b4427
  have b4429 : seedBlock 3 280 := by decide +kernel
  have b4430 : seedBlock 4 272 := joinBlocks b4428 b4429
  have b4431 : seedBlock 5 256 := joinBlocks b4423 b4430
  have b4432 : seedBlock 1 288 := by decide +kernel
  have b4433 : seedBlock 0 290 := by decide +kernel
  have b4434 : edgeBlock 10 601 6 0 := by decide +kernel
  have b4435 : edgeBlock 10 601 6 64 := by decide +kernel
  have b4436 : edgeBlock 10 601 7 0 := joinBlocks b4434 b4435
  have b4437 : passed 11 601 := fromEdges (by decide +kernel) b4436
  have b4438 : seedBlock 0 291 := seedFromChild b4437
  have b4439 : seedBlock 1 290 := joinBlocks b4433 b4438
  have b4440 : seedBlock 2 288 := joinBlocks b4432 b4439
  have b4441 : seedBlock 2 292 := by decide +kernel
  have b4442 : seedBlock 3 288 := joinBlocks b4440 b4441
  have b4443 : seedBlock 1 296 := by decide +kernel
  have b4444 : seedBlock 1 298 := by decide +kernel
  have b4445 : seedBlock 2 296 := joinBlocks b4443 b4444
  have b4446 : seedBlock 2 300 := by decide +kernel
  have b4447 : seedBlock 3 296 := joinBlocks b4445 b4446
  exact ⟨b4418, b4431, b4442, b4447⟩

set_option maxHeartbeats 0 in
private theorem grp139 : seedBlock 7 256 ∧ seedBlock 3 384 ∧ seedBlock 3 392 := by
  have b4448 : seedBlock 4 288 := joinBlocks grp138.2.2.1 grp138.2.2.2
  have b4449 : seedBlock 2 304 := by decide +kernel
  have b4450 : seedBlock 2 308 := by decide +kernel
  have b4451 : seedBlock 3 304 := joinBlocks b4449 b4450
  have b4452 : seedBlock 2 312 := by decide +kernel
  have b4453 : seedBlock 2 316 := by decide +kernel
  have b4454 : seedBlock 3 312 := joinBlocks b4452 b4453
  have b4455 : seedBlock 4 304 := joinBlocks b4451 b4454
  have b4456 : seedBlock 5 288 := joinBlocks b4448 b4455
  have b4457 : seedBlock 6 256 := joinBlocks grp138.2.1 b4456
  have b4458 : seedBlock 2 320 := by decide +kernel
  have b4459 : seedBlock 2 324 := by decide +kernel
  have b4460 : seedBlock 3 320 := joinBlocks b4458 b4459
  have b4461 : seedBlock 3 328 := by decide +kernel
  have b4462 : seedBlock 4 320 := joinBlocks b4460 b4461
  have b4463 : seedBlock 3 336 := by decide +kernel
  have b4464 : seedBlock 3 344 := by decide +kernel
  have b4465 : seedBlock 4 336 := joinBlocks b4463 b4464
  have b4466 : seedBlock 5 320 := joinBlocks b4462 b4465
  have b4467 : seedBlock 3 352 := by decide +kernel
  have b4468 : seedBlock 3 360 := by decide +kernel
  have b4469 : seedBlock 4 352 := joinBlocks b4467 b4468
  have b4470 : seedBlock 3 368 := by decide +kernel
  have b4471 : seedBlock 3 376 := by decide +kernel
  have b4472 : seedBlock 4 368 := joinBlocks b4470 b4471
  have b4473 : seedBlock 5 352 := joinBlocks b4469 b4472
  have b4474 : seedBlock 6 320 := joinBlocks b4466 b4473
  have b4475 : seedBlock 7 256 := joinBlocks b4457 b4474
  have b4476 : seedBlock 2 384 := by decide +kernel
  have b4477 : seedBlock 2 388 := by decide +kernel
  have b4478 : seedBlock 3 384 := joinBlocks b4476 b4477
  have b4479 : seedBlock 3 392 := by decide +kernel
  exact ⟨b4475, b4478, b4479⟩

set_option maxHeartbeats 0 in
private theorem grp140 : seedBlock 9 0 ∧ seedBlock 6 512 := by
  have b4480 : seedBlock 4 384 := joinBlocks grp139.2.1 grp139.2.2
  have b4481 : seedBlock 2 400 := by decide +kernel
  have b4482 : seedBlock 2 404 := by decide +kernel
  have b4483 : seedBlock 3 400 := joinBlocks b4481 b4482
  have b4484 : seedBlock 3 408 := by decide +kernel
  have b4485 : seedBlock 4 400 := joinBlocks b4483 b4484
  have b4486 : seedBlock 5 384 := joinBlocks b4480 b4485
  have b4487 : seedBlock 3 416 := by decide +kernel
  have b4488 : seedBlock 3 424 := by decide +kernel
  have b4489 : seedBlock 4 416 := joinBlocks b4487 b4488
  have b4490 : seedBlock 4 432 := by decide +kernel
  have b4491 : seedBlock 5 416 := joinBlocks b4489 b4490
  have b4492 : seedBlock 6 384 := joinBlocks b4486 b4491
  have b4493 : seedBlock 4 448 := by decide +kernel
  have b4494 : seedBlock 4 464 := by decide +kernel
  have b4495 : seedBlock 5 448 := joinBlocks b4493 b4494
  have b4496 : seedBlock 4 480 := by decide +kernel
  have b4497 : seedBlock 3 496 := by decide +kernel
  have b4498 : seedBlock 3 504 := by decide +kernel
  have b4499 : seedBlock 4 496 := joinBlocks b4497 b4498
  have b4500 : seedBlock 5 480 := joinBlocks b4496 b4499
  have b4501 : seedBlock 6 448 := joinBlocks b4495 b4500
  have b4502 : seedBlock 7 384 := joinBlocks b4492 b4501
  have b4503 : seedBlock 8 256 := joinBlocks grp139.1 b4502
  have b4504 : seedBlock 9 0 := joinBlocks grp138.1 b4503
  have b4505 : seedBlock 4 512 := by decide +kernel
  have b4506 : seedBlock 4 528 := by decide +kernel
  have b4507 : seedBlock 5 512 := joinBlocks b4505 b4506
  have b4508 : seedBlock 4 544 := by decide +kernel
  have b4509 : seedBlock 4 560 := by decide +kernel
  have b4510 : seedBlock 5 544 := joinBlocks b4508 b4509
  have b4511 : seedBlock 6 512 := joinBlocks b4507 b4510
  exact ⟨b4504, b4511⟩

set_option maxHeartbeats 0 in
private theorem grp141 : seedBlock 8 512 ∧ seedBlock 6 768 ∧ seedBlock 6 832 := by
  have b4512 : seedBlock 4 576 := by decide +kernel
  have b4513 : seedBlock 4 592 := by decide +kernel
  have b4514 : seedBlock 5 576 := joinBlocks b4512 b4513
  have b4515 : seedBlock 4 608 := by decide +kernel
  have b4516 : seedBlock 4 624 := by decide +kernel
  have b4517 : seedBlock 5 608 := joinBlocks b4515 b4516
  have b4518 : seedBlock 6 576 := joinBlocks b4514 b4517
  have b4519 : seedBlock 7 512 := joinBlocks grp140.2 b4518
  have b4520 : seedBlock 4 640 := by decide +kernel
  have b4521 : seedBlock 4 656 := by decide +kernel
  have b4522 : seedBlock 5 640 := joinBlocks b4520 b4521
  have b4523 : seedBlock 4 672 := by decide +kernel
  have b4524 : seedBlock 4 688 := by decide +kernel
  have b4525 : seedBlock 5 672 := joinBlocks b4523 b4524
  have b4526 : seedBlock 6 640 := joinBlocks b4522 b4525
  have b4527 : seedBlock 4 704 := by decide +kernel
  have b4528 : seedBlock 4 720 := by decide +kernel
  have b4529 : seedBlock 5 704 := joinBlocks b4527 b4528
  have b4530 : seedBlock 5 736 := by decide +kernel
  have b4531 : seedBlock 6 704 := joinBlocks b4529 b4530
  have b4532 : seedBlock 7 640 := joinBlocks b4526 b4531
  have b4533 : seedBlock 8 512 := joinBlocks b4519 b4532
  have b4534 : seedBlock 4 768 := by decide +kernel
  have b4535 : seedBlock 4 784 := by decide +kernel
  have b4536 : seedBlock 5 768 := joinBlocks b4534 b4535
  have b4537 : seedBlock 4 800 := by decide +kernel
  have b4538 : seedBlock 4 816 := by decide +kernel
  have b4539 : seedBlock 5 800 := joinBlocks b4537 b4538
  have b4540 : seedBlock 6 768 := joinBlocks b4536 b4539
  have b4541 : seedBlock 5 832 := by decide +kernel
  have b4542 : seedBlock 5 864 := by decide +kernel
  have b4543 : seedBlock 6 832 := joinBlocks b4541 b4542
  exact ⟨b4533, b4540, b4543⟩

set_option maxHeartbeats 0 in
private theorem grp142 : seedBlock 10 0 ∧ seedBlock 8 1024 ∧ seedBlock 7 1280 ∧ seedBlock 6 1408 := by
  have b4544 : seedBlock 7 768 := joinBlocks grp141.2.1 grp141.2.2
  have b4545 : seedBlock 5 896 := by decide +kernel
  have b4546 : seedBlock 5 928 := by decide +kernel
  have b4547 : seedBlock 6 896 := joinBlocks b4545 b4546
  have b4548 : seedBlock 5 960 := by decide +kernel
  have b4549 : seedBlock 5 992 := by decide +kernel
  have b4550 : seedBlock 6 960 := joinBlocks b4548 b4549
  have b4551 : seedBlock 7 896 := joinBlocks b4547 b4550
  have b4552 : seedBlock 8 768 := joinBlocks b4544 b4551
  have b4553 : seedBlock 9 512 := joinBlocks grp141.1 b4552
  have b4554 : seedBlock 10 0 := joinBlocks grp140.1 b4553
  have b4555 : seedBlock 5 1024 := by decide +kernel
  have b4556 : seedBlock 5 1056 := by decide +kernel
  have b4557 : seedBlock 6 1024 := joinBlocks b4555 b4556
  have b4558 : seedBlock 5 1088 := by decide +kernel
  have b4559 : seedBlock 5 1120 := by decide +kernel
  have b4560 : seedBlock 6 1088 := joinBlocks b4558 b4559
  have b4561 : seedBlock 7 1024 := joinBlocks b4557 b4560
  have b4562 : seedBlock 5 1152 := by decide +kernel
  have b4563 : seedBlock 5 1184 := by decide +kernel
  have b4564 : seedBlock 6 1152 := joinBlocks b4562 b4563
  have b4565 : seedBlock 6 1216 := by decide +kernel
  have b4566 : seedBlock 7 1152 := joinBlocks b4564 b4565
  have b4567 : seedBlock 8 1024 := joinBlocks b4561 b4566
  have b4568 : seedBlock 5 1280 := by decide +kernel
  have b4569 : seedBlock 5 1312 := by decide +kernel
  have b4570 : seedBlock 6 1280 := joinBlocks b4568 b4569
  have b4571 : seedBlock 5 1344 := by decide +kernel
  have b4572 : seedBlock 5 1376 := by decide +kernel
  have b4573 : seedBlock 6 1344 := joinBlocks b4571 b4572
  have b4574 : seedBlock 7 1280 := joinBlocks b4570 b4573
  have b4575 : seedBlock 6 1408 := by decide +kernel
  exact ⟨b4554, b4567, b4574, b4575⟩

set_option maxHeartbeats 0 in
private theorem grp143 : seedBlock 11 0 ∧ seedBlock 10 2048 ∧ seedBlock 7 3072 ∧ seedBlock 7 3200 := by
  have b4576 : seedBlock 6 1472 := by decide +kernel
  have b4577 : seedBlock 7 1408 := joinBlocks grp142.2.2.2 b4576
  have b4578 : seedBlock 8 1280 := joinBlocks grp142.2.2.1 b4577
  have b4579 : seedBlock 9 1024 := joinBlocks grp142.2.1 b4578
  have b4580 : seedBlock 6 1536 := by decide +kernel
  have b4581 : seedBlock 6 1600 := by decide +kernel
  have b4582 : seedBlock 7 1536 := joinBlocks b4580 b4581
  have b4583 : seedBlock 7 1664 := by decide +kernel
  have b4584 : seedBlock 8 1536 := joinBlocks b4582 b4583
  have b4585 : seedBlock 7 1792 := by decide +kernel
  have b4586 : seedBlock 7 1920 := by decide +kernel
  have b4587 : seedBlock 8 1792 := joinBlocks b4585 b4586
  have b4588 : seedBlock 9 1536 := joinBlocks b4584 b4587
  have b4589 : seedBlock 10 1024 := joinBlocks b4579 b4588
  have b4590 : seedBlock 11 0 := joinBlocks grp142.1 b4589
  have b4591 : seedBlock 7 2048 := by decide +kernel
  have b4592 : seedBlock 7 2176 := by decide +kernel
  have b4593 : seedBlock 8 2048 := joinBlocks b4591 b4592
  have b4594 : seedBlock 7 2304 := by decide +kernel
  have b4595 : seedBlock 7 2432 := by decide +kernel
  have b4596 : seedBlock 8 2304 := joinBlocks b4594 b4595
  have b4597 : seedBlock 9 2048 := joinBlocks b4593 b4596
  have b4598 : seedBlock 7 2560 := by decide +kernel
  have b4599 : seedBlock 7 2688 := by decide +kernel
  have b4600 : seedBlock 8 2560 := joinBlocks b4598 b4599
  have b4601 : seedBlock 7 2816 := by decide +kernel
  have b4602 : seedBlock 7 2944 := by decide +kernel
  have b4603 : seedBlock 8 2816 := joinBlocks b4601 b4602
  have b4604 : seedBlock 9 2560 := joinBlocks b4600 b4603
  have b4605 : seedBlock 10 2048 := joinBlocks b4597 b4604
  have b4606 : seedBlock 7 3072 := by decide +kernel
  have b4607 : seedBlock 7 3200 := by decide +kernel
  exact ⟨b4590, b4605, b4606, b4607⟩

set_option maxHeartbeats 0 in
private theorem grp144 : seedBlock 12 0 ∧ seedBlock 12 4096 := by
  have b4608 : seedBlock 8 3072 := joinBlocks grp143.2.2.1 grp143.2.2.2
  have b4609 : seedBlock 8 3328 := by decide +kernel
  have b4610 : seedBlock 9 3072 := joinBlocks b4608 b4609
  have b4611 : seedBlock 8 3584 := by decide +kernel
  have b4612 : seedBlock 8 3840 := by decide +kernel
  have b4613 : seedBlock 9 3584 := joinBlocks b4611 b4612
  have b4614 : seedBlock 10 3072 := joinBlocks b4610 b4613
  have b4615 : seedBlock 11 2048 := joinBlocks grp143.2.1 b4614
  have b4616 : seedBlock 12 0 := joinBlocks grp143.1 b4615
  have b4617 : seedBlock 8 4096 := by decide +kernel
  have b4618 : seedBlock 8 4352 := by decide +kernel
  have b4619 : seedBlock 9 4096 := joinBlocks b4617 b4618
  have b4620 : seedBlock 8 4608 := by decide +kernel
  have b4621 : seedBlock 8 4864 := by decide +kernel
  have b4622 : seedBlock 9 4608 := joinBlocks b4620 b4621
  have b4623 : seedBlock 10 4096 := joinBlocks b4619 b4622
  have b4624 : seedBlock 8 5120 := by decide +kernel
  have b4625 : seedBlock 8 5376 := by decide +kernel
  have b4626 : seedBlock 9 5120 := joinBlocks b4624 b4625
  have b4627 : seedBlock 8 5632 := by decide +kernel
  have b4628 : seedBlock 8 5888 := by decide +kernel
  have b4629 : seedBlock 9 5632 := joinBlocks b4627 b4628
  have b4630 : seedBlock 10 5120 := joinBlocks b4626 b4629
  have b4631 : seedBlock 11 4096 := joinBlocks b4623 b4630
  have b4632 : seedBlock 9 6144 := by decide +kernel
  have b4633 : seedBlock 9 6656 := by decide +kernel
  have b4634 : seedBlock 10 6144 := joinBlocks b4632 b4633
  have b4635 : seedBlock 9 7168 := by decide +kernel
  have b4636 : seedBlock 9 7680 := by decide +kernel
  have b4637 : seedBlock 10 7168 := joinBlocks b4635 b4636
  have b4638 : seedBlock 11 6144 := joinBlocks b4634 b4637
  have b4639 : seedBlock 12 4096 := joinBlocks b4631 b4638
  exact ⟨b4616, b4639⟩

set_option maxHeartbeats 0 in
private theorem grp145 : seedBlock 14 0 := by
  have b4640 : seedBlock 13 0 := joinBlocks grp144.1 grp144.2
  have b4641 : seedBlock 9 8192 := by decide +kernel
  have b4642 : seedBlock 9 8704 := by decide +kernel
  have b4643 : seedBlock 10 8192 := joinBlocks b4641 b4642
  have b4644 : seedBlock 9 9216 := by decide +kernel
  have b4645 : seedBlock 9 9728 := by decide +kernel
  have b4646 : seedBlock 10 9216 := joinBlocks b4644 b4645
  have b4647 : seedBlock 11 8192 := joinBlocks b4643 b4646
  have b4648 : seedBlock 9 10240 := by decide +kernel
  have b4649 : seedBlock 9 10752 := by decide +kernel
  have b4650 : seedBlock 10 10240 := joinBlocks b4648 b4649
  have b4651 : seedBlock 9 11264 := by decide +kernel
  have b4652 : seedBlock 9 11776 := by decide +kernel
  have b4653 : seedBlock 10 11264 := joinBlocks b4651 b4652
  have b4654 : seedBlock 11 10240 := joinBlocks b4650 b4653
  have b4655 : seedBlock 12 8192 := joinBlocks b4647 b4654
  have b4656 : seedBlock 9 12288 := by decide +kernel
  have b4657 : seedBlock 9 12800 := by decide +kernel
  have b4658 : seedBlock 10 12288 := joinBlocks b4656 b4657
  have b4659 : seedBlock 10 13312 := by decide +kernel
  have b4660 : seedBlock 11 12288 := joinBlocks b4658 b4659
  have b4661 : seedBlock 10 14336 := by decide +kernel
  have b4662 : seedBlock 10 15360 := by decide +kernel
  have b4663 : seedBlock 11 14336 := joinBlocks b4661 b4662
  have b4664 : seedBlock 12 12288 := joinBlocks b4660 b4663
  have b4665 : seedBlock 13 8192 := joinBlocks b4655 b4664
  have b4666 : seedBlock 14 0 := joinBlocks b4640 b4665
  exact b4666

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cap 11) : passed 11 q :=
  seed_of_blocks grp145 q hp ho lo hi

end A235146Index12

namespace A235146Index12
open A235146Bridge A235146Chain OMA.S_oeis_a235146

theorem smaller_preperiod {k : ℕ} (hk : k < 114971972953) : A235145 k ≤ 11 := by
  apply preperiod_le
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra bad
  have bound : p ≤ cap 0 := by
    change p ≤ 114971972952
    have := Nat.le_of_mem_primeFactors hp
    omega
  have match_leaf := leaf_of_chain A235146WideReverse.reverse leaf
    (fun n h => A235146WideReverse.reverse_eq (by
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 37 ≤ 40))))
    seed_scan (of_bad hprime bad) bound
  exact bad (A235146Index12Leaves.good_leaf p hprime match_leaf)

theorem minimum : IsLeast {k : ℕ | A235145 k = 12} 114971972953 := by
  refine ⟨A235146RecordOrbits.N114971972953.preperiod, ?_⟩
  intro k hk
  change A235145 k = 12 at hk
  by_contra! earlier
  have := smaller_preperiod earlier
  omega


theorem reversal_value : A056539 114971972953 = 83031975019 := by decide +kernel

theorem directional_counterexample :
    IsLeast {k : ℕ | A235145 k = 12} 114971972953 ∧ A056539 114971972953 < 114971972953 := by
  refine ⟨minimum, ?_⟩
  rw [reversal_value]
  decide

end A235146Index12
