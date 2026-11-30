import OMAStatements.S_mo_511049
import Mathlib.NumberTheory.LucasPrimality

/-! Recheck the counterexample from PR 54294 using the binary power and the
prime factorization lemmas in Mathlib. -/
private theorem binary_pow_eq {M} [Monoid M] (n : ℕ) (x : M) :
    npowBinRec n x = x ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem lucas_from_list (n : ℕ) (a : ZMod n) (factors : List ℕ)
    (hn : 1 < n) (hprod : factors.prod = n - 1)
    (hprimes : ∀ q ∈ factors, q.Prime)
    (ha : npowBinRec (n - 1) a = 1)
    (hd : factors.all (fun q => decide (npowBinRec ((n - 1) / q) a ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n a (by simpa only [binary_pow_eq] using ha)
  intro q hq hdiv
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (by omega : n - 1 ≠ 0) hq).mpr hdiv
  have hlist := (Nat.primeFactorsList_unique hprod hprimes).mem_iff.mpr hmem
  simpa only [binary_pow_eq, decide_eq_true_eq] using List.all_eq_true.mp hd q hlist

set_option maxRecDepth 8192 in
private theorem medium_prime : Nat.Prime 68849948737 := by
  apply lucas_from_list _ 7 [2,2,2,2,2,2,3,3,23,1063,4889]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    decide +kernel
  · decide +kernel
  · decide +kernel

private theorem small_prime : Nat.Prime 587173 := by norm_num

set_option maxRecDepth 8192 in
private theorem large_prime : Nat.Prime 341302711756649609682481 := by
  apply lucas_from_list _ 11 [2,2,2,2,3,5,29,1213,587173,68849948737]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, medium_prime, small_prime]
    decide +kernel
  · decide +kernel
  · decide +kernel

private theorem dvd_of_binary (q m : ℕ) (h : npowBinRec m (2 : ZMod q) = 1) :
    q ∣ 2 ^ m - 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, ← binary_pow_eq, h, sub_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511049.main) := by
  intro h
  have hspec := h 206549846211 (by decide)
  change Nat.Prime 341302711756649609682481 →
    ¬ 341302711756649609682481 ∣ 2 ^ 206549846211 - 1 at hspec
  exact hspec large_prime (dvd_of_binary _ _ (by decide +kernel))
