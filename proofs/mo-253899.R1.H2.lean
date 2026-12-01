import OMAReductions.R_mo_253899_R1

namespace CosineDeterminant

open ArithmeticFunction Nat Finset

def totientZ : ArithmeticFunction ℤ := ⟨fun n => (n.totient : ℤ), by simp⟩

theorem totientZ_multiplicative : totientZ.IsMultiplicative := by
  refine ⟨by simp [totientZ], ?_⟩
  intro x y h
  change ((x*y).totient : ℤ) = (x.totient : ℤ) * y.totient
  rw [Nat.totient_mul h, Nat.cast_mul]

def primitiveCount : ArithmeticFunction ℤ := totientZ * moebius

theorem primitiveCount_multiplicative : primitiveCount.IsMultiplicative :=
  totientZ_multiplicative.mul isMultiplicative_moebius

theorem primitiveCount_eq_sum (m : ℕ) :
    primitiveCount m = ∑ d ∈ m.divisors, (d.totient : ℤ) * moebius (m/d) := by
  rw [primitiveCount, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => totientZ i * moebius j)]
  rfl

theorem primitiveCount_prime_pow (p k : ℕ) (hp : p.Prime) :
    primitiveCount (p ^ (k+1)) = ((p ^ (k+1)).totient : ℤ) - (p ^ k).totient := by
  rw [primitiveCount_eq_sum, Nat.sum_divisors_prime_pow hp]
  have divide (i : ℕ) (hi : i ≤ k+1) : p ^ (k+1) / p ^ i = p ^ (k+1-i) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos i)
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have vanish : (∑ i ∈ range k, ((p ^ i).totient : ℤ) * moebius (p ^ (k+1) / p ^ i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    rw [divide i (by omega), moebius_apply_prime_pow hp (by omega), if_neg (by omega), mul_zero]
  rw [vanish, divide k (by omega), divide (k+1) (by omega)]
  have hs : k+1-k=1 := by omega
  simp [hs, moebius_apply_prime hp]
  ring

def S (m j : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, moebius (m/d) * (d.totient : ℤ) *
    ((if j % d = 1 % d then 1 else 0) + (if (j+1) % d = 0 then 1 else 0))

def coeff (m d : ℕ) : ℤ := (d.totient : ℤ) * moebius (m/d)

def D (m j : ℕ) : ℤ := ∑ d ∈ m.divisors, if d ∣ j then coeff m d else 0

theorem D_swap {m j : ℕ} (hm : m ≠ 0) (hj : j ≠ 0) :
    D m j = ∑ d ∈ j.divisors, if d ∣ m then coeff m d else 0 := by
  classical
  unfold D
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext d
  simp [Nat.mem_divisors, hm, hj, and_comm]

theorem S_split (m j : ℕ) (hj : 1 ≤ j) : S m j = D m (j-1) + D m (j+1) := by
  classical
  unfold S D
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  have h₁ : j % d = 1 % d ↔ d ∣ j-1 := by
    rw [eq_comm]
    exact Nat.modEq_iff_dvd' hj
  simp only [h₁, ← Nat.dvd_iff_mod_eq_zero]
  unfold coeff
  split_ifs <;> ring

theorem D_zero (m : ℕ) : D m 0 = primitiveCount m := by
  simp [D, coeff, primitiveCount_eq_sum]

theorem D_one {m : ℕ} (hm : m ≠ 0) : D m 1 = moebius m := by
  rw [D_swap hm (by decide)]
  simp [coeff]

theorem D_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    D m p = moebius m + (if p ∣ m then ((p-1 : ℕ) : ℤ) * moebius (m/p) else 0) := by
  rw [D_swap hm hp.ne_zero, hp.divisors]
  rw [Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
  simp [coeff, Nat.totient_prime hp]

theorem S_one {m : ℕ} (hm : m ≠ 0) :
    S m 1 = primitiveCount m + moebius m + (if 2 ∣ m then moebius (m/2) else 0) := by
  rw [S_split m 1 (by decide), D_zero, D_prime hm Nat.prime_two]
  norm_num [add_assoc]

theorem S_two {m : ℕ} (hm : m ≠ 0) :
    S m 2 = 2 * moebius m + (if 3 ∣ m then 2 * moebius (m/3) else 0) := by
  rw [S_split m 2 (by decide), D_one hm, D_prime hm Nat.prime_three]
  push_cast
  ring

theorem S_four_sub_two {m : ℕ} (hm : m ≠ 0) :
    S m 4 - S m 2 = (if 5 ∣ m then 4 * moebius (m/5) else 0) := by
  rw [S_split m 4 (by decide), S_split m 2 (by decide), D_one hm, D_prime hm Nat.prime_five]
  push_cast
  ring

theorem first_prime_factor {p : ℕ} (hp : p.Prime) : primitiveCount p = (p : ℤ) - 2 := by
  have h := primitiveCount_prime_pow p 0 hp
  simp [Nat.totient_prime hp] at h
  push_cast [hp.one_le] at h
  omega

theorem higher_prime_factor {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primitiveCount (p ^ (k+2)) = (p : ℤ)^k * ((p : ℤ)-1)^2 := by
  rw [show k + 2 = (k+1)+1 by omega, primitiveCount_prime_pow p (k+1) hp,
    Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp]
  push_cast [hp.one_le]
  ring

theorem local_positive {p e : ℕ} (hp : p.Prime) (he : 0 < e) (h : 3 ≤ p ∨ 2 ≤ e) :
    1 ≤ primitiveCount (p^e) := by
  rcases e with _ | e
  · omega
  cases e with
  | zero =>
    rw [show 0+1 = 1 by decide, pow_one, first_prime_factor hp]
    omega
  | succ e =>
    rw [show e+1+1 = e+2 by omega, higher_prime_factor hp]
    have h₁ : (1 : ℤ) ≤ (p : ℤ)^e := one_le_pow₀ (by exact_mod_cast hp.one_le)
    have h₂ : (1 : ℤ) ≤ ((p : ℤ)-1)^2 := one_le_pow₀ (by
      have := hp.two_le
      omega)
    have h₃ := mul_le_mul h₁ h₂ (by decide : (0 : ℤ) ≤ 1) (by omega)
    simpa only [one_mul] using h₃

theorem factor_le_global {m p : ℕ} (hm : m ≠ 0)
    (hall : ∀ q ∈ m.primeFactors, 1 ≤ primitiveCount (q ^ m.factorization q))
    (hp : p ∈ m.primeFactors) : primitiveCount (p ^ m.factorization p) ≤ primitiveCount m := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization primitiveCount primitiveCount_multiplicative hm]
  change primitiveCount (p ^ m.factorization p) ≤
    ∏ q ∈ m.factorization.support, primitiveCount (q ^ m.factorization q)
  rw [Nat.support_factorization]
  rw [← Finset.mul_prod_erase _ _ hp]
  have hp' := hall p hp
  exact le_mul_of_one_le_right (by omega)
    (Finset.one_le_prod fun q hq => hall q (Finset.mem_of_mem_erase hq))

theorem factor_exponent_pos {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  omega

theorem prime_ge_three_of_odd {m p : ℕ} (hm : Odd m) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  by_contra! h
  have hp2 : p = 2 := by have := hpp.two_le; omega
  exact hm.not_two_dvd_nat (hp2 ▸ hpd)

theorem local_lower_of_exponent {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    ((p : ℤ)-1)^2 ≤ primitiveCount (p^e) := by
  rw [show e = e-2+2 by omega, higher_prime_factor hp]
  have hpow : (1 : ℤ) ≤ (p : ℤ)^(e-2) := one_le_pow₀ (by exact_mod_cast hp.one_le)
  exact le_mul_of_one_le_left (sq_nonneg _) hpow

theorem local_lower_of_big_exponent {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p : ℤ)*((p : ℤ)-1)^2 ≤ primitiveCount (p^e) := by
  conv_rhs => rw [show e = (e-3+1)+2 by omega, higher_prime_factor hp, _root_.pow_succ' (p : ℤ) (e-3)]
  have hpow : (1 : ℤ) ≤ (p : ℤ)^(e-3) := one_le_pow₀ (by exact_mod_cast hp.one_le)
  have hp' : (0 : ℤ) ≤ (p : ℤ) := by positivity
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_mul_of_one_le_right hp' hpow

theorem odd_primitive_bound {m : ℕ} (hm : Odd m) (hm315 : ¬m ∣ 315) :
    7 ≤ primitiveCount m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hall : ∀ p ∈ m.primeFactors, 1 ≤ primitiveCount (p^m.factorization p) :=
    fun p hp => local_positive (Nat.prime_of_mem_primeFactors hp)
      (factor_exponent_pos hp) (Or.inl (prime_ge_three_of_odd hm hp))
  by_contra! hc
  apply hm315
  apply (Nat.factorization_le_iff_dvd hm0 (by decide)).mp
  intro p
  by_cases hmem : p ∈ m.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hmem
    have h3 := prime_ge_three_of_odd hm hmem
    have he := factor_exponent_pos hmem
    have hlocal := factor_le_global hm0 hall hmem
    have hp7 : p ≤ 7 := by
      by_contra! h8
      have h9 : 9 ≤ p := by
        by_contra! h
        have heq : p = 8 := by omega
        subst p
        exact (by decide : ¬ Nat.Prime 8) hpp
      by_cases hs : m.factorization p = 1
      · rw [hs, pow_one, first_prime_factor hpp] at hlocal
        omega
      · have hh := local_lower_of_exponent hpp (by omega : 2 ≤ m.factorization p)
        nlinarith
    interval_cases p
    · refine (show m.factorization 3 ≤ 2 from ?_).trans
        ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 3^2 ∣ 315))
      by_contra! h
      have h' := local_lower_of_big_exponent Nat.prime_three h
      norm_num at h'
      omega
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hpp)
    · refine (show m.factorization 5 ≤ 1 from ?_).trans
        ((Nat.prime_five.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 5^1 ∣ 315))
      by_contra! h
      have h' := local_lower_of_exponent Nat.prime_five h
      norm_num at h'
      omega
    · exact False.elim ((by decide : ¬ Nat.Prime 6) hpp)
    · refine (show m.factorization 7 ≤ 1 from ?_).trans
        ((Nat.prime_seven.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 7^1 ∣ 315))
      by_contra! h
      have h' := local_lower_of_exponent Nat.prime_seven h
      norm_num at h'
      omega
  · have : m.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hmem
      exact hmem
    rw [this]
    exact Nat.zero_le _

theorem even_primitive_bound {m : ℕ} (hm0 : m ≠ 0) (hfour : 4 ∣ m) (hm12 : ¬m ∣ 12) :
    2 ≤ primitiveCount m := by
  have hexp := (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp (show 2^2 ∣ m from hfour)
  have hall : ∀ p ∈ m.primeFactors, 1 ≤ primitiveCount (p^m.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    apply local_positive hpp (factor_exponent_pos hp)
    by_cases ht : p = 2
    · subst p
      exact Or.inr hexp
    · exact Or.inl (by have := hpp.two_le; omega)
  by_contra! hc
  apply hm12
  apply (Nat.factorization_le_iff_dvd hm0 (by decide)).mp
  intro p
  by_cases hmem : p ∈ m.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hmem
    have he := factor_exponent_pos hmem
    have hlocal := factor_le_global hm0 hall hmem
    have hp3 : p ≤ 3 := by
      by_contra! h4
      by_cases hs : m.factorization p = 1
      · rw [hs, pow_one, first_prime_factor hpp] at hlocal
        omega
      · have hh := local_lower_of_exponent hpp (by omega : 2 ≤ m.factorization p)
        nlinarith [sq_nonneg ((p : ℤ) - 4)]
    have hp2 := hpp.two_le
    interval_cases p
    · refine (show m.factorization 2 ≤ 2 from ?_).trans
        ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 2^2 ∣ 12))
      by_contra! h
      have h' := local_lower_of_big_exponent Nat.prime_two h
      norm_num at h'
      omega
    · refine (show m.factorization 3 ≤ 1 from ?_).trans
        ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 3^1 ∣ 12))
      by_contra! h
      have h' := local_lower_of_exponent Nat.prime_three h
      norm_num at h'
      omega
  · have : m.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hmem
      exact hmem
    rw [this]
    exact Nat.zero_le _

def Determinant (m : ℕ) : ℤ := 2*(S m 1-S m 2)*S m 1-(S m 4-S m 2)^2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem finite_small : ∀ m : Fin 316, 7 ≤ m.val → m.val ∣ 315 ∨ m.val ∣ 12 →
    (4 ∣ m.val → S m.val 1 ≠ 0) ∧ (Odd m.val → Determinant m.val ≠ 0) := by
  decide +kernel

theorem even_nonzero (m : ℕ) (hm : 7 ≤ m) (hfour : 4 ∣ m) : S m 1 ≠ 0 := by
  by_cases hsmall : m ∣ 12
  · exact (finite_small ⟨m, by have := Nat.le_of_dvd (by decide : 0 < 12) hsmall; omega⟩
      hm (Or.inr hsmall)).1 hfour
  have hmu : moebius m = 0 := by
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two hfour
  have hb := even_primitive_bound (by omega : m ≠ 0) hfour hsmall
  rw [S_one (by omega : m ≠ 0), hmu, if_pos (dvd_trans (by decide : 2 ∣ 4) hfour)]
  have hmo := moebius_eq_or (m/2)
  omega

theorem odd_nonzero (m : ℕ) (hm : 7 ≤ m) (hodd : Odd m) : Determinant m ≠ 0 := by
  by_cases hsmall : m ∣ 315
  · exact (finite_small ⟨m, by have := Nat.le_of_dvd (by decide : 0 < 315) hsmall; omega⟩
      hm (Or.inl hsmall)).2 hodd
  have hm0 : m ≠ 0 := by omega
  have hfirst : 6 ≤ S m 1 := by
    rw [S_one hm0, if_neg hodd.not_two_dvd_nat]
    have h := odd_primitive_bound hodd hsmall
    have hmu := moebius_eq_or m
    omega
  have hsecond : S m 2 ≤ 4 := by
    rw [S_two hm0]
    have hmu := moebius_eq_or m
    have hmu' := moebius_eq_or (m/3)
    split_ifs <;> omega
  have hdiff : -4 ≤ S m 4-S m 2 ∧ S m 4-S m 2 ≤ 4 := by
    rw [S_four_sub_two hm0]
    have hmu := moebius_eq_or (m/5)
    split_ifs <;> omega
  have hmul : 2*6 ≤ (S m 1-S m 2)*S m 1 :=
    mul_le_mul (by omega) hfirst (by decide) (by omega)
  have hsquare : (S m 4-S m 2)^2 ≤ 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdiff.2) (show 0 ≤ 4 + (S m 4-S m 2) by omega)]
  unfold Determinant
  rw [mul_assoc]
  omega


end CosineDeterminant

theorem OMA.solution : OMA.R_mo_253899_R1.H2 := by
  intro m hm
  exact ⟨CosineDeterminant.even_nonzero m hm, CosineDeterminant.odd_nonzero m hm⟩
