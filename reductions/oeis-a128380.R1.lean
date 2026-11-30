import OMAStatements.S_oeis_a128380
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.ModEq

/-! Gary W. Adamson conjectured in 2007 that the 24th binomial convolution of
Ramanujan tau is the only positive convolution power with a zero coefficient.
At each fixed index n ≥ 3, the two remaining checks concern finite ranges of k.
For n = m + 2, the leading binomial is choose(k,m+1), because tau(1) = 1.
Past the explicit cutoff it outweighs the absolute sum of the lower terms.
Lucas's theorem allows the remaining powers to be screened in a finite field.
Source: https://oeis.org/A128380. Formalization: @Venkat-RJ. -/

namespace OMA.R_oeis_a128380_R1
open OMA.S_oeis_a128380 Finset

/-- The nth coefficient uses only binomial coefficients with lower index below n. -/
theorem coeff_sum (k n : ℕ) :
    c k n = ∑ j ∈ range n, (k.choose j : ℤ) * tau (n-j) := by
  unfold c
  by_cases h : n ≤ k+1
  · rw [← Finset.sum_subset (Finset.range_mono h) (f := fun j =>
        (k.choose j : ℤ) * (if j < n then tau (n-j) else 0)) (by
        intro j _ hj
        simp [show ¬ j < n by simpa using hj])]
    apply sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  · have hh : k+1 ≤ n := by omega
    rw [← Finset.sum_subset (Finset.range_mono hh) (f := fun j =>
      (k.choose j : ℤ) * tau (n-j)) (by
      intro j _ hj
      have hj' : k < j := by simpa using hj
      simp [Nat.choose_eq_zero_of_lt hj'])]
    apply sum_congr rfl
    intro j hj
    simp [show j<n by have := Finset.mem_range.mp hj; omega]

/-- A prime above all the binomial lower indices makes the coefficient periodic in k modulo p. -/
theorem coeff_mod (p k n : ℕ) (hp : p.Prime) (hn : n ≤ p) :
    c k n ≡ c (k%p) n [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  rw [coeff_sum, coeff_sum]
  apply Int.ModEq.sum
  intro j hj
  have hlt := (Finset.mem_range.mp hj).trans_le hn
  have h : (k.choose j : ℤ) ≡ (k % p).choose j [ZMOD p] := by
    simpa [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt] using
      (Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := k) (k := j))
  exact h.mul_right _

/-- A finite certificate at n excludes a zero for every nonnegative convolution power. -/
theorem exclude (p n : ℕ) (hp : p.Prime) (hn : n ≤ p)
    (cert : ∀ r < p, ¬ (p : ℤ) ∣ c r n) (k : ℕ) : c k n ≠ 0 := by
  intro hk
  have h := coeff_mod p k n hp hn
  rw [hk] at h
  exact cert _ (Nat.mod_lt _ hp.pos) ((Int.modEq_zero_iff_dvd.mp h.symm))

open PowerSeries in
theorem first_coeff : tau 1 = 1 := by
  unfold tau
  rw [show 1 = 0+1 by decide, coeff_succ_X_mul]
  simp [coeff_zero_eq_constantCoeff]

open PowerSeries in
theorem second_coeff : tau 2 = -24 := by
  unfold tau
  rw [show 2 = 1+1 by decide, coeff_succ_X_mul]
  have h : Finset.Icc 1 (1+1) = ({1,2} : Finset ℕ) := by decide
  rw [h]
  norm_num [coeff_one_mul, coeff_one_pow, coeff_X_pow]

/-- The zero at the second coefficient occurs at exactly k=24. -/
theorem second_zero_iff (k : ℕ) : c k 2 = 0 ↔ k = 24 := by
  rw [coeff_sum]
  simp [Finset.sum_range_succ, first_coeff, second_coeff]
  omega

private theorem choose_mono_below_half {k j m : ℕ} (hjm : j ≤ m) (hm : m ≤ k/2) :
    k.choose j ≤ k.choose m := by
  induction hjm with
  | refl => rfl
  | @step m _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem positive_past_cutoff {k m : ℕ} (hk : (m + (m+1)*((∑ j ∈ range (m+1), (tau (m+2-j)).natAbs)+2)) < k) : 0 < c k (m+2) := by
  let w : ℕ := (∑ j ∈ range (m+1), (tau (m+2-j)).natAbs)
  change m + (m+1)*(w+2) < k at hk
  have hhalf : m ≤ k/2 := by nlinarith [Nat.div_add_mod k 2, Nat.mod_lt k (by decide : 0 < 2)]
  have hkpos : 0 < k.choose m := Nat.choose_pos (by omega)
  have hleft : w*(m+1) < k-m := by
    have : m ≤ k := by omega
    have hh := Nat.sub_add_cancel this
    nlinarith
  have htop : k.choose m * w < k.choose (m+1) := by
    suffices h : (k.choose m * w) * (m+1) < k.choose (m+1) * (m+1) by
      exact Nat.lt_of_mul_lt_mul_right h
    rw [Nat.choose_succ_right_eq]
    calc
      k.choose m * w * (m+1) = k.choose m * (w*(m+1)) := by ring
      _ < k.choose m * (k-m) := Nat.mul_lt_mul_of_pos_left hleft hkpos
  let f (j : ℕ) : ℤ := (k.choose j : ℤ) * tau (m+2-j)
  have low : (∑ j ∈ range (m+1), f j) ≥ -((k.choose m*w : ℕ) : ℤ) := by
    calc
      ∑ j ∈ range (m+1), f j ≥
          ∑ j ∈ range (m+1), -((k.choose m : ℤ) * (tau (m+2-j)).natAbs) := by
        apply Finset.sum_le_sum
        intro j hj
        have hle : (k.choose j : ℤ) ≤ k.choose m := by
          exact_mod_cast choose_mono_below_half (show j ≤ m by have := mem_range.mp hj; omega) hhalf
        have ha : -(Int.natAbs (tau (m+2-j)) : ℤ) ≤ tau (m+2-j) := by omega
        dsimp [f]
        calc
          -((k.choose m : ℤ) * (tau (m+2-j)).natAbs)
              ≤ -((k.choose j : ℤ) * (tau (m+2-j)).natAbs) := by gcongr
          _ = (k.choose j : ℤ) * (-(Int.natAbs (tau (m+2-j)) : ℤ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = -((k.choose m*w : ℕ) : ℤ) := by
        simp [w, Finset.mul_sum]
  rw [coeff_sum, Finset.sum_range_succ]
  change 0 < (∑ j ∈ range (m+1), f j) + (k.choose (m+1) : ℤ) * tau (m+2-(m+1))
  rw [show m+2-(m+1) = 1 by omega, first_coeff, mul_one]
  omega

/-- Any zero-free finite part of a row has a prime certificate. Thus asking for
such a certificate in either finite region introduces no extra conjecture. -/
theorem finite_certificate (n : ℕ) (S : Finset ℕ) (hs : ∀ k ∈ S, c k n ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ∀ k ∈ S, ¬ (p : ℤ) ∣ c (k%p) n := by
  let bound := max n (max (S.sup id) (S.sup fun k => (c k n).natAbs))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (bound+1)
  have h0 : n ≤ bound := Nat.le_max_left _ _
  have h1 : S.sup id ≤ bound := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have h2 : (S.sup fun k => (c k n).natAbs) ≤ bound :=
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  refine ⟨p,hprime,by omega,?_⟩
  intro k hk hd
  have hK : k ≤ S.sup id := Finset.le_sup (f := id) hk
  have hV : (c k n).natAbs ≤ S.sup fun j => (c j n).natAbs :=
    Finset.le_sup (f := fun j => (c j n).natAbs) hk
  rw [Nat.mod_eq_of_lt (show k < p by omega)] at hd
  have hab : p ∣ (c k n).natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hd)
  have hzero := hs k hk
  have := Nat.le_of_dvd (show 0 < (c k n).natAbs by omega) hab
  omega

/-- In the initial range the number of terms in the convolution is k+1. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, p.Prime ∧ m+2 ≤ p ∧
  ∀ k : ℕ, 0 < k → k < m+2 → k ≠ 24 → ¬ (p : ℤ) ∣ c (k%p) (m+2)

/-- After the binomial degree is reached only this bounded tail remains. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, p.Prime ∧ m+2 ≤ p ∧
  ∀ k : ℕ, m+2 ≤ k → k ≤ (m + (m+1)*((∑ j ∈ range (m+1), (tau (m+2-j)).natAbs)+2)) → k ≠ 24 → ¬ (p : ℤ) ∣ c (k%p) (m+2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128380.main := by
  intro small tail k hk
  constructor
  · rintro ⟨n, hn, hz⟩
    by_contra hne
    rcases eq_or_lt_of_le hn with rfl | hn
    · simp [coeff_sum, first_coeff] at hz
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn
    · exact hne ((second_zero_iff k).mp hz)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2, by omega⟩
    have hm : 1 ≤ m := by omega
    have hbound : k ≤ (m + (m+1)*((∑ j ∈ range (m+1), (tau (m+2-j)).natAbs)+2)) := by
      by_contra h
      have hpos := positive_past_cutoff (show (m + (m+1)*((∑ j ∈ range (m+1), (tau (m+2-j)).natAbs)+2)) < k by omega)
      omega
    obtain ⟨p,hp,hnp,hcert⟩ : ∃ p : ℕ, p.Prime ∧ m+2 ≤ p ∧ ¬ (p : ℤ) ∣ c (k%p) (m+2) := by
      rcases lt_or_ge k (m+2) with h | h
      · obtain ⟨p,hp,hnp,hcert⟩ := small m hm
        exact ⟨p,hp,hnp,hcert k hk h hne⟩
      · obtain ⟨p,hp,hnp,hcert⟩ := tail m hm
        exact ⟨p,hp,hnp,hcert k h hbound hne⟩
    have hy := coeff_mod p k (m+2) hp hnp
    rw [hz] at hy
    exact hcert (Int.modEq_zero_iff_dvd.mp hy.symm)
  · rintro rfl
    exact ⟨2,by decide,(second_zero_iff 24).mpr rfl⟩

end OMA.R_oeis_a128380_R1
