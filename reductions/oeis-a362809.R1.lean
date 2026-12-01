import OMAStatements.S_oeis_a362809

/-!
# OEIS A362809 and first components of the divisor-sum diagram

The overlap of the odd-divisor intervals starting at 1 identifies an initial
block of prime powers in the odd part. Splitting it off gives a geometric area
identity and a separate rough divisor-sum exclusion.

The prefix in H1 consists of the full powers of the smallest odd primes as
long as the next prime is less than twice the even part times the prefix built
so far. A gap occurs before the diagonal unless the entire diagram is connected.
The leg-area calculation then gives the area identity in H1.
-/

namespace OMA.R_oeis_a362809_R1

open OMA.S_oeis_a362809

private theorem odd_dvd_iff_dvd_odd_part {v q k : ℕ} (hk : Odd k) :
    k ∣ 2 ^ v * q ↔ k ∣ q :=
  (hk.coprime_two_right.pow_right v).dvd_mul_left

private theorem even_event {v q k : ℕ} (hq : Odd q) (hk : Even k) (hle : k ≤ 2 * (2 ^ v * q)) :
    k ∣ 2 ^ v * q - k / 2 ↔
      ∃ d : ℕ, d ∣ q ∧ 2 * 2 ^ v * d = k := by
  obtain ⟨r, hr⟩ := hk
  have hkrewrite : k = 2 * r := by omega
  rw [hkrewrite] at hle ⊢
  have hrle : r ≤ 2 ^ v * q := by omega
  have hhalf : 2 * r / 2 = r := by omega
  rw [hhalf]
  constructor
  · intro had
    obtain ⟨m, hm⟩ := had
    have hsplit : 2 ^ v * q = r * (2 * m + 1) := by
      calc
        2 ^ v * q = (2 ^ v * q - r) + r := (Nat.sub_add_cancel hrle).symm
        _ = r * (2 * m + 1) := by rw [hm]; ring
    have hom : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hrdiv : 2 ^ v ∣ r :=
      (hom.coprime_two_left.pow_left v).dvd_of_dvd_mul_right
        (hsplit ▸ dvd_mul_right (2 ^ v) q)
    obtain ⟨d, hd⟩ := hrdiv
    refine ⟨d, ?_, by rw [hd, mul_assoc]⟩
    refine ⟨2 * m + 1, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ v)
    rw [hsplit, hd, mul_assoc]
  · rintro ⟨d, ⟨m, hm⟩, hcut⟩
    have hd : 2 ^ v * d = r := by
      rw [mul_assoc] at hcut
      omega
    have hom : Odd m := (Nat.odd_mul.mp (hm ▸ hq)).2
    obtain ⟨s, hs⟩ := hom
    refine ⟨s, ?_⟩
    have hsplit : 2 ^ v * q = (2 * r) * s + r := by
      rw [hm, hs, ← hd]
      ring
    omega

private theorem endpoint_sum (S : Finset ℕ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (k : ℕ) :
    (∑ d ∈ S, if f d = k then (1 : ℤ) else 0) =
      if ∃ d ∈ S, f d = k then 1 else 0 := by
  classical
  split
  · rename_i h
    obtain ⟨d, hd, hdk⟩ := h
    rw [Finset.sum_eq_single_of_mem d hd]
    · simp [hdk]
    · intro b hb hbd
      exact if_neg (fun hbk => hbd (hf (hbk.trans hdk.symm)))
  · rename_i h
    exact Finset.sum_eq_zero (fun d hd => if_neg (fun hdk => h ⟨d, hd, hdk⟩))

private theorem indicator_delta {a b k : ℕ} (hab : a < b) :
    ((if a ≤ k + 1 ∧ k + 1 < b then (1 : ℤ) else 0) -
      (if a ≤ k ∧ k < b then 1 else 0)) =
    (if a = k + 1 then 1 else 0) - (if b = k + 1 then 1 else 0) := by
  split_ifs <;> omega

private theorem endpoint_event {v q k : ℕ} (hq : Odd q)
    (hle : k ≤ 2 * (2 ^ v * q)) :
    (-1 : ℤ) ^ (k + 1) * A237048 (2 ^ v * q) k =
      (if k ∈ q.divisors then 1 else 0) -
        (if ∃ d ∈ q.divisors, 2 * 2 ^ v * d = k then 1 else 0) := by
  have hq0 : q ≠ 0 := by
    obtain ⟨m, hm⟩ := hq
    omega
  by_cases hod : Odd k
  · have hmod : k % 2 = 1 := Nat.odd_iff.mp hod
    have he : Even (k + 1) := Nat.even_iff.mpr (by omega)
    have hnone : ¬ ∃ d ∈ q.divisors, 2 * 2 ^ v * d = k := by
      rintro ⟨d, -, hd⟩
      have heven : Even k := ⟨2 ^ v * d, by rw [← hd]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hod) heven
    rw [if_neg hnone, sub_zero]
    simp [A237048, hmod, he.neg_one_pow, Nat.mem_divisors, hq0,
      odd_dvd_iff_dvd_odd_part hod]
  · have he : Even k := Nat.not_odd_iff_even.mp hod
    have hmod : k % 2 = 0 := Nat.even_iff.mp he
    have hodd : Odd (k + 1) := Nat.odd_iff.mpr (by omega)
    have hnone : k ∉ q.divisors := by
      intro hmem
      obtain ⟨m, hm⟩ := (Nat.mem_divisors.mp hmem).1
      exact hod ((Nat.odd_mul.mp (hm ▸ hq)).1)
    rw [if_neg hnone, zero_sub]
    have hpred : k ∣ 2 ^ v * q - k / 2 ↔
        ∃ d ∈ q.divisors, 2 * 2 ^ v * d = k := by
      constructor
      · intro hd
        obtain ⟨d, hdiv, hcut⟩ := (even_event hq he hle).mp hd
        exact ⟨d, Nat.mem_divisors.mpr ⟨hdiv, hq0⟩, hcut⟩
      · rintro ⟨d, hmem, hcut⟩
        exact (even_event hq he hle).mpr ⟨d, (Nat.mem_divisors.mp hmem).1, hcut⟩
    by_cases hd : k ∣ 2 ^ v * q - k / 2
    · rw [if_pos (hpred.mp hd)]
      simp [A237048, hmod, hodd.neg_one_pow, hd]
    · rw [if_neg (mt hpred.mpr hd)]
      simp [A237048, hmod, hodd.neg_one_pow, hd]

/-- A249223 counts the odd-divisor intervals containing the leg index. -/
theorem width_eq_interval_count {v q k : ℕ} (hq : Odd q)
    (hk : k ≤ 2 * (2 ^ v * q)) :
    A249223 (2 ^ v * q) k =
      ∑ d ∈ q.divisors, if d ≤ k ∧ k < 2 * 2 ^ v * d then (1 : ℤ) else 0 := by
  induction k with
  | zero =>
      have hqpos : 0 < q := by
        obtain ⟨m, hm⟩ := hq
        omega
      have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty_of_lt (by decide)
      rw [A249223, hempty, Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hqpos
      exact if_neg (by omega)
  | succ k ih =>
      have hkle : k ≤ 2 * (2 ^ v * q) := by omega
      rw [A249223, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← A249223, ih hkle,
        endpoint_event hq hk]
      have hdelta := Finset.sum_congr (s₁ := q.divisors) rfl (fun d hd =>
        indicator_delta (a := d) (b := 2 * 2 ^ v * d) (k := k) (by
          have hqpos := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
          have hdpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hqpos
          have hvpos : 0 < 2 ^ v := by positivity
          nlinarith))
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        endpoint_sum q.divisors (fun d => d) (fun _ _ h => h),
        endpoint_sum q.divisors (fun d => 2 * 2 ^ v * d)
          (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)] at hdelta
      have hidentity : (∃ d ∈ q.divisors, d = k + 1) ↔ k + 1 ∈ q.divisors := by
        simp
      by_cases hmem : k + 1 ∈ q.divisors
      · rw [if_pos hmem]
        rw [if_pos (hidentity.mpr hmem)] at hdelta
        omega
      · rw [if_neg hmem]
        rw [if_neg (mt hidentity.mp hmem)] at hdelta
        omega

private theorem row_len_le (n : ℕ) : rowLen n ≤ n := by
  have hs : Nat.sqrt (8 * n + 1) < 2 * n + 2 := Nat.sqrt_lt.mpr (by nlinarith)
  unfold rowLen
  omega

/-- If the odd part has no small nontrivial divisor, the first part has width at most one. -/
theorem first_width_le_one_of_large_odd_divisors {v q : ℕ} (hq : Odd q)
    (hlarge : ∀ d ∈ q.divisors, d ≠ 1 → 2 * 2 ^ v ≤ d) :
    ∀ k ∈ Finset.Icc 1 (rowLen (2 ^ v * q)),
      (∀ j ∈ Finset.Icc 1 k, A249223 (2 ^ v * q) j ≠ 0) →
        A249223 (2 ^ v * q) k ≤ 1 := by
  intro k hk hzero
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkbound : k ≤ 2 * (2 ^ v * q) := by
    have := (Finset.mem_Icc.mp hk).2.trans (row_len_le (2 ^ v * q))
    omega
  let B := 2 * 2 ^ v
  have hB : 1 ≤ B := by
    dsimp [B]
    have : 0 < (2 : ℕ) ^ v := by positivity
    omega
  have hq0 : q ≠ 0 := by
    obtain ⟨m, hm⟩ := hq
    omega
  have hone : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, hq0⟩
  by_cases hlt : k < B
  · rw [width_eq_interval_count hq hkbound, Finset.sum_eq_single_of_mem 1 hone]
    · simp [B, hk1, hlt]
    · intro d hd hne
      have hdn := hlarge d hd hne
      exact if_neg (fun h => (Nat.not_le_of_lt hlt) (hdn.trans h.1))
  · have hBk : B ≤ k := Nat.le_of_not_gt hlt
    have hBzero : A249223 (2 ^ v * q) B = 0 := by
      rw [width_eq_interval_count hq (hBk.trans hkbound)]
      apply Finset.sum_eq_zero
      intro d hd
      by_cases he : d = 1
      · subst d
        simp [B]
      · have hdn := hlarge d hd he
        by_cases hh : d ≤ B
        · have hdE : d = B := Nat.le_antisymm hh hdn
          obtain ⟨m, hm⟩ := (hq.of_dvd_nat (Nat.mem_divisors.mp hd).1)
          dsimp [B] at hdE
          omega
        · exact if_neg (fun h => hh h.1)
    exact False.elim (hzero B (Finset.mem_Icc.mpr ⟨hB, hBk⟩) hBzero)

/-- Geometry of the first component in the one-third-area case. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 3 * (firstPart n).ncard = ArithmeticFunction.sigma 1 n →
    ∃ v u w : ℕ, n = 2 ^ v * (u * w) ∧ Odd u ∧ Odd w ∧ u.Coprime w ∧
      2 * 2 ^ v * u < w.minFac ∧
      (u ≠ 1 → ∃ d ∈ u.divisors, 1 < d ∧ d < 2 * 2 ^ v) ∧
      2 * (firstPart n).ncard = (2 * 2 ^ v - 1) * ArithmeticFunction.sigma 1 u * (w + 1)

/-- No odd solution to the remaining divisor-sum equation has all prime factors above 11. -/
def H2 : Prop :=
  ∀ w : ℕ, Odd w → 12 < w.minFac → 2 * ArithmeticFunction.sigma 1 w ≠ 3 * (w + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362809.main := by
  intro hgeometry hrough n hn harea
  obtain ⟨v, u, w, hfactor, hu, hw, hcop, hgap, hnontrivial, hfirst⟩ := hgeometry n hn harea
  have hupos : 0 < u := by
    obtain ⟨m, hm⟩ := hu
    omega
  have hc : (2 ^ v).Coprime (u * w) := (hu.mul hw).coprime_two_left.pow_left v
  have htwo : ArithmeticFunction.sigma 1 (2 ^ v) = 2 * 2 ^ v - 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      Nat.geomSum_eq (by decide : 2 ≤ 2), Nat.pow_succ]
    simp [mul_comm]
  have hsig : ArithmeticFunction.sigma 1 n =
      (2 * 2 ^ v - 1) * ArithmeticFunction.sigma 1 u * ArithmeticFunction.sigma 1 w := by
    rw [hfactor, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, htwo, mul_assoc]
  have hu1 : u = 1 := by
    by_contra hne
    obtain ⟨d, -, hd1, hdT⟩ := hnontrivial hne
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at hdT
      omega
    have hv2 : 2 ≤ (2 : ℕ) ^ v := by
      cases v with
      | zero => exact (hv rfl).elim
      | succ v =>
        have : 0 < (2 : ℕ) ^ v := by positivity
        rw [Nat.pow_succ]
        omega
    have hu3 : 3 ≤ u := by
      obtain ⟨m, hm⟩ := hu
      omega
    have hroughw : 12 < w.minFac := by
      have hT : 4 ≤ 2 * 2 ^ v := by omega
      exact (show 12 ≤ 2 * 2 ^ v * u by
        simpa using Nat.mul_le_mul hT hu3).trans_lt hgap
    apply hrough w hw hroughw
    let C := (2 * 2 ^ v - 1) * ArithmeticFunction.sigma 1 u
    have hC : 0 < C := by
      dsimp [C]
      have hs : 0 < ArithmeticFunction.sigma 1 u := ArithmeticFunction.sigma_pos_iff.mpr hupos
      have hp : 0 < (2 : ℕ) ^ v := by positivity
      exact Nat.mul_pos (by omega) hs
    apply Nat.eq_of_mul_eq_mul_left hC
    calc
      C * (2 * ArithmeticFunction.sigma 1 w) = 2 * ArithmeticFunction.sigma 1 n := by
        rw [hsig]
        dsimp [C]
        ring
      _ = 3 * (C * (w + 1)) := by
        change 2 * (ArithmeticFunction.sigma 1 n) =
          3 * ((2 * 2 ^ v - 1) * ArithmeticFunction.sigma 1 u * (w + 1))
        omega
      _ = C * (3 * (w + 1)) := by ring
  have hfactor' : n = 2 ^ v * w := by simpa [hu1] using hfactor
  rw [hfactor']
  apply first_width_le_one_of_large_odd_divisors hw
  intro d hd hd1
  have hd2 : 2 ≤ d := by
    have := Nat.pos_of_mem_divisors hd
    omega
  have hTd : 2 * 2 ^ v < w.minFac := by simpa [hu1] using hgap
  exact (hTd.trans_le (Nat.minFac_le_of_dvd hd2 (Nat.mem_divisors.mp hd).1)).le

end OMA.R_oeis_a362809_R1
