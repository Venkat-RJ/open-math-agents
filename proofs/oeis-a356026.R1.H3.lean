import OMAReductions.R_oeis_a356026_R1

namespace OMA.ExpulsionComparison

open OMA.S_oeis_a356026

private theorem tail (s : Bool) (r i : ℕ) (hi : 2 * r ≤ i) :
    row s r i = i + r + 1 := by
  induction r generalizing i with
  | zero => simp [row]
  | succ r ih =>
    rw [row, if_neg (by omega), ih (i + 1) (by omega)]
    omega

private theorem tail_succ (s : Bool) (r i : ℕ) (hi : 2 * r ≤ i) :
    row s (r + 1) i = i + r + 2 := by
  rw [row, if_neg (by omega), tail s r (i + 1) (by omega)]
  omega

private theorem upper (s : Bool) (r i : ℕ) (hi : i ≤ 2 * r) :
    row s r i ≤ 3 * r + 1 := by
  induction r generalizing i with
  | zero => simp [row]; omega
  | succ r ih =>
    by_cases h : i < 2 * r
    · rw [row, if_pos h]
      split
      · exact (ih _ (by omega)).trans (by omega)
      · exact (ih _ (by omega)).trans (by omega)
    · rw [tail_succ s r i (by omega)]
      omega

/-- A sufficiently large gap from twice the row index forces at least
`k` further backward moves before the terminal bound can be used. -/
private theorem delay (s : Bool) (k r i : ℕ) (hk : k ≤ r)
    (hgap : i + 4 * (2 : ℕ)^k ≤ 2 * r + 4) :
    row s r i ≤ 3 * (r - k) + 1 := by
  induction k generalizing r i with
  | zero =>
    simp only [pow_zero, mul_one] at hgap
    simpa using upper s r i (by omega)
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hp : 0 < (2 : ℕ)^k := by positivity
      rw [pow_succ] at hgap
      have hi : i < 2 * r := by omega
      rw [row, if_pos hi]
      have he : r + 1 - (k + 1) = r - k := by omega
      rw [he]
      split
      · exact ih r _ (by omega) (by omega)
      · exact ih r _ (by omega) (by omega)

private theorem right_first_run (k r i : ℕ) (hk : k ≤ r)
    (hgap : i + ((2 : ℕ)^(k + 2) - 4) = 2 * r) :
    row false r i = 3 * (r - k) + 1 := by
  induction k generalizing r i with
  | zero =>
    norm_num at hgap
    rw [tail false r i (by omega)]
    omega
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hp : 4 ≤ (2 : ℕ)^(k + 2) := by
        simpa only [show (2 : ℕ)^2 = 4 by decide] using
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k + 2 by omega)
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ] at hgap
      have hi : i < 2 * r := by omega
      have hm : i % 2 = 0 := by omega
      simp only [row, if_pos hi, hm, true_iff, Bool.false_eq_true, if_false]
      have he : r + 1 - (k + 1) = r - k := by omega
      rw [he]
      exact ih r (r + 1 + i / 2) (by omega) (by omega)

private theorem large_even_index (k : ℕ) (hk : 0 < k) :
    b (2^(k + 2) - 4) < a (2^(k + 2) - 4) := by
  let n : ℕ := 2^(k + 2) - 4
  have hp : k < (2 : ℕ)^k := Nat.lt_two_pow_self
  have h2 : 2 ≤ (2 : ℕ)^k := by omega
  have hn : n + 4 = 4 * 2^k := by
    dsimp [n]
    rw [pow_add]
    norm_num
    omega
  have hnr : k + 1 ≤ n := by omega
  have ha : a n = 3 * (n - k) + 1 :=
    right_first_run k n n (by omega) (by change n + n = 2 * n; omega)
  have hb : b n ≤ 3 * (n - 1 - k) + 1 := by
    cases h : n with
    | zero => omega
    | succ r =>
      have hi : r + 1 < 2 * r := by omega
      have hm : (r + 1) % 2 = 0 := by omega
      rw [b, row, if_pos hi]
      simp only [hm, if_true]
      have hh := delay true k r (r - 1 - (r + 1)/2) (by omega) (by omega)
      simpa using hh
  change b n < a n
  omega

theorem h3 : OMA.R_oeis_a356026_R1.H3 := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let k := B + 1
  have hp : k < (2 : ℕ)^k := Nat.lt_two_pow_self
  refine ⟨2^(k + 2) - 4, large_even_index k (by omega), ?_⟩
  rw [pow_add]
  norm_num
  omega

end OMA.ExpulsionComparison

theorem OMA.solution : OMA.R_oeis_a356026_R1.H3 := by
  exact OMA.ExpulsionComparison.h3
