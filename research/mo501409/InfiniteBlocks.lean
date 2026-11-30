import ThroughMillion

namespace PrimePrefixCoverage

open OMA.S_mo_501409

private def basePairs : List (ℕ × ℕ) := [(3457082,2),(129,1728479),(3275562,90763),(188523,1634283),(105540,1675775),(74139,1691476),(3457082,5),(3388557,34268)]

private def tableTests : Bool :=
  let ss := (trialPrefixes 88 7660).2
  basePairs.all fun xy => ss.contains xy.1 && ss.contains xy.2

set_option maxRecDepth 20000 in
private theorem pairTests : tableTests = true := by decide +kernel

theorem eight_base {n : ℕ} (hl : 3457086 ≤ n) (hr : n ≤ 3457093) :
    ∃ i k : ℕ, 1 ≤ i ∧ 1 ≤ k ∧ n = S i + 2 * S k := by
  have hc : ∃ xy ∈ basePairs, n = xy.1 + 2*xy.2 := by
    interval_cases n <;> decide
  obtain ⟨⟨x,y⟩,hm,he⟩ := hc
  have hh := List.all_eq_true.mp pairTests _ hm
  rw [trialPrefixes_eq 88 7660 (by decide)] at hh
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hh
  obtain ⟨i,hi,hx⟩ := (prefixes_sound 7660).2 _ hh.1
  obtain ⟨k,hk,hy⟩ := (prefixes_sound 7660).2 _ hh.2
  exact ⟨i,k,hi,hk,by simpa [hx,hy] using he⟩

/-- Beyond any bound there are eight consecutive integers with Sun's representation. -/
theorem arbitrarily_far_blocks_of_eight (B : ℕ) :
    ∃ L > B, ∀ n : ℕ, L ≤ n → n < L + 8 →
      ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2*S k := by
  have hS (r : ℕ) : r ≤ S r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have hp : 2 ≤ Nat.nth Nat.Prime r := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).two_le
      unfold S at ih ⊢
      rw [Finset.sum_range_succ]
      omega
  have hB := hS (B+1)
  refine ⟨3457086 + S (B+1), by omega, ?_⟩
  intro n hl hr
  obtain ⟨i,k,hi,hk,he⟩ := eight_base (n:=n-S (B+1)) (by omega) (by omega)
  exact ⟨i,B+1,k,hi,by omega,hk,by omega⟩

#print axioms arbitrarily_far_blocks_of_eight

end PrimePrefixCoverage
