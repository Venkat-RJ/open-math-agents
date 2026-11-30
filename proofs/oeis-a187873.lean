import OMAStatements.S_oeis_a187873

open OMA.S_oeis_a187873

/-- Count the primes in the three positions following a square.
Any two of them must occupy the first and third positions. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a187873.main := by
  suffices h : ∀ n : ℕ, 1 < n → n^2+3 ≤ a n ∧ (a n = n^2+3 ↔ n ∈ A080149) from
    ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2⟩
  intro n hn
  let m := n^2
  have hm : 4 ≤ m := by dsimp [m]; nlinarith
  let P := fun p : ℕ => p.Prime ∧ m < p
  have hi : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨u, hu⟩
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (u+m+1)
    exact (show p ≤ u from hu (show P p from ⟨prime, by omega⟩)).not_gt (by omega)
  have empty : Nat.count P m = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simpa [P] using (fun (x : ℕ) (hx : x < m) => show x.Prime → ¬m<x by omega)
  have sep (x : ℕ) (hx : 2 < x) (h : x.Prime) : ¬ (x+1).Prime := by
    intro h'
    rcases h.eq_two_or_odd with h|h <;> rcases h'.eq_two_or_odd with h'|h' <;> omega
  have h12 := sep (m+1) (by omega)
  have h23 := sep (m+2) (by omega)
  change m+3 ≤ Nat.nth P 1 ∧ (Nat.nth P 1 = m+3 ↔ (m+1).Prime ∧ (m+3).Prime)
  rw [← Nat.count_le_iff_le_nth hi]
  have upper := @Nat.lt_nth_iff_count_lt P _ hi 1 (m+4)
  have lower := @Nat.count_le_iff_le_nth P _ hi (m+3) 1
  simp only [Nat.count_succ, empty] at upper lower ⊢
  simp only [P, lt_self_iff_false, and_false, ite_false, Nat.lt_add_one, Nat.lt_add_of_pos_right (by decide : 0 < 2),
    Nat.lt_add_of_pos_right (by decide : 0 < 3), and_true] at upper lower ⊢
  split_ifs at * <;> simp_all <;> omega
