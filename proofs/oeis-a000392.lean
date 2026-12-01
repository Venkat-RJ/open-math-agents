import OMAStatements.S_oeis_a000392

open Finset OMA.S_oeis_a000392

private theorem products (n x : ℕ) :
    x ∈ S (n + 1) ↔ ∃ i j, i + j ≤ n ∧ 2 ^ i * 3 ^ j = x := by
  induction n generalizing x with
  | zero => simp [S, eq_comm]
  | succ n ih =>
    simp only [S, mem_union, mem_image, ih]
    constructor
    · rintro ((⟨i, j, h, rfl⟩ | ⟨_, ⟨i, j, h, rfl⟩, rfl⟩) | ⟨_, ⟨i, j, h, rfl⟩, rfl⟩)
      exacts [⟨i, j, by omega, rfl⟩, ⟨i + 1, j, by omega, by ring⟩,
        ⟨i, j + 1, by omega, by ring⟩]
    · rintro ⟨_ | i, _ | j, h, rfl⟩
      exacts [.inl (.inl ⟨0, 0, by omega, rfl⟩), .inr ⟨_, ⟨0, j, by omega, rfl⟩, by ring⟩,
        .inl (.inr ⟨_, ⟨i, 0, by omega, rfl⟩, by ring⟩),
        .inl (.inr ⟨_, ⟨i, j + 1, by omega, rfl⟩, by ring⟩)]

-- Separate the monomials divisible by 3 from the pure powers of 2.
private theorem recurrence (n : ℕ) :
    (∑ x ∈ S (n + 2), x) = 3 * (∑ x ∈ S (n + 1), x) + ∑ i ∈ range (n + 2), 2 ^ i := by
  have split : S (n + 2) = (S (n + 1)).image (3 * ·) ∪ (range (n + 2)).image (2 ^ ·) := by
    ext x
    simp only [products, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨i, _ | j, h, rfl⟩
      · exact .inr ⟨i, by omega, by simp⟩
      · exact .inl ⟨_, ⟨i, j, by omega, rfl⟩, by ring⟩
    · rintro (⟨_, ⟨i, j, h, rfl⟩, rfl⟩ | ⟨i, h, rfl⟩)
      · exact ⟨i, j + 1, by omega, by ring⟩
      · exact ⟨i, 0, by omega, by simp⟩
  have hd : Disjoint ((S (n + 1)).image (3 * ·)) ((range (n + 2)).image (2 ^ ·)) :=
    disjoint_left.mpr fun x hx hy ↦ by
      obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      obtain ⟨i, _, hi⟩ := mem_image.mp hy
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ⟨k, hi⟩)
  rw [split, sum_union hd]
  rw [sum_image (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h),
    sum_image (fun a _ b _ h ↦ (pow_right_injective₀ (by decide) (by decide)) h), mul_sum]

private theorem matched (n : ℕ) :
    Nat.stirlingSecond (n + 2) 2 + 1 = 2 ^ (n + 1) ∧
    Nat.stirlingSecond (n + 3) 3 = ∑ x ∈ S (n + 1), x := by
  induction n with
  | zero => decide
  | succ n ih =>
    have geom := geom_sum_mul_add (1 : ℕ) (n + 2)
    simp only [mul_one, Nat.reduceAdd] at geom
    have h₂ := Nat.stirlingSecond_succ_succ (n + 2) 1
    have h₃ := Nat.stirlingSecond_succ_succ (n + 3) 2
    rw [show n + 1 + 1 = n + 2 by omega, recurrence]
    simp only [Nat.stirlingSecond_one_right, Nat.reduceAdd, add_assoc, pow_succ] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a000392.main := by
  rintro (_ | n) hn
  · omega
  exact (matched n).2
