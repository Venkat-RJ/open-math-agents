import OMAStatements.S_oeis_a001653

open OMA.S_oeis_a001653

private def Q (x y : ℤ) : ℤ := x ^ 2 - 6 * x * y + y ^ 2

private theorem vieta (x y : ℤ) : Q y (6 * y - x) = Q x y := by
  unfold Q
  ring

private theorem classify (x y : ℤ) (hx : 0 < x) (hxy : x < y) (h : Q x y = -4) :
    ∃ n : ℕ, x = a n ∧ y = a (n + 1) := by
  by_cases h₁ : x = 1
  · subst x
    have hf : (y - 1) * (y - 5) = 0 := by unfold Q at h; nlinarith
    rcases mul_eq_zero.mp hf with h₁ | h₅
    · omega
    · exact ⟨0, rfl, by change y = 5; omega⟩
  let z := 6 * x - y
  have hp : y * z = x ^ 2 + 4 := by unfold Q at h; dsimp [z]; nlinarith
  have hz : 0 < z := by
    by_contra! hz
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hx.trans hxy).le hz, sq_nonneg x]
  have hl : z < x := by
    by_contra! hl
    have hprod := mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hl)
    have hs := mul_nonneg (show 0 ≤ x - 2 by omega) (show 0 ≤ x + 2 by omega)
    simp only [z] at hprod hp
    nlinarith
  have hv : Q z x = -4 := by rw [← vieta, show 6 * x - z = y by dsimp [z]; ring, h]
  obtain ⟨n, hn, hn'⟩ := classify z x hz hl hv
  refine ⟨n + 1, hn', ?_⟩
  rw [a, ← hn', ← hn]
  dsimp [z]
  ring
termination_by x.toNat
decreasing_by omega

theorem OMA.solution : type_of% @OMA.S_oeis_a001653.main := by
  intro x y hx hxy
  refine ⟨classify x y hx hxy, ?_⟩
  rintro ⟨n, rfl, rfl⟩
  clear hx hxy
  change Q (a n) (a (n + 1)) = -4
  induction n with
  | zero => decide
  | succ n ih =>
    change Q (a (n + 1)) (a (n + 2)) = -4
    rw [a, vieta, ih]
