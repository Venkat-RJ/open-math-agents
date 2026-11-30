import OMAReductions.R_mse_5153990_R1

/-! The area is divisible by six. The Fibonacci gcd identity then reduces the
index calculation to the positive divisors of twelve. -/
private theorem triangle_residues (a b c : ZMod 24)
    (h : a ^ 2 + b ^ 2 = c ^ 2) : (a * b).val % 12 = 0 := by
  revert a b c
  decide +kernel

theorem OMA.solution : OMA.R_mse_5153990_R1.H1 := by
  rintro n ⟨_, a, b, c, _, _, _, sides, area⟩
  have residues := triangle_residues (a : ZMod 24) b c (by
    simpa using congrArg (fun m : ℕ => (m : ZMod 24)) sides)
  rw [← Nat.cast_mul, ZMod.val_natCast, area] at residues
  have six : 6 ∣ Nat.fib n := by omega
  have fixed : 6 ∣ Nat.fib (n.gcd 12) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd six (by decide)
  have pos := Nat.gcd_pos_of_pos_right n (by decide : 0 < 12)
  have le := Nat.gcd_le_right n (by decide : 0 < 12)
  have divides := Nat.gcd_dvd_left n 12
  generalize h : n.gcd 12 = k at pos le fixed divides
  interval_cases k <;> first | exact divides | exact absurd fixed (by decide)
