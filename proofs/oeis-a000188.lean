import OMAStatements.S_oeis_a000188

open Finset

-- Reflect the positive square root of n * k to a residue in [0, n).
theorem OMA.solution : type_of% @OMA.S_oeis_a000188.main := by
  intro n hn
  let roots := (Icc 1 n).filter (fun k => IsSquare (n * k))
  have reflect (x : ℕ) (hx : x ≤ n) : n ∣ (n - x) * (n - x) ↔ n ∣ x * x := by
    refine Nat.ModEq.dvd_iff (Nat.modEq_iff_dvd.mpr ?_) (dvd_refl n)
    exact ⟨2 * (x : ℤ) - n, by push_cast [Nat.cast_sub hx]; ring⟩
  have root_spec (k : ℕ) (hk : k ∈ roots) :
      0 < (n * k).sqrt ∧ (n * k).sqrt ≤ n ∧ (n * k).sqrt * (n * k).sqrt = n * k := by
    obtain ⟨hk, a, ha⟩ := mem_filter.mp hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine ⟨Nat.sqrt_pos.mpr (Nat.mul_pos hn hk₁), ?_, by rw [ha, Nat.sqrt_eq]⟩
    simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt (Nat.mul_le_mul_left n hk₂)
  symm
  refine card_bij (fun k _ ↦ n - (n * k).sqrt) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hp, hle, hs⟩ := root_spec k hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.dvd_iff_mod_eq_zero.mp
      ((reflect _ hle).mpr (hs.symm ▸ dvd_mul_right n k))⟩
  · intro k hk j hj h
    obtain ⟨_, hk, hks⟩ := root_spec k hk
    obtain ⟨_, hj, hjs⟩ := root_spec j hj
    have he : (n * k).sqrt = (n * j).sqrt := by omega
    exact Nat.eq_of_mul_eq_mul_left hn (by rw [← hks, ← hjs, he])
  · intro x hx
    obtain ⟨hlt, hd⟩ := mem_filter.mp hx
    have hl := mem_range.mp hlt
    have hp := Nat.sub_pos_of_lt hl
    have hdiv := (reflect x hl.le).mpr (Nat.dvd_iff_mod_eq_zero.mpr hd)
    refine ⟨(n - x) * (n - x) / n, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hp hp) hdiv) hn,
        Nat.div_le_of_le_mul (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))⟩,
      n - x, Nat.mul_div_cancel' hdiv⟩, ?_⟩
    rw [Nat.mul_div_cancel' hdiv, Nat.sqrt_eq, Nat.sub_sub_self hl.le]
