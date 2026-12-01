import OMAStatements.S_mo_262802

/-!
For any positive base x and exponents b < c, an integer solution z must be
the first value where z^c reaches or surpasses x^(b+c) + (x+z)^b.
This removes one unbounded search variable from the classification.
-/

namespace OMA.R_mo_262802_R2

private noncomputable def Crossing (x b c : ℕ) : ℕ :=
  sInf {z : ℕ | x ^ (b + c) + (x + z) ^ b ≤ z ^ c}

/-- The threshold has an explicit upper bound and is strictly exceeded after crossing. -/
def H1 : Prop :=
  (∀ x b c z w : ℕ, 0 < x → 0 < b → b < c → 0 < z → z < w →
    x ^ (b + c) + (x + z) ^ b ≤ z ^ c →
    x ^ (b + c) + (x + w) ^ b < w ^ c) ∧
  ∀ x b c : ℕ, 0 < x → b < c →
    let u := x + x ^ (b + c) + 2 ^ b
    x ^ (b + c) + (x + u) ^ b ≤ u ^ c

/-- Classify the cases where the first crossing gives equality. -/
def H2 : Prop :=
  ∀ x b c : ℕ, 0 < x → 0 < b → b < c →
    let z := Crossing x b c
    x ^ (b + c) + (x + z) ^ b = z ^ c →
    (x = 1 ∧ z = 2 ∧ b = 1 ∧ c = 2) ∨
      (x = 3 ∧ z = 6 ∧ b = 1 ∧ c = 2) ∨
      (x = 3 ∧ z = 7 ∧ b = 2 ∧ c = 3)

theorem main : H1 → H2 → type_of% @OMA.S_mo_262802.main := by
  intro h1 h2
  apply Set.Subset.antisymm
  · rintro ⟨x, y, z, a, b, c⟩ hs
    change 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      x ^ a + y ^ b = z ^ c ∧ x + z = y ∧ b + c = a at hs
    obtain ⟨hx, _, hz, _, hb, hc, he, hy, ha⟩ := hs
    subst y
    subst a
    have hbc : b < c := by
      by_contra! h
      have hl := Nat.pow_le_pow_left (by omega : z ≤ x + z) c
      have hr := Nat.pow_le_pow_right (by omega : 0 < x + z) h
      have hp : 0 < x ^ (b + c) := Nat.pow_pos hx
      omega
    let s : Set ℕ := {w | x ^ (b + c) + (x + w) ^ b ≤ w ^ c}
    have hzs : z ∈ s := he.le
    have hle : Crossing x b c ≤ z := Nat.sInf_le hzs
    have hcross : x ^ (b + c) + (x + Crossing x b c) ^ b ≤ (Crossing x b c) ^ c :=
      Nat.sInf_mem (s := s) ⟨_, h1.2 x b c hx hbc⟩
    have hpos : 0 < Crossing x b c := by
      by_contra! hh
      have hh0 : Crossing x b c = 0 := by omega
      rw [hh0, zero_pow hc.ne'] at hcross
      have hp : 0 < x ^ (b + c) := Nat.pow_pos hx
      omega
    obtain hlt | heq := hle.lt_or_eq
    · exact False.elim ((h1.1 x b c _ z hx hb hbc hpos hlt hcross).ne he)
    · have hf := h2 x b c hx hb hbc (by rwa [heq])
      rw [heq] at hf
      rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        simp
  · intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [OMA.S_mo_262802.solutions]

end OMA.R_mo_262802_R2
