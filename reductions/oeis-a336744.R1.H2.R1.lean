import OMAReductions.R_oeis_a336744_R1

/-!
Subramanian's fixed-point theorem rules out every base for which `b² + 1`
is composite. The remaining bases are even and at least six.
P. K. Subramanian, On Bases and Cycles, Theorem 1.2,
https://doi.org/10.1080/0025570X.1968.11975854. See also Lorenzini et al.,
Integer Dynamics, Theorem 1.3, https://arxiv.org/abs/2105.14361.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1

open OMA.S_oeis_a336744

/-- Every composite `b² + 1` gives a nontrivial fixed point. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ¬ (b ^ 2 + 1).Prime → ∃ m : ℕ, 1 < m ∧ Ssq b m = m

/-- The remaining bases need a nontrivial periodic point. -/
def H2 : Prop :=
  ∀ b : ℕ, 6 ≤ b → Even b → (b ^ 2 + 1).Prime → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → OMA.R_oeis_a336744_R1.H2 := by
  intro h1 h2 b hb h2b h4b
  by_cases hp : (b ^ 2 + 1).Prime
  · have he : Even b := by
      rcases Nat.even_or_odd b with h | ⟨t, ht⟩
      · exact h
      have hd : 2 ∣ b ^ 2 + 1 := by
        refine ⟨2 * t ^ 2 + 2 * t + 1, ?_⟩
        rw [ht]
        ring
      have hbad := (hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)
      nlinarith
    have hb6 : 6 ≤ b := by
      obtain ⟨t, ht⟩ := he
      omega
    exact h2 b hb6 he hp
  · obtain ⟨m, hm, hfix⟩ := h1 b hb hp
    exact ⟨m, by omega, by omega, 1, by decide, hfix⟩

end OMA.R_oeis_a336744_R1_H2_R1
