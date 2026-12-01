import OMAStatements.S_oeis_a361133
import Mathlib

/-!
A361133, by David James Sycamore: https://oeis.org/A361133.
The new step proves that every positive integer divides infinitely many terms.
This reduces the remaining problem to obtaining the pure prime powers as terms.

Brean0 previously formalized existence, injectivity, prime coverage and order,
and the reduction of surjectivity to prime powers:
https://github.com/Brean0/open-math-agents/blob/bb7950e3b5c4a25da2682a47b071cfbfbc3fa879/reductions/oeis-a361133.R1.lean
Brean0 also proved that every positive multiple of 3 occurs:
https://github.com/Brean0/open-math-agents/blob/220c6c5f60af25df226f30562c43fecc13be3f80/research/a361133-multiples-of-three/README.md
-/

namespace OMA.R_oeis_a361133_R2

open OMA.S_oeis_a361133

private def IsRun (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n + 3, a k ≠ v) ∧
      AllowedByDivisibility (a n) (a (n + 1)) (a (n + 2)) v} (a (n + 3))) ∧
    (∀ n, 0 < a n) ∧ Function.Injective a

theorem rulePrime {h i j v : ℕ} (hi : 0 < i) (hv : AllowedByDivisibility h i j v) :
    ∃ r : ℕ, r.Prime ∧ (r ∣ h ∨ r ∣ i ∨ r ∣ j) ∧ r ∣ v ∧
      ∀ w : ℕ, r ∣ w → AllowedByDivisibility h i j w := by
  rcases hv with ⟨r, hg, hrv⟩ | ⟨hdiff, hg⟩
  · obtain ⟨hr, hd | hd⟩ := hg.1
    · exact ⟨r, hr, Or.inl hd.1, hrv, fun w hw => Or.inl ⟨r, hg, hw⟩⟩
    · exact ⟨r, hr, Or.inr (Or.inr hd.1), hrv, fun w hw => Or.inl ⟨r, hg, hw⟩⟩
  · obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    have hri := hrg.trans (Nat.gcd_dvd_right v i)
    have hrv := hrg.trans (Nat.gcd_dvd_left v i)
    refine ⟨r, hr, Or.inr (Or.inl hri), hrv, fun w hw => Or.inr ⟨hdiff, ?_⟩⟩
    exact hr.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right w hi) (Nat.dvd_gcd hw hri))

/-- The greedy run exists, stays positive and never repeats a term. -/
def H1 : Prop := ∃ a : ℕ → ℕ, IsRun a

/-- Every prime occurs as a term and the primes occur in increasing order. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsRun a →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, a n = p) ∧
      ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j

/-- Every positive integer divides infinitely many terms of any greedy run. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsRun a → ∀ d : ℕ, 0 < d → Set.Infinite {n : ℕ | d ∣ a n}

/-- What remains is to use repeated divisibility to obtain pure prime powers. -/
def H4 : Prop :=
  ∀ a : ℕ → ℕ, IsRun a →
    (∀ d : ℕ, 0 < d → Set.Infinite {n : ℕ | d ∣ a n}) →
    ∀ p e : ℕ, p.Prime → 0 < e → ∃ n : ℕ, a n = p ^ e

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a361133.main := by
  intro h1 h2 h3 h4
  obtain ⟨a, ha⟩ := h1
  have ⟨h0, h1', h2', hstep, hpos, hinj⟩ := ha
  have ⟨hprime, horder⟩ := h2 a ha
  refine ⟨a, h0, h1', h2', hstep, ⟨?_, hinj.injOn, ?_⟩, horder⟩
  · intro n _
    exact hpos n
  · intro m hm
    have hm' : 0 < m := hm
    obtain hone | hlarge := (Nat.succ_le_of_lt hm').eq_or_lt
    · exact ⟨0, Set.mem_univ _, h0.trans hone⟩
    · by_cases hp : m.Prime
      · obtain ⟨n, hn⟩ := hprime m hp
        exact ⟨n, Set.mem_univ _, hn⟩
      · suffices ∃ i, a i = m by
          obtain ⟨i, hi⟩ := this
          exact ⟨i, Set.mem_univ _, hi⟩
        by_contra! hmissing
        obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd (ne_of_gt hlarge)
        let e := max m 3
        obtain ⟨i, hi⟩ := h4 a ha (h3 a ha) p e hpp (by dsimp [e]; omega)
        have hbig : e < a i := by
          rw [hi]
          exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hpp.two_le e)
        have hthree : 3 ≤ i := by
          by_contra! hsmall
          have hm3 : 3 ≤ e := le_max_right _ _
          interval_cases i <;> simp [h0, h1', h2'] at hbig <;> omega
        let k := i - 3
        have heq : k + 3 = i := by dsimp [k]; omega
        have hselected := hstep k
        obtain ⟨r, hr, _, hrd, hrm⟩ := rulePrime (hpos (k + 1)) hselected.1.2.2
        have hrp : r = p := by
          rw [heq, hi] at hrd
          exact (Nat.prime_dvd_prime_iff_eq hr hpp).mp (hr.dvd_of_dvd_pow hrd)
        have heligible := hrm m (hrp.symm ▸ hpm)
        have hle := hselected.2 ⟨hm', fun j _ => hmissing j, heligible⟩
        rw [heq] at hle
        exact hbig.not_ge (hle.trans (le_max_left _ _))

end OMA.R_oeis_a361133_R2
