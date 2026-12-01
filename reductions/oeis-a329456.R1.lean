import OMAStatements.S_oeis_a329456
import Mathlib

/-!
# A329456: existence of prime-sum windows and the surjectivity question

A witness starting at zero yields a lexicographically least infinite valid sequence
by fixing one more coordinate at each stage to the smallest value consistent with
some infinite valid extension. Validity depends only on finite prefixes.
-/

namespace OMA.R_oeis_a329456_R1

open OMA.S_oeis_a329456

private theorem minimal_exists (hex : ∃ a : ℕ → ℕ, Valid a ∧ a 0 = 0) :
    ∃ a : ℕ → ℕ, Valid a ∧
      (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) ∧ a 0 = 0 := by
  classical
  let values (a : {a : ℕ → ℕ // Valid a}) (n : ℕ) : Set ℕ :=
    {v | ∃ b : {a : ℕ → ℕ // Valid a}, (∀ j < n, a.1 j = b.1 j) ∧ b.1 n = v}

  have candidates_nonempty (a : {a : ℕ → ℕ // Valid a}) (n : ℕ) :
      (values a n).Nonempty :=
    ⟨a.1 n, a, fun _ _ => rfl, rfl⟩

  let improve (a : {a : ℕ → ℕ // Valid a}) (n : ℕ) :
      {a : ℕ → ℕ // Valid a} :=
    Classical.choose (Nat.sInf_mem (candidates_nonempty a n))

  have improve_eq (a : {a : ℕ → ℕ // Valid a}) (n : ℕ) :
      (∀ j < n, a.1 j = (improve a n).1 j) ∧ (improve a n).1 n = sInf (values a n) :=
    Classical.choose_spec (Nat.sInf_mem (candidates_nonempty a n))

  have improve_le (a b : {a : ℕ → ℕ // Valid a}) (n : ℕ)
      (h : ∀ j < n, a.1 j = b.1 j) : (improve a n).1 n ≤ b.1 n := by
    rw [(improve_eq a n).2]
    exact Nat.sInf_le ⟨b, h, rfl⟩

  let stages (a : {a : ℕ → ℕ // Valid a}) : ℕ → {a : ℕ → ℕ // Valid a} :=
    Nat.rec a (fun n s => improve s n)

  let limit (a : {a : ℕ → ℕ // Valid a}) (n : ℕ) : ℕ :=
    (stages a (n + 1)).1 n

  have agree_stages (a : {a : ℕ → ℕ // Valid a}) {m n j : ℕ}
      (hmn : m ≤ n) (hjm : j < m) : (stages a m).1 j = (stages a n).1 j := by
    induction n with
    | zero => omega
    | succ n ih =>
        by_cases hm : m ≤ n
        · exact (ih hm).trans ((improve_eq (stages a n) n).1 j (by omega))
        · obtain rfl : m = n + 1 := by omega
          rfl

  have limit_eq_stage (a : {a : ℕ → ℕ // Valid a}) {n j : ℕ} (hj : j < n) :
      limit a j = (stages a n).1 j :=
    agree_stages a (by omega : j + 1 ≤ n) (by omega)

  have limit_valid (a : {a : ℕ → ℕ // Valid a}) : Valid (limit a) := by
    constructor
    · intro i j h
      let n := max i j + 1
      have hi : i < n := Nat.lt_succ_of_le (le_max_left _ _)
      have hj : j < n := Nat.lt_succ_of_le (le_max_right _ _)
      exact (stages a n).2.1 ((limit_eq_stage a hi).symm.trans (h.trans (limit_eq_stage a hj)))
    · intro n
      have hcount : primeSumCount (limit a) n = primeSumCount (stages a (n + 5)).1 n := by
        unfold primeSumCount
        congr 1
        apply Finset.filter_congr
        rintro ⟨i, j⟩ -
        rw [limit_eq_stage a (show n + i.val < n + 5 by have := i.isLt; omega),
          limit_eq_stage a (show n + j.val < n + 5 by have := j.isLt; omega)]
      exact hcount.trans ((stages a (n + 5)).2.2 n)

  have limit_minimal (a : {a : ℕ → ℕ // Valid a}) :
      ∀ b : ℕ → ℕ, Valid b → limit a = b ∨ LexLess (limit a) b := by
    intro b hb
    classical
    by_cases he : limit a = b
    · exact Or.inl he
    have hne : ∃ i, limit a i ≠ b i := by
      by_contra! h
      exact he (funext h)
    let i := Nat.find hne
    have hi : limit a i ≠ b i := Nat.find_spec hne
    have hprefix : ∀ j < i, limit a j = b j := by
      intro j hj
      by_contra h
      exact (not_le_of_gt hj) (Nat.find_min' hne h)
    have hbest : limit a i ≤ b i :=
      improve_le (stages a i) ⟨b, hb⟩ i fun j hj =>
        (limit_eq_stage a hj).symm.trans (hprefix j hj)
    exact Or.inr ⟨i, lt_of_le_of_ne hbest hi, hprefix⟩

  obtain ⟨a, ha, hzero⟩ := hex
  let seed : {a : ℕ → ℕ // Valid a} := ⟨a, ha⟩
  refine ⟨limit seed, limit_valid seed, limit_minimal seed, ?_⟩
  have hzero' : limit seed 0 ≤ a 0 := improve_le seed seed 0 (fun _ _ => rfl)
  omega

/-- An infinite valid sequence that starts at zero exists. -/
def H1 : Prop := ∃ a : ℕ → ℕ, Valid a ∧ a 0 = 0

/-- Surjectivity of the lexicographically minimal valid sequence. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) →
    a 0 = 0 → Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329456.main := by
  intro h1 h2
  obtain ⟨a, ha, hmin, hzero⟩ := minimal_exists h1
  exact ⟨a, ha, hmin, h2 a ha hmin hzero⟩

end OMA.R_oeis_a329456_R1
