import OMAStatements.S_oeis_a347637
import Mathlib.Tactic

/-!
A347637 reduces to the even-total case and the existence of arbitrarily large odd losing
positions. For a losing position above the no-move bound, make any legal move and then a
winning reply. This descends two pebbles to a losing position. The corresponding propagation
observation appears in Barker et al., https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf.
-/

namespace OMA.R_oeis_a347637_R1

open OMA.S_oeis_a347637
open scoped BigOperators

private abbrev LosingTotal (k m : ℕ) : Prop :=
  ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false

private theorem move_total (k : ℕ) (c : Position) (i j : Fin 4)
    (hij : i ≠ j) (hi : k + 1 ≤ c i) :
    (∑ v, move k c i j v) + 1 = ∑ v, c v := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four, move] <;> omega

private theorem nextWins_iff (k n : ℕ) (c : Position) (hs : (∑ i, c i) = n + 1) :
    nextWins k c = true ↔ ∃ i j, i ≠ j ∧ k + 1 ≤ c i ∧ nextWins k (move k c i j) = false := by
  rw [show nextWins k c = winsWithFuel k (n + 1) c by simp [nextWins, hs]]
  simp only [winsWithFuel, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true_iff, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨i, j, ⟨hij, hi⟩, h⟩
    have hm := move_total k c i j hij hi
    have ht : (∑ v, move k c i j v) = n := by omega
    exact ⟨i, j, hij, hi, by simpa only [nextWins, ht] using h⟩
  · rintro ⟨i, j, hij, hi, h⟩
    have hm := move_total k c i j hij hi
    have ht : (∑ v, move k c i j v) = n := by omega
    exact ⟨i, j, ⟨hij, hi⟩, by simpa only [nextWins, ht] using h⟩

private theorem descend (k m : ℕ) (hlarge : 4 * k < m + 2)
    (h : LosingTotal k (m + 2)) : LosingTotal k m := by
  obtain ⟨c, hs, hl⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, k + 1 ≤ c i := by
    by_contra! hn
    rw [Fin.sum_univ_four] at hs
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    have h3 := hn 3
    omega
  let j : Fin 4 := i + 1
  have hij : i ≠ j := by
    fin_cases i <;> decide
  let c' := move k c i j
  have hs' : (∑ v, c' v) = m + 1 := by
    have hm := move_total k c i j hij hi
    dsimp [c']
    omega
  have hw : nextWins k c' = true := by
    cases hn : nextWins k c'
    · have hwin := (nextWins_iff k (m + 1) c hs).mpr ⟨i, j, hij, hi, hn⟩
      simp [hl] at hwin
    · rfl
  obtain ⟨a, b, hab, ha, hlose⟩ := (nextWins_iff k m c' hs').mp hw
  have hm := move_total k c' a b hab ha
  exact ⟨move k c' a b, by omega, hlose⟩

private theorem descend_many (k m d : ℕ) (hl : 4 * k < m)
    (h : LosingTotal k (m + 2 * d)) : LosingTotal k m := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    exact descend k (m + 2 * d) (by omega) (by simpa only [Nat.mul_succ, Nat.add_assoc] using h)

private theorem terminal_exists (k m : ℕ) (hm : m ≤ 4 * k) (hp : 0 < m) :
    LosingTotal k m := by
  let c : Position := ![m / 4, (m + 1) / 4, (m + 2) / 4, (m + 3) / 4]
  have hs : (∑ i, c i) = m := by
    simp [c, Fin.sum_univ_four]
    omega
  have ht (i : Fin 4) : c i ≤ k := by
    fin_cases i <;> simp [c] <;> omega
  refine ⟨c, hs, Bool.eq_false_iff.mpr ?_⟩
  intro hw
  obtain ⟨n, hn⟩ : ∃ n, (∑ i, c i) = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i, _, _, hi, _⟩ := (nextWins_iff k n c hn).mp hw
  have := ht i
  omega

/-- Every positive even total has a losing position. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 3 ≤ k → ∀ m : ℕ, 0 < m → Even m →
    ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false

/-- For each eligible parameter there are arbitrarily large odd losing totals. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 3 ≤ k → ∀ n : ℕ,
    ∃ m : ℕ, n ≤ m ∧ Odd m ∧
      ∃ c : Position, (∑ i, c i) = m ∧ nextWins k c = false

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347637.main := by
  intro h1 h2 k hk hk3 m hm
  rcases Nat.even_or_odd m with he | ho
  · exact h1 k hk hk3 m hm he
  by_cases hsmall : m ≤ 4 * k
  · exact terminal_exists k m hsmall hm
  obtain ⟨t, hmt, hto, ht⟩ := h2 k hk hk3 m
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := hto
  have ht' : LosingTotal k (m + 2 * (b - a)) := by
    convert ht using 1
    omega
  exact descend_many k m (b - a) (by omega) ht'

end OMA.R_oeis_a347637_R1
