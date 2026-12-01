import OMAStatements.S_oeis_a351497

/-!
The greedy construction is well-defined and gives the lexicographically least
valid sequence. To obtain surjectivity, it suffices to show that each target
integer is compatible with arbitrarily late consecutive record values.
-/

namespace OMA.R_oeis_a351497_R1

open OMA.S_oeis_a351497

private theorem record_tops (c : ℕ → ℕ) (k : ℕ) (h : largest c k < c k) :
    largest c (k+1) = c k ∧ second c (k+1) = largest c k := by
  have hmax : largest c (k+1) = c k := by
    rw [largest, Finset.range_add_one, Finset.sup_insert]
    change max (c k) (largest c k) = c k
    exact max_eq_left h.le
  have im : (Finset.range (k+1)).image c = insert (c k) ((Finset.range k).image c) := by
    rw [Finset.range_add_one, Finset.image_insert]
  have hnot : c k ∉ (Finset.range k).image c := by
    intro hk
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hk
    have hd : c j ≤ largest c k := Finset.le_sup hj
    exact h.not_ge (he ▸ hd)
  refine ⟨hmax, ?_⟩
  rw [second, im, hmax, Finset.erase_insert hnot, Finset.sup_image]
  rfl

/-- The least admissible unused value can always be selected. -/
def H1 : Prop :=
  ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ ∀ k ≥ 3,
    IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, c i ≠ m) ∧
      1 < Nat.gcd m (second c k) ∧ Nat.Coprime m (largest c k)} (c k)

/-- Every target has arbitrarily late record transitions from a sharing record to a coprime one. -/
def H2 : Prop :=
  ∀ c : ℕ → ℕ, Valid c → LexLeast c → ∀ m : ℕ, 2 ≤ m → ∀ B : ℕ,
    ∃ k : ℕ, B ≤ k ∧ largest c k < c k ∧
      1 < Nat.gcd m (largest c k) ∧ Nat.Coprime m (c k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351497.main := by
  intro h1 h2
  obtain ⟨c, hc, hl, hleast⟩ := h1
  refine ⟨c,hc,hl,?_,?_,?_⟩
  · intro n _
    exact hc.2.2.2.1 n
  · exact hc.2.2.2.2.1.injOn
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · subst m
      exact ⟨0,Set.mem_univ _,hc.1⟩
    by_contra hmiss
    have hfin : (c ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage hc.2.2.2.2.1.injOn
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨k, hk, hrec, hg, hcop⟩ := h2 c hc hl m (by omega) (max 3 (B+1))
    have hlarge : m < c (k+1) := by
      by_contra! hsmall
      have hle := hB (show k+1 ∈ c ⁻¹' Set.Iic m from hsmall)
      have hb : B+1 ≤ max 3 (B+1) := le_max_right _ _
      omega
    obtain ⟨hmax, hsecond⟩ := record_tops c k hrec
    have h3 : 3 ≤ k+1 := by
      have hle : 3 ≤ max 3 (B+1) := le_max_left _ _
      omega
    have hallowed : m ∈ {r : ℕ | 0 < r ∧ (∀ i < k+1, c i ≠ r) ∧
        1 < Nat.gcd r (second c (k+1)) ∧ Nat.Coprime r (largest c (k+1))} :=
      ⟨by omega, fun i _ he => hmiss ⟨i,Set.mem_univ _,he⟩, hsecond.symm ▸ hg, hmax.symm ▸ hcop⟩
    exact hlarge.not_ge ((hleast (k+1) h3).2 hallowed)

end OMA.R_oeis_a351497_R1
