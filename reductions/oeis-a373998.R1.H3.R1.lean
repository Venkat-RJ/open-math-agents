import OMAReductions.R_oeis_a373998_R1

/-!
To prove A373998 is a permutation, the greedy recurrence already guarantees positive values
and prevents repetitions. The two remaining reachability statements concern prime powers
(including 1) and positive integers with at least two distinct prime factors.
-/

namespace OMA.R_oeis_a373998_R1_H3_R1

open OMA.S_oeis_a373998

/-- Every prime power occurs. The case k = 0 includes 1. -/
private theorem next_nonempty {l : List ℕ} (hg : ∃ a b c : ℕ, ∃ tail : List ℕ, l = a :: b :: c :: tail ∧
      1 < a ∧ 1 < b ∧ 1 < c ∧ a.Coprime b ∧ c.Coprime a ∧ c.Coprime b) :
    (Set.ofPred fun m : ℕ => 0 < m ∧ m ∉ l ∧ m.Coprime (l.getD 0 0) ∧ m.Coprime (l.getD 1 0) ∧
      ∃ z ∈ l.drop 2, 1 < m.gcd z).Nonempty := by
  obtain ⟨a, b, c, tail, hl, ha, hb, hc, _, hca, hcb⟩ := hg
  let t := a * b * (l.sum + 1) + 1
  let m := c * t
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  have hcpos : 0 < c := by omega
  have htpos : 0 < t := by dsimp [t]; positivity
  have hbound : l.sum < m := by
    have hmul₁ := Nat.le_mul_of_pos_left (l.sum + 1) (Nat.mul_pos hapos hbpos)
    have hmul₂ := Nat.le_mul_of_pos_left t hcpos
    dsimp [m] at *
    dsimp [t] at *
    omega
  have htcop (k : ℕ) (hk : k ∣ a * b) : t.Coprime k := by
    obtain ⟨u, hu⟩ := hk
    dsimp [t]
    rw [hu, mul_assoc, Nat.coprime_mul_left_add_left]
    exact Nat.coprime_one_left _
  have h₀ : m.Coprime a := Nat.coprime_mul_iff_left.mpr ⟨hca, htcop a (dvd_mul_right a b)⟩
  have h₁ : m.Coprime b := Nat.coprime_mul_iff_left.mpr ⟨hcb, htcop b (dvd_mul_left b a)⟩
  have hdiv : c ∣ m.gcd c := Nat.dvd_gcd (dvd_mul_right c t) (dvd_refl c)
  have hlarge : 1 < m.gcd c :=
    hc.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hcpos) hdiv)
  refine ⟨m, Nat.mul_pos hcpos htpos, fun hm ↦ (Nat.not_le_of_gt hbound) (List.le_sum_of_mem hm),
    ?_, ?_, c, ?_, hlarge⟩
  · simpa only [hl, List.getD_cons_zero] using h₀
  · simpa only [hl, List.getD_cons_succ, List.getD_cons_zero] using h₁
  · simp [hl]

theorem next_spec {l : List ℕ} (hg : ∃ a b c : ℕ, ∃ tail : List ℕ, l = a :: b :: c :: tail ∧
      1 < a ∧ 1 < b ∧ 1 < c ∧ a.Coprime b ∧ c.Coprime a ∧ c.Coprime b) :
    0 < (next l) ∧ (next l) ∉ l ∧ (next l).Coprime (l.getD 0 0) ∧ (next l).Coprime (l.getD 1 0) ∧
      ∃ z ∈ l.drop 2, 1 < (next l).gcd z :=
  Nat.sInf_mem (next_nonempty hg)

theorem next_min {l : List ℕ} {m : ℕ} (hm :
    0 < m ∧ m ∉ l ∧ m.Coprime (l.getD 0 0) ∧ m.Coprime (l.getD 1 0) ∧
      ∃ z ∈ l.drop 2, 1 < m.gcd z) : next l ≤ m :=
  Nat.sInf_le hm

theorem terms_mono {a : ℕ} {n m : ℕ} (h : n ≤ m) (ha : a ∈ terms n) :
    a ∈ terms m := by
  induction m, h using Nat.le_induction with
  | base => exact ha
  | succ m hm ih => exact List.mem_cons_of_mem _ ih

theorem seed_one (n : ℕ) : 1 ∈ terms n :=
  terms_mono (Nat.zero_le n) (by decide : 1 ∈ terms 0)

theorem terms_good (n : ℕ) :
    ∃ a b c : ℕ, ∃ tail : List ℕ, terms n = a :: b :: c :: tail ∧
      1 < a ∧ 1 < b ∧ 1 < c ∧ a.Coprime b ∧ c.Coprime a ∧ c.Coprime b := by
  induction n with
  | zero => exact ⟨5, 3, 2, [1], rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    have hs := next_spec ih
    obtain ⟨a, b, c, tail, hl, ha, hb, _, hab, _, _⟩ := ih
    have hmore : 1 < next (terms n) :=
      lt_of_le_of_ne hs.1 (Ne.symm fun he ↦ hs.2.1 (he ▸ seed_one n))
    refine ⟨next (terms n), a, b, c :: tail, ?_, hmore, ha, hb, ?_, ?_, hab.symm⟩
    · change next (terms n) :: terms n = _
      rw [hl]
    · simpa only [hl, List.getD_cons_zero] using hs.2.2.1
    · exact (by simpa only [hl, List.getD_cons_succ, List.getD_cons_zero] using hs.2.2.2.1 :
        (next (terms n)).Coprime b).symm

theorem a_next {n : ℕ} (hn : 4 < n) : a n = next (terms (n - 5)) := by
  rw [a, if_neg (by omega), if_neg (by omega), show n - 4 = n - 5 + 1 by omega, terms]
  rfl

private theorem index_mem {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n + 4) :
    a i ∈ terms n := by
  by_cases hsmall : i ≤ 4
  · apply terms_mono (Nat.zero_le n)
    interval_cases i <;> decide
  · rw [a_next (by omega : 4 < i)]
    have h : next (terms (i - 5)) ∈ terms (i - 5 + 1) := List.mem_cons_self
    exact terms_mono (by omega) h

private theorem positive_index {i : ℕ} (hi : 1 ≤ i) : 1 ≤ a i := by
  by_cases hsmall : i ≤ 4
  · interval_cases i <;> decide
  · rw [a_next (by omega : 4 < i)]
    exact (next_spec (terms_good (i - 5))).1

private theorem distinct_indices {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    a i ≠ a j := by
  by_cases hsmall : j ≤ 4
  · have hj : 1 ≤ j := by omega
    have hi4 : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp_all [a]
  · have hmem := index_mem hi (by omega : i ≤ j - 5 + 4)
    rw [a_next (by omega : 4 < j)]
    exact fun h ↦ (next_spec (terms_good (j - 5))).2.1 (h ▸ hmem)

def H1 : Prop := ∀ p k : ℕ, p.Prime → ∃ i : ℕ, 1 ≤ i ∧ a i = p ^ k

/-- Every other positive integer occurs. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → (¬ ∃ p k : ℕ, p.Prime ∧ p ^ k = m) →
  ∃ i : ℕ, 1 ≤ i ∧ a i = m

theorem main : H1 → H2 → OMA.R_oeis_a373998_R1.H3 := by
  intro powers other
  refine ⟨fun i hi ↦ positive_index hi, ?_, ?_⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with hij | heq | hji
    · exact (distinct_indices hi hij h).elim
    · exact heq
    · exact (distinct_indices hj hji h.symm).elim
  · intro m hm
    by_cases h : ∃ p k : ℕ, p.Prime ∧ p ^ k = m
    · obtain ⟨p, k, hp, rfl⟩ := h
      exact powers p k hp
    · exact other m hm h

end OMA.R_oeis_a373998_R1_H3_R1
