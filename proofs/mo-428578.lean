import OMAStatements.S_mo_428578

/-!
# Bounded factorization for atomic lattice points of a polyhedral cone

Each atom determines the set of defining inequalities on which it has positive value.
Fix a representative atom for each realized set. An atom with the same set cannot have
all its row values smaller than those of the representative, since their difference
would decompose the representative into two nonzero cone points. There are only
finitely many sets of rows, so the sum of the defining linear forms has a uniform
positive lower bound on atoms. Its additivity bounds the length of any factorization.
-/

open scoped BigOperators

namespace PolyhedralAtomicity

open OMA.S_mo_428578

private noncomputable def linearValue {n : ℕ} (v : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ j, v j * (z j : ℝ)

@[simp] private theorem linearValue_add {n : ℕ} (v : Fin n → ℝ) (y z : Fin n → ℤ) :
    linearValue v (y+z) = linearValue v y + linearValue v z := by
  simp [linearValue, Int.cast_add, mul_add, Finset.sum_add_distrib]

@[simp] private theorem linearValue_sub {n : ℕ} (v : Fin n → ℝ) (y z : Fin n → ℤ) :
    linearValue v (y-z) = linearValue v y - linearValue v z := by
  simp [linearValue, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

@[simp] private theorem linearValue_neg {n : ℕ} (v : Fin n → ℝ) (z : Fin n → ℤ) :
    linearValue v (-z) = -linearValue v z := by
  simp [linearValue, Int.cast_neg, Finset.sum_neg_distrib]

private noncomputable def positiveRows {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (z : Fin n → ℤ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ 0 < linearValue (a i) z)

private noncomputable def rowSum {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i, linearValue (a i) z

@[simp] private theorem mem_positiveRows {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {z : Fin n → ℤ} {i : Fin m} : i ∈ positiveRows a z ↔ 0 < linearValue (a i) z := by
  simp [positiveRows]

private theorem rowSum_ge_row {m n : ℕ} {a : Fin m → Fin n → ℝ} {z : Fin n → ℤ}
    (hz : z ∈ H a) (i : Fin m) : linearValue (a i) z ≤ rowSum a z :=
  Finset.single_le_sum (f := fun j ↦ linearValue (a j) z) (fun j _ ↦ hz j) (Finset.mem_univ i)

private theorem positiveRows_nonempty {m n : ℕ} {a : Fin m → Fin n → ℝ} {ℓ : Fin n → ℝ}
    (hℓ : ∀ z ∈ H a, z ≠ 0 → 0 < linearValue ℓ z) {z : Fin n → ℤ}
    (hz : z ∈ H a) (hne : z ≠ 0) : (positiveRows a z).Nonempty := by
  by_contra! hEmpty
  have hZero (i : Fin m) : linearValue (a i) z = 0 := by
    have hz' : 0 ≤ linearValue (a i) z := hz i
    have hn : i ∉ positiveRows a z := by simp [hEmpty]
    have hnon := not_lt.mp (mt mem_positiveRows.mpr hn)
    exact hz'.antisymm' hnon
  have hnz : -z ∈ H a := by
    intro i
    change 0 ≤ linearValue (a i) (-z)
    rw [linearValue_neg, hZero, neg_zero]
  have h₁ := hℓ z hz hne
  have h₂ := hℓ (-z) hnz (neg_ne_zero.mpr hne)
  rw [linearValue_neg] at h₂
  linarith

/-- An atom bounds the row sum of every atom with the same positive rows away from zero. -/
private theorem pattern_bound {m n : ℕ} {a : Fin m → Fin n → ℝ} {ℓ : Fin n → ℝ}
    (hℓ : ∀ z ∈ H a, z ≠ 0 → 0 < linearValue ℓ z) (S : Finset (Fin m)) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, IsAtom a z → positiveRows a z = S → d ≤ rowSum a z := by
  by_cases hRep : ∃ u, IsAtom a u ∧ positiveRows a u = S
  · obtain ⟨u,hu,hSu⟩ := hRep
    obtain ⟨i₀,hi₀,hMin⟩ := Finset.exists_min_image (positiveRows a u)
      (fun i ↦ linearValue (a i) u) (positiveRows_nonempty hℓ hu.1 hu.2.1)
    refine ⟨linearValue (a i₀) u, mem_positiveRows.mp hi₀, ?_⟩
    intro z hz hSz
    by_contra! hSmall
    have hne : u ≠ z := by
      intro he
      subst z
      exact hSmall.not_ge (rowSum_ge_row hu.1 i₀)
    have hDiff : u-z ∈ H a := by
      intro i
      change 0 ≤ linearValue (a i) (u-z)
      rw [linearValue_sub]
      apply sub_nonneg.mpr
      by_cases hi : i ∈ positiveRows a u
      · exact (rowSum_ge_row hz.1 i).trans (hSmall.le.trans (hMin i hi))
      · have hi' : i ∉ positiveRows a z := by rwa [hSz, ← hSu]
        have hZero := not_lt.mp (mt mem_positiveRows.mpr hi')
        exact hZero.trans (hu.1 i)
    have hSplit := hu.2.2 z hz.1 (u-z) hDiff (by abel)
    exact hSplit.elim hz.2.1 (fun hz' ↦ hne (sub_eq_zero.mp hz'))
  · exact ⟨1, by norm_num, fun z hz hS ↦ False.elim (hRep ⟨z,hz,hS⟩)⟩

private theorem rowSum_add {m n : ℕ} (a : Fin m → Fin n → ℝ) (y z : Fin n → ℤ) :
    rowSum a (y+z) = rowSum a y + rowSum a z := by
  simp [rowSum, Finset.sum_add_distrib]

private theorem list_length_bound {m n : ℕ} {a : Fin m → Fin n → ℝ} (d : ℝ)
    (h : ∀ z, IsAtom a z → d ≤ rowSum a z) (l : List (Fin n → ℤ))
    (hl : ∀ z ∈ l, IsAtom a z) : (l.length : ℝ) * d ≤ rowSum a l.sum := by
  induction l with
  | nil => simp [rowSum, linearValue]
  | cons z l ih =>
    have hz := h z (hl z (by simp))
    have ht := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, rowSum_add]
    linarith

/-- The finite-row estimate in fact bounds all atom factorizations before assuming atomicity. -/
theorem bounded_lengths {m n : ℕ} {a : Fin m → Fin n → ℝ} {ℓ : Fin n → ℝ}
    (hℓ : ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ)) :
    ∀ z, ∃ N : ℕ, ∀ l : List (Fin n → ℤ),
      (∀ x ∈ l, IsAtom a x) → l.sum = z → l.length ≤ N := by
  classical
  choose d hd hD using (fun S ↦ pattern_bound hℓ S)
  obtain ⟨S,_,hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset (Fin m))) d (by simp)
  have hPos := hd S
  have hAll (z : Fin n → ℤ) (hz : IsAtom a z) : d S ≤ rowSum a z :=
    (hMin _ (Finset.mem_univ _)).trans (hD _ z hz rfl)
  intro z
  obtain ⟨N,hN⟩ := exists_nat_ge (rowSum a z / d S)
  refine ⟨N, fun l hl hz ↦ ?_⟩
  have hLen := list_length_bound (d S) hAll l hl
  rw [hz] at hLen
  have hLen' : (l.length : ℝ) ≤ rowSum a z / d S := (le_div_iff₀ hPos).mpr hLen
  exact_mod_cast hLen'.trans hN

end PolyhedralAtomicity

open OMA.S_mo_428578 in
theorem OMA.solution : type_of% @OMA.S_mo_428578.main := by
  intro m n a hn hHalf hAtomic
  obtain ⟨ℓ,hℓ⟩ := hHalf
  exact ⟨hAtomic, fun z hz ↦ PolyhedralAtomicity.bounded_lengths hℓ z⟩
