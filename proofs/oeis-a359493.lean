import OMAStatements.S_oeis_a359493

namespace A359493Symmetry

open OMA.S_oeis_a359493

private def next (f : ℕ → ℚ) (i : ℕ) := f i / f (i + 1)

private def eval : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => eval n (next f)

private theorem eval_eq (n : ℕ) (xs : List ℚ) (f : ℕ → ℚ)
    (h : ∀ i ≤ n, xs[i]? = some (f i)) : (ratioRow n xs).head? = some (eval n f) := by
  induction n generalizing xs f with
  | zero => exact List.head?_eq_getElem?.trans (h 0 (by omega))
  | succ n ih =>
    apply ih
    intro i hi
    apply List.getElem?_zipWith_eq_some.mpr
    exact ⟨f i,f (i+1),h i (by omega),by simpa using h (i+1) (by omega),rfl⟩

private theorem symmetry (n : ℕ) (f : ℕ → ℚ) (K : ℚ) (pos : ∀ i ≤ 2*n, 0 < f i)
    (symm : ∀ i j, i+j=2*n → f i * f j = K) (base : n ≠ 0 ∨ K = 1) : eval (2*n) f = 1 := by
  induction n generalizing f K with
  | zero =>
    have h := (symm 0 0 rfl).trans (base.resolve_left (by simp))
    have p := pos 0 (by omega)
    change f 0 = 1
    nlinarith
  | succ n ih =>
    change eval (2*n) (next (next f)) = 1
    apply ih _ 1
    · intro i hi
      dsimp [next]
      exact div_pos (div_pos (pos i (by omega)) (pos (i+1) (by omega)))
                    (div_pos (pos (i+1) (by omega)) (pos (i+1+1) (by omega)))
    · intro i j hij
      have pal (a b : ℕ) (h : a+b=2*n+1) : next f a = next f b := by
        apply (div_eq_div_iff (pos (a+1) (by omega)).ne' (pos (b+1) (by omega)).ne').mpr
        calc
          f a * f (b+1) = K := symm _ _ (by omega)
          _ = f b * f (a+1) := (symm _ _ (by omega)).symm
      change (next f i / next f (i+1)) * (next f j / next f (j+1)) = 1
      rw [pal i (j+1) (by omega),pal j (i+1) (by omega)]
      have pa : next f (i+1) ≠ 0 := div_ne_zero (pos _ (by omega)).ne' (pos _ (by omega)).ne'
      have pb : next f (j+1) ≠ 0 := div_ne_zero (pos _ (by omega)).ne' (pos _ (by omega)).ne'
      field_simp

    · exact Or.inr rfl

/-- Between symmetric divisors, adjacent ratios are a palindrome. Their second
row therefore has reciprocal pairs, including a central value of one. -/
theorem reciprocal_row (n : ℕ) (xs : List ℚ) (f : ℕ → ℚ) (K : ℚ)
    (h : ∀ i ≤ 2*n+2, xs[i]? = some (f i))
    (pos : ∀ i ≤ 2*n+2, 0 < f i)
    (symm : ∀ i j, i+j=2*n+2 → f i * f j = K) :
    (ratioRow (2*n+2) xs).head? = some 1 := by
  rw [eval_eq _ _ _ h]
  exact congrArg some (symmetry (n+1) f K pos symm (Or.inl (by omega)))

private def ds : List ℕ :=
  [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108, 144, 162, 192, 216, 243, 288, 324, 432, 486, 576, 648, 729, 864, 972, 1296, 1458, 1728, 1944, 2592, 2916, 3888, 5184, 5832, 7776, 11664, 15552, 23328, 46656]

private theorem row : divisorRow 46656 = ds.map Nat.cast := by
  have hlen : (46656 : ℕ).divisors.card = 49 := by
    rw [show (46656 : ℕ) = 2^6 * 3^6 by decide, Nat.Coprime.card_divisors_mul (by decide)]
    rw [Nat.divisors_prime_pow Nat.prime_two 6, Nat.divisors_prime_pow Nat.prime_three 6]
    simp
  have hs : ds.toFinset ⊆ (46656 : ℕ).divisors := by
    have check : ds.all (fun d => decide (d ∣ 46656)) = true := by decide
    exact fun d hd => Nat.mem_divisors.mpr ⟨of_decide_eq_true
      (List.all_eq_true.mp check d (List.mem_toFinset.mp hd)), by decide⟩
  have he : ds.toFinset = (46656 : ℕ).divisors :=
    Finset.eq_of_subset_of_card_le hs (by rw [hlen]; decide)
  unfold divisorRow
  rw [← he, (List.toFinset_sort _ (by decide : ds.Nodup)).2 (by decide)]

private theorem witness : IsA359493 46656 := by
  refine ⟨by decide, ?_⟩
  unfold bottom
  rw [row]
  let f (i : ℕ) : ℚ := (ds[i]?.getD 0 : ℕ)
  apply reciprocal_row 23 _ f 46656
  · intro i hi
    have lt : i < ds.length := by change i < 49; omega
    simp [f, List.getElem?_eq_getElem lt]
  · have pos : ∀ i : Fin 49, 0 < ds[i.val]?.getD 0 := by decide
    intro i hi
    dsimp only [f]
    exact_mod_cast pos ⟨i, by omega⟩
  · have pair : ∀ i : Fin 49, ds[i.val]?.getD 0 * ds[48-i.val]?.getD 0 = 46656 := by decide
    intro i j hij
    have hj : j = 48-i := by omega
    subst j
    dsimp only [f]
    exact_mod_cast pair ⟨i, by omega⟩

end A359493Symmetry

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359493.main) := by
  intro h
  exact h 46656 ⟨⟨36, by decide, by decide⟩,
    Nat.abundant_twelve.of_dvd (by decide) (by decide)⟩ A359493Symmetry.witness
