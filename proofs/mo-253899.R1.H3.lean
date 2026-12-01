import OMAReductions.R_mo_253899_R1

namespace OMA.CosineExceptional

open OMA.S_mo_253899 hiding main

private abbrev Quad := QuadraticAlgebra ℚ 5 0

private def allowed (n : ℕ) : Prop := n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10

private theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private noncomputable def realEmbedding : Quad →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 5, by
    simp [Rat.smul_def, ← pow_two]⟩

private theorem realEmbedding_apply (q : Quad) :
    realEmbedding q = (q.re : ℝ) + (q.im : ℝ) * Real.sqrt 5 := by
  simp [realEmbedding, Rat.smul_def]

private theorem realEmbedding_injective : Function.Injective realEmbedding := by
  intro q r h
  rw [realEmbedding_apply, realEmbedding_apply] at h
  have him : q.im = r.im := by
    by_contra hne
    have hne' : ((q.im : ℝ) - (r.im : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne)
    have hirr : Irrational (Real.sqrt 5) := by
      simpa using (show Nat.Prime 5 by norm_num).irrational_sqrt
    apply hirr
    refine ⟨(r.re - q.re) / (q.im - r.im), ?_⟩
    push_cast
    apply (div_eq_iff hne').mpr
    linarith
  have hre : q.re = r.re := by
    rw [him] at h
    exact_mod_cast add_right_cancel h
  exact QuadraticAlgebra.ext hre him

private def squaredFactor : ℕ → Quad
  | 4 => ⟨2, 0⟩
  | 5 => ⟨3 / 2, 1 / 2⟩
  | 6 => ⟨3, 0⟩
  | 10 => ⟨5 / 2, 1 / 2⟩
  | _ => 1

private theorem realEmbedding_squaredFactor {n : ℕ} (hn : allowed n) :
    realEmbedding (squaredFactor n) = (2 * Real.cos (Real.pi / n)) ^ 2 := by
  rcases hn with rfl | rfl | rfl | rfl
  · rw [realEmbedding_apply]
    norm_num [squaredFactor, Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [realEmbedding_apply]
    norm_num [squaredFactor, Real.cos_pi_div_five]
    nlinarith [sqrt_five_sq]
  · rw [realEmbedding_apply]
    norm_num [squaredFactor, Real.cos_pi_div_six]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [realEmbedding_apply]
    norm_num [squaredFactor]
    have h := Real.cos_two_mul (Real.pi / 10)
    rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring, Real.cos_pi_div_five] at h
    nlinarith

private theorem product_counts {R : Type*} [CommMonoid R] (g : ℕ → R)
    {M : Multiset ℕ} (h : ∀ n ∈ M, allowed n) :
    (M.map g).prod =
      g 4 ^ M.count 4 * g 5 ^ M.count 5 * g 6 ^ M.count 6 * g 10 ^ M.count 10 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons n M ih =>
    have hn := h n (by simp)
    have hM : ∀ j ∈ M, allowed j := fun j hj => h j (by simp [hj])
    rw [Multiset.map_cons, Multiset.prod_cons, ih hM]
    rcases hn with rfl | rfl | rfl | rfl <;> simp [pow_succ] <;> ac_rfl

private theorem squared_product {M : Multiset ℕ} (h : ∀ n ∈ M, allowed n) :
    realEmbedding (M.map squaredFactor).prod = prod M ^ 2 := by
  induction M using Multiset.induction_on with
  | empty => simp [prod]
  | cons n M ih =>
    have hn := h n (by simp)
    have hM : ∀ j ∈ M, allowed j := fun j hj => h j (by simp [hj])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, realEmbedding_squaredFactor hn, ih hM]
    simp [prod, mul_pow]

private theorem norm_product {M : Multiset ℕ} (h : ∀ n ∈ M, allowed n) :
    QuadraticAlgebra.norm (M.map squaredFactor).prod =
      (4 : ℚ) ^ M.count 4 * 9 ^ M.count 6 * 5 ^ M.count 10 := by
  rw [product_counts squaredFactor h]
  simp only [map_mul, map_pow]
  norm_num [squaredFactor, QuadraticAlgebra.norm_def]

private theorem prime_counts (a b c : ℕ) :
    let x := 4 ^ a * 9 ^ b * 5 ^ c
    x.factorization 2 = 2 * a ∧ x.factorization 3 = 2 * b ∧ x.factorization 5 = c := by
  dsimp
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  have h4 : (4 : ℕ).factorization = Finsupp.single 2 2 := by
    simpa using (Nat.prime_two.factorization_pow (k := 2))
  have h9 : (9 : ℕ).factorization = Finsupp.single 3 2 := by
    simpa using (Nat.prime_three.factorization_pow (k := 2))
  have h5 : (5 : ℕ).factorization = Finsupp.single 5 1 :=
    (show Nat.Prime 5 by norm_num).factorization
  simp [Nat.factorization_pow, h4, h9, h5, Nat.mul_comm]

private theorem real_product {M : Multiset ℕ} (h : ∀ n ∈ M, allowed n) :
    realEmbedding (M.map squaredFactor).prod =
      (2 : ℝ) ^ M.count 4 * 3 ^ M.count 6 *
        ((5 + Real.sqrt 5) / 2) ^ M.count 10 * ((3 + Real.sqrt 5) / 2) ^ M.count 5 := by
  rw [product_counts squaredFactor h]
  simp only [map_mul, map_pow, realEmbedding_apply]
  norm_num [squaredFactor]
  ring

theorem h3 : OMA.R_mo_253899_R1.H3 := by
  intro M N hM hN eqProd
  change ∀ n ∈ M, allowed n at hM
  change ∀ n ∈ N, allowed n at hN
  have hq : (M.map squaredFactor).prod = (N.map squaredFactor).prod :=
    realEmbedding_injective (by rw [squared_product hM, squared_product hN, eqProd])
  have hnorm : 4 ^ M.count 4 * 9 ^ M.count 6 * 5 ^ M.count 10 =
      4 ^ N.count 4 * 9 ^ N.count 6 * 5 ^ N.count 10 := by
    exact_mod_cast (calc
      (4 : ℚ) ^ M.count 4 * 9 ^ M.count 6 * 5 ^ M.count 10 =
          QuadraticAlgebra.norm (M.map squaredFactor).prod := (norm_product hM).symm
      _ = QuadraticAlgebra.norm (N.map squaredFactor).prod := congrArg QuadraticAlgebra.norm hq
      _ = _ := norm_product hN)
  obtain ⟨hM2, hM3, hM5⟩ := prime_counts (M.count 4) (M.count 6) (M.count 10)
  obtain ⟨hN2, hN3, hN5⟩ := prime_counts (N.count 4) (N.count 6) (N.count 10)
  rw [hnorm, hN2] at hM2
  rw [hnorm, hN3] at hM3
  rw [hnorm, hN5] at hM5
  have h4 : M.count 4 = N.count 4 := by omega
  have h6 : M.count 6 = N.count 6 := by omega
  have h10 : M.count 10 = N.count 10 := hM5.symm
  have hx := congrArg realEmbedding hq
  rw [real_product hM, real_product hN, h4, h6, h10] at hx
  have hsqrt := Real.sqrt_nonneg 5
  have hbase : 1 < (3 + Real.sqrt 5) / 2 := by linarith
  have h5 : M.count 5 = N.count 5 :=
    (pow_right_strictMono₀ hbase).injective (mul_left_cancel₀ (by positivity) hx)
  apply Multiset.ext.mpr
  intro n
  by_cases hn : allowed n
  · rcases hn with rfl | rfl | rfl | rfl
    exacts [h4, h5, h6, h10]
  · rw [Multiset.count_eq_zero.mpr (fun hnM => hn (hM n hnM)),
      Multiset.count_eq_zero.mpr (fun hnN => hn (hN n hnN))]

end OMA.CosineExceptional

theorem OMA.solution : OMA.R_mo_253899_R1.H3 := by
  exact OMA.CosineExceptional.h3
