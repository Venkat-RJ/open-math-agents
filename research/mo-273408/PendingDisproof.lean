import OMAStatements.S_mo_273408

namespace OMA.S_mo_273408
namespace MatchingGenus
private def fiber {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) (y : Y) : Finset X :=
  Finset.univ.filter fun x => f x = y

private lemma one_edge_component {t g : ℕ} {a : Fin t → Fin t → Bool}
    (r : Ribbon a g) (e : Edges a) (he : (r.left * r.right) e = e)
    (x : Edges a) (hx : r.component e = r.component x) : e = x := by
  have hr : r.right e = e := by
    apply Subtype.ext
    apply Prod.ext
    · have h : (r.left (r.right e)).1.1 = (r.right e).1.1 :=
        (r.left_cycle _ _).1 (by simp only [Equiv.Perm.sameCycle_apply_left]; exact Equiv.Perm.SameCycle.refl _ _) 
      change r.left (r.right e) = e at he
      rwa [he, eq_comm] at h
    · exact (r.right_cycle _ _).1 (by simp only [Equiv.Perm.sameCycle_apply_left]; exact Equiv.Perm.SameCycle.refl _ _) 
  have hl : r.left e = e := by simpa [Equiv.Perm.mul_apply, hr] using he
  have keep (u v : Edges a)
      (h : Relation.EqvGen (fun u v : Edges a => r.left u = v ∨ r.right u = v) u v) :
      (u = e ↔ v = e) := by
    induction h with
    | rel u v h =>
      rcases h with h | h
      · subst v
        simpa only [hl] using (r.left.injective.eq_iff (a := u) (b := e)).symm
      · subst v
        simpa only [hr] using (r.right.injective.eq_iff (a := u) (b := e)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact ((keep _ _ ((r.component_rel _ _).1 hx)).1 rfl).symm

/-- The Euler edge budget includes disconnected embeddings and single-edge
components. A face with two darts consumes an entire component. -/
theorem edge_budget {t g : ℕ} {a : Fin t → Fin t → Bool} (r : Ribbon a g) :
    Fintype.card (Edges a) + 3*r.components ≤ 4*t + 4*g := by
  classical
  let short := Finset.univ.filter fun j : Fin r.faces => (fiber r.face j).card = 1
  have ex (j : Fin r.faces) : ∃ e, r.face e = j := r.face_surj j
  choose rep hrep using ex
  have mem (j) : rep j ∈ fiber r.face j := by simp [fiber, hrep]
  have singleton (j) (hj : j ∈ short) : fiber r.face j = {rep j} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ((Finset.mem_filter.1 hj).2)
    have := mem j
    rw [hz, Finset.mem_singleton] at this
    rwa [this]
  have fix (j) (hj : j ∈ short) : (r.left * r.right) (rep j) = rep j := by
    have hh : (r.left * r.right) (rep j) ∈ fiber r.face j := by
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((r.face_cycle _ _).2 (by rw [Equiv.Perm.sameCycle_apply_left])).trans (hrep j)
    simpa [singleton j hj] using hh
  have inj : Set.InjOn (fun j => r.component (rep j)) (short : Set (Fin r.faces)) := by
    intro i hi j _ he
    have := one_edge_component r (rep i) (fix i hi) (rep j) he
    simpa only [hrep] using congrArg r.face this
  have six : short.card ≤ r.components := by
    calc
      short.card = (short.image fun j => r.component (rep j)).card :=
        (Finset.card_image_of_injOn inj).symm
      _ ≤ _ := by simpa using Finset.card_le_univ (short.image fun j => r.component (rep j))
  have per (j : Fin r.faces) : 2 ≤ (fiber r.face j).card + (if j ∈ short then 1 else 0) := by
    have hpos := Finset.card_pos.mpr ⟨_,mem j⟩
    by_cases h : j ∈ short
    · simp only [if_pos h]
      omega
    · have hn : (fiber r.face j).card ≠ 1 := by simpa [short] using h
      simp only [if_neg h, Nat.add_zero]; omega
  have total := Finset.sum_le_sum (s := Finset.univ) fun j _ => per j
  have cards : (∑ j, (fiber r.face j).card) = Fintype.card (Edges a) := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (f := r.face)
      (s := Finset.univ) (t := Finset.univ) (by simp)).symm
  simp only [Finset.sum_add_distrib, cards, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at total
  have indicators : (∑ j : Fin r.faces, if j ∈ short then (1 : ℕ) else 0) = short.card := by
    simp
  rw [indicators] at total
  have := r.euler
  omega

end MatchingGenus

namespace MatchingGenus
theorem degree_sum {t : ℕ} (a : Fin t → Fin t → Bool) :
    (∑ i, Fintype.card (Neighbors a i)) = Fintype.card (Edges a) := by
  let q : (Σ i, Neighbors a i) ≃ Edges a :=
    { toFun := fun ⟨i,j⟩ => ⟨⟨i,j.1⟩,j.2⟩
      invFun := fun ⟨⟨i,j⟩,h⟩ => ⟨i,⟨j,h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr q

theorem matching_count_le_product {t : ℕ} (a : Fin t → Fin t → Bool) :
    Fintype.card (Matchings a) ≤ ∏ i, Fintype.card (Neighbors a i) := by
  let chooseNeighbor (m : Matchings a) (i) : Neighbors a i := ⟨m.1 i, m.2 i⟩
  have hinj : Function.Injective chooseNeighbor := by
    intro m n h; apply Subtype.ext; apply Equiv.ext; intro i
    exact congrArg Subtype.val (congrFun h i)
  simpa using Fintype.card_le_of_injective _ hinj

private lemma one_degree (d : ℕ) :
    (d : ℚ) ≤ (1024/625 : ℚ) * (5/4 : ℚ)^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    by_cases hd : d < 4
    · interval_cases d <;> norm_num
    · have h4 : (4:ℚ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
      rw [pow_succ, ← mul_assoc, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℚ) ≤ 5/4)]

private theorem degree_product {t : ℕ} (a : Fin t → Fin t → Bool) :
    (∏ i, (Fintype.card (Neighbors a i) : ℚ)) ≤
    (1024/625 : ℚ)^t * (5/4 : ℚ)^(Fintype.card (Edges a)) := by
  let d := fun i => Fintype.card (Neighbors a i)
  calc
    (∏ i, (d i : ℚ)) ≤ ∏ i, (1024/625 : ℚ) * (5/4 : ℚ)^(d i) :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => one_degree _)
    _ = (1024/625 : ℚ)^t * (5/4 : ℚ)^(Fintype.card (Edges a)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, degree_sum]

/-- The constant 5/4 is the ratio between degrees five and four.
The resulting multiplicative estimate is exact at both degrees. -/
theorem matching_count_bound {t g : ℕ} {a : Fin t → Fin t → Bool} (r : Ribbon a g) :
    (Fintype.card (Matchings a) : ℚ) ≤ 4^t * (5/4 : ℚ)^(4*g) := by
  let d := fun i => Fintype.card (Neighbors a i)
  calc
    (Fintype.card (Matchings a) : ℚ) ≤ ∏ i, (d i : ℚ) := by
      exact_mod_cast matching_count_le_product a
    _ ≤ (1024/625 : ℚ)^t * (5/4 : ℚ)^(Fintype.card (Edges a)) := degree_product a
    _ ≤ (1024/625 : ℚ)^t * (5/4 : ℚ)^(4*t+4*g) := by
      gcongr
      · norm_num
      · have := edge_budget r; omega
    _ = 4^t * (5/4 : ℚ)^(4*g) := by
      rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]
      norm_num

theorem exponent_bound {t g n : ℕ} {a : Fin t → Fin t → Bool} (r : Ribbon a g)
    (hn : Fintype.card (Matchings a) = 2^n) : n ≤ 2*t+2*g := by
  have hp : (2:ℚ)^n ≤ 2^(2*t+2*g) := by
    calc
      (2:ℚ)^n = (Fintype.card (Matchings a) : ℚ) := by exact_mod_cast hn.symm
      _ ≤ 4^t * (5/4 : ℚ)^(4*g) := matching_count_bound r
      _ ≤ 4^t * 4^g := by rw [pow_mul]; gcongr; norm_num
      _ = (2:ℚ)^(2*t+2*g) := by rw [pow_add, pow_mul, pow_mul]; norm_num
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).1 hp

/-- At every fixed sufficiently large genus the proposed upper estimate
fails for all sufficiently large exponents. The strict conclusion also
excludes the non-strict form of the proposed estimate. -/
theorem proposed_upper_fails (c : ℝ) (hc : 0 < c) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ n : ℕ, 4*g < n → ∀ (t : ℕ)
    (a : Fin t → Fin t → Bool), Ribbon a g → Fintype.card (Matchings a) = 2^n →
      (n : ℝ) / (c * Real.log g) < t := by
  obtain ⟨g₀,h₀⟩ := exists_nat_gt (Real.exp (4/c))
  refine ⟨g₀,?_⟩
  intro g hg n hn t a r hm
  have hg' : Real.exp (4/c) ≤ g := h₀.le.trans (by exact_mod_cast hg)
  have hlog := Real.log_le_log (Real.exp_pos _) hg'
  rw [Real.log_exp] at hlog
  have hfour : 4 ≤ c * Real.log g := by
    have := (div_le_iff₀ hc).1 hlog; linarith
  have hnt : n < 4*t := by have := exponent_bound r hm; omega
  have hcpos : 0 < c * Real.log g := by linarith
  apply (div_lt_iff₀ hcpos).2
  have hn' : (n : ℝ) < 4*(t:ℝ) := by exact_mod_cast hnt
  nlinarith [mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) (sub_nonneg.2 hfour)]

end MatchingGenus

namespace MatchingGenus
theorem false_estimate : ¬ ProposedEstimate := by
  rintro ⟨_,d,_,hd,uniform⟩
  obtain ⟨g₀,tail⟩ := proposed_upper_fails d hd
  let g := max 2 g₀
  let n := 4*g+1
  have hn : 4*g<n := by dsimp [n]; omega
  obtain ⟨t,hm,_,hu⟩ := uniform g (le_max_left _ _) n (by omega)
  obtain ⟨_,a,⟨⟨r⟩,_⟩,hm'⟩ := hm.1
  exact (lt_asymm (tail g (le_max_right _ _) n hn t a r hm')) hu

end MatchingGenus

end OMA.S_mo_273408

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273408.main) := OMA.S_mo_273408.MatchingGenus.false_estimate
