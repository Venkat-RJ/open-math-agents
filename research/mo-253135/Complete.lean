import Mathlib


namespace OrbitPartition

open Finset

variable {E C : Type*} [DecidableEq E]

/-- Finite matroid ranks in the form needed for partition. -/
structure Rank (E : Type*) [DecidableEq E] where
  r : Finset E → ℕ
  mono : ∀ {s t}, s ⊆ t → r s ≤ r t
  bound : ∀ s, r s ≤ s.card
  submod : ∀ s t, r (s ∪ t) + r (s ∩ t) ≤ r s + r t

namespace Rank

variable (f : Rank E)

@[simp] theorem empty : f.r ∅ = 0 := Nat.eq_zero_of_le_zero (f.bound ∅)

theorem union_le (s t : Finset E) : f.r (s ∪ t) ≤ f.r s + f.r t := by
  have := f.submod s t
  omega

theorem union_incr (s t : Finset E) : f.r (s ∪ t) ≤ f.r s + t.card :=
  (f.union_le _ _).trans (Nat.add_le_add_left (f.bound _) _)

/-- Contract all members of a set, allowing loops or redundant members. -/
def contract (a : Finset E) : Rank E where
  r s := f.r (a ∪ s) - f.r a
  mono h := Nat.sub_le_sub_right (f.mono (union_subset_union_right h)) _
  bound s := by have := f.union_incr a s; omega
  submod s t := by
    have h := f.submod (a ∪ s) (a ∪ t)
    have hs := f.mono (subset_union_left (s₁ := a) (s₂ := s))
    have ht := f.mono (subset_union_left (s₁ := a) (s₂ := t))
    have hu := f.mono (subset_union_left (s₁ := a) (s₂ := s ∪ t))
    have hi := f.mono (subset_union_left (s₁ := a) (s₂ := s ∩ t))
    rw [← union_inter_distrib_left, show a ∪ s ∪ (a ∪ t) = a ∪ (s ∪ t) by grind] at h
    omega

theorem glue {a b t : Finset E} (hb : b ⊆ a) (full : f.r b = f.r a)
    (ind : f.r b = b.card) (ext : (f.contract a).r t = t.card) :
    f.r (b ∪ t) = b.card + t.card := by
  change f.r (a ∪ t) - f.r a = t.card at ext
  have h := f.submod a (b ∪ t)
  have hu : a ∪ (b ∪ t) = a ∪ t := by grind
  rw [hu] at h
  have hi : b ⊆ a ∩ (b ∪ t) := by grind
  have := f.mono hi
  have := f.mono (subset_union_left (s₁ := a) (s₂ := t))
  have := f.union_incr b t
  omega

end Rank

variable [Fintype C] [DecidableEq C] [Nonempty C]

/-- Indices sent to one particular color. -/
def piece (c : E → C) (s : Finset E) (i : C) := s.filter (c · = i)

omit [Nonempty C] [DecidableEq E] in
theorem piece_sum (c : E → C) (s : Finset E) : ∑ i, (piece c s i).card = s.card := by
  simpa [piece] using (Finset.sum_card_fiberwise_eq_card_filter (s := s) (t := (univ : Finset C)) (g := c))

omit [DecidableEq C] [Nonempty C] in
private theorem sum_contract (f : C → Rank E) (a t : Finset E) :
    ∑ i, ((f i).contract a).r t + ∑ i, (f i).r a = ∑ i, (f i).r (a ∪ t) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel ((f i).mono subset_union_left)

omit [DecidableEq C] [Nonempty C] in
private theorem each_eq_of_sum {s t : C → ℕ} (le : ∀ i, s i ≤ t i) (h : ∑ i, s i = ∑ i, t i)
    (i : C) : s i = t i := by
  by_contra ne
  have := Finset.sum_lt_sum (s := (univ : Finset C)) (fun j _ => le j)
    ⟨i, mem_univ _, lt_of_le_of_ne (le i) ne⟩
  omega

/-- Edmonds' finite matroid partition criterion in rank form. -/
theorem partition (s : Finset E) (f : C → Rank E)
    (hall : ∀ t ⊆ s, t.card ≤ ∑ i, (f i).r t) :
    ∃ c : E → C, ∀ i, (f i).r (piece c s i) = (piece c s i).card := by
  classical
  by_cases he : s = ∅
  · subst s
    exact ⟨fun _ => Classical.arbitrary C, by simp [piece]⟩
  by_cases tight : ∃ a : Finset E, a.Nonempty ∧ a ⊂ s ∧ a.card = ∑ i, (f i).r a
  · obtain ⟨a, ha, has, hh⟩ := tight
    obtain ⟨ca, hca⟩ := partition a f (fun t h => hall t (h.trans has.1))
    have hrem : (s \ a).card < s.card := by
      rw [card_sdiff_of_subset has.1]
      have := ha.card_pos
      have := card_le_card has.1
      omega
    have hsmall := card_lt_card has
    obtain ⟨cb, hcb⟩ := partition (s \ a) (fun i => (f i).contract a) (by
      intro t ht
      have hdis : Disjoint a t := by
        rw [Finset.disjoint_left]
        exact fun x ha ht' => (mem_sdiff.mp (ht ht')).2 ha
      have hsub : a ∪ t ⊆ s := union_subset has.1 (ht.trans sdiff_subset)
      have h0 := hall (a ∪ t) hsub
      rw [card_union_of_disjoint hdis] at h0
      have := sum_contract f a t
      omega)
    let c (x : E) := if x ∈ a then ca x else cb x
    refine ⟨c, fun i => ?_⟩
    have hsplit : piece c s i = piece ca a i ∪ piece cb (s \ a) i := by
      ext x
      simp only [piece, mem_filter, mem_union, mem_sdiff, c]
      by_cases hx : x ∈ a
      · simp [hx, has.1 hx]
      · simp [hx]
    have hfull : ∀ j, (f j).r (piece ca a j) = (f j).r a := by
      apply each_eq_of_sum (fun j => (f j).mono (filter_subset _ _))
      calc
        _ = ∑ j, (piece ca a j).card := Finset.sum_congr rfl (fun j _ => hca j)
        _ = _ := (piece_sum _ _).trans hh
    have dis : Disjoint (piece ca a i) (piece cb (s \ a) i) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
    rw [hsplit, card_union_of_disjoint dis]
    exact (f i).glue (filter_subset _ _) (hfull i) (hca i) (hcb i)
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hpos : ∃ j, (f j).r {x} = 1 := by
      by_contra! h
      have hz : ∀ i, (f i).r {x} = 0 := by
        intro i
        have h1 := (f i).bound {x}
        simp only [card_singleton] at h1
        have := h i
        omega
      have := hall {x} (singleton_subset_iff.mpr hx)
      simp [hz] at this
    obtain ⟨j, hj⟩ := hpos
    let g (i : C) := if i = j then (f i).contract {x} else f i
    have hsmall := card_erase_lt_of_mem hx
    obtain ⟨cb, hcb⟩ := partition (s.erase x) g (by
      intro t ht
      by_cases ht0 : t = ∅
      · simp [ht0]
      have hsub := ht.trans (erase_subset x s)
      have xnot : x ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
      have hproper : t ⊂ s := ⟨hsub, fun h => xnot (h hx)⟩
      have hlt : t.card < ∑ i, (f i).r t := lt_of_le_of_ne (hall _ hsub)
        (fun e => tight ⟨t, nonempty_iff_ne_empty.mpr ht0, hproper, e⟩)
      have hgt : (f j).r t ≤ (g j).r t + 1 := by
        simp only [g, if_pos rfl, Rank.contract, hj]
        have := (f j).mono (subset_union_right (s₁ := {x}) (s₂ := t))
        omega
      have hz : ∑ i, (f i).r t ≤ ∑ i, ((g i).r t + if i = j then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i = j
        · simpa [hi] using hgt
        · simp [hi, g]
      rw [Finset.sum_add_distrib] at hz
      simp at hz
      omega)
    let c (a : E) := if a = x then j else cb a
    refine ⟨c, fun i => ?_⟩
    by_cases hi : i = j
    · subst i
      have hsplit : piece c s j = {x} ∪ piece cb (s.erase x) j := by
        ext a
        by_cases e : a = x <;> simp [piece, c, e, hx, and_comm]
      have hdis : Disjoint {x} (piece cb (s.erase x) j) := by
        simp [piece]
      have hb : ((f j).contract {x}).r (piece cb (s.erase x) j) = (piece cb (s.erase x) j).card := by
        simpa [g] using hcb j
      rw [hsplit, card_union_of_disjoint hdis]
      exact (f j).glue (Subset.rfl : ({x} : Finset E) ⊆ {x}) rfl (by simpa using hj) hb
    · have hsplit : piece c s i = piece cb (s.erase x) i := by
        ext a
        by_cases e : a = x <;> simp [piece, c, e, hx, Ne.symm hi, and_comm]
      simpa [hsplit, g, hi] using hcb i
termination_by s.card
decreasing_by
  all_goals first | assumption | exact card_lt_card has

end OrbitPartition

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Port of the ATLAS proof at 035e1808ca0c8983682b74153a02628d616d77ce to
Lean 4.33.1. The local integral-character lemma uses the split characteristic
polynomial directly because our coefficient field is already algebraically closed.
The original copyright, license and proof attribution apply. -/

/-!
# Dimension of an irreducible representation divides the group order

For a finite group `G` and an irreducible representation `ρ` of `G` over an
algebraically closed field of characteristic zero, the dimension of `ρ`
divides `|G|`. This is the classical Frobenius theorem on irreducible
degrees, proved by the character-theoretic argument: the operator
`∑ g, χ(g⁻¹) • ρ g` is a scalar (by Schur's lemma, since the character is
a class function), its trace is `|G|`, and it is also `dim ρ` times a
rational number `|G| / dim ρ`; integrality of traces of the powers of that
operator forces `|G| / dim ρ` to be an integer.

Source: `v1/Atlas/AlgebraNotes/code/Characters.lean` (target
`CharacterTheory.irred_dim_dvd_card` in
`v1/Atlas/AlgebraNotes/targets.yaml` / `report.json`).
-/



namespace CharacterTheory

universe u

/-- A rational number `r` is an integer as soon as `d * r ^ n` is an integer
for every `n`, where `d` is a fixed nonzero integer: the denominator of `r`
divides `d` to every power, so it must be `1`. -/
private theorem rat_int_of_pow_int
    (r : ℚ) (d : ℤ) (hd : d ≠ 0)
    (h : ∀ n : ℕ, ∃ m : ℤ, (d : ℚ) * r ^ n = ↑m) :
    ∃ z : ℤ, r = ↑z := by
  suffices r.den = 1 from ⟨r.num, ((Rat.den_eq_one_iff r).mp this).symm⟩

  have hden_dvd : ∀ n : ℕ, (r.den : ℤ) ^ n ∣ d := by
    intro n
    obtain ⟨m, hm⟩ := h n
    have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have key : d * r.num ^ n = m * (r.den : ℤ) ^ n := by
      have hcast : (d : ℚ) * (r.num : ℚ) ^ n = (m : ℚ) * (r.den : ℚ) ^ n := by
        rw [hr] at hm; rw [div_pow] at hm; field_simp at hm ⊢; linarith
      exact_mod_cast hcast
    have hcop : IsCoprime (r.num : ℤ) (r.den : ℤ) := by
      have hred := r.reduced.isCoprime
      rcases Int.natAbs_eq r.num with hpos | hneg
      · rw [hpos]; exact hred
      · rw [hneg]; exact IsCoprime.neg_left hred
    have hcop_pow : IsCoprime (r.num ^ n : ℤ) ((r.den : ℤ) ^ n) := hcop.pow
    have hdvd_prod : (r.den : ℤ) ^ n ∣ d * r.num ^ n := ⟨m, by linarith⟩
    rw [mul_comm] at hdvd_prod
    exact hcop_pow.symm.dvd_of_dvd_mul_left hdvd_prod

  by_contra hden_ne_one
  have hbpos : 1 < r.den := by have := r.den_pos; omega
  have hle : ∀ n : ℕ, r.den ^ n ≤ d.natAbs := by
    intro n
    have h1 : (↑(r.den ^ n) : ℤ) ∣ d := by push_cast; exact hden_dvd n
    have h2 : (↑(r.den ^ n) : ℤ) ≤ |d| :=
      Int.le_of_dvd (abs_pos.mpr hd) ((dvd_abs (↑(r.den ^ n)) d).mpr h1)
    rw [Int.abs_eq_natAbs] at h2
    exact_mod_cast h2
  have hgrow : d.natAbs < r.den ^ (d.natAbs + 1) := by
    have h1 : d.natAbs < 2 ^ d.natAbs := Nat.lt_two_pow_self
    have h2 : 2 ^ d.natAbs ≤ r.den ^ d.natAbs := Nat.pow_le_pow_left hbpos _
    have h3 : r.den ^ d.natAbs ≤ r.den ^ (d.natAbs + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    linarith
  linarith [hle (d.natAbs + 1)]

/-- The operator attached to a function `f` on `G`: `∑ g, f g • ρ g`. When
`f` is a class function, this operator commutes with every `ρ h`, so by
Schur's lemma it is a scalar for an irreducible `ρ`. -/
private noncomputable def repOfFun {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (f : G → k) : V →ₗ[k] V :=
  ∑ g : G, f g • ρ g

/-- `repOfFun ρ f` is the image of the group-algebra element with coefficients
`f` under the algebra homomorphism attached to `ρ`. -/
private theorem repOfFun_eq_asAlgebraHom
    {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (f : G → k) :
    repOfFun ρ f = ρ.asAlgebraHom (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)) := by
  simp only [repOfFun, Representation.asAlgebraHom, MonoidAlgebra.lift_apply]
  rw [Finsupp.sum_fintype _ _ (by intro g; simp)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]

/-- If `f` is a class function, `repOfFun ρ f` commutes with `ρ h` for every
`h`, by reindexing the sum by conjugation by `h`. -/
private theorem repOfFun_comm_of_classFunction
    {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (f : G → k)
    (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) (h : G) :
    (repOfFun ρ f) ∘ₗ (ρ h) = (ρ h) ∘ₗ (repOfFun ρ f) := by
  ext v
  simp only [repOfFun, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  have mul_apply : ∀ (a b : G) (w : V), (ρ a) ((ρ b) w) = (ρ (a * b)) w := fun a b w => by
    rw [← LinearMap.comp_apply]
    exact congr_fun (congr_arg DFunLike.coe (ρ.map_mul a b).symm) w
  simp_rw [mul_apply]
  rw [← Fintype.sum_equiv ((Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)) _ _ (fun x => ?_)]
  show f x • (ρ (h * x)) v = f (h * x * h⁻¹) • (ρ (h * x * h⁻¹ * h)) v
  rw [hf x h, show h * x * h⁻¹ * h = h * x from by group]

/-- For an irreducible representation over an algebraically closed field,
`repOfFun ρ f` is a scalar whenever `f` is a class function: it is an
intertwining operator, and Schur's lemma says every intertwining operator
of an irreducible representation is a scalar. -/
private theorem irred_rep_class_fun_scalar
    {k : Type*} [Field k] [IsAlgClosed k]
    {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible]
    (f : G → k) (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) :
    ∃ c : k, repOfFun ρ f = c • LinearMap.id := by
  have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) (k := k)
  let T : ρ.IntertwiningMap ρ :=
    { toLinearMap := repOfFun ρ f
      isIntertwining' := repOfFun_comm_of_classFunction ρ f hf }
  obtain ⟨c, hc⟩ := hbij.2 T
  exact ⟨c, by
    have h1 : T.toLinearMap = repOfFun ρ f := rfl
    rw [← h1, ← hc]; ext v; simp [Algebra.algebraMap_eq_smul_one]⟩

/-- Taking `f g = χ(g⁻¹)`: the operator `repOfFun ρ f` is a scalar `c`,
and comparing traces with character orthogonality gives
`c * dim ρ = |G|`. -/
private theorem rep_conj_char_eq_scalar
    {k : Type*} [Field k] [IsAlgClosed k]
    {G : Type*} [Group G] [Fintype G] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    ∃ c : k, repOfFun ρ (fun g => ρ.character g⁻¹) = c • LinearMap.id ∧
      c * (Module.finrank k V : k) = (Nat.card G : k) := by

  have hcf : ∀ g h : G, ρ.character (h * g * h⁻¹)⁻¹ = ρ.character g⁻¹ := by
    intro g h
    rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ from by group]
    exact Representation.char_conj ρ g⁻¹ h

  obtain ⟨c, heq⟩ := irred_rep_class_fun_scalar ρ (fun g => ρ.character g⁻¹) hcf
  refine ⟨c, heq, ?_⟩

  have htrace := congr_arg (LinearMap.trace k V) heq
  rw [LinearMap.map_smul_of_tower, LinearMap.trace_id, smul_eq_mul] at htrace
  simp only [repOfFun, map_sum, LinearMap.map_smul_of_tower, smul_eq_mul] at htrace

  have key : ∑ g : G, ρ.character g * ρ.character g⁻¹ = c * ↑(Module.finrank k V) := by
    rw [← htrace]
    simp only [Representation.character]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp [inv_inv])

  have hortho : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : k) := by
    have h := Representation.char_orthonormal ρ ρ
    simp only [show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl ρ⟩, ite_true] at h
    have hne : (Nat.card G : k) ≠ 0 := Invertible.ne_zero _
    exact mul_left_cancel₀ (inv_ne_zero hne) (h.trans (inv_mul_cancel₀ hne).symm)
  exact key.symm.trans hortho

/-- Coefficients of powers of a group-algebra element with integral
coefficients stay integral: the coefficient of a product is a sum of
products of coefficients. -/
private lemma monoidAlgebra_pow_isIntegral_general
    {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    (φ : MonoidAlgebra k G) (hφ : ∀ g : G, IsIntegral ℤ (φ.coeff g))
    (n : ℕ) : ∀ g : G, IsIntegral ℤ ((φ ^ n).coeff g) := by
  induction n with
  | zero =>
    intro g
    simp only [pow_zero]
    by_cases hg : g = 1
    · subst hg; simp [MonoidAlgebra.one_def]; exact isIntegral_one
    · simp [MonoidAlgebra.one_def, hg]; exact isIntegral_zero
  | succ m ih =>
    intro g
    rw [pow_succ]
    classical
    have hmul : (φ ^ m * φ).coeff g =
        ∑ p ∈ (Finset.univ (α := G × G)).filter (fun p => p.1 * p.2 = g),
          (φ ^ m).coeff p.1 * φ.coeff p.2 := by
      apply MonoidAlgebra.coeff_mul_antidiag
      simp
    rw [hmul]
    apply IsIntegral.sum
    intro p _
    exact (ih p.1).mul (hφ p.2)

private theorem integral_character {G k V : Type*} [Group G] [Finite G] [Field k]
    [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) : IsIntegral ℤ (ρ.character g) := by
  rw [Representation.character, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_sum fun x hx => ?_
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).2
    (Polynomial.isRoot_of_mem_roots hx)).exists_hasEigenvector
  have heq : x ^ orderOf g = 1 := smul_left_injective (R := k) hv.2 <| by
    simp [← hv.pow_apply, ← map_pow]
  exact IsIntegral.of_pow (orderOf_pos g) (heq ▸ isIntegral_one)

/-- The `Nat.card` form of the dimension-divides-order theorem. The scalar
`c` from `rep_conj_char_eq_scalar` equals `|G| / dim ρ` in `k`, and its
powers have integral trace, so `|G| / dim ρ` is an integer. -/
private theorem mainTheorem_dim_dvd_card_charZero
    {G : Type u} [Group G] [Fintype G]
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [NeZero (Nat.card G : k)]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ∣ Nat.card G := by
  set d := Module.finrank k V

  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 := Representation.IsIrreducible.finrank_intertwiningMap_self ρ
    have hzero : Module.finrank k (V →ₗ[k] V) = 0 := by
      rw [Module.finrank_linearMap]; simp [show Module.finrank k V = 0 from h0]
    have hss : Subsingleton (V →ₗ[k] V) := Module.finrank_zero_iff.mp hzero
    have h2 : Module.finrank k (ρ.IntertwiningMap ρ) = 0 := Module.finrank_zero_iff.mpr
      ((Representation.IntertwiningMap.toLinearMap_injective ρ ρ).subsingleton)
    linarith
  have hdk_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)

  obtain ⟨c, hcf, hcd⟩ := rep_conj_char_eq_scalar ρ

  set r : ℚ := (Nat.card G : ℚ) / (d : ℚ)
  have hd_rat_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  have hc_eq : c = algebraMap ℚ k r := by
    have h1 : c = (Nat.card G : k) * (d : k)⁻¹ := by
      rw [← hcd, mul_assoc, mul_inv_cancel₀ hdk_ne, mul_one]
    rw [h1]; simp [r, map_div₀]; ring

  have hf_int : ∀ g : G, IsIntegral ℤ (ρ.character g⁻¹) := fun g =>
    integral_character ρ g⁻¹

  have hρf : repOfFun ρ (fun g => ρ.character g⁻¹) = (algebraMap ℚ k r) • LinearMap.id := by
    rw [hcf, hc_eq]

  have h_pow_int : ∀ n : ℕ, ∃ m : ℤ, (d : ℚ) * r ^ n = ↑m := by
    intro n
    set φ : MonoidAlgebra k G :=
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => ρ.character g⁻¹))
    have hbase : ∀ g : G, IsIntegral ℤ (φ.coeff g) := by
      intro g; simp [φ, Finsupp.equivFunOnFinite]; exact hf_int g

    have hpow : (repOfFun ρ (fun g => ρ.character g⁻¹)) ^ n =
        ((algebraMap ℚ k r) ^ n) • (LinearMap.id : V →ₗ[k] V) := by
      rw [hρf]; change ((algebraMap ℚ k r) • (1 : Module.End k V)) ^ n = _
      rw [smul_pow, one_pow]; rfl

    have htrace_eq : LinearMap.trace k V ((repOfFun ρ (fun g => ρ.character g⁻¹)) ^ n) =
        (d : k) * (algebraMap ℚ k r) ^ n := by
      rw [hpow, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

    have htrace_sum : LinearMap.trace k V ((repOfFun ρ (fun g => ρ.character g⁻¹)) ^ n) =
        ∑ g : G, (φ ^ n).coeff g * LinearMap.trace k V (ρ g) := by
      rw [repOfFun_eq_asAlgebraHom, ← map_pow]
      simp only [Representation.asAlgebraHom, MonoidAlgebra.lift_apply]
      rw [Finsupp.sum_fintype _ _ (by intro g; simp), map_sum]
      congr 1; ext g; rw [LinearMap.map_smul, smul_eq_mul]

    have htrace_int : IsIntegral ℤ (LinearMap.trace k V
        ((repOfFun ρ (fun g => ρ.character g⁻¹)) ^ n)) := by
      rw [htrace_sum]; apply IsIntegral.sum; intro g _
      exact (monoidAlgebra_pow_isIntegral_general φ hbase n g).mul (integral_character ρ g)

    rw [htrace_eq] at htrace_int
    have hrat : (d : k) * (algebraMap ℚ k r) ^ n = algebraMap ℚ k ((d : ℚ) * r ^ n) := by
      push_cast; ring
    rw [hrat] at htrace_int
    have hq_int : IsIntegral ℤ ((d : ℚ) * r ^ n) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ k).injective).mp htrace_int
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq_int
    exact ⟨z, by exact_mod_cast hz.symm⟩

  have hr_int : ∃ z : ℤ, r = ↑z :=
    rat_int_of_pow_int r (d : ℤ) (by exact_mod_cast hd_ne) h_pow_int

  obtain ⟨z, hz⟩ := hr_int
  have hr_pos : (0 : ℚ) < r := by
    apply div_pos
    · exact_mod_cast Nat.card_pos
    · exact_mod_cast Nat.pos_of_ne_zero hd_ne
  have hz_pos : 0 < z := by
    have : (0 : ℚ) < (z : ℚ) := hz ▸ hr_pos; exact_mod_cast this
  have key : d * z.toNat = Nat.card G := by
    have h1 : (d : ℚ) * r = (Nat.card G : ℚ) := mul_div_cancel₀ _ hd_rat_ne
    rw [hz] at h1
    have h2 : (d : ℤ) * z = (Nat.card G : ℤ) := by exact_mod_cast h1
    zify; rw [Int.toNat_of_nonneg hz_pos.le]; exact_mod_cast h2
  exact ⟨z.toNat, key.symm⟩

/-- **Dimension of an irreducible representation divides the group order.**
If `ρ` is an irreducible representation of a finite group `G` over an
algebraically closed field `k` of characteristic zero, then
`dim_k ρ ∣ |G|`. In particular, over `ℂ`, every irreducible degree divides
the order of the group. -/
theorem irred_dim_dvd_card
    {G : Type u} [Group G] [Fintype G] {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ∣ Fintype.card G := by
  let : NeZero (Nat.card G : k) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
  rw [← Nat.card_eq_fintype_card]
  exact mainTheorem_dim_dvd_card_charZero ρ

end CharacterTheory


namespace OrbitPartition

open Finset Submodule Module

variable {E G V : Type*} {K : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The rank counts dimensions of spans and keeps the input indices distinct. -/
noncomputable def vectorRank [DecidableEq E] (w : E → V) : Rank E where
  r s := finrank K (span K (w '' (s : Set E)))
  mono h := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
  bound s := by
    classical
    calc
      _ = Set.finrank K (↑(s.image w) : Set V) := by rw [Finset.coe_image]; rfl
      _ ≤ (s.image w).card := finrank_span_finset_le_card _
      _ ≤ s.card := Finset.card_image_le
  submod s t := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
    apply le_trans _ (Submodule.finrank_sup_add_finrank_inf_eq _ _).le
    apply Nat.add_le_add_left
    apply Submodule.finrank_mono
    apply le_inf <;> apply Submodule.span_mono <;> apply Set.image_mono
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right

theorem indep_iff_rank [DecidableEq E] (w : E → V) (s : Finset E) :
    LinearIndepOn K w (s : Set E) ↔ (vectorRank (K := K) w).r s = s.card := by
  change LinearIndependent K (fun g : (s : Set E) => w ↑g) ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card s = finrank K (span K _) ↔ finrank K (span K (w '' (s : Set E))) = s.card
  rw [Set.image_eq_range w (s : Set E), Fintype.card_coe, eq_comm]

variable [Group G] [Fintype G]

/-- Summing intersections over all left translates counts each pair once. -/
theorem overlap_sum [DecidableEq G] (b s : Finset G) :
    ∑ g : G, (b.filter (fun x => g * x ∈ s)).card = b.card * s.card := by
  classical
  simp only [Finset.card_eq_sum_ones (s := b.filter _), Finset.sum_filter]
  rw [Finset.sum_comm]
  have h (x : G) : (∑ g : G, if g * x ∈ s then 1 else 0) = s.card := by
    calc
      _ = ∑ g : G, if g ∈ s then 1 else 0 := Equiv.sum_comp (Equiv.mulRight x) (fun g => if g ∈ s then 1 else 0)
      _ = _ := by rw [← Finset.sum_filter]; simp
  simp_rw [h]
  simp

variable (ρ : Representation K G V) (v : V)

omit [Fintype G] [FiniteDimensional K V] in
theorem orbit_span [ρ.IsIrreducible] (hv : v ≠ 0) :
    span K (Set.range fun g => ρ g v) = ⊤ := by
  let P : Subrepresentation ρ := ⟨span K (Set.range fun g => ρ g v), by
    intro g y hy
    apply (show span K (Set.range fun h => ρ h v) ≤ Submodule.comap (ρ g) (span K (Set.range fun h => ρ h v)) from ?_) hy
    apply span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact subset_span ⟨g*h, by simp⟩⟩
  have hvp : v ∈ P := by
    change v ∈ span K _
    exact subset_span ⟨1, by simp⟩
  rcases eq_bot_or_eq_top P with h | h
  · rw [h] at hvp
    exact False.elim (hv hvp)
  · exact congrArg Subrepresentation.toSubmodule h

theorem orbit_density [DecidableEq G] [ρ.IsIrreducible] (hv : v ≠ 0) (s : Finset G) :
    finrank K V * s.card ≤ Fintype.card G * (vectorRank (K := K) (fun g => ρ g v)).r s := by
  classical
  let w (g : G) := ρ g v
  obtain ⟨t, -, -, ht, hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K w)
    (Set.empty_subset (Set.univ : Set G))
  let b := t.toFinset
  have hspan : span K (w '' t) = ⊤ := by
    apply top_unique
    rw [← orbit_span ρ v hv]
    exact Submodule.span_le.mpr (by simpa [w] using ht)
  have hb : LinearIndepOn K w (b : Set G) := by simpa [b] using hi
  have hcard : b.card = finrank K V := by
    have h0 := (indep_iff_rank w b).mp hb
    change finrank K (span K (w '' (b : Set G))) = b.card at h0
    have he : (b : Set G) = t := Set.coe_toFinset _
    rw [he, hspan, finrank_top] at h0
    exact h0.symm
  have hbound (g : G) : (b.filter (fun x => g * x ∈ s)).card ≤ (vectorRank (K := K) w).r s := by
    let a := b.filter (fun x => g*x ∈ s)
    have hra : LinearIndependent K (fun x : a => w x) := hb.mono (filter_subset _ _)
    have hrho : (ρ g).ker = ⊥ := LinearMap.ker_eq_bot.mpr (by
      intro x y h
      have := congrArg (ρ g⁻¹) h
      simpa [← Module.End.mul_apply, ← map_mul] using this)
    have hli : LinearIndependent K (fun x : a => w (g*x)) := by
      simpa [Function.comp_def, w] using hra.map' (ρ g) hrho
    have hle : Set.range (fun x : a => w (g*x)) ⊆ w '' (s : Set G) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (mem_filter.mp x.property).2, rfl⟩
    have hd := Submodule.finrank_mono (Submodule.span_mono (R := K) hle)
    rw [finrank_span_eq_card hli, Fintype.card_coe] at hd
    exact hd
  calc
    _ = ∑ g : G, (b.filter (fun x => g*x ∈ s)).card := by rw [overlap_sum, hcard]
    _ ≤ ∑ _g : G, (vectorRank (K := K) w).r s := sum_le_sum (fun g _ => hbound g)
    _ = _ := by simp [w]

/-- Orbit partition for any field admitting the necessary divisibility. -/
theorem orbit_partition_of_card [ρ.IsIrreducible] (hv : v ≠ 0) (k : ℕ)
    (hk : finrank K V * k = Fintype.card G) :
    ∃ c : G → Fin k, ∀ j, LinearIndepOn K (fun g => ρ g v) {g | c g = j} ∧
      span K ((fun g => ρ g v) '' {g | c g = j}) = ⊤ := by
  classical
  have hd : 0 < finrank K V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
  have hk0 : k ≠ 0 := by rintro rfl; exact (Fintype.card_pos (α := G)).ne' (by simpa using hk.symm)
  let : NeZero k := ⟨hk0⟩
  let w (g : G) := ρ g v
  let r := vectorRank (K := K) w
  obtain ⟨c, hc⟩ := partition (univ : Finset G) (fun _ : Fin k => r) (by
    intro s _
    have h := orbit_density ρ v hv s
    rw [← hk, Nat.mul_assoc] at h
    simpa [r, w] using Nat.le_of_mul_le_mul_left h hd)
  have hdim (i : Fin k) : (piece c univ i).card ≤ finrank K V := by
    rw [← hc i]
    exact Submodule.finrank_le _
  have hsum : ∑ i, (piece c univ i).card = ∑ _i : Fin k, finrank K V := by
    rw [piece_sum]; simpa [mul_comm] using hk.symm
  have hcard (i : Fin k) : (piece c univ i).card = finrank K V := by
    by_contra ne
    have hlt := sum_lt_sum (s := (univ : Finset (Fin k))) (fun j _ => hdim j)
      ⟨i, mem_univ _, lt_of_le_of_ne (hdim i) ne⟩
    omega
  refine ⟨c, fun i => ?_⟩
  have hset : (piece c univ i : Set G) = {g | c g = i} := by ext g; simp [piece]
  rw [← hset]
  exact ⟨(indep_iff_rank w _).mpr (hc i), Submodule.eq_top_of_finrank_eq ((hc i).trans (hcard i))⟩

/-- The answer to MO253135, for every nonzero vector, counting by group element. -/
theorem irreducible_orbit_partition {G K V : Type} [Group G] [Fintype G] [Field K]
    [IsAlgClosed K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) :
    ∃ c : G → Fin (Fintype.card G / finrank K V), ∀ j,
      LinearIndepOn K (fun g => ρ g v) {g | c g = j} ∧
      span K ((fun g => ρ g v) '' {g | c g = j}) = ⊤ :=
  orbit_partition_of_card ρ v hv _ (Nat.mul_div_cancel' (CharacterTheory.irred_dim_dvd_card ρ))

end OrbitPartition
