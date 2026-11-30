import Mathlib

/-! Powers of two as perfect matching counts. Original question by Turbo at
https://mathoverflow.net/questions/273408. The companion README gives published
inputs, including Behmaram and Friedland’s planar upper bound. -/

/-! Bipartite maps, using a left-to-right edge as a dart every other
step around a face. Thus face size in this representation is half the
ordinary boundary length, including for bridges. -/

namespace MatchingGenus

abbrev Edges {t : ℕ} (a : Fin t → Fin t → Bool) := {v : Fin t × Fin t // a v.1 v.2}

structure Ribbon {t : ℕ} (a : Fin t → Fin t → Bool) (g : ℕ) where
  left : Equiv.Perm (Edges a)
  right : Equiv.Perm (Edges a)
  left_cycle : ∀ x y, left.SameCycle x y ↔ x.1.1 = y.1.1
  right_cycle : ∀ x y, right.SameCycle x y ↔ x.1.2 = y.1.2
  faces : ℕ
  components : ℕ
  face : Edges a → Fin faces
  face_surj : Function.Surjective face
  face_cycle : ∀ x y, face x = face y ↔ (left * right).SameCycle x y
  component : Edges a → Fin components
  component_surj : Function.Surjective component
  component_rel : ∀ x y, component x = component y ↔
    Relation.EqvGen (fun u v : Edges a => left u = v ∨ right u = v) x y
  euler : 2*t + faces + 2*g = Fintype.card (Edges a) + 2*components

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

abbrev Neighbors {t : ℕ} (a : Fin t → Fin t → Bool) (i : Fin t) := {j // a i j}

abbrev Matchings {t : ℕ} (a : Fin t → Fin t → Bool) :=
  {σ : Equiv.Perm (Fin t) // ∀ i, a i (σ i)}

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

/-- The squared determinant bound from the surface Pfaffian formula and
Hadamard, isolated as the external input to the sharper estimates. -/
def SurfaceBound {t : ℕ} (a : Fin t → Fin t → Bool) (g : ℕ) : Prop :=
  (Fintype.card (Matchings a) : ℚ)^2 ≤ (4:ℚ)^g * ∏ i, (Fintype.card (Neighbors a i) : ℚ)

theorem sharp_exponent_of_surface_bound {t g n : ℕ} {a : Fin t → Fin t → Bool}
    (ht : 0<t) (r : Ribbon a g) (hm : Fintype.card (Matchings a) = 2^n)
    (hp : SurfaceBound a g) : n < t+2*g := by
  have mpos : 0 < Fintype.card (Matchings a) := by rw [hm]; positivity
  obtain ⟨m⟩ := Fintype.card_pos_iff.mp mpos
  let i : Fin t := ⟨0,ht⟩
  let edge : Edges a := ⟨⟨i,m.val i⟩,m.property i⟩
  have hcpos := (r.component edge).isLt
  have hed : Fintype.card (Edges a) < 4*t+4*g := by have := edge_budget r; omega
  have hprod : (∏ i, (Fintype.card (Neighbors a i) : ℚ)) < 4^t * (5/4 : ℚ)^(4*g) := by
    calc
      _ ≤ _ := degree_product a
      _ < (1024/625:ℚ)^t * (5/4:ℚ)^(4*t+4*g) := by gcongr; norm_num
      _ = _ := by rw [pow_add,pow_mul,← mul_assoc,← mul_pow]; norm_num
  have upper : (4:ℚ)^n < 4^(t+2*g) := by
    calc
      (4:ℚ)^n = (Fintype.card (Matchings a) : ℚ)^2 := by
        rw [hm,Nat.cast_pow,Nat.cast_ofNat,← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ _ := hp
      _ < 4^g * (4^t * (5/4:ℚ)^(4*g)) := mul_lt_mul_of_pos_left hprod (by positivity)
      _ ≤ 4^g * (4^t * 4^g) := by rw [pow_mul]; gcongr; norm_num
      _ = 4^(t+2*g) := by rw [pow_add, two_mul, pow_add]; ring
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<4)).1 upper

end MatchingGenus

namespace MatchingLayers

abbrev Perfect {X : Type*} (a : X → X → Bool) :=
  {σ : Equiv.Perm X // ∀ i, a i (σ i)}

def split {X : Type*} [DecidableEq X] (a : X → X → Bool) (u : X) :
    Option X → Option X → Bool
  | none, none => true
  | none, some j => decide (j = u)
  | some i, none => a i u
  | some i, some j => a i j

private theorem twins {X : Type*} [DecidableEq X] (a : X → X → Bool) (u : X) (i j : Option X) :
    split a u i (Equiv.swap none (some u) j) = split a u i j := by
  cases j with
  | none => cases i <;> simp [split]
  | some k =>
    by_cases h : k = u
    · subst k; cases i <;> simp [split]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]

private theorem lift_criterion {X : Type*} [DecidableEq X] (a : X → X → Bool)
    (u : X) (p : Option X) (σ : Equiv.Perm X) :
    (∀ i, split a u i (Equiv.Perm.decomposeOption.symm (p,σ) i)) ↔
      (p = none ∨ p = some u) ∧ (∀ i, a i (σ i)) := by
  change (∀ i, split a u i (Equiv.swap none p (σ.optionCongr i))) ↔ _
  have ordinary : (∀ i, split a u i (σ.optionCongr i)) ↔ ∀ i, a i (σ i) := by
    constructor
    · intro h i; exact h (some i)
    · intro h i; cases i with
      | none => rfl
      | some i => exact h i
  cases p with
  | none => simpa using ordinary
  | some k =>
    by_cases h : k = u
    · subst k; simpa only [twins, Option.some.injEq, or_true, true_and] using ordinary
    · constructor
      · intro all
        have bad := all none
        simp [split,h] at bad
      · simp [h]

private def marked {X : Type*} (u : X) : Bool ≃ {p : Option X // p=none ∨ p=some u} where
  toFun b := if b then ⟨some u,Or.inr rfl⟩ else ⟨none,Or.inl rfl⟩
  invFun p := p.val.isSome
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨p,h|h⟩ <;> subst p <;> rfl

/-- Splitting the terminal doubles the number of perfect matchings. -/
def split_equiv {X : Type*} [DecidableEq X] (a : X → X → Bool) (u : X) :
    Bool × Perfect a ≃ Perfect (split a u) :=
  ((Equiv.prodCongr (marked u) (Equiv.refl (Perfect a))).trans Equiv.subtypeProdEquivProd.symm).trans
    (Equiv.Perm.decomposeOption.symm.subtypeEquiv (fun ⟨p,σ⟩ => (lift_criterion a u p σ).symm))

def flip_equiv {X : Type*} (a : X → X → Bool) : Perfect a ≃ Perfect (fun i j => a j i) where
  toFun σ := ⟨σ.val.symm,fun i => by simpa using σ.property (σ.val.symm i)⟩
  invFun σ := ⟨σ.val.symm,fun i => by simpa using σ.property (σ.val.symm i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Side : ℕ → Type
  | 0 => PUnit
  | n+1 => Option (Side n)

instance sideEq : (n : ℕ) → DecidableEq (Side n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => letI := sideEq n; inferInstanceAs (DecidableEq (Option (Side n)))

instance sideFinite : (n : ℕ) → Fintype (Side n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => letI := sideFinite n; inferInstanceAs (Fintype (Option (Side n)))

def tip : (n : ℕ) → Side n
  | 0 => PUnit.unit
  | _+1 => none

def graph : (n : ℕ) → Side n → Side n → Bool
  | 0 => fun _ _ => true
  | n+1 => fun i j => split (graph n) (tip n) j i

theorem side_size (n : ℕ) : Fintype.card (Side n) = n+1 := by
  induction n with
  | zero => exact Fintype.card_punit
  | succ n ih =>
    change Fintype.card (Option (Side n)) = n+1+1
    simp only [Fintype.card_option, ih]

theorem matchings (n : ℕ) : Fintype.card (Perfect (graph n)) = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e := (split_equiv (graph n) (tip n)).trans (flip_equiv _)
    change Fintype.card (Perfect (fun i j => split (graph n) (tip n) j i)) = _
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

end MatchingLayers

namespace MatchingLayers

abbrev Location := ℕ × Bool

/-- The two colors exchange roles after each terminal split. -/
def placement : (n : ℕ) → (Side n → Location) × (Side n → Location)
  | 0 => (fun _ => (0,false), fun _ => (1,false))
  | n+1 =>
    (fun | none => (n+1,true) | some x => (placement n).2 x,
     fun | none => (n+2,false) | some x => (placement n).1 x)

private theorem positions (n : ℕ) :
    (∀ x, ((placement n).1 x).1 ≤ n) ∧
    (∀ x, ((placement n).2 x).1 ≤ n+1) ∧
    (∀ x, ((placement n).2 x).1 = n+1 → x = tip n) ∧
    (placement n).2 (tip n) = (n+1,false) ∧
    Function.Injective (Sum.elim (placement n).1 (placement n).2) := by
  induction n with
  | zero =>
    refine ⟨fun _ => le_rfl,fun _ => le_rfl,fun x _ => by cases x; rfl,rfl,?_⟩
    rintro (x|x) (y|y) h <;> cases x <;> cases y <;> first | rfl | contradiction
  | succ n ih =>
    obtain ⟨left, right, last, tippos, inj⟩ := ih
    have old_ne (y : Side n) : (placement n).2 y ≠ (n+1,true) := by
      intro h
      have := last y (congrArg Prod.fst h)
      simp [this,tippos] at h
    refine ⟨?_,?_,?_,rfl,?_⟩
    · rintro (_|x)
      · exact le_rfl
      · exact right x
    · rintro (_|x)
      · exact le_rfl
      · exact (left x).trans (by omega)
    · rintro (_|x) h
      · rfl
      · change ((placement n).1 x).1 = n+2 at h
        have := left x; omega
    · rintro (x|x) (y|y) he
      · cases x <;> cases y
        · rfl
        · exact False.elim (old_ne _ he.symm)
        · exact False.elim (old_ne _ he)
        · exact congrArg _ (congrArg some (Sum.inr.inj (inj (a₁ := Sum.inr _) (a₂ := Sum.inr _) he)))
      · cases x <;> cases y
        · have h := congrArg Prod.fst he; change _+1 = _+2 at h; omega
        · rename_i z; have h := congrArg Prod.fst he; have := left z; dsimp [Sum.elim,placement] at h; omega
        · rename_i z; have h := congrArg Prod.fst he; have := right z; dsimp [Sum.elim,placement] at h; omega
        · have eq := inj (a₁ := Sum.inr _) (a₂ := Sum.inl _) he; contradiction
      · cases x <;> cases y
        · have h := congrArg Prod.fst he; change _+2 = _+1 at h; omega
        · rename_i z; have h := congrArg Prod.fst he; have := right z; dsimp [Sum.elim,placement] at h; omega
        · rename_i z; have h := congrArg Prod.fst he; have := left z; dsimp [Sum.elim,placement] at h; omega
        · have eq := inj (a₁ := Sum.inl _) (a₂ := Sum.inr _) he; contradiction
      · cases x <;> cases y
        · rfl
        · rename_i z; have h := congrArg Prod.fst he; have := left z; dsimp [Sum.elim,placement] at h; omega
        · rename_i z; have h := congrArg Prod.fst he; have := left z; dsimp [Sum.elim,placement] at h; omega
        · exact congrArg _ (congrArg some (Sum.inl.inj (inj (a₁ := Sum.inl _) (a₂ := Sum.inl _) he)))

theorem placement_injective (n : ℕ) : Function.Injective (Sum.elim (placement n).1 (placement n).2) :=
  (positions n).2.2.2.2

private def adjacent (x y : Location) : Prop := x.1+1=y.1 ∨ y.1+1=x.1

theorem graph_adjacent (n : ℕ) (x y : Side n) (h : graph n x y) :
    adjacent ((placement n).1 x) ((placement n).2 y) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have tippos := (positions n).2.2.2.1
    cases x with
    | none =>
      cases y with
      | none => exact Or.inl rfl
      | some y =>
        change graph n y (tip n) = true at h
        have q := ih _ _ h; rw [tippos] at q
        exact q.symm
    | some x =>
      cases y with
      | none =>
        have h' : x = tip n := by simpa [graph,split] using h
        subst x; change adjacent _ (n+2,false); rw [show (placement (n+1)).1 (some (tip n)) = _ from tippos]
        exact Or.inl rfl
      | some y => exact (ih y x h).symm

abbrev Point := ℝ × ℝ

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
private theorem sgn_injective : Function.Injective sgn := by
  intro x y h; cases x <;> cases y <;> norm_num [sgn] at *

def point (v : Location) : Point :=
  if v.1 % 2 = 0 then (sgn v.2*(v.1+1),0) else (0,sgn v.2*(v.1+1))

/-- A line segment joins consecutive orthogonal axes. Its open points
have taxicab radius strictly between the radii of the two layers. -/
def segment (i : ℕ) (b c : Bool) (u : ℝ) : Point :=
  if i % 2 = 0 then (sgn b*(i+1)*(1-u),sgn c*(i+2)*u)
  else (sgn c*(i+2)*u,sgn b*(i+1)*(1-u))

def radius (p : Point) : ℝ := |p.1| + |p.2|

theorem point_radius (i : ℕ) (b : Bool) : radius (point (i,b)) = i+1 := by
  unfold point; split <;> simp only [radius,abs_mul,sgn_abs,
    one_mul,abs_zero,add_zero,zero_add,abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)]

theorem segment_radius (i : ℕ) (b c : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    radius (segment i b c u) = i+1+u := by
  unfold segment; split <;>
    simp only [radius,abs_mul,sgn_abs,one_mul,abs_of_nonneg h0,
      abs_of_nonneg (sub_nonneg.2 h1),abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ i+2)] <;> ring

theorem distinct_points {i j : ℕ} {b c : Bool} (h : point (i,b) = point (j,c)) : i=j ∧ b=c := by
  have rad := congrArg radius h
  rw [point_radius,point_radius] at rad
  have h' : (i:ℝ)=j := by linarith
  have hij : i=j := by exact_mod_cast h'
  subst j
  refine ⟨rfl,?_⟩
  by_cases e : i%2=0 <;> cases b <;> cases c <;> simp_all [point,sgn] <;> linarith

theorem open_segment_disjoint {i j : ℕ} {b c d e : Bool} {u v : ℝ}
    (u0 : 0<u) (u1 : u<1) (v0 : 0<v) (v1 : v<1)
    (h : segment i b c u = segment j d e v) : i=j ∧ b=d ∧ c=e ∧ u=v := by
  have hr := congrArg radius h
  rw [segment_radius _ _ _ u0.le u1.le,segment_radius _ _ _ v0.le v1.le] at hr
  have ord (k l : ℕ) (hkl : k<l) : (k:ℝ)+1 ≤ l := by exact_mod_cast hkl
  have hij : i=j := by
    rcases lt_trichotomy i j with hlt|heq|hgt
    · linarith [ord _ _ hlt]
    · exact heq
    · linarith [ord _ _ hgt]
  subst j
  have huv : u=v := by linarith
  subst v
  have hp : (0:ℝ) < ((i:ℝ)+1)*(1-u) := by positivity
  have hq : (0:ℝ) < ((i:ℝ)+2)*u := by positivity
  have left : sgn b*((i:ℝ)+1)*(1-u) = sgn d*((i:ℝ)+1)*(1-u) → b=d := by
    intro eq; rw [mul_assoc,mul_assoc] at eq; exact sgn_injective (mul_right_cancel₀ hp.ne' eq)
  have right : sgn c*((i:ℝ)+2)*u = sgn e*((i:ℝ)+2)*u → c=e := by
    intro eq; rw [mul_assoc,mul_assoc] at eq; exact sgn_injective (mul_right_cancel₀ hq.ne' eq)
  by_cases parity : i%2=0
  · simp only [segment,if_pos parity,Prod.mk.injEq] at h
    exact ⟨rfl,left h.1,right h.2,rfl⟩
  · simp only [segment,if_neg parity,Prod.mk.injEq] at h
    exact ⟨rfl,left h.2,right h.1,rfl⟩

theorem no_vertex_inside (i j : ℕ) (b c d : Bool) {u : ℝ} (h0 : 0<u) (h1 : u<1) :
    point (j,d) ≠ segment i b c u := by
  intro h
  have hr := congrArg radius h
  rw [point_radius,segment_radius _ _ _ h0.le h1.le] at hr
  by_cases le : j ≤ i
  · have : (j:ℝ) ≤ i := by exact_mod_cast le
    linarith
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1≤j by omega)
    linarith

theorem straight_segment (i : ℕ) (b c : Bool) (u : ℝ) :
    segment i b c u =
      ((1-u)*(point (i,b)).1 + u*(point (i+1,c)).1,
       (1-u)*(point (i,b)).2 + u*(point (i+1,c)).2) := by
  by_cases h : i%2=0
  · have h' : (i+1)%2≠0 := by omega
    simp [segment,point,h,h',Nat.cast_add]; constructor <;> ring
  · have h' : (i+1)%2=0 := by omega
    simp [segment,point,h,h',Nat.cast_add]; constructor <;> ring

end MatchingLayers

namespace MatchingGenus

/-- The least orientable genus among cellular rotation systems.
Graphs with a perfect matching have no isolated vertices. -/
def ExactGenus {t : ℕ} (a : Fin t → Fin t → Bool) (g : ℕ) : Prop :=
  Nonempty (Ribbon a g) ∧ ∀ h < g, ¬ Nonempty (Ribbon a h)

def Represents (n g t : ℕ) : Prop :=
  0 < t ∧ ∃ a : Fin t → Fin t → Bool,
    ExactGenus a g ∧ Fintype.card (Matchings a) = 2^n

def Minimum (n g t : ℕ) : Prop :=
  Represents n g t ∧ ∀ s, Represents n g s → t ≤ s

/-- The proposed fixed-constant two-sided estimate, for nonzero
exponents and genera where the logarithmic denominator is positive. -/
def ProposedEstimate : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < n →
    ∃ t : ℕ, Minimum n g t ∧ (n : ℝ)/(c*Real.log g) < t ∧ (t : ℝ) < n/(d*Real.log g)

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
