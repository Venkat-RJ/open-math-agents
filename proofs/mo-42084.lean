import OMAStatements.S_mo_42084

/-!
The two claims are from Jeff Norden's MathOverflow question 42084.
Holloway and Shattuck, Theorem 3.9, prove the divisibility claim by enumeration
(https://www.researchgate.net/publication/272492907_Commuting_pairs_of_functions_on_a_finite_set).
The proof below uses translation orbits for divisibility and prime factors of
factorials for the centralizer classification.
-/

namespace CommutingMaps

abbrev PairSpace (α : Type*) := {p : (α → α) × (α → α) // p.1 ∘ p.2 = p.2 ∘ p.1}

variable {α : Type*}

private theorem commute_apply (p : PairSpace α) (x : α) :
    p.1.1 (p.1.2 x) = p.1.2 (p.1.1 x) := congrFun p.2 x

variable [AddCommGroup α]

def Equivariant (f : α → α) (r : α) : Prop := ∀ x, f (x+r) = f x+r

def commonTranslations (p : PairSpace α) : AddSubgroup α where
  carrier := {r | Equivariant p.1.1 r ∧ Equivariant p.1.2 r}
  zero_mem' := by constructor <;> intro x <;> simp
  add_mem' := by
    intro r s hr hs
    change Equivariant p.1.1 r ∧ Equivariant p.1.2 r at hr
    change Equivariant p.1.1 s ∧ Equivariant p.1.2 s at hs
    constructor
    · intro x
      rw [← add_assoc, hs.1, hr.1, add_assoc]
    · intro x
      rw [← add_assoc, hs.2, hr.2, add_assoc]
  neg_mem' := by
    intro r hr
    change Equivariant p.1.1 r ∧ Equivariant p.1.2 r at hr
    constructor
    · intro x
      have h := hr.1 (x-r)
      rw [sub_add_cancel] at h
      simpa only [sub_eq_add_neg] using (eq_sub_of_add_eq h.symm)
    · intro x
      have h := hr.2 (x-r)
      rw [sub_add_cancel] at h
      simpa only [sub_eq_add_neg] using (eq_sub_of_add_eq h.symm)

@[simp] theorem mem_common {p : PairSpace α} {r : α} :
    r ∈ commonTranslations p ↔ Equivariant p.1.1 r ∧ Equivariant p.1.2 r := Iff.rfl

abbrev Stratum (S : AddSubgroup α) := {p : PairSpace α // commonTranslations p = S}
abbrev Rotations (S : AddSubgroup α) := α × (S × S)

def shift (r u : α) (f : α → α) (x : α) : α := f (x-r)+r+u

private theorem shift_equivariant (r u a : α) (f : α → α) :
    Equivariant (shift r u f) a ↔ Equivariant f a := by
  unfold Equivariant shift
  constructor
  · intro h x
    have e := h (x+r)
    rw [show x+r+a-r = x+a by abel, show x+r-r = x by abel] at e
    apply add_right_cancel (b := r+u)
    calc
      _ = f (x+a)+r+u := by abel
      _ = f x+r+u+a := e
      _ = _ := by abel
  · intro h x
    rw [show x+a-r = x-r+a by abel, h]
    abel

private def shiftPair {S : AddSubgroup α} (g : Rotations S) (p : Stratum S) : PairSpace α := by
  let r : α := g.1
  let u : α := g.2.1
  let v : α := g.2.2
  have hu : u ∈ commonTranslations p.1 := p.2.symm ▸ g.2.1.property
  have hv : v ∈ commonTranslations p.1 := p.2.symm ▸ g.2.2.property
  refine ⟨(shift r u p.1.1.1,shift r v p.1.1.2), ?_⟩
  funext x
  change shift r u p.1.1.1 (shift r v p.1.1.2 x) = shift r v p.1.1.2 (shift r u p.1.1.1 x)
  unfold shift
  rw [show p.1.1.2 (x-r)+r+v-r = p.1.1.2 (x-r)+v by abel,
    show p.1.1.1 (x-r)+r+u-r = p.1.1.1 (x-r)+u by abel,
    (mem_common.mp hv).1, (mem_common.mp hu).2, commute_apply p.1]
  abel

private def act {S : AddSubgroup α} (g : Rotations S) (p : Stratum S) : Stratum S := by
  refine ⟨shiftPair g p,?_⟩
  apply Eq.trans _ p.2
  ext r
  simp only [mem_common]
  exact and_congr (shift_equivariant _ _ _ _) (shift_equivariant _ _ _ _)

@[simp] theorem act_left {S : AddSubgroup α} (g : Rotations S) (p : Stratum S) (x : α) :
    (act g p).1.1.1 x = shift g.1 g.2.1 p.1.1.1 x := rfl

@[simp] theorem act_right {S : AddSubgroup α} (g : Rotations S) (p : Stratum S) (x : α) :
    (act g p).1.1.2 x = shift g.1 g.2.2 p.1.1.2 x := rfl

private theorem shift_zero (f : α → α) (x : α) : shift 0 0 f x = f x := by simp [shift]

private theorem shift_add (r s u v : α) (f : α → α) (x : α) :
    shift (r+s) (u+v) f x = shift r u (shift s v f) x := by
  unfold shift
  rw [show x-(r+s) = x-r-s by abel]
  abel

instance stratumAction (S : AddSubgroup α) : AddAction (Rotations S) (Stratum S) where
  vadd := act
  zero_vadd p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> funext x <;> exact shift_zero _ _
  add_vadd g h p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> funext x <;> exact shift_add _ _ _ _ _ _

@[simp] theorem vadd_left {S : AddSubgroup α} (g : Rotations S) (p : Stratum S) (x : α) :
    (g +ᵥ p).1.1.1 x = shift g.1 g.2.1 p.1.1.1 x := rfl

@[simp] theorem vadd_right {S : AddSubgroup α} (g : Rotations S) (p : Stratum S) (x : α) :
    (g +ᵥ p).1.1.2 x = shift g.1 g.2.2 p.1.1.2 x := rfl

private theorem zero_output_shift (r : α) (f : α → α) : shift r 0 f = f ↔ Equivariant f r := by
  unfold shift Equivariant
  constructor
  · intro h x
    have he := congrFun h (x+r)
    simpa only [add_sub_cancel_right,add_zero] using he.symm
  · intro h
    funext x
    have he := h (x-r)
    simpa only [sub_add_cancel,add_zero] using he.symm

theorem pure_rotation_fixed {S : AddSubgroup α} (p : Stratum S) (r : α) :
    ((r,(0,0)) : Rotations S) +ᵥ p = p ↔ r ∈ S := by
  constructor
  · intro e
    rw [← p.2]
    apply mem_common.mpr
    constructor
    · apply (zero_output_shift r _).mp
      exact congrArg (fun q : Stratum S ↦ q.1.1.1) e
    · apply (zero_output_shift r _).mp
      exact congrArg (fun q : Stratum S ↦ q.1.1.2) e
  · intro hr
    have hr' : r ∈ commonTranslations p.1 := p.2.symm ▸ hr
    obtain ⟨h₁,h₂⟩ := mem_common.mp hr'
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((zero_output_shift r _).mpr h₁) ((zero_output_shift r _).mpr h₂)

/-- A stabilizing group element is determined by its input rotation. -/
theorem stabilizer_first_injective {S : AddSubgroup α} (p : Stratum S) :
    Function.Injective (fun g : AddAction.stabilizer (Rotations S) p ↦ g.1.1) := by
  intro g h e
  have hg : g.1 +ᵥ p = p := g.2
  have hh : h.1 +ᵥ p = p := h.2
  apply Subtype.ext
  apply Prod.ext e
  apply Prod.ext <;> apply Subtype.ext
  · have e' := congrArg (fun q : Stratum S ↦ q.1.1.1 0) (hg.trans hh.symm)
    simp only [vadd_left,shift,e] at e'
    exact add_left_cancel e'
  · have e' := congrArg (fun q : Stratum S ↦ q.1.1.2 0) (hg.trans hh.symm)
    simp only [vadd_right,shift,e] at e'
    exact add_left_cancel e'

end CommutingMaps

open Finset

namespace CommutingMaps

variable {α : Type*} [AddCommGroup α] [IsAddCyclic α]

/-- Stabilizers in one stratum have order dividing the square of the common translation order. -/
theorem stabilizer_card_dvd {S : AddSubgroup α} (p : Stratum S) :
    Nat.card (AddAction.stabilizer (Rotations S) p) ∣ Nat.card S * Nat.card S := by
  let K := AddAction.stabilizer (Rotations S) p
  let first : K →+ α := (AddMonoidHom.fst α (S × S)).comp K.subtype
  have hfirst : Function.Injective first := stabilizer_first_injective p
  let : IsAddCyclic K := isAddCyclic_of_injective first hfirst
  let back : K →+ S × S := (AddMonoidHom.snd α (S × S)).comp K.subtype
  let : IsAddCyclic back.range := isAddCyclic_of_surjective back.rangeRestrict
    back.rangeRestrict_surjective
  let kernelEquiv : back.ker ≃ S := {
    toFun := fun g ↦ ⟨g.1.1.1, (pure_rotation_fixed p g.1.1.1).mp (by
      have hback : g.1.1.2 = 0 := g.2
      have hfix : g.1.1 +ᵥ p = p := g.1.2
      have he : (g.1.1 : Rotations S) = (g.1.1.1,(0,0)) := Prod.ext rfl hback
      calc
        _ = (g.1.1 : Rotations S) +ᵥ p := congrArg (fun a : Rotations S ↦ a +ᵥ p) he.symm
        _ = p := hfix)⟩
    invFun := fun r ↦ ⟨⟨(r,(0,0)), (pure_rotation_fixed p r).mpr r.2⟩, rfl⟩
    left_inv := by
      intro g
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl (show g.1.1.2 = 0 from g.2).symm
    right_inv := fun _ ↦ rfl }
  have hcard : Nat.card K = Nat.card S * Nat.card back.range := by
    rw [← back.ker.card_mul_index, AddSubgroup.index_ker, Nat.card_congr kernelEquiv]
  have hdiv : Nat.card back.range ∣ Nat.card S := by
    rw [← IsAddCyclic.exponent_eq_card (α := back.range)]
    apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    intro r
    apply Subtype.ext
    apply Prod.ext
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard r.1.1)
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard r.1.2)
  change Nat.card K ∣ Nat.card S * Nat.card S
  rw [hcard]
  exact Nat.mul_dvd_mul_left _ hdiv

variable [Finite α]

theorem orbit_card_dvd {S : AddSubgroup α} (p : Stratum S) :
    Nat.card α ∣ Nat.card (AddAction.orbit (Rotations S) p) := by
  let K := AddAction.stabilizer (Rotations S) p
  let O := AddAction.orbit (Rotations S) p
  have hcard : Nat.card O * Nat.card K = Nat.card α * (Nat.card S * Nat.card S) := by
    rw [← Nat.card_prod, Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup (Rotations S) p)]
    simp only [Nat.card_prod, Rotations]
  obtain ⟨k, hk⟩ := stabilizer_card_dvd p
  change Nat.card S * Nat.card S = Nat.card K * k at hk
  rw [hk] at hcard
  have hpos : 0 < Nat.card K := Nat.card_pos
  use k
  apply Nat.eq_of_mul_eq_mul_right hpos
  exact hcard.trans (by ac_rfl)

theorem stratum_card_dvd (S : AddSubgroup α) : Nat.card α ∣ Nat.card (Stratum S) := by
  classical
  let Ω := AddAction.orbitRel.Quotient (Rotations S) (Stratum S)
  let : Fintype Ω := Fintype.ofFinite _
  let (o : Ω) : Fintype (AddAction.orbit (Rotations S) o.out) := Fintype.ofFinite _
  change Nat.card α ∣ Nat.card (Stratum S)
  rw [Nat.card_congr (AddAction.selfEquivSigmaOrbits (Rotations S) (Stratum S)),
    Nat.card_eq_fintype_card (α := Σ o : Ω, AddAction.orbit (Rotations S) o.out),
    Fintype.card_sigma]
  exact dvd_sum (fun o _ ↦ Nat.card_eq_fintype_card (α := AddAction.orbit (Rotations S) o.out) ▸
    orbit_card_dvd o.out)

theorem pair_card_dvd : Nat.card α ∣ Nat.card (PairSpace α) := by
  classical
  let strata : PairSpace α ≃ Σ S : AddSubgroup α, Stratum S := {
    toFun := fun p ↦ ⟨commonTranslations p,⟨p,rfl⟩⟩
    invFun := fun p ↦ p.2.1
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨S, p, hp⟩
      subst S
      rfl }
  let : Fintype (AddSubgroup α) := Fintype.ofFinite _
  let (S : AddSubgroup α) : Fintype (Stratum S) := Fintype.ofFinite _
  rw [Nat.card_congr strata, Nat.card_eq_fintype_card (α := Σ S : AddSubgroup α, Stratum S),
    Fintype.card_sigma]
  exact dvd_sum (fun S _ ↦ Nat.card_eq_fintype_card (α := Stratum S) ▸ stratum_card_dvd S)

private def conjMap {β : Type*} (e : α ≃ β) (f : α → α) (x : β) : β :=
  e (f (e.symm x))

private def equivPair {β : Type*} (e : α ≃ β) : PairSpace α ≃ PairSpace β where
  toFun p := ⟨(conjMap e p.1.1,conjMap e p.1.2), by
    funext x
    simpa [conjMap, Function.comp_def] using congrArg e (congrFun p.2 (e.symm x))⟩
  invFun p := ⟨(conjMap e.symm p.1.1,conjMap e.symm p.1.2), by
    funext x
    simpa [conjMap, Function.comp_def] using congrArg e.symm (congrFun p.2 (e x))⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> funext x <;> simp [conjMap]
  right_inv p := by apply Subtype.ext; apply Prod.ext <;> funext x <;> simp [conjMap]

theorem registered_divisibility (n : ℕ) (hn : 0 < n) : n ∣ OMA.S_mo_42084.cp n := by
  let : NeZero n := ⟨hn.ne'⟩
  have h := pair_card_dvd (α := ZMod n)
  rw [Nat.card_zmod, Nat.card_congr (equivPair ((Fintype.equivFin (ZMod n)).trans (finCongr (ZMod.card n)))), Nat.card_eq_fintype_card] at h
  exact h

end CommutingMaps

open Finset Nat

namespace CommutingMaps

theorem val_mono {p x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ∣ y) :
    x.factorization p ≤ y.factorization p :=
  (Nat.factorization_le_iff_dvd hx hy).mpr h p

theorem val_mul {p x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization p = x.factorization p + y.factorization p := by
  rw [Nat.factorization_mul hx hy]
  rfl

theorem val_factorial_step (p k : ℕ) (hk : 0 < k) :
    k.factorial.factorization p = k.factorization p + (k-1).factorial.factorization p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.factorial_succ, val_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), Nat.succ_sub_one]

private theorem val_factorial_prime_pow {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (p^a*b).factorial.factorization p =
      b.factorial.factorization p + (∑ j ∈ range a, p^j)*b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Nat.factorization_factorial_mul hp, ih, sum_range_succ]
    ring

private theorem geom_ge_length {p : ℕ} (hp : 0 < p) (a : ℕ) :
    a ≤ ∑ j ∈ range a, p^j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have : 0 < p^a := pow_pos hp a
    omega

private theorem geom_ge_twice_length {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a)
    (h : p ≠ 2 ∨ a ≠ 2) : 2*a ≤ ∑ j ∈ range a, p^j := by
  have step (b : ℕ) (hb : 0 < b) : 2 ≤ p^b := by
    calc
      2 ≤ p := hp
      _ = p^1 := (pow_one p).symm
      _ ≤ p^b := pow_le_pow_right₀ (by omega) hb
  by_cases hp₂ : p = 2
  · subst p
    have ha₃ : 3 ≤ a := by omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha₃
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show 3+(b+1) = 3+b+1 by omega, sum_range_succ]
      have he := step (3+b) (by omega)
      omega
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    induction b with
    | zero =>
      simp [sum_range_succ]
      omega
    | succ b ih =>
      rw [show 2+(b+1) = 2+b+1 by omega, sum_range_succ]
      have he := step (2+b) (by omega)
      omega

def cycleFactor (i m : ℕ) : ℕ := i^m * m.factorial

theorem cycleFactor_ne_zero {i : ℕ} (hi : 0 < i) (m : ℕ) : cycleFactor i m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hi.ne') (Nat.factorial_ne_zero _)

/-- The factorial for all elements of a cycle class contains its centralizer factor. -/
theorem cycleFactor_dvd_factorial {i : ℕ} (hi : 0 < i) (m : ℕ) :
    cycleFactor i m ∣ (i*m).factorial := by
  induction m with
  | zero => simp [cycleFactor]
  | succ m ih =>
    have hik : 0 < i*(m+1) := Nat.mul_pos hi (by omega)
    have hstep : i*m ≤ i*(m+1)-1 := by rw [Nat.mul_succ]; omega
    have h := ih.trans (Nat.factorial_dvd_factorial hstep)
    rw [show cycleFactor i (m+1) = (i*(m+1))*cycleFactor i m by
      simp only [cycleFactor, pow_succ, Nat.factorial_succ]
      ring]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hik.ne'
    rw [hk, Nat.factorial_succ]
    rw [hk, Nat.succ_sub_one] at h
    exact Nat.mul_dvd_mul_left _ h

/-- A cycle class can cost the entire final prime factor only at a prime length or at length four. -/
theorem cycleFactor_val_le_predecessor {p i m : ℕ} (hp : p.Prime) (hi : 1 < i) (hm : 0 < m)
    (hip : i ≠ p) (hfour : p ≠ 2 ∨ i ≠ 4) :
    (cycleFactor i m).factorization p ≤ (i*m-1).factorial.factorization p := by
  set a := i.factorization p with ha
  set u := ordCompl[p] i with hu
  have hi' : i ≠ 0 := by omega
  have hu' : 0 < u := Nat.ordCompl_pos p hi'
  have hdecomp : p^a*u = i := Nat.ordProj_mul_ordCompl_eq_self i p
  have hfm : (cycleFactor i m).factorization p = a*m + m.factorial.factorization p := by
    rw [cycleFactor, val_mul (pow_ne_zero _ hi') (Nat.factorial_ne_zero _), Nat.factorization_pow]
    simp [ha, mul_comm]
  have him : (i*m).factorization p = a + m.factorization p := val_mul hi' hm.ne'
  have hfact : (i*m).factorial.factorization p =
      (u*m).factorial.factorization p + (∑ j ∈ range a, p^j)*(u*m) := by
    calc
      _ = (p^a*(u*m)).factorial.factorization p := by rw [← mul_assoc, hdecomp]
      _ = _ := val_factorial_prime_pow hp _ _
  have hfinal := val_factorial_step p (i*m) (Nat.mul_pos (by omega) hm)
  have hmv : m.factorization p ≤ m.factorial.factorization p :=
    val_mono hm.ne' (Nat.factorial_ne_zero _) (Nat.dvd_factorial hm (le_refl _))
  have hmv' : m.factorization p < m := Nat.factorization_lt p hm.ne'
  have hbig : (cycleFactor i m).factorization p + (i*m).factorization p ≤
      (i*m).factorial.factorization p := by
    rw [hfm,him,hfact]
    by_cases hu1 : u = 1
    · have ha₂ : 2 ≤ a := by
        by_contra! h
        rcases (show a = 0 ∨ a = 1 by omega) with h₀ | h₁
        · rw [h₀,hu1,pow_zero,one_mul] at hdecomp
          omega
        · rw [h₁,hu1,pow_one,mul_one] at hdecomp
          exact hip hdecomp.symm
      have hex : p ≠ 2 ∨ a ≠ 2 := by
        by_cases hp₂ : p = 2
        · right
          intro ha₂'
          rw [hp₂,ha₂',hu1,mul_one] at hdecomp
          exact (hfour.resolve_left (fun hn ↦ hn hp₂)) hdecomp.symm
        · exact Or.inl hp₂
      have hgeom := geom_ge_twice_length hp.two_le ha₂ hex
      have hmult := Nat.mul_le_mul_right m hgeom
      have ham' : a + m.factorization p ≤ a*m := by
        have hdiff : a*(m-1) ≥ m-1 := by
          calc
            _ = 1*(m-1) := (one_mul _).symm
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have he : a*(m-1)+a = a*m := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        omega
      rw [hu1, one_mul]
      rw [Nat.mul_assoc, Nat.two_mul] at hmult
      omega
    · have hsum := geom_ge_length hp.pos a
      have hum : 2*m ≤ u*m := Nat.mul_le_mul_right m (by omega)
      have hmult := Nat.mul_le_mul hsum hum
      have ham : a ≤ a*m := by nth_rw 1 [← mul_one a]; exact Nat.mul_le_mul_left _ hm
      have hfact₂ : m.factorial.factorization p + m.factorial.factorization p ≤
          (u*m).factorial.factorization p := by
        rw [← val_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
        apply val_mono (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _)
        exact (Nat.factorial_mul_factorial_dvd_factorial_add m m).trans
          (Nat.factorial_dvd_factorial (by omega))
      rw [Nat.mul_left_comm a 2 m, Nat.two_mul] at hmult
      omega
  omega

/-- Length four still leaves one factor of two unused in its own factorial. -/
theorem fourCycle_val_lt_factorial {m : ℕ} (hm : 0 < m) :
    (cycleFactor 4 m).factorization 2 + 1 ≤ (4*m).factorial.factorization 2 := by
  have htwo : (2 : ℕ).Prime := Nat.prime_two
  have hpow : (4 : ℕ) = 2^2 := by decide
  have hp := val_factorial_prime_pow htwo 2 m
  rw [← hpow] at hp
  have hfm : (cycleFactor 4 m).factorization 2 = 2*m + m.factorial.factorization 2 := by
    have hf : (4 : ℕ).factorization 2 = 2 := by
      rw [hpow, Nat.factorization_pow]
      simp [htwo.factorization_self]
    rw [cycleFactor, val_mul (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _),
      Nat.factorization_pow]
    simp [hf, mul_comm]
  rw [hfm,hp]
  norm_num [sum_range_succ]
  omega

end CommutingMaps

open Finset Nat

namespace CommutingMaps

open OMA.S_mo_42084 (centralizerCard)

private theorem centralizer_formula {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    centralizerCard σ = (n-σ.cycleType.sum).factorial *
      (∏ i ∈ σ.cycleType.toFinset, cycleFactor i (σ.cycleType.count i)) := by
  classical
  have hcard : centralizerCard σ = Nat.card (Subgroup.centralizer {σ}) := by
    rw [centralizerCard, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦
      Subgroup.mem_centralizer_singleton_iff.symm))
  rw [hcard, σ.nat_card_centralizer, Fintype.card_fin, Finset.prod_multiset_count]
  simp only [cycleFactor, Finset.prod_mul_distrib, mul_assoc]

/-- Separate one class of cycles from all the other cycles and the fixed points. -/
private theorem centralizer_split {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i ∈ σ.cycleType) :
    ∃ b : ℕ, b ≠ 0 ∧ centralizerCard σ = cycleFactor i (σ.cycleType.count i) * b ∧
      i*σ.cycleType.count i ≤ n ∧ b ∣ (n-i*σ.cycleType.count i).factorial := by
  classical
  let t := σ.cycleType
  let f : ℕ → ℕ := fun j ↦ cycleFactor j (t.count j)
  let w : ℕ → ℕ := fun j ↦ j*t.count j
  let s := t.toFinset.erase i
  have his : i ∈ t.toFinset := Multiset.mem_toFinset.mpr hi
  have hj (j : ℕ) (hj : j ∈ s) : 0 < j :=
    (Equiv.Perm.one_lt_of_mem_cycleType
      (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hj))).pos
  have hsum : (∑ j ∈ s, w j) + w i = t.sum := by
    rw [Finset.sum_erase_add _ _ his]
    simpa [w, smul_eq_mul, mul_comm] using (Finset.sum_multiset_count t).symm
  have hn : t.sum ≤ n := by simpa [t] using σ.sum_cycleType_le
  have hweight : w i ≤ n := by omega
  let b := (n-t.sum).factorial * ∏ j ∈ s, f j
  have hb : b ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (prod_ne_zero_iff.mpr
      (fun j hj' ↦ cycleFactor_ne_zero (hj j hj') _))
  refine ⟨b, hb, ?_, hweight, ?_⟩
  · change centralizerCard σ = f i * b
    rw [centralizer_formula]
    change (n-t.sum).factorial * (∏ j ∈ t.toFinset, f j) = f i * b
    rw [← Finset.prod_erase_mul _ _ his]
    dsimp only [b,s]
    ac_rfl
  · change b ∣ (n-w i).factorial
    have hd : (∏ j ∈ s, f j) ∣ (∑ j ∈ s, w j).factorial :=
      (Finset.prod_dvd_prod_of_dvd f (fun j ↦ (w j).factorial)
        (fun j hj' ↦ cycleFactor_dvd_factorial (hj j hj') _)).trans
        (Nat.prod_factorial_dvd_factorial_sum s w)
    have he : n-t.sum+(∑ j ∈ s, w j) = n-w i := by omega
    exact ((Nat.mul_dvd_mul_left _ hd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans (he ▸ dvd_rfl)

theorem registered_cycle_classification (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (h : ¬ centralizerCard σ ∣ (n-1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
      (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  classical
  let c := centralizerCard σ
  have hc : c ≠ 0 := by
    dsimp only [c]
    rw [centralizer_formula]
    refine mul_ne_zero (Nat.factorial_ne_zero _) (prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    exact cycleFactor_ne_zero
      (Equiv.Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hi)).pos _
  have hd : c ∣ n.factorial := by
    have hcard := σ.card_isConj_mul_eq
    use Nat.card {k : Equiv.Perm (Fin n) | IsConj σ k}
    dsimp only [c]
    simp only [Fintype.card_fin] at hcard
    rw [centralizer_formula, ← hcard]
    simp only [Finset.prod_multiset_count, cycleFactor, Finset.prod_mul_distrib]
    ac_rfl
  have hcontra : ¬ ∀ p : ℕ, p.Prime → c.factorization p ≤ (n-1).factorial.factorization p :=
    fun he ↦ h ((Nat.factorization_prime_le_iff_dvd hc (Nat.factorial_ne_zero _)).mp he)
  push Not at hcontra
  obtain ⟨p,hp,hlt⟩ := hcontra
  have hval := val_mono (p := p) hc (Nat.factorial_ne_zero _) hd
  have hnval := val_factorial_step p n hn
  have hpdvd : p ∣ n := hp.dvd_iff_one_le_factorization hn.ne' |>.mpr (by omega)
  have hcases (i : ℕ) (hi : i ∈ σ.cycleType) : i = p ∨ (p = 2 ∧ i = 4) := by
    by_contra! hbad
    obtain ⟨b,hb,hcb,hkn,hbd⟩ := centralizer_split σ hi
    let m := σ.cycleType.count i
    have hm : 0 < m := Multiset.count_pos.mpr hi
    have hi' := Equiv.Perm.one_lt_of_mem_cycleType hi
    have hfour : p ≠ 2 ∨ i ≠ 4 := (em (p = 2)).elim (fun he ↦ Or.inr (hbad.2 he)) Or.inl
    have hsmall := cycleFactor_val_le_predecessor hp hi' hm hbad.1 hfour
    have hbbb := val_mono (p := p) hb (Nat.factorial_ne_zero _) hbd
    have he : (i*m-1)+(n-i*m) = n-1 := by
      have hkpos : 0 < i*m := Nat.mul_pos hi'.pos hm
      change i*m ≤ n at hkn
      omega
    have hparts := Nat.factorial_mul_factorial_dvd_factorial_add (i*m-1) (n-i*m)
    rw [he] at hparts
    have hmerger := val_mono (p := p) (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _) hparts
    rw [val_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hmerger
    have hcb' : c.factorization p = (cycleFactor i m).factorization p + b.factorization p := by
      dsimp only [c]
      rw [hcb,val_mul (cycleFactor_ne_zero hi'.pos _) hb]
    change b.factorization p ≤ (n-i*m).factorial.factorization p at hbbb
    omega
  by_cases hall : ∀ i ∈ σ.cycleType, i = p
  · exact Or.inl ⟨p,hp,hpdvd,hall⟩
  · push Not at hall
    obtain ⟨i,hi,hine⟩ := hall
    obtain ⟨hp₂,hi₄⟩ := (hcases i hi).resolve_left hine
    subst p
    subst i
    obtain ⟨b,hb,hcb,hkn,hbd⟩ := centralizer_split σ hi
    let m := σ.cycleType.count 4
    have hm : 0 < m := Multiset.count_pos.mpr hi
    have h4 := fourCycle_val_lt_factorial hm
    have hbbb := val_mono (p := 2) hb (Nat.factorial_ne_zero _) hbd
    have he : 4*m+(n-4*m) = n := by
      change 4*m ≤ n at hkn
      omega
    have hparts := Nat.factorial_mul_factorial_dvd_factorial_add (4*m) (n-4*m)
    rw [he] at hparts
    have hmerger := val_mono (p := 2) (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _) hparts
    rw [val_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hmerger
    have hcb' : c.factorization 2 = (cycleFactor 4 m).factorization 2 + b.factorization 2 := by
      dsimp only [c]
      rw [hcb,val_mul (cycleFactor_ne_zero (by decide) _) hb]
    change b.factorization 2 ≤ (n-4*m).factorial.factorization 2 at hbbb
    have hndiv : (2:ℕ)^2 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
    exact Or.inr ⟨hndiv,fun k hk ↦ (hcases k hk).imp_right And.right⟩

end CommutingMaps

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨CommutingMaps.registered_divisibility, CommutingMaps.registered_cycle_classification⟩
