import CodeParameters

open Finset LargeCode

namespace LargeCode.Monomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev K := ZMod 5
abbrev Coord (m : ℕ) := Fin m ⊕ Fin (m+2)

def repeated (m : ℕ) : Submodule K (Coord m → K) where
  carrier := {w | ∀ i j : Fin (m+2), w (.inr i) = w (.inr j)}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i j; simp [ha i j, hb i j]
  smul_mem' := by intro r a ha i j; simp [ha i j]

def encode {m : ℕ} (v : (Fin m → K) × K) : Coord m → K := Sum.elim v.1 (fun _ => v.2)

def parametrization (m : ℕ) : ((Fin m → K) × K) ≃ₗ[K] repeated m where
  toFun v := ⟨encode v, by intro i j; rfl⟩
  invFun w := (fun i => w.val (.inl i), w.val (.inr 0))
  left_inv v := by rfl
  right_inv w := by
    apply Subtype.ext
    funext i
    cases i with
    | inl a => rfl
    | inr b => exact w.property 0 b
  map_add' a b := by apply Subtype.ext; funext i; cases i <;> rfl
  map_smul' r a := by apply Subtype.ext; funext i; cases i <;> rfl

theorem dimension (m : ℕ) : Module.finrank K (repeated m) = m+1 := by
  rw [← (parametrization m).finrank_eq]
  simp [Module.finrank_prod]

/-- A monomial transformation is specified by its coordinate permutation and its units. -/
abbrev Mono (m : ℕ) := Equiv.Perm (Coord m) × (Coord m → Kˣ)

def act {m : ℕ} (g : Mono m) (w : Coord m → K) (i : Coord m) : K := g.2 i * w (g.1 i)

def stabilizer (m : ℕ) : Set (Mono m) :=
  {g | ∀ w, w ∈ repeated m ↔ act g w ∈ repeated m}

abbrev AutParameters (m : ℕ) :=
  Equiv.Perm (Fin m) × Equiv.Perm (Fin (m+2)) × (Fin m → Kˣ) × Kˣ

def transformation {m : ℕ} (p : AutParameters m) : Mono m :=
  (Equiv.sumCongr p.1 p.2.1, Sum.elim p.2.2.1 (fun _ => p.2.2.2))

theorem transformation_injective (m : ℕ) : Function.Injective (@transformation m) := by
  rintro ⟨s,t,f,a⟩ ⟨s',t',f',a'⟩ e
  have perm := congrArg Prod.fst e
  have scale := congrArg Prod.snd e
  have left : s = s' := by
    apply Equiv.ext
    intro i
    exact Sum.inl.inj (congrArg (fun g : Equiv.Perm (Coord m) => g (.inl i)) perm)
  have right : t = t' := by
    apply Equiv.ext
    intro i
    exact Sum.inr.inj (congrArg (fun g : Equiv.Perm (Coord m) => g (.inr i)) perm)
  have lf : f = f' := funext fun i => congrFun scale (.inl i)
  have rt : a = a' := congrFun scale (.inr 0)
  simp [left,right,lf,rt]

theorem transformation_mem {m : ℕ} (p : AutParameters m) : transformation p ∈ stabilizer m := by
  rintro w
  constructor
  · intro hw i j
    change (p.2.2.2 : K) * w (.inr (p.2.1 i)) = (p.2.2.2 : K) * w (.inr (p.2.1 j))
    rw [hw (p.2.1 i) (p.2.1 j)]
  · intro hw i j
    have h := hw (p.2.1.symm i) (p.2.1.symm j)
    change (p.2.2.2 : K) * w (.inr (p.2.1 (p.2.1.symm i))) =
      (p.2.2.2 : K) * w (.inr (p.2.1 (p.2.1.symm j))) at h
    simpa using h

theorem cardinal_parameters (m : ℕ) :
    Nat.card (AutParameters m) = 4^(m+1) * m.factorial * (m+2).factorial := by
  have h : Fintype.card Kˣ = 4 := by decide
  simp [AutParameters, Nat.card_eq_fintype_card, Fintype.card_perm, h, pow_succ]
  ring

theorem factorial_bound (m : ℕ) :
    (2*(m+1)).factorial ≤ 4^(m+1) * m.factorial * (m+2).factorial := by
  let r := m+1
  have hchoose := Nat.choose_mul_factorial_mul_factorial (n := 2*r) (k := r) (by omega)
  rw [show 2*r-r=r by omega] at hchoose
  have hpow : (2*r).choose r ≤ 4^r := by
    simpa only [show (4:ℕ)=2^2 by decide,pow_mul] using Nat.choose_le_two_pow (2*r) r
  have balance : r.factorial*r.factorial ≤ m.factorial*(m+2).factorial := by
    dsimp [r]
    rw [Nat.factorial_succ (m+1), Nat.factorial_succ m]
    nlinarith [Nat.zero_le ((m+1)*(m.factorial*m.factorial))]
  change (2*r).factorial ≤ 4^r * m.factorial * (m+2).factorial
  rw [← hchoose, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul hpow balance

theorem enough_symmetries (m : ℕ) : (2*(m+1)).factorial ≤ (stabilizer m).ncard := by
  calc
    _ ≤ 4^(m+1) * m.factorial * (m+2).factorial := factorial_bound m
    _ = (Set.range (@transformation m)).ncard := by
      rw [Set.ncard_range_of_injective (transformation_injective m), cardinal_parameters]
    _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨p,rfl⟩; exact transformation_mem p)

theorem length (m : ℕ) : Fintype.card (Coord m) = 2*(m+1) := by simp [Coord]; omega

theorem all_coordinates_used (m : ℕ) (i : Coord m) :
    ∃ w ∈ repeated m, w i ≠ 0 := ⟨fun _ => 1, by intro a b; rfl, one_ne_zero⟩

noncomputable def freeWord {m : ℕ} (p : Fin m × Kˣ) : Coord m → K :=
  Pi.single (.inl p.1) (p.2 : K)

theorem singleton_support {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (v : K) (hv : v ≠ 0) :
    support (Pi.single i v) = {i} := by
  classical
  ext j
  by_cases h : j = i <;> simp [support, Pi.single_apply, h, hv]

theorem freeWord_mem {m : ℕ} (p : Fin m × Kˣ) : freeWord p ∈ repeated m := by
  intro i j
  simp [freeWord]

theorem words_of_weight_one (m : ℕ) :
    {w : Coord m → K | w ∈ repeated m ∧ weight w = 1} = Set.range (@freeWord m) := by
  classical
  ext w
  constructor
  · rintro ⟨hw,hcard⟩
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
    have hm (j : Coord m) : w j ≠ 0 ↔ j = i := by
      have hh := Finset.ext_iff.mp hi j
      simpa [support] using hh
    cases i with
    | inl a =>
      have hwa := (hm (.inl a)).mpr rfl
      refine ⟨(a, Units.mk0 _ hwa), ?_⟩
      funext j
      by_cases hj : j = .inl a
      · subst j; simp [freeWord]
      · simp [freeWord, hj, not_ne_iff.mp (fun hn => hj ((hm j).mp hn))]
    | inr b =>
      obtain ⟨c,hc⟩ := exists_ne b
      have a0 : w (.inr c) = 0 := by
        by_contra hh
        exact hc (Sum.inr.inj ((hm _).mp hh))
      exact ((hm _).mpr rfl ((hw b c).trans a0)).elim
  · rintro ⟨p,rfl⟩
    exact ⟨freeWord_mem p, by rw [weight, freeWord, singleton_support _ _ p.2.ne_zero, Finset.card_singleton]⟩

theorem freeWord_injective (m : ℕ) : Function.Injective (@freeWord m) := by
  classical
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have h := congrArg support e
  simp only [freeWord, singleton_support _ _ a.ne_zero, singleton_support _ _ b.ne_zero,
    Finset.singleton_inj, Sum.inl.injEq] at h
  subst j
  have v := congrFun e (.inl i)
  have eqv : (a : K) = b := by simpa [freeWord] using v
  have := Units.ext eqv
  simp [this]

theorem minimum_count (m : ℕ) :
    {w : Coord m → K | w ∈ repeated m ∧ weight w = 1}.ncard = 4*m := by
  rw [words_of_weight_one, Set.ncard_range_of_injective (freeWord_injective m)]
  have h : Fintype.card Kˣ = 4 := by decide
  simp [Nat.card_eq_fintype_card, h, mul_comm]

theorem minimum_is_one (m : ℕ) (hm : 0 < m) :
    (∃ w ∈ repeated m, w ≠ 0 ∧ weight w = 1) ∧
    ∀ w ∈ repeated m, w ≠ 0 → 1 ≤ weight w := by
  classical
  let p : Fin m × Kˣ := (⟨0,hm⟩,1)
  have hw : freeWord p ∈ {w : Coord m → K | w ∈ repeated m ∧ weight w = 1} := by
    rw [words_of_weight_one]; exact ⟨p,rfl⟩
  refine ⟨⟨_,hw.1,?_,hw.2⟩, ?_⟩
  · intro he
    have hh := congrFun he (.inl p.1)
    simp [freeWord,p] at hh
  · intro w _ hw
    apply Finset.card_pos.mpr
    by_contra he
    apply hw
    funext i
    have hem := Finset.not_nonempty_iff_eq_empty.mp he
    have hi : i ∉ support w := by rw [hem]; simp
    simpa [support] using hi

#print axioms minimum_count
#print axioms minimum_is_one
#print axioms all_coordinates_used
#print axioms dimension
#print axioms enough_symmetries

end LargeCode.Monomial
