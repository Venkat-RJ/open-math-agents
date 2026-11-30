import Mathlib


/-!
# A finite multiplicity bound for inverse Coxeter realization

Number vertices in topological order. The first coefficient below the leading
coefficient counts arrows with their parallel paths, as in Happel's trace
formula. The resulting squared multiplicity bound makes the inverse search finite.
-/
namespace InverseCoxeter

open Matrix
open scoped BigOperators

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def Ordered {n : ℕ} (A : Mat n ℕ) : Prop := ∀ i j, j ≤ i → A i j = 0

def cartan {n : ℕ} (A : Mat n ℕ) : Mat n ℕ := ∑ l ∈ Finset.range (n+1), A^l

def integral {n : ℕ} (A : Mat n ℕ) : Mat n ℤ := A.map Nat.cast

noncomputable def coxeter {n : ℕ} (A : Mat n ℕ) : Mat n ℤ :=
  -((integral (cartan A))⁻¹ * (integral (cartan A))ᵀ)

noncomputable def polynomial {n : ℕ} (A : Mat n ℕ) := (coxeter A).charpoly

private theorem pow_zero {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) (l : ℕ) (i j : Fin n)
    (h : j.val < i.val+l) : (A^l) i j = 0 := by
  induction l generalizing i j with
  | zero =>
    have hne : i ≠ j := by intro e; subst j; omega
    simp [hne]
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < i.val+l
    · simp [ih i k hk]
    · have hle : j ≤ k := by change j.val ≤ k.val; omega
      simp [hA k j hle]

theorem nilpotent_power {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) : A^n = 0 := by
  ext i j
  exact pow_zero hA n i j (by omega)

theorem cartan_diag {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) (i : Fin n) : cartan A i i = 1 := by
  rw [cartan, Matrix.sum_apply, Finset.sum_range_succ']
  have hz (l : ℕ) : (A^(l+1)) i i = 0 := pow_zero hA _ i i (by omega)
  simp [hz]

theorem arrow_le_paths {n : ℕ} (A : Mat n ℕ) (i j : Fin n) : A i j ≤ cartan A i j := by
  have h : 1 ∈ Finset.range (n+1) := by have := i.isLt; simp; omega
  rw [cartan, Matrix.sum_apply]
  simpa only [pow_one] using
    (Finset.single_le_sum (fun k (_ : k ∈ Finset.range (n+1)) => Nat.zero_le ((A^k) i j)) h)

private def liftRing (n : ℕ) : (Mat n ℕ) →+* Mat n ℤ := (Nat.castRingHom ℤ).mapMatrix

theorem inverse_cartan {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) :
    (integral (cartan A))⁻¹ = 1 - integral A := by
  apply Matrix.inv_eq_right_inv
  change liftRing n (∑ i ∈ Finset.range (n+1), A^i) * (1 - liftRing n A) = 1
  rw [map_sum]
  simp only [map_pow]
  rw [geom_sum_mul_neg, pow_succ, ← map_pow, nilpotent_power hA, map_zero, zero_mul, sub_zero]

theorem trace_formula {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) :
    (n : ℤ) - (polynomial A).nextCoeff = ↑(∑ i, ∑ j, A i j * cartan A i j : ℕ) := by
  have hdiag : (integral (cartan A)).trace = (n:ℤ) := by
    simp [Matrix.trace, Matrix.diag, integral, cartan_diag hA]
  have hmul : (integral A * (integral (cartan A))ᵀ).trace =
      ↑(∑ i, ∑ j, A i j * cartan A i j : ℕ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, integral]
  have he := Matrix.trace_eq_neg_charpoly_nextCoeff (coxeter A)
  change (coxeter A).trace = -(polynomial A).nextCoeff at he
  conv_lhs at he => rw [coxeter, inverse_cartan hA, sub_mul, one_mul, Matrix.trace_neg,
    Matrix.trace_sub, Matrix.trace_transpose, hdiag, hmul]
  linarith

/-- The first non-leading coefficient bounds all squared arrow multiplicities together. -/
theorem budget {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) :
    (∑ i, ∑ j, (A i j)^2 : ℕ) ≤ ((n : ℤ) - (polynomial A).nextCoeff).toNat := by
  rw [trace_formula hA,Int.toNat_natCast]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (arrow_le_paths A i j)

theorem multiplicity_bound {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) (i j : Fin n) :
    A i j ≤ Nat.sqrt (((n : ℤ) - (polynomial A).nextCoeff).toNat) := by
  apply Nat.le_sqrt.mpr
  have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun t => (A i t)^2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun z => ∑ t, (A z t)^2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa only [← pow_two] using h₁.trans (h₂.trans (budget hA))

end InverseCoxeter

namespace InverseCoxeter

open Matrix Polynomial
open scoped BigOperators

/-- A connected underlying finite graph, specified by a crossing of every
nontrivial cut. An empty vertex set is excluded. -/
def Connected {n : ℕ} (A : Mat n ℕ) : Prop :=
  0 < n ∧ ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j ∉ s, A i j ≠ 0 ∨ A j i ≠ 0

def limit (n : ℕ) (p : ℤ[X]) : ℕ := Nat.sqrt (((n : ℤ) - p.nextCoeff).toNat)

def decode {n B : ℕ} (f : Fin n → Fin n → Fin (B+1)) : Mat n ℕ := fun i j => (f i j).val

/-- All topologically numbered realizations with n vertices, retaining
isomorphic labeled realizations when they have different matrices. -/
noncomputable def search (n : ℕ) (p : ℤ[X]) : Finset (Mat n ℕ) := by
  classical
  exact (Finset.univ.image (@decode n (limit n p))).filter
    (fun A => Ordered A ∧ Connected A ∧ polynomial A = p)

theorem search_spec {n : ℕ} (p : ℤ[X]) (A : Mat n ℕ) :
    A ∈ search n p ↔ Ordered A ∧ Connected A ∧ polynomial A = p := by
  classical
  rw [search,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    have hbound (i j : Fin n) : A i j ≤ limit n p := by
      simpa [limit,h.2.2] using multiplicity_bound h.1 i j
    let f : Fin n → Fin n → Fin (limit n p+1) :=
      fun i j => ⟨A i j, Nat.lt_succ_of_le (hbound i j)⟩
    exact ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,h⟩

theorem degree_eq {n : ℕ} (A : Mat n ℕ) : (polynomial A).natDegree = n := by
  simp [polynomial,Matrix.charpoly_natDegree_eq_dim]

/-- Feeding the polynomial alone to the inverse search recovers every
realization on its inferred number of vertices, and every output is valid. -/
theorem inverse_spec (p : ℤ[X]) :
    (search p.natDegree p).Nonempty ↔
    ∃ (n : ℕ) (A : Mat n ℕ), Ordered A ∧ Connected A ∧ polynomial A = p := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨_,A,(search_spec p A).mp h⟩
  · rintro ⟨n,A,ha,hc,rfl⟩
    rw [degree_eq]
    exact ⟨A,(search_spec _ A).mpr ⟨ha,hc,rfl⟩⟩

end InverseCoxeter

namespace InverseCoxeter

open Matrix Polynomial
open scoped BigOperators

def computedCoxeter {n : ℕ} (A : Mat n ℕ) : Mat n ℤ :=
  -((1-integral A)*(integral (cartan A))ᵀ)

abbrev Arrows (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def arrowTable {n B : ℕ} (f : Arrows n → Fin (B+1)) : Mat n ℕ := fun i j =>
  if h : i<j then (f ⟨(i,j),h⟩).val else 0

private theorem table_order {n B : ℕ} (f : Arrows n → Fin (B+1)) : Ordered (arrowTable f) := by
  intro i j h
  simp [arrowTable,not_lt.mpr h]

instance {n : ℕ} (A : Mat n ℕ) : Decidable (Connected A) := by
  unfold Connected
  letI (s : Finset (Fin n)) (i : Fin n) : Decidable (∃ j : Fin n, j ∉ s ∧ (A i j ≠ 0 ∨ A j i ≠ 0)) :=
    Fintype.decidableExistsFintype
  letI (s : Finset (Fin n)) : Decidable (∃ i ∈ s, ∃ j ∉ s, A i j ≠ 0 ∨ A j i ≠ 0) :=
    Fintype.decidableExistsFintype (p := fun i : Fin n => i ∈ s ∧ ∃ j : Fin n, j ∉ s ∧ (A i j ≠ 0 ∨ A j i ≠ 0))
  letI : Decidable (∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j ∉ s, A i j ≠ 0 ∨ A j i ≠ 0) := Fintype.decidableForallFintype
  infer_instance

/-- Test the proposed polynomial at n+1 distinct integers. This avoids computing
a symbolic polynomial or inverting a matrix during the search. -/
def agrees {n : ℕ} (p : ℤ[X]) (A : Mat n ℕ) : Bool :=
  decide (∀ x : Fin (n+1), (((Matrix.scalar (Fin n)) (x.val : ℤ) - computedCoxeter A).det) = p.eval (x.val : ℤ))

private theorem agrees_iff {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) (p : ℤ[X]) (hd : p.natDegree = n) :
    agrees p A = true ↔ polynomial A = p := by
  have he : computedCoxeter A = coxeter A := by rw [computedCoxeter,coxeter,inverse_cartan hA]
  simp only [agrees,decide_eq_true_eq,he,← Matrix.eval_charpoly]
  change (∀ x : Fin (n+1), (polynomial A).eval (x.val : ℤ) = p.eval (x.val : ℤ)) ↔ polynomial A = p
  refine ⟨fun h => ?_,fun eq _ => by rw [eq]⟩
  let S : Finset ℤ := (Finset.range (n+1)).image Nat.cast
  have hc : S.card = n+1 := by simp [S,Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq S
  · exact Polynomial.degree_le_natDegree.trans_lt (by rw [degree_eq,hc]; exact_mod_cast Nat.lt_succ_self n)
  · exact Polynomial.degree_le_natDegree.trans_lt (by rw [hd,hc]; exact_mod_cast Nat.lt_succ_self n)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact h ⟨x,Finset.mem_range.mp hx⟩

/-- Executable inverse search taking only the polynomial. The output lists all
connected topologically labeled adjacency matrices realizing it. -/
def solve (p : ℤ[X]) : Finset (Mat p.natDegree ℕ) :=
  let n := p.natDegree
  let b := limit n p
  (Finset.univ.image (@arrowTable n b)).filter (fun A => Connected A ∧ agrees p A = true)

theorem solve_spec (p : ℤ[X]) (A : Mat p.natDegree ℕ) :
    A ∈ solve p ↔ Ordered A ∧ Connected A ∧ polynomial A = p := by
  rw [solve, Finset.mem_filter]
  constructor
  · rintro ⟨hm,hc,he⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨table_order f,hc,(agrees_iff (table_order f) p rfl).mp he⟩
  · rintro ⟨ha,hc,hp⟩
    refine ⟨?_,hc,(agrees_iff ha p rfl).mpr hp⟩
    have hb (i j : Fin p.natDegree) : A i j ≤ limit p.natDegree p := by
      simpa [limit,hp] using multiplicity_bound ha i j
    let f (s : Arrows p.natDegree) : Fin (limit p.natDegree p + 1) :=
      ⟨A s.val.1 s.val.2, Nat.lt_succ_of_le (hb _ _)⟩
    refine Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩
    funext i j
    by_cases hij : i<j
    · simp [arrowTable,hij,f]
    · simp [arrowTable,hij,ha i j (le_of_not_gt hij)]

theorem solution_exists (p : ℤ[X]) :
    (solve p).Nonempty ↔ ∃ (n : ℕ) (A : Mat n ℕ), Ordered A ∧ Connected A ∧ polynomial A = p := by
  rw [← inverse_spec]
  have h : solve p = search p.natDegree p := Finset.ext fun A => (solve_spec p A).trans (search_spec p A).symm
  rw [h]

end InverseCoxeter

namespace InverseCoxeter

open Matrix Polynomial

/-- The full coefficient list in ascending order, with each integer represented
by its magnitude and a bit indicating a negative sign. -/
def coefficientData (p : ℤ[X]) : List (ℕ × Bool) :=
  (List.range (p.natDegree+1)).map (fun i => ((p.coeff i).natAbs, decide (p.coeff i < 0)))

def boundCode (cs : List (ℕ × Bool)) : ℕ :=
  cs.length + cs.foldr (fun a acc => a.1+acc) 0

theorem boundCode_computable : Computable boundCode := by
  have step : Primrec₂ (fun (_ : List (ℕ × Bool)) (z : (ℕ × Bool) × ℕ) => z.1.1+z.2) :=
    Primrec.nat_add.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right)
  have total : Primrec (fun cs : List (ℕ × Bool) => cs.foldr (fun a acc => a.1 + acc) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) step
  exact (Primrec.nat_add.comp Primrec.list_length total).to_comp

private theorem sum_eq (cs : List (ℕ × Bool)) :
    cs.foldr (fun a acc => a.1+acc) 0 = (cs.map Prod.fst).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [ih]

theorem code_bounds {n : ℕ} {A : Mat n ℕ} (hA : Ordered A) (hn : 0 < n) (i j : Fin n) :
    A i j ≤ boundCode (coefficientData (polynomial A)) := by
  let p := polynomial A
  have hd : p.natDegree = n := degree_eq A
  have H : p.nextCoeff = p.coeff (n-1) := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (show 0 < p.natDegree by omega),hd]
  have mem : p.nextCoeff.natAbs ∈ ((coefficientData p).map Prod.fst) := by
    rw [coefficientData,List.map_map,H]
    apply List.mem_map.mpr
    exact ⟨n-1,List.mem_range.mpr (by omega),rfl⟩
  have hs := List.le_sum_of_mem mem
  have hb := (multiplicity_bound hA i j).trans (Nat.sqrt_le_self _)
  change A i j ≤ ((n:ℤ) - p.nextCoeff).toNat at hb
  have habs : -p.nextCoeff ≤ (p.nextCoeff.natAbs:ℤ) := by omega
  change A i j ≤ (coefficientData p).length + (coefficientData p).foldr _ _
  rw [sum_eq]
  have hl : (coefficientData p).length = n+1 := by simp [coefficientData,hd]
  omega

theorem effective_cutoff : ∃ b : List (ℕ × Bool) → ℕ, Computable b ∧
    ∀ p : ℤ[X], (∃ (n : ℕ) (A : Mat n ℕ), Ordered A ∧ Connected A ∧ polynomial A = p) →
      ∃ A : Mat p.natDegree ℕ, Ordered A ∧ Connected A ∧ polynomial A = p ∧
        ∀ i j, A i j ≤ b (coefficientData p) := by
  refine ⟨boundCode,boundCode_computable,?_⟩
  rintro p ⟨n,A,hA,hC,rfl⟩
  rw [degree_eq]
  exact ⟨A,hA,hC,rfl,fun i j => code_bounds hA hC.1 i j⟩

end InverseCoxeter

namespace InverseCoxeter

/-- Supply integer coefficients in increasing degree, including internal zeros. -/
def fromCoefficients (cs : List ℤ) : Polynomial ℤ := ⟨⟨{
  support := (Finset.range cs.length).filter fun i => cs[i]?.getD 0 ≠ 0
  toFun := fun i => cs[i]?.getD 0
  mem_support_toFun := by
    intro i
    simp only [Finset.mem_filter,Finset.mem_range,ne_eq]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      by_contra! large
      simp [List.getElem?_eq_none large] at h
}⟩⟩

def entries {n : ℕ} (A : Mat n ℕ) : List ℕ :=
  (List.ofFn fun i => List.ofFn (A i)).flatten

/-- Return all the realizing matrices as sorted row-major lists. -/
def realizeRows (cs : List ℤ) : List (List ℕ) :=
  ((solve (fromCoefficients cs)).image entries).sort

theorem fromCoefficients_coeff (cs : List ℤ) (i : ℕ) :
    (fromCoefficients cs).coeff i = cs[i]?.getD 0 := rfl

end InverseCoxeter

namespace InverseCoxeter

variable {α : Type*} [DecidableEq α]

def grow (neighbors : α → Finset α) (s : Finset α) : Finset α :=
  s ∪ s.biUnion neighbors

private theorem grow_mem (neighbors : α → Finset α) (s : Finset α) (v : α) :
    v ∈ grow neighbors s ↔ v ∈ s ∨ ∃ u ∈ s, v ∈ neighbors u := by simp [grow]

private theorem grows (neighbors : α → Finset α) (s : Finset α) : s ⊆ grow neighbors s :=
  fun v h => (grow_mem neighbors s v).mpr (.inl h)

private theorem decreases [Fintype α] (neighbors : α → Finset α) (s : Finset α) (h : grow neighbors s ≠ s) :
    Fintype.card α - (grow neighbors s).card < Fintype.card α - s.card := by
  have hs := Finset.card_lt_card (ssubset_of_subset_of_ne (grows neighbors s) (Ne.symm h))
  have hb := (grow neighbors s).card_le_univ
  omega

/-- Add all one-move neighbors until one more step gives the same set. -/
def saturation [Fintype α] (neighbors : α → Finset α) (s : Finset α) : Finset α :=
  if _h : grow neighbors s = s then s else saturation neighbors (grow neighbors s)
termination_by Fintype.card α - s.card
decreasing_by exact decreases _ _ _h

theorem saturation_spec [Fintype α] (neighbors : α → Finset α) (s : Finset α) (v : α) :
    v ∈ saturation neighbors s ↔ ∃ u ∈ s, Relation.ReflTransGen (fun x y => y ∈ neighbors x) u v := by
  induction s using (saturation.induct neighbors) with
  | case1 s fixed =>
    rw [saturation, dif_pos fixed]
    constructor
    · intro hv; exact ⟨v,hv,.refl⟩
    · rintro ⟨u,hu,h⟩
      induction h with
      | refl => exact hu
      | tail prev step ih =>
        rw [← fixed]
        exact (grow_mem _ _ _).mpr (.inr ⟨_,ih,step⟩)
  | case2 s different ih =>
    rw [saturation, dif_neg different,ih]
    constructor
    · rintro ⟨w,hw,path⟩
      rcases (grow_mem _ _ _).mp hw with hw | ⟨u,hu,edge⟩
      · exact ⟨w,hw,path⟩
      · exact ⟨u,hu,Relation.ReflTransGen.head edge path⟩
    · rintro ⟨u,hu,path⟩
      exact ⟨u,grows neighbors s hu,path⟩

end InverseCoxeter

namespace InverseCoxeter

def move {n : ℕ} (U V : Mat n ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
  (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
    ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j)

instance {n : ℕ} (U V : Mat n ℕ) : Decidable (move U V) := by
  unfold move
  letI (σ : Equiv.Perm (Fin n)) (i : Fin n) : Decidable (∀ j, V i j = U (σ i) (σ j)) :=
    Fintype.decidableForallFintype
  letI (σ : Equiv.Perm (Fin n)) : Decidable (∀ i j, V i j = U (σ i) (σ j)) :=
    Fintype.decidableForallFintype
  letI (v : Fin n) : Decidable (∀ w, U v w = 0) := Fintype.decidableForallFintype
  letI (v : Fin n) : Decidable (∀ w, U w v = 0) := Fintype.decidableForallFintype
  letI (v i : Fin n) : Decidable (∀ j, V i j = if i = v ∨ j = v then U j i else U i j) :=
    Fintype.decidableForallFintype
  letI (v : Fin n) : Decidable (∀ i j, V i j = if i = v ∨ j = v then U j i else U i j) :=
    Fintype.decidableForallFintype
  letI : Decidable (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) :=
    Fintype.decidableExistsFintype
  letI : Decidable (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
      ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j) :=
    Fintype.decidableExistsFintype
  infer_instance

def bounded {n : ℕ} (b : ℕ) (A : Mat n ℕ) : Prop := ∀ i j, A i j ≤ b

theorem bounded_move {n b : ℕ} {A D : Mat n ℕ} (h : bounded b A) (step : move A D) :
    bounded b D := by
  intro i j
  obtain ⟨s,hs⟩ | ⟨v,_,hv⟩ := step
  · rw [hs]; apply h
  · rw [hv]; split <;> apply h

abbrev State (n b : ℕ) := Mat n (Fin (b+1))

def forget {n b : ℕ} (u : State n b) : Mat n ℕ := fun i j => (u i j).val

def pack {n b : ℕ} (A : Mat n ℕ) (h : bounded b A) : State n b :=
  fun i j => ⟨A i j,Nat.lt_succ_of_le (h i j)⟩

private theorem forget_injective {n b : ℕ} : Function.Injective (@forget n b) := by
  intro u v h
  funext i j
  exact Fin.ext (congrFun (congrFun h i) j)

theorem reach_iff {n b : ℕ} (u v : State n b) :
    Relation.ReflTransGen move (forget u) (forget v) ↔
    Relation.ReflTransGen (fun i j : State n b => move (forget i) (forget j)) u v := by
  constructor
  · intro h
    have lift (D : Mat n ℕ) (r : Relation.ReflTransGen move (forget u) D) :
        ∃ w : State n b, forget w = D ∧
          Relation.ReflTransGen (fun i j : State n b => move (forget i) (forget j)) u w := by
      induction r with
      | refl => exact ⟨u,rfl,.refl⟩
      | tail prev step ih =>
        obtain ⟨w,rfl,path⟩ := ih
        have hw : bounded b (forget w) := fun i j => Nat.le_of_lt_succ (w i j).isLt
        exact ⟨pack _ (bounded_move hw step),rfl,path.tail step⟩
    obtain ⟨w,hw,path⟩ := lift _ h
    exact forget_injective hw ▸ path
  · intro h
    induction h with
    | refl => exact .refl
    | tail prev step ih => exact ih.tail step

def rename {n b : ℕ} (u : State n b) (σ : Equiv.Perm (Fin n)) : State n b :=
  fun i j => u (σ i) (σ j)

def flip {n b : ℕ} (u : State n b) (v : Fin n) : State n b :=
  fun i j => if i = v ∨ j = v then u j i else u i j

def canFlip {n b : ℕ} (u : State n b) (v : Fin n) : Bool :=
  decide ((∀ w, (u v w).val = 0) ∨ (∀ w, (u w v).val = 0))

def neighbors {n b : ℕ} (u : State n b) : Finset (State n b) :=
  (Finset.univ.image (rename u)) ∪ ((Finset.univ.filter (fun v => canFlip u v)).image (flip u))

theorem neighbors_iff {n b : ℕ} (u w : State n b) : w ∈ neighbors u ↔ move (forget u) (forget w) := by
  simp only [neighbors,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
    Finset.mem_filter,canFlip,decide_eq_true_eq]
  constructor
  · rintro (⟨s,rfl⟩ | ⟨v,h,rfl⟩)
    · exact Or.inl ⟨s,fun _ _ => rfl⟩
    · refine Or.inr ⟨v,h,fun i j => ?_⟩
      simp only [flip,forget]
      split <;> rfl
  · rintro (⟨s,hs⟩ | ⟨v,h,hv⟩)
    · exact Or.inl ⟨s,by funext i j; exact Fin.ext (hs i j).symm⟩
    · refine Or.inr ⟨v,h,?_⟩
      funext i j
      apply Fin.ext
      specialize hv i j
      simp only [flip,forget] at *
      by_cases h : i = v ∨ j = v <;> simpa [h] using hv.symm

def inClass {n b : ℕ} (u v : State n b) : Bool :=
  decide (v ∈ saturation neighbors {u})

theorem inClass_iff {n b : ℕ} (u v : State n b) :
    inClass u v = true ↔ Relation.ReflTransGen move (forget u) (forget v) := by
  simp only [inClass,decide_eq_true_eq,saturation_spec,Finset.mem_singleton,exists_eq_left]
  rw [reach_iff]
  have h : (fun x y : State n b => y ∈ neighbors x) = (fun x y => move (forget x) (forget y)) :=
    funext fun x => funext fun y => propext (neighbors_iff x y)
  rw [h]

end InverseCoxeter

namespace InverseCoxeter

open Polynomial

def clip {n : ℕ} (b : ℕ) (A : Mat n ℕ) : State n b :=
  fun i j => Fin.ofNat (b+1) (A i j)

theorem clip_correct {n b : ℕ} (A : Mat n ℕ) (h : bounded b A) :
    forget (clip b A) = A := by
  funext i j
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i j))

def classify (p : ℤ[X]) : Bool :=
  let bound := limit p.natDegree p
  let pairs := (solve p).product (solve p)
  decide (∀ s : pairs, inClass (clip bound s.val.1) (clip bound s.val.2) = true)

def realizes (p : ℤ[X]) (A : Mat p.natDegree ℕ) : Prop :=
  Ordered A ∧ Connected A ∧ polynomial A = p

theorem classify_spec (p : ℤ[X]) :
    classify p = true ↔ ∀ A B, realizes p A → realizes p B → Relation.ReflTransGen move A B := by
  let b := limit p.natDegree p
  have lift (A : Mat p.natDegree ℕ) (h : realizes p A) : forget (clip b A) = A := by
    apply clip_correct
    intro i j
    simpa [b,limit,h.2.2] using multiplicity_bound h.1 i j
  simp only [classify,decide_eq_true_eq]
  constructor
  · intro h A B ha hb
    have pairmem : (A,B) ∈ (solve p).product (solve p) := Finset.mem_product.mpr ⟨(solve_spec p A).mpr ha,(solve_spec p B).mpr hb⟩
    have path := (inClass_iff _ _).mp (h ⟨(A,B),pairmem⟩)
    exact (lift A ha) ▸ (lift B hb) ▸ path
  · intro h s
    obtain ⟨⟨A,B⟩,hs⟩ := s
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hs
    have ra := (solve_spec p A).mp ha
    have rb := (solve_spec p B).mp hb
    apply (inClass_iff _ _).mpr
    change Relation.ReflTransGen move (forget (clip b A)) (forget (clip b B))
    rw [lift A ra,lift B rb]
    exact h A B ra rb

end InverseCoxeter

namespace InverseCoxeter

open Polynomial

def unpackInt (s : ℕ × Bool) : ℤ := if s.2 then -(s.1 : ℤ) else s.1

def decodePoly (cs : List (ℕ × Bool)) : ℤ[X] := fromCoefficients (cs.map unpackInt)

theorem decodePoly_correct (p : ℤ[X]) : decodePoly (coefficientData p) = p := by
  ext i
  rw [decodePoly,fromCoefficients_coeff]
  by_cases h : i < p.natDegree+1
  · by_cases hc : p.coeff i < 0
    · simp [coefficientData,h,unpackInt,hc,abs_of_neg hc]
    · simp [coefficientData,h,unpackInt,hc,abs_of_nonneg (le_of_not_gt hc)]
  · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)
    have hl : (coefficientData p).length ≤ i := by simpa [coefficientData] using Nat.le_of_not_gt h
    have hn : ((coefficientData p).map unpackInt).length ≤ i := by simpa using hl
    simp [List.getElem?_eq_none hn,hz]

def solutions (cs : List (ℕ × Bool)) : List (List ℕ) :=
  ((solve (decodePoly cs)).image entries).sort

def build (cs : List (ℕ × Bool)) : List ℕ := (solutions cs).head?.getD []

def oneClass (cs : List (ℕ × Bool)) : Bool := classify (decodePoly cs)

theorem solutions_spec (p : ℤ[X]) (row : List ℕ) :
    row ∈ solutions (coefficientData p) ↔ ∃ A, realizes p A ∧ entries A = row := by
  have spec (q : ℤ[X]) :
      row ∈ ((solve q).image entries).sort ↔ ∃ A, realizes q A ∧ entries A = row := by
    simp only [Finset.mem_sort,Finset.mem_image]
    exact exists_congr fun A => and_congr_left fun _ => solve_spec q A
  exact (spec _).trans (by rw [decodePoly_correct])

theorem build_spec (p : ℤ[X]) (h : ∃ A, realizes p A) :
    ∃ A, realizes p A ∧ entries A = build (coefficientData p) := by
  obtain ⟨A,ha⟩ := h
  have hmem := (solutions_spec p (entries A)).mpr ⟨A,ha,rfl⟩
  apply (solutions_spec _ _).mp
  unfold build
  cases eq : solutions (coefficientData p) with
  | nil => simp [eq] at hmem
  | cons x xs => simp

theorem oneClass_spec (p : ℤ[X]) :
    oneClass (coefficientData p) = true ↔
      ∀ A B, realizes p A → realizes p B → Relation.ReflTransGen move A B := by
  rw [oneClass,decodePoly_correct,classify_spec]

end InverseCoxeter

open InverseCoxeter

#guard (solve (fromCoefficients [1,1])).card == 1
#guard (solve (fromCoefficients [1,-2,1])).card == 1
#guard (solve (fromCoefficients [1,5,1])).card == 0
#guard (solve (fromCoefficients [1,1,1,1])).card == 3

#guard realizeRows [1,-2,1] == [[0,2,0,0]]

#guard classify (fromCoefficients [1,1,1,1]) == true
#guard classify (fromCoefficients [1,-5,-5,1]) == false
