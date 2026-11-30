import Mathlib

/-!
# How many representable matroids are transversal?

Source: https://mathoverflow.net/questions/446097
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).
Original question: John Machacek.

Count labelled matroids on the full ground set Fin n. A real representation
assigns a vector in a finite real coordinate space to every ground element.
A transversal presentation can use n sets: every rank-r transversal matroid
has a presentation by r sets, and empty sets can be appended
(Bonin, An Introduction to Transversal Matroids, p. 5).
-/
namespace OMA.S_mo_446097

def Representable (K : Type) [Field K] {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧ ∃ (D : Type) (_ : Finite D) (v : Fin n → D → K),
    ∀ I, M.Indep I ↔ LinearIndepOn K v I

def Presented {n : ℕ} (A : Fin n → Fin n → Bool) (I : Set (Fin n)) : Prop :=
  ∃ f : I ↪ Fin n, ∀ x, A (f x) x.val = true

def Transversal {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧ ∃ A : Fin n → Fin n → Bool, ∀ I, M.Indep I ↔ Presented A I

noncomputable def realCount (n : ℕ) : ℕ :=
  Nat.card {M : Matroid (Fin n) // Representable ℝ M}

noncomputable def bothCount (n : ℕ) : ℕ :=
  Nat.card {M : Matroid (Fin n) // Representable ℝ M ∧ Transversal M}

end OMA.S_mo_446097

/-! Finite labelled vector matroids and their linear span test. -/
namespace MO446097
open Set Submodule
variable {K E V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite E]

theorem span_dimension {v : E → V} {I : Set E} (h : LinearIndepOn K v I) :
    Module.finrank K (span K (v '' I)) = I.ncard := by
  classical
  let := Fintype.ofFinite I
  have h' : LinearIndependent K (fun x : I => v x) := h
  rw [Set.image_eq_range]
  simpa [Set.fintypeCard_eq_ncard] using finrank_span_eq_card h'

noncomputable def vectorMatroid {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (v : E → V) : Matroid E :=
  (IndepMatroid.ofFinite (Set.finite_univ) (LinearIndepOn K v)
    (linearIndepOn_empty K v) (fun {_ _} h hsub => h.mono hsub) (by
      intro I J hI hJ card
      by_contra! h
      have inc : v '' J ⊆ span K (v '' I) := by
        rintro _ ⟨j,hj,rfl⟩
        by_contra nj
        exact h j hj (fun ji => nj (subset_span ⟨j,ji,rfl⟩)) (hI.insert nj)
      have le : span K (v '' J) ≤ span K (v '' I) := span_le.mpr inc
      have rankle := Submodule.finrank_mono le
      rw [span_dimension hJ,span_dimension hI] at rankle
      omega) (fun {_} _ => subset_univ _)).matroid

variable [FiniteDimensional K V]

theorem indep_vector (v : E → V) (I : Set E) :
    (vectorMatroid (K:=K) v).Indep I ↔ LinearIndepOn K v I := Iff.rfl

theorem closure_vector (v : E → V) (I : Set E) (e : E) :
    e ∈ (vectorMatroid (K:=K) v).closure I ↔ v e ∈ span K (v '' I) := by
  let M := vectorMatroid (K:=K) v
  obtain ⟨B,hBI,_,sp,hB⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K v) (Set.empty_subset I)
  have hMi : M.Indep B := hB
  have basis : M.IsBasis B I := by
    apply (hMi.isBasis_iff_forall_insert_dep hBI).mpr
    intro x hx
    apply Matroid.dep_iff.mpr
    refine ⟨?_,subset_univ _⟩
    intro hi
    have ll : LinearIndepOn K v (insert x B) := hi
    exact (ll.notMem_span_of_insert hx.2) (sp ⟨x,hx.1,rfl⟩)
  have spEq : span K (v '' I) = span K (v '' B) :=
    le_antisymm (span_le.mpr sp) (span_mono (Set.image_mono hBI))
  change e ∈ M.closure I ↔ _
  rw [← basis.closure_eq_closure,spEq,hB.mem_span_iff,hMi.mem_closure_iff']
  exact and_iff_right (Set.mem_univ e)

end MO446097

/-! Integer columns of the bit-table construction and their span certificates. -/
namespace MO446097
open Finset Set Submodule
abbrev Bits (q : ℕ) := Fin q → Fin 2
abbrev Table (r m q : ℕ) := Fin r → Fin m → Bits q
abbrev Label (r m q : ℕ) := Option (Fin r ⊕ ((Fin q × Fin 2) ⊕ Fin m))
abbrev Row (r q : ℕ) := Option (Fin r ⊕ Fin q)
abbrev Query {r : ℕ} (q : ℕ) (i : Fin r) := Option ({k : Fin r // k≠i} ⊕ Fin q)

def bitValue (b : ℕ) (h : Fin 2) := h.val * 2^b

def value {q : ℕ} (t : Bits q) := ∑ b, bitValue b.val (t b)

theorem value_succ {q : ℕ} (t : Bits (q+1)) :
    value t = (t 0).val + 2*value (fun k => t k.succ) := by
  rw [value,Fin.sum_univ_succ]
  simp only [bitValue,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,value,Finset.mul_sum]
  congr 1
  apply sum_congr rfl; intro i _
  rw [pow_succ];ring

theorem value_injective (q : ℕ) : Function.Injective (value (q:=q)) := by
  induction q with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ q ih =>
    intro a b eq
    rw [value_succ,value_succ] at eq
    have ha := (a 0).isLt
    have hb := (b 0).isLt
    have hzero : a 0=b 0 := Fin.ext (by omega)
    have ht := ih (show value (fun i => a i.succ) = value (fun i => b i.succ) by rw [hzero] at eq;omega)
    exact funext (Fin.cases hzero (fun i => congrFun ht i))

variable {K : Type*} [Field K] {r m q : ℕ}

def columns (A : Table r m q) : Label r m q → Row r q → K
  | none, none => 1
  | none, some (.inr _) => 1
  | some (.inl i), some (.inl k) => if i=k then 1 else 0
  | some (.inr (.inl (b,t))), some (.inl _) => -(bitValue b.val t : K)
  | some (.inr (.inl (b,_))), some (.inr c) => if b=c then 1 else 0
  | some (.inr (.inr _)), none => 1
  | some (.inr (.inr j)), some (.inl i) => (value (A i j) : K)
  | _,_ => 0

def chooseColumn (i : Fin r) (t : Bits q) : Query q i → Label r m q
  | none => none
  | some (.inl k) => some (.inl k.val)
  | some (.inr b) => some (.inr (.inl (b,t b)))

def payload (r q : ℕ) (j : Fin m) : Label r m q := some (.inr (.inr j))

theorem header_sum (A : Table r m q) (i : Fin r) (t : Bits q) (c : Query q i → K) :
    (∑ x, c x • columns A (chooseColumn i t x)) none = c none := by
  simp [Finset.sum_apply,Fintype.sum_option,Fintype.sum_sum_type,chooseColumn,columns]

theorem bit_sum (A : Table r m q) (i : Fin r) (t : Bits q) (c : Query q i → K) (b : Fin q) :
    (∑ x, c x • columns A (chooseColumn i t x)) (some (.inr b)) = c none + c (some (.inr b)) := by
  simp [Finset.sum_apply,Fintype.sum_option,Fintype.sum_sum_type,chooseColumn,columns,mul_ite]

theorem row_sum (A : Table r m q) (i k : Fin r) (t : Bits q) (c : Query q i → K) :
    (∑ x, c x • columns A (chooseColumn i t x)) (some (.inl k)) =
    (if h : k≠i then c (some (.inl ⟨k,h⟩)) else 0) -
      ∑ b, c (some (.inr b)) * (bitValue b.val (t b):K) := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_option,Fintype.sum_sum_type,
    chooseColumn,columns,mul_zero,zero_add,mul_ite,mul_one,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 1
  split_ifs with h
  · let k' : {x : Fin r // x≠i} := ⟨k,h⟩
    simpa [k',Subtype.ext_iff] using
      (Finset.sum_ite_eq' (s:=univ) k' (fun x => c (some (.inl x))))
  · apply sum_eq_zero;intro x _
    split_ifs with eq
    · exact (x.prop (eq.trans (not_not.mp h))).elim
    · rfl

/-- The vector matroid recovers every bit of every table entry from the chosen
labels: test whether its data vector belongs to the span for that value. -/
theorem span_test [CharZero K] (A : Table r m q) (i : Fin r) (j : Fin m) (t : Bits q) :
    columns (K:=K) A (payload r q j) ∈ span K (columns A '' range (chooseColumn i t)) ↔
      A i j=t := by
  rw [←Set.range_comp,Submodule.mem_span_range_iff_exists_fun]
  change (∃ c : Query q i → K, ∑ x, c x • columns A (chooseColumn i t x) =
    columns A (payload r q j)) ↔ _
  constructor
  · rintro ⟨c,h⟩
    have h0 := congrFun h none
    rw [header_sum] at h0
    change c none = 1 at h0
    have hb (b : Fin q) : c (some (.inr b)) = -1 := by
      have hb := congrFun h (some (.inr b))
      rw [bit_sum,h0] at hb
      change 1+c (some (.inr b))=0 at hb
      linear_combination hb
    have hi := congrFun h (some (.inl i))
    rw [row_sum] at hi
    simp [hb,payload,columns] at hi
    apply value_injective q
    exact_mod_cast (show (value (A i j):K) = value t by simpa [value] using hi.symm)
  · rintro rfl
    let c : Query q i → K
      | none => 1
      | some (.inl k) => (value (A k.val j):K)-value (A i j)
      | some (.inr _) => -1
    refine ⟨c,funext ?_⟩; intro x
    rcases x with _|k
    · rw [header_sum];rfl
    rcases k with k|b
    · rw [row_sum]
      by_cases hk : k=i
      · subst k;simp [c,payload,columns,value]
      · simp [hk,c,payload,columns,value]
    · rw [bit_sum];simp [c,payload,columns]

end MO446097

namespace MO446097
open Set Finset OMA.S_mo_446097 Filter Topology

theorem both_upper (n : ℕ) : bothCount n ≤ 2^(n^2) := by
  classical
  let f := fun M : {M : Matroid (Fin n) // Representable ℝ M ∧ Transversal M} =>
    Classical.choose M.property.2.2
  have inj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply Matroid.ext_indep (A.property.2.1.trans B.property.2.1.symm)
    intro I _
    exact ((Classical.choose_spec A.property.2.2 I).trans
      (show Presented (f A) I ↔ Presented (f B) I by rw [h])).trans
        (Classical.choose_spec B.property.2.2 I).symm
  simpa [bothCount,Nat.card_eq_fintype_card,Fintype.card_fun,pow_mul,sq] using
    Nat.card_le_card_of_injective f inj

noncomputable def lifted {K : Type} [Field K] {r m q n : ℕ} (e : Label r m q ↪ Fin n) (A : Table r m q) :
    Fin n → Row r q → K := Function.extend e (columns A) (fun _ => 0)

theorem lifted_apply {K : Type} [Field K] {r m q n : ℕ} (e : Label r m q ↪ Fin n)
    (A : Table r m q) (x : Label r m q) : lifted (K:=K) e A (e x) = columns A x :=
  e.injective.extend_apply _ _ _

theorem lifted_test {K : Type} [Field K] [CharZero K] {r m q n : ℕ}
    (e : Label r m q ↪ Fin n) (A : Table r m q) (i : Fin r) (j : Fin m) (t : Bits q) :
    e (payload r q j) ∈ (vectorMatroid (K:=K) (lifted (K:=K) e A)).closure
      (e '' Set.range (chooseColumn i t)) ↔ A i j = t := by
  rw [closure_vector,lifted_apply,Set.image_image]
  simp_rw [lifted_apply]
  exact span_test (K:=K) A i j t

theorem table_injective {K : Type} [Field K] [CharZero K] {r m q n : ℕ} (e : Label r m q ↪ Fin n) :
    Function.Injective (fun A : Table r m q => vectorMatroid (K:=K) (lifted (K:=K) e A)) := by
  intro A B eq
  funext i j
  have h := (lifted_test (K:=K) e A i j (A i j)).mpr rfl
  rw [show vectorMatroid (K:=K) (lifted (K:=K) e A) = _ from eq] at h
  exact ((lifted_test (K:=K) e B i j (A i j)).mp h).symm

theorem actual_lower (K : Type) [Field K] [CharZero K] {r m q n : ℕ} (size : r+2*q+m+1≤n) :
    2^(q*r*m) ≤ Nat.card {M : Matroid (Fin n) // Representable K M} := by
  classical
  let U : Set (Matroid (Fin n)) := {M | Representable K M}
  have : Finite U := ((Matroid.finite_setOfPred_matroid' (finite_univ : (Set.univ : Set (Fin n)).Finite)).subset
    (show U ⊆ {M | M.E=Set.univ} from fun _ h => h.1)).to_subtype
  have hc : Fintype.card (Label r m q) ≤ Fintype.card (Fin n) := by
    simpa [Label,add_assoc,add_left_comm,add_comm,mul_comm] using size
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  let f : Table r m q → U := fun A => ⟨vectorMatroid (K:=K) (lifted (K:=K) e A),
    rfl, Row r q, inferInstance, lifted e A, fun _ => Iff.rfl⟩
  have inj : Function.Injective f := fun _ _ h => table_injective (K:=K) e (congrArg Subtype.val h)
  have h := Nat.card_le_card_of_injective f inj
  change 2^(q*r*m) ≤ Nat.card U
  calc
    _ = Nat.card (Table r m q) := by
      simp only [Table,Bits,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,←pow_mul]
      congr 1;ring
    _ ≤ _ := h

theorem cubic_lower (K : Type) [Field K] [CharZero K] {n : ℕ} (hn : 1≤n) :
    2^(4*((n-1)/6)^3) ≤ Nat.card {M : Matroid (Fin n) // Representable K M} := by
  let t := (n-1)/6
  have size : 2*t+2*t+2*t+1≤n := by dsimp [t];omega
  have h := actual_lower (r:=2*t) (m:=2*t) (q:=t) K size
  convert h using 1; ring

theorem rare : Tendsto (fun n : ℕ => (bothCount n : ℝ)/(realCount n : ℝ)) atTop (𝓝 0) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ decay
  filter_upwards [eventually_ge_atTop 1000] with n hn
  let t := (n-1)/6
  have ht : 100≤t := by dsimp [t];omega
  have nt : n≤7*t := by dsimp [t];omega
  have degree : n^2+n ≤ 4*t^3 := by
    have sq := Nat.pow_le_pow_left nt 2
    nlinarith only [sq,nt,Nat.mul_le_mul_left (t^2) ht,Nat.mul_le_mul_left t ht]
  have low : 2^(4*t^3) ≤ realCount n := cubic_lower ℝ (by omega)
  have pos : (0:ℝ)<realCount n := by exact_mod_cast ((by positivity : 0<2^(4*t^3)).trans_le low)
  have step : bothCount n * 2^n ≤ realCount n := by
    refine (Nat.mul_le_mul_right _ (both_upper n)).trans ?_
    rw [←pow_add];exact (Nat.pow_le_pow_right (by decide) degree).trans low
  rw [one_div,inv_pow,div_le_iff₀ pos,inv_mul_eq_div,le_div_iff₀ (by positivity : (0:ℝ)<2^n)]
  exact_mod_cast step

end MO446097
