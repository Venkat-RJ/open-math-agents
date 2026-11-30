import Mathlib

namespace QuantumExterior
open Finset
abbrev Exp (n : ℕ) := Fin n → ℕ
def box {n} (m : Exp n) : Finset (Exp n) := Fintype.piFinset (fun i => Iic (m i))
def support {n} (a : Exp n) : Finset (Fin n) := univ.filter (fun i => 0<a i)
def survives {n} (m : Exp n) (bad : Finset (Finset (Fin n))) (a : Exp n) : Prop :=
  a ≤ m ∧ ∀ b∈bad, ¬b ⊆ support a
instance {n} (m : Exp n) (bad : Finset (Finset (Fin n))) (a : Exp n) : Decidable (survives m bad a) :=
  inferInstanceAs (Decidable ((∀ i, a i ≤ m i) ∧ ∀ b∈bad, ¬b ⊆ support a))
def diagram {n} (m : Exp n) (bad : Finset (Finset (Fin n))) :=
  (box m).filter (survives m bad)

@[simp] theorem mem_diagram {n} {m a : Exp n} {bad} :
    a ∈ diagram m bad ↔ survives m bad a := by
  simp only [diagram,mem_filter,box,Fintype.mem_piFinset,mem_Iic]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem downward {n} {m a b : Exp n} {bad} (h : a≤b) (hb : b∈diagram m bad) : a∈diagram m bad := by
  apply mem_diagram.mpr
  obtain ⟨he,hf⟩ := mem_diagram.mp hb
  refine ⟨h.trans he,fun u hu hh => hf u hu (hh.trans ?_)⟩
  intro i hi
  simp only [support,mem_filter,mem_univ,true_and] at hi ⊢
  exact hi.trans_le (h i)

def unit {n} (i : Fin n) : Exp n := Pi.single i 1
def maximal {n} (m : Exp n) (bad : Finset (Finset (Fin n))) :=
  (diagram m bad).filter (fun a => ∀ i, a+unit i ∉ diagram m bad)

theorem maximal_iff {n} {m a : Exp n} {bad} : a∈maximal m bad ↔
    a ∈ diagram m bad ∧ ∀ b∈diagram m bad, a≤b → a=b := by
  classical
  simp only [maximal,mem_filter,and_congr_right_iff]
  intro _
  constructor
  · intro h b hb hab
    by_contra hn
    have : ∃ i, a i < b i := by
      by_contra! he; exact hn (le_antisymm hab he)
    obtain ⟨i,hi⟩ := this
    apply h i (downward (b:=b) _ hb)
    intro j; by_cases hj : j=i
    · subst j; simpa [unit] using hi
    · simpa [unit,Pi.single_apply,hj] using hab j
  · intro h i hi
    have he := congrFun (h _ hi (by intro j; simp [unit,Pi.single_apply])) i
    simp [unit] at he

theorem extend_maximal {n} {m a : Exp n} {bad} (h : a∈diagram m bad) :
    ∃ b∈maximal m bad, a≤b := by
  classical
  obtain ⟨b,hab,hb,hmax⟩ := Finset.exists_le_maximal (diagram m bad) h
  exact ⟨b,maximal_iff.mpr ⟨hb,fun c hc hbc => le_antisymm hbc (hmax hc hbc)⟩,hab⟩

theorem axis_survives {n} (m : Exp n) (bad : Finset (Finset (Fin n)))
    (hmix : ∀ b∈bad, 2≤b.card) (i : Fin n) : Pi.single i (m i) ∈ diagram m bad := by
  apply mem_diagram.mpr
  refine ⟨?_,?_⟩
  · intro j; by_cases h : j=i <;> simp [h]
  · intro b hb hs
    have sub : support (Pi.single i (m i)) ⊆ {i} := by
      intro j h
      by_contra ne
      have hn : j≠i := by simpa using ne
      simp [support,Pi.single_apply,hn] at h
    have := card_le_card (hs.trans sub)
    simp only [card_singleton] at this
    exact (by have := hmix b hb; omega)

theorem simple_iff {n : ℕ} (m : Exp n) (bad : Finset (Finset (Fin n)))
    (hm : ∀ (i : Fin n), (1:ℕ)≤ m i) (hmix : ∀ b∈bad, 2≤b.card) :
    (maximal m bad).card=1 ↔ bad=∅ := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp⟩ := card_eq_one.mp h
    have pmax : p∈maximal m bad := by simp [hp]
    have ax (i : Fin n) : m i ≤ p i := by
      obtain ⟨b,hb,hb'⟩ := extend_maximal (axis_survives m bad hmix i)
      have : b=p := by simpa [hp] using hb
      subst b
      simpa using hb' i
    have surv := mem_diagram.mp (maximal_iff.mp pmax).1
    have eq : m=p := le_antisymm ax surv.1
    have pos (i : Fin n) : 0<p i := by rw [← eq]; exact hm i
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact surv.2 b hb (by simp [support,pos])
  · rintro rfl
    apply card_eq_one.mpr
    refine ⟨m,?_⟩
    ext a
    simp only [mem_singleton]
    constructor
    · intro h
      obtain ⟨ha,hmax⟩ := maximal_iff.mp h
      exact hmax m (by simp [survives]) (mem_diagram.mp ha).1
    · rintro rfl
      exact maximal_iff.mpr ⟨by simp [survives],fun b h le => le_antisymm le (mem_diagram.mp h).1⟩
end QuantumExterior


namespace QuantumMissing
variable {K : Type*} [Field K]
open Matrix

abbrev Block (K : Type*) := Matrix (Fin 2) (Fin 2) K
def leftArrow : Block K := !![0,1; 0,0]
def rightArrow : Block K := !![0,0; 1,0]
def idempotent : Block K := !![1,0; 0,0]

theorem square_left : (leftArrow : Block K)^2=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,leftArrow]
theorem square_right : (rightArrow : Block K)^2=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,rightArrow]
theorem product_arrows : (leftArrow : Block K)*rightArrow=idempotent := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,leftArrow,rightArrow,idempotent]
theorem stable : (idempotent : Block K)*idempotent=idempotent := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,idempotent]

def generator {n} (a b j : Fin n) : Block K := if j=a then leftArrow else if j=b then rightArrow else 0

def value {n} (g : Fin n → Block K) (w : List (Fin n)) := (w.map g).prod

theorem power_rel {n} (a b j : Fin n) (m : ℕ) (hm : 2≤ m) : (generator a b j : Block K)^m=0 := by
  have aux (x : Block K) (h : x^2=0) : x^m=0 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,h,zero_mul]
  apply aux
  unfold generator
  split_ifs <;> simp [square_left,square_right]

theorem swap_rel {n} (a b i j : Fin n) (hij : i≠j)
    (h1 : ¬(i=a ∧ j=b)) (h2 : ¬(i=b ∧ j=a)) (c : K) :
    (generator a b i : Block K)*generator a b j = c • (generator a b j *generator a b i) := by
  unfold generator
  split_ifs <;> simp_all

theorem higher_rel {n} (a b : Fin n) (w w' : List (Fin n)) (h : w.Nodup) (len : 3≤w.length)
    (perm : w.Perm w') (c : K) :
    value (generator a b : Fin n → Block K) w = c • value (generator a b) w' := by
  classical
  have exists_other : ∃ j ∈ w, j≠a ∧ j≠b := by
    by_contra! he
    have incl : w.toFinset ⊆ {a,b} := by
      intro j hj; simp only [Finset.mem_insert,Finset.mem_singleton]
      by_cases ha : j=a
      · exact Or.inl ha
      · exact Or.inr (he j (List.mem_toFinset.mp hj) ha)
    have small := Finset.card_le_card incl
    rw [List.toFinset_card_of_nodup h] at small
    have two : ({a,b} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le a ({b} : Finset (Fin n))).trans (by simp)
    omega
  obtain ⟨j,hj,hja,hjb⟩ := exists_other
  have vanish (l : List (Fin n)) (hm : j∈l) : value (generator a b : Fin n → Block K) l = 0 := by
    obtain ⟨l₁,l₂,rfl⟩ := List.mem_iff_append.mp hm
    simp [value,List.prod_append,generator,hja,hjb]
  rw [vanish _ hj,vanish _ (perm.mem_iff.mp hj),smul_zero]

theorem alternating_nonzero {n} (a b : Fin n) (ne : a≠b) (m : ℕ) :
    ((generator a b a : Block K) * generator a b b)^(m+1) ≠ 0 := by
  have eq : (generator a b a : Block K)*generator a b b=idempotent := by
    simp [generator,ne.symm,product_arrows]
  rw [eq]
  have ep : (idempotent : Block K)^(m+1)=idempotent := by
    induction m with | zero => simp | succ m ih => rw [pow_succ,ih,stable]
  rw [ep]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [idempotent] at this
end QuantumMissing

namespace QuantumNormalize
variable {K ι A : Type*} [Field K] [Ring A] [Algebra K A]

def weight (s : ι → ι → Kˣ) (i : ι) (w : List ι) := (w.map (s i)).prod
def coeff (s : ι → ι → Kˣ) : List ι → Kˣ
  | [] => 1
  | i::w => weight s i w * coeff s w
def eval (g : ι → A) (w : List ι) : A := (w.map g).prod

theorem perm_weight {w v : List ι} (p : w.Perm v) (s : ι → ι → Kˣ) (i : ι) :
    weight s i w = weight s i v := (p.map (s i)).prod_eq

/-- The normalized word is independent of the order, in every algebra satisfying the chosen swaps. -/
theorem perm_normalize (s : ι → ι → Kˣ) (g : ι → A)
    (sw : ∀ i j, ((s j i : Kˣ) : K) • (g i*g j) = ((s i j : Kˣ) : K) • (g j*g i))
    {w v : List ι} (p : w.Perm v) :
    ((coeff s w)⁻¹ : Kˣ) • eval g w = ((coeff s v)⁻¹ : Kˣ) • eval g v := by
  induction p with
  | nil => rfl
  | cons i perm ih =>
    simp only [coeff,eval,List.map_cons,List.prod_cons,mul_inv_rev]
    rw [perm_weight perm s i]
    simp only [mul_comm ((coeff s _)⁻¹) ((weight s i _)⁻¹),mul_smul,← mul_smul_comm]
    rw [show (coeff s _)⁻¹ • (List.map g _).prod = _ from ih]
    rfl
  | swap i j w =>
    simp only [coeff,weight,List.map_cons,List.prod_cons,eval,mul_inv_rev]
    have h := congrArg (fun x : A => x * eval g w) (sw j i)
    simp only [Algebra.smul_mul_assoc,mul_assoc] at h
    simp only [Units.smul_def,Units.val_mul,Units.val_inv_eq_inv_val]
    let scalar : K := ((coeff s w : K)*(weight s i w : K)*(weight s j w : K)*
      (s i j : K)*(s j i : K))⁻¹
    convert congrArg (fun z : A => scalar • z) h using 1 <;>
      simp only [smul_smul,scalar,weight,eval] <;> congr 1 <;> field_simp
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem permutation_relation (s : ι → ι → Kˣ) (g : ι → A)
    (sw : ∀ i j, ((s j i : Kˣ) : K) • (g i*g j) = ((s i j : Kˣ) : K) • (g j*g i))
    {w v : List ι} (p : w.Perm v) (c : K) :
    (eval g w = c • eval g v) ↔ (coeff s w : K) = c * (coeff s v : K) ∨ eval g v=0 := by
  have hh := perm_normalize s g sw p
  have h : eval g w = ((coeff s w : K)/(coeff s v : K)) • eval g v := by
    have he := congrArg (fun z : A => (coeff s w : Kˣ) • z) hh
    simpa [smul_smul,div_eq_mul_inv,Units.smul_def] using he
  rw [h,← sub_eq_zero,← sub_smul,smul_eq_zero]
  simp [sub_eq_zero,div_eq_iff (Units.ne_zero _)]
end QuantumNormalize

namespace QuantumExterior
open Finset
variable {K : Type*} [Field K]
variable {n : ℕ} (m : Exp n) (bad : Finset (Finset (Fin n)))
abbrev Index := ↥(diagram m bad)
abbrev States := Index m bad → K

/-- Left multiplication by a generator on the ordered-monomial basis. Every surviving transition has nonzero weight. -/
def left (c : Fin n → Exp n → Kˣ) (i : Fin n) (z : States (K:=K) m bad) (b : Index m bad) : K :=
  ∑ a : Index m bad, if a.val+unit i=b.val then (c i a.val : K)*z a else 0

theorem read_left (c : Fin n → Exp n → Kˣ) (i) (z : States (K:=K) m bad)
    (a : Index m bad) (h : a.val+unit i ∈ diagram m bad) :
    left m bad c i z ⟨_,h⟩ = (c i a.val : K)*z a := by
  unfold left
  rw [sum_eq_single a]
  · simp
  · intro b _ ne
    exact if_neg (fun he => ne (Subtype.ext (add_right_cancel he)))
  · simp

theorem socle_support (c : Fin n → Exp n → Kˣ) (z : States (K:=K) m bad) :
    (∀i, left m bad c i z=0) ↔ ∀ a : Index m bad, a.val ∉ maximal m bad → z a=0 := by
  classical
  constructor
  · intro h a ha
    have ex : ∃ i, a.val+unit i ∈ diagram m bad := by
      by_contra! hn
      exact ha (mem_filter.mpr ⟨a.property,hn⟩)
    obtain ⟨i,hi⟩ := ex
    have hx := congrFun (h i) ⟨_,hi⟩
    rw [read_left] at hx
    simpa using hx
  · intro h i
    funext b; unfold left
    apply sum_eq_zero
    intro a _
    by_cases he : a.val+unit i=b.val
    · have nonmax : a.val ∉ maximal m bad := by
        intro hm
        exact (mem_filter.mp hm).2 i (he ▸ b.property)
      simp [he,h a nonmax]
    · simp [he]

/-- This is the simultaneous kernel of the left-generator maps, as shown by socle_support. -/
def socle : Submodule K (States (K:=K) m bad) where
  carrier := {z | ∀ a : Index m bad, a.val ∉ maximal m bad → z a=0}
  zero_mem' _ _ := rfl
  add_mem' hx hy a h := by simp [hx a h,hy a h]
  smul_mem' c _ hx a h := by simp [hx a h]

def cut (a : maximal m bad) : Index m bad := ⟨a.val,(maximal_iff.mp a.property).1⟩

noncomputable def restrictSocle : socle (K:=K) m bad ≃ₗ[K] (↥(maximal m bad) → K) where
  toFun z a := z.val (cut m bad a)
  invFun z := ⟨fun a => if h : a.val ∈ maximal m bad then z ⟨a.val,h⟩ else 0,
    by intro a h; simp [h]⟩
  left_inv z := by
    ext a
    by_cases h : a.val∈maximal m bad <;> simp [h,cut]
    exact (z.property a h).symm
  right_inv z := by funext a; simp [cut,a.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem socle_rank : Module.finrank K (socle (K:=K) m bad) = (maximal m bad).card := by
  rw [(restrictSocle (K:=K) m bad).finrank_eq]
  simp

theorem socle_simple (hm : ∀ i, 1 ≤ m i) (hmix : ∀ b∈bad, 2≤b.card) :
    Module.finrank K (socle (K:=K) m bad)=1 ↔ bad=∅ := by
  rw [socle_rank, simple_iff m bad hm hmix]
end QuantumExterior

namespace QuantumExterior
open Finset
variable {K : Type*} [Field K] {n : ℕ}

def chi (s : Fin n → Fin n → Kˣ) (a b : Exp n) : Kˣ :=
  ∏ i, ∏ j, s i j ^ (a i*b j)

theorem chi_left (s : Fin n → Fin n → Kˣ) (a b c : Exp n) :
    chi s (a+b) c = chi s a c * chi s b c := by
  simp [chi,Pi.add_apply,add_mul,pow_add,prod_mul_distrib]
theorem chi_right (s : Fin n → Fin n → Kˣ) (a b c : Exp n) :
    chi s a (b+c) = chi s a b * chi s a c := by
  simp [chi,Pi.add_apply,mul_add,pow_add,prod_mul_distrib]
theorem chi_basis (s : Fin n → Fin n → Kˣ) (i j : Fin n) : chi s (unit i) (unit j) = s i j := by
  simp [chi,unit,Pi.single_apply,apply_ite]
@[simp] theorem chi_zero_left (s : Fin n → Fin n → Kˣ) (a : Exp n) : chi s 0 a = 1 := by simp [chi]
@[simp] theorem chi_zero_right (s : Fin n → Fin n → Kˣ) (a : Exp n) : chi s a 0 = 1 := by simp [chi]

abbrev Space (K : Type*) [Field K] {n} (m : Exp n) (bad : Finset (Finset (Fin n))) := Index m bad →₀ K
abbrev Operators (K : Type*) [Field K] {n} (m : Exp n) (bad : Finset (Finset (Fin n))) := Module.End K (Space K m bad)
variable (m : Exp n) (bad : Finset (Finset (Fin n))) (s : Fin n → Fin n → Kˣ)
noncomputable def shift (a : Exp n) : Operators K m bad := Finsupp.linearCombination K
  (fun b : Index m bad => if h : a+b.val ∈ diagram m bad then Finsupp.single ⟨_,h⟩ (chi s a b.val : K) else 0)

theorem apply_basis (a : Exp n) (b : Index m bad) (c : K) :
    shift m bad s a (Finsupp.single b c) =
    if h : a+b.val∈diagram m bad then Finsupp.single ⟨_,h⟩ (c*(chi s a b.val : K)) else 0 := by
  unfold shift
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp [Finsupp.smul_single]

theorem shift_zero : shift m bad s 0 = 1 := by
  apply Finsupp.lhom_ext
  intro b c
  simp [apply_basis,b.property]

theorem shift_product (a b : Exp n) :
    shift m bad s a * shift m bad s b = (chi s a b : K) • shift m bad s (a+b) := by
  apply Finsupp.lhom_ext
  intro t c
  change shift m bad s a (shift m bad s b (Finsupp.single t c)) =
    (chi s a b : K) • (shift m bad s (a+b) (Finsupp.single t c))
  rw [apply_basis,apply_basis]
  by_cases ht : b+t.val ∈ diagram m bad
  · rw [dif_pos ht,apply_basis]
    by_cases h : a+b+t.val ∈ diagram m bad
    · have h' : a+(b+t.val) ∈ diagram m bad := by simpa [add_assoc] using h
      simp only [dif_pos h,dif_pos h',Finsupp.smul_single,smul_eq_mul,chi_left,chi_right,Units.val_mul]
      congr 1
      · exact Subtype.ext (add_assoc ..).symm
      · ring
    · have h' : a+(b+t.val) ∉ diagram m bad := by simpa [add_assoc] using h
      simp [h,h']
  · have h : a+b+t.val ∉ diagram m bad := by
      intro hh
      exact ht (downward (by intro j; simp [Pi.add_apply]) hh)
    simp [ht,h]

theorem shift_dead {a : Exp n} (h : a∉diagram m bad) : shift m bad s a=0 := by
  apply Finsupp.lhom_ext
  intro t c
  have hn : a+t.val∉diagram m bad := fun hh => h (downward (by intro j; simp) hh)
  simp [apply_basis,hn]

theorem shift_swaps (i j : Fin n) :
    (s j i : K) • (shift m bad s (unit i)*shift m bad s (unit j)) =
    (s i j : K) • (shift m bad s (unit j)*shift m bad s (unit i)) := by
  simp only [shift_product,chi_basis,smul_smul]
  rw [mul_comm,add_comm]
end QuantumExterior

namespace QuantumExterior
open Finset QuantumNormalize
variable {K : Type*} [Field K] {n : ℕ}
def degree (w : List (Fin n)) : Exp n := fun i => w.count i
def word (a : Exp n) := (List.finRange n).flatMap (fun i => List.replicate (a i) i)

@[simp] theorem degree_nil : degree ([] : List (Fin n)) = 0 := rfl
@[simp] theorem degree_cons (i : Fin n) (w : List (Fin n)) : degree (i::w) = unit i + degree w := by
  funext j; by_cases eq : j=i <;> simp [degree,unit,eq,Ne.symm,add_comm] at *
@[simp] theorem degree_append (u v : List (Fin n)) : degree (u++v) = degree u+degree v := by
  funext i; exact List.count_append
@[simp] theorem degree_word (a : Exp n) : degree (word a) = a := by
  have aux (l : List (Fin n)) (j : Fin n) :
      (l.flatMap (fun i => List.replicate (a i) i)).count j = l.count j*a j := by
    induction l with
    | nil => simp
    | cons i w h =>
      by_cases he : i=j <;> simp [List.count_replicate,he,h,add_mul,add_comm]
  funext i
  simpa [degree,word] using aux (List.finRange n) i

theorem perm_iff_degree {u v : List (Fin n)} : u.Perm v ↔ degree u=degree v := by
  rw [List.perm_iff_count]; exact ⟨funext,congrFun⟩

theorem prefix_perm {u v : List (Fin n)} (h : degree u ≤ degree v) :
    (u++word (degree v-degree u)).Perm v := by
  rw [perm_iff_degree,degree_append,degree_word]
  funext i
  change degree u i+(degree v i-degree u i)=degree v i
  exact Nat.add_sub_of_le (h i)

variable (m : Exp n) (bad : Finset (Finset (Fin n))) (s : Fin n → Fin n → Kˣ)
theorem chi_weight (i : Fin n) (w : List (Fin n)) : chi s (unit i) (degree w) = weight s i w := by
  induction w with
  | nil => simp [weight]
  | cons j w ih => simp [chi_right,chi_basis,ih,weight]

theorem model_word (w : List (Fin n)) :
    eval (fun i => shift m bad s (unit i)) w = (coeff s w : K) • shift m bad s (degree w) := by
  induction w with
  | nil => simp [eval,coeff,shift_zero]
  | cons i w ih =>
    change shift m bad s (unit i) * eval _ w = _
    rw [ih,mul_smul_comm,shift_product,degree_cons,chi_weight]
    simp only [coeff,Units.val_mul,smul_smul]
    rw [mul_comm]
end QuantumExterior

namespace QuantumExterior
open Finset QuantumNormalize
variable {K : Type*} [Field K] {n : ℕ}
structure Bin (K : Type*) [Field K] (n : ℕ) where
  src : List (Fin n)
  dst : List (Fin n)
  perm : src.Perm dst
  nodup : src.Nodup
  mixed : 2 ≤ src.length
  scalar : Kˣ

def fits (s : Fin n → Fin n → Kˣ) (r : Bin K n) := coeff s r.src = r.scalar * coeff s r.dst
noncomputable def forbidden (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) : Finset (Finset (Fin n)) := by
  classical exact ((R.filter (fun r => !decide (fits s r))).map (fun r => r.src.toFinset)).toFinset

theorem mem_forbidden {s : Fin n → Fin n → Kˣ} {R : List (Bin K n)} {b} :
    b∈forbidden s R ↔ ∃r∈R, ¬fits s r ∧ r.src.toFinset=b := by
  classical simp [forbidden,and_assoc]

theorem forbidden_mixed (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) :
    ∀ b∈forbidden s R, 2≤b.card := by
  intro b hb; obtain ⟨r,_,_,rfl⟩ := mem_forbidden.mp hb
  simpa [List.toFinset_card_of_nodup r.nodup] using r.mixed

theorem degree_support (w : List (Fin n)) : support (degree w) = w.toFinset := by
  ext i; simp [support,degree,List.count_pos_iff]
theorem degree_replicate (k : ℕ) (i : Fin n) : degree (List.replicate k i) = Pi.single i k := by
  funext j; by_cases h : i=j <;> simp [degree,List.count_replicate,h,Ne.symm]

variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n))
abbrev Free (K : Type*) [Field K] (n : ℕ) := FreeAlgebra K (Fin n)
inductive Rel : Free K n → Free K n → Prop where
  | power (i : Fin n) : Rel ((FreeAlgebra.ι K i)^(m i+1)) 0
  | swap (i j : Fin n) : Rel ((s j i : K) • (FreeAlgebra.ι K i*FreeAlgebra.ι K j))
      ((s i j : K) • (FreeAlgebra.ι K j*FreeAlgebra.ι K i))
  | extra (r : Bin K n) (hr : r∈R) : Rel (eval (FreeAlgebra.ι K) r.src)
      ((r.scalar : K) • eval (FreeAlgebra.ι K) r.dst)

abbrev AlgebraQ := RingQuot (Rel m s R)
noncomputable def gen (i : Fin n) : AlgebraQ m s R := RingQuot.mkAlgHom K (Rel m s R) (FreeAlgebra.ι K i)

theorem map_eval {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (f : A →ₐ[K] B) (g : Fin n → A) (w : List (Fin n)) :
    f (eval g w) = eval (fun i => f (g i)) w := by
  induction w with
  | nil => simp [eval]
  | cons i w ih => change f (g i*eval g w) = f (g i)*_; rw [map_mul,ih]; rfl

theorem gen_power (i : Fin n) : gen m s R i^(m i+1)=0 := by
  have h := RingQuot.mkAlgHom_rel K (Rel.power (m:=m) (s:=s) (R:=R) i)
  simpa [gen] using h

theorem gen_swap (i j : Fin n) : (s j i : K) • (gen m s R i * gen m s R j) =
    (s i j : K) • (gen m s R j * gen m s R i) := by
  have h := RingQuot.mkAlgHom_rel K (Rel.swap (m:=m) (s:=s) (R:=R) i j)
  simpa [gen] using h

theorem gen_extra (r : Bin K n) (hr : r∈R) :
    eval (gen m s R) r.src = (r.scalar : K) • eval (gen m s R) r.dst := by
  have h := RingQuot.mkAlgHom_rel K (Rel.extra (m:=m) (s:=s) (R:=R) r hr)
  rw [map_eval,map_smul,map_eval] at h
  exact h

theorem zero_of_prefix (u w : List (Fin n)) (h : degree u ≤ degree w)
    (hz : eval (gen m s R) u=0) : eval (gen m s R) w=0 := by
  have he := perm_normalize s (gen m s R) (gen_swap m s R) (prefix_perm h)
  have prod : eval (gen m s R) (u++word (degree w-degree u)) = 0 := by
    simpa [eval,List.prod_append] using congrArg (· * eval (gen m s R) (word (degree w-degree u))) hz
  have h := congrArg (fun z : AlgebraQ m s R => (coeff s w) • z) he.symm
  simpa [prod,smul_smul] using h

theorem gen_dead (w : List (Fin n)) (hd : degree w∉diagram m (forbidden s R)) :
    eval (gen m s R) w=0 := by
  classical
  by_cases fitsBox : degree w ≤ m
  · have ex : ∃ b∈forbidden s R, b⊆support (degree w) := by
      by_contra! he; exact hd (mem_diagram.mpr ⟨fitsBox,he⟩)
    obtain ⟨b,hb,hs⟩ := ex
    obtain ⟨r,hr,hbad,rfl⟩ := mem_forbidden.mp hb
    have hsrc : eval (gen m s R) r.src=0 := by
      have h := (permutation_relation s (gen m s R) (gen_swap m s R) r.perm (r.scalar : K)).mp
        (gen_extra m s R r hr)
      rcases h with h | h
      · exact False.elim (hbad (Units.ext h))
      · simp [gen_extra m s R r hr,h]
    apply zero_of_prefix m s R r.src w _ hsrc
    intro i; by_cases h : i∈r.src
    · have hh := hs (List.mem_toFinset.mpr h)
      simpa [support,degree,List.count_eq_one_of_mem r.nodup h] using hh
    · simp [degree,List.count_eq_zero_of_not_mem h]
  · have ex : ∃ i, m i < degree w i := by simpa [Pi.le_def,not_forall] using fitsBox
    obtain ⟨i,hi⟩ := ex
    apply zero_of_prefix m s R (List.replicate (m i+1) i) w
    · rw [degree_replicate]; intro j
      by_cases e : j=i <;> simp [e,hi]
    · simpa [eval] using gen_power m s R i
end QuantumExterior

namespace QuantumExterior
open Finset QuantumNormalize
open scoped Pointwise
variable {K : Type*} [Field K] {n : ℕ}
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n))
noncomputable abbrev bads := forbidden s R
noncomputable def modelGen (i : Fin n) : Operators K m (bads s R) := shift m (bads s R) s (unit i)

theorem modelGen_power (i : Fin n) : modelGen m s R i^(m i+1)=0 := by
  have h : degree (List.replicate (m i+1) i) ∉ diagram m (bads s R) := by
    intro h
    have hi := (mem_diagram.mp h).1 i
    simp [degree] at hi
  have hc := model_word m (bads s R) s (List.replicate (m i+1) i)
  simpa [eval,modelGen,shift_dead m (bads s R) s h] using hc

theorem modelGen_extra (r : Bin K n) (hr : r∈R) :
    eval (modelGen m s R) r.src = (r.scalar : K) • eval (modelGen m s R) r.dst := by
  by_cases eq : fits s r
  · apply (permutation_relation s _ (shift_swaps m (bads s R) s) r.perm _).mpr
    exact Or.inl (congrArg Units.val eq)
  · have hb : r.src.toFinset∈bads s R := mem_forbidden.mpr ⟨r,hr,eq,rfl⟩
    have hd : degree r.src∉diagram m (bads s R) := by
      intro h; exact (mem_diagram.mp h).2 _ hb (by rw [degree_support])
    have he := perm_iff_degree.mp r.perm
    change eval (fun i => shift m (bads s R) s (unit i)) _ = _ • eval (fun i => shift m (bads s R) s (unit i)) _
    rw [model_word,model_word,← he,shift_dead m (bads s R) s hd]; simp

noncomputable def represent : AlgebraQ m s R →ₐ[K] Operators K m (bads s R) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (modelGen m s R),by
    intro x y h
    cases h with
    | power i => simpa using modelGen_power m s R i
    | swap i j => simpa [modelGen] using shift_swaps m (bads s R) s i j
    | extra r hr =>
      rw [map_eval (FreeAlgebra.lift K (modelGen m s R)) (FreeAlgebra.ι K) r.src, map_smul,
        map_eval (FreeAlgebra.lift K (modelGen m s R)) (FreeAlgebra.ι K) r.dst]
      simpa using modelGen_extra m s R r hr⟩

theorem represent_gen (i : Fin n) : represent m s R (gen m s R i) = modelGen m s R i := by
  simp [represent,gen,RingQuot.liftAlgHom_mkAlgHom_apply]

def vacuum : Index m (bads s R) := ⟨0,by
  apply mem_diagram.mpr
  refine ⟨by simp,?_⟩
  intro b hb h
  have he : b=∅ := by simpa [support] using h
  have hm := forbidden_mixed s R b hb
  simp [he] at hm⟩

noncomputable def observe : AlgebraQ m s R →ₗ[K] Space K m (bads s R) where
  toFun a := (represent m s R a) (Finsupp.single (vacuum m s R) 1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

noncomputable def monomial (a : Index m (bads s R)) : AlgebraQ m s R :=
  ((coeff s (word a.val))⁻¹ : Kˣ) • eval (gen m s R) (word a.val)

theorem observe_monomial (a : Index m (bads s R)) :
    observe m s R (monomial m s R a)=Finsupp.single a 1 := by
  have hm : represent m s R (eval (gen m s R) (word a.val)) =
      (coeff s (word a.val) : K) • shift m (bads s R) s a.val := by
    calc
      _ = eval (fun i => represent m s R (gen m s R i)) (word a.val) :=
        by
          have aux (w : List (Fin n)) : represent m s R (eval (gen m s R) w) =
              eval (fun i => represent m s R (gen m s R i)) w := by
            induction w with
            | nil => simp [eval]
            | cons i w ih =>
              change represent m s R (gen m s R i * eval (gen m s R) w) = _ * eval _ w
              rw [map_mul,ih]
          exact aux _
      _ = eval (fun i => shift m (bads s R) s (unit i)) (word a.val) := by simp [represent_gen,modelGen]
      _ = _ := by rw [model_word,degree_word]
  change (represent m s R (monomial m s R a)) (Finsupp.single (vacuum m s R) 1) = _
  rw [monomial,Units.smul_def,map_smul,hm]
  simp [apply_basis,vacuum,a.property]

theorem monomial_independent : LinearIndependent K (monomial m s R) := by
  apply LinearIndependent.of_comp (observe m s R)
  simpa [Function.comp_def,observe_monomial] using Finsupp.linearIndependent_single_one K (Index m (bads s R))

theorem all_words_span : Submodule.span K (Set.range (eval (gen m s R))) = ⊤ := by
  let Q := AlgebraQ m s R
  let g := gen m s R
  let W := Submodule.span K (Set.range (eval g))
  have closed : W*W ≤ W := by
    rw [show W*W = Submodule.span K ((Set.range (eval g))*(Set.range (eval g))) from Submodule.span_mul_span K _ _]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    apply Submodule.subset_span
    exact ⟨u++v,by simp [eval,List.prod_append]⟩
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨p,rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel m s R) a
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    have hone : (1 : Q) ∈ W := Submodule.subset_span ⟨[],rfl⟩
    simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem c hone
  | grade1 i => exact Submodule.subset_span ⟨[i],by simp [eval,gen]⟩
  | mul a b ha hb => rw [map_mul]; exact closed (Submodule.mul_mem_mul ha hb)
  | add a b ha hb => rw [map_add]; exact W.add_mem ha hb

theorem monomial_span : Submodule.span K (Set.range (monomial m s R)) = ⊤ := by
  let W := Submodule.span K (Set.range (monomial m s R))
  apply top_unique
  rw [← all_words_span m s R]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  by_cases h : degree w∈diagram m (bads s R)
  · let a : Index m (bads s R) := ⟨_,h⟩
    have p : w.Perm (word a.val) := perm_iff_degree.mpr (by simp [a])
    have eq := perm_normalize s (gen m s R) (gen_swap m s R) p
    have hb : monomial m s R a∈W := Submodule.subset_span ⟨a,rfl⟩
    have hz : ((coeff s w)⁻¹ : Kˣ) • eval (gen m s R) w ∈ W := eq ▸ hb
    simpa [smul_smul] using W.smul_mem (coeff s w : K) hz
  · rw [gen_dead m s R w h]; exact W.zero_mem
noncomputable def orderedBasis : Module.Basis (Index m (bads s R)) K (AlgebraQ m s R) :=
  Module.Basis.mk (monomial_independent m s R) (monomial_span m s R).ge
end QuantumExterior

namespace QuantumExterior
open Finset QuantumNormalize
variable {K : Type*} [Field K] {n : ℕ}
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n))

theorem observe_eq : observe m s R = (orderedBasis m s R).repr.toLinearMap := by
  apply (orderedBasis m s R).ext
  intro a
  rw [LinearEquiv.coe_coe,Module.Basis.repr_self]
  simpa [orderedBasis,Module.Basis.mk_apply] using observe_monomial m s R a

theorem observe_mul (i : Fin n) (x : AlgebraQ m s R) :
    observe m s R (gen m s R i*x) = shift m (bads s R) s (unit i) (observe m s R x) := by
  change represent m s R _ _=_
  rw [map_mul,Module.End.mul_apply,represent_gen]
  rfl

theorem shift_coefficient (i : Fin n) (z : Space K m (bads s R)) (b : Index m (bads s R)) :
    shift m (bads s R) s (unit i) z b =
      left m (bads s R) (fun j a => chi s (unit j) a) i (fun a => z a) b := by
  classical
  rw [shift,Finsupp.linearCombination_apply,Finsupp.sum_apply,Finsupp.sum_fintype _ _ (by simp)]
  unfold left
  apply sum_congr rfl
  intro a _
  by_cases h : unit i+a.val∈diagram m (bads s R)
  · rw [dif_pos h,Finsupp.smul_apply,Finsupp.single_apply]
    by_cases e : a.val+unit i=b.val
    · have h' : (⟨unit i+a.val,h⟩ : Index m (bads s R)) = b := Subtype.ext ((add_comm ..).trans e)
      simp [h',e,mul_comm]
    · have h' : (⟨unit i+a.val,h⟩ : Index m (bads s R)) ≠ b := fun h => e ((add_comm ..).trans (congrArg Subtype.val h))
      simp [e,h']
  · have e : a.val+unit i≠b.val := by
      intro eq
      exact h (by rw [add_comm,eq]; exact b.property)
    simp [h,e]
noncomputable def regularSocle : Submodule K (AlgebraQ m s R) :=
  ⨅ i : Fin n, LinearMap.ker (LinearMap.mulLeft K (gen m s R i))

theorem mem_regularSocle (x : AlgebraQ m s R) :
    x∈regularSocle m s R ↔ ∀ i, gen m s R i*x=0 := by simp [regularSocle]

theorem socle_correspondence (x : AlgebraQ m s R) :
    x∈regularSocle m s R ↔ (orderedBasis m s R).equivFun x ∈ socle (K:=K) m (bads s R) := by
  let e := (orderedBasis m s R).equivFun
  have co (y : AlgebraQ m s R) : e y = (fun a => observe m s R y a) := by
    rw [observe_eq]; rfl
  have left_eq (i : Fin n) : e (gen m s R i*x) =
      left m (bads s R) (fun j a => chi s (unit j) a) i (e x) := by
    rw [co,co,observe_mul]
    exact funext (shift_coefficient m s R i (observe m s R x))
  rw [mem_regularSocle]
  change (∀ i, gen m s R i*x=0) ↔ ∀ a : Index m (bads s R), _ → e x a=0
  rw [← socle_support (K:=K) m (bads s R) (fun j a => chi s (unit j) a)]
  simp_rw [← left_eq]
  simp

theorem regularSocle_rank : Module.finrank K (regularSocle m s R) = (maximal m (bads s R)).card := by
  let e := (orderedBasis m s R).equivFun
  have eq : (regularSocle m s R).map e.toLinearMap = socle (K:=K) m (bads s R) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (socle_correspondence m s R _).mp hy
    · intro hz
      refine ⟨e.symm z,(socle_correspondence m s R _).mpr ?_,e.apply_symm_apply z⟩
      change e (e.symm z)∈_; simpa using hz
  rw [← socle_rank (K:=K),← eq]
  exact (e.submoduleMap (regularSocle m s R)).finrank_eq

theorem presentation_simple (hm : ∀ i, 1 ≤ m i) :
    Module.finrank K (regularSocle m s R)=1 ↔ ∀ r∈R, fits s r := by
  rw [regularSocle_rank,simple_iff _ _ hm (forbidden_mixed s R)]
  constructor
  · intro h r hr
    by_contra hn; have hb : r.src.toFinset∈forbidden s R := mem_forbidden.mpr ⟨r,hr,hn,rfl⟩
    change forbidden s R = ∅ at h
    simp [h] at hb
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb; obtain ⟨r,hr,hn,_⟩ := mem_forbidden.mp hb
    exact hn (h r hr)

theorem admissible : ∀ w : List (Fin n), (∑ i, m i)<w.length → eval (gen m s R) w=0 := by
  have count_length (w : List (Fin n)) : ∑ i,degree w i = w.length := by
    induction w with
    | nil => simp
    | cons i w h => simp [Pi.add_apply,sum_add_distrib,unit,Pi.single_apply,h,add_comm]
  intro w hw
  apply gen_dead
  intro he
  have lo := sum_le_sum (s:=univ) (fun i _ => (mem_diagram.mp he).1 i)
  rw [count_length] at lo
  omega
end QuantumExterior

namespace QuantumExterior
open QuantumNormalize
variable {K : Type*} [Field K] {n : ℕ}
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))
inductive SparseRel : Free K n → Free K n → Prop where
  | power (i : Fin n) : SparseRel ((FreeAlgebra.ι K i)^(m i+1)) 0
  | swap (i j : Fin n) (ne : i≠j) (edge : {i,j}∈pairs) :
      SparseRel ((s j i : K) • (FreeAlgebra.ι K i*FreeAlgebra.ι K j))
        ((s i j : K) • (FreeAlgebra.ι K j*FreeAlgebra.ι K i))
  | extra (r : Bin K n) (hr : r∈R) : SparseRel (eval (FreeAlgebra.ι K) r.src)
      ((r.scalar : K) • eval (FreeAlgebra.ι K) r.dst)
abbrev SparseQ := RingQuot (SparseRel m s R pairs)
noncomputable def sparseGen (i : Fin n) : SparseQ m s R pairs :=
  RingQuot.mkAlgHom K (SparseRel m s R pairs) (FreeAlgebra.ι K i)
variable {a b : Fin n} (ne : a≠b) (missing : ({a,b} : Finset (Fin n))∉pairs)
    (hm : ∀i, 1 ≤ m i) (long : ∀r∈R, 3≤r.src.length)

noncomputable def toMatrix : SparseQ m s R pairs →ₐ[K] QuantumMissing.Block K :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (QuantumMissing.generator a b),by
    intro x y h
    cases h with
    | power i => simpa using (QuantumMissing.power_rel (K:=K) a b i (m i+1) (by have:=hm i; omega))
    | swap i j neq he =>
      have h1 : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact missing he
      have h2 : ¬(i=b ∧ j=a) := by
        rintro ⟨rfl,rfl⟩
        apply missing
        simpa [Finset.pair_comm] using he
      have hxy := QuantumMissing.swap_rel (K:=K) a b i j neq h1 h2 0
      have hyx := QuantumMissing.swap_rel (K:=K) a b j i neq.symm
        (by rintro ⟨rfl,rfl⟩; exact h2 ⟨rfl,rfl⟩) (by rintro ⟨rfl,rfl⟩;exact h1 ⟨rfl,rfl⟩) 0
      simp only [zero_smul] at hxy hyx
      simp [hxy,hyx]
    | extra r hr =>
      let f := FreeAlgebra.lift K (QuantumMissing.generator a b : Fin n → QuantumMissing.Block K)
      rw [map_eval f (FreeAlgebra.ι K) r.src,map_smul,map_eval f (FreeAlgebra.ι K) r.dst]
      simpa [f,eval,QuantumMissing.value] using QuantumMissing.higher_rel a b r.src r.dst r.nodup (long r hr) r.perm (r.scalar : K)⟩

include ne missing hm long in
theorem sparse_alternating (k : ℕ) :
    (sparseGen m s R pairs a*sparseGen m s R pairs b)^(k+1)≠0 := by
  intro h
  have hh := congrArg (toMatrix m s R pairs ne missing hm long) h
  have g (i : Fin n) : toMatrix m s R pairs ne missing hm long (sparseGen m s R pairs i) =
      QuantumMissing.generator a b i := by
    simp [toMatrix,sparseGen,RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [map_pow,map_mul,g,QuantumMissing.alternating_nonzero a b ne k] at hh
end QuantumExterior

namespace QuantumExterior
open Finset QuantumNormalize
variable {K : Type*} [Field K] {n : ℕ}
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))

def covered (P : Finset (Finset (Fin n))) := ∀ i j : Fin n, i≠j → {i,j}∈P

noncomputable def toFull : SparseQ m s R pairs →ₐ[K] AlgebraQ m s R :=
  RingQuot.liftAlgHom K ⟨RingQuot.mkAlgHom K (Rel m s R),by
    intro x y h
    apply RingQuot.mkAlgHom_rel
    cases h with
    | power i => exact Rel.power i
    | swap i j _ _ => exact Rel.swap i j
    | extra r hr => exact Rel.extra r hr⟩

noncomputable def toSparse (hc : covered pairs) : AlgebraQ m s R →ₐ[K] SparseQ m s R pairs :=
  RingQuot.liftAlgHom K ⟨RingQuot.mkAlgHom K (SparseRel m s R pairs),by
    intro x y h
    cases h with
    | power i => exact RingQuot.mkAlgHom_rel K (SparseRel.power i)
    | swap i j =>
      by_cases e : i=j
      · subst j; rfl
      · exact RingQuot.mkAlgHom_rel K (SparseRel.swap i j e (hc i j e))
    | extra r hr => exact RingQuot.mkAlgHom_rel K (SparseRel.extra r hr)⟩

noncomputable def fullEquiv (hc : covered pairs) : SparseQ m s R pairs ≃ₐ[K] AlgebraQ m s R :=
  AlgEquiv.ofAlgHom (toFull m s R pairs) (toSparse m s R pairs hc) (by
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel m s R) x
    simp [toFull,toSparse,RingQuot.liftAlgHom_mkAlgHom_apply]) (by
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := RingQuot.mkAlgHom_surjective K (SparseRel m s R pairs) x
    simp [toFull,toSparse,RingQuot.liftAlgHom_mkAlgHom_apply])

theorem fullEquiv_gen (hc : covered pairs) (i : Fin n) :
    fullEquiv m s R pairs hc (sparseGen m s R pairs i) = gen m s R i := by
  simp [fullEquiv,toFull,gen,sparseGen,RingQuot.liftAlgHom_mkAlgHom_apply]

noncomputable def sparseSocle : Submodule K (SparseQ m s R pairs) :=
  ⨅ i : Fin n, LinearMap.ker (LinearMap.mulLeft K (sparseGen m s R pairs i))

theorem transfer_rank (hc : covered pairs) :
    Module.finrank K (sparseSocle m s R pairs) = Module.finrank K (regularSocle m s R) := by
  let e := fullEquiv m s R pairs hc
  have iff (x : SparseQ m s R pairs) : x∈sparseSocle m s R pairs ↔ e x∈regularSocle m s R := by
    simp only [sparseSocle, Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.mulLeft_apply,mem_regularSocle]
    have hg (i : Fin n) : e (sparseGen m s R pairs i) = gen m s R i := fullEquiv_gen m s R pairs hc i
    constructor
    · intro h i
      rw [← hg,← map_mul,h i,map_zero]
    · intro h i
      apply e.injective
      rw [map_mul,hg,h i,map_zero]
  have hh : (sparseSocle m s R pairs).map e.toLinearEquiv.toLinearMap = regularSocle m s R := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩; exact (iff a).mp ha
    · intro hx
      refine ⟨e.symm x,(iff _).mpr ?_,e.apply_symm_apply x⟩; simpa using hx
  rw [← hh]; exact (e.toLinearEquiv.submoduleMap _).finrank_eq

def nilpotentWords : Prop := ∃ L : ℕ, ∀ w : List (Fin n), L≤w.length → eval (sparseGen m s R pairs) w=0

theorem nilpotent_iff (hm : ∀i, 1 ≤ m i) (hl : ∀ r∈R, 3≤r.src.length) :
    nilpotentWords m s R pairs ↔ covered pairs := by
  classical
  constructor
  · rintro ⟨L,hL⟩ a b ne
    by_contra he
    let w := (List.replicate (L+1) [a,b]).flatten
    have len : L≤w.length := by simp [w]; omega
    have eq := hL w len
    have prod : eval (sparseGen m s R pairs) w =
        (sparseGen m s R pairs a*sparseGen m s R pairs b)^(L+1) := by
      simp [w,eval,List.map_flatten,List.prod_flatten]
    exact sparse_alternating m s R pairs ne he hm hl L (prod ▸ eq)
  · intro hc
    refine ⟨(∑ i,m i)+1,fun w hw => ?_⟩
    let e := fullEquiv m s R pairs hc
    apply e.injective
    rw [map_zero]
    have map_word : e (eval (sparseGen m s R pairs) w) = eval (gen m s R) w := by
      clear hw
      induction w with
      | nil => simp [eval]
      | cons i w ih =>
        change e (sparseGen m s R pairs i*eval _ w) = gen m s R i*eval _ w
        rw [map_mul,show e (sparseGen m s R pairs i)=gen m s R i from fullEquiv_gen ..,ih]
    rw [map_word]; exact admissible m s R w hw

theorem classification (hm : ∀i, 1 ≤ m i) (hl : ∀r∈R, 3≤r.src.length) :
    nilpotentWords m s R pairs ∧ Module.finrank K (sparseSocle m s R pairs)=1 ↔
      covered pairs ∧ ∀r∈R, fits s r := by
  rw [nilpotent_iff m s R pairs hm hl]
  exact and_congr_right (fun hc => by rw [transfer_rank m s R pairs hc,presentation_simple m s R hm])
end QuantumExterior

namespace QuantumCyclic

/-- Eight monomials, with indices rotating around the directed cycle X,Y,Z,X. -/
inductive Tile
  | one
  | gen (i : Fin 3)
  | pair (i : Fin 3)
  | top
  deriving DecidableEq, Fintype

def product : Tile → Tile → Option Tile
  | .one,b => some b
  | a,.one => some a
  | .gen i,.gen j => if j=i+1 then some (.pair i) else none
  | .gen i,.pair j => if j=i+1 then some .top else none
  | .pair i,.gen j => if j=i+2 then some .top else none
  | _,_ => none

theorem associative : ∀ a b c, (product a b).bind (product · c) = (product b c).bind (product a) := by decide
theorem size_eight : Fintype.card Tile=8 := by decide

def dual : Tile → Tile
  | .one => .top
  | .top => .one
  | .gen i => .pair (i+1)
  | .pair i => .gen (i+2)

theorem trace_duality : ∀ a b, (product a b=some .top ↔ b=dual a) ∧
    (product a b=some .top ↔ product b a=some .top) := by decide
theorem dual_involutive : Function.Involutive dual := by change ∀ a : Tile, dual (dual a)=a; decide

theorem square_and_reverse : ∀ i : Fin 3, product (.gen i) (.gen i)=none ∧
    product (.gen (i+1)) (.gen i)=none ∧ product (.gen i) (.gen (i+1))=some (.pair i) := by decide

theorem rotations : ∀ i : Fin 3,
    ((product (.gen i) (.gen (i+1))).bind (product · (.gen (i+2))))=some .top := by decide

theorem four_letters_zero : ∀ i j k l : Fin 3,
    (((product (.gen i) (.gen j)).bind (product · (.gen k))).bind (product · (.gen l)))=none := by decide
theorem only_top : ∀ a : Tile, (∀ i : Fin 3, product (.gen i) a=none) ↔ a=.top := by decide

variable {K : Type*} [Field K]
def tracePair (x y : Tile → K) : K := ∑ a, x a*y (dual a)
theorem trace_nondegenerate (x : Tile → K) (h : ∀ y, tracePair x y=0) : x=0 := by
  funext i
  have h0 := h (Pi.single (dual i) 1)
  simpa [tracePair,Pi.single_apply,dual_involutive.injective.eq_iff,mul_ite] using h0
theorem trace_symmetric (x y : Tile → K) : tracePair x y = tracePair y x := by
  let e : Tile ≃ Tile := ⟨dual,dual,dual_involutive,dual_involutive⟩
  apply Fintype.sum_equiv e
  intro a
  change x a*y (dual a) = y (dual a)*x (dual (dual a))
  rw [dual_involutive a,mul_comm]
end QuantumCyclic
