import Mathlib

/-! Reconstructing positive roots from the Coxeter interval in type A₂.
Source: https://mathoverflow.net/questions/236501 -/

namespace MO236501

abbrev Index := Fin 3
abbrev W := Equiv.Perm Index

def simple₁ : W := Equiv.swap 0 1
def simple₂ : W := Equiv.swap 1 2
def coxeter : W := simple₁ * simple₂

def reflection : Index → W := ![simple₁,simple₂,Equiv.swap 2 0]

def conjugate (w : W) : W := coxeter * w * coxeter⁻¹

def refls : Finset W := {simple₁,simple₂,Equiv.swap 2 0}

theorem actual_transpositions : ∀ w : W, w ∈ refls ↔ ∃ i j : Index, i ≠ j ∧ w = Equiv.swap i j := by
  decide

theorem reflection_range : ∀ w : W, w ∈ refls ↔ ∃ i, reflection i = w := by decide
theorem reflection_injective : Function.Injective reflection := by decide

/-- The reflection length, checked against products of actual transpositions below. -/
def length (w : W) : ℕ := if w=1 then 0 else if w∈refls then 1 else 2

theorem factor_table : ∀ w : W, length w = 2 → ∃ a ∈ refls, ∃ b ∈ refls, a*b=w := by decide

theorem minimum_length (w : W) :
    IsLeast {n | ∃ xs : List W, (∀ x ∈ xs, x ∈ refls) ∧ xs.prod=w ∧ xs.length=n} (length w) := by
  constructor
  · by_cases he : w=1
    · exact ⟨[],by simp,by simp [he],by simp [he,length]⟩
    · by_cases hr : w∈refls
      · exact ⟨[w],by simpa,by simp,by simp [length,he,hr]⟩
      · have hw : length w=2 := by simp [length,he,hr]
        obtain ⟨a,ha,b,hb,hab⟩ := factor_table w hw
        exact ⟨[a,b],by simp [ha,hb],by simpa using hab,by simp [hw]⟩
  · rintro n ⟨xs,hr,rfl,rfl⟩
    cases xs with
    | nil => simp [length]
    | cons a xs =>
      have ha := hr a (by simp)
      cases xs with
      | nil => by_cases h : a=1 <;> simp [length,ha,h]
      | cons b xs =>
        simp only [List.length_cons]
        unfold length
        split_ifs <;> omega

def below (u v : W) : Prop := length u + length (u⁻¹*v) = length v
instance : DecidableRel below := fun u v => inferInstanceAs (Decidable (length u + length (u⁻¹*v) = length v))

theorem absolute_interval : ∀ w : W, below 1 w ∧ below w coxeter ↔
    w = 1 ∨ w ∈ refls ∨ w = coxeter := by decide

theorem conjugation_preserves : conjugate 1 = 1 ∧ conjugate coxeter = coxeter ∧
    (∀ u v : W, below (conjugate u) (conjugate v) ↔ below u v) ∧
    (∀ i : Index, conjugate (reflection i) = reflection (i+1)) := by decide

/-- A transitive cyclic action on these three points precludes any strict comparisons. -/
theorem invariant_discrete (R : Index → Index → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b d, R a b → R b d → R a d)
    (hanti : ∀ a b, R a b → R b a → a=b)
    (hrot : ∀ a b, R a b → R (a+1) (b+1)) :
    ∀ a b, R a b ↔ a=b := by
  intro a b
  constructor
  · intro h
    have h' := hrot a b h
    have h'' := hrot (a+1) (b+1) h'
    fin_cases a <;> fin_cases b <;> norm_num at * <;> grind
  · rintro rfl
    exact hrefl _

def root : Index → ℕ × ℕ := ![(1,0),(0,1),(1,1)]

def rootLE (i j : Index) : Prop := (root i).1 ≤ (root j).1 ∧ (root i).2 ≤ (root j).2
instance : DecidableRel rootLE := fun i j => inferInstanceAs (Decidable ((root i).1 ≤ (root j).1 ∧ (root i).2 ≤ (root j).2))

def Ideal (R : Index → Index → Prop) (s : Finset Index) : Prop :=
  ∀ a b, R a b → b ∈ s → a ∈ s
instance (R : Index → Index → Prop) [DecidableRel R] (s : Finset Index) : Decidable (Ideal R s) :=
  inferInstanceAs (Decidable (∀ a b, R a b → b ∈ s → a ∈ s))

def ideals (R : Index → Index → Prop) [DecidableRel R] : Finset (Finset Index) :=
  Finset.univ.filter (Ideal R)

theorem ideal_counts : (ideals rootLE).card = 5 ∧ (ideals Eq).card = 8 := by decide


/-- The type A positive roots e_i-e_j for i<j, in the usual three-coordinate realization. -/
def difference (i j k : Index) : ℤ := (if k=i then 1 else 0) - (if k=j then 1 else 0)

/-- Expand coordinates in the basis e₀-e₁, e₁-e₂. -/
def expand (p : ℕ × ℕ) : Index → ℤ := ![(p.1:ℤ),(p.2:ℤ)-p.1,-(p.2:ℤ)]

theorem positive_roots (v : Index → ℤ) :
    (∃ i, expand (root i)=v) ↔ ∃ i j : Index, i<j ∧ difference i j=v := by
  have forward : ∀ k : Index, ∃ i j : Index, i<j ∧ difference i j=expand (root k) := by decide
  have back : ∀ i j : Index, i<j → ∃ k : Index, expand (root k)=difference i j := by decide
  constructor
  · rintro ⟨k,rfl⟩; exact forward k
  · rintro ⟨i,j,h,rfl⟩; exact back i j h

theorem positive_order (i j : Index) : rootLE i j ↔
    ∃ a b : ℕ, expand (root j) - expand (root i) = expand (a,b) := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨(root j).1-(root i).1,(root j).2-(root i).2,?_⟩
    funext k
    fin_cases k <;> simp [expand] <;> omega
  · rintro ⟨a,b,h⟩
    have h₁ := congrFun h 0
    have h₂ := congrFun h 2
    simp [expand] at h₁ h₂
    exact ⟨by omega,by omega⟩

/-- These are necessary conditions for any intrinsic partial order on the reflections:
conjugation by c preserves every piece of the interval data. -/
def Intrinsic (R : W → W → Prop) : Prop :=
  (∀ a ∈ refls, R a a) ∧
  (∀ a ∈ refls, ∀ b ∈ refls, ∀ d ∈ refls, R a b → R b d → R a d) ∧
  (∀ a ∈ refls, ∀ b ∈ refls, R a b → R b a → a=b) ∧
  (∀ a ∈ refls, ∀ b ∈ refls, R a b → R (conjugate a) (conjugate b))

def onIndices (R : W → W → Prop) (a b : Index) : Prop := R (reflection a) (reflection b)
instance (R : W → W → Prop) [d : DecidableRel R] : DecidableRel (onIndices R) :=
  fun a b => d (reflection a) (reflection b)

theorem intrinsic_on_indices (R : W → W → Prop) (h : Intrinsic R) :
    onIndices R = Eq := by
  obtain ⟨hr,ht,ha,hc⟩ := h
  have mem (a) : reflection a ∈ refls := (reflection_range _).mpr ⟨a,rfl⟩
  funext a b
  apply propext
  apply invariant_discrete (onIndices R)
  · exact fun a => hr _ (mem a)
  · exact fun a b d => ht _ (mem a) _ (mem b) _ (mem d)
  · exact fun a b hab hba => reflection_injective (ha _ (mem a) _ (mem b) hab hba)
  · intro a b hab
    simpa only [onIndices,←conjugation_preserves.2.2.2] using hc _ (mem a) _ (mem b) hab

theorem intrinsic_antichain (R : W → W → Prop) (h : Intrinsic R) {u v : W}
    (hu : u∈refls) (hv : v∈refls) : R u v ↔ u=v := by
  obtain ⟨a,rfl⟩ := (reflection_range u).mp hu
  obtain ⟨b,rfl⟩ := (reflection_range v).mp hv
  change onIndices R a b ↔ _
  rw [intrinsic_on_indices R h]
  exact reflection_injective.eq_iff.symm

/-- There is an order after choosing which two transpositions represent the simple roots. -/
def labeled (u v : W) : Prop := ∃ i j, reflection i=u ∧ reflection j=v ∧ rootLE i j
instance : DecidableRel labeled := fun u v =>
  inferInstanceAs (Decidable (∃ i j, reflection i=u ∧ reflection j=v ∧ rootLE i j))

theorem labeled_realization : ∀ i j : Index, onIndices labeled i j ↔ rootLE i j := by decide

noncomputable def idealCount (R : Index → Index → Prop) : ℕ := by
  classical
  exact (ideals R).card

theorem idealCount_eq (R : Index → Index → Prop) [DecidableRel R] :
    idealCount R = (ideals R).card := by
  unfold idealCount
  congr 1
  ext s
  simp [ideals]

/-- Every intrinsic reflection order on the A₂ interval has eight ideals. The positive
roots have five, and choosing a simple system singles out an order realizing them. -/
theorem answer :
    (∀ w : W, below 1 w ∧ below w coxeter ↔ w=1 ∨ w∈refls ∨ w=coxeter) ∧
    (∀ R : W → W → Prop, Intrinsic R → idealCount (onIndices R) = 8) ∧
    idealCount rootLE = 5 ∧
    (∀ i j, onIndices labeled i j ↔ rootLE i j) ∧ ¬ Intrinsic labeled := by
  have size (R : W → W → Prop) (h : Intrinsic R) : idealCount (onIndices R)=8 := by
    rw [intrinsic_on_indices R h]
    exact (idealCount_eq Eq).trans ideal_counts.2
  refine ⟨absolute_interval,size,(idealCount_eq rootLE).trans ideal_counts.1,labeled_realization,?_⟩
  intro h
  have ha := intrinsic_on_indices labeled h
  have hx : onIndices labeled 0 2 := by decide
  rw [ha] at hx
  exact (by decide : (0:Index)≠2) hx

end MO236501
