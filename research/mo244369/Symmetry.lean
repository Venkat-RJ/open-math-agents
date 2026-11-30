import Mathlib

open Finset

namespace CodeSymmetry

variable {ι F : Type*} [DecidableEq ι] [Field F]

/-- A word with opposite entries on two selected coordinates. -/
noncomputable def difference (i j : ι) : ι → F :=
  Pi.single i 1 - Pi.single j 1

/-- A swap padded by a second disjoint swap acts as an even permutation. -/
theorem difference_from_double_swap (C : Submodule F (ι → F)) (w : ι → F)
    (a b u v : ι) (hw : w ∈ C) (hne : w a ≠ w b) (huv : w u = w v)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v)
    (hs : (fun i => w (Equiv.swap a b (Equiv.swap u v i))) ∈ C) :
    difference a b ∈ C := by
  classical
  have hab : a ≠ b := fun h => hne (congrArg w h)
  let t := w a - w b
  have ht : t ≠ 0 := sub_ne_zero.mpr hne
  have hv : w - (fun i => w (Equiv.swap a b (Equiv.swap u v i))) = t • difference a b := by
    funext i
    by_cases ha : i=a
    · subst i
      simp [difference, t, Equiv.swap_apply_def, hab, hau, hav]
    by_cases hb : i=b
    · subst i
      simp [difference, t, Equiv.swap_apply_def, hab.symm, hbu, hbv]
    by_cases hu : i=u
    · subst i
      simp [difference, t, Equiv.swap_apply_def, ha, hb, hav.symm, hbv.symm, huv]
    by_cases hv : i=v
    · subst i
      simp [difference, t, Equiv.swap_apply_def, ha, hb, hu, hau.symm, hbu.symm, huv]
    simp [difference, t, Equiv.swap_apply_def, ha, hb, hu, hv]
  have hd := C.sub_mem hw hs
  rw [hv] at hd
  have h := C.smul_mem t⁻¹ hd
  simpa [smul_smul, ht] using h

/-- Coordinate differences from a fixed base coordinate are linearly independent. -/
theorem independent_differences (base : ι) (J : Finset ι) (hbase : base ∉ J) :
    LinearIndependent F (fun j : J => (difference j.val base : ι → F)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have w := congrFun hc i.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at w
  have ne : i.val ≠ base := fun h => hbase (h ▸ i.property)
  simpa [difference, Pi.single_apply, ne] using w

variable [Fintype ι]

theorem rank_lower (C : Submodule F (ι → F)) (base : ι) (J : Finset ι) (hbase : base ∉ J)
    (h : ∀ j ∈ J, difference j base ∈ C) : J.card ≤ Module.finrank F C := by
  let v : J → C := fun j => ⟨difference j.val base, h _ j.property⟩
  have hi : LinearIndependent F v := LinearIndependent.of_comp C.subtype
    (independent_differences base J hbase)
  simpa using hi.fintype_card_le_finrank

theorem rank_upper (C : Submodule F (ι → F)) (base : ι) (J : Finset ι) (hbase : base ∉ J)
    (h : ∀ w ∈ C, ∀ i ∉ J, w i = w base) : Module.finrank F C ≤ J.card+1 := by
  classical
  let T := insert base J
  let restrict : C →ₗ[F] (T → F) :=
    { toFun := fun w i => w.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective restrict := by
    intro v w heq
    have he : ∀ i ∈ T, v.val i = w.val i := fun i hi => congrFun heq ⟨i,hi⟩
    apply Subtype.ext
    funext i
    by_cases hJ : i ∈ J
    · exact he i (Finset.mem_insert_of_mem hJ)
    · rw [h _ v.property i hJ, h _ w.property i hJ]
      exact he base (Finset.mem_insert_self _ _)
  have result := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Fintype.card_coe] at result
  simpa only [T, Finset.card_insert_of_notMem hbase] using result

/-- The code is invariant under every even permutation fixing the complement of B. -/
def alternatingSupport (C : Submodule F (ι → F)) (B : Finset ι) : Prop :=
  ∀ σ ∈ alternatingGroup ι, (∀ i ∉ B, σ i = i) → ∀ w ∈ C, w ∘ σ ∈ C

theorem padded_mem (C : Submodule F (ι → F)) (B : Finset ι) (h : alternatingSupport C B)
    {a b u v : ι} (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    (hab : a ≠ b) (huv : u ≠ v) (w : ι → F) (hw : w ∈ C) :
    w ∘ (Equiv.swap a b * Equiv.swap u v) ∈ C := by
  apply h _ _ _ _ hw
  · simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap huv]
  · intro i hi
    have ne (x : ι) (hx : x ∈ B) : i ≠ x := fun e => hi (e ▸ hx)
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne a ha) (ne b hb),
      Equiv.swap_apply_of_ne_of_ne (ne u hu) (ne v hv)]

omit [Fintype ι] in
theorem move_difference (σ : Equiv.Perm ι) (i j : ι) :
    (difference i j : ι → F) ∘ σ = difference (σ.symm i) (σ.symm j) := by
  classical
  funext x
  simp [difference, Pi.single_apply, Equiv.eq_symm_apply]

/-- The restriction to a sufficiently large alternating support is either constant on every
word, or the code contains a full collection of independent coordinate differences there. -/
theorem support_dichotomy [Fintype F] (C : Submodule F (ι → F)) (B : Finset ι)
    (h : alternatingSupport C B) (hsize : 5 ≤ B.card) (hq : Fintype.card F + 2 < B.card) :
    Module.finrank F C ≤ (Fintype.card ι - B.card) + 1 ∨ B.card - 1 ≤ Module.finrank F C := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  by_cases hconst : ∀ w ∈ C, ∀ i ∈ B, w i = w b
  · left
    rw [← Finset.card_compl]
    exact rank_upper C b Bᶜ (by simpa using hb) (by simpa using hconst)
  · right
    push Not at hconst
    obtain ⟨w,hw,a,ha,habw⟩ := hconst
    have hab : a ≠ b := fun eq => habw (congrArg w eq)
    let T := (B.erase a).erase b
    have hba : b ∈ B.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
    have ht : T.card = B.card - 2 := by
      simp only [T, Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨u,hu,v,hv,huv,hval⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := T) (t := (Finset.univ : Finset F)) (f := w)
      (by rw [Finset.card_univ,ht]; omega) (by simp)
    simp only [T, Finset.mem_erase] at hu hv
    have hd : difference a b ∈ C := difference_from_double_swap C w a b u v hw habw hval
      hu.2.1.symm hv.2.1.symm hu.1.symm hv.1.symm
      (padded_mem C B h ha hb hu.2.2 hv.2.2 hab huv w hw)
    rw [← Finset.card_erase_of_mem hb]
    apply rank_lower C b (B.erase b) (Finset.notMem_erase _ _)
    intro j hj
    obtain ⟨hjb,hjB⟩ := Finset.mem_erase.mp hj
    by_cases hja : j=a
    · simpa [hja] using hd
    have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hjb,Finset.mem_erase.mpr ⟨hja,hjB⟩⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp
      (show 1 < (T.erase j).card by rw [Finset.card_erase_of_mem hjT,ht]; omega)
    simp only [T, Finset.mem_erase] at hx hy
    let σ : Equiv.Perm ι := Equiv.swap a j * Equiv.swap x y
    have hp := padded_mem C B h ha hjB hx.2.2.2 hy.2.2.2 (Ne.symm hja) hxy _ hd
    have hm := move_difference (F := F) σ a b
    have haσ : σ j = a := by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.1.symm hy.1.symm]
    have hbσ : σ b = b := by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1.symm hy.2.1.symm,
        Equiv.swap_apply_of_ne_of_ne hab.symm hjb.symm]
    change (difference a b : ι → F) ∘ σ ∈ C at hp
    rw [hm, ← haσ, Equiv.symm_apply_apply] at hp
    simpa [show σ.symm b = b from σ.symm_apply_eq.mpr hbσ.symm] using hp

#print axioms difference_from_double_swap
#print axioms independent_differences
#print axioms rank_lower
#print axioms rank_upper
#print axioms support_dichotomy

end CodeSymmetry
