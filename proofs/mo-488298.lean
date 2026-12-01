import OMAStatements.S_mo_488298

namespace RationalComb

open Set Filter Topology

private def base : Set (ℝ × ℝ) := Ici (-1) ×ˢ {0}
private def rationalColumns : Set (ℝ × ℝ) :=
  (Ici 0 ∩ range (fun q : ℚ => (q : ℝ))) ×ˢ univ
private def core : Set (ℝ × ℝ) := base ∪ rationalColumns
private noncomputable def tip : ℝ × ℝ := (Real.sqrt 2, 1)
private noncomputable def comb : Set (ℝ × ℝ) := core ∪ {tip}

private theorem endpoint_mem_base : ((-1,0) : ℝ × ℝ) ∈ base := by simp [base]

private theorem core_connected : IsConnected core := by
  have hb : IsPathConnected base :=
    ((convex_Ici (-1 : ℝ)).prod (convex_singleton (0 : ℝ))).isPathConnected
      ⟨(-1, 0), endpoint_mem_base⟩
  refine IsPathConnected.isConnected ⟨(-1,0), Or.inl endpoint_mem_base, ?_⟩
  rintro ⟨x,y⟩ (hbase | hcolumn)
  · exact (hb.joinedIn (-1,0) endpoint_mem_base (x,y) hbase).mono subset_union_left
  · have hx₀ : (0 : ℝ) ≤ x := hcolumn.1.1
    have hx : (-1 : ℝ) ≤ x := by linarith
    refine ((hb.joinedIn (-1,0) endpoint_mem_base (x,0) ⟨hx,rfl⟩).mono subset_union_left).trans ?_
    have hc : IsPathConnected (({x} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
      ((convex_singleton x).prod convex_univ).isPathConnected ⟨(x,0), rfl, mem_univ _⟩
    apply (hc.joinedIn (x,0) ⟨rfl, mem_univ _⟩ (x,y) ⟨rfl, mem_univ _⟩).mono
    rintro ⟨u,v⟩ ⟨hu, _⟩
    have hux : u = x := hu
    subst u
    exact Or.inr ⟨hcolumn.1, mem_univ _⟩

private theorem tip_mem_closure : tip ∈ closure core := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hs : 0 < Real.sqrt 2 := by positivity
  obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (Real.sqrt 2) (min ε (Real.sqrt 2)) (lt_min hε hs)
  rw [Real.dist_eq] at hr
  have hrabs : |(r : ℝ) - Real.sqrt 2| < min ε (Real.sqrt 2) := by simpa [abs_sub_comm] using hr
  have hpos : 0 ≤ (r : ℝ) := by
    have hh := (abs_lt.mp (hrabs.trans_le (min_le_right _ _))).1
    linarith
  refine ⟨((r : ℝ), 1), Or.inr ⟨⟨hpos, ⟨r, rfl⟩⟩, mem_univ _⟩, ?_⟩
  rw [tip, Prod.dist_eq, Real.dist_eq]
  rw [dist_self, max_lt_iff]
  exact ⟨by rw [abs_sub_comm]; exact hrabs.trans_le (min_le_left _ _), hε⟩

private theorem comb_connected : IsConnected comb := by
  apply core_connected.subset_closure subset_union_left
  rintro p (hp | hp)
  · exact subset_closure hp
  · rw [show p = tip from hp]
    exact tip_mem_closure

abbrev Space := comb

private def point : Space := ⟨(-1, 0), Or.inl (Or.inl endpoint_mem_base)⟩
private noncomputable def tipPoint : Space := ⟨tip, Or.inr rfl⟩

private theorem x_ge_neg_one (p : Space) : -1 ≤ p.val.1 := by
  rcases p.property with (hb | hc) | ht
  · exact hb.1
  · have hx : (0 : ℝ) ≤ p.val.1 := hc.1.1
    linarith
  · rw [show p.val = tip from ht]
    exact (by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)

private theorem below_zero (p : Space) (hx : p.val.1 < 0) : p.val.2 = 0 := by
  rcases p.property with (hb | hc) | ht
  · exact hb.2
  · exact False.elim ((not_lt_of_ge hc.1.1) hx)
  · rw [show p.val = tip from ht] at hx
    exact False.elim ((not_lt_of_ge (Real.sqrt_nonneg _)) hx)

private theorem tip_only (p : Space) (hx : p.val.1 = Real.sqrt 2) (hy : p.val.2 ≠ 0) :
    p = tipPoint := by
  rcases p.property with (hb | hc) | ht
  · exact False.elim (hy hb.2)
  · obtain ⟨q,hq⟩ := hc.1.2
    exact False.elim (irrational_sqrt_two.ne_rat q (hx.symm.trans hq.symm))
  · exact Subtype.ext ht


private theorem real_curve_stays_at_tip {γ : ℝ → Space} (hγ : Continuous γ)
    {t₀ : ℝ} (ht₀ : γ t₀ = tipPoint) : ∀ t, γ t = tipPoint := by
  let times : Set ℝ := γ ⁻¹' {tipPoint}
  let x : ℝ → ℝ := fun t => (γ t).val.1
  let y : ℝ → ℝ := fun t => (γ t).val.2
  have hx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp hγ)
  have hy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp hγ)
  have hclosed : IsClosed times := isClosed_singleton.preimage hγ
  have hopen : IsOpen times := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    change γ t = tipPoint at ht
    let U : Set ℝ := {s | 0 < y s}
    have hU : IsOpen U := isOpen_lt continuous_const hy
    have htU : t ∈ U := by
      change 0 < (γ t).val.2
      rw [ht]
      norm_num [tipPoint, tip]
    obtain ⟨V, hVU, hV, htV, hconn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace ℝ) t U (hU.mem_nhds htU)
    let C : Set ℝ := range (fun q : ℚ => (q : ℝ)) ∪ {Real.sqrt 2}
    have hC : C.Countable := (countable_range _).union (countable_singleton _)
    have hVC : x '' V ⊆ C := by
      rintro _ ⟨s, hs, rfl⟩
      have hys : 0 < (γ s).val.2 := hVU hs
      rcases (γ s).property with (hb | hc) | he
      · exact False.elim ((ne_of_gt hys) hb.2)
      · exact Or.inl hc.1.2
      · exact Or.inr (congrArg Prod.fst he)
    have hsub : (x '' V).Subsingleton :=
      hC.isTotallyDisconnected _ hVC (hconn.isPreconnected.image _ hx.continuousOn)
    refine mem_of_superset (hV.mem_nhds htV) ?_
    intro s hs
    have he : x s = x t := hsub (mem_image_of_mem _ hs) (mem_image_of_mem _ htV)
    have hxt : x t = Real.sqrt 2 := by change (γ t).val.1 = _; rw [ht]; rfl
    have hys : 0 < (γ s).val.2 := hVU hs
    exact tip_only (γ s) (he.trans hxt) hys.ne'
  have hall : times = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, ht₀⟩
  intro t
  exact show t ∈ times from hall ▸ mem_univ t


private theorem path_stays_at_tip {γ : unitInterval → Space} (hγ : Continuous γ)
    {t₀ : unitInterval} (ht₀ : γ t₀ = tipPoint) : ∀ t, γ t = tipPoint := by
  let proj : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hproj : Continuous proj := continuous_projIcc
  have hfix (t : unitInterval) : proj t.val = t := projIcc_val zero_le_one t
  have htip : (γ ∘ proj) t₀.val = tipPoint := by simpa only [Function.comp_apply, hfix] using ht₀
  intro t
  simpa only [Function.comp_apply, hfix] using real_curve_stays_at_tip (hγ.comp hproj) htip t.val

private theorem modified_point_mem (p : Space) (x' : ℝ)
    (hfix : 0 ≤ p.val.1 → x' = p.val.1) (hmin : -1 ≤ x') :
    (x', p.val.2) ∈ comb := by
  by_cases hp : 0 ≤ p.val.1
  · rw [hfix hp]
    exact p.property
  · exact Or.inl (Or.inl ⟨hmin, below_zero p (lt_of_not_ge hp)⟩)

private noncomputable def retractX (x t : ℝ) : ℝ :=
  x - min (max 0 (-x)) (min (x+1) (t/2))
private noncomputable def retractT (x t : ℝ) : ℝ := max 0 (t - 2*(x+1))

private theorem retractX_ge {x t : ℝ} : -1 ≤ retractX x t := by
  have h : min (max 0 (-x)) (min (x+1) (t/2)) ≤ x+1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  unfold retractX
  linarith

private theorem retractX_eq_of_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : retractX x t = x := by
  rw [retractX, max_eq_left (by linarith : -x ≤ 0), min_eq_left
    (le_min (by linarith) (by linarith))]
  ring

private theorem retractT_mem (p : Space) (t : unitInterval) :
    retractT p.val.1 t.val ∈ unitInterval := by
  have hx := x_ge_neg_one p
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [t.property.2])⟩

private noncomputable def retractMap (z : Space × unitInterval) : Space × unitInterval :=
  (⟨(retractX z.1.val.1 z.2.val, z.1.val.2),
      modified_point_mem z.1 _ (fun h => retractX_eq_of_nonneg h z.2.property.1) retractX_ge⟩,
    ⟨retractT z.1.val.1 z.2.val, retractT_mem z.1 z.2⟩)

private noncomputable def retraction : C(Space × unitInterval, Space × unitInterval) :=
  ⟨retractMap, by unfold retractMap retractX retractT; fun_prop⟩

private theorem retraction_bottom (p : Space) : retraction (p, 0) = (p, 0) := by
  have hx := x_ge_neg_one p
  apply Prod.ext
  · apply Subtype.ext
    change (retractX p.val.1 0, p.val.2) = p.val
    rw [retractX, zero_div, min_eq_right (by linarith : 0 ≤ p.val.1 + 1),
      min_eq_right (le_max_left _ _), sub_zero]
  · apply Subtype.ext
    change retractT p.val.1 0 = 0
    exact max_eq_left (by linarith)

private theorem retraction_point (t : unitInterval) : retraction (point, t) = (point, t) := by
  apply Prod.ext
  · apply Subtype.ext
    change (retractX (-1) t.val, (0 : ℝ)) = (-1, 0)
    have ht : 0 ≤ t.val := t.property.1
    simp [retractX, min_eq_left (show 0 ≤ t.val / 2 by linarith)]
  · apply Subtype.ext
    change retractT (-1) t.val = t.val
    have ht : 0 ≤ t.val := t.property.1
    simpa [retractT] using max_eq_right ht

private theorem retraction_landing (z : Space × unitInterval) :
    (retraction z).2 = 0 ∨ (retraction z).1 = point := by
  by_cases he : (retraction z).2 = 0
  · exact Or.inl he
  · right
    have hn : retractT z.1.val.1 z.2.val ≠ 0 := fun hh => he (Subtype.ext hh)
    have hpos : 0 < retractT z.1.val.1 z.2.val := lt_of_le_of_ne (le_max_left _ _) hn.symm
    have hδ : z.1.val.1 + 1 < z.2.val / 2 := by
      rw [retractT, lt_max_iff] at hpos
      rcases hpos with h | h
      · exact (lt_irrefl _ h).elim
      · linarith
    have ht : z.2.val ≤ 1 := z.2.property.2
    have hx : z.1.val.1 < 0 := by linarith
    have hcap : z.1.val.1 + 1 ≤ max 0 (-z.1.val.1) :=
      (show z.1.val.1 + 1 ≤ -z.1.val.1 by linarith).trans (le_max_right _ _)
    have hleft : retractX z.1.val.1 z.2.val = -1 := by
      rw [retractX, min_eq_left hδ.le, min_eq_right hcap]
      ring
    exact Subtype.ext (Prod.ext hleft (below_zero z.1 hx))


private def destination : Set Space := {p | 0 ≤ p.val.1} ∪ {point}

private noncomputable def deformX (x t : ℝ) : ℝ := x + t * max 0 (-x)

private theorem deformX_ge (p : Space) (t : unitInterval) :
    -1 ≤ deformX p.val.1 t.val :=
  (x_ge_neg_one p).trans (le_add_of_nonneg_right (mul_nonneg t.property.1 (le_max_left _ _)))

private theorem deformX_of_nonneg {x t : ℝ} (hx : 0 ≤ x) : deformX x t = x := by
  rw [deformX, max_eq_left (neg_nonpos.mpr hx), mul_zero, add_zero]

private noncomputable def deformMap (z : Space × unitInterval) : Space :=
  ⟨(deformX z.1.val.1 z.2.val, z.1.val.2),
    modified_point_mem z.1 _ (fun h => deformX_of_nonneg h) (deformX_ge z.1 z.2)⟩

private noncomputable def deformation : C(Space × unitInterval, Space) :=
  ⟨deformMap, by unfold deformMap deformX; fun_prop⟩

private theorem deform_bottom (p : Space) : deformation (p, 0) = p := by
  apply Subtype.ext
  change (deformX p.val.1 0, p.val.2) = p.val
  simp [deformX]

private theorem deform_landing (p : Space) : deformation (p, 1) ∈ destination := by
  left
  change 0 ≤ deformX p.val.1 1
  unfold deformX
  linarith [le_max_right 0 (-p.val.1)]

private theorem no_pointed_deformation
    (K : C(Space × unitInterval, Space))
    (h₀ : ∀ x : Space, K (x, 0) = x)
    (h₁ : ∀ x : Space, K (x, 1) ∈ destination)
    (ha : ∀ t : unitInterval, K (point, t) = point) :
    False := by
  let f : Space → ℝ := fun p => (K (p, 1)).val.1
  have hf : Continuous f := continuous_fst.comp <| continuous_subtype_val.comp <|
    K.continuous.comp (continuous_id.prodMk continuous_const)
  let _ : ConnectedSpace Space := isConnected_iff_connectedSpace.mp comb_connected
  have hR : IsPreconnected (range f) := isPreconnected_range hf
  have hfa : f point = -1 := by
    change (K (point, 1)).val.1 = _
    rw [ha]
    rfl
  have allPoint (p : Space) : K (p, 1) = point := by
    rcases h₁ p with hnonneg | hpt
    · have hfp : 0 ≤ f p := hnonneg
      have hmem : (-1/2 : ℝ) ∈ range f := hR.ordConnected.out
        (mem_range_self point) (mem_range_self p) (by constructor <;> linarith)
      obtain ⟨q, hq⟩ := hmem
      rcases h₁ q with hnon | he
      · have hz : 0 ≤ f q := hnon
        linarith
      · have hz : f q = -1 := congrArg (fun (r : Space) => r.val.1) he
        linarith
    · exact hpt
  have hp : K (tipPoint, 1) = tipPoint :=
    path_stays_at_tip (K.continuous.comp (continuous_const.prodMk continuous_id)) (h₀ tipPoint) 1
  have hne : (tipPoint : Space) ≠ point := by
    intro he
    have hh := congrArg (fun (r : Space) => r.val.2) he
    norm_num [tipPoint, tip, point] at hh
  exact hne (hp.symm.trans (allPoint tipPoint))


private def continuousMapOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X,Y) := ⟨e, e.continuous⟩

universe u

theorem counterexample :
    ¬ (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (A : Set X) (a : X),
      a ∈ A → IsClosed ({a} : Set X) →
      (∃ r : C(X × unitInterval, X × unitInterval),
        (∀ x : X, r (x, 0) = (x, 0)) ∧
        (∀ t : unitInterval, r (a, t) = (a, t)) ∧
        (∀ z : X × unitInterval, (r z).2 = 0 ∨ (r z).1 = a)) →
      (∃ H : C(X × unitInterval, X),
        (∀ x : X, H (x, 0) = x) ∧ (∀ x : X, H (x, 1) ∈ A)) →
      ∃ K : C(X × unitInterval, X),
        (∀ x : X, K (x, 0) = x) ∧ (∀ x : X, K (x, 1) ∈ A) ∧
        (∀ t : unitInterval, K (a, t) = a)) := by
  intro h
  let e : ULift.{u} Space ≃ₜ Space := Homeomorph.ulift
  let ep := e.prodCongr (Homeomorph.refl unitInterval)
  let a := e.symm point
  let A := e ⁻¹' destination
  let R := (continuousMapOfHomeomorph ep.symm).comp (retraction.comp (continuousMapOfHomeomorph ep))
  let H := (continuousMapOfHomeomorph e.symm).comp (deformation.comp (continuousMapOfHomeomorph ep))
  have hmem : a ∈ A := Or.inr (e.apply_symm_apply point)
  have hR₀ (x : ULift.{u} Space) : R (x, 0) = (x, 0) := by
    change ep.symm (retraction (e x, 0)) = (x, 0)
    rw [retraction_bottom]
    exact ep.symm_apply_apply (x, 0)
  have hRa (t : unitInterval) : R (a, t) = (a, t) := by
    change ep.symm (retraction (e (e.symm point), t)) = (a, t)
    rw [Homeomorph.apply_symm_apply, retraction_point]
    rfl
  have hR₁ (z : ULift.{u} Space × unitInterval) : (R z).2 = 0 ∨ (R z).1 = a := by
    rcases retraction_landing (ep z) with hr | hr
    · exact Or.inl hr
    · exact Or.inr (congrArg e.symm hr)
  have hH₀ (x : ULift.{u} Space) : H (x, 0) = x := by
    change e.symm (deformation (e x, 0)) = x
    rw [deform_bottom, Homeomorph.symm_apply_apply]
  have hH₁ (x : ULift.{u} Space) : H (x, 1) ∈ A := by
    change e (e.symm (deformation (e x, 1))) ∈ destination
    rw [Homeomorph.apply_symm_apply]
    exact deform_landing (e x)
  obtain ⟨K, hK₀, hK₁, hKa⟩ := h (ULift.{u} Space) A a hmem isClosed_singleton
    ⟨R, hR₀, hRa, hR₁⟩ ⟨H, hH₀, hH₁⟩
  let Kl := (continuousMapOfHomeomorph e).comp (K.comp (continuousMapOfHomeomorph ep.symm))
  refine no_pointed_deformation Kl ?_ ?_ ?_
  · intro x
    change e (K (e.symm x, 0)) = x
    rw [hK₀, Homeomorph.apply_symm_apply]
  · intro x
    exact hK₁ (e.symm x)
  · intro t
    change e (K (a, t)) = point
    rw [hKa, Homeomorph.apply_symm_apply]

end RationalComb

theorem OMA.solution : type_of% @OMA.S_mo_488298.main :=
  RationalComb.counterexample
