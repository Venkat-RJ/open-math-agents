import OMAStatements.S_mo_261530

/-!
# Triangular and quadrilateral Farey chambers

Use a minimal set of oriented half-planes to describe a chamber. Two indispensable
normals in the same quadrant would produce a Farey line by subtraction. The new line
would cross the chamber, since the affine difference takes opposite signs on their
open edges. The four possible quadrant labels therefore bound the number of walls.
An incidence count bounds the number of extreme points by the number of walls, and
compact convexity with nonempty interior gives at least three extreme points.

The geometric result is classical. See Joëlle Vittone and Jean-Marc Chassery,
`(n, m)-Cubes and Farey Nets for Naive Planes Understanding`, 1999,
<https://doi.org/10.1007/3-540-49126-0_7>, and Saab Abou-Jaoudé,
`Forme des connexes de Farey et construction du complexe de Farey`, 2013,
<https://www.numdam.org/item/DIA_2013__69-70__4_0/>.
-/

open Set
open scoped BigOperators

namespace FareyChamber

abbrev Point := ℝ × ℝ

structure Wall where
  u : ℤ
  v : ℤ
  w : ℤ
  deriving DecidableEq

def Wall.value (i : Wall) (p : Point) : ℝ :=
  (i.u : ℝ) * p.1 + (i.v : ℝ) * p.2 + (i.w : ℝ)

def Wall.neg (i : Wall) : Wall := ⟨-i.u, -i.v, -i.w⟩
def Wall.sub (i j : Wall) : Wall := ⟨i.u-j.u, i.v-j.v, i.w-j.w⟩

theorem Wall.continuous (i : Wall) : Continuous i.value := by
  unfold Wall.value
  fun_prop

@[simp] theorem Wall.value_neg (i : Wall) (p : Point) : i.neg.value p = -i.value p := by
  simp [Wall.neg, Wall.value]
  ring

@[simp] theorem Wall.value_sub (i j : Wall) (p : Point) :
    (i.sub j).value p = i.value p - j.value p := by
  simp [Wall.sub, Wall.value]
  ring

@[simp] theorem Wall.value_blend (i : Wall) (x y : Point) (t : ℝ) :
    i.value ((1-t) • x + t • y) = (1-t) * i.value x + t * i.value y := by
  simp [Wall.value, smul_eq_mul]
  ring

def openSquare : Set Point := Ioo 0 1 ×ˢ Ioo 0 1
def closedSquare : Set Point := Icc 0 1 ×ˢ Icc 0 1

theorem border_eq : OMA.S_mo_261530.border = closedSquare \ openSquare := by
  rw [OMA.S_mo_261530.border, (isClosed_Icc.prod isClosed_Icc).frontier_eq,
    interior_prod_eq, interior_Icc]
  rfl

private noncomputable def gauge (p : Point) : ℝ := max |p.1 - 1/2| |p.2 - 1/2|

private theorem gauge_cont : Continuous gauge := by
  unfold gauge
  fun_prop

private theorem open_lt_gauge (p : Point) (hp : p ∈ openSquare) : gauge p < 1/2 := by
  obtain ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ := hp
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)

private theorem gauge_border (p : Point) (h : gauge p = 1/2) :
    p ∈ OMA.S_mo_261530.border := by
  rw [border_eq]
  have hx := abs_le.mp ((le_max_left |p.1-1/2| |p.2-1/2|).trans_eq h)
  have hy := abs_le.mp ((le_max_right |p.1-1/2| |p.2-1/2|).trans_eq h)
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  intro hp
  exact (open_lt_gauge p hp).ne h

private theorem gauge_ray_border (q d : Point) (hq : q ∈ openSquare) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ q + t • d ∈ OMA.S_mo_261530.border := by
  have hq' : gauge q < 1/2 := open_lt_gauge q hq
  obtain ⟨T, hT, hTG⟩ : ∃ T : ℝ, 0 < T ∧ 1/2 ≤ gauge (q + T • d) := by
    have step (a b : ℝ) (ha : |a-1/2| < 1/2) (hb : b ≠ 0) :
        0 < 2/|b| ∧ 1/2 ≤ |a + (2/|b|)*b - 1/2| := by
      have hb' := abs_pos.mpr hb
      have ht : 0 < 2/|b| := div_pos (by norm_num) hb'
      refine ⟨ht, ?_⟩
      have habs : |(2/|b|)*b| = 2 := by
        rw [abs_mul, abs_of_pos ht]
        field_simp
      have htri : |(2/|b|)*b| ≤ |a + (2/|b|)*b - 1/2| + |a-1/2| := by
        nth_rw 1 [show (2/|b|)*b = (a + (2/|b|)*b - 1/2) - (a-1/2) by ring]
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (a + (2/|b|)*b - 1/2) (-(a-1/2)))
      linarith
    by_cases hx : d.1 = 0
    · have hy : d.2 ≠ 0 := fun hy ↦ hd (Prod.ext hx hy)
      have hqa : |q.2-1/2| < 1/2 := (le_max_right |q.1-1/2| |q.2-1/2|).trans_lt hq'
      obtain ⟨ht, ha⟩ := step q.2 d.2 hqa hy
      exact ⟨_, ht, ha.trans (le_max_right _ _)⟩
    · have hqa : |q.1-1/2| < 1/2 := (le_max_left |q.1-1/2| |q.2-1/2|).trans_lt hq'
      obtain ⟨ht, ha⟩ := step q.1 d.1 hqa hx
      exact ⟨_, ht, ha.trans (le_max_left _ _)⟩
  have hc : Continuous (fun t : ℝ ↦ gauge (q + t • d)) := gauge_cont.comp (by fun_prop)
  have hmem : (1/2 : ℝ) ∈ Icc (gauge (q + (0 : ℝ) • d)) (gauge (q + T • d)) := by
    exact ⟨by simpa using hq'.le, hTG⟩
  obtain ⟨t, ht, hg⟩ := intermediate_value_Icc hT.le hc.continuousOn hmem
  have ht' : 0 < t := ht.1.lt_of_ne' (by
    rintro rfl
    have h0 : gauge q = 1/2 := by simpa using hg
    exact hq'.ne h0)
  exact ⟨t, ht', gauge_border _ hg⟩

/-- Every integral line through a point in the open square meets its border in two points. -/
theorem fareyLine_of_interior (m n : ℕ) (i : Wall) (hi : i.u ≠ 0 ∨ i.v ≠ 0)
    (hu : |i.u| ≤ (m : ℤ)) (hv : |i.v| ≤ (n : ℤ))
    {q : Point} (hq : q ∈ openSquare) (hz : i.value q = 0) :
    OMA.S_mo_261530.IsFareyLine m n {x : Point | i.value x = 0} := by
  let d : Point := (-(i.v : ℝ), (i.u : ℝ))
  have hd : d ≠ 0 := by
    intro hz'
    rcases hi with hu' | hv'
    · have h := congrArg Prod.snd hz'
      change (i.u : ℝ) = 0 at h
      exact hu' (by exact_mod_cast h)
    · obtain h := congrArg Prod.fst hz'
      change -(i.v : ℝ) = 0 at h
      exact hv' (by exact_mod_cast neg_eq_zero.mp h)
  obtain ⟨a, ha, haB⟩ := gauge_ray_border q d hq hd
  obtain ⟨b, hb, hbB⟩ := gauge_ray_border q (-d) hq (neg_ne_zero.mpr hd)
  have hzero (t : ℝ) : i.value (q + t • d) = 0 := by
    convert hz using 1
    simp [Wall.value, d, smul_eq_mul]
    ring
  have hza := hzero a
  have hzb : i.value (q + b • (-d)) = 0 := by simpa [smul_neg, neg_smul] using hzero (-b)
  have hne : q + a • d ≠ q + b • (-d) := by
    intro h
    have h' : (a+b) • d = 0 := by
      rw [add_smul, add_eq_zero_iff_eq_neg]
      simpa [smul_neg] using add_left_cancel h
    exact (smul_eq_zero.mp h').elim (ne_of_gt (add_pos ha hb)) hd
  refine ⟨i.u, i.v, i.w, hi, hu, hv, rfl, ?_⟩
  exact (Set.encard_pair hne).symm.le.trans <| Set.encard_le_encard (by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨hza, haB⟩
    · exact ⟨hzb, hbB⟩)


def Bounds (m n : ℕ) (i : Wall) : Prop :=
  (i.u ≠ 0 ∨ i.v ≠ 0) ∧ |i.u| ≤ (m : ℤ) ∧ |i.v| ≤ (n : ℤ)

private theorem Bounds.neg {m n : ℕ} {i : Wall} (h : Bounds m n i) : Bounds m n i.neg := by
  simpa [Bounds, Wall.neg] using h

def axes : Finset Wall := {⟨-1,0,0⟩, ⟨1,0,-1⟩, ⟨0,-1,0⟩, ⟨0,1,-1⟩}

noncomputable def walls (m n : ℕ) (p : Point) : Finset Wall := by
  classical
  exact axes ∪ (((Finset.Icc (-(m : ℤ)) m).product
    ((Finset.Icc (-(n : ℤ)) n).product (Finset.Icc (-(m : ℤ)-n) (m+n)))).map
    ⟨fun x ↦ ⟨x.1,x.2.1,x.2.2⟩, by
      intro a b h
      exact Prod.ext (congrArg Wall.u h) (Prod.ext (congrArg Wall.v h) (congrArg Wall.w h))⟩).filter
      (fun i ↦ (i.u ≠ 0 ∨ i.v ≠ 0) ∧ i.value p < 0)

theorem mem_walls {m n : ℕ} {p : Point} {i : Wall} : i ∈ walls m n p ↔
    i ∈ axes ∨ Bounds m n i ∧ |i.w| ≤ (m : ℤ)+n ∧ i.value p < 0 := by
  classical
  simp only [walls, Finset.mem_union, Finset.mem_filter]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨hmem, hne, hval⟩
    obtain ⟨⟨u,v,w⟩, ht, hi⟩ := Finset.mem_map.mp hmem
    change Wall.mk u v w = i at hi
    subst i
    have ht' := Finset.mem_product.mp ht
    have ht'' := Finset.mem_product.mp ht'.2
    have hu := Finset.mem_Icc.mp ht'.1
    have hv := Finset.mem_Icc.mp ht''.1
    have hw := Finset.mem_Icc.mp ht''.2
    exact ⟨⟨hne,abs_le.mpr hu,abs_le.mpr hv⟩,
      abs_le.mpr ⟨by linarith [hw.1], hw.2⟩,hval⟩
  · rintro ⟨⟨hne,hu,hv⟩,hw,hval⟩
    refine ⟨Finset.mem_map.mpr ⟨(i.u,i.v,i.w), ?_, rfl⟩,hne,hval⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hu), ?_⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hv), ?_⟩
    exact Finset.mem_Icc.mpr ⟨by linarith [(abs_le.mp hw).1], (abs_le.mp hw).2⟩

def strictRegion (S : Finset Wall) : Set Point := {q | ∀ i ∈ S, i.value q < 0}
def closedRegion (S : Finset Wall) : Set Point := {q | ∀ i ∈ S, i.value q ≤ 0}

private theorem axes_strict (p : Point) : p ∈ strictRegion axes ↔ p ∈ openSquare := by
  simp [strictRegion, axes, Wall.value, openSquare, Set.mem_prod, mem_Ioo]
  constructor
  · rintro ⟨t1,t2,t3,t4⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨t1,t2⟩,⟨t3,t4⟩⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem closedRegion_axes (p : Point) : p ∈ closedRegion axes ↔ p ∈ closedSquare := by
  simp [closedRegion, axes, Wall.value, closedSquare, mem_Icc]
  constructor
  · rintro ⟨t1,t2,t3,t4⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨t1,t2⟩,⟨t3,t4⟩⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem strictRegion_convex (S : Finset Wall) : Convex ℝ (strictRegion S) := by
  intro x hx y hy a b ha hb hab i hi
  have h := Wall.value_blend i x y b
  rw [show 1-b = a by linarith] at h
  rw [h]
  have hx' := hx i hi
  have hy' := hy i hi
  by_cases hA : a = 0
  · rw [hA, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hy'
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm hA)) hx')
      (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)

theorem closedRegion_convex (S : Finset Wall) : Convex ℝ (closedRegion S) := by
  intro x hx y hy a b ha hb hab i hi
  have h := Wall.value_blend i x y b
  rw [show 1-b = a by linarith] at h
  rw [h]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i hi))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy i hi))

theorem strictRegion_open (S : Finset Wall) : IsOpen (strictRegion S) := by
  convert isOpen_biInter_finset (s := S) (f := fun i ↦ {x : Point | i.value x < 0})
    (fun i _ ↦ isOpen_lt i.continuous continuous_const) using 1
  ext x
  simp [strictRegion]

theorem closedRegion_closed (S : Finset Wall) : IsClosed (closedRegion S) := by
  convert isClosed_biInter (s := (S : Set Wall)) (f := fun i ↦ {x : Point | i.value x ≤ 0})
    (fun i _ ↦ isClosed_le i.continuous continuous_const) using 1
  ext x
  simp [closedRegion]

theorem closure_strict {S : Finset Wall} {p : Point} (hp : p ∈ strictRegion S) :
    closure (strictRegion S) = closedRegion S := by
  refine Subset.antisymm (closure_minimal (fun _ h i hi ↦ (h i hi).le) (closedRegion_closed S)) ?_
  intro x hx
  let f : ℝ → Point := fun t ↦ (1-t) • x + t • p
  have hf : Continuous f := by unfold f; fun_prop
  have hsub : f '' Ioo 0 1 ⊆ strictRegion S := by
    rintro _ ⟨t, ⟨ht,ht'⟩, rfl⟩ i hi
    change i.value ((1-t) • x + t • p) < 0
    rw [Wall.value_blend]
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hx i hi))
      (mul_neg_of_pos_of_neg ht (hp i hi))
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl,zero_le_one⟩
  have hfx : f 0 ∈ closure (strictRegion S) :=
    closure_mono hsub (image_closure_subset_closure_image hf ⟨0,h0,rfl⟩)
  simpa [f] using hfx

open OMA.S_mo_261530 in
theorem faceRegion_avoids {m n : ℕ} {p : Point} (hp : p ∈ faceRegion m n)
    (i : Wall) (hi : Bounds m n i) : i.value p ≠ 0 := by
  intro hz
  exact hp.2 (mem_iUnion₂.mpr ⟨_, fareyLine_of_interior m n i hi.1 hi.2.1 hi.2.2 hp.1 hz, hz⟩)

open OMA.S_mo_261530 in
theorem in_strictRegion_walls {m n : ℕ} {p : Point} (hp : p ∈ faceRegion m n) :
    p ∈ strictRegion (walls m n p) := by
  intro i hi
  rcases mem_walls.mp hi with h | h
  · exact (axes_strict p).mpr hp.1 i h
  · exact h.2.2

private theorem abs_constant_le {m n : ℕ} {q : Point} (hq : q ∈ openSquare)
    {i : Wall} (hi : Bounds m n i) (hz : i.value q = 0) : |i.w| ≤ (m : ℤ) + n := by
  have hu : |(i.u : ℝ)| ≤ m := by exact_mod_cast hi.2.1
  have hv : |(i.v : ℝ)| ≤ n := by exact_mod_cast hi.2.2
  obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩ := hq
  have hx : |q.1| ≤ 1 := (abs_of_pos hx₀).le.trans hx₁.le
  have hy : |q.2| ≤ 1 := (abs_of_pos hy₀).le.trans hy₁.le
  have hw : (i.w : ℝ) = -((i.u : ℝ)*q.1 + (i.v : ℝ)*q.2) := by
    unfold Wall.value at hz
    linarith
  have h : |(i.w : ℝ)| ≤ (m : ℝ) + n := by
    rw [hw, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg (i.u : ℝ)) hx,
      mul_le_of_le_one_right (abs_nonneg (i.v : ℝ)) hy]
  exact_mod_cast h

open OMA.S_mo_261530 in
theorem strictRegion_walls_subset {m n : ℕ} {p : Point} (hp : p ∈ faceRegion m n) :
    strictRegion (walls m n p) ⊆ faceRegion m n := by
  intro q hq
  have hqo : q ∈ openSquare := (axes_strict q).mp (fun i hi ↦ hq i (mem_walls.mpr (Or.inl hi)))
  refine ⟨hqo, ?_⟩
  intro hline
  obtain ⟨L, hL, hqL⟩ := mem_iUnion₂.mp hline
  obtain ⟨u,v,w,hnz,hu,hv,rfl,hB⟩ := hL
  let i : Wall := ⟨u,v,w⟩
  have hi : Bounds m n i := ⟨hnz,hu,hv⟩
  have hz : i.value q = 0 := hqL
  rcases lt_or_gt_of_ne (faceRegion_avoids hp i hi) with hneg | hpos
  · have hin := mem_walls.mpr (Or.inr ⟨hi,abs_constant_le hqo hi hz,hneg⟩)
    exact (hq i hin).ne hz
  · have hz' : i.neg.value q = 0 := by simp [hz]
    have hin := mem_walls.mpr (Or.inr ⟨hi.neg,abs_constant_le hqo hi.neg hz',by simpa using hpos⟩)
    exact (hq i.neg hin).ne hz'

open OMA.S_mo_261530 in
theorem component_eq_strict {m n : ℕ} {p : Point} (hp : p ∈ faceRegion m n) :
    connectedComponentIn (faceRegion m n) p = strictRegion (walls m n p) := by
  refine Subset.antisymm ?_ ((strictRegion_convex _).isPreconnected.subset_connectedComponentIn
    (in_strictRegion_walls hp) (strictRegion_walls_subset hp))
  intro q hq i hi
  rcases mem_walls.mp hi with ha | ⟨hb,hw,hpneg⟩
  · exact (axes_strict q).mpr (connectedComponentIn_subset _ _ hq).1 i ha
  · by_contra! hpos
    obtain ⟨r, hr, hz⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hp) hq i.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (i.value p) (i.value q) from ⟨hpneg.le,hpos⟩)
    exact faceRegion_avoids (connectedComponentIn_subset _ _ hr) i hb hz

theorem minimal_system (T : Finset Wall) : ∃ S : Finset Wall,
    S ⊆ T ∧ strictRegion S = strictRegion T ∧
      ∀ i ∈ S, ¬ strictRegion (S.erase i) ⊆ strictRegion S := by
  classical
  let choices := T.powerset.filter (fun S ↦ strictRegion S = strictRegion T)
  have hT : T ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),rfl⟩
  obtain ⟨S,hS,hMin⟩ := Finset.exists_min_image choices Finset.card ⟨T,hT⟩
  have data := Finset.mem_filter.mp hS
  have hST := Finset.mem_powerset.mp data.1
  refine ⟨S,hST,data.2,?_⟩
  intro i hi hsub
  have hEq : strictRegion (S.erase i) = strictRegion S :=
    hsub.antisymm (fun _ hx j hj ↦ hx j (Finset.erase_subset _ _ hj))
  have hMem : S.erase i ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hST), hEq.trans data.2⟩
  have hlt := Finset.card_erase_lt_of_mem hi
  exact hlt.not_ge (hMin _ hMem)

/-- An indispensable half-plane has a boundary point where all the other walls are strict. -/
theorem wall_witness {S : Finset Wall} {p : Point} (hp : p ∈ strictRegion S)
    {i : Wall} (hi : i ∈ S) (h : ¬ strictRegion (S.erase i) ⊆ strictRegion S) :
    ∃ x ∈ closedRegion S, i.value x = 0 ∧ ∀ j ∈ S, j ≠ i → j.value x < 0 := by
  classical
  obtain ⟨q,hq,hq'⟩ := not_subset.mp h
  have hq0 : 0 ≤ i.value q := by
    by_contra! iNeg
    apply hq'
    intro j hj
    by_cases e : j = i
    · simpa [e] using iNeg
    · exact hq j (Finset.mem_erase.mpr ⟨e,hj⟩)
  have hp0 := hp i hi
  let t := -(i.value p) / (i.value q - i.value p)
  have hden : 0 < i.value q - i.value p := by linarith
  have ht0 : 0 < t := div_pos (neg_pos.mpr hp0) hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  let x := (1-t) • p + t • q
  have hiz : i.value x = 0 := by
    change i.value ((1-t) • p + t • q) = 0
    rw [Wall.value_blend]
    unfold t
    field_simp
    ring
  have hstrict (j : Wall) (hj : j ∈ S) (hne : j ≠ i) : j.value x < 0 := by
    change j.value ((1-t) • p + t • q) < 0
    rw [Wall.value_blend]
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (hp j hj).le)
      (mul_neg_of_pos_of_neg ht0 (hq j (Finset.mem_erase.mpr ⟨hne,hj⟩)))
  refine ⟨x, ?_, hiz,hstrict⟩
  intro j hj
  by_cases e : j = i
  · simp [e, hiz]
  · exact (hstrict j hj e).le

/-- A proposed difference wall cannot take opposite strict signs on the closure of a chamber. -/
theorem no_sign_change {S : Finset Wall} {p x y : Point} (hp : p ∈ strictRegion S)
    {i : Wall} (hAvoid : ∀ q ∈ strictRegion S, i.value q ≠ 0)
    (hx : x ∈ closedRegion S) (hy : y ∈ closedRegion S) :
    ¬ (i.value x < 0 ∧ 0 < i.value y) := by
  rintro ⟨hneg,hpos⟩
  have hsc := (strictRegion_convex S).isPreconnected
  rcases lt_or_gt_of_ne (hAvoid p hp) with hpneg | hppos
  · have hsubset : strictRegion S ⊆ {q | i.value q ≤ 0} := by
      intro q hq
      change i.value q ≤ 0
      by_contra! hbad
      obtain ⟨r,hr,hz⟩ := hsc.intermediate_value hp hq i.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (i.value p) (i.value q) from ⟨hpneg.le,hbad.le⟩)
      exact hAvoid r hr hz
    rw [← closure_strict hp] at hy
    exact hpos.not_ge (closure_minimal hsubset (isClosed_le i.continuous continuous_const) hy)
  · have hsubset : strictRegion S ⊆ {q | 0 ≤ i.value q} := by
      intro q hq
      change 0 ≤ i.value q
      by_contra! hbad
      obtain ⟨r,hr,hz⟩ := hsc.intermediate_value hq hp i.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (i.value q) (i.value p) from ⟨hbad.le,hppos.le⟩)
      exact hAvoid r hr hz
    rw [← closure_strict hp] at hx
    exact hneg.not_ge (closure_minimal hsubset (isClosed_le continuous_const i.continuous) hx)

open OMA.S_mo_261530 in
theorem distinct_difference {m n : ℕ} {S : Finset Wall} {p : Point}
    (hp : p ∈ strictRegion S) (hsub : strictRegion S ⊆ faceRegion m n)
    (hm : ∀ i ∈ S, ¬ strictRegion (S.erase i) ⊆ strictRegion S)
    {i j : Wall} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hu : |(i.sub j).u| ≤ (m : ℤ)) (hv : |(i.sub j).v| ≤ (n : ℤ)) : False := by
  obtain ⟨x,hx,hix,hjx⟩ := wall_witness hp hi (hm i hi)
  obtain ⟨y,hy,hjy,hiy⟩ := wall_witness hp hj (hm j hj)
  have hxpos : 0 < (i.sub j).value x := by
    rw [Wall.value_sub, hix, zero_sub]
    exact neg_pos.mpr (hjx j hj (Ne.symm hne))
  have hyneg : (i.sub j).value y < 0 := by
    rw [Wall.value_sub, hjy, sub_zero]
    exact hiy i hi hne
  have hnonzero : (i.sub j).u ≠ 0 ∨ (i.sub j).v ≠ 0 := by
    by_contra! h
    simp only [Wall.value, h.1, h.2, Int.cast_zero, zero_mul, zero_add] at hxpos hyneg
    exact hyneg.not_ge hxpos.le
  exact no_sign_change hp (fun q hq ↦ faceRegion_avoids (hsub hq) _ ⟨hnonzero,hu,hv⟩)
    hy hx ⟨hyneg,hxpos⟩

private theorem wall_range {m n : ℕ} {p : Point} {i : Wall} (hi : i ∈ walls m n p) :
    |i.u| ≤ ((max m 1 : ℕ) : ℤ) ∧ |i.v| ≤ ((max n 1 : ℕ) : ℤ) := by
  have hm : (m : ℤ) ≤ ((max m 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left m 1
  have hn : (n : ℤ) ≤ ((max n 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left n 1
  have hm1 : (1 : ℤ) ≤ ((max m 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right m 1
  have hn1 : (1 : ℤ) ≤ ((max n 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right n 1
  rcases mem_walls.mp hi with ha | ⟨hB,_,_⟩
  · simp [axes] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp
  · exact ⟨hB.2.1.trans hm, hB.2.2.trans hn⟩

private theorem wall_axes_x {n : ℕ} {p : Point} {i : Wall} (hi : i ∈ walls 0 n p)
    (hn : i.u ≠ 0) : i.v = 0 := by
  rcases mem_walls.mp hi with ha | ⟨hB,_,_⟩
  · simp [axes] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp_all
  · exact False.elim (hn (abs_nonpos_iff.mp (by simpa using hB.2.1)))

private theorem wall_axes_y {m : ℕ} {p : Point} {i : Wall} (hi : i ∈ walls m 0 p)
    (hn : i.v ≠ 0) : i.u = 0 := by
  rcases mem_walls.mp hi with ha | ⟨hB,_,_⟩
  · simp [axes] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp_all
  · exact False.elim (hn (abs_nonpos_iff.mp (by simpa using hB.2.2)))

/-- For a zero order, distinguish the two parallel square sides before classifying by sign. -/
def quadrant (m n : ℕ) (i : Wall) : Bool × Bool :=
  if m = 0 then
    if i.u = 0 then (false, decide (0 ≤ i.v)) else (true, decide (0 ≤ i.u))
  else if n = 0 then
    if i.v = 0 then (false, decide (0 ≤ i.u)) else (true, decide (0 ≤ i.v))
  else (decide (0 ≤ i.u), decide (0 ≤ i.v))

private theorem same_sign_bound (a b r : ℤ) (ha : |a| ≤ r) (hb : |b| ≤ r)
    (hs : decide (0 ≤ a) = decide (0 ≤ b)) : |a-b| ≤ r := by
  have hsg : 0 ≤ a ↔ 0 ≤ b := by simpa using hs
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  apply abs_le.mpr
  by_cases h : 0 ≤ a
  · have := hsg.mp h
    omega
  · have := hsg.not.mp h
    omega

private theorem same_sign_one (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hs : decide (0 ≤ a) = decide (0 ≤ b)) : a = b := by
  have hsg : 0 ≤ a ↔ 0 ≤ b := by simpa using hs
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  by_cases h : 0 ≤ a
  · have := hsg.mp h
    omega
  · have := hsg.not.mp h
    omega

private theorem wall_nonzero {m n : ℕ} {p : Point} {i : Wall} (hi : i ∈ walls m n p) :
    i.u ≠ 0 ∨ i.v ≠ 0 := by
  rcases mem_walls.mp hi with ha | ⟨hB,_,_⟩
  · simp [axes] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp
  · exact hB.1

theorem same_quadrant_bounds {m n : ℕ} {p : Point} {i j : Wall}
    (hi : i ∈ walls m n p) (hj : j ∈ walls m n p) (hq : quadrant m n i = quadrant m n j) :
    |(i.sub j).u| ≤ (m : ℤ) ∧ |(i.sub j).v| ≤ (n : ℤ) := by
  obtain ⟨hiu,hiv⟩ := wall_range hi
  obtain ⟨hju,hjv⟩ := wall_range hj
  change |i.u-j.u| ≤ (m : ℤ) ∧ |i.v-j.v| ≤ (n : ℤ)
  by_cases hm : m = 0
  · subst m
    simp only [quadrant] at hq
    have hiu1 : |i.u| ≤ 1 := by simpa using hiu
    have hju1 : |j.u| ≤ 1 := by simpa using hju
    by_cases hu : i.u = 0 <;> by_cases hu' : j.u = 0 <;> simp [hu, hu'] at hq
    · by_cases hn : n = 0
      · subst n
        have hiv1 : |i.v| ≤ 1 := by simpa using hiv
        have hjv1 : |j.v| ≤ 1 := by simpa using hjv
        have hnzi : i.v ≠ 0 := (wall_nonzero hi).resolve_left (by simp [hu])
        have hnzj : j.v ≠ 0 := (wall_nonzero hj).resolve_left (by simp [hu'])
        have eq := same_sign_one i.v j.v hiv1 hjv1 hnzi hnzj (by simpa using hq)
        simp [hu,hu',eq]
      · have hn1 : 1 ≤ n := by omega
        rw [max_eq_left hn1] at hiv hjv
        simp [hu,hu',same_sign_bound i.v j.v (n : ℤ) hiv hjv (by simpa using hq)]
    · have eq := same_sign_one i.u j.u hiu1 hju1 hu hu' (by simpa using hq)
      simp [eq,wall_axes_x hi hu,wall_axes_x hj hu']
  · have hm1 : 1 ≤ m := by omega
    rw [max_eq_left hm1] at hiu hju
    by_cases hn : n = 0
    · subst n
      simp only [quadrant, if_neg hm] at hq
      have hiv1 : |i.v| ≤ 1 := by simpa using hiv
      have hjv1 : |j.v| ≤ 1 := by simpa using hjv
      by_cases hv : i.v = 0 <;> by_cases hv' : j.v = 0 <;> simp [hv, hv'] at hq
      · simp [hv,hv',same_sign_bound i.u j.u (m : ℤ) hiu hju (by simpa using hq)]
      · have eq := same_sign_one i.v j.v hiv1 hjv1 hv hv' (by simpa using hq)
        simp [eq,wall_axes_y hi hv,wall_axes_y hj hv']
    · have hn1 : 1 ≤ n := by omega
      rw [max_eq_left hn1] at hiv hjv
      simp only [quadrant, if_neg hm, if_neg hn] at hq
      exact ⟨same_sign_bound i.u j.u (m : ℤ) hiu hju (congrArg Prod.fst hq),
        same_sign_bound i.v j.v (n : ℤ) hiv hjv (congrArg Prod.snd hq)⟩

open OMA.S_mo_261530 in
theorem chamber_four_walls {m n : ℕ} {p : Point} (hp : p ∈ faceRegion m n) :
    ∃ S : Finset Wall, S.card ≤ 4 ∧ p ∈ strictRegion S ∧
      (∀ i ∈ S, i.u ≠ 0 ∨ i.v ≠ 0) ∧
      closure (connectedComponentIn (faceRegion m n) p) = closedRegion S := by
  classical
  obtain ⟨S,hST,hEq,hMin⟩ := minimal_system (walls m n p)
  have hp' : p ∈ strictRegion S := hEq.symm ▸ in_strictRegion_walls hp
  have hsub : strictRegion S ⊆ faceRegion m n := hEq.symm ▸ strictRegion_walls_subset hp
  have hInj : Set.InjOn (quadrant m n) (S : Set Wall) := by
    intro i hi j hj hsame
    by_contra hne
    obtain ⟨hu,hv⟩ := same_quadrant_bounds (hST hi) (hST hj) hsame
    exact distinct_difference hp' hsub hMin hi hj hne hu hv
  have hcard := Finset.card_le_card_of_injOn (quadrant m n)
    (t := (Finset.univ : Finset (Bool × Bool))) (by simp) hInj
  refine ⟨S, by simpa using hcard, hp', fun i hi ↦ wall_nonzero (hST hi), ?_⟩
  rw [component_eq_strict hp, ← hEq, closure_strict hp']


private theorem open_pair {O : Set Point} (hO : IsOpen O) {x : Point} (hx : x ∈ O)
    (d : Point) : ∃ t : ℝ, 0 < t ∧ x - t • d ∈ O ∧ x + t • d ∈ O := by
  let f : ℝ → Point := fun t ↦ x + t • d
  have hc : Continuous f := by unfold f; fun_prop
  have hOp : IsOpen (f ⁻¹' O) := hO.preimage hc
  have hzero : (0 : ℝ) ∈ f ⁻¹' O := by simpa [f] using hx
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hOp 0 hzero
  have hp : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hm : -(ε/2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
    linarith
  exact ⟨ε/2,by positivity,by simpa [f,sub_eq_add_neg] using hsub hm,hsub hp⟩

private theorem value_direction (i : Wall) (x d : Point) (t : ℝ) :
    i.value (x+t • d) = i.value x + t*((i.u : ℝ)*d.1+(i.v : ℝ)*d.2) := by
  simp [Wall.value, smul_eq_mul]
  ring

/-- An extreme point has two incident boundary lines. A single active line leaves a tangent
segment in the chamber closure. -/
theorem two_active {S : Finset Wall} (hS : ∀ i ∈ S, i.u ≠ 0 ∨ i.v ≠ 0)
    {x : Point} (hx : x ∈ extremePoints ℝ (closedRegion S)) :
    2 ≤ (S.filter fun i ↦ i.value x = 0).card := by
  classical
  let act := S.filter fun i ↦ i.value x = 0
  change 2 ≤ act.card
  by_contra! hsmall
  have hxC := extremePoints_subset hx
  obtain ⟨d,hd,hSlope⟩ : ∃ d : Point, d ≠ 0 ∧
      ∀ i ∈ act, (i.u : ℝ)*d.1+(i.v : ℝ)*d.2 = 0 := by
    by_cases h : act.Nonempty
    · obtain ⟨j,hj⟩ := h
      have hs : act.card ≤ 1 := by omega
      have huV := hS j (Finset.mem_filter.mp hj).1
      let d : Point := (-(j.v : ℝ), (j.u : ℝ))
      refine ⟨d, ?_, ?_⟩
      · intro he
        rcases huV with hn | hn
        · have h' := congrArg Prod.snd he
          change (j.u : ℝ) = 0 at h'
          exact hn (by exact_mod_cast h')
        · have h' := congrArg Prod.fst he
          change -(j.v : ℝ) = 0 at h'
          exact hn (by exact_mod_cast neg_eq_zero.mp h')
      · intro i hi
        have he := Finset.card_le_one.mp hs i hi j hj
        subst i
        simp [d]
        ring
    · exact ⟨(1,0),by simp,fun i hi ↦ False.elim (h ⟨i,hi⟩)⟩
  let S₀ := S.filter fun i ↦ i.value x ≠ 0
  have hx₀ : x ∈ strictRegion S₀ := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact lt_of_le_of_ne (hxC i hi'.1) hi'.2
  obtain ⟨t,ht,hneg,hpos⟩ := open_pair (strictRegion_open S₀) hx₀ d
  have hshift {r : ℝ} (h : x + r • d ∈ strictRegion S₀) : x + r • d ∈ closedRegion S := by
    intro i hi
    by_cases hzero : i.value x = 0
    · rw [value_direction, hSlope i (Finset.mem_filter.mpr ⟨hi,hzero⟩), mul_zero, add_zero, hzero]
    · exact (h i (Finset.mem_filter.mpr ⟨hi,hzero⟩)).le
  have hxn : x - t • d ∈ closedRegion S := by
    simpa [neg_smul,sub_eq_add_neg] using hshift (r := -t) (by simpa [neg_smul,sub_eq_add_neg] using hneg)
  have hxp := hshift hpos
  have hseg : x ∈ openSegment ℝ (x - t • d) (x+t • d) := mem_openSegment_sub_add x (t • d)
  have he := (mem_extremePoints.mp hx).2 _ hxn _ hxp hseg
  have htd : t • d = 0 := by
    have hsum := congrArg (fun z ↦ z-x) he.2
    simpa using hsum
  exact (smul_eq_zero.mp htd).elim (ne_of_gt ht) hd

private theorem blend_projection (f : Point → ℝ) (hf : f = Prod.fst ∨ f = Prod.snd)
    (x y : Point) (t : ℝ) : f ((1-t) • x+t • y) = (1-t)*f x+t*f y := by
  rcases hf with rfl | rfl <;> rfl

private theorem affine_line_projection (i : Wall) (hi : i.u ≠ 0 ∨ i.v ≠ 0) :
    ∃ f : Point → ℝ, (f = Prod.fst ∨ f = Prod.snd) ∧ Continuous f ∧
      Set.InjOn f {p | i.value p = 0} := by
  by_cases hu : i.u = 0
  · refine ⟨Prod.fst,Or.inl rfl,continuous_fst,?_⟩
    have hv : (i.v : ℝ) ≠ 0 := by exact_mod_cast hi.resolve_left (not_not.mpr hu)
    intro x hx y hy he
    change x.1 = y.1 at he
    apply Prod.ext he
    change i.value x = 0 at hx
    change i.value y = 0 at hy
    simp [Wall.value,hu] at hx hy
    exact mul_left_cancel₀ hv (by linarith)
  · refine ⟨Prod.snd,Or.inr rfl,continuous_snd,?_⟩
    have hu' : (i.u : ℝ) ≠ 0 := by exact_mod_cast hu
    intro x hx y hy he
    change x.2 = y.2 at he
    apply Prod.ext ?_ he
    change i.value x = 0 at hx
    change i.value y = 0 at hy
    simp only [Wall.value,he] at hx
    unfold Wall.value at hy
    exact mul_left_cancel₀ hu' (by linarith)

def wallVertices (S : Finset Wall) (i : Wall) : Set Point :=
  {x | x ∈ extremePoints ℝ (closedRegion S) ∧ i.value x = 0}

/-- A wall has at most two extreme points, namely its two possible endpoints. -/
theorem wall_vertices_at_most_two {S : Finset Wall} (hK : IsCompact (closedRegion S))
    {i : Wall} (hi : i.u ≠ 0 ∨ i.v ≠ 0) : (wallVertices S i).encard ≤ 2 := by
  let slice := closedRegion S ∩ {x | i.value x = 0}
  have hslice : wallVertices S i ⊆ slice := fun _ hx ↦ ⟨extremePoints_subset hx.1,hx.2⟩
  by_cases hNon : slice.Nonempty
  · obtain ⟨f,hf,hcont,hinj⟩ := affine_line_projection i hi
    have hc : IsCompact slice := hK.inter_right (isClosed_eq i.continuous continuous_const)
    obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hNon hcont.continuousOn
    obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hNon hcont.continuousOn
    have hsub : wallVertices S i ⊆ ({a,b} : Set Point) := by
      intro x hx
      by_contra! hx'
      simp at hx'
      have hsx := hslice hx
      have hxa : f a < f x := lt_of_le_of_ne (hmin hsx) (fun e ↦ hx'.1 (hinj hsx.2 ha.2 e.symm))
      have hxb : f x < f b := lt_of_le_of_ne (hmax hsx) (fun e ↦ hx'.2 (hinj hsx.2 hb.2 e))
      let t := (f x-f a)/(f b-f a)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hxa) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let y := (1-t) • a + t • b
      have hy0 : i.value y = 0 := by
        have ha' : i.value a = 0 := ha.2
        have hb' : i.value b = 0 := hb.2
        simp [y, ha', hb']
      have hfxy : f x = f y := by
        change f x = f ((1-t) • a+t • b)
        rw [blend_projection f hf]
        unfold t
        field_simp [show f b-f a ≠ 0 by linarith]
        ring
      have hxy : x = y := hinj hsx.2 hy0 hfxy
      have hseg : x ∈ openSegment ℝ a b := by
        rw [openSegment_eq_image]
        exact ⟨t,⟨ht0,ht1⟩,hxy.symm⟩
      have h := (mem_extremePoints.mp hx.1).2 _ ha.1 _ hb.1 hseg
      exact hx'.1 h.1.symm
    refine (encard_le_encard hsub).trans ?_
    by_cases hab : a = b
    · simp [hab]
    · exact (encard_pair hab).le
  · have hempty : wallVertices S i = ∅ := by
      exact Set.not_nonempty_iff_eq_empty.mp (fun h ↦ hNon (h.mono hslice))
    simp [hempty]

private theorem finite_vertices {S : Finset Wall} (hK : IsCompact (closedRegion S))
    (hS : ∀ i ∈ S, i.u ≠ 0 ∨ i.v ≠ 0) : (extremePoints ℝ (closedRegion S)).Finite := by
  classical
  apply (S.finite_toSet.biUnion (t := wallVertices S) fun i hi ↦
    Set.finite_of_encard_le_coe (wall_vertices_at_most_two hK (hS i hi))).subset
  intro x hx
  have hcount := two_active hS hx
  obtain ⟨i,hi⟩ : (S.filter fun j ↦ j.value x = 0).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hi' := Finset.mem_filter.mp hi
  exact mem_iUnion₂.mpr ⟨i,hi'.1,hx,hi'.2⟩

theorem vertices_le_walls {S : Finset Wall} (hK : IsCompact (closedRegion S))
    (hS : ∀ i ∈ S, i.u ≠ 0 ∨ i.v ≠ 0) : (extremePoints ℝ (closedRegion S)).ncard ≤ S.card := by
  classical
  let hE := finite_vertices hK hS
  let E := hE.toFinset
  let Ie := ∑ x ∈ E, (S.filter fun i ↦ i.value x = 0).card
  let Iw := ∑ i ∈ S, (E.filter fun x ↦ i.value x = 0).card
  have hswap : Ie = Iw := by
    unfold Ie Iw
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : E.card * 2 ≤ Ie := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun x hx ↦ two_active hS (hE.mem_toFinset.mp hx))
  have hhigh : Iw ≤ S.card * 2 := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hf := Set.finite_of_encard_le_coe (wall_vertices_at_most_two hK (hS i hi))
    have hEq : E.filter (fun x ↦ i.value x = 0) = hf.toFinset := by
      ext x
      simp [E, wallVertices]
    rw [hEq, ← Set.ncard_eq_toFinset_card _ hf]
    exact (encard_le_coe_iff_finite_ncard_le.mp (wall_vertices_at_most_two hK (hS i hi))).2
  rw [Set.ncard_eq_toFinset_card _ hE]
  change E.card ≤ S.card
  omega


private theorem not_open_in_segment {O : Set Point} (hO : IsOpen O) {p : Point}
    (hp : p ∈ O) (x y : Point) : ¬ O ⊆ segment ℝ x y := by
  intro hsub
  by_cases hEq : x.1 = y.1
  · have hf {z : Point} (hz : z ∈ segment ℝ x y) : z.1 = x.1 := by
      rw [segment_eq_image] at hz
      obtain ⟨t,_,rfl⟩ := hz
      simp [smul_eq_mul,← hEq]
      ring
    obtain ⟨t,ht,_,hp'⟩ := open_pair hO hp (1,0)
    have h := hf (hsub hp')
    have hp0 := hf (hsub hp)
    simp [smul_eq_mul] at h
    linarith
  · have hf {z : Point} (hz : z ∈ segment ℝ x y) :
        (y.2-x.2)*(z.1-x.1) - (y.1-x.1)*(z.2-x.2) = 0 := by
      rw [segment_eq_image] at hz
      obtain ⟨t,_,rfl⟩ := hz
      simp [smul_eq_mul]
      ring
    obtain ⟨t,ht,_,hp'⟩ := open_pair hO hp (0,1)
    have h := hf (hsub hp')
    have hp0 := hf (hsub hp)
    simp [smul_eq_mul] at h
    have hz : (y.1-x.1)*t = 0 := by linarith [h, hp0]
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hEq)) (ne_of_gt ht)) hz

theorem three_le_vertices {S : Finset Wall} (hK : IsCompact (closedRegion S))
    (hS : ∀ i ∈ S, i.u ≠ 0 ∨ i.v ≠ 0) {p : Point} (hp : p ∈ strictRegion S) :
    3 ≤ (extremePoints ℝ (closedRegion S)).ncard := by
  let E := extremePoints ℝ (closedRegion S)
  change 3 ≤ E.ncard
  by_contra! hbad
  have hE := finite_vertices hK hS
  have hpK : p ∈ closedRegion S := fun i hi ↦ (hp i hi).le
  have hEn := hK.extremePoints_nonempty ⟨p,hpK⟩
  have hpos : 0 < E.ncard := (Set.ncard_pos hE).mpr hEn
  obtain ⟨x,y,hxy⟩ : ∃ x y : Point, E ⊆ {x,y} := by
    have h : E.ncard = 1 ∨ E.ncard = 2 := by omega
    rcases h with h | h
    · obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp h
      exact ⟨x,x,by simp [hx]⟩
    · obtain ⟨x,y,_,hxy⟩ := Set.ncard_eq_two.mp h
      exact ⟨x,y,by simp [hxy]⟩
  have hHull : convexHull ℝ E ⊆ segment ℝ x y := by
    rw [← convexHull_pair]
    exact convexHull_mono hxy
  have hc : closedRegion S ⊆ segment ℝ x y := by
    rw [← closure_convexHull_extremePoints hK (closedRegion_convex S)]
    have hs : IsCompact (segment ℝ x y) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact closure_minimal hHull hs.isClosed
  have hsub : strictRegion S ⊆ closedRegion S := fun _ h i hi ↦ (h i hi).le
  exact not_open_in_segment (strictRegion_open S) hp x y (hsub.trans hc)

end FareyChamber

open OMA.S_mo_261530 in
theorem OMA.solution : type_of% @OMA.S_mo_261530.main := by
  intro m n p hp
  obtain ⟨S,hcard,hpS,hS,hEq⟩ := FareyChamber.chamber_four_walls hp
  rw [hEq]
  have hsub : FareyChamber.closedRegion S ⊆ FareyChamber.closedSquare := by
    rw [← hEq, FareyChamber.component_eq_strict hp,
      FareyChamber.closure_strict (FareyChamber.in_strictRegion_walls hp)]
    intro q hq
    exact (FareyChamber.closedRegion_axes q).mp
      (fun i hi ↦ hq i (FareyChamber.mem_walls.mpr (Or.inl hi)))
  have hK : IsCompact (FareyChamber.closedRegion S) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (FareyChamber.closedRegion_closed S) hsub
  have hLower := FareyChamber.three_le_vertices hK hS hpS
  have hUpper := (FareyChamber.vertices_le_walls hK hS).trans hcard
  omega
