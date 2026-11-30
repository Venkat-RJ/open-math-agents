import Complete
import GridStatement


namespace GridPolygons

open OMA.S_mo_381751 (Grid)
open Set

def translate (p : Point) : Point := (p.1+1,p.2)

private theorem crossing_translate {a b c d : Point} (h : OMA.S_mo_381751.crosses a b c d) :
    crosses (translate a) (translate b) (translate c) (translate d) := by
  obtain ⟨hD,s,hs,t,ht,eq⟩ := h
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  refine ⟨s,t,hs.1,hs.2,ht.1,ht.2,?_,?_⟩
  · apply Prod.ext <;> dsimp [blend,translate] at * <;> linarith
  · simpa [det,translate] using hD

def tee (m : ℕ) (hm : 2 ≤ m) : Finset (Grid m) :=
  (Finset.univ.image (fun x => (x,⟨1,by omega⟩))) ∪ {(0,0),(0,Fin.last m)}

private theorem tee_card {m : ℕ} (hm : 2 ≤ m) : (tee m hm).card = m+3 := by
  have hn : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [tee,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun x : Fin (m+1) => (x,(⟨1,by omega⟩ : Fin (m+1)))) from
      fun _ _ e => congrArg Prod.fst e),Finset.card_univ,Fintype.card_fin]
    simp [hn]
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_insert.mp hz' with h | h
    · have hc := congrArg (fun p : Grid m => p.2.val) h
      simp at hc
    · have hc := congrArg (fun p : Grid m => p.2.val) (Finset.mem_singleton.mp h)
      dsimp at hc; omega

private def name {m : ℕ} (p : Grid m) : Label :=
  if p.2.val = 1 then .basePoint (p.1.val+1)
  else if p.2.val = 0 then .bottom else .top

private theorem naming {m : ℕ} (hm : 2 ≤ m) {p : Grid m} (hp : p ∈ tee m hm) :
    translate (OMA.S_mo_381751.point p) = pos m (name p) := by
  rcases Finset.mem_union.mp hp with row | extra
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp row
    simp [name,pos,translate,OMA.S_mo_381751.point,base]
  · rcases Finset.mem_insert.mp extra with h | h
    · subst p; simp [name,pos,translate,OMA.S_mo_381751.point,low]
    · have hh := Finset.mem_singleton.mp h
      subst p
      simp [name,pos,translate,OMA.S_mo_381751.point,high,show m ≠ 0 by omega,show m ≠ 1 by omega]

private theorem name_positive {m : ℕ} (p : Grid m) (x : ℕ) (h : name p = .basePoint x) :
    1 ≤ x := by
  unfold name at h
  split at h
  · cases h; omega
  · split at h <;> contradiction

private theorem tee_no_cross {m : ℕ} (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ crosses low (high m) (base a) (base b) := by
  rintro ⟨s,t,_,_,ht,ht',eq,hd⟩
  have hx := congrArg Prod.fst eq
  dsimp [blend,low,high,base] at hx
  have ha' : (0:ℝ) ≤ (a:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast ha)
  have hb' : (0:ℝ) ≤ (b:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
  have z : (1-t)*((a:ℝ)-1) + t*((b:ℝ)-1) = 0 := by linarith
  have za := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) ha') (mul_nonneg ht.le hb')).mp z
  have aa := (mul_eq_zero.mp za.1).resolve_left (sub_pos.mpr ht').ne'
  have bb := (mul_eq_zero.mp za.2).resolve_left ht.ne'
  apply hd
  dsimp [det,base,low,high]
  rw [show (b:ℝ) = a by linarith]; ring

private theorem tee_oneway {m : ℕ} {a b c d : Grid m}
    (v : connector (name a) (name b)) (r : horizontal (name c) (name d))
    (h : crosses (pos m (name a)) (pos m (name b)) (pos m (name c)) (pos m (name d))) : False := by
  obtain ⟨x,y,hx,hy⟩ := r
  have px := name_positive c x hx
  have py := name_positive d y hy
  rw [hx,hy] at h
  rcases v with ⟨a0,b0⟩ | ⟨a0,b0⟩ <;> rw [a0,b0] at h
  · exact tee_no_cross x y px py h
  · exact tee_no_cross x y px py (crosses_swap_left h)

/-- The exact face-area formulation is satisfied by m+3 sites at the left
edge of the grid. This particular witness contains no proper crossing. -/
theorem tee_attainable {m : ℕ} (hm : 2 ≤ m) : OMA.S_mo_381751.attainable (m+3) m := by
  refine ⟨tee m hm,tee_card hm,?_⟩
  intro k v _ _ sitesIn crossingExists
  obtain ⟨i,j,h⟩ := crossingExists
  have cross := crossing_translate h
  simp only [OMA.S_mo_381751.toPoint,naming hm (sitesIn _)] at cross
  rcases classify_crossing (show 1 < m by omega) _ _ _ _ cross with ⟨left,right⟩ | ⟨left,right⟩
  · exact (tee_oneway left right cross).elim
  · exact (tee_oneway right left (crosses_symm cross)).elim


theorem row_attainable (n : ℕ) : OMA.S_mo_381751.attainable n n := by
  let A : Finset (Grid n) :=
    ((Finset.univ : Finset (Fin (n+1))).erase (Fin.last n)).image (fun x => (x,0))
  refine ⟨A,?_,?_⟩
  · simp [A,Finset.card_image_of_injective _ (show Function.Injective (fun x : Fin (n+1) => (x,(0 : Fin (n+1)))) from
      fun _ _ e => congrArg Prod.fst e),Finset.card_erase_of_mem]
  · intro k v _ _ mem hx
    obtain ⟨i,j,hc⟩ := hx
    have row (i : Fin k) : (v i).2 = 0 := by
      obtain ⟨x,_,eq⟩ := Finset.mem_image.mp (mem i)
      exact (congrArg Prod.snd eq).symm
    have hD := hc.1
    simp only [OMA.S_mo_381751.toPoint,OMA.S_mo_381751.point,row,Fin.val_zero,
      Nat.cast_zero,sub_self,mul_zero,zero_mul,ne_eq,not_true_eq_false] at hD

/-- The exact geometric formulation has a least side for every n. A linear
upper bound follows even before formalizing an algorithm to compute the minimum. -/
theorem least_side : ∃ f : ℕ → ℕ,
    (∀ n, IsLeast {m | OMA.S_mo_381751.attainable n m} (f n)) ∧
    (∀ n, f n ≤ n) ∧ (∀ n, 5 ≤ n → f n ≤ n-3) := by
  classical
  have existsSide (n : ℕ) : ∃ m, OMA.S_mo_381751.attainable n m := ⟨n,row_attainable n⟩
  let f (n : ℕ) := Nat.find (existsSide n)
  refine ⟨f,fun n => ⟨Nat.find_spec (existsSide n),fun _ h => Nat.find_min' _ h⟩,
    fun n => Nat.find_min' _ (row_attainable n),?_⟩
  intro n hn
  apply Nat.find_min'
  have h := tee_attainable (m := n-3) (by omega)
  rwa [show n-3+3 = n by omega] at h

/-- Computing feasibility on one prescribed grid suffices to compute the
exact minimum. The geometric upper bound discharges the growth condition. -/
theorem target_of_fixed_grid
    (hc : ComputablePred (fun z : ℕ × ℕ => OMA.S_mo_381751.attainable z.1 z.2)) :
    type_of% @OMA.S_mo_381751.main := by
  classical
  have ex (n : ℕ) : ∃ m, OMA.S_mo_381751.attainable n m := ⟨n,row_attainable n⟩
  refine ⟨fun n => Nat.find (ex n),Computable.find hc ex,
    fun n => ⟨Nat.find_spec (ex n),fun _ h => Nat.find_min' _ h⟩,1,1,?_⟩
  intro n
  simpa using (Nat.find_min' (ex n) (row_attainable n)).trans (Nat.le_succ n)

end GridPolygons

namespace GridPolygons

open Set MeasureTheory
open OMA.S_mo_381751 (face coloring coloredArea)

private theorem has_point {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) : (cell w h).Nonempty := by
  refine ⟨(w/4,h/4),?_⟩
  change 0 < w/4/w ∧ 0 < h/4/h ∧ w/4/w+h/4/h < 1
  have x : w/4/w = 1/4 := by field_simp
  have y : h/4/h = 1/4 := by field_simp
  rw [x,y]; norm_num

private theorem bounded_cell {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) : Bornology.IsBounded (cell w h) := by
  let K : Set Point := (Icc (min 0 w) (max 0 w)) ×ˢ (Icc (min 0 h) (max 0 h))
  have interval {t a : ℝ} (ne : a ≠ 0) (lo : 0 < t/a) (hi : t/a < 1) :
      t ∈ Icc (min 0 a) (max 0 a) := by
    rcases lt_or_gt_of_ne ne with neg | pos
    · rw [min_eq_right neg.le,max_eq_left neg.le]
      exact ⟨by simpa using ((div_lt_iff_of_neg neg).mp hi).le,
        by simpa using ((lt_div_iff_of_neg neg).mp lo).le⟩
    · rw [min_eq_left pos.le,max_eq_right pos.le]
      exact ⟨by simpa using ((lt_div_iff₀ pos).mp lo).le,
        by simpa using ((div_lt_iff₀ pos).mp hi).le⟩
  apply (show IsCompact K from isCompact_Icc.prod isCompact_Icc).isBounded.subset
  intro p hp
  obtain ⟨hx,hy,hxy⟩ := hp
  exact ⟨interval hw hx (by linarith),interval hh hy (by linarith)⟩

private theorem touches_origin {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) :
    ((0,0) : Point) ∈ closure (cell w h) := by
  let f (t : ℝ) : Point := (t*w,t*h)
  have hf : Continuous f := by fun_prop
  have sub : f '' Ioo 0 (1/2) ⊆ cell w h := by
    rintro _ ⟨t,ht,rfl⟩
    change 0 < t*w/w ∧ 0 < t*h/h ∧ t*w/w+t*h/h < 1
    simp only [mul_div_cancel_right₀ _ hw,mul_div_cancel_right₀ _ hh]
    exact ⟨ht.1,ht.1,by linarith [ht.2]⟩
  have hz : (0:ℝ) ∈ closure (Ioo 0 (1/2:ℝ)) := by rw [closure_Ioo (by norm_num)]; norm_num
  have result := closure_mono sub (image_closure_subset_closure_image hf (Set.mem_image_of_mem f hz))
  simpa [f] using result

private theorem component_face {p : Point} {T C : Set Point} (hp : p ∈ C)
    (hc : connectedComponentIn Tᶜ p = C) (bounded : Bornology.IsBounded C) : face T C := by
  refine ⟨bounded,p,?_,hc.symm⟩
  apply connectedComponentIn_subset Tᶜ p
  rwa [hc]

/-- The original face-coloring and Lebesgue-area predicate, for the normalized
two-lobe polygon. All bounded components and all allowable colorings are
quantified over, including contact at the common crossing. -/
theorem normalized_area {w h v k l r : ℝ} (hw : w ≠ 0) (hv : v ≠ 0) (hh : 0<h) (hk : k<0)
    (lw : l ≤ min 0 w) (wr : max 0 w ≤ r) (lv : l ≤ min 0 v) (vr : max 0 v ≤ r)
    (different : |w*h| ≠ |v*k|) :
    (∃ f, coloring (polygonWalls w h v k l r) f) ∧
    ∀ f, coloring (polygonWalls w h v k l r) f →
      coloredArea (polygonWalls w h v k l r) f false ≠ coloredArea (polygonWalls w h v k l r) f true := by
  classical
  let T := polygonWalls w h v k l r
  let A := cell w h
  let B := cell v k
  have mneq : volume A ≠ volume B := unequal_face_volumes hw hh.ne' hv hk.ne different
  have ne : A ≠ B := fun e => mneq (congrArg volume e)
  obtain ⟨p,hp⟩ := has_point hw hh.ne'
  obtain ⟨q,hq⟩ := has_point hv hk.ne
  have fa : face T A := component_face hp ((both_components hh hk).1 p hp) (bounded_cell hw hh.ne')
  have fb : face T B := component_face hq ((both_components hh hk).2 q hq) (bounded_cell hv hk.ne)
  have allFaces (F : Set Point) (hf : face T F) : F = A ∨ F = B := by
    obtain ⟨hb,x,hx,rfl⟩ := hf
    exact bounded_face hw hv hh hk lw wr lv vr x hx hb
  have touch : (closure A ∩ closure B).Nonempty :=
    ⟨(0,0),touches_origin hw hh.ne',touches_origin hv hk.ne⟩
  constructor
  · refine ⟨fun F => decide (F=B),?_⟩
    intro U V fu fv distinct _
    rcases allFaces _ fu with rfl | rfl <;> rcases allFaces _ fv with rfl | rfl <;> simp_all
  · intro f ok
    have opposed : f A ≠ f B := ok A B fa fb ne touch
    have collapse (D E : Set Point) (fd : face T D) (pair : ∀ Z, face T Z → Z = D ∨ Z = E)
        (color : Bool) (hit : f D = color) (miss : f E ≠ color) : coloredArea T f color = volume D := by
      unfold coloredArea
      congr 1
      ext x
      simp only [Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
      constructor
      · rintro ⟨Z,⟨fz,hz⟩,hx⟩
        rcases pair Z fz with rfl | rfl
        · exact hx
        · exact (miss hz).elim
      · exact fun hx => ⟨D,⟨fd,hit⟩,hx⟩
    have swap (Z : Set Point) (fz : face T Z) := (allFaces Z fz).symm
    cases ha : f A <;> cases hb : f B <;> simp_all only [ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,not_true_eq_false]
    · change coloredArea T f false ≠ coloredArea T f true
      rw [collapse A B fa allFaces false ha (by simp [hb]),collapse B A fb swap true hb (by simp [ha])]
      exact mneq
    · change coloredArea T f false ≠ coloredArea T f true
      rw [collapse B A fb swap false hb (by simp [ha]),collapse A B fa allFaces true ha (by simp [hb])]
      exact Ne.symm mneq

end GridPolygons
