import Witnesses

namespace CairoObstruction
open CairoGrid Finset

def valid4 (i j : Fin 11) (w : Four) : Prop :=
  inside (500:ℤ) (tile i) w.1 ∧ inside (500:ℤ) (tile j) w.2.1 ∧
  inside (500:ℤ) (tile i) w.2.2.1 ∧ inside (500:ℤ) (tile j) w.2.2.2 ∧
  distSq w.1 w.2.1 < 16*500^2 ∧ 35*500^2 < distSq w.2.2.1 w.2.2.2

instance (i j : Fin 11) (w : Four) : Decidable (valid4 i j w) := by unfold valid4; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem checked : ∀ i j, (cert i j).all (fun w => decide (valid4 i j w)) = true := by decide

def weight (i : Fin 11) : ℕ := if i.val∈({0,4,5,9}:Finset ℕ) then 2 else 1

theorem total : ∑ i,weight i=15 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem capacity : ∀ T : Finset (Fin 11), (∀ i∈T, ∀ j∈T, cert i j=none) →
    (∑ i∈T, weight i) ≤ 2 := by decide

theorem some_same (c : Fin 11 → Fin 7) : ∃ i j, c i=c j ∧ (cert i j).isSome := by
  by_contra! hn
  have bound (k : Fin 7) : (∑ i ∈ univ.filter (fun i => c i=k),weight i) ≤ 2 := by
    apply capacity
    intro i hi j hj
    obtain ⟨_,h₁⟩ := mem_filter.mp hi
    obtain ⟨_,h₂⟩ := mem_filter.mp hj
    simpa using hn i j (h₁.trans h₂.symm)
  have h := sum_le_sum (s:=univ) (fun k _ => bound k)
  rw [sum_fiberwise,total] at h
  norm_num at h

theorem realized {i j : Fin 11} (he : (cert i j).isSome) {r : ℝ}
    (hl : 16*500^2 ≤ r) (hr : r ≤ 35*500^2) :
    ∃ x y : Dot ℝ, inside (500:ℝ) (tile i) x ∧ inside (500:ℝ) (tile j) y ∧ distSq x y=r := by
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp he
  have h := checked i j
  rw [hw] at h
  have hv : valid4 i j w := of_decide_eq_true h
  obtain ⟨a,b,c,d,e,f⟩ := hv
  apply distance_interval (inside_cast _ _ _ a) (inside_cast _ _ _ b)
    (inside_cast _ _ _ c) (inside_cast _ _ _ d)
  · apply le_trans _ hl
    dsimp [distSq,realDot] at *; exact_mod_cast e.le
  · apply le_trans hr
    dsimp [distSq,realDot] at *; exact_mod_cast f.le

theorem no_seven (c : Tile → Fin 7) {D : ℝ} (hD : 0 < D) (small : 16*D^2 ≤ 1)
    (large : 1 ≤ 35*D^2) :
    ∃ i j : Tile, c i=c j ∧ ∃ x y : Dot ℝ, inside D i x ∧ inside D j y ∧ distSq x y=1 := by
  obtain ⟨i,j,hcol,he⟩ := some_same fun v => c (tile v)
  let r := (500:ℝ)^2/D^2
  have hd : 0<D^2 := sq_pos_of_pos hD
  have hlo : 16*500^2 ≤ r := by dsimp [r]; rw [le_div_iff₀ hd]; nlinarith only [small]
  have hhi : r ≤ 35*500^2 := by dsimp [r]; rw [div_le_iff₀ hd]; nlinarith only [large]
  obtain ⟨x,y,hx,hy,eq⟩ := realized he hlo hhi
  let a := D/500
  have ha : 0<a := by dsimp [a]; positivity
  have e : a*500=D := by dsimp [a]; ring
  refine ⟨tile i,tile j,hcol,stretch a x,stretch a y,e ▸ inside_stretch ha hx,e ▸ inside_stretch ha hy,?_⟩
  rw [dist_stretch,eq]; dsimp [r,a]; field_simp

#print axioms checked
#print axioms capacity
#print axioms no_seven
end CairoObstruction
