import Scale

namespace DifferenceGaps
open Finset Complex

theorem factors {r x y z : ℝ} (hr : 0<r) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hz : z≤1) (h : r≤x*y*z) : r≤x ∧ r≤y ∧ r≤z := by
  have hz' : 0≤z := by
    by_contra! hn; have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1 hy.1) hn.le; linarith
  have xy := mul_le_of_le_one_right hx.1 hy.2
  have xy' := mul_le_of_le_one_left hy.1 hx.2
  have xyz := mul_le_of_le_one_right (mul_nonneg hx.1 hy.1) hz
  exact ⟨h.trans (xyz.trans xy), h.trans (xyz.trans xy'),
    h.trans (mul_le_of_le_one_left hz' (xy.trans hx.2))⟩

/-- All three estimates hold at the same nonzero cyclic frequency. -/
theorem low_frequency {M : ℕ} [NeZero M] {N t : ℤ} {h : ℕ} (S : Finset ℤ)
    (hs : 0 < S.card) (hc : S.card < M) (hr : ∀ s ∈ S, 1 ≤ s ∧ s ≤ N)
    (hsize : 5*N < (M:ℤ)) (hh : 0 < h) (ht : (h:ℤ) ≤ t ∧ t+h-1 ≤ N)
    (hg : avoids (tripleDiff (↑S)) (t-h+1) (t+h-1)) :
    let r : ℝ := (S.card:ℝ)/((M:ℝ)-S.card)
    ∃ k : ZMod M, k ≠ 0 ∧
      r ≤ (power (residues M S) k/(S.card:ℝ)^2)^2 ∧
      r ≤ -(ZMod.stdAddChar (-((t:ZMod M)*k))).re ∧
      4*r*(h:ℝ)^2*(frequencyDistance k)^2 ≤ 1 := by
  dsimp only
  let s : ℝ := S.card
  let d : ℝ := M-s
  let r := s/d
  let A := residues M S
  let B := residues M (Icc (0:ℤ) ((h:ℤ)-1))
  have hs' : 0<s := by dsimp [s]; exact_mod_cast hs
  have hd : 0<d := by dsimp [d,s]; exact sub_pos.mpr (by exact_mod_cast hc)
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have rpos : 0<r := div_pos hs' hd
  obtain ⟨k,hk,kw⟩ := integer_witness (M:=M) S hs hc hr hsize (by omega : (1:ℤ)≤h) ht hg
  let x := (power A k/s^2)^2
  let y := power B k/(h:ℝ)^2
  let z := -(ZMod.stdAddChar (-((t:ZMod M)*k))).re
  have ca : (A.card:ℝ)=s := by
    dsimp [A,s]; rw [residues_card]; intro a ha; have := hr a ha; constructor <;> omega
  have cb : (B.card:ℝ)=(h:ℝ) := by
    have e : B.card=h := by
      dsimp [B]; rw [residues_card,Int.card_Icc] <;> first | omega | (intro a ha; obtain ⟨l,u⟩ := mem_Icc.mp ha; constructor <;> omega)
    exact_mod_cast e
  have xn : 0 ≤ power A k/s^2 := div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  have xu : power A k/s^2 ≤ 1 := by
    rw [div_le_one (by positivity)]; simpa only [←ca] using power_le_card A k
  have yu : y ≤ 1 := by
    rw [show y=power B k/(h:ℝ)^2 by rfl,div_le_one (by positivity)]
    simpa only [←cb] using power_le_card B k
  have zu : z ≤ 1 := by
    have e := (abs_le.mp (Complex.abs_re_le_norm (ZMod.stdAddChar (-((t:ZMod M)*k))))).1
    rw [norm_char] at e; dsimp [z]; linarith
  have ranked : r ≤ x*y*z := by
    dsimp [x,y,z,r]
    field_simp [hd.ne',hs'.ne',hh'.ne']
    push_cast at kw
    change s^5*(h:ℝ)^2 ≤ d*(power A k^2*power B k*z) at kw
    dsimp [z] at kw
    nlinarith only [kw]
  have ⟨hx,hy,hz⟩ := factors (x:=x) (y:=y) (z:=z) rpos ⟨sq_nonneg _, by change (power A k/s^2)^2 ≤ 1; nlinarith [mul_nonneg xn (sub_nonneg.mpr xu)]⟩
    ⟨div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _),yu⟩ zu ranked
  refine ⟨k,hk,hx,hz,?_⟩
  have ylower : r*(h:ℝ)^2 ≤ power B k := (le_div_iff₀ (by positivity)).mp hy
  have chord := interval_chord (M:=M) (h:=h) (by omega) k
  have freq := chord_distance k
  have fnn : 0≤frequencyDistance k := by
    have hm : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    dsimp [frequencyDistance]; apply le_min (by positivity)
    have := (div_le_one hm).mpr (show (k.val:ℝ) ≤ M by exact_mod_cast (ZMod.val_lt k).le)
    linarith
  have product := mul_le_mul_of_nonneg_right ylower (sq_nonneg ‖ZMod.stdAddChar k-1‖)
  have squared : (4*frequencyDistance k)^2 ≤ ‖ZMod.stdAddChar k-1‖^2 := by
    gcongr
  have next := mul_le_mul_of_nonneg_left squared (mul_nonneg rpos.le (sq_nonneg (h:ℝ)))
  change power B k * _ ≤ 4 at chord
  change 4*r*(h:ℝ)^2*frequencyDistance k^2 ≤ 1
  nlinarith only [next,product,chord]

#print axioms low_frequency
end DifferenceGaps
