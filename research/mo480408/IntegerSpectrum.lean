import Coarse
import Spectrum

namespace DifferenceGaps
open Finset

def residues (M : ℕ) (S : Finset ℤ) : Finset (ZMod M) := S.image (fun s : ℤ => (s : ZMod M))

theorem small_multiple {x m : ℤ} (hd : m ∣ x) (hl : -m < x) (hr : x < m) : x=0 := by
  obtain ⟨q,rfl⟩ := hd
  have hm : 0 ≤ m := by omega
  by_cases h : q=0
  · simp [h]
  by_cases hq : 0 < q
  · have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) hm
    omega
  · have := mul_le_mul_of_nonneg_left (by omega : q ≤  -1) hm
    omega

theorem residues_card {M : ℕ} (S : Finset ℤ) (hr : ∀ s ∈ S, 0 ≤ s ∧ s < (M:ℤ)) :
    (residues M S).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y M).mp he
  have := hr x hx
  have := hr y hy
  have := small_multiple hd (by omega) (by omega)
  omega

theorem lift_quad {M : ℕ} [NeZero M] {S B : Finset ℤ}
    (p : ↥(residues M S) × ↥(residues M S) × ↥(residues M S) × ↥(residues M B)) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ u ∈ B, quad p=((a+b+c+u:ℤ):ZMod M) := by
  obtain ⟨a,ha,ea⟩ := (mem_image (f:=fun s : ℤ => (s : ZMod M))).mp p.1.property
  obtain ⟨b,hb,eb⟩ := (mem_image (f:=fun s : ℤ => (s : ZMod M))).mp p.2.1.property
  obtain ⟨c,hc,ec⟩ := (mem_image (f:=fun s : ℤ => (s : ZMod M))).mp p.2.2.1.property
  obtain ⟨u,hu,eu⟩ := (mem_image (f:=fun s : ℤ => (s : ZMod M))).mp p.2.2.2.property
  refine ⟨a,ha,b,hb,c,hc,u,hu,?_⟩
  simp only [quad,←ea,←eb,←ec,←eu,Int.cast_add]
  abel

/-- An integer gap in 3S-3S forces simultaneous large Fourier coefficients
of S and [0,h-1] with a negative phase at the center of the gap. -/
theorem integer_witness {M : ℕ} [NeZero M] {N h t : ℤ} (S : Finset ℤ)
    (hs : 0 < S.card) (hc : S.card < M) (hr : ∀ s ∈ S, 1 ≤ s ∧ s ≤ N)
    (hsize : 5*N < (M:ℤ)) (hh : 1 ≤ h) (ht : h ≤ t ∧ t+h-1 ≤ N)
    (hg : avoids (tripleDiff (↑S)) (t-h+1) (t+h-1)) :
    ∃ k : ZMod M, k ≠ 0 ∧ (S.card:ℝ)^5*(h:ℝ)^2  ≤  ((M:ℝ)-S.card) *
        (power (residues M S) k ^ 2 * power (residues M (Icc 0 (h-1))) k *
          -(ZMod.stdAddChar (-((t:ZMod M)*k))).re) := by
  let B : Finset ℤ := Icc 0 (h-1)
  have ca := residues_card (M:=M) S fun x hx => by have := hr x hx; constructor <;> omega
  have cb := residues_card (M:=M) B fun x hx => by
    obtain ⟨l,u⟩ := mem_Icc.mp hx; dsimp [B] at *; constructor <;> omega
  have bh : (B.card:ℤ)=h := by dsimp [B]; rw [Int.card_Icc]; omega
  have bh' : (B.card:ℝ)=(h:ℝ) := by exact_mod_cast bh
  have noWrap (p q : residues M S × residues M S × residues M S × residues M B) :
      quad p-quad q ≠ (t:ZMod M) := by
    obtain ⟨a,ha,b,hb,c,hc',u,hu,ep⟩ := lift_quad p
    obtain ⟨d,hd,e,he,f,hf,v,hv,eq⟩ := lift_quad q
    have ha' := hr a ha; have hb' := hr b hb; have hcc := hr c hc'
    have hd' := hr d hd; have he' := hr e he; have hf' := hr f hf
    obtain ⟨uu,uu'⟩ := mem_Icc.mp hu; obtain ⟨vv,vv'⟩ := mem_Icc.mp hv
    intro same
    rw [ep,eq,←Int.cast_sub] at same
    have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp same
    have heq := small_multiple dv (by omega) (by omega)
    have hdif : a+b+c-d-e-f  ∈  tripleDiff (↑S) := ⟨a,ha,b,hb,c,hc',d,hd,e,he,f,hf,rfl⟩
    rcases hg _ hdif with hh'|hh' <;> omega
  have w := spectral_witness (residues M S) (residues M B) (t:ZMod M)
    (by rwa [ca]) (by rwa [ca]) noWrap
  simpa only [ca,cb,bh',B] using w

#print axioms integer_witness
end DifferenceGaps
