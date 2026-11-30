import OMAStatements.S_mo_480408
import Mathlib

/-!
# Gaps in sumsets and difference sets

Source: https://mathoverflow.net/questions/480408/gaps-in-sumsets-and-difference-sets
Credit: @Venkat-RJ

For part (a), rounding to blocks gives a quantitative covering theorem, and an
integer gap forces a large Fourier coefficient at a low frequency with negative
phase at the gap center. For part (b) with finitely many generators, we classify
the gaps at a chosen resolution after removing the small generators. We also
determine the largest spacing on the whole span. These are structural answers
to an open-ended question. The remaining large generator sums may be complex.
-/

namespace OMA.S_mo_480408.Verification

section
theorem decompose (m x : ℤ) (hm : m > 0) :
    0 ≤ x-m*(x/m) ∧ x-m*(x/m) ≤ m-1 := by
  have he := Int.emod_add_mul_ediv x m
  have hn := Int.emod_nonneg x (by omega : m ≠ 0)
  have ht := Int.emod_lt_of_pos x hm
  omega

theorem quotient_close {m : ℤ} (hm : m > 0) (S : Set ℤ) (x : ℤ) (hx : x∈tripleDiff S) :
    ∃ q∈tripleDiff (bins m S), -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩ := hx
  refine ⟨a/m+b/m+c/m-d/m-e/m-f/m,
    ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,_,⟨e,he,rfl⟩,_,⟨f,hf,rfl⟩,rfl⟩,?_⟩
  have eqa := decompose m a hm; have eqb := decompose m b hm; have eqc := decompose m c hm
  have eqd := decompose m d hm; have eqe := decompose m e hm; have eqf := decompose m f hm
  constructor <;> linarith

theorem lift_close {m : ℤ} (hm : m > 0) (S : Set ℤ) (q : ℤ) (hq : q∈tripleDiff (bins m S)) :
    ∃ x∈tripleDiff S, -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1) := by
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,_,⟨e,he,rfl⟩,_,⟨f,hf,rfl⟩,rfl⟩ := hq
  refine ⟨a+b+c-d-e-f,⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩,?_⟩
  have eqa := decompose m a hm; have eqb := decompose m b hm; have eqc := decompose m c hm
  have eqd := decompose m d hm; have eqe := decompose m e hm; have eqf := decompose m f hm
  constructor <;> linarith

theorem bins_paved (m : ℤ) (S : Set ℤ) : bins m (paved m S) = bins m S := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩; exact hx
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,⟨x,hx,rfl⟩,rfl⟩

theorem cover_preserves_gap {m a b : ℤ} (hm : m > 0) (S : Set ℤ) (hgap : avoids (tripleDiff S) a b) :
    S ⊆ paved m S ∧ avoids (tripleDiff (paved m S)) (a+6*(m-1)) (b-6*(m-1)) := by
  refine ⟨fun x hx => ⟨x,hx,rfl⟩,?_⟩
  intro x hx
  obtain ⟨q,hq,hlo,hhi⟩ := quotient_close hm (paved m S) x hx
  rw [bins_paved] at hq
  obtain ⟨z,hz,hl,hh⟩ := lift_close hm S q hq
  rcases hgap z hz with h|h <;> omega

theorem missing_coarse {m a b : ℤ} (hm : m > 0) {S : Set ℤ} (hgap : avoids (tripleDiff S) a b)
    (q : ℤ) (low : a+3*(m-1) ≤ m*q) (high : m*q ≤ b-3*(m-1)) : q∉tripleDiff (bins m S) := by
  intro hq
  obtain ⟨z,hz,hlo,hhi⟩ := lift_close hm S q hq
  rcases hgap z hz with h|h <;> omega

theorem split_three {w z : ℤ} (hw : 0 ≤ w) (hz : 0 ≤ z ∧ z ≤ 3*w) :
    ∃ a b c : ℤ, (0 ≤ a ∧ a ≤ w) ∧ (0 ≤ b ∧ b ≤ w) ∧ (0 ≤ c ∧ c ≤ w) ∧ z=a+b+c := by
  refine ⟨min z w,min (z-min z w) w,z-min z w-min (z-min z w) w,?_⟩
  omega

theorem block_mem {S : Set ℤ} {m q r : ℤ} (hm : m > 0) (hq : q∈bins m S)
    (hr : 0 ≤ r ∧ r < m) : m*q+r ∈ paved m S := by
  change (m*q+r)/m ∈ bins m S
  rw [Int.mul_add_ediv_left _ _ (by omega : m≠0),Int.ediv_eq_zero_of_lt hr.1 hr.2,add_zero]
  exact hq

theorem paved_exact {m : ℤ} (hm : m > 0) (S : Set ℤ) (x : ℤ) :
    x∈tripleDiff (paved m S) ↔ ∃ q∈tripleDiff (bins m S), -(3*(m-1)) ≤ x-m*q ∧ x-m*q ≤ 3*(m-1) := by
  constructor
  · intro h; simpa only [bins_paved] using quotient_close hm (paved m S) x h
  · rintro ⟨q,⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,rfl⟩,hl,hh⟩
    let z := x-m*(a+b+c-d-e-f)
    have hp : 0 ≤ max z 0 ∧ max z 0 ≤ 3*(m-1) := by dsimp [z]; omega
    have hn : 0 ≤ max (-z) 0 ∧ max (-z) 0 ≤ 3*(m-1) := by dsimp [z]; omega
    obtain ⟨i,j,k,hi,hj,hk,hs⟩ := split_three (by omega) hp
    obtain ⟨u,v,w,hu,hv,hw,ht⟩ := split_three (by omega) hn
    have hz : z=i+j+k-u-v-w := by omega
    refine ⟨_,block_mem hm ha (r:=i) (by omega),_,block_mem hm hb (r:=j) (by omega),
      _,block_mem hm hc (r:=k) (by omega),_,block_mem hm hd (r:=u) (by omega),
      _,block_mem hm he (r:=v) (by omega),_,block_mem hm hf (r:=w) (by omega),?_⟩
    dsimp [z] at hz
    linarith
end

section
theorem padded_plus (C S : Set ℤ) (L : ℤ) : padded (plus C S) L = plus C (padded S L) := by
  ext x
  constructor
  · rintro ⟨_,⟨c,hc,s,hs,rfl⟩,hlo,hhi⟩
    exact ⟨c,hc,x-c,⟨s,hs,by omega,by omega⟩,by omega⟩
  · rintro ⟨c,hc,_,⟨s,hs,hlo,hhi⟩,rfl⟩
    exact ⟨c+s,⟨c,hc,s,hs,rfl⟩,by omega,by omega⟩

theorem plus_assoc (A B C : Set ℤ) : plus A (plus B C) = plus (plus A B) C := by
  ext x
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,c,hc,by omega⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,b+c,⟨b,hb,c,hc,rfl⟩,by omega⟩

theorem signed_append (H U : List ℤ) : signed (H++U) = plus (signed H) (signed U) := by
  induction H with
  | nil =>
    ext x
    constructor
    · intro h; exact ⟨0,rfl,x,h,by omega⟩
    · rintro ⟨a,ha,b,hb,rfl⟩; have h : a=0 := ha; simpa [h] using hb
  | cons w H ih =>
    simp only [List.cons_append,signed,ih,plus_assoc]

theorem span_padded {L : ℤ} (_hL : 0 ≤ L) {U : List ℤ} (hr : regular L U) :
    padded (signed U) L = Set.Icc (-U.sum) (U.sum+L) := by
  induction U with
  | nil => ext x; simp [signed,padded]
  | cons w ws ih =>
    obtain ⟨hprev,hw,hover⟩ := hr
    simp only [signed,padded_plus,ih hprev,List.sum_cons]
    ext x
    constructor
    · rintro ⟨a,h,a',ha,rfl⟩
      obtain ⟨lo,hi⟩ := ha
      rcases h with rfl|rfl|rfl <;> exact ⟨by omega,by omega⟩
    · rintro ⟨hl,hh⟩
      by_cases hleft : x ≤ -w+ws.sum+L
      · exact ⟨-w,Or.inl rfl,x+w,⟨by omega,by omega⟩,by omega⟩
      by_cases hmiddle : x ≤ ws.sum+L
      · exact ⟨0,Or.inr (Or.inl rfl),x,⟨by omega,by omega⟩,by omega⟩
      exact ⟨w,Or.inr (Or.inr rfl),x-w,⟨by omega,by omega⟩,by omega⟩

theorem padding_test {S : Set ℤ} {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b) :
    avoids S a b ↔ avoids (padded S L) (a+L) b := by
  constructor
  · intro h x hx
    obtain ⟨s,hs,lo,hi⟩ := hx
    rcases h s hs with hh|hh <;> omega
  · intro h s hs
    by_contra hn
    have hx : max s (a+L)∈padded S L := ⟨s,hs,by omega,by omega⟩
    rcases h _ hx with hh|hh <;> omega

theorem interval_criterion {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b)
    (C : Set ℤ) {U : List ℤ} (hr : regular L U) :
    avoids (plus C (signed U)) a b ↔ ∀ c∈C, c+U.sum < a ∨ b < c-U.sum := by
  rw [padding_test hL hw,padded_plus,span_padded hL hr]
  constructor
  · intro h c hc
    by_contra hn
    have ht : (-U.sum) ≤ U.sum+L := by
      have hz (W : List ℤ) (hreg : regular L W) : 0 ≤ W.sum := by
        induction W with
        | nil => simp
        | cons w ws ih =>
          obtain ⟨hl,hw,_⟩ := hreg
          simp only [List.sum_cons]; have := ih hl; omega
      have := hz U hr; omega
    let x := max (a+L) (c-U.sum)
    have hx : x∈ plus C (Set.Icc (-U.sum) (U.sum+L)) := by
      refine ⟨c,hc,x-c,⟨?_,?_⟩,by omega⟩ <;> dsimp [x] <;> omega
    rcases h _ hx with hh|hh <;> dsimp [x] at hh <;> omega
  · intro h x hx
    obtain ⟨c,hc,t,⟨lo,hi⟩,rfl⟩ := hx
    rcases h c hc with hh|hh <;> omega

theorem signed_gap {L a b : ℤ} (hL : 0 ≤ L) (hw : a+L ≤ b)
    (H U : List ℤ) (hr : regular L U) :
    avoids (signed (H++U)) a b ↔ ∀ c∈signed H, c+U.sum < a ∨ b < c-U.sum := by
  rw [signed_append]
  exact interval_criterion hL hw _ hr
end

section
def unsigned (U : List ℤ) : Set ℤ := {x | x-U.sum ∈ signed U}

theorem unsigned_cons (w : ℤ) (U : List ℤ) (x : ℤ) :
    x ∈ unsigned (w::U) ↔ x∈unsigned U ∨ x-w∈unsigned U ∨ x-2*w∈unsigned U := by
  change (∃ a∈choices w, ∃ b∈signed U, x-(w+U.sum)=a+b) ↔ _
  constructor
  · rintro ⟨a,h,b,hb,he⟩
    rcases h with ha|ha|ha <;> rw [ha] at he
    · left; change x-U.sum∈signed U; convert hb using 1; omega
    · right; left; change x-w-U.sum∈signed U; convert hb using 1; omega
    · right; right; change x-2*w-U.sum∈signed U; convert hb using 1; omega
  · rintro (h|h|h)
    · exact ⟨-w,Or.inl rfl,_,h,by omega⟩
    · exact ⟨0,Or.inr (Or.inl rfl),_,h,by omega⟩
    · exact ⟨w,Or.inr (Or.inr rfl),_,h,by omega⟩

theorem unsigned_bounds {U : List ℤ} (hn : ∀ w∈U, 0≤w) {x : ℤ} (hx : x∈unsigned U) :
    0 ≤ x ∧ x ≤ 2*U.sum := by
  induction U generalizing x with
  | nil => have h : x-0=0 := hx; simp only [List.sum_nil]; omega
  | cons w U ih =>
    have hw := hn w (by simp)
    have hu : ∀ z∈U, 0≤z := fun z hz => hn z (by simp [hz])
    rw [unsigned_cons] at hx
    simp only [List.sum_cons]
    rcases hx with h|h|h <;> have := ih hu h <;> omega

theorem sum_nonneg {U : List ℤ} (hn : ∀ w∈U, 0≤w) : 0 ≤ U.sum := by
  induction U with
  | nil => simp
  | cons w U ih =>
    have hw := hn w (by simp)
    have ht := ih fun z hz => hn z (by simp [hz])
    simp only [List.sum_cons]; omega

theorem obstruction {U : List ℤ} {L cap : ℤ} (hL : 0≤L)
    (hd : U.Pairwise (fun a b => b≤a)) (hn : ∀ w∈U, 0≤w)
    (hc : ∀ w∈U, w≤cap) (hfail : ¬regular L U) :
    ∃ x, 0≤x ∧ x<cap ∧ x≤2*U.sum+L ∧ x∉padded (unsigned U) L := by
  induction U generalizing cap with
  | nil => exact False.elim (hfail trivial)
  | cons w U ih =>
    have hw := hn w (by simp)
    have hcap := hc w (by simp)
    have hu : ∀ z∈U, 0≤z := fun z hz => hn z (by simp [hz])
    have ht := sum_nonneg hu
    have hp := List.pairwise_cons.mp hd
    have excluded (x : ℤ) (hlt : x<w) (miss : x∉padded (unsigned U) L) :
        x∉padded (unsigned (w::U)) L := by
      rintro ⟨s,hs,lo,hi⟩
      rw [unsigned_cons] at hs
      rcases hs with h|h|h
      · exact miss ⟨s,h,lo,hi⟩
      · have := unsigned_bounds hu h; omega
      · have := unsigned_bounds hu h; omega
    simp only [List.sum_cons]
    by_cases hr : regular L U
    · have hlt : 2*U.sum+L+1<w := by
        by_contra! h; exact hfail ⟨hr,hw,h⟩
      refine ⟨2*U.sum+L+1,by omega,by omega,by omega,excluded _ hlt ?_⟩
      rintro ⟨s,hs,lo,hi⟩
      have := unsigned_bounds hu hs; omega
    · obtain ⟨x,hx,hl,hb,hm⟩ := ih hp.2 hu hp.1 hr
      exact ⟨x,hx,by omega,by omega,excluded _ hl hm⟩

theorem unsigned_translate (U : List ℤ) (x L : ℤ) :
    x∈padded (unsigned U) L ↔ x-U.sum∈padded (signed U) L := by
  constructor
  · rintro ⟨s,hs,lo,hi⟩; exact ⟨s-U.sum,hs,by omega,by omega⟩
  · rintro ⟨s,hs,lo,hi⟩
    refine ⟨s+U.sum,?_,by omega,by omega⟩
    change s+U.sum-U.sum∈signed U; simpa using hs

theorem regular_iff_no_gaps {U : List ℤ} {L : ℤ} (hL : 0≤L)
    (hd : U.Pairwise (fun a b => b≤a)) (hn : ∀ w∈U, 0≤w) :
    regular L U ↔ padded (signed U) L = Set.Icc (-U.sum) (U.sum+L) := by
  constructor
  · exact span_padded hL
  · intro he
    by_contra hf
    have hcap : ∀ w∈U, w≤U.sum := by
      intro w hw; exact List.single_le_sum hn w hw
    obtain ⟨x,hx,_,hb,hm⟩ := obstruction hL hd hn hcap hf
    apply hm
    rw [unsigned_translate,he]
    constructor <;> omega

theorem spacing_condition {U : List ℤ} {L : ℤ} (hL : 0≤L) (hn : ∀ w∈U, 0≤w) :
    regular L U ↔ maxSpacing U ≤ L+1 := by
  induction U with
  | nil => change True ↔ (0:ℤ)≤L+1; exact ⟨fun _ => by omega, fun _ => trivial⟩
  | cons w U ih =>
    have hw := hn w (by simp)
    have hu : ∀ z∈U, 0≤z := fun z hz => hn z (by simp [hz])
    simp only [regular,maxSpacing,max_le_iff,ih hu]
    omega

theorem exact_spacing {U : List ℤ} {L : ℤ} (hL : 0≤L)
    (hd : U.Pairwise (fun a b => b≤a)) (hn : ∀ w∈U, 0≤w) :
    padded (signed U) L = Set.Icc (-U.sum) (U.sum+L) ↔ maxSpacing U ≤ L+1 := by
  rw [← regular_iff_no_gaps hL hd hn,spacing_condition hL hn]
end

section
open Finset Complex
open scoped ComplexConjugate

variable {M : ℕ} [NeZero M]
variable {I J : Type*} [Fintype I] [Fintype J]

theorem orthogonal (z : ZMod M) :
    ∑ k, ZMod.stdAddChar (z*k) = if z=0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h,AddChar.map_zero_eq_one,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

theorem char_neg (z : ZMod M) : ZMod.stdAddChar (-z) = conj (ZMod.stdAddChar z) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem corr_at (f : I → ZMod M) (k t : ZMod M) :
    (Complex.normSq (amp f k) : ℂ)*ZMod.stdAddChar (-(t*k)) =
      ∑ i, ∑ j, ZMod.stdAddChar ((f i-f j-t)*k) := by
  rw [← Complex.mul_conj]
  simp only [amp,map_sum,sum_mul,mul_sum,sub_eq_add_neg,add_mul,neg_mul,AddChar.map_add_eq_mul,char_neg]
  rw [sum_comm]
  
theorem corr_count (f : I → ZMod M) (t : ZMod M) :
    ∑ k, (Complex.normSq (amp f k) : ℂ)*ZMod.stdAddChar (-(t*k)) =
    ∑ i, ∑ j, if f i-f j-t=0 then (M:ℂ) else 0 := by
  simp_rw [corr_at]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [orthogonal]

theorem parseval (f : I → ZMod M) (hi : Function.Injective f) :
    ∑ k, Complex.normSq (amp f k) = (Fintype.card I:ℝ)*M := by
  classical
  have iden (i j : I) : f i-f j-0=0 ↔ j=i := by
    rw [sub_zero,sub_eq_zero,hi.eq_iff,eq_comm]
  have h := corr_count f 0
  simp only [zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one,iden,sum_ite_eq',mem_univ,
    if_true,sum_const,card_univ,nsmul_eq_mul] at h
  have hr := congrArg Complex.re h
  simpa [Complex.re_sum] using hr

theorem empty_corr (f : I → ZMod M) (t : ZMod M) (hg : ∀ i j, f i-f j ≠ t) :
    ∑ k, Complex.normSq (amp f k) * (ZMod.stdAddChar (-(t*k))).re = 0 := by
  have hn (i j : I) : f i-f j-t ≠ 0 := sub_ne_zero.mpr (hg i j)
  have h := congrArg Complex.re (corr_count f t)
  simpa [Complex.re_sum,hn,Complex.mul_re] using h

theorem amp_prod (f : I → ZMod M) (g : J → ZMod M) (k : ZMod M) :
    amp (fun p : I×J => f p.1 + g p.2) k = amp f k * amp g k := by
  simp only [amp,Fintype.sum_prod_type,add_mul,AddChar.map_add_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]

noncomputable def quad {A B : Finset (ZMod M)} (p : A × A × A × B) : ZMod M :=
  p.1.val + (p.2.1.val + (p.2.2.1.val + p.2.2.2.val))

theorem amp_quad (A B : Finset (ZMod M)) (k : ZMod M) :
    amp (quad (A:=A) (B:=B)) k = amp ((↑) : A → ZMod M) k ^ 3 * amp ((↑) : B → ZMod M) k := by
  unfold quad
  let f : A → ZMod M := Subtype.val
  let g : B → ZMod M := Subtype.val
  let v : A×B → ZMod M := fun p => f p.1+g p.2
  let u : A×A×B → ZMod M := fun p => f p.1+v p.2
  change amp (fun p : A×A×A×B => f p.1+u p.2) k = _
  rw [amp_prod f u,show amp u k = _ from amp_prod f v k,show amp v k = _ from amp_prod f g k]
  dsimp [f,g]
  ring

theorem spectral_zero (A B : Finset (ZMod M)) (t : ZMod M)
    (hg : ∀ i j : A×A×A×B, quad i-quad j≠t) :
    ∑ k, (power A k)^3 * power B k * (ZMod.stdAddChar (-(t*k))).re = 0 := by
  have h := empty_corr (quad (A:=A) (B:=B)) t hg
  simpa only [amp_quad,map_mul,map_pow,power] using h

theorem power_zero (A : Finset (ZMod M)) : power A 0 = (A.card:ℝ)^2 := by
  simp [power,amp,AddChar.map_zero_eq_one,Complex.normSq_apply,pow_two]

theorem spectral_witness (A B : Finset (ZMod M)) (t : ZMod M)
    (ha : 0 < A.card) (hd : A.card < M)
    (hg : ∀ i j : A×A×A×B, quad i-quad j≠t) :
    ∃ k : ZMod M, k≠0 ∧
      (A.card:ℝ)^5*(B.card:ℝ)^2 ≤ ((M:ℝ)-A.card) *
        ((power A k)^2*power B k * -(ZMod.stdAddChar (-(t*k))).re) := by
  classical
  let E := (univ : Finset (ZMod M)).erase 0
  let score (k : ZMod M) := (power A k)^2 * power B k * -(ZMod.stdAddChar (-(t*k))).re
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast ha
  have hD : (A.card:ℝ) < M := by exact_mod_cast hd
  have mass : ∑ k ∈ E, power A k = (A.card:ℝ)*((M:ℝ)-A.card) := by
    have hall := parseval ((↑) : A → ZMod M) Subtype.val_injective
    change ∑ k, power A k = (Fintype.card A:ℝ)*M at hall
    rw [Fintype.card_coe] at hall
    have hs := sum_erase_add (s:=univ) (f:=power A) (mem_univ (0 : ZMod M))
    rw [power_zero] at hs
    change ∑ k ∈ E, power A k + _ = _ at hs
    nlinarith
  have hE : E.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at mass
    nlinarith [mul_pos hA (sub_pos.mpr hD)]
  obtain ⟨k,hk,hm⟩ := E.exists_max_image score hE
  refine ⟨k,(mem_erase.mp hk).1,?_⟩
  have cz := spectral_zero A B t hg
  have split := sum_erase_add (s:=univ)
    (f:=fun j => (power A j)^3*power B j*(ZMod.stdAddChar (-(t*j))).re) (mem_univ (0:ZMod M))
  rw [cz] at split
  simp only [power_zero,mul_zero,neg_zero,AddChar.map_zero_eq_one,Complex.one_re,mul_one] at split
  have eqn : ∑ j ∈ E, power A j * score j = (A.card:ℝ)^6*(B.card:ℝ)^2 := by
    calc
      _ = -(∑ j ∈ E,(power A j)^3*power B j*(ZMod.stdAddChar (-(t*j))).re) := by
        rw [←sum_neg_distrib]; apply sum_congr rfl; intro j _; dsimp [score]; ring
      _ = _ := by dsimp [E]; linarith
  have hle : ∑ j ∈ E, power A j * score j ≤ (∑ j ∈ E, power A j) * score k := by
    rw [sum_mul]; apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hm j hj) (Complex.normSq_nonneg _)
  rw [eqn,mass] at hle
  apply (le_of_mul_le_mul_left (a:= (A.card:ℝ)) _ hA)
  nlinarith only [hle]
end

section
open Finset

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
end

section
open Finset Complex

variable {M : ℕ} [NeZero M]

theorem norm_char (k : ZMod M) : ‖ZMod.stdAddChar k‖ = 1 := by
  exact Circle.norm_coe _

theorem power_le_card (A : Finset (ZMod M)) (k : ZMod M) : power A k ≤ (A.card:ℝ)^2 := by
  have h : ‖amp ((↑) : A → ZMod M) k‖ ≤ (A.card:ℝ) := by
    unfold amp
    calc
      _ ≤ ∑ i : A, ‖ZMod.stdAddChar (i.val*k)‖ := norm_sum_le _ _
      _ = _ := by simp
  rw [power,Complex.normSq_eq_norm_sq]
  gcongr

theorem interval_amp {h : ℕ} (hm : h ≤ M) (k : ZMod M) :
    amp ((↑) : residues M (Icc 0 ((h:ℤ)-1)) → ZMod M) k =
    ∑ j ∈ range h, ZMod.stdAddChar k ^ j := by
  rw [amp, sum_coe_sort _ (fun x : ZMod M => ZMod.stdAddChar (x*k))]
  symm
  apply sum_bij (fun (j : ℕ) _ => (j : ZMod M))
  · intro a ha
    refine mem_image.mpr ⟨(a:ℤ),mem_Icc.mpr ⟨by omega,?_⟩,by simp⟩
    have := mem_range.mp ha; omega
  · intro a ha b hb he
    have := (ZMod.natCast_eq_natCast_iff' a b M).mp he
    simpa [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp ha) hm),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hb) hm)] using this
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := (mem_image (f:=fun s : ℤ => (s : ZMod M))).mp hb
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    exact ⟨a.toNat,mem_range.mpr (by omega),by rw [←Int.cast_natCast,Int.toNat_of_nonneg l]⟩
  · intro a _
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

theorem interval_chord {h : ℕ} (hm : h ≤ M) (k : ZMod M) :
    power (residues M (Icc 0 ((h:ℤ)-1))) k * ‖ZMod.stdAddChar k-1‖^2 ≤ 4 := by
  let z := ZMod.stdAddChar k
  have hz : ‖z‖=1 := norm_char _
  have hb : ‖(∑ j ∈ range h,z^j)*(z-1)‖ ≤ 2 := by
    rw [geom_sum_mul]
    calc
      _ ≤ ‖z^h‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow,hz]; norm_num
  rw [norm_mul] at hb
  rw [power,Complex.normSq_eq_norm_sq,interval_amp hm]
  change ‖∑ j ∈ range h, z^j‖^2 * ‖z-1‖^2 ≤ 4
  nlinarith only [sq_nonneg (2 - ‖∑ j ∈ range h, z^j‖*‖z-1‖),
    mul_nonneg (show 0≤2-‖∑ j ∈ range h, z^j‖*‖z-1‖ by linarith)
      (show 0≤2+‖∑ j ∈ range h, z^j‖*‖z-1‖ by positivity)]

theorem chord_distance (k : ZMod M) : 4*frequencyDistance k ≤ ‖ZMod.stdAddChar k-1‖ := by
  let u := (k.val:ℝ)/M
  have hm : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
  have hu : 0≤u := by dsimp [u]; positivity
  have hu' : u≤1 := by dsimp [u]; rw [div_le_one hm]; exact_mod_cast (ZMod.val_lt k).le
  have hphase : (ZMod.stdAddChar k).re = Real.cos (2*(Real.pi*u)) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
    simp [u,mul_assoc]
  have hs : 0≤Real.sin (Real.pi*u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hlen : ‖ZMod.stdAddChar k-1‖=2*Real.sin (Real.pi*u) := by
    have eq := Complex.normSq_sub (ZMod.stdAddChar k) 1
    simp only [Complex.normSq_eq_norm_sq,norm_char,one_pow,map_one,mul_one,hphase,
      Real.cos_two_mul] at eq
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*u),norm_nonneg (ZMod.stdAddChar k-1)]
  rw [hlen]
  change 4*min u (1-u) ≤ _
  have half (v : ℝ) (hv : 0≤v) (hh : v≤1/2) : 2*v ≤ Real.sin (Real.pi*v) := by
    have temp := Real.mul_le_sin (x:=Real.pi*v) (by positivity) (by nlinarith [Real.pi_pos])
    convert temp using 1
    field_simp
  by_cases small : u≤1/2
  · rw [min_eq_left (by linarith)]
    linarith [half u hu small]
  · rw [min_eq_right (by linarith)]
    have e := half (1-u) (by linarith) (by linarith)
    rw [show Real.pi*(1-u)=Real.pi-(Real.pi*u) by ring,Real.sin_pi_sub] at e
    linarith
end

section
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
end

end OMA.S_mo_480408.Verification

theorem OMA.solution : type_of% @OMA.S_mo_480408.main := by
  exact ⟨@OMA.S_mo_480408.Verification.cover_preserves_gap,
    @OMA.S_mo_480408.Verification.paved_exact,
    @OMA.S_mo_480408.Verification.signed_gap,
    @OMA.S_mo_480408.Verification.exact_spacing,
    @OMA.S_mo_480408.Verification.low_frequency⟩
