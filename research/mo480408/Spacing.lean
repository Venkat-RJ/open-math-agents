import Signed

namespace DifferenceGaps

/-- Digits zero, one, and two give signed sums translated by the total weight. -/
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

/-- Exact maximum-spacing criterion for sorted nonnegative weights. Padding by
L fills the entire span exactly when every gap between successive sums is at most L+1. -/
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

def maxSpacing : List ℤ → ℤ
  | [] => 0
  | w::ws => max (w-2*ws.sum) (maxSpacing ws)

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

#print axioms obstruction
#print axioms regular_iff_no_gaps
#print axioms exact_spacing
end DifferenceGaps
