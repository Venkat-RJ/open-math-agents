import OMAStatements.S_mo_259513
import Mathlib

/-!
# Lattice paths in polytopes

Source: https://mathoverflow.net/questions/259513
Credit: @Venkat-RJ

A bounded system of rational weak inequalities specifies a closed polytope.
A site is an integer point satisfying every inequality, and one step changes
exactly one coordinate by one. The source explicitly allows the standard
integer lattice. Bounds on rational points express boundedness for this
rational facet input. The universal condition includes empty and one-point sets.

This proposes a concrete algorithmic criterion. A finite cutoff trial tests
whether any rational point reaches the next integral coordinate beyond the box.
If so, the algorithm may try a larger box. Otherwise it returns whether the
finite lattice graph is pairwise connected. Correctness requires that some
cutoff succeeds and that every returned answer agrees with unrestricted paths.
-/

open Finset

namespace OMA.S_mo_259513.Verification

theorem paired_iff {n} (l u : Row (n+1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  simp only [accepts, paired, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div, bound, leftSide, sub_div]
  constructor <;> intro h <;> linarith

theorem accepts_head {n} (r : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) :
    accepts r (Fin.cons t x) ↔ r.coeff 0 * t + leftSide r x ≤ r.rhs := by
  simp [accepts, leftSide, Fin.sum_univ_succ]

theorem projection_spec {n} (S : Finset (Row (n+1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔
      (∀ r ∈ S, r.coeff 0 = 0 → accepts (tailRow r) x) ∧
      ∀ l ∈ lowers S, ∀ u ∈ uppers S, bound l x ≤ bound u x := by
  unfold feasible projection
  rw [Finset.forall_mem_union]
  constructor
  · rintro ⟨h0,hp⟩
    refine ⟨fun r hr hz => h0 _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hz⟩,rfl⟩),?_⟩
    intro l hl u hu
    exact (paired_iff l u x).mp (hp _ (mem_image.mpr ⟨(l,u),mem_product.mpr ⟨hl,hu⟩,rfl⟩))
  · rintro ⟨h0,hp⟩
    constructor
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      exact h0 r (mem_filter.mp hr).1 (mem_filter.mp hr).2
    · intro t ht
      obtain ⟨⟨l,u⟩,hr,rfl⟩ := mem_image.mp ht
      exact (paired_iff l u x).mpr (hp l (mem_product.mp hr).1 u (mem_product.mp hr).2)

theorem separator {α : Type*} (L U : Finset α) (f : α → ℚ)
    (h : ∀ l ∈ L, ∀ u ∈ U, f l ≤ f u) :
    ∃ t, (∀ l ∈ L, f l ≤ t) ∧ ∀ u ∈ U, t ≤ f u := by
  classical
  by_cases hL : L.Nonempty
  · obtain ⟨a,ha,maxa⟩ := L.exists_max_image f hL
    exact ⟨f a,maxa,h a ha⟩
  by_cases hU : U.Nonempty
  · obtain ⟨a,ha,mina⟩ := U.exists_min_image f hU
    exact ⟨f a,by simp [Finset.not_nonempty_iff_eq_empty.mp hL],mina⟩
  exact ⟨0,by simp [Finset.not_nonempty_iff_eq_empty.mp hL],
    by simp [Finset.not_nonempty_iff_eq_empty.mp hU]⟩

theorem lower_iff {n} (r : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) (h : r.coeff 0 < 0) :
    bound r x ≤ t ↔ accepts r (Fin.cons t x) := by
  rw [bound, div_le_iff_of_neg h, accepts_head]
  constructor <;> intro w <;> linarith

theorem upper_iff {n} (r : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) (h : 0 < r.coeff 0) :
    t ≤ bound r x ↔ accepts r (Fin.cons t x) := by
  rw [bound, le_div_iff₀ h, accepts_head]
  constructor <;> intro w <;> linarith

theorem zero_iff {n} (r : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) (h : r.coeff 0 = 0) :
    accepts (tailRow r) x ↔ accepts r (Fin.cons t x) := by
  rw [accepts_head, h, zero_mul,zero_add]
  rfl

theorem projection_iff {n} (S : Finset (Row (n+1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔ ∃ t, feasible S (Fin.cons t x) := by
  rw [projection_spec]
  constructor
  · rintro ⟨zeroRows,pairs⟩
    obtain ⟨t,lo,up⟩ := separator _ _ (fun r => bound r x) pairs
    refine ⟨t,fun r hr => ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with hn|hz|hp
    · exact (lower_iff r x t hn).mp (lo r (mem_filter.mpr ⟨hr,hn⟩))
    · exact (zero_iff r x t hz).mp (zeroRows r hr hz)
    · exact (upper_iff r x t hp).mp (up r (mem_filter.mpr ⟨hr,hp⟩))
  · rintro ⟨t,ht⟩
    refine ⟨fun r hr hz => (zero_iff r x t hz).mpr (ht r hr),?_⟩
    intro l hl u hu
    obtain ⟨hls,hln⟩ := mem_filter.mp hl
    obtain ⟨hus,hup⟩ := mem_filter.mp hu
    exact ((lower_iff l x t hln).mpr (ht l hls)).trans ((upper_iff u x t hup).mpr (ht u hus))

theorem hasRational_iff (n : ℕ) (S : Finset (Row n)) :
    hasRational n S = true ↔ ∃ x, feasible S x := by
  induction n with
  | zero =>
    simp only [hasRational, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨x,h⟩
      exact Subsingleton.elim x (fun _ => 0) ▸ h
  | succ n ih =>
    rw [hasRational, ih]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨t,ht⟩ := (projection_iff S x).mp h
      exact ⟨Fin.cons t x,ht⟩
    · rintro ⟨p,h⟩
      exact ⟨Fin.tail p,(projection_iff S _).mpr ⟨p 0,by simpa using h⟩⟩

theorem outside_iff {n} (i : Fin n) (R : ℕ) (s : ℚ) (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s * p i ≤ -((R : ℚ)+1) := by
  classical
  simp [accepts, outside, Pi.single_apply, ite_mul]

theorem no_outside {n} (S : Finset (Row n)) (i : Fin n) (R : ℕ) (s : ℚ) :
    hasRational n (insert (outside i R s) S) = false ↔
      ∀ p, feasible S p → ¬ (s * p i ≤ -((R : ℚ)+1)) := by
  rw [Bool.eq_false_iff]
  change (¬ hasRational n (insert (outside i R s) S) = true) ↔ _
  simp only [hasRational_iff, not_exists]
  constructor
  · intro h p hp ho
    apply h p
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact (outside_iff _ _ _ _).mpr ho
    · exact hp _ hr
  · intro h p hp
    exact h p (fun r hr => hp r (mem_insert_of_mem hr))
      ((outside_iff _ _ _ _).mp (hp _ (mem_insert_self _ _)))

theorem fits_exists {n} (S : Finset (Row n)) (hb : rationallyBounded S) :
    ∃ R, fits S R = true := by
  obtain ⟨R,h⟩ := hb
  refine ⟨R, ?_⟩
  simp only [fits, decide_eq_true_eq, no_outside]
  intro i
  constructor <;> intro p hp <;> obtain ⟨ha,hb⟩ := h p hp i <;> linarith

theorem fits_bounds {n} (S : Finset (Row n)) (R : ℕ) (hs : fits S R = true) {p : Fin n → ℤ}
    (hp : isSite S p) (i : Fin n) : -(R : ℤ) ≤ p i ∧ p i ≤ R := by
  rw [fits, decide_eq_true_eq] at hs
  have lower := (no_outside _ _ _ _).mp (hs i).1 (fun j => (p j : ℚ)) hp
  have upper := (no_outside _ _ _ _).mp (hs i).2 (fun j => (p j : ℚ)) hp
  change -(R : ℤ) ≤ p i ∧ p i ≤ R
  constructor
  · by_contra h; apply lower
    have h' : p i ≤ -((R : ℤ)+1) := by omega
    simpa using (show (p i : ℚ) ≤ -((R : ℚ)+1) by exact_mod_cast h')
  · by_contra h; apply upper
    have h' : (R : ℤ)+1 ≤ p i := by omega
    have : (R : ℚ)+1 ≤ (p i : ℚ) := by exact_mod_cast h'
    linarith

theorem intRange_spec (R : ℕ) (v : ℤ) : v ∈ intRange R ↔ -(R : ℤ) ≤ v ∧ v ≤ R := by
  simp only [intRange, mem_image, mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩; omega
  · rintro ⟨hl,hu⟩
    exact ⟨(v+R).toNat,by omega,by omega⟩

def cutoffIso {n} (S : Finset (Row n)) (R : ℕ) (h : fits S R = true) :
    smallGraph S R ≃g graph S where
  toFun := includeSmall S R
  invFun p := ⟨p.val,Fintype.mem_piFinset.mpr (fun i =>
    (intRange_spec _ _).mpr (fits_bounds S R h p.property i)),p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem trial_correct {n} (S : Finset (Row n)) (hb : rationallyBounded S) :
    (∃ R b, trial S R = some b) ∧ ∀ R b, trial S R = some b →
      (b = true ↔ ∀ p q, (graph S).Reachable p q) := by
  constructor
  · obtain ⟨R,hR⟩ := fits_exists S hb
    exact ⟨R,decide (smallGraph S R).Preconnected,by simp [trial,hR]⟩
  · intro R b h
    by_cases hR : fits S R = true
    · simp only [trial,hR,if_true,Option.some.injEq] at h
      rw [← h,decide_eq_true_eq]
      exact (cutoffIso S R hR).preconnected_iff
    · simp [trial,hR] at h

end OMA.S_mo_259513.Verification

theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  intro n S hb
  exact OMA.S_mo_259513.Verification.trial_correct S hb
