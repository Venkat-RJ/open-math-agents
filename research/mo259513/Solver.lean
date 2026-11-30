import Eliminate

open Finset

namespace PolyLattice

def rationallyBounded {n} (S : Finset (Row n)) : Prop :=
  ∃ R : ℕ, ∀ p, feasible S p → ∀ i, -(R : ℚ) ≤ p i ∧ p i ≤ R

def outside {n} (i : Fin n) (R : ℕ) (sign : ℚ) : Row n :=
  ⟨Pi.single i sign, -((R : ℚ)+1)⟩

theorem outside_iff {n} (i : Fin n) (R : ℕ) (s : ℚ) (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s * p i ≤ -((R : ℚ)+1) := by
  classical
  simp [accepts, outside, Pi.single_apply, ite_mul]

def fits {n} (S : Finset (Row n)) (R : ℕ) : Bool :=
  decide (∀ i : Fin n, hasRational n (insert (outside i R 1) S) = false ∧
    hasRational n (insert (outside i R (-1)) S) = false)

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

def radius {n} (S : Finset (Row n)) (hb : rationallyBounded S) : ℕ := Nat.find (fits_exists S hb)

def isSite {n} (S : Finset (Row n)) (p : Fin n → ℤ) : Prop := feasible S (fun j => p j)

instance {n} (S : Finset (Row n)) (p : Fin n → ℤ) : Decidable (isSite S p) :=
  inferInstanceAs (Decidable (feasible S _))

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

theorem radius_bounds {n} (S : Finset (Row n)) (hb : rationallyBounded S) {p : Fin n → ℤ}
    (hp : isSite S p) (i : Fin n) : -(radius S hb : ℤ) ≤ p i ∧ p i ≤ radius S hb :=
  fits_bounds S (radius S hb) (Nat.find_spec (fits_exists S hb)) hp i

def intRange (R : ℕ) : Finset ℤ :=
  (Finset.range (2*R+1)).image fun k : ℕ => (k : ℤ) - R

theorem intRange_spec (R : ℕ) (v : ℤ) : v ∈ intRange R ↔ -(R : ℤ) ≤ v ∧ v ≤ R := by
  simp only [intRange, mem_image, mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩; omega
  · rintro ⟨hl,hu⟩
    exact ⟨(v+R).toNat,by omega,by omega⟩

def box {n : ℕ} (R : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => intRange R

@[instance_reducible]
def siteFintype {n} (S : Finset (Row n)) (hb : rationallyBounded S) : Fintype {p // isSite S p} :=
  Fintype.subtype ((box (radius S hb)).filter (isSite S)) (by
    intro p
    rw [mem_filter]
    exact ⟨And.right,fun hp => ⟨Fintype.mem_piFinset.mpr (fun i => (intRange_spec _ _).mpr (radius_bounds S hb hp i)),hp⟩⟩)

def step {n} (p q : Fin n → ℤ) : Prop := ∃ i, (p i+1 = q i ∨ q i+1 = p i) ∧
  ∀ j, j ≠ i → p j = q j

def graph {n} (S : Finset (Row n)) : SimpleGraph {p // isSite S p} where
  Adj p q := step p.val q.val
  symm := by constructor; rintro a b ⟨i,h,rest⟩; exact ⟨i,h.symm,fun j hj => (rest j hj).symm⟩
  loopless := by constructor; intro a; rintro ⟨i,h,_⟩; rcases h with h|h <;> omega

instance {n} (S : Finset (Row n)) : DecidableRel (graph S).Adj := fun p q =>
  inferInstanceAs (Decidable (∃ i, (p.val i+1=q.val i ∨ q.val i+1=p.val i) ∧
    ∀ j, j ≠ i → p.val j = q.val j))

/-- Runs on the facet inequalities alone, using boundedness only as a termination proof. -/
def connected {n} (S : Finset (Row n)) (hb : rationallyBounded S) : Bool :=
  letI := siteFintype S hb
  decide (graph S).Preconnected

theorem connected_iff {n} (S : Finset (Row n)) (hb : rationallyBounded S) :
    connected S hb = true ↔ ∀ p q, (graph S).Reachable p q := by
  let _ := siteFintype S hb
  exact decide_eq_true_iff

#print axioms connected_iff

end PolyLattice
