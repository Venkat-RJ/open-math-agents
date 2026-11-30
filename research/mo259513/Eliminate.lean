import Mathlib

open Finset

namespace PolyLattice

structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ
  deriving DecidableEq

def accepts {n : ℕ} (r : Row n) (p : Fin n → ℚ) : Prop :=
  ∑ i, r.coeff i * p i ≤ r.rhs

instance {n} (r : Row n) (p : Fin n → ℚ) : Decidable (accepts r p) := inferInstanceAs (Decidable (_ ≤ _))

def feasible {n : ℕ} (S : Finset (Row n)) (p : Fin n → ℚ) : Prop :=
  ∀ r ∈ S, accepts r p

instance {n} (S : Finset (Row n)) (p : Fin n → ℚ) : Decidable (feasible S p) :=
  inferInstanceAs (Decidable (∀ r ∈ S, accepts r p))

def tailRow {n} (r : Row (n+1)) : Row n := ⟨fun i => r.coeff i.succ,r.rhs⟩

def leftSide {n} (r : Row (n+1)) (x : Fin n → ℚ) : ℚ := ∑ i, r.coeff i.succ * x i

def bound {n} (r : Row (n+1)) (x : Fin n → ℚ) : ℚ := (r.rhs - leftSide r x) / r.coeff 0

def paired {n} (l u : Row (n+1)) : Row n :=
  ⟨fun i => u.coeff i.succ / u.coeff 0 - l.coeff i.succ / l.coeff 0,
    u.rhs/u.coeff 0 - l.rhs/l.coeff 0⟩

theorem paired_iff {n} (l u : Row (n+1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  simp only [accepts, paired, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div, bound, leftSide, sub_div]
  constructor <;> intro h <;> linarith

theorem accepts_head {n} (r : Row (n+1)) (x : Fin n → ℚ) (t : ℚ) :
    accepts r (Fin.cons t x) ↔ r.coeff 0 * t + leftSide r x ≤ r.rhs := by
  simp [accepts, leftSide, Fin.sum_univ_succ]

def lowers {n} (S : Finset (Row (n+1))) := S.filter fun r => r.coeff 0 < 0

def uppers {n} (S : Finset (Row (n+1))) := S.filter fun r => 0 < r.coeff 0

def projection {n} (S : Finset (Row (n+1))) : Finset (Row n) :=
  ((S.filter fun r => r.coeff 0 = 0).image tailRow) ∪
  (((lowers S) ×ˢ (uppers S)).image fun q => paired q.1 q.2)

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

def hasRational : (n : ℕ) → Finset (Row n) → Bool
  | 0, S => decide (feasible S (fun _ => 0))
  | n+1, S => hasRational n (projection S)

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

#print axioms hasRational_iff

end PolyLattice
