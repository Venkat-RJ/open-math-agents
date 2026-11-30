import Mathlib

/-!
Source: https://mathoverflow.net/questions/198280
Formalization: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/

namespace MO198280

/-- An enumeration of the cells of a fixed Young diagram, in (row,column) coordinates. -/
abbrev CellLayout (n : ℕ) := Fin n → ℕ × ℕ

/-- The labels 1 through n, zero-indexed in Lean, strictly increasing within rows and columns. -/
def standard {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ((c i).1 = (c j).1 ∧ (c i).2 < (c j).2) ∨
         ((c i).2 = (c j).2 ∧ (c i).1 < (c j).1) → p i < p j

instance {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Decidable (standard c p) :=
  by unfold standard; infer_instance

def fillings {n : ℕ} (c : CellLayout n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (standard c)

def small : CellLayout 3 := ![(0,0), (0,1), (1,0)]
def large : CellLayout 5 := ![(0,0), (0,1), (1,0), (1,1), (2,0)]

theorem counts : (fillings small).card = 2 ∧ (fillings large).card = 5 := by decide +kernel

theorem product_iff {A B : Type*} [Fintype A] [Fintype B] :
    (∃ k : ℕ, Nonempty (B ≃ A × Fin k)) ↔ Fintype.card A ∣ Fintype.card B := by
  constructor
  · rintro ⟨k, ⟨e⟩⟩
    exact ⟨k, by simpa using Fintype.card_congr e⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Fintype.card_eq.mp (by simpa using hk)⟩

theorem no_cartesian_factor :
    ¬ ∃ k : ℕ, Nonempty ((↥(fillings large)) ≃ (↥(fillings small)) × Fin k) := by
  rw [product_iff]
  simp [counts.1, counts.2]

/-- Equal-size fibers are necessary for a deterministic map to preserve uniform sampling. -/
theorem no_uniform_deletion (f : ↥(fillings large) → ↥(fillings small)) (k : ℕ) :
    ¬ ∀ a, Fintype.card {b // f b = a} = k := by
  classical
  intro h
  let e (a : ↥(fillings small)) : {b // f b = a} ≃ Fin k :=
    (Fintype.card_eq.mp (by simpa using h a)).some
  exact no_cartesian_factor ⟨k, ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv e)⟩⟩

/-- Flattening the lower two rows distinguishes the order of their two outer boxes. -/
theorem deletion_fibers :
    ((fillings large).filter (fun p => p 3 < p 4)).card = 2 ∧
    ((fillings large).filter (fun p => p 4 < p 3)).card = 3 := by decide +kernel

/-- An exact reversible coupling of uniform finite sets with reduced auxiliary sizes. -/
theorem uniform_coupling (A B : Type*) [Fintype A] [Fintype B] :
    let m := Fintype.card A
    let n := Fintype.card B
    Nonempty ((A × Fin (n / m.gcd n)) ≃ (B × Fin (m / m.gcd n))) := by
  dsimp only
  apply Fintype.card_eq.mp
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
    ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), Nat.mul_comm]

/-- Every exact sampler with k equiprobable seeds must meet the same divisibility bound. -/
theorem necessary_seeds {m n k h : ℕ} (hm : 0 < m) (hc : m * k = n * h) :
    (n / m.gcd n) ∣ k := by
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hm' : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hn' : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : (m / g) * k = (n / g) * h := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc (m / g * k) * g = (m / g * g) * k := by ac_rfl
         _ = n * h := by rw [hm', hc]
         _ = (n / g * g) * h := by rw [hn']
         _ = (n / g * h) * g := by ac_rfl
  exact (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left ⟨h, he⟩

/-- Cells are listed by row, from left to right in each row. -/
def cells (rows : List ℕ) : List (ℕ × ℕ) :=
  rows.zipIdx.flatMap fun (width,i) => (List.range width).map fun j => (i,j)

def tableaux (rows : List ℕ) := ↥(fillings (cells rows).get)

instance (rows : List ℕ) : Fintype (tableaux rows) := inferInstanceAs (Fintype (↥(fillings _)))

/-- The two source questions, for every partition and every allowed new first row.
The auxiliary seeds implement exact uniform sampling, and the Cartesian factor
assertion for the tableaux alone fails. -/
theorem row_questions :
    (∀ (rows : List ℕ) (width : ℕ), rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      let m := Fintype.card (tableaux rows)
      let n := Fintype.card (tableaux (width :: rows))
      Nonempty ((tableaux rows × Fin (n / m.gcd n)) ≃
        (tableaux (width :: rows) × Fin (m / m.gcd n)))) ∧
    ¬ (∀ (rows : List ℕ) (width : ℕ), rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      ∃ k : ℕ, Nonempty (tableaux (width :: rows) ≃ tableaux rows × Fin k)) := by
  refine ⟨fun rows width _ _ => uniform_coupling _ _, ?_⟩
  intro h
  have he := h [2,1] 2 (by decide) (by simp)
  rw [product_iff] at he
  have hsmall : Fintype.card (tableaux [2,1]) = 2 := by decide +kernel
  have hlarge : Fintype.card (tableaux [2,2,1]) = 5 := by decide +kernel
  simp [hsmall, hlarge] at he

end MO198280
