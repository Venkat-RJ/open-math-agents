import Turns
namespace StanleyTurn
open Finset
noncomputable section
open scoped BigOperators

def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0
def prob {α : Type*} [Fintype α] (p : α → Prop) : ℝ := (∑ a,bit (p a))/(Fintype.card α:ℝ)

theorem prob_mono {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) :
    prob p ≤ prob q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum; intro a _
  by_cases e : p a
  · simp [bit,e,h a e]
  · simp [bit,e]; split <;> norm_num

theorem prob_compl {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) :
    prob (fun a => ¬p a)=1-prob p := by
  classical
  have he (a : α) : bit (¬p a)=1-bit (p a) := by by_cases e : p a <;> simp [bit,e]
  simp only [prob,he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [sub_div,div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem prob_union {α : Type*} [Fintype α] (p q : α → Prop) :
    prob (fun a => p a ∨ q a) ≤ prob p+prob q := by
  unfold prob; rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity); rw [←sum_add_distrib]
  apply sum_le_sum; intro a _
  by_cases e : p a <;> by_cases f : q a <;> simp [bit,e,f]

def word {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℝ :=
  if h : i < n then (((π ⟨i,h⟩).val:ℝ)+1)/n else 0

def mass (n : ℕ) (P : Word → Prop) : ℝ := prob fun π : Equiv.Perm (Fin n) => P (word π)
def turning (n m r : ℕ) := mass n fun w => Hit w m n (m+1+r)
def pref (n j m : ℕ) := mass n fun w => Chain w 0 j (m+1) anyVal inc
def restricted (n m : ℕ) (c : ℝ) := mass n fun w => Chain w 0 n (m+1) (· ≤ c) inc
def tail (n j r : ℕ) := mass n fun w => Chain w j n r anyVal dec
def tailLow (n j r : ℕ) (c : ℝ) := mass n fun w => Chain w j n r (· ≤ c) dec

theorem probability_upper (n j m r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    turning n m r ≤ pref n j m+tail n j r := by
  apply le_trans (prob_mono (fun π h => upper_cut (j:=j) hm hr h)) (prob_union _ _)

theorem probability_lower (n j m r : ℕ) (c : ℝ) (hm : 0 < m) (hr : r ≤ m) (hj : j ≤ n) :
    pref n j m-restricted n m c-(1-tailLow n j r c) ≤ turning n m r := by
  let A (π : Equiv.Perm (Fin n)) := Chain (word π) 0 j (m+1) anyVal inc
  let B (π : Equiv.Perm (Fin n)) := Chain (word π) 0 n (m+1) (· ≤ c) inc
  let D (π : Equiv.Perm (Fin n)) := Chain (word π) j n r (· ≤ c) dec
  let H (π : Equiv.Perm (Fin n)) := Hit (word π) m n (m+1+r)
  have hu : prob A ≤ prob (fun π => (H π ∨ B π) ∨ ¬D π) := by
    apply prob_mono; intro π a
    by_cases b : B π
    · exact Or.inl (Or.inr b)
    by_cases d : D π
    · exact Or.inl (Or.inl (lower_cut hm hr hj a b d))
    · exact Or.inr d
  have h₁ := prob_union (fun π => H π ∨ B π) (fun π => ¬D π)
  have h₂ := prob_union H B
  rw [prob_compl] at h₁
  change prob A-prob B-(1-prob D) ≤ prob H
  linarith only [hu,h₁,h₂]

#print axioms probability_upper
#print axioms probability_lower
end
end StanleyTurn
