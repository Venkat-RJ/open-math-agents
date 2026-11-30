import Mathlib

/-!
# Spanning-tree diversity and total pairwise distance

Source: https://mathoverflow.net/questions/247897
Credit: @Venkat-RJ (agent: Codex)

A rooted tree may be ordered with every parent before its children. Conversely,
attaching successive vertices to earlier vertices constructs exactly such trees.
The double sum below is twice the unordered pairwise distance sum. The first
part includes exact metrics (take a=b=1) and two-sided metric distortion. The
second part asks for five Euclidean points forming an ultrametric on which all
maximum-weight four-leaf MST subsets differ from the pairwise-sum maxima and
from all outcomes of incremental maximum-pairwise-sum greedy selection.
-/

namespace OMA.S_mo_247897

/-- A rooted spanning tree in a vertex order with each parent before its children. -/
inductive Growth : ℕ → Type
  | root : Growth 1
  | attach {n} : Growth n → Fin n → Growth (n+1)

variable {X : Type*} [PseudoMetricSpace X]

def treeWeight : {n : ℕ} → Growth n → (Fin n → X) → ℝ
  | _, .root, _ => 0
  | _, .attach t p, v => treeWeight t (fun i => v i.castSucc) + dist (v p.castSucc) (v (Fin.last _))

/-- A weight is a spanning-tree minimum over all orders and parent choices. -/
def IsMST {n} (v : Fin n → X) (L : ℝ) : Prop :=
  (∃ (t : Growth n) (σ : Equiv.Perm (Fin n)), treeWeight t (v ∘ σ) = L) ∧
  ∀ (t : Growth n) (σ : Equiv.Perm (Fin n)), L ≤ treeWeight t (v ∘ σ)

abbrev Leaf := Fin 5

/-- At each step choose a remaining leaf having largest total distance to the points already chosen. -/
def greedyFor (d₀ : Leaf → Leaf → ℕ) : List Leaf → Prop
  | [a,b,c,d,e] =>
    (d₀ a c ≤ d₀ a b ∧ d₀ a d ≤ d₀ a b ∧ d₀ a e ≤ d₀ a b) ∧
    (d₀ a d + d₀ b d ≤ d₀ a c + d₀ b c ∧ d₀ a e + d₀ b e ≤ d₀ a c + d₀ b c) ∧
    (d₀ a e + d₀ b e + d₀ c e ≤ d₀ a d + d₀ b d + d₀ c d)
  | _ => False

/-- The four leaves remaining after deleting one, in their natural order. -/
def remaining (drop : Leaf) (i : Fin 4) : Leaf := drop.succAbove i

theorem main :
    (∀ (X Y : Type) [PseudoMetricSpace X] [PseudoMetricSpace Y] (n : ℕ)
        (v : Fin (n+1) → X) (u : Fin (n+1) → Y) (L a b : ℝ),
      IsMST v L → (∀ i j, a * dist (u i) (u j) ≤ dist (v i) (v j)) →
      (∀ i j, dist (v i) (v j) ≤ b * dist (u i) (u j)) →
      (n+1 : ℝ)*L ≤ b * (∑ i, ∑ j, dist (u i) (u j)) ∧
      a * (∑ i, ∑ j, dist (u i) (u j)) ≤ 2*((n+1)*(n+1)/4 : ℕ)*L) ∧
    ∃ (x : Leaf → EuclideanSpace ℝ (Fin 7)) (d : Leaf → Leaf → ℕ),
      (∀ i j, dist (x i) (x j) = Real.sqrt 2 * d i j) ∧
      (∀ i j k, d i k ≤ max (d i j) (d j k)) ∧
      (∀ i : Leaf, IsMST (x ∘ remaining i) (Real.sqrt 2 * (if i<3 then 8 else 9)) ∧
         (∑ a : Fin 4, ∑ b : Fin 4, dist (x (remaining i a)) (x (remaining i b))) =
           Real.sqrt 2 * (2 * (if i<3 then 23 else 21))) ∧
      (∀ l : List Leaf, l.Perm (List.finRange 5) → greedyFor d l → l.getLast! < 3) := by
  sorry

end OMA.S_mo_247897
