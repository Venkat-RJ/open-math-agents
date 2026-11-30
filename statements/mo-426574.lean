import Mathlib

/-!
# Is existence of this graph consistent with ZFC?

Source: https://mathoverflow.net/questions/426574/is-existence-of-this-graph-consistent-with-zfc
Credit: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex.

Edges point from each child to its parent. Path length counts the vertices
strictly below the terminal vertex, or equivalently the number of edges. The
paths of different lengths may meet at the terminal vertex. The zero-length
path consists of that vertex. The separation factor encodes the set of
decorations of strict ancestors as von Neumann ordinals.
-/

namespace OMA.S_mo_426574

abbrev LabelledVertex := ℕ × ZFSet.{0} × ZFSet.{0}

def ordinal : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (ordinal n) (ordinal n)

/-- A walk of the given length following the edge orientation. -/
def Walk {α : Type*} (edge : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ p, edge x p ∧ Walk edge n p y

/-- Select paths of all lengths below the decoration, disjoint away from their endpoint. -/
def HasSeparatePaths {V : Set LabelledVertex} (edge : V → V → Prop) (x : V) : Prop :=
  ∃ path : ℕ → ℕ → V,
    (∀ k < x.val.1, path k 0 = x ∧ ∀ d < k, edge (path k (d + 1)) (path k d)) ∧
    ∀ k l d e, k < l → l < x.val.1 → 0 < d → d ≤ k → 0 < e → e ≤ l →
      path k d ≠ path l e

structure IsPowersetGraph (V : Set LabelledVertex) (edge : V → V → Prop) : Prop where
  uniqueParent : ∀ x p q, edge x p → edge x q → p = q
  acyclic : ∀ x n, 0 < n → ¬ Walk edge n x x
  connected : ∀ x y, Relation.ReflTransGen (fun a b => edge a b ∨ edge b a) x y
  longestPath : ∀ x, (∃ y, Walk edge x.val.1 y x) ∧
    ∀ n y, Walk edge n y x → n ≤ x.val.1
  separatePaths : ∀ x, HasSeparatePaths edge x
  allDecorations : ∀ n : ℕ, ∃ x : V, x.val.1 = n
  powersetParent : ∀ x p, edge x p → p.val.2.1 = ZFSet.powerset x.val.2.1
  separation : ∀ x z, z ∈ x.val.2.2 ↔
    ∃ y n, 0 < n ∧ Walk edge n x y ∧ z = ordinal y.val.1

theorem main : ∃ (V : Set LabelledVertex) (edge : V → V → Prop), IsPowersetGraph V edge := by
  sorry

end OMA.S_mo_426574
