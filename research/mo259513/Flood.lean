import Mathlib

open Finset

namespace PolyLattice.Flood

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def expand (s : Finset V) : Finset V :=
  s ∪ (univ.filter fun v => ∃ u ∈ s, G.Adj u v)

theorem subset_expand (s : Finset V) : s ⊆ expand G s := Finset.subset_union_left

theorem measure_lt {s : Finset V} (h : expand G s ≠ s) :
    Fintype.card V - (expand G s).card < Fintype.card V - s.card := by
  have hlt := Finset.card_lt_card ((subset_expand G s).ssubset_of_ne (Ne.symm h))
  have hmax := Finset.card_le_univ (expand G s)
  omega

def close (s : Finset V) : Finset V :=
  if _h : expand G s = s then s else close (expand G s)
termination_by Fintype.card V - s.card
decreasing_by apply measure_lt; assumption

theorem close_properties (s : Finset V) :
    s ⊆ close G s ∧ expand G (close G s) = close G s ∧
    ∀ v ∈ close G s, ∃ u ∈ s, G.Reachable u v := by
  rw [close]
  split
  next hs =>
    exact ⟨Subset.rfl,hs,fun v hv => ⟨v,hv,SimpleGraph.Reachable.refl _⟩⟩
  next h =>
    obtain ⟨hincl,hfix,hreach⟩ := close_properties (expand G s)
    refine ⟨(subset_expand G s).trans hincl,hfix,?_⟩
    intro v hv
    obtain ⟨u,hu,huv⟩ := hreach v hv
    rcases mem_union.mp hu with uin|added
    · exact ⟨u,uin,huv⟩
    · obtain ⟨w,hw,he⟩ := (mem_filter.mp added).2
      exact ⟨w,hw,he.reachable.trans huv⟩
termination_by Fintype.card V - s.card
decreasing_by apply measure_lt; assumption

theorem close_single_iff (u v : V) : v ∈ close G {u} ↔ G.Reachable u v := by
  obtain ⟨hincl,hfix,hreach⟩ := close_properties G {u}
  constructor
  · intro h
    simpa using hreach v h
  · intro h
    have walk := (G.reachable_iff_reflTransGen u v).mp h
    clear h
    induction walk with
    | refl => exact hincl (mem_singleton_self u)
    | tail _ he ih =>
      rw [← hfix]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,_,ih,he⟩)

def allConnected : Bool := decide (∀ r : V, close G {r} = univ)

theorem allConnected_iff : allConnected G = true ↔ G.Preconnected := by
  rw [allConnected, decide_eq_true_eq]
  constructor
  · intro h u v
    exact (close_single_iff G u v).mp (h u ▸ mem_univ v)
  · intro hp u
    exact Finset.eq_univ_of_forall fun v => (close_single_iff G u v).mpr (hp u v)

#print axioms allConnected_iff

end PolyLattice.Flood
