import Mathlib

/-!
# Can torsion generate a finitely generated linear pro-p group with no open solvable subgroup?

Source: https://mathoverflow.net/questions/443826
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

The two coefficient rings are the p-adic integers and the formal power series
over the prime field, with their usual topologies. A topological group is
identified with a closed linear subgroup through a closed embedding. A
compact Hausdorff totally disconnected group is pro-p precisely when each
quotient by an open normal subgroup is a p-group. Topological generation is
expressed by containment in closed subgroups. Solvability is abstract derived
length, as in the source.
-/
namespace OMA.S_mo_443826
open Topology
open scoped PowerSeries.WithPiTopology

def Generates {G : Type} [Group G] [TopologicalSpace G] (s : Set G) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → s ⊆ H → H = ⊤

def RingClaim (p : ℕ) (R : Type) [CommRing R] [TopologicalSpace R] : Prop :=
  ∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G],
    (∃ f : G →* Matrix.GeneralLinearGroup (Fin n) R, IsClosedEmbedding f) →
    (∀ H : OpenNormalSubgroup G, IsPGroup p (G ⧸ H.toSubgroup)) →
    (∃ s : Finset G, Generates (s : Set G)) →
    (∀ H : OpenSubgroup G, ¬ Group.IsSolvable H) →
    ¬ Generates {x : G | IsOfFinOrder x}

theorem main : ∀ (p : ℕ) [Fact p.Prime], RingClaim p (PadicInt p) ∧ RingClaim p (PowerSeries (ZMod p)) := by
  sorry

end OMA.S_mo_443826
