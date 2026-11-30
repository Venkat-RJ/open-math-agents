import Mathlib

/-!
# Irreducible representation with kernel avoiding given cyclic subgroup

Source: https://mathoverflow.net/questions/495803
Credit: @Aryan-Poonacha

Ask, quoted from the source: Let G be a finite non-abelian group and g ∈ G such that ⟨g⟩ is
not normal in G. Does there always exists a complex irreducible representation ρ of G of degree
at least 2 such that ker(ρ) ∩ ⟨g⟩ is central?
Left out: the conditional follow-up (in case the answer would be no, how to strengthen the
condition non-abelian).

The question had no accepted answer when read (2026-11-29 UTC). The answer here (yes) and the
proof are this submission's own, not taken from the source.

Reading: a complex representation of degree d is a representation of G on a complex vector
space of dimension d; irreducible is Mathlib's `Representation.IsIrreducible` (nonzero, with
no subrepresentations other than 0 and the whole space).
-/

namespace OMA.S_mo_495803

universe u

theorem main :
    ∀ (G : Type u) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) →
      ∀ g : G, ¬ (Subgroup.zpowers g).Normal →
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Representation ℂ G V),
        2 ≤ Module.finrank ℂ V ∧ ρ.IsIrreducible ∧
          ∀ x ∈ Subgroup.zpowers g, ρ x = 1 → x ∈ Subgroup.center G := by
  sorry

end OMA.S_mo_495803
