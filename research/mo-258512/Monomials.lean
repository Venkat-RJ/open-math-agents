import Mathlib

/-!
Source: https://mathoverflow.net/questions/258512
Formalization: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/

namespace MO258512

/-- A finite monomial order ideal with one maximal live exponent vector is a box.
Retaining all pure powers pins down its top corner coordinate by coordinate. -/
theorem live_monomials_iff_box {ι : Type*} [DecidableEq ι]
    (S : Finset (ι → ℕ)) (cap : ι → ℕ)
    (hdown : ∀ {u v}, u ≤ v → v ∈ S → u ∈ S)
    (hbound : ∀ u ∈ S, u ≤ cap)
    (haxes : ∀ i, Pi.single i (cap i) ∈ S) :
    (∃! m, Maximal (· ∈ S) m) ↔ (∀ u, u ∈ S ↔ u ≤ cap) := by
  constructor
  · rintro ⟨m,hm,hu⟩
    have le_m (u : ι → ℕ) (h : u ∈ S) : u ≤ m := by
      obtain ⟨v,huv,hv⟩ := S.exists_le_maximal h
      simpa only [hu v hv] using huv
    have htop : cap ≤ m := by
      intro i
      simpa using (le_m _ (haxes i)) i
    exact fun u => ⟨hbound u, fun h => hdown (h.trans htop) hm.1⟩
  · intro h
    have hcap := (h cap).mpr le_rfl
    refine ⟨cap, ⟨hcap, fun v hv _ => (h v).mp hv⟩, ?_⟩
    intro m hm
    have hmle := (h m).mp hm.1
    exact le_antisymm hmle (hm.2 hcap hmle)

/-- A surviving exponent is in the monomial socle exactly when no generator can extend it. -/
theorem maximal_iff_no_extension {ι : Type*} [DecidableEq ι]
    (S : Finset (ι → ℕ)) (u : ι → ℕ) (hu : u ∈ S)
    (hdown : ∀ {a b}, a ≤ b → b ∈ S → a ∈ S) :
    Maximal (· ∈ S) u ↔ ∀ i, u + Pi.single i 1 ∉ S := by
  constructor
  · intro h i hi
    have he := h.2 hi (show u ≤ u + Pi.single i 1 from fun j => Nat.le_add_right _ _)
    have := he i
    simp at this
  · intro h
    refine ⟨hu, fun v hv huv => ?_⟩
    intro i
    by_contra! hlt
    apply h i (hdown _ hv)
    intro j
    by_cases hj : i = j
    · subst j; simpa using hlt
    · simpa [Pi.single_apply, hj, Ne.symm hj] using huv j

end MO258512
