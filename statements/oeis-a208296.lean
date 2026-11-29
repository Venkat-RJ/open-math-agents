import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# OEIS A208296: cyclicity of the multiplicative group Modd (3p)

Source: https://oeis.org/A208296
Credit: @Venkat-RJ

Wolfdieter Lang's comment of March 15, 2012 asks whether the cyclicity
property holds for 3p with p an odd prime, after noting that it fails for 91.
For modulus n, Modd classes identify residues a and -a modulo 2n. Restricting
to invertible residues gives the quotient below. See Lang, arXiv:1210.1018,
Definition 4. The preceding formulas for the sequence give context to the
cyclicity question.

Earlier mathematics: Beyne and Brändli, arXiv:1504.02757, on cyclic
semiprimes. This file formalizes the question retained in the OEIS comment.
-/

namespace OMA.S_oeis_a208296

/-- Units modulo 2n, with each unit identified with its negative. -/
abbrev ModdUnits (n : ℕ) :=
  (ZMod (2 * n))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 * n))ˣ)

/-- Lang's cyclicity question for every odd prime p. -/
theorem main : ∀ p : ℕ, p.Prime → Odd p → IsCyclic (ModdUnits (3 * p)) := by
  sorry

end OMA.S_oeis_a208296
