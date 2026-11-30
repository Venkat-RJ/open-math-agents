import Abstract
import Counterexample

namespace IntersectionDisproof
open IntersectionQuestion

theorem witness_valid : valid 3 IntersectionCounter.row 0 2 := by
  unfold valid Function.Injective
  decide

theorem no_cycles (x : (boundary IntersectionCounter.row 2).ker) : x=0 := by
  apply Subtype.ext
  apply IntersectionCounter.no_two_cycles
  intro e he
  exact congrFun (AddMonoidHom.mem_ker.mp x.property) (⟨e,he⟩ : ↥(cells IntersectionCounter.row 2))

theorem zero_homology : Subsingleton (Homology IntersectionCounter.row 2) := by
  constructor
  intro a b
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  rw [no_cycles u,no_cycles v]

theorem refutation : ¬ asserted := by
  intro h
  obtain ⟨e⟩ := h 4 4 3 IntersectionCounter.row 0 2 witness_valid 2
  let _ := zero_homology
  have he := e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm (fun _ => 1)))
  have hn := congrFun he (⟨0,by decide⟩ : Fin (predictedRank 4 3 2))
  exact zero_ne_one (α:=ℤ) hn

#print axioms witness_valid
#print axioms zero_homology
#print axioms refutation
end IntersectionDisproof
