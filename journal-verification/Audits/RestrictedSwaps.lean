import OMAStatements.S_mo_191539
import Verification.RestrictedSwaps

set_option pp.width 100000

theorem JournalAudit.restricted_sortable_matches (w : List ℕ) :
    _root_.NonadjacentSorting.sortWord w ↔ _root_.OMA.S_mo_191539.Sortable w := Iff.rfl

theorem JournalAudit.restricted_answer_bridge {m : ℕ} (k : ℕ) (u v : Fin m → ℕ) :
    (∃ t ≤ k, _root_.NonadjacentSorting.Moves t u v) ↔
      _root_.OMA.S_mo_191539.Sortable (_root_.NonadjacentSorting.cliqueInstance k u v) :=
  _root_.NonadjacentSorting.clique_reduction k u v

#check @_root_.NonadjacentSorting.budget_equivalence
#print axioms _root_.NonadjacentSorting.budget_equivalence

#check @_root_.NonadjacentSorting.pad_lower
#print axioms _root_.NonadjacentSorting.pad_lower

#check @_root_.NonadjacentSorting.pad_upper
#print axioms _root_.NonadjacentSorting.pad_upper

#check @_root_.NonadjacentSorting.separators_lower
#print axioms _root_.NonadjacentSorting.separators_lower

#check @_root_.NonadjacentSorting.separators_upper
#print axioms _root_.NonadjacentSorting.separators_upper

#check @_root_.NonadjacentSorting.half_budget_reduction
#print axioms _root_.NonadjacentSorting.half_budget_reduction

#check @_root_.NonadjacentSorting.legal_certificate
#print axioms _root_.NonadjacentSorting.legal_certificate

#check @_root_.NonadjacentSorting.half_length_sorting
#print axioms _root_.NonadjacentSorting.half_length_sorting

#check @_root_.NonadjacentSorting.clique_reduction
#print axioms _root_.NonadjacentSorting.clique_reduction

#check @_root_.NonadjacentSorting.clique_output_length
#print axioms _root_.NonadjacentSorting.clique_output_length

#check @_root_.JournalAudit.restricted_sortable_matches
#print axioms _root_.JournalAudit.restricted_sortable_matches

#check @_root_.JournalAudit.restricted_answer_bridge
#print axioms _root_.JournalAudit.restricted_answer_bridge

