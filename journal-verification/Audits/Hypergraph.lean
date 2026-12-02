import OMAStatements.S_mo_353013
import Verification.Hypergraph

set_option pp.width 100000

theorem JournalAudit.hypergraph_exact_statement : type_of% @_root_.OMA.S_mo_353013.main :=
  @_root_.TripleCode.reduction

#check @_root_.TripleCode.cardinal_three
#print axioms _root_.TripleCode.cardinal_three

#check @_root_.TripleCode.simple
#print axioms _root_.TripleCode.simple

#check @_root_.TripleCode.cycle_constant
#print axioms _root_.TripleCode.cycle_constant

#check @_root_.TripleCode.repeat_iff
#print axioms _root_.TripleCode.repeat_iff

#check @_root_.TripleCode.weight_repeat
#print axioms _root_.TripleCode.weight_repeat

#check @_root_.TripleCode.optimal_exposes_minimum
#print axioms _root_.TripleCode.optimal_exposes_minimum

#check @_root_.TripleCode.sizes
#print axioms _root_.TripleCode.sizes

#check @_root_.TripleCode.decode_optimum
#print axioms _root_.TripleCode.decode_optimum

#check @_root_.TripleCode.reduction
#print axioms _root_.TripleCode.reduction

#check @_root_.JournalAudit.hypergraph_exact_statement
#print axioms _root_.JournalAudit.hypergraph_exact_statement

