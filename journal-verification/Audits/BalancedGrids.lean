import OMAStatements.S_mo_141686
import Verification.BalancedGrids

set_option pp.width 100000

theorem JournalAudit.balanced_exact_statement : type_of% @_root_.OMA.S_mo_141686.main :=
  @_root_.OMA.solution

#check @_root_.RectangularIndependence.minority_pairs
#print axioms _root_.RectangularIndependence.minority_pairs

#check @_root_.RectangularIndependence.rectangle_upper
#print axioms _root_.RectangularIndependence.rectangle_upper

#check @_root_.RectangularIndependence.rectangle_lower
#print axioms _root_.RectangularIndependence.rectangle_lower

#check @_root_.RectangularIndependence.rectangle_maximum
#print axioms _root_.RectangularIndependence.rectangle_maximum

#check @_root_.ToroidalIndependence.cycle_cap
#print axioms _root_.ToroidalIndependence.cycle_cap

#check @_root_.ToroidalIndependence.full_alternates
#print axioms _root_.ToroidalIndependence.full_alternates

#check @_root_.ToroidalIndependence.Plane.growth
#print axioms _root_.ToroidalIndependence.Plane.growth

#check @_root_.ToroidalIndependence.Plane.projection_area
#print axioms _root_.ToroidalIndependence.Plane.projection_area

#check @_root_.ToroidalIndependence.axes
#print axioms _root_.ToroidalIndependence.axes

#check @_root_.ToroidalIndependence.expansion_bound
#print axioms _root_.ToroidalIndependence.expansion_bound

#check @_root_.ToroidalIndependence.torus_lower
#print axioms _root_.ToroidalIndependence.torus_lower

#check @_root_.ToroidalIndependence.torus_upper
#print axioms _root_.ToroidalIndependence.torus_upper

#check @_root_.ToroidalIndependence.torus_maximum
#print axioms _root_.ToroidalIndependence.torus_maximum

#check @_root_.OMA.solution
#print axioms _root_.OMA.solution

#check @_root_.JournalAudit.balanced_exact_statement
#print axioms _root_.JournalAudit.balanced_exact_statement

