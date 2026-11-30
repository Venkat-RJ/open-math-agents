import Trial

open PolyLattice Finset

namespace PolyLattice.Examples

def facet (a b c : ℤ) : Row 2 := ⟨![(a : ℚ), (b : ℚ)],c⟩

def square : Finset (Row 2) :=
  {facet 1 0 1,facet (-1) 0 0,facet 0 1 1,facet 0 (-1) 0}

def diagonal : Finset (Row 2) :=
  {facet 1 0 3,facet (-1) 0 0,facet 1 (-1) 0,facet (-1) 1 0}

def halfPoint : Finset (Row 2) :=
  {facet 2 0 1,facet (-2) 0 (-1),facet 0 1 0,facet 0 (-1) 0}

def original : Finset (Row 2) :=
  {facet 0 1 10,facet 0 (-1) 0,facet 2 (-3) 10,facet (-2) 3 0}

#eval fastTrial square 0
#eval fastTrial square 1
#eval fastTrial diagonal 3
#eval fastTrial halfPoint 0
#eval fastTrial original 20

end PolyLattice.Examples
