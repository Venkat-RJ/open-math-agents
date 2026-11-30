import Mathlib
namespace Ramsden
def onSurface (b x y : ℚ) : Prop := x^2*y^2+1=(x^2+y^2)*b^2
def onConic (b C D : ℚ) : Prop := D^2-b^4*C^2=1-b^4
def projection (b x y : ℚ) : ℚ×ℚ :=
  ((2*b^2-x^2-y^2)/(2*b^2),(x^2-y^2)/2)

/-- Rational square roots computed by integer square roots of the reduced numerator and denominator. -/
def roots (v : ℚ) : Finset ℚ :=
  if (Rat.sqrt v)^2=v then {Rat.sqrt v,-Rat.sqrt v} else ∅

def lifts (b C D : ℚ) : Finset (ℚ×ℚ) :=
  (roots (b^2+D-b^2*C)).product (roots (b^2-D-b^2*C))

def lineParam (b t : ℚ) : ℚ × ℚ :=
  (((1-b^4)/t-t)/(2*b^2),(t+(1-b^4)/t)/2)

def classification : Prop :=
  (∀ x y, ¬onSurface 0 x y) ∧
  (∀ b x y, b^2=1 → (onSurface b x y ↔ x^2=1 ∨ y^2=1)) ∧
  (∀ b C D, b≠0 → onConic b C D → ∀ x y,
    (x,y)∈lifts b C D ↔ onSurface b x y ∧ projection b x y=(C,D)) ∧
  (∀ b x y, b≠0 → b^4≠1 →
    (onSurface b x y ↔ ∃ t : ℚ, t≠0 ∧ (x,y)∈lifts b (lineParam b t).1 (lineParam b t).2))

end Ramsden
