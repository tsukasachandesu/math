import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-! The inequalities of sixth.md, after differentiating the cubic once. -/
namespace FibonacciEleven.Sixth

def h : ℚ := 1/132000
def mass (r l u : ℚ) := 0.0506*r*(u^2-l^2)
def cost (w j : ℚ) := h + 2.6775*(w^2+(w/(j+1))^2) + (j-1)*816*h

theorem odd :
    cost 0.345 4 < mass 1 0.345 (3-0.345) ∧
    (6:ℚ)*0.055 + 0.015 ≤ 0.345 ∧
    (2:ℚ)*0.055 + 0.015 < 0.55-0.0576 ∧
    (0.055:ℚ)+0.015 < 0.0811 ∧
    h < mass (1/8) 0.015 0.055 := by decide +kernel

def intervals (W x y z t : ℚ) : Prop :=
  0 < t ∧ t < z-t ∧ z-t < y-z ∧ y-z < x-y ∧ x-y < (W-x)/3 ∧
  h < mass (1/16) (x-y) ((W-x)/3) ∧
  h < mass (1/16) (y-z) (x-y) ∧
  h < mass (1/16) (z-t) (y-z) ∧
  h < mass (1/16) t (z-t)

theorem twice_odd :
    (0.654:ℚ) < 0.962-0.0576 ∧
    intervals 0.654 0.227 0.139 0.067 0.015 := by
  unfold intervals
  decide +kernel

theorem common :
    (2:ℚ)*0.0124 + 0.0002 = 0.025 ∧
    (0.0124:ℚ)+0.0002 < 0.0811 ∧
    h < mass 1 0.0002 0.0124 ∧
    mass 1 0.0002 0.0124 = 0.000007778232 ∧
    (1:ℚ)/2112000 < 0.0002 := by decide +kernel

end FibonacciEleven.Sixth
namespace FibonacciEleven
#print axioms Sixth.odd
#print axioms Sixth.twice_odd
#print axioms Sixth.common
end FibonacciEleven
