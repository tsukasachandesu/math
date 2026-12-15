import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-! Arithmetic of the two denominator bounds in cross.md. -/
namespace FibonacciEleven.Cross

def h : ℚ := 1/132000
def C : ℚ := 2.6775
def forces (s L U b : ℚ) := 0 ≤ L ∧ L < U ∧ b < 0.0506*s*(U^2-L^2)

def losses (l m r : ℚ) :=
  0 < l ∧ l < m ∧ m < r ∧ m ≤ 2*l ∧ r ≤ 4*l ∧
  forces (1/16) (max (m-l) ((r-l)/3)) l h ∧
  forces (1/4) ((r-m)/2) (min (m-l) (m/2)) h ∧
  forces (1/2) 0 (min (r/4) (min ((r-l)/3) ((r-m)/2))) h

theorem linear : losses 0.0576 0.0877 0.1224 := by
  unfold losses forces
  decide +kernel

def extra (W J : ℚ) := (J-1)*816*h+C*(W/(J+1))^2
def first (W : ℚ) :=
  0.051*(W^2/4 + (W-0.172)^2 + 47.5*(W-0.019)^2)

theorem initial :
    C=0.051*(3*32/2+9/2) ∧ 3*32^2+6*32=816*4 ∧
    forces 4 0.617 (3-0.617) (h+C*0.617^2+extra 0.617 6) ∧
    forces 1 0.172 (0.617-0.172) (1125*h) ∧
    forces (1/16) 0.019 (0.617-0.019) (h+C*0.019^2) := by
  unfold forces
  decide +kernel

theorem improved :
    (0.654:ℚ) < 2*(0.654-0.172) ∧ (0.654:ℚ) < 2*(0.654-0.019) ∧
    (0.654:ℚ) < 2*(0.654-0.090) ∧
    forces 4 (0.654-0.090) (3-0.654)
      (h+first 0.654+extra 0.654 6) ∧
    forces 2 (0.090/2) (min (0.654-0.090) ((3-0.090)/2))
      (h+C*0.090^2+extra 0.090 1) := by
  unfold forces
  decide +kernel

theorem mixed :
    (0.019:ℚ) < 0.058 ∧ (0.019:ℚ)+2*0.153 < 0.654 ∧
    (0.019:ℚ) < 0.172-0.0576 ∧
    forces 1 0.058 (0.172-0.019) (h+C*0.019^2) ∧
    (0.2035:ℚ) < 2*(0.2035-0.019) ∧
    forces 1 (0.2035-0.019) (0.654-0.2035) (1125*h) ∧
    (0.2035:ℚ)-0.0576=0.1459 ∧ (0.2035:ℚ)-0.0877=0.1158 ∧
    (0.2035:ℚ)-0.1224=0.0811 := by
  unfold forces
  decide +kernel

end FibonacciEleven.Cross
namespace FibonacciEleven
#print axioms Cross.linear
#print axioms Cross.initial
#print axioms Cross.improved
#print axioms Cross.mixed
end FibonacciEleven
