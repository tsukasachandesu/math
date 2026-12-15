import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-! Numerical certificates for sixteen.md. -/
namespace FibonacciEleven.Sixteen

def h : ℚ := 1/79200
def forces (s L U b : ℚ) := 0 ≤ L ∧ L < U ∧ b < 0.0506*s*(U^2-L^2)

def three (l m r g a b c x y z : ℚ) :=
  0 < l ∧ l < m ∧ m < r ∧
  forces a (max g (max (m-l) ((r-l)/3))) l x ∧
  forces b (max g ((r-m)/2)) (min (m/2) (m-l)) y ∧
  forces c g (min (r/4) (min ((r-l)/3) ((r-m)/2))) z

theorem linear :
    h = 1/(1100*(16+56)) ∧
    three 0.046 0.078 0.123 0 (1/4) (1/2) (1/2) h h h ∧
    (0.078:ℚ) ≤ 2*0.046 ∧ (0.123:ℚ) ≤ 4*0.046 := by
  unfold three forces
  decide +kernel

def five (X Y A B C g : ℚ) :=
  X < Y ∧ X < A ∧ Y+0.078 < B ∧ Y+0.123 < C ∧
  forces (1/4) (max g (max (Y-X) (max (A-X)
    (max ((B-X)/3) ((C-X)/7))))) X (93*h) ∧
  forces 2 (max g (max ((A-Y)/2) (max ((B-Y)/6) ((C-Y)/14))))
    (min (Y-X) (Y/2)) (93*h) ∧
  three A B C g (1/2) (1/2) (1/2) (93*h) (13*h) (13*h)

theorem quadratic : five 0.330 0.450 0.380 0.530 0.722 0.046 := by
  unfold five three forces
  decide +kernel

def leading : ℚ :=
  (92*93+1+10*60)*h+0.8415*(2*0.046^2+((0.722+0.123)/12)^2)

theorem leading_bound :
    8^2+3*8+4=92 ∧ 3*8^2+6*8=4*60 ∧
    (0.051:ℚ)*(3*8/2+9/2)=0.8415 ∧ leading < 0.124 := by
  decide +kernel

def pair (i A B s r : ℚ) :=
  0 < i ∧ 0.046 < B ∧ 2*B ≤ A ∧ 1.124 < A ∧
  forces s (A-B) ((3-A)/i) (93*h) ∧
  forces r B (min (A-B) ((3-B)/(i+1))) (93*h)

theorem second :
    pair 2 1.20 0.55 4 2 ∧ pair 3 1.137 0.53 2 2 := by
  unfold pair forces
  decide +kernel

theorem first :
    (1.58:ℚ) ≤ 2*(1.58-0.40) ∧
    forces 4 (1.58-0.40) (3-1.58) 0.124 ∧
    forces 2 (0.40/2) (min (1.58-0.40) ((3-0.40)/2)) 0.124 ∧
    forces 1 0.66 (3-0.66) 0.124 ∧
    (1.124:ℚ) < 1.58-0.450 ∧ (1.124:ℚ) < 1.58-0.380 := by
  unfold forces
  decide +kernel

theorem finish :
    (1.124:ℚ) + 2*0.22 < 1.58 ∧ (1.124:ℚ) - 2*0.14 < 1.58-0.722 ∧
    (1.124:ℚ) + 4*0.11 < 1.58 ∧
    (0.046:ℚ) < 0.05 ∧ (0.046:ℚ) < 0.14 ∧
    forces (1/2) 0.14 0.22 (13*h) ∧ forces (1/2) 0.05 0.11 (13*h) ∧
    forces 2 (0.66/2) ((3-0.66)/2) 0.124 ∧
    (0.66:ℚ)-0.530-0.123=0.007 ∧ (1:ℚ)/(275*16*72) < 0.007 := by
  unfold forces
  decide +kernel

end FibonacciEleven.Sixteen
namespace FibonacciEleven
#print axioms Sixteen.linear
#print axioms Sixteen.quadratic
#print axioms Sixteen.leading_bound
#print axioms Sixteen.second
#print axioms Sixteen.first
#print axioms Sixteen.finish
end FibonacciEleven
