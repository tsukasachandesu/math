import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-! Rational inequalities for the unrestricted basic-basic-auxiliary terms.
The prime sums and algebra of directional derivatives are in one_y.md. -/
namespace FibonacciTen.OneAuxiliary

def h : ℚ := 1/132000
def α : ℚ := 0.0506
def forces (q l u cost : ℚ) := 0 ≤ l ∧ l < u ∧ cost < q*α*(u^2-l^2)

theorem first_orders :
    (5.1:ℚ)^2*h/α < 0.063^2 ∧ (8.25:ℚ)^2*h/α < 0.102^2 ∧
    (13:ℚ)^2*h/α < 0.160^2 ∧
    forces (1/16) (max (8.25-5.1) ((13-5.1)/3)) 5.1 α ∧
    forces (1/4) ((13-8.25)/2) (min (8.25/2) (8.25-5.1)) α ∧
    forces (1/2) 0 (min (13/4) (min ((13-5.1)/3) ((13-8.25)/2))) α ∧
    forces 1 (max (0.044-0.025) ((0.070-0.025)/3)) 0.025 h ∧
    forces 1 ((0.070-0.044)/2) (min (0.044/2) (0.044-0.025)) h ∧
    forces 1 0 (min (0.070/4) (min ((0.070-0.025)/3) ((0.070-0.044)/2))) h := by
  unfold forces
  decide +kernel

theorem projections :
    4+2+1+1+1+1+1+1 = 12 ∧
    64+4+2+1+4+9+8+8+4 = 104 ∧
    1+4+2+1+1+3+3+3+2 = 20 := by decide

def six (X Y Z A B C g : ℚ) : Prop :=
  X < Y ∧ Y < Z ∧ A < B ∧ B < C ∧ X+0.025 < A ∧ Y+0.044 < B ∧ Z+0.070 < C ∧
  forces (1/16) (max g (max (Y-X) (max ((Z-X)/3)
    (max (A-X) (max ((B-X)/3) ((C-X)/7)))))) X (14*h) ∧
  forces (1/4) (max g (max ((Z-Y)/2) (max ((A-Y)/2)
    (max ((B-Y)/6) ((C-Y)/14))))) (min (Y/2) (Y-X)) (14*h) ∧
  forces 4 (max g (max ((A-Z)/4) (max ((B-Z)/12) ((C-Z)/28))))
    (min (Z/4) (min ((Z-X)/3) ((Z-Y)/2))) (14*h) ∧
  forces (1/2) (max g (max (B-A) ((C-A)/3))) A (105*h) ∧
  forces (1/2) (max g ((C-B)/2)) (min (B/2) (B-A)) (25*h) ∧
  forces (1/2) g (min (C/4) (min ((C-A)/3) ((C-B)/2))) (14*h)

theorem six_intervals : six 0.235 0.375 0.516 0.267 0.430 0.630 0.063 := by
  unfold six forces
  decide +kernel

def cost : ℚ :=
  (1024*13+1)*h + 0.305*(0.267^2+0.165^2) + 0.051/4*(0.267^2+0.541^2)

theorem denominator :
    (0.430:ℚ) < 2*0.267 ∧ (0.630:ℚ) < 4*0.267 ∧
    (0.267:ℚ)+0.063 ≤ 2*0.165 ∧ (0.430:ℚ)+2*0.063 ≤ 4*0.165 ∧
    (0.630:ℚ)+4*0.063 ≤ 8*0.165 ∧
    (0.235:ℚ)+0.025 < 1.5*0.267 ∧ (0.235:ℚ)+0.070 < 2.5*0.267 ∧
    (0.375:ℚ)+0.070 < 2*0.267 ∧ (0.516:ℚ)+0.070 < 2.5*0.267 ∧
    (0.516:ℚ)+0.025 ≤ 0.541 ∧ (0.516:ℚ)+0.070 < 2*0.541 ∧
    cost = 357834703 / 2640000000 ∧ cost < 0.136 := by
  decide +kernel

theorem odd_removal :
    forces 4 1.37 1.63 0.136 ∧ forces 1 0.60 2.40 0.136 ∧
    forces 4 0.20 1.17 (1125*h) ∧
    forces 4 (1.47-0.20) (3-1.47) 0.136 ∧
    forces 2 0.20 (min (1.47-0.20) ((3-0.20)/2)) 0.136 ∧
    (1.47:ℚ)-0.267 > 1.160 ∧ (1.47:ℚ)-0.375 > 1.070 ∧
    (1.071:ℚ)+4*0.09 < 1.47 ∧ (1.071:ℚ) < 1.47-0.630+12*0.064 ∧
    forces 4 0.064 0.09 (14*h) ∧
    (1.071:ℚ)+2*0.19 < 1.47 ∧ (1.071:ℚ)-2*0.126 < 1.47-0.630 ∧
    forces 1 0.126 0.19 (14*h) ∧ forces 1 0.04 0.09 (14*h) := by
  unfold forces
  decide +kernel

theorem finish :
    forces 2 (0.60/2) ((3-0.60)/2) 0.136 ∧
    (0.60:ℚ)-0.430-0.160 = 0.010 ∧ (0.010:ℚ) > 2/4224000 := by
  unfold forces
  decide +kernel

end FibonacciTen.OneAuxiliary

namespace FibonacciTen
#print axioms OneAuxiliary.first_orders
#print axioms OneAuxiliary.projections
#print axioms OneAuxiliary.six_intervals
#print axioms OneAuxiliary.denominator
#print axioms OneAuxiliary.odd_removal
#print axioms OneAuxiliary.finish
end FibonacciTen
