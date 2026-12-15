import LogDerivative
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Scalar inequalities for the exclusion of cubic corrections without mixed
basic and auxiliary variables. The arithmetic arguments are in obstruction.md.
-/

open Real

noncomputable section

namespace FibonacciNine
namespace Obstruction

def h : ℝ := 1/132000
def a : ℝ := 0.0506
def β (t : ℝ) : ℝ :=
  (0.305 * (0.51^2 + 1/4) + 0.051 * (1 - 0.51^2)) * t^2 + 0.008

/-- Strict inequality in (10), after the indicated lower bound on the mass. -/
def forces (r W T b : ℝ) : Prop :=
  0 < T ∧ 2*T < W ∧ h+b < r*a*W*(W-2*T)

theorem masses :
    a < 1/(2*π^2) ∧ 1/(2*π^2) < 0.051 ∧ 3/π^2 < 0.305 := by
  have hl := pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2
  have hu := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  unfold a
  constructor
  · linarith
  constructor <;> linarith

theorem joint_budget : 32*(1+2+4+8+16)*h < 0.008 := by norm_num [h]

theorem saving {T x y : ℝ} (ht : 0.43 ≤ T) (hx : 0.51*T ≤ x)
    (hxt : x ≤ T) (hy : y ≤ x-0.51*T) :
    20*h < a*x*(x-2*y) := by
  have h1 : 0 ≤ x := by linarith
  have h2 : 0 ≤ (T-x)*(x-0.02*T) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ x*(x-0.51*T-y) := mul_nonneg h1 (by linarith)
  have h4 := pow_le_pow_left₀ (by norm_num) ht 2
  unfold a h
  nlinarith only [h2, h3, h4]

theorem first :
    forces 4 3 1.24 (β 1.24) ∧ forces 1 3 0.9 (β 0.9) ∧
    forces 4 1.24 0.60 (19*h) ∧ forces 2 1.24 0.435 (β 0.435) ∧
    0.435 ≤ (0.60 : ℝ) ∧ 2*(1.24 : ℝ) ≤ 3 := by
  norm_num [forces, β, a, h]

theorem second :
    forces (1/16) 0.435 0.209 0 ∧
    forces 1 0.435 0.209 (19*h) ∧ forces (1/2) 0.435 0.209 (19*h) ∧
    forces 1 0.209 0.089 0 ∧ forces (1/16) 0.209 0.089 0 ∧
    forces 1 0.209 0.089 (19*h) ∧ forces (1/2) 0.209 0.089 (19*h) := by
  norm_num [forces, a, h]

def δ : ℝ := 1/1000000

theorem third :
    3*h < a*(((0.089-δ)/4)^2-δ^2) ∧ 2/4224000 < δ := by
  norm_num [h, a, δ]

/-- Geometric comparisons when a derivative of order x is the first
nonzero term. The second inequality is needed for the second direction. -/
theorem range {W T x u R : ℝ} (hT : 2*T < W) (hn : 0 ≤ x) (hx : x < T)
    (hxl : x < u) (hxu : u < W-x) (hr : 2*W ≤ R) :
    x+u < W ∧ x+2*u < R ∧ x+2*u < 3*u ∧
    W*(W-2*T) ≤ (W-x)^2-x^2 := by
  have hW : 0 < W := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos hW (sub_pos.mpr hx)]

end Obstruction

#print axioms Obstruction.masses
#print axioms Obstruction.joint_budget
#print axioms Obstruction.saving
#print axioms Obstruction.first
#print axioms Obstruction.second
#print axioms Obstruction.third
#print axioms Obstruction.range

end FibonacciNine
