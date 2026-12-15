import PoleCount
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact real inequalities used for the three final exponent comparisons in near.md. -/

open Real

noncomputable section

namespace FibonacciNine
namespace Count

def E (s L : ℝ) : ℝ := 5/6 - s + s^3/6 + L/2

def G (s L : ℝ) : ℝ :=
  L * (s-s^2/4-1/2) - s^3/24 - max (s-2*L) 0 ^ 3/72

def ordinary (L : ℝ) : ℝ := (1+3*(1+L)^3/4)/6
def symmetric (L : ℝ) : ℝ := (20/9+3*(1+L)^3/4)/6
def branch (s L g : ℝ) : ℝ :=
  ((1+L)^3 + (1-s)^3/g^2 - (1-s+L)^3/(1+g)^2)/6

def cost (u : ℝ) : ℝ := 1/48 + u / π^2
def upper (u : ℝ) : ℝ := 1/48 + u / (3.141592:ℝ)^2

lemma cost_le {u : ℝ} (hu : 0 ≤ u) : cost u ≤ upper u := by
  unfold cost upper
  apply add_le_add_right
  exact div_le_div_of_nonneg_left hu (by norm_num)
    (pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2)

def comparison (d s L x u exponent : ℝ) : Prop :=
  0 < price s L x ∧ E s L < G s L + price s L x / 2 ∧
    price s L x < exponent * (E s L - loss s L x + (d-1) * G s L + d * G (1-s) L - d * cost u)

def rationalComparison (d L x exponent : ℝ) : Prop :=
  0 < price (1/2) L x ∧ E (1/2) L < G (1/2) L + price (1/2) L x / 2 ∧
    price (1/2) L x < exponent *
      (E (1/2) L - loss (1/2) L x + (d-1) * G (1/2) L -
        d * cost (5 * ordinary L + symmetric L) / 2)

theorem quadratic_comparison : rationalComparison 2 0.14 0.103 9.684 := by
  have h := cost_le (u := 5 * ordinary 0.14 + symmetric 0.14)
    (by norm_num [ordinary, symmetric])
  norm_num [rationalComparison, price, loss, E, G, max_def, upper, ordinary, symmetric] at h ⊢
  linarith

theorem cubic_comparison : rationalComparison 3 0.061 0.0094 106.31 := by
  have h := cost_le (u := 5 * ordinary 0.061 + symmetric 0.061)
    (by norm_num [ordinary, symmetric])
  norm_num [rationalComparison, price, loss, E, G, max_def, upper, ordinary, symmetric] at h ⊢
  linarith

theorem relative_comparison :
    comparison 2 0.0975 0.0825 0.0358
      (5 * ordinary 0.0825 +
        (branch 0.0975 0.0825 (1/4) + branch 0.0975 0.0825 (3/4))/2) 27.9 := by
  have h := cost_le (u := 5 * ordinary 0.0825 +
    (branch 0.0975 0.0825 (1/4) + branch 0.0975 0.0825 (3/4))/2)
    (by norm_num [ordinary, branch])
  norm_num [comparison, price, loss, E, G, max_def, upper, ordinary, branch] at h ⊢
  linarith

end Count

#print axioms Count.quadratic_comparison
#print axioms Count.cubic_comparison
#print axioms Count.relative_comparison

end FibonacciNine
