import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The logarithmic derivative of one factor of the theta product.
We use only coefficient recurrences and the Cauchy product.
-/

open Finset

noncomputable section

namespace FibonacciNine

/-- Coefficients of the solution of `A(z) = (1 - t*z) A(q*z)` with constant term 1. -/
def coeff (t q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -t * q ^ n * coeff t q n / (1 - q ^ (n + 1))

/-- Coefficients of the Lambert series after removing its first power of z. -/
def lambert (t q : ℝ) (n : ℕ) : ℝ := t ^ (n + 1) / (1 - q ^ (n + 1))

variable {t q : ℝ}

lemma denom_pos (hq : |q| < 1) (n : ℕ) : 0 < 1 - q ^ (n + 1) := by
  refine sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) ?_)
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) hq (Nat.succ_ne_zero _)

lemma coeff_rec (t : ℝ) (hq : |q| < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * coeff t q (n + 1) = -t * q ^ n * coeff t q n := by
  rw [coeff, mul_div_cancel₀ _ (denom_pos hq n).ne']

lemma coeff_ne_zero (ht : t ≠ 0) (hq : |q| < 1) (h0 : q ≠ 0) (n : ℕ) :
    coeff t q n ≠ 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) (pow_ne_zero _ h0)) ih)
      (denom_pos hq n).ne'

lemma lambert_rec (t : ℝ) (hq : |q| < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * lambert t q n = t ^ (n + 1) := by
  rw [lambert, mul_div_cancel₀ _ (denom_pos hq n).ne']

private lemma conv_rec (t : ℝ) (hq : |q| < 1) (n : ℕ) :
    (1 - q ^ (n + 2)) *
        (∑ k ∈ range (n + 2), coeff t q k * lambert t q (n + 1 - k)) =
      t * q ^ (n + 1) * (coeff t q (n + 1) -
        ∑ k ∈ range (n + 1), coeff t q k * lambert t q (n - k)) := by
  have split (k : ℕ) (hk : k < n + 2) :
      (1 - q ^ (n + 2)) * (coeff t q k * lambert t q (n + 1 - k)) =
        (1 - q ^ k) * coeff t q k * lambert t q (n + 1 - k) +
          q ^ k * coeff t q k * t ^ (n + 1 - k + 1) := by
    have hpow : q ^ (n + 2) = q ^ k * q ^ (n + 1 - k + 1) := by
      rw [← pow_add, show k + (n + 1 - k + 1) = n + 2 by omega]
    rw [hpow, ← lambert_rec t hq]
    ring
  rw [mul_sum, sum_congr rfl (fun k hk => split k (mem_range.mp hk)), sum_add_distrib,
    sum_range_succ' (fun k => (1 - q ^ k) * coeff t q k * lambert t q (n + 1 - k)),
    sum_range_succ (fun k => q ^ k * coeff t q k * t ^ (n + 1 - k + 1))]
  simp only [pow_zero, sub_self, zero_mul, add_zero, Nat.add_sub_add_right,
    Nat.sub_self, Nat.zero_add, pow_one, ← add_assoc]
  rw [← sum_add_distrib, mul_sub, mul_sum, sub_eq_add_neg, add_comm _ (-_),
    ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hpow : q ^ (n + 1) = q ^ k * q ^ (n - k + 1) := by
      rw [← pow_add, show k + (n - k + 1) = n + 1 by have := mem_range.mp hk; omega]
    rw [coeff_rec t hq, show n + 1 - k = n - k + 1 by have := mem_range.mp hk; omega,
      pow_succ t (n - k + 1), ← lambert_rec t hq, hpow]
    ring
  · ring

/-- The finite coefficient identity for `-A'(z) = A(z) ∑ₙ lambert(t,q,n) zⁿ`. -/
theorem convolution (t : ℝ) (hq : |q| < 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), coeff t q k * lambert t q (n - k)) =
      -((n : ℝ) + 1) * coeff t q (n + 1) := by
  induction n with
  | zero => simp [coeff, lambert, neg_div]
  | succ n ih =>
    apply mul_left_cancel₀ (denom_pos hq (n+1)).ne'
    rw [conv_rec t hq n, ih, mul_left_comm _ (-_), coeff_rec t hq (n + 1), Nat.cast_succ]
    ring

/-- The vanishing sum used in the arithmetic argument. -/
theorem hasSum_relation (s : ℝ) (hq : |q| < 1)
    (ha : Summable fun n => ‖coeff t q n‖)
    (hc : Summable fun n => ‖lambert t q n‖) :
    HasSum (fun n : ℕ => ((s * ∑' k, lambert t q k) + s * n) * coeff t q n) 0 := by
  have h := hasSum_sum_range_mul_of_summable_norm ha hc
  have hd : HasSum (fun n : ℕ => (n : ℝ) * coeff t q n)
      (-((∑' n, coeff t q n) * ∑' n, lambert t q n)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine h.neg.congr_fun fun n => ?_
    rw [convolution t hq, Nat.cast_succ]
    ring
  have hsum := (ha.of_norm.hasSum.mul_left (s * ∑' k, lambert t q k)).add (hd.mul_left s)
  convert hsum.congr_fun (g := fun n : ℕ =>
    (s * ∑' k, lambert t q k + s * n) * coeff t q n) (fun n => by ring) using 1
  ring

#print axioms convolution
#print axioms hasSum_relation

end FibonacciNine
