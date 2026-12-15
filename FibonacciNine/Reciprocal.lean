import LogDerivative
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Binet's formula and a small real remainder for the full reciprocal sum. -/

open Real Finset
open scoped goldenRatio

noncomputable section

namespace FibonacciNine

def t : ℝ := -ψ
def q : ℝ := -t ^ 2
def S : ℝ := ∑' n : ℕ, (Nat.fib (n + 1) : ℝ)⁻¹

lemma t_pos : 0 < t := neg_pos.mpr goldenConj_neg
lemma t_lt : t < 1 := neg_lt.mpr neg_one_lt_goldenConj
lemma t_phi : t * φ = 1 := by rw [t, neg_mul, goldenConj_mul_goldenRatio, neg_neg]
lemma t_sq : t ^ 2 = 1 - t := by rw [t, neg_sq, goldenConj_sq]; ring
lemma q_ne : q ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ t_pos.ne')
lemma q_abs : |q| = 1 - t := by rw [q, abs_neg, abs_of_nonneg (sq_nonneg _), t_sq]
lemma q_bound : |q| < 2 / 5 := by
  rw [q_abs]
  have h := t_pos
  nlinarith [t_sq]
lemma q_lt : |q| < 1 := lt_trans q_bound (by norm_num)

lemma t_le_denom (n : ℕ) : t ≤ 1 - q ^ (n + 1) := by
  have h := pow_le_of_le_one (abs_nonneg q) q_lt.le (Nat.succ_ne_zero n)
  rw [← abs_pow] at h
  linarith [le_abs_self (q ^ (n+1)), q_abs]

lemma binet (n : ℕ) :
    (Nat.fib (n + 1) : ℝ)⁻¹ = √5 * lambert t q n := by
  have hqt : q = t * ψ := by rw [q, t]; ring
  have hid : 1 - q ^ (n+1) = t ^ (n+1) * (φ ^ (n+1) - ψ ^ (n+1)) := by
    rw [hqt, mul_sub, ← mul_pow, t_phi, one_pow, mul_pow]
  have ht : t ^ (n+1) ≠ 0 := pow_ne_zero _ t_pos.ne'
  rw [coe_fib_eq, inv_div, lambert, hid, div_mul_eq_div_div, div_self ht, mul_one_div]

lemma lambert_summable : Summable fun n => ‖lambert t q n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one t_pos.le t_lt)
  have ht := t_pos
  have hd := denom_pos q_lt n
  rw [Real.norm_eq_abs, lambert, abs_of_pos (by positivity), div_le_iff₀ hd, pow_succ]
  exact mul_le_mul_of_nonneg_left (t_le_denom n) (by positivity)

/-- No parity restriction, and the two occurrences of 1 are both included. -/
theorem reciprocal_summable : Summable fun n : ℕ => (Nat.fib (n + 1) : ℝ)⁻¹ := by
  simp_rw [binet]
  exact lambert_summable.of_norm.mul_left _

theorem sum_lambert : S = √5 * ∑' n, lambert t q n := by
  unfold S
  simp_rw [binet]
  rw [tsum_mul_left]

lemma S_nonneg : 0 ≤ S := tsum_nonneg fun _ => by positivity

def a := coeff t q
lemma a_ne (n : ℕ) : a n ≠ 0 := coeff_ne_zero t_pos.ne' q_lt q_ne n

lemma a_step (n : ℕ) : |a (n+1)| ≤ |q| ^ n * |a n| := by
  rw [show a (n+1) = -t * q ^ n * a n / (1 - q ^ (n+1)) by rw [a, coeff],
    abs_div, abs_mul, abs_mul, abs_neg, abs_pow, abs_of_pos t_pos,
    abs_of_pos (denom_pos q_lt n), div_le_iff₀ (denom_pos q_lt n)]
  calc
    _ = |q| ^ n * |a n| * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (t_le_denom n) (by positivity)

lemma a_contract (n : ℕ) (hn : 0 < n) : |a (n+1)| ≤ (2 / 5) * |a n| := by
  refine (a_step n).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact (pow_le_of_le_one (abs_nonneg q) q_lt.le hn.ne').trans q_bound.le

lemma a_summable : Summable fun n => ‖a n‖ := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (r := 2/5) (by norm_num) (by norm_num))
  rw [Real.norm_eq_abs]
  induction n with
  | zero => simpa [a, coeff] using a_step 0
  | succ n ih =>
    rw [pow_succ']
    exact (a_contract _ (Nat.succ_pos n)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

def term (n : ℕ) : ℝ := (S + √5 * n) * a n

theorem term_sum : HasSum term 0 := by
  unfold term
  simpa only [sum_lambert, a] using
    hasSum_relation (√5) q_lt a_summable lambert_summable

lemma abs_term (n : ℕ) : |term n| = (S + √5 * n) * |a n| := by
  have h := S_nonneg
  rw [term, abs_mul, abs_of_nonneg (show 0 ≤ S + √5 * n by positivity)]

lemma term_contract (n : ℕ) (hn : 0 < n) : |term (n+1)| ≤ (4 / 5) * |term n| := by
  have h := S_nonneg
  rw [abs_term, abs_term, Nat.cast_succ]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (2 * (S + √5 * n)) * (2 / 5 * |a n|) := by
      apply mul_le_mul _ (a_contract n hn) (abs_nonneg _) (by positivity)
      nlinarith [Real.sqrt_nonneg 5]
    _ = _ := by ring

theorem partial_bound (n : ℕ) :
    |∑ i ∈ range (n+1), term i| ≤ 5 * |term (n+1)| := by
  have h := (hasSum_nat_add_iff' (n+1)).mpr term_sum
  have ht := (hasSum_geometric_of_lt_one (r := (4:ℝ)/5) (by norm_num) (by norm_num)).mul_right
    |term (n+1)|
  have hb := h.norm_le_of_bounded ht (by
    intro j
    rw [Real.norm_eq_abs]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add, pow_succ', mul_assoc]
      exact (term_contract _ (by omega)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num)))
  norm_num [Real.norm_eq_abs] at hb
  exact hb

/-- Division by the last included coefficient clears the varying denominators. -/
def X (n : ℕ) : ℝ := (∑ i ∈ range (n+1), term i) / a n

theorem X_bound (n : ℕ) : |X n| ≤ 5 * (S + √5 * (n+1)) * |q| ^ n := by
  rw [X, abs_div, div_le_iff₀ (abs_pos.mpr (a_ne n))]
  refine (partial_bound n).trans ?_
  rw [abs_term, Nat.cast_succ, mul_assoc _ (|q| ^ n), mul_assoc 5]
  have hs := S_nonneg
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (a_step n) (by positivity)) (by norm_num)

#print axioms reciprocal_summable
#print axioms sum_lambert
#print axioms term_sum
#print axioms X_bound

end FibonacciNine
