import Mathlib.Tactic.Zify
import WeightedSeries
import Reciprocal

/-! Growth of the two entire series and their quotient on the q-orbit. -/

open Real Finset

noncomputable section

namespace FibonacciNine

def b (n : ℕ) : ℝ := -(√5 * n) * a n
def A (x : ℝ) : ℝ := ∑' n, a n * x ^ n
def B (x : ℝ) : ℝ := ∑' n, b n * x ^ n
def f (x : ℝ) : ℝ := √5 * ∑' n, lambert (t*x) q n

/-- The exponent n(n−1)/2, keeping the induction in the naturals. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

lemma two_tri (n : ℕ) : 2 * tri n + n = n ^ 2 := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri]; nlinarith

lemma a_gauss (n : ℕ) : |a n| * 2 ^ tri n ≤ 1 := by
  induction n with
  | zero => simp [a, coeff, tri]
  | succ n ih =>
    rw [tri, pow_add]
    calc
      _ ≤ |q| ^ n * |a n| * (2 ^ tri n * 2 ^ n) :=
        mul_le_mul_of_nonneg_right (a_step n) (by positivity)
      _ = |a n| * 2 ^ tri n * (|q| * 2) ^ n := by rw [mul_pow]; ring
      _ ≤ 1 := (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) (by linarith [q_bound]))).trans ih

lemma a_le_one (n : ℕ) : |a n| ≤ 1 :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n := tri n))).trans (a_gauss n)

def growth (r : ℕ) : ℝ := 2 ^ (10 * r ^ 2 + 1)

private lemma weight_aux (r n : ℕ) (hr : 1 ≤ r) :
    n + 2 + r * n + n ≤ tri n + 10 * r ^ 2 := by
  have h1 : (n:ℤ) ^ 2 = 2 * (tri n : ℤ) + n := by exact_mod_cast (two_tri n).symm
  have h2 : (1:ℤ) ≤ r := by exact_mod_cast hr
  zify
  nlinarith [sq_nonneg ((n:ℤ) - r - 3)]

private lemma weight_bound (r n : ℕ) (hr : 1 ≤ r) {u : ℝ}
    (hu : |u| ≤ 2 ^ (n+2) * |a n|) :
    |u| * (2 ^ r) ^ n ≤ 2 ^ (10 * r ^ 2) * (1/2) ^ n := by
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 ^ (n + 2) * |a n| * (2 ^ r) ^ n * 2 ^ n := by gcongr
    _ = |a n| * 2 ^ (n + 2 + r * n + n) := by rw [pow_add _ _ n, pow_add _ (n+2), pow_mul]; ring
    _ ≤ |a n| * 2 ^ (tri n + 10 * r ^ 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (weight_aux r n hr)) (abs_nonneg _)
    _ ≤ _ := by
      rw [pow_add, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (a_gauss n)

private lemma weighted {r : ℕ} {x : ℝ} {u : SeqR} (hr : 1 ≤ r) (hx : |x| ≤ 1)
    (hu : ∀ n, |u n| ≤ 2 ^ (n+2) * |a n|) :
    Majorized x (2 ^ r) u (∑' n, u n * x ^ n) (growth r) := by
  have h := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left
    ((2:ℝ) ^ (10 * r ^ 2))
  have hm : ∀ n, |u n| * (2 ^ r) ^ n ≤ 2 ^ (10 * r ^ 2) * ((1:ℝ)/2) ^ n :=
    fun n => weight_bound _ _ hr (hu n)
  rw [show (1 - (1:ℝ)/2)⁻¹ = 2 by norm_num, ← pow_succ] at h
  constructor
  · apply Summable.hasSum
    refine Summable.of_norm_bounded h.summable fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x)
      (hx.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) i) (abs_nonneg _)).trans (hm i)
  · exact ⟨_, h, hm⟩

lemma major_a {r : ℕ} {x : ℝ} (hr : 1 ≤ r) (hx : |x| ≤ 1) :
    Majorized x (2 ^ r) a (A x) (growth r) :=
  weighted hr hx fun _ => le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))

lemma major_b {r : ℕ} {x : ℝ} (hr : 1 ≤ r) (hx : |x| ≤ 1) :
    Majorized x (2 ^ r) b (B x) (growth r) := by
  refine weighted hr hx fun n => ?_
  have h : √5 ≤ 4 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have hh : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [b, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ √5 * (n:ℝ)), pow_add, mul_comm _ ((2:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num; exact h) hh (by positivity) (by norm_num)) (abs_nonneg _)

#print axioms a_gauss
#print axioms major_a
#print axioms major_b

end FibonacciNine
