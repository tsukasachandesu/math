import EulerBounds

/-! The q-difference equation at the actual real value of the sum. -/

open Real Finset

noncomputable section

namespace FibonacciNine

lemma small_t_mul {x : ℝ} (hx : |x| ≤ 1) : |t*x| < 1 := by
  rw [abs_mul, abs_of_pos t_pos]
  exact (mul_le_of_le_one_right t_pos.le hx).trans_lt t_lt

lemma lambert_at {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun n => ‖lambert (t*x) q n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) lambert_summable
  rw [Real.norm_eq_abs, Real.norm_eq_abs, lambert, lambert, abs_div, abs_div, abs_pow,
    abs_pow, abs_mul, abs_of_pos t_pos]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg t_pos.le (abs_nonneg x))
    (mul_le_of_le_one_right t_pos.le hx) _) (abs_nonneg _)

private lemma scaled_a (x : ℝ) (n : ℕ) : coeff (t*x) q n = a n * x ^ n := by
  induction n with
  | zero => simp [a, coeff]
  | succ n ih =>
    rw [coeff, ih, pow_succ]
    unfold a
    rw [coeff]
    ring

theorem B_eq {x : ℝ} (hx : |x| ≤ 1) : B x = f x * A x := by
  have hA := (major_a (r := 1) le_rfl hx).value
  have hB := (major_b (r := 1) le_rfl hx).value
  have hc : Summable fun n => ‖coeff (t*x) q n‖ := by
    simp only [scaled_a, Real.norm_eq_abs]
    exact hA.summable.abs
  have h := hasSum_relation (√5) q_lt hc (lambert_at hx)
  have hs := (hA.mul_left (f x)).sub hB
  have hzero : f x * A x - B x = 0 := by
    refine hs.unique (h.congr_fun fun n => ?_)
    rw [scaled_a, f, b]
    ring
  exact (sub_eq_zero.mp hzero).symm

theorem f_one : f 1 = S := by rw [f, mul_one, sum_lambert]

theorem f_step {x : ℝ} (hx : |x| ≤ 1) :
    f (q*x) = f x - √5 * (t*x) / (1 - t*x) := by
  have hq : |q*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans q_lt.le
  have hs := ((lambert_at hx).of_norm.hasSum.sub (lambert_at hq).of_norm.hasSum)
  have hg := (hasSum_geometric_of_abs_lt_one (small_t_mul hx)).mul_left (t*x)
  have he : HasSum (fun n => lambert (t*x) q n - lambert (t*(q*x)) q n)
      (t*x * (1 - t*x)⁻¹) := by
    refine hg.congr_fun fun n => ?_
    rw [show t * (q*x) = t*x * q by ring, lambert, lambert, mul_pow (t*x) q, ← sub_div,
      show (t*x)^(n+1) - (t*x)^(n+1) * q^(n+1) = (t*x)^(n+1) * (1-q^(n+1)) by ring,
      mul_div_cancel_right₀ _ (denom_pos q_lt n).ne', pow_succ']
  have hid := hs.unique he
  unfold f
  rw [div_eq_mul_inv, mul_assoc, ← hid, mul_sub]
  ring

lemma orbit_le (m : ℕ) : |q ^ m| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg q) q_lt.le

theorem f_orbit (m : ℕ) :
    f (q ^ (m+1)) = f (q ^ m) - √5 * (t*q^m) / (1 - t*q^m) := by
  rw [pow_succ']
  exact f_step (orbit_le m)

theorem A_lower {m : ℕ} (hm : m ≠ 0) : 1 ≤ 4 * |A (q ^ m)| := by
  have hx : |q ^ m| ≤ 2/5 := by
    rw [abs_pow]
    exact (pow_le_of_le_one (abs_nonneg q) q_lt.le hm).trans q_bound.le
  have ha := (hasSum_nat_add_iff' 1).mpr (major_a (r := 1) le_rfl (orbit_le m)).value
  simp only [sum_range_one, pow_zero, mul_one, show a 0 = 1 by rfl] at ha
  have ht := (hasSum_geometric_of_lt_one (r := (2:ℝ)/5) (by norm_num) (by norm_num)).mul_left
    ((2:ℝ)/5)
  have hl : |A (q ^ m) - 1| ≤ (2:ℝ)/5 * (1 - 2/5)⁻¹ := by
    rw [← ha.tsum_eq, ← ht.tsum_eq, ← Real.norm_eq_abs]
    have hN : Summable fun n : ℕ => ‖a (n+1) * (q ^ m) ^ (n+1)‖ := by
      simp only [Real.norm_eq_abs]
      exact ha.summable.abs
    refine (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_tsum (fun n => ?_) ht.summable)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_succ']
    exact (mul_le_of_le_one_left (by positivity) (a_le_one _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hx _)
  linarith [(abs_le.mp hl).1, le_abs_self (A (q ^ m))]

#print axioms B_eq
#print axioms f_one
#print axioms f_orbit
#print axioms A_lower

end FibonacciNine
