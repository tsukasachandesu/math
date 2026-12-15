import QuadraticLattice

/-! Excluding the real quadratic field of definition of the Fibonacci recurrence. -/

open Filter Real
open scoped goldenRatio Topology

noncomputable section

namespace FibonacciNine

lemma v_bound (n : ℕ) : |v n| ≤ 9 / 4 := by
  unfold v
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos goldenRatio_pos, abs_mul, abs_of_pos t_pos, abs_pow]
  calc
    _ ≤ φ + t := add_le_add le_rfl (mul_le_of_le_one_right t_pos.le
      (pow_le_one₀ (abs_nonneg _) q_lt.le))
    _ = √5 := by rw [t, ← sub_eq_add_neg, goldenRatio_sub_goldenConj]
    _ ≤ _ := by rw [Real.sqrt_le_left] <;> norm_num

private lemma affine_bound (s : ℝ) (n : ℕ) :
    |s - √5 * (n+1)| ≤ (|s| + √5) * ((9:ℝ)/4) ^ (n+1) := by
  have hp : (n:ℝ) + 1 ≤ (9 / 4 : ℝ) ^ (n+1) := by
    have h := one_add_mul_le_pow (a := (5:ℝ)/4) (by norm_num) (n+1)
    rw [show (1:ℝ) + 5 / 4 = 9 / 4 by norm_num, Nat.cast_succ] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ √5 * (n+1) by positivity), add_mul]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])) (mul_le_mul_of_nonneg_left hp (by positivity))

theorem Y_bound (s : ℝ) (n : ℕ) :
    |Y s n| ≤ (|s| + √5) * (n+1) * (9 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp [Y, Real.sqrt_nonneg]
  | succ n ih =>
    rw [Y, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul (v_bound n) ih (abs_nonneg _) (by norm_num))
      (affine_bound s n)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma product_bound (d : ℕ) (s : ℝ) (n : ℕ) :
    |d * X n * (d * Y s n)| ≤
      (d:ℝ)^2 * 5 * (S + √5) * (|s| + √5) * (((n:ℝ)+1)^2 * (|q| * (9/4))^n) := by
  have hs := S_nonneg
  have h : S + √5 * ((n:ℝ) + 1) ≤ (S + √5) * (n+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hx := (X_bound n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 5)) (by positivity))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d))
    (mul_le_mul_of_nonneg_left (Y_bound s n) (Nat.cast_nonneg d))
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

lemma eventually_small (d : ℕ) (s : ℝ) :
    ∀ᶠ n in atTop, |d * X n * (d * Y s n)| < 1 := by
  let r := |q| * (9/4)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := by unfold r; linarith [q_bound]
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * r^n) atTop (𝓝 0) := by
    have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr'
    have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').const_mul 2
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
    convert (h₂.add h₁).add h₀ using 1
    · ext; ring
    · norm_num
  have hc := ht.const_mul ((d:ℝ)^2 * 5 * (S + √5) * (|s| + √5))
  rw [mul_zero] at hc
  filter_upwards [hc.eventually_lt_const zero_lt_one] with n hn
  exact lt_of_le_of_lt (product_bound d s n) hn

/-- The reciprocal Fibonacci sum is outside ℚ(√5). -/
theorem not_in_quadratic_field (a b : ℚ) : S ≠ (a:ℝ) + b * √5 := by
  intro heq
  obtain ⟨d, hd, h⟩ := Pair.clear a b
  rw [← heq] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_small d ((a:ℝ) - b * √5))
  have hz (n : ℕ) (hn : N ≤ n) : X n = 0 :=
    (mul_eq_zero.mp ((XY_pair h n).small (hN n hn))).resolve_left
      (by exact_mod_cast hd.ne')
  have hstep := X_rec N
  rw [hz _ (Nat.le_succ _), hz N le_rfl, mul_zero, zero_add] at hstep
  have hs := S_nonneg
  exact (show 0 < S + √5 * (N+1) by positivity).ne hstep

/-- Irrationality stated directly with `Nat.fib` and both initial ones. -/
theorem irrational_reciprocal_fibonacci :
    Irrational (∑' n : ℕ, (Nat.fib (n+1) : ℝ)⁻¹) := by
  rintro ⟨a, ha⟩
  apply not_in_quadratic_field a 0
  simpa [S] using ha.symm

#print axioms Y_bound
#print axioms eventually_small
#print axioms not_in_quadratic_field
#print axioms irrational_reciprocal_fibonacci

end FibonacciNine
