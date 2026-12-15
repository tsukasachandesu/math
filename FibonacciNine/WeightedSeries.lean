import LogDerivative

/-!
An elementary substitute for a maximum-modulus estimate.
All coefficient operations are finite. A certificate records the value at x and
a nonnegative summable majorant on the circle of radius R.
-/

open Finset

noncomputable section

namespace FibonacciNine

abbrev SeqR := ℕ → ℝ

def mono (i : ℕ) (c : ℝ) : SeqR := fun n => if n = i then c else 0

def conv (a b : SeqR) : SeqR := fun n => ∑ k ∈ range (n+1), a k * b (n-k)

def convPow (a : SeqR) : ℕ → SeqR
  | 0 => mono 0 1
  | j + 1 => conv (convPow a j) a

/-- A value at `x` and a bound on the weighted absolute sum at `R`. -/
structure Majorized (x R : ℝ) (a : SeqR) (y H : ℝ) : Prop where
  value : HasSum (fun n => a n * x ^ n) y
  bound : ∃ g : SeqR, HasSum g H ∧ ∀ n, |a n| * R ^ n ≤ g n

private lemma rnorm {f : ℕ → ℝ} (h : Summable f) : Summable (fun i => ‖f i‖) := by
  simpa only [Real.norm_eq_abs] using h.abs

namespace Majorized

variable {x R y z H K : ℝ} {a b : SeqR}

lemma mono_aux (i : ℕ) (c : ℝ) :
    Majorized x R (mono i c) (c * x ^ i) (|c| * R ^ i) := by
  constructor
  · refine (hasSum_ite_eq i (c * x ^ i)).congr_fun fun n => ?_
    by_cases hn : n = i <;> simp [mono, hn]
  · refine ⟨_, hasSum_ite_eq i (|c| * R ^ i), fun n => ?_⟩
    by_cases hn : n = i <;> simp [mono, hn]

lemma sum {ι : Type*} {s : Finset ι} {c : ι → SeqR} {v M : ι → ℝ}
    (hR : 0 ≤ R) (h : ∀ i ∈ s, Majorized x R (c i) (v i) (M i)) :
    Majorized x R (fun n => ∑ i ∈ s, c i n) (∑ i ∈ s, v i) (∑ i ∈ s, M i) := by
  constructor
  · simp only [sum_mul]
    exact hasSum_sum fun i hi => (h i hi).value
  · choose! g hg hle using fun i hi => (h i hi).bound
    refine ⟨_, hasSum_sum hg, fun n => ?_⟩
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hR n)).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i hi => hle i hi n

lemma mul (hR : 0 ≤ R) (ha : Majorized x R a y H) (hb : Majorized x R b z K) :
    Majorized x R (conv a b) (y*z) (H*K) := by
  constructor
  · have hs := hasSum_sum_range_mul_of_summable_norm (rnorm ha.value.summable) (rnorm hb.value.summable)
    rw [ha.value.tsum_eq, hb.value.tsum_eq] at hs
    refine hs.congr_fun fun n => ?_
    rw [conv, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  · obtain ⟨g, hg, hle⟩ := ha.bound
    obtain ⟨f, hf, hlt⟩ := hb.bound
    have hs := hasSum_sum_range_mul_of_summable_norm (rnorm hg.summable) (rnorm hf.summable)
    rw [hg.tsum_eq, hf.tsum_eq] at hs
    refine ⟨_, hs, fun n => ?_⟩
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hR n)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    have h := mul_le_mul (hle k) (hlt (n-k)) (by positivity)
      ((show 0 ≤ |a k| * R ^ k by positivity).trans (hle k))
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk)),
      ← abs_mul] at h
    exact h

lemma pow (hR : 0 ≤ R) (ha : Majorized x R a y H) (j : ℕ) :
    Majorized x R (convPow a j) (y ^ j) (H ^ j) := by
  induction j with
  | zero => simpa [convPow] using (mono_aux (x := x) (R := R) 0 1)
  | succ j ih =>
    rw [convPow, pow_succ, pow_succ]
    exact mul hR ih ha

lemma vanishing (hx : |x| ≤ 1) (hR : 1 ≤ R) (ha : Majorized x R a y H)
    {d : ℕ} (hzero : ∀ k < d, a k = 0) :
    |y| * R ^ d ≤ H := by
  obtain ⟨g, hg, hle⟩ := ha.bound
  have h := ha.value.mul_right (R ^ d)
  have h1 := (rnorm h.summable)
  have hR0 : 0 ≤ R := by linarith
  have he : |y| * R ^ d = ‖∑' n, a n * x ^ n * R ^ d‖ := by
    rw [h.tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hR0 d)]
  rw [he, ← hg.tsum_eq]
  refine (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun n => ?_) hg.summable)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg hR0 d)]
  refine le_trans ?_ (hle n)
  by_cases hn : n < d
  · simp [hzero n hn]
  · have h2 := pow_le_one₀ (abs_nonneg x) hx (n := n)
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) h2)
      (pow_le_pow_right₀ hR (le_of_not_gt hn)) (by positivity) (abs_nonneg _)

end Majorized

#print axioms Majorized.mul
#print axioms Majorized.vanishing

end FibonacciNine
