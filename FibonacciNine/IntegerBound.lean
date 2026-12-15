import Auxiliary
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

/-! An elementary norm estimate, with all number-field constants explicit. -/

open NumberField Finset
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable {K : Type*} [Field K] [NumberField K]

theorem integer_bound (σ : K →+* ℝ) (a : 𝓞 K) (ha : a ≠ 0) :
    1 ≤ |σ a| * house (a : K) ^ (Module.finrank ℚ K - 1) := by
  have h0 : (Algebra.norm ℤ a) ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 : (1:ℝ) ≤ |((Algebra.norm ℤ a : ℤ) : ℝ)| := by
    exact_mod_cast (Int.one_le_abs h0)
  have h := norm_norm_le_norm_mul_house_pow (a : K) (Complex.ofRealHom.comp σ)
  rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast,
    RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at h
  exact h1.trans h

namespace Aux

variable (P : Aux)

lemma house_bound (x y d : K) {M : ℝ} (hM : 1 ≤ M)
    (hx : house x ≤ M) (hy : house y ≤ M) (hd : house d ≤ M) :
    house (P.applyH x y d) ≤ P.mass * M ^ (P.n + P.e) := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  simp only [applyH, mass, sum_mul]
  refine (house_sum_le_sum_house _ _).trans (sum_le_sum fun j hj =>
    (house_sum_le_sum_house _ _).trans (sum_le_sum fun i hi => ?_))
  have hi' : i ≤ P.n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' : j ≤ P.e := Nat.le_of_lt_succ (mem_range.mp hj)
  have hm : house ((P.c i j : K) * x ^ i) ≤ |(P.c i j : ℝ)| * M ^ P.n := by
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast, Int.cast_abs, house_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (house_nonneg _) hx _).trans (pow_le_pow_right₀ hM hi')) (abs_nonneg _)
  have hn : house (y ^ j * d ^ (P.e - j)) ≤ M ^ P.e := by
    refine (house_mul_le _ _).trans ?_
    rw [house_pow, house_pow]
    calc
      _ ≤ M ^ j * M ^ (P.e - j) := mul_le_mul
        (pow_le_pow_left₀ (house_nonneg _) hy _) (pow_le_pow_left₀ (house_nonneg _) hd _)
        (pow_nonneg (house_nonneg _) _) (by positivity)
      _ = M ^ P.e := by rw [← pow_add, Nat.add_sub_of_le hj']
  rw [pow_add, ← mul_assoc |(P.c i j : ℝ)|]
  exact (house_mul_le _ _).trans (mul_le_mul hm hn (house_nonneg _) (by positivity))

end Aux

#print axioms integer_bound
#print axioms Aux.house_bound

end FibonacciNine
