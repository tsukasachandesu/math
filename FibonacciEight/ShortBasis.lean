import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.Linarith

/-!
# Locating all short lattice vectors in a reduced basis

The size and consecutive-length conditions follow the convention of
`alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases`.  The two estimates
below use Mathlib's orthogonalization directly.  Reduction is an assumption.
-/

open Finset InnerProductSpace
namespace FibonacciEight
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} {b : Fin d → E} {R : ℝ}

abbrev gs (b : Fin d → E) := gramSchmidt ℝ b

def mu (b : Fin d → E) (i j : Fin d) : ℝ := ⟪gs b j, b i⟫_ℝ / ‖gs b j‖ ^ 2

def IsRed (b : Fin d → E) : Prop :=
  LinearIndependent ℝ b ∧ (∀ i j : Fin d, j < i → |mu b i j| ≤ 1 / 2) ∧
    (∀ i j : Fin d, i.val = j.val + 1 → ‖gs b j‖ ^ 2 ≤ 2 * ‖gs b i‖ ^ 2)

/-- The prefix ends at the last small Gram–Schmidt vector. It may be empty. -/
def inPrefix (b : Fin d → E) (R : ℝ) (j : Fin d) : Prop :=
  ∃ k : Fin d, j ≤ k ∧ ‖gs b k‖ ^ 2 ≤ R ^ 2

private lemma diagonal (j : Fin d) : ⟪gs b j, b j⟫_ℝ = ‖gs b j‖ ^ 2 := by
  rw [gramSchmidt_def'' ℝ b j, inner_add_right, inner_sum, sum_eq_zero]
  · rw [add_zero, real_inner_self_eq_norm_sq]
  intro i hi
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (mem_Iio.mp hi).ne', mul_zero]

private lemma norm_bound (hb : IsRed b) (j : Fin d) :
    ‖b j‖ ^ 2 ≤ ∑ i ∈ Iic j, ‖gs b i‖ ^ 2 := by
  rw [← Iio_insert, sum_insert (by simp), ← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [gramSchmidt_def'' ℝ b j]
  rw [inner_add_left, sum_inner, diagonal]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  rw [real_inner_smul_left]
  change mu b j i * ⟪gs b i, b j⟫_ℝ ≤ _
  have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hb.1))
  have h : ⟪gs b i, b j⟫_ℝ = mu b j i * ‖gs b i‖ ^ 2 := (div_mul_cancel₀ _ ne).symm
  rw [h, ← mul_assoc, ← sq]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← sq_abs]
  nlinarith [hb.2.1 j i (mem_Iio.mp hi), abs_nonneg (mu b j i)]

private lemma partial_sum (hb : IsRed b) (k : Fin d) :
    ∑ i ∈ Iic k, ‖gs b i‖ ^ 2 ≤ (2 ^ (k.val + 1) - 1) * ‖gs b k‖ ^ 2 := by
  cases d with
  | zero => exact k.elim0
  | succ d =>
    induction k using Fin.induction with
    | zero =>
      rw [show Iic (0 : Fin (d+1)) = {0} by ext; simp]
      norm_num
    | succ i ih =>
      have step : Iio i.succ = Iic i.castSucc := by ext; simp [Fin.lt_def, Fin.le_def]
      rw [← Iio_insert, sum_insert (by simp), step]
      have h := mul_le_mul_of_nonneg_left (hb.2.2 i.succ i.castSucc rfl)
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i.val+1)))
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      rw [pow_succ (2:ℝ) (i.val+1)]
      linarith

theorem prefix_bound (hb : IsRed b) {j : Fin d} (hj : inPrefix b R j) :
    ‖b j‖ ^ 2 ≤ (2 ^ d - 1) * R ^ 2 := by
  obtain ⟨k,hjk,hk⟩ := hj
  refine (norm_bound hb j).trans ((sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hjk)
    (fun _ _ _ => sq_nonneg _)).trans ((partial_sum hb k).trans ?_))
  have h : (1 : ℝ) ≤ 2 := by norm_num
  exact mul_le_mul (sub_le_sub (pow_le_pow_right₀ h k.isLt) le_rfl) hk
    (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ h))

/-- The last nonzero integer coefficient is detected by a single inner product. -/
theorem support_in_prefix (hb : LinearIndependent ℝ b) (c : Fin d → ℤ)
    (h : ‖∑ i, (c i : ℝ) • b i‖ ^ 2 ≤ R ^ 2) (j : Fin d) (hj : c j ≠ 0) :
    inPrefix b R j := by
  let S := univ.filter (fun i => c i ≠ 0)
  have hj' : j ∈ S := by simp [S,hj]
  obtain ⟨k,hk,top⟩ := exists_max_image S id ⟨j,hj'⟩
  refine ⟨k, top j hj', le_trans ?_ h⟩
  have hv := abs_real_inner_le_norm (gs b k) (∑ i, (c i : ℝ) • b i)
  rw [inner_sum, sum_eq_single_of_mem k (mem_univ k), real_inner_smul_right, diagonal,
    abs_mul, abs_of_nonneg (sq_nonneg ‖gs b k‖)] at hv
  · have ha : 1 ≤ |(c k : ℝ)| := by exact_mod_cast Int.one_le_abs (mem_filter.mp hk).2
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (gramSchmidt_ne_zero k hb))).mp
    rw [← sq]
    exact (le_mul_of_one_le_left (sq_nonneg _) ha).trans hv
  intro i _ hi
  by_cases hc : c i = 0
  · simp [hc]
  have lt : i < k := lt_of_le_of_ne (top i (by simp [S,hc])) hi
  rw [real_inner_smul_right, gramSchmidt_inv_triangular ℝ b lt, mul_zero]

end
end FibonacciEight

#print axioms FibonacciEight.prefix_bound
#print axioms FibonacciEight.support_in_prefix
