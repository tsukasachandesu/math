import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite spans of semilinear shifts

The map need not be invertible. Membership in the full orbit span is a
separate hypothesis, as are all estimates for the resulting coefficients.
-/

open Submodule Module Function
namespace FibonacciEight
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {σ : K →+* K} (T : V →ₛₗ[σ] V) (f : V)

def firstShifts (n : ℕ) : Submodule K V :=
  span K (Set.range fun i : Fin n => T^[i.val] f)

def allShifts : Submodule K V :=
  span K (Set.range fun i : ℕ => T^[i] f)

private lemma first_mono : Monotone (firstShifts T f) := by
  intro m n h
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE h,rfl⟩

private lemma first_le (n : ℕ) : firstShifts T f n ≤ allShifts T f := by
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,rfl⟩

/-- A single step without growth proves stability under every further shift. -/
theorem firstShifts_stable {n : ℕ}
    (h : firstShifts T f (n+1) ≤ firstShifts T f n) :
    firstShifts T f n = allShifts T f := by
  refine le_antisymm (first_le T f n) (span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  change T^[i] f ∈ firstShifts T f n
  induction i with
  | zero => exact h (subset_span ⟨(0 : Fin (n+1)),rfl⟩)
  | succ i ih =>
    rw [iterate_succ_apply']
    apply h
    generalize T^[i] f = y at ih ⊢
    unfold firstShifts at ih
    induction ih using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact subset_span ⟨j.succ, iterate_succ_apply' T j.val f⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a _ _ hx => rw [T.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- Only the dimension of the orbit span matters. -/
theorem firstShifts_eq [FiniteDimensional K (allShifts T f)] (n : ℕ)
    (hd : finrank K (allShifts T f) ≤ n) :
    firstShifts T f n = allShifts T f := by
  by_contra h
  have proper (j : ℕ) (hj : j ≤ n) : firstShifts T f j < allShifts T f :=
    lt_of_le_of_lt (first_mono T f hj) (lt_of_le_of_ne (first_le T f n) h)
  have growth (j : ℕ) (hj : j ≤ n) : j ≤ finrank K (firstShifts T f j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : firstShifts T f j < firstShifts T f (j+1) :=
        lt_of_le_not_ge (first_mono T f (Nat.le_succ _))
          (fun h₀ => (proper j (by omega)).ne (firstShifts_stable T f h₀))
      have : FiniteDimensional K (firstShifts T f (j+1)) :=
        Submodule.finiteDimensional_of_le (first_le T f (j+1))
      exact (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt hlt)
  exact (not_lt_of_ge hd) ((growth n le_rfl).trans_lt (finrank_lt_finrank_of_lt (proper n le_rfl)))

/-- For a target such as the constant 1, extract a combination with indices
0 through D−1, where D is the ambient dimension. -/
theorem finite_shift_certificate [FiniteDimensional K V] {w : V}
    (hw : w ∈ allShifts T f) :
    ∃ c : Fin (finrank K V) → K, ∑ i, c i • T^[i.val] f = w := by
  rw [← firstShifts_eq T f _ (Submodule.finrank_le _)] at hw
  exact (mem_span_range_iff_exists_fun K).mp hw

end
end FibonacciEight

#print axioms FibonacciEight.firstShifts_stable
#print axioms FibonacciEight.firstShifts_eq
#print axioms FibonacciEight.finite_shift_certificate
