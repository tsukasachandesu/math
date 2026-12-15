import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

open Finset

namespace FibonacciEight
variable {ι R : Type*} [Fintype ι] [LinearOrder ι]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For the logarithmic barrier use weights κ/(i-j)^2 off the diagonal. -/
def barrierFlux (w : ι → ι → R) (x : ι → R) (i : ι) :=
  (∑ j ∈ univ.filter (· < i), w i j * max (x j - x i) 0 ^ 2) -
  (∑ j ∈ univ.filter (i < ·), w i j * max (x i - x j) 0 ^ 2)

/-- A strict lower barrier on the interior forces a strict pointwise bound.
The analytic barrier estimate and the arithmetic bound are inputs. -/
theorem barrier_comparison (w : ι → ι → R) (hw : ∀ i j, 0 ≤ w i j)
    (x z : ι → R) (h : R) (S : Finset ι)
    (boundary : ∀ i, i ∉ S → z i ≤ x i)
    (arithmetic : ∀ i ∈ S, barrierFlux w x i ≤ h)
    (barrier : ∀ i ∈ S, h < barrierFlux w z i) :
    ∀ i ∈ S, z i < x i := by
  intro i hi
  by_contra! hbad
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image (fun j => x j - z j) ⟨i, hi⟩
  have hdiff (j : ι) : z j - z k ≤ x j - x k := by
    by_cases hj : j ∈ S
    · linarith [hmin j hj]
    · linarith [hmin i hi, boundary j hj]
  have cmp : barrierFlux w z k ≤ barrierFlux w x k := by
    apply sub_le_sub
    · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hdiff j) le_rfl) 2) (hw k j)
    · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2) (hw k j)
      linarith [hdiff j]
  exact (barrier k hk).not_ge (cmp.trans (arithmetic k hk))

end FibonacciEight
#print axioms FibonacciEight.barrier_comparison
