import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith

/-!
# A comparison for the closest roots of consecutive polynomials

The indices run over the distinct roots. The weights stand for multiplicities
and the scores for nonnegative logarithms of inverse distances. The paper
supplies the two bounds on pair sums via translated resultants.
-/

open Finset

namespace FibonacciEight.CubicSeparation

noncomputable section
variable {R I J K : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype I] [Fintype J] [DecidableEq K]

/-- Only unequal pairs contribute. The internal sum counts both orders. -/
def pairs (x : I → K) (y : J → K) (g u : I → R) (h v : J → R) : R :=
  ∑ i, ∑ j, if x i = y j then 0 else (g i * h j) * min (u i) (v j)

/-- Every root other than a maximizer gets charged in two different orders. -/
theorem concentration (x : I → K) (hx : Function.Injective x) (g u : I → R)
    (hg : ∀ i, 1 ≤ g i) (hu : ∀ i, 0 ≤ u i)
    (k : I) (hk : ∀ i, u i ≤ u k) :
    2 * ((∑ i, g i * u i) - g k * u k) ≤ pairs x x g u g u := by
  classical
  let f (i j : I) := if x i = x j then (0 : R) else (g i * g j) * min (u i) (u j)
  have nn (i j) : 0 ≤ f i j := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by linarith [hg i]) (by linarith [hg j]))
        (le_min (hu i) (hu j))
  have edge (i : I) (hi : i ∈ univ.erase k) : g i * u i ≤ f i k := by
    have ne := (mem_erase.mp hi).1
    rw [show f i k = g i * g k * min (u i) (u k) from ite_eq_right (hx.ne ne),
      min_eq_left (hk i)]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by linarith [hg i]) (hg k)) (hu i)
  have other (i : I) (hi : i ∈ univ.erase k) : g i * u i ≤ f k i := by
    rw [show f k i = f i k by
      unfold f
      have ne := hx.ne (mem_erase.mp hi).1
      rw [ite_eq_right ne.symm, ite_eq_right ne, mul_comm (g k), min_comm]]
    exact edge i hi
  change _ ≤ ∑ i, ∑ j, f i j
  rw [← sum_erase_add _ _ (mem_univ k), add_sub_cancel_right, two_mul,
    ← sum_erase_add univ (fun i => ∑ j, f i j) (mem_univ k)]
  refine add_le_add (sum_le_sum fun i hi => (edge i hi).trans ?_)
    ((sum_le_sum other).trans ?_)
  · exact single_le_sum (fun j _ => nn i j) (mem_univ k)
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset k univ) (fun j _ _ => nn k j)

/-- An unequal pair of closest roots would cost at least the smaller
of their two weighted scores. -/
theorem cross (x : I → K) (y : J → K) (g u : I → R) (h v : J → R)
    (hg : ∀ i, 1 ≤ g i) (hu : ∀ i, 0 ≤ u i) (hh : ∀ j, 1 ≤ h j) (hv : ∀ j, 0 ≤ v j)
    (k : I) (l : J) (hne : x k ≠ y l) :
    min (g k * u k) (h l * v l) ≤ pairs x y g u h v := by
  let f (i : I) (j : J) := if x i = y j then (0 : R) else (g i * h j) * min (u i) (v j)
  have nn (i j) : 0 ≤ f i j := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by linarith [hg i]) (by linarith [hh j]))
        (le_min (hu i) (hv j))
  have edge : min (g k * u k) (h l * v l) ≤ f k l := by
    unfold f
    rw [ite_eq_right hne, mul_min_of_nonneg _ _ (mul_nonneg (by linarith [hg k])
      (by linarith [hh l]))]
    exact min_le_min
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith [hg k]) (hh l)) (hu k))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith [hh l]) (hg k)) (hv l))
  exact edge.trans ((single_le_sum (f := f k) (fun j _ => nn k j) (mem_univ l)).trans
    (single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => sum_nonneg fun j _ => nn i j) (mem_univ k)))

/-- With the constants of cubic_window.md the two closest roots coincide.
The hypotheses are on scores and products, with no simplicity assumption. -/
theorem closest_eq (x : I → K) (y : J → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (g u : I → R) (h v : J → R)
    (hg : ∀ i, 1 ≤ g i) (hu : ∀ i, 0 ≤ u i) (hh : ∀ j, 1 ≤ h j) (hv : ∀ j, 0 ≤ v j)
    (k : I) (l : J) (hk : ∀ i, u i ≤ u k) (hl : ∀ j, v j ≤ v l)
    (W W' : R) (hW : 0 < W) (hlo : W ≤ W') (hhi : 4 * W' ≤ 17 * W)
    (hs : 358 * W ≤ ∑ i, g i * u i) (hs' : 358 * W' ≤ ∑ j, h j * v j)
    (hp : pairs x x g u g u ≤ 84 * W) (hp' : pairs y y h v h v ≤ 84 * W')
    (hpq : pairs x y g u h v ≤ 60 * (W + W')) : x k = y l := by
  have left := concentration x hx g u hg hu k hk
  have right := concentration y hy h v hh hv l hl
  have large : 316 * W ≤ min (g k * u k) (h l * v l) :=
    le_min (by linarith) (by linarith)
  by_contra ne
  have le := large.trans ((cross x y g u h v hg hu hh hv k l ne).trans hpq)
  linarith

end
end FibonacciEight.CubicSeparation

#print axioms FibonacciEight.CubicSeparation.concentration
#print axioms FibonacciEight.CubicSeparation.cross
#print axioms FibonacciEight.CubicSeparation.closest_eq
