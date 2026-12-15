import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-! The change of local coordinates, and the required jet orders, are inputs.
Use a valuation ring for R, its fraction field for K, and its residue field for k.
No topology is needed in this part of the argument. -/
open Polynomial
namespace FibonacciEight
variable {K R k I J : Type*} [Field K] [CommRing R] [Field k]
variable [Fintype I] [Fintype J] [DecidableEq J]

/-- Column extraction as in OAI/Computability/RationalHitting/Wronskian.lean.
The element being raised to powers can be any polynomial. -/
theorem det_order (A : Matrix J J K[X]) (a : K[X]) (d : J → ℕ)
    (h : ∀ i j, a ^ d j ∣ A i j) : a ^ (∑ j, d j) ∣ A.det := by
  choose B hB using h
  have hA : A = Matrix.of (fun i j => a ^ d j * (Matrix.of B) i j) :=
    Matrix.ext fun i j => hB i j
  rw [hA, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- Distinct points in characteristic zero may all reduce to 1. Their orders
then add, provided one first divides by the monic product upstairs. -/
theorem reduce_orders (incl : R →+* K) (hinj : Function.Injective incl) (red : R →+* k)
    (D : R[X]) (x : I → R) (hx : Function.Injective x) (hred : ∀ i, red (x i) = 1)
    (b : ℕ) (hd : ∀ i, (X - C (incl (x i))) ^ b ∣ D.map incl) :
    (X - 1) ^ (Fintype.card I * b) ∣ D.map red := by
  let F (i : I) := (X - C (x i)) ^ b
  have hF := monic_prod_of_monic Finset.univ F fun i _ => (monic_X_sub_C _).pow b
  have hw : (∏ i, F i) ∣ D := by
    apply (Polynomial.map_dvd_map incl hinj hF).mp
    simp only [Polynomial.map_prod, F, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    apply Fintype.prod_dvd_of_coprime _ hd
    intro i j hij
    have hn := (hinj.comp hx).ne hij
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))).pow
  have h := Polynomial.map_dvd red hw
  simpa only [Polynomial.map_prod, F, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, hred, C_1, Finset.prod_const, Finset.card_univ,
    ← pow_mul, Nat.mul_comm b] using h

/-- A single nonzero coefficient below the predicted order rules out all
the given local determinant divisibilities at once. -/
theorem minor_obstruction (incl : R →+* K) (hinj : Function.Injective incl)
    (red : R →+* k) (D : R[X]) (x : I → R) (hx : Function.Injective x)
    (hred : ∀ i, red (x i) = 1) (A : I → Matrix J J K[X]) (d : J → ℕ)
    (hdet : ∀ i, (A i).det ∣ D.map incl)
    (n : ℕ) (hn : n < Fintype.card I * ∑ j, d j)
    (hc : (taylor 1 (D.map red)).coeff n ≠ 0) :
    ¬ ∀ i r j, (X - C (incl (x i))) ^ d j ∣ A i r j := by
  intro hall
  obtain ⟨Q,hQ⟩ := reduce_orders incl hinj red D x hx hred (∑ j, d j)
    fun i => (det_order (A i) _ d (hall i)).trans (hdet i)
  apply hc
  apply X_pow_dvd_iff.mp _ n hn
  rw [hQ, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_one, add_sub_cancel_right]
  exact dvd_mul_right _ _

end FibonacciEight
#print axioms FibonacciEight.det_order
#print axioms FibonacciEight.reduce_orders
#print axioms FibonacciEight.minor_obstruction
