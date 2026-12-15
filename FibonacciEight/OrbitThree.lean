import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

open Polynomial
namespace FibonacciEight
noncomputable section
variable {K : Type*} [Field K]

private theorem remove_constant {a : K} {D B : K[X]}
    (ha : a ≠ 0) (h : D ∣ C a * B) : D ∣ B := by
  have h' := dvd_mul_of_dvd_right h (C a⁻¹)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, C_1, one_mul] at h'

private theorem split3 {A B C₂ D : K[X]} {d : K}
    (h2 : (2:K) ≠ 0) (hd : d ≠ 0)
    (h0 : D ∣ A + X * B + X ^ 2 * C₂)
    (hp : D ∣ A + (X + C d) * B + (X + C d) ^ 2 * C₂)
    (hm : D ∣ A + (X - C d) * B + (X - C d) ^ 2 * C₂) :
    D ∣ A ∧ D ∣ B ∧ D ∣ C₂ := by
  have hc : D ∣ C₂ := by
    apply remove_constant (mul_ne_zero h2 (pow_ne_zero 2 hd))
    convert dvd_sub (dvd_add hp hm) (dvd_add h0 h0) using 1
    rw [map_mul, map_pow, map_ofNat]
    ring
  have hb : D ∣ B := by
    apply remove_constant (mul_ne_zero h2 hd)
    convert dvd_sub (dvd_sub hp hm) (dvd_mul_of_dvd_right hc (4*X*C d)) using 1
    rw [map_mul, map_ofNat]
    ring
  refine ⟨?_, hb, hc⟩
  convert dvd_sub (dvd_sub h0 (dvd_mul_of_dvd_right hc (X^2))) (dvd_mul_of_dvd_right hb X) using 1
  ring

variable [CharP K 3]

/-- In characteristic 3, a translate by d with d² = -1 fixes X³ + X. -/
theorem invariant3 (P : K[X]) {d : K} (hd : d^2 = -1) :
    taylor d (P.comp (X^3+X)) = P.comp (X^3+X) := by
  have h : d^3 + d = 0 := by rw [pow_succ, hd]; ring
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [taylor_apply, comp_assoc, ← taylor_apply, map_add, taylor_pow, taylor_X, add_pow_char]
  rw [show (X : K[X])^3 + C d ^ 3 + (X + C d) = X^3 + X + C (d^3 + d) by
    rw [map_add, map_pow]; ring, h, C_0, add_zero]

/-- The three reduced specializations test the three coefficient polynomials
in the free basis 1, X, X² over K[X³+X]. D need not be separable. -/
theorem triple_test (P A B C₂ D : K[X]) {d : K} (hd : d^2 = -1)
    (he : P = A.comp (X^3+X) + X * B.comp (X^3+X) + X^2 * C₂.comp (X^3+X))
    (h0 : D ∣ P) (hp : D ∣ taylor d P) (hm : D ∣ taylor (-d) P) :
    D ∣ A.comp (X^3+X) ∧ D ∣ B.comp (X^3+X) ∧ D ∣ C₂.comp (X^3+X) := by
  have hne : d ≠ 0 := by
    rintro rfl
    simp at hd
  have h2 : (2:K) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide)
    simpa using h
  have hd' : (-d)^2 = -1 := by rwa [neg_sq]
  rw [he] at h0 hp hm
  simp only [map_add, taylor_mul, taylor_pow, taylor_X, invariant3 _ hd] at hp
  simp only [map_add, taylor_mul, taylor_pow, taylor_X, invariant3 _ hd',
    map_neg, ← sub_eq_add_neg] at hm
  exact split3 h2 hne h0 hp hm
end
end FibonacciEight
#print axioms FibonacciEight.invariant3
#print axioms FibonacciEight.triple_test

namespace FibonacciEight
open Polynomial
variable {K : Type*} [Field K] [CharP K 3]

/-- The map X ↦ X³ + X preserves the order at a point, in the direction
needed to test the power p by division rather than ordinary derivatives. -/
theorem compress_order (a : K) (n : ℕ) (F : K[X])
    (h : (X - C a)^n ∣ F.comp (X^3+X)) :
    (X - C (a^3+a))^n ∣ F := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have h₁ : X - C a ∣ F.comp (X^3+X) := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
    rw [dvd_iff_isRoot, IsRoot.def, eval_comp, eval_add, eval_pow, eval_X] at h₁
    obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr h₁ : X - C (a^3+a) ∣ F)
    have he : X^3 + X - C (a^3+a) = (X-C a) * ((X-C a)^2 + 1) := by
      rw [map_add, map_pow, mul_add, ← pow_succ', sub_pow_char]
      ring
    rw [hQ, mul_comp, sub_comp, X_comp, C_comp, he, mul_assoc, pow_succ',
      mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at h
    have hc : IsCoprime (X-C a) ((X-C a)^2 + 1) := ⟨-(X-C a), 1, by ring⟩
    rw [hQ, pow_succ']
    exact mul_dvd_mul_left _ (ih Q (hc.pow_left.dvd_of_dvd_mul_left h))

end FibonacciEight
#print axioms FibonacciEight.compress_order

namespace FibonacciEight
variable {K : Type*} [Field K] [CharP K 3]

/-- A degree bound retaining the degree loss at infinity.
Here G is the nonzero reduction of a primitive polynomial of original degree g;
the hypothesis on the reduced quotient Q records the pre-reduction bound.
One can take H to be a gcd by supplying Bezout coefficients U,V,W. -/
theorem ternary_bound (P A B C₂ G Q U V W H : K[X]) {d : K} (hd : d^2 = -1)
    (p g r : ℕ)
    (he : P = A.comp (X^3+X) + X * B.comp (X^3+X) + X^2 * C₂.comp (X^3+X))
    (hQ : P = G^p * Q) (hq : p*g + Q.natDegree ≤ r)
    (hp : G^p ∣ taylor d P) (hm : G^p ∣ taylor (-d) P)
    (hH : H = U*A + V*B + W*C₂) (hn : H ≠ 0) :
    p*g + P.natDegree ≤ r + 3*H.natDegree := by
  obtain ⟨ha,hb,hc⟩ := triple_test P A B C₂ (G^p) hd he ⟨Q,hQ⟩ hp hm
  have hz : (X^3+X : K[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]; decide
  have hdvd : G^p ∣ H.comp (X^3+X) := by
    rw [hH, add_comp, add_comp, mul_comp, mul_comp, mul_comp]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_mul_of_dvd_right hc _)
  have hn' : H.comp (X^3+X) ≠ 0 := by
    intro hz'
    have h := natDegree_comp (p := H) (q := (X^3+X : K[X]))
    rw [hz', natDegree_zero, hz] at h
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
    rw [hconst, C_comp, ← hconst] at hz'
    exact hn hz'
  have hle := Polynomial.natDegree_le_of_dvd hdvd hn'
  rw [natDegree_comp, hz] at hle
  have hdeg : P.natDegree ≤ (G^p).natDegree + Q.natDegree := by
    rw [hQ]; exact natDegree_mul_le
  omega
end FibonacciEight
#print axioms FibonacciEight.ternary_bound
