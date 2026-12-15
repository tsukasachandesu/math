import Mathlib.Tactic.Ring

/-!
# Polynomial identities for the real section in cubic_elliptic.md

The analytic zero counts and the sign at a pole are separate inputs.
All algebra below is valid over a commutative ring, without division.
-/

namespace FibonacciEight.EllipticCubic

section
variable {R : Type*} [CommRing R]

/-- Twice the negative of the left side of (E3). -/
def dup (c x y p : R) : R := c * p^2 - (y+c) * (2*x + c*y - c^2)

def r3 (c x y z p q : R) : R := (x+c*y)*q + y*(z+c)*p

def r4 (c x y z p q : R) : R :=
  c^2*(p+q) - 2*x*q + y^2*q - z^2*p + p*q*(p+q)

/-- The equation from (E5) also gives the factorization used to square (E4). -/
theorem factor (c d x y : R) :
    (x+c*y)^2 * (y-c) - c*(y^2-d)*(2*x+c*y-c^2) =
      (y+c)*x*(x-c^2) - c*(x-d)*(2*x+c*y-c^2) := by
  ring

/-- A division-free form of the reduction of R₄. -/
theorem reduction (c x y z p q : R) :
    c * r4 c x y z p q - 2*y * r3 c x y z p q =
      q * dup c x y p + p * dup c (y^2) z q := by
  unfold r4 r3 dup
  ring

/-- Eight times (E6) before substituting the functions. -/
def mixed (c x y z p q : R) : R :=
  r4 c x y z p q - 2 * r3 c x y z p q - 2 * dup c (y^2) z q

/-- Both duplication identities and (E4) imply that the combination vanishes. -/
theorem mixed_zero [IsDomain R] (c x y z p q : R) (hc : c ≠ 0)
    (ha : dup c x y p = 0) (hb : dup c (y^2) z q = 0) (hr : r3 c x y z p q = 0) :
    mixed c x y z p q = 0 := by
  have h := reduction c x y z p q
  rw [hr, ha, hb, mul_zero, sub_zero, mul_zero, mul_zero, add_zero] at h
  unfold mixed
  rw [(mul_eq_zero.mp h).resolve_left hc, hr, hb, mul_zero, sub_zero, sub_zero]

/-- Homogeneity leaves just one cubic in the V variables. -/
theorem pure_cubic (a b d : R) :
    mixed 0 (a^2) b d (b-2*a) (d-2*b) = 8*a*b*d := by
  unfold mixed r4 r3 dup
  ring

end

/-- Twice the sum of numerator indices minus twice the sum of denominator
indices in (B5), with the decay of (E10) subtracted. -/
theorem index_balance (s e j v : ℤ) :
    2 * (s*(s+e-v) + s*(s-1) + (s-1)*(s+e+2*j) + v) - s*(s-1) -
      (2*j*(j+1) + 2*(s-1-j)*(s-j) + v*(v+1) + (s-1-v)*(s-v)) -
      2 * (s^2 + (2*s+1)*(e+2*j)) =
    -2 * (2*e + 2*j^2 + 6*j + v^2) := by
  ring

end FibonacciEight.EllipticCubic

#print axioms FibonacciEight.EllipticCubic.factor
#print axioms FibonacciEight.EllipticCubic.reduction
#print axioms FibonacciEight.EllipticCubic.mixed_zero
#print axioms FibonacciEight.EllipticCubic.pure_cubic
#print axioms FibonacciEight.EllipticCubic.index_balance
