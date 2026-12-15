import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Denominators of the two compressed interpolation blocks

We check the cutoff (B4), divisibility of consecutive Fibonacci blocks,
and the simultaneous divisibility for high and low rows in (B5)-(B6).
Here we use the unreduced multiplier ∏_{j=1}^{m-1} F_{2j}. The paper
reduces this multiplier by counting the ranks of prime powers.
-/

namespace FibonacciEight.CubicLift

open Nat Finset

/-- The floor in the truncation of the fourth series matters. -/
theorem cutoff {m u s b k x y z : ℕ} (hu : u + 28 ≤ 4 * m)
    (hb : b < 4) (hs : u + 14 = 4 * s + b)
    (hz : (4 * m - u - 20) / 16 + 1 ≤ z)
    (hk : k < 3 * m) (he : x + 2 * y + 4 * z + s = k) :
    x + 2 * y ≤ 2 * m + 1 ∧ x + 2 * y + 4 * z ≤ 3 * m - 1 := by
  omega

/-- Product at the indices r(s+1), …, r(s+l). -/
def block (r s l : ℕ) : ℕ := ∏ i ∈ range l, fib (r * (s + (i + 1)))

private theorem last (r s l : ℕ) :
    block r s (l+1) = block r s l * fib (r * (s + (l+1))) := by
  exact prod_range_succ _ _

private theorem first (r s l : ℕ) :
    block r s (l+1) = fib (r * (s+1)) * block r (s+1) l := by
  unfold block
  rw [prod_range_succ', mul_comm]
  simp only [show ∀ i : ℕ, s + (i + 1 + 1) = s + 1 + (i + 1) by intro i; omega]

/-- The Fibonacci binomial divisibility holds for every fixed positive step.
We use it at steps 1 and 2, without any coprimality assumptions. -/
theorem block_dvd (r : ℕ) (hr : 0 < r) (s l : ℕ) : block r 0 l ∣ block r s l := by
  induction l generalizing s with
  | zero => simp [block]
  | succ l ih =>
    induction s with
    | zero => exact dvd_refl _
    | succ s is =>
      have hrl : 0 < r * (l+1) := Nat.mul_pos hr (Nat.succ_pos _)
      have h := fib_add (r * (s+1)) (r * (l+1) - 1)
      rw [Nat.add_assoc, Nat.sub_add_cancel hrl, ← Nat.mul_add] at h
      have recurrence : block r (s+1) (l+1) =
          block r s (l+1) * fib (r * (l+1) - 1) +
          block r (s+1) l * fib (r * (l+1)) * fib (r * (s+1) + 1) := by
        rw [last r (s+1), first r s, h]
        ring
      rw [recurrence]
      refine Nat.dvd_add (dvd_mul_of_dvd_left is _) (dvd_mul_of_dvd_left ?_ _)
      rw [last, Nat.zero_add]
      exact mul_dvd_mul (ih _) (dvd_refl _)

theorem split_dvd (r : ℕ) (hr : 0 < r) (a b : ℕ) :
    block r 0 a * block r 0 b ∣ block r 0 (a+b) := by
  have h : block r 0 (a+b) = block r 0 a * block r a b := by
    unfold block
    rw [prod_range_add]
    simp only [Nat.zero_add, Nat.add_assoc]
  rw [h]
  exact mul_dvd_mul (dvd_refl _) (block_dvd r hr a b)

/-- Low row i and high rows m+eps+2j have the same parity. -/
theorem low_row {m v i eps : ℕ} (hvi : v < i) (hi : i < m)
    (he : eps < 2) (hp : i % 2 = (m+eps) % 2) :
    fib (i-v) ∣ ∏ j ∈ range m, fib (m+eps+2*j-v) := by
  let d := i-v
  have hd : 0 < 2*d := by unfold d; omega
  let t := (m-i-1)/(2*d)+1
  let a := i + 2*d*t
  have hm := Nat.mod_add_div (m-i-1) (2*d)
  have hr := Nat.mod_lt (m-i-1) hd
  have ha : a = i + (2*d*((m-i-1)/(2*d)) + 2*d) := by
    unfold a t
    rw [Nat.mul_add, Nat.mul_one]
  have hd' : d < m := by unfold d; omega
  have hmin : m ≤ a := by omega
  have hmax : a < 3*m := by omega
  have ha' : a = i + 2*(d*t) := by unfold a; rw [Nat.mul_assoc]
  let j := (a-m-eps)/2
  have hj : j < m := by unfold j; omega
  have hj' : m+eps+2*j = a := by unfold j; omega
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun j => fib (m+eps+2*j-v))
    (mem_range.mpr hj))
  rw [hj']
  refine Nat.fib_dvd _ _ ?_
  change d ∣ a - v
  have hsub : a - v = d + 2*d*t := by unfold a d; omega
  rw [hsub]
  exact Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

/-- The three denominator products and a possible low-row factor divide
the numerator times the full even block. The last two numerator blocks
are the two consecutive intervals on either side of the omitted shift. -/
theorem clear_denominators (a b v w s t N F : ℕ) (hF : F ∣ N) :
    (block 2 0 a * block 2 0 b) * (block 1 0 v * block 1 0 w) * F ∣
      block 2 0 (a+b) * (block 1 s v * block 1 t w) * N :=
  mul_dvd_mul (mul_dvd_mul (split_dvd 2 (by decide) a b)
    (mul_dvd_mul (block_dvd 1 (by decide) s v) (block_dvd 1 (by decide) t w))) hF

end FibonacciEight.CubicLift

#print axioms FibonacciEight.CubicLift.cutoff
#print axioms FibonacciEight.CubicLift.block_dvd
#print axioms FibonacciEight.CubicLift.split_dvd
#print axioms FibonacciEight.CubicLift.low_row
#print axioms FibonacciEight.CubicLift.clear_denominators
