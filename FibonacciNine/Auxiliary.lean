import OrbitValues

/-!
An integer polynomial with rectangular degree bounds.
The coefficient test at zero is performed on `A^e P(z, B/A)`, so it only
uses finite sums. The polynomial can have lower actual degrees.
-/

open Finset

noncomputable section

namespace FibonacciNine

structure Aux where
  n : ℕ
  e : ℕ
  c : ℕ → ℕ → ℤ

namespace Aux

variable (P : Aux)

/-- Homogenize the second argument only. -/
def applyH {R : Type*} [CommRing R] (x y d : R) : R :=
  ∑ j ∈ range (P.e+1), ∑ i ∈ range (P.n+1), (P.c i j : R) * x ^ i * (y ^ j * d ^ (P.e-j))

def eval {R : Type*} [CommRing R] (x y : R) : R := P.applyH x y 1

lemma map_applyH {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (x y d : R) :
    g (P.applyH x y d) = P.applyH (g x) (g y) (g d) := by
  simp only [applyH, map_sum, map_mul, map_intCast, map_pow]

lemma homogenize {R : Type*} [CommRing R] (x y d : R) :
    P.applyH x (y*d) d = P.eval x y * d ^ P.e := by
  simp only [applyH, eval, mul_pow, one_pow, mul_one, sum_mul]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [mul_assoc (y^j), ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

def mass : ℝ := ∑ j ∈ range (P.e+1), ∑ i ∈ range (P.n+1), |(P.c i j : ℝ)|

def expand : SeqR := fun k =>
  ∑ j ∈ range (P.e+1), ∑ i ∈ range (P.n+1),
    conv (mono i (P.c i j)) (conv (convPow b j) (convPow a (P.e-j))) k

def orderTest : Prop := ∀ k < 2 * P.n + 1, P.expand k = 0

def major (R G : ℝ) : ℝ :=
  ∑ j ∈ range (P.e+1), ∑ i ∈ range (P.n+1),
    |(P.c i j : ℝ)| * R ^ i * (G ^ j * G ^ (P.e-j))

lemma major_expand {x : ℝ} {r : ℕ} (hr : 1 ≤ r) (hx : |x| ≤ 1) :
    Majorized x (2 ^ r) P.expand (P.applyH x (B x) (A x)) (P.major (2 ^ r) (growth r)) := by
  unfold expand applyH major
  have hr0 : (0:ℝ) ≤ 2 ^ r := by positivity
  refine Majorized.sum hr0 fun j _ => Majorized.sum hr0 fun i _ => ?_
  exact (Majorized.mono_aux _ _).mul hr0
    (((major_b hr hx).pow hr0 j).mul hr0 ((major_a hr hx).pow hr0 (P.e-j)))

lemma major_le {R G : ℝ} (hR : 1 ≤ R) (hG : 0 ≤ G) :
    P.major R G ≤ P.mass * R ^ P.n * G ^ P.e := by
  simp only [major, mass, sum_mul]
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)) (by positivity)

/-- Archimedean decay along every positive shift, uniformly in the shift. -/
theorem small_eval {m r : ℕ} (hm : m ≠ 0) (hr : 1 ≤ r) (ho : P.orderTest)
    (hc : P.mass ≤ 2 ^ (P.e * r ^ 2)) :
    |P.eval (q ^ m) (f (q ^ m))| * 2 ^ (r * P.n) ≤ 2 ^ (14 * (P.e * r ^ 2)) := by
  have hR : (1:ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hR0 : (0:ℝ) < 2 ^ r := by positivity
  have hi := (P.major_expand hr (orbit_le m)).vanishing (orbit_le m) hR ho
  rw [B_eq (orbit_le m), homogenize, abs_mul, abs_pow] at hi
  have hu := hi.trans (P.major_le hR (show 0 ≤ growth r by unfold growth; positivity))
  have hl : |P.eval (q ^ m) (f (q ^ m))| * |A (q ^ m)| ^ P.e * (2 ^ r) ^ P.n ≤
      P.mass * growth r ^ P.e := by
    apply le_of_mul_le_mul_right _ (pow_pos hR0 P.n)
    rw [mul_assoc _ (growth r ^ P.e), mul_comm (growth r ^ P.e),
      ← mul_assoc P.mass, mul_assoc _ ((2 ^ r) ^ P.n), ← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)).trans hu
  calc
    _ ≤ |P.eval (q ^ m) (f (q ^ m))| * 2 ^ (r * P.n) * (4 * |A (q ^ m)|) ^ P.e :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (A_lower hm))
    _ = |P.eval (q ^ m) (f (q ^ m))| * |A (q ^ m)| ^ P.e * (2 ^ r) ^ P.n * 4 ^ P.e := by
      rw [pow_mul, mul_pow]; ring
    _ ≤ 2 ^ (P.e * r ^ 2) * growth r ^ P.e * 4 ^ P.e :=
      mul_le_mul_of_nonneg_right
        (hl.trans (mul_le_mul_of_nonneg_right hc (by unfold growth; positivity))) (by positivity)
    _ ≤ _ := by
      rw [growth, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have hh : P.e ≤ P.e * r ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith

end Aux

#print axioms Aux.homogenize
#print axioms Aux.major_expand
#print axioms Aux.small_eval

end FibonacciNine
