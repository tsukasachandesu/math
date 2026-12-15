import Reciprocal
import Mathlib.Tactic.LinearCombination

/-! The two real embeddings of the order ℤ[φ], with the norm written explicitly. -/

open Real Finset
open scoped goldenRatio

noncomputable section

namespace FibonacciNine

/-- Simultaneous membership in the two conjugate coordinates of the same lattice point. -/
def Pair (x y : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b * φ ∧ y = a + b * ψ

namespace Pair

variable {x y z w : ℝ}

lemma int (n : ℤ) : Pair n n := ⟨n, 0, by simp, by simp⟩
lemma nat (n : ℕ) : Pair n n := by simpa using int n
lemma root : Pair φ ψ := ⟨0, 1, by simp, by simp⟩
lemma conj : Pair ψ φ := ⟨1, -1, by simp; linarith [goldenRatio_add_goldenConj],
  by simp; linarith [goldenRatio_add_goldenConj]⟩
lemma sqrt : Pair (√5) (-√5) := by
  refine ⟨-1, 2, ?_, ?_⟩ <;> push_cast <;> linarith [goldenRatio_add_goldenConj,
    goldenRatio_sub_goldenConj]

lemma add (h : Pair x y) (g : Pair z w) : Pair (x+z) (y+w) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := g
  exact ⟨a+c, b+d, by push_cast; ring, by push_cast; ring⟩

lemma neg (h : Pair x y) : Pair (-x) (-y) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨-a, -b, by push_cast; ring, by push_cast; ring⟩

lemma mul (h : Pair x y) (g : Pair z w) : Pair (x*z) (y*w) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := g
  refine ⟨a*c+b*d, a*d+b*c+b*d, ?_, ?_⟩ <;> push_cast
  · linear_combination (b:ℝ)*d * goldenRatio_sq
  · linear_combination (b:ℝ)*d * goldenConj_sq

lemma pow (h : Pair x y) (n : ℕ) : Pair (x^n) (y^n) := by
  induction n with
  | zero => simpa using nat 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- A nonzero lattice point has absolute norm at least one. -/
theorem small (h : Pair x y) (hxy : |x * y| < 1) : x = 0 := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  have hN : ((a : ℝ) + b * φ) * (a + b * ψ) = ↑(a^2 + a*b - b^2 : ℤ) := by
    push_cast
    linear_combination (a:ℝ)*b * goldenRatio_add_goldenConj +
      (b:ℝ)^2 * goldenRatio_mul_goldenConj
  rw [hN] at hxy
  have hu : |a^2 + a*b - b^2| < (1:ℤ) := by exact_mod_cast hxy
  have hz : a^2 + a*b - b^2 = 0 := by have := abs_lt.mp hu; omega
  rw [hz, Int.cast_zero] at hN
  rcases mul_eq_zero.mp hN with h0 | h0
  · exact h0
  by_cases hb : b = 0
  · simpa [hb] using h0
  exfalso
  apply goldenConj_irrational.ne_rat (-(a:ℚ)/b)
  push_cast
  apply (eq_div_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)).mpr
  linarith

lemma clear (a b : ℚ) :
    ∃ d : ℕ, 0 < d ∧ Pair (d * ((a:ℝ) + b * √5)) (d * ((a:ℝ) - b * √5)) := by
  refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
  have ha : (a.den:ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hb : (b.den:ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  have h := ((int a.num).mul (nat b.den)).add (((int b.num).mul (nat a.den)).mul sqrt)
  rw [Rat.cast_def a, Rat.cast_def b, Nat.cast_mul]
  convert h using 1 <;> field_simp
  ring

end Pair

/-- Conjugate recurrence multipliers. -/
def u (n : ℕ) := -t - φ * (-φ ^ 2) ^ n
def v (n : ℕ) := φ + t * q ^ n

lemma uv_pair (n : ℕ) : Pair (u n) (v n) := by
  have h := Pair.root.mul (((Pair.root.pow 2).neg).pow n)
  simpa only [u, v, q, t, neg_neg, neg_sq, neg_mul, sub_eq_add_neg] using
    Pair.conj.add h.neg

lemma u_coeff (n : ℕ) : u n * a (n+1) = a n := by
  have h : (-φ ^ 2) ^ n * q ^ n = 1 := by
    rw [← mul_pow, q, neg_mul_neg, ← mul_pow, mul_comm φ t, t_phi, one_pow, one_pow]
  have h' : u n * (-t * q ^ n) = 1 - q ^ (n+1) := by
    unfold u
    rw [pow_succ]
    calc
      _ = t ^ 2 * q ^ n + (t * φ) * ((-φ ^ 2) ^ n * q ^ n) := by ring
      _ = _ := by rw [h, t_phi, q]; ring
  apply mul_left_cancel₀ (denom_pos q_lt n).ne'
  rw [mul_left_comm, a, coeff_rec t q_lt, ← mul_assoc, h']

lemma X_zero : X 0 = S := by simp [X, term, a, coeff]

lemma X_rec (n : ℕ) : X (n+1) = u n * X n + (S + √5 * (n+1)) := by
  rw [X, X, sum_range_succ, add_div]
  congr 1
  · rw [← mul_div_assoc, div_eq_div_iff (a_ne _) (a_ne _), ← u_coeff n]
    ring
  · rw [term, Nat.cast_succ, mul_div_cancel_right₀ _ (a_ne _)]

def Y (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n+1 => v n * Y s n + (s - √5 * (n+1))

theorem XY_pair {d : ℕ} {s : ℝ} (h : Pair (d*S) (d*s)) (n : ℕ) :
    Pair (d * X n) (d * Y s n) := by
  induction n with
  | zero => rw [X_zero, Y]; exact h
  | succ n ih =>
    rw [X_rec, Y]
    have h₁ := (Pair.nat d).mul (Pair.sqrt.mul (Pair.nat (n+1)))
    convert ((uv_pair n).mul ih).add (h.add h₁) using 1 <;> push_cast <;> ring

#print axioms Pair.small
#print axioms Pair.clear
#print axioms X_rec
#print axioms XY_pair

end FibonacciNine
