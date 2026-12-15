import LogDerivative
import Mathlib.Data.Finset.Max

/-!
An exact separation between the two row shifts in the determinant estimate.
This module concerns the scalar exponents. The analytic determinant estimate
in near.md is a paper proof.
-/

open Finset

noncomputable section

namespace FibonacciNine

namespace Count

/-- Exact decrease in the exponent when the number of poles changes from a−1 to a. -/
def drop (h c L a : ℝ) : ℝ :=
  (L+2) * ((h-a+1/2) - (c+a-1)) + (h-a)*(h-a-1)/2 - 2*(h-a)*(c+a-1)

lemma decreasing {h c L a b : ℝ} (hh : 0 < h) (hc : c ≤ 1 - h/2)
    (hL : 0 ≤ L) (hab : a ≤ b) (hb : b ≤ h/2) :
    drop h c L b ≤ drop h c L a := by
  have hx : 0 ≤ 2*L - 2*c + 3*h + 11/2 - 5*(a+b)/2 := by linarith
  unfold drop
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hx]

lemma separated {h c L : ℝ} (hh : 0 < h) (hc : c ≤ 1 - h/2) (hL : 0 ≤ L)
    {a b : ℕ} (ha : (a:ℝ) ≤ h/2) (hb : (b:ℝ) ≤ h/2) :
    h/2 ≤ |drop h c L a - drop h c (L+2) b| := by
  rcases le_or_gt b a with hba | hab
  · have h1 := decreasing hh hc (show 0 ≤ L+2 by linarith)
      (show (b:ℝ) ≤ a by exact_mod_cast hba) ha
    have h2 : h ≤ drop h c (L+2) a - drop h c L a := by
      unfold drop
      linarith
    exact le_trans (by linarith : h/2 ≤ -(drop h c L a - drop h c (L+2) b))
      (neg_le_abs _)
  · have h1 := decreasing hh hc (show 0 ≤ L+2 by linarith)
      (show (a:ℝ)+1 ≤ b by exact_mod_cast hab) hb
    have h2 : drop h c L a - drop h c (L+2) ((a:ℝ)+1) = 2*L + 4 + h - a := by
      unfold drop
      ring
    exact le_trans (by linarith : h/2 ≤ drop h c L a - drop h c (L+2) b)
      (le_abs_self _)

/-- For at least one of the two shifts every transition misses the target by h/5. -/
theorem choose_shift {h c L : ℝ} (hh : 0 < h) (hc : c ≤ 1 - h/2) (hL : 0 ≤ L)
    (t : ℝ) :
    ∃ L' : ℝ, (L' = L ∨ L' = L+2) ∧
      ∀ a : ℕ, (a:ℝ) ≤ h/2 → h/5 ≤ |drop h c L' a - t| := by
  by_cases he : ∀ a : ℕ, (a:ℝ) ≤ h/2 → h/5 ≤ |drop h c L a - t|
  · exact ⟨L, Or.inl rfl, he⟩
  push Not at he
  obtain ⟨a, ha, hta⟩ := he
  refine ⟨L+2, Or.inr rfl, fun b hb => ?_⟩
  have hs := separated hh hc hL ha hb
  have hu := abs_sub_le (drop h c L a) t (drop h c (L+2) b)
  rw [abs_sub_comm t] at hu
  linarith

/-- A discrete convex function whose successive differences avoid zero
has a minimizer and grows at least linearly on either side. -/
theorem dominant (H : ℕ → ℝ) (k : ℕ) {r : ℝ}
    (mono : ∀ i j, i ≤ j → j < k → H (i+1) - H i ≤ H (j+1) - H j)
    (apart : ∀ i < k, r ≤ |H (i+1) - H i|) :
    ∃ a ≤ k, ∀ b ≤ k, H a + r * |(b:ℝ)-a| ≤ H b := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image (range (k+1)) H
    (nonempty_range_iff.mpr (by omega))
  have hak := mem_range.mp ha
  refine ⟨a, by omega, fun b hb => ?_⟩
  rcases le_or_gt a b with hab | hba
  · have hstep (i : ℕ) (hi : a ≤ i) (hik : i < k) : r ≤ H (i+1) - H i := by
      have h0 := hmin (a+1) (mem_range.mpr (by omega))
      have h1 := apart a (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr h0)] at h1
      exact h1.trans (mono _ _ hi hik)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega), hstep b hab (by omega)]
  · have hstep (i : ℕ) (hi : i < a) : r ≤ H i - H (i+1) := by
      have h0 := hmin (a-1) (mem_range.mpr (by omega))
      have h1 := apart (a-1) (by omega)
      have h2 := mono i (a-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h1 h2
      rw [abs_of_nonpos (sub_nonpos.mpr h0)] at h1
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hba.le))]
    suffices ∀ i ≤ a, H a + r * (-((i:ℝ) - a)) ≤ H i from this b hba.le
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      rw [Nat.cast_succ] at ih
      linarith [hstep i hi]

/-- Loss in the leading exponent, at a fraction y of poles. -/
def gain (s L y : ℝ) : ℝ :=
  (5/2-2*s+(2-s)*L)*y - (5/2-s+L)*y^2 + 5*y^3/6

def price (s L x : ℝ) : ℝ := 5/2 - 2*s + (2-s)*L - 2*(5/2-s+L)*x + 5*x^2/2

def loss (s L x : ℝ) : ℝ := (5/2-s+L)*x^2 - 5*x^3/3

theorem envelope {s L x y : ℝ} (hs : s ≤ 1/2) (hL : 0 ≤ L)
    (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    gain s L y - price s L x * y ≤ loss s L x := by
  have h : 0 ≤ 5/2-s+L - 5*(y+2*x)/6 := by linarith
  have ht := mul_nonneg (sq_nonneg (y-x)) h
  unfold gain price loss
  nlinarith only [ht]

end Count

#print axioms Count.separated
#print axioms Count.choose_shift
#print axioms Count.dominant
#print axioms Count.envelope

end FibonacciNine
