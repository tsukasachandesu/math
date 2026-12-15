import LogDerivative
import Mathlib.Tactic.LinearCombination

/-! Finite Newton differences over the real numbers, normalized by n!. -/

open Finset

noncomputable section

namespace FibonacciNine

abbrev StreamR := ℕ → ℝ

def delta (F : StreamR) : StreamR := fun j => F (j+1) - F j

def diff (F : StreamR) : ℕ → StreamR
  | 0 => F
  | n+1 => fun j => (diff F n (j+1) - diff F n j) / ((n:ℝ)+1)

namespace diff

variable (F G : StreamR)

lemma succ_eq (n j : ℕ) : diff F (n+1) j =
    (diff F n (j+1) - diff F n j) / ((n:ℝ)+1) := by rw [diff]

lemma step (n j : ℕ) : diff F n (j+1) - diff F n j =
    ((n:ℝ)+1) * diff F (n+1) j := by rw [succ_eq F n, mul_div_cancel₀ _ (by positivity)]

lemma step' (n j : ℕ) : diff (delta F) n j = ((n:ℝ)+1) * diff F (n+1) j := by
  induction n generalizing j with
  | zero => exact step F 0 j
  | succ n ih =>
    rw [succ_eq _ n, ih, ih, ← mul_sub, mul_div_cancel_left₀ _ (by positivity)]
    exact step F (n+1) j

lemma const_mul (a : ℝ) (n j : ℕ) : diff (fun i => a * F i) n j = a * diff F n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [succ_eq _ n, succ_eq F n, ih, ih, ← mul_sub, mul_div_assoc]

lemma constant (a : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    diff (fun _ => a) n j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [succ_eq _ n]
    by_cases h : n = 0
    · simp [h, diff]
    · rw [ih (by omega), ih (by omega), sub_self, zero_div]

lemma sum {ι : Type*} (s : Finset ι) (h : ι → StreamR) (n j : ℕ) :
    diff (fun m => ∑ i ∈ s, h i m) n j = ∑ i ∈ s, diff (h i) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [succ_eq _ n, ih, ih, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    simp only [succ_eq, div_eq_mul_inv]

private lemma weights (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), (((i:ℝ)+1) * a (i+1) + ((n:ℝ)+1-i) * a i)) =
      ((n:ℝ)+1) * ∑ i ∈ range (n+2), a i := by
  have h1 : (∑ i ∈ range (n+2), (i:ℝ) * a i) =
      ∑ i ∈ range (n+1), ((i:ℝ)+1) * a (i+1) := by
    rw [sum_range_succ']; simp
  have h2 : (∑ i ∈ range (n+2), ((n:ℝ)+1-i) * a i) =
      ∑ i ∈ range (n+1), ((n:ℝ)+1-i) * a i := by
    rw [sum_range_succ]; simp
  rw [sum_add_distrib, ← h1, ← h2, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma mul (n j : ℕ) : diff (fun i => F i * G i) n j =
    ∑ k ∈ range (n+1), diff F k j * diff G (n-k) (j+k) := by
  induction n generalizing j with
  | zero => simp [diff]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : ((n:ℝ)+1) ≠ 0)
    rw [← step, ih, ih, ← sum_sub_distrib, ← weights (fun i => diff F i j *
      diff G (n+1-i) (j+i)) n]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have hf := step F i j
    have hg := step G (n-i) (j+i)
    rw [Nat.cast_sub hi'] at hg
    rw [show j+1+i = j+i+1 by omega, show j+(i+1) = j+i+1 by omega,
      Nat.add_sub_add_right, show n+1-i = n-i+1 by omega]
    linear_combination diff G (n-i) (j+i+1) * hf + diff F i j * hg

lemma zero_if (n j : ℕ) (h : ∀ i ≤ n, F (j+i) = 0) : diff F n j = 0 := by
  induction n generalizing j with
  | zero => simpa only [diff, Nat.add_zero] using h 0 le_rfl
  | succ n ih =>
    rw [succ_eq _ n, ih (j+1) ?_, ih j (fun i hi => h i (by omega)), sub_self, zero_div]
    intro i hi
    rw [show j+1+i = j+(i+1) by omega]
    exact h _ (by omega)

end diff

#print axioms diff.mul
#print axioms diff.zero_if

end FibonacciNine
