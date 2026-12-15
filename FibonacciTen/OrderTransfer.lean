import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The comparison argument in cubic.md. Orders may be truncated above the
threshold. The exclusion of the indicated open intervals is a hypothesis,
to be discharged by the local arithmetic and the product formula on paper.
-/
namespace FibonacciTen

/-- Each predicate says one local shift comes strictly first. The data for
the shifts 1, 2, 3, 4 and later shifts are respectively x, y, x, z. -/
def First (W x y z t : ℝ) :=
  x+t < W ∧ x+t < y+2*t ∧ x+t < x+3*t ∧ x+t < z+4*t

def Second (W x y z t : ℝ) :=
  y+2*t < W ∧ y+2*t < x+t ∧ y+2*t < x+3*t ∧ y+2*t < z+4*t

def Fourth (W x y z t : ℝ) :=
  z+4*t < W ∧ z+4*t < x+t ∧ z+4*t < y+2*t ∧ z+4*t < x+3*t

theorem three_orders {W x y z l m r : ℝ}
    (hm : l < m) (hr : m < r)
    (h₁ : ¬ ∀ t : ℝ, max (m-l) ((r-l)/3) < t → t < l → First W x y z t)
    (h₂ : y < x → ¬ ∀ t : ℝ, (r-m)/2 < t → t < min (m/2) (m-l) →
      Second W x y z t)
    (h₄ : z < x → z < y → ¬ ∀ t : ℝ, 0 < t →
      t < min (r/4) (min ((r-l)/3) ((r-m)/2)) → Fourth W x y z t) :
    W-l ≤ x ∧ W-m ≤ y ∧ W-r ≤ z := by
  rcases le_total (x+l) (y+m) with h | h
  · rcases le_total (x+l) (z+r) with e | e
    · suffices a : W ≤ x+l by exact ⟨by linarith, by linarith, by linarith⟩
      by_contra! bad
      apply h₁
      intro t lo hi
      obtain ⟨a,b⟩ := max_lt_iff.mp lo
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · suffices a : W ≤ z+r by exact ⟨by linarith, by linarith, by linarith⟩
      by_contra! bad
      apply h₄ (by linarith) (by linarith)
      intro t lo hi
      simp only [lt_min_iff] at hi
      obtain ⟨a,b,c⟩ := hi
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rcases le_total (y+m) (z+r) with e | e
    · suffices a : W ≤ y+m by exact ⟨by linarith, by linarith, by linarith⟩
      by_contra! bad
      apply h₂ (by linarith)
      intro t lo hi
      obtain ⟨a,b⟩ := lt_min_iff.mp hi
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · suffices a : W ≤ z+r by exact ⟨by linarith, by linarith, by linarith⟩
      by_contra! bad
      apply h₄ (by linarith) (by linarith)
      intro t lo hi
      simp only [lt_min_iff] at hi
      obtain ⟨a,b,c⟩ := hi
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem two_orders {W x y c d : ℝ}
    (hd : 0 < d) (hc : d < c)
    (h₁ : ¬ ∀ t : ℝ, max (c-d) (c/3) < t → t < W-c → First W x y 0 t)
    (h₂ : y < x → ¬ ∀ t : ℝ, d/2 < t → t < min (c-d) ((W-d)/2) →
      Second W x y 0 t) :
    c ≤ x ∧ d ≤ y := by
  rcases le_total (x-c) (y-d) with h | h
  · suffices a : c ≤ x by exact ⟨a, by linarith⟩
    by_contra! bad
    apply h₁
    intro t lo hi
    obtain ⟨a,b⟩ := max_lt_iff.mp lo
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · suffices a : d ≤ y by exact ⟨by linarith, a⟩
    by_contra! bad
    apply h₂ (by linarith)
    intro t lo hi
    obtain ⟨a,b⟩ := lt_min_iff.mp hi
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In (9), at the first linear contribution, no quadratic summand with
a strictly smaller order loss than its extra shift can contribute. -/
theorem quadratic_later {x a b loss order2 k : ℝ}
    (h : k ≤ x+a) (hl : loss < b) (hm : x-loss ≤ order2) :
    k < order2+a+b := by linarith

/-- The interaction of the odd first and second shifts in (11).
The pure second derivative along the first direction has order at least z. -/
theorem coupled {x y z u v : ℝ}
    (hu : 2*v ≤ u) (hz : v ≤ z)
    (h₁ : ¬ ∀ t : ℝ, u-v < t → t < 3-u →
      x+t < 3 ∧ x-t < y ∧ x-t < z ∧ x < 2*t)
    (h₂ : ¬ ∀ t : ℝ, v < t → t < min (u-v) ((3-v)/2) →
      y+2*t < 3 ∧ y+t < x ∧ y < z ∧ y < t) :
    u ≤ x ∧ v ≤ y := by
  rcases le_total (x-u) (y-v) with h | h
  · suffices a : u ≤ x by exact ⟨a, by linarith⟩
    by_contra! bad
    apply h₁
    intro t lo hi
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · suffices a : v ≤ y by exact ⟨by linarith, a⟩
    by_contra! bad
    apply h₂
    intro t lo hi
    obtain ⟨a,b⟩ := lt_min_iff.mp hi
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms three_orders
#print axioms two_orders
#print axioms quadratic_later
#print axioms coupled
end FibonacciTen
