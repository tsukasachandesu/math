import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-!
The order comparison for the Hessian of a cubic polynomial.
Its arithmetic hypotheses require the local expansion and prime-power
asymptotics in hessian.md, which are not formalized here.
-/

namespace FibonacciEleven

/-- The term coming from an additional derivative cannot tie the leading
shifted term when the extra shift exceeds the linear loss. -/
theorem cubic_later {i a x y s t u : ℝ}
    (hmin : s ≤ i*t + x) (hloss : x - u ≤ y) (hgap : u < a*t) :
    s < (i+a)*t + y := by
  rw [add_mul]
  linarith

def First (i x y t : ℝ) : Prop :=
  i*t+x < 3 ∧ i*t+x < (i+1)*t+y ∧ i*t+x < (i+2)*t

def Next (i x y t : ℝ) : Prop :=
  (i+1)*t+y < 3 ∧ (i+1)*t+y < i*t+x ∧ (i+1)*t+y < (i+2)*t

/-- Two consecutive orders, with any earlier terms already zero.
The lower bound g is the cutoff from the linear loss. -/
theorem consecutive {i g x y A B : ℝ}
    (hi : 0 < i) (hBA : 2*B ≤ A)
    (h₁ : x < A → ¬ ∀ t : ℝ, max g (A-B) < t → t < (3-A)/i →
      First i x y t)
    (h₂ : y < B → ¬ ∀ t : ℝ, max g B < t → t < min (A-B) ((3-B)/(i+1)) →
      Next i x y t) :
    A ≤ x ∧ B ≤ y := by
  rcases le_total (x-A) (y-B) with hc | hc
  · suffices a : A ≤ x by exact ⟨a, by linarith⟩
    by_contra! hx
    apply h₁ hx
    intro t lo up
    obtain ⟨l₁,l₂⟩ := max_lt_iff.mp lo
    have hh := (lt_div_iff₀ hi).mp up
    unfold First
    constructor
    · linarith
    constructor <;> linarith
  · suffices a : B ≤ y by exact ⟨by linarith, a⟩
    by_contra! hy
    apply h₂ hy
    intro t lo up
    obtain ⟨l₁,l₂⟩ := max_lt_iff.mp lo
    obtain ⟨u₁,u₂⟩ := lt_min_iff.mp up
    have hh := (lt_div_iff₀ (show 0 < i+1 by linarith)).mp u₂
    unfold Next
    constructor
    · linarith
    constructor <;> linarith

/-- A linear form of order 0.025 or more has nonzero directional
coefficients in the first two odd-index slots only at positive order. -/
theorem odd_low {x y : ℝ}
    (h₁ : x < 0.013 → ¬ ∀ t : ℝ, 0.0095 < t → t < 0.012 →
      t+x < 0.025 ∧ t+x < 2*t+y ∧ t+x < 3*t)
    (h₂ : y < 0.0035 → ¬ ∀ t : ℝ, 0.0035 < t → t < 0.0095 →
      2*t+y < 0.025 ∧ 2*t+y < t+x ∧ 2*t+y < 3*t) :
    0.013 ≤ x ∧ 0.0035 ≤ y := by
  rcases le_total (x-0.013) (y-0.0035) with hc | hc
  · suffices a : 0.013 ≤ x by exact ⟨a, by linarith⟩
    by_contra! hx
    apply h₁ hx
    intro t lo up
    exact ⟨by linarith, by linarith, by linarith⟩
  · suffices a : 0.0035 ≤ y by exact ⟨by linarith, a⟩
    by_contra! hy
    apply h₂ hy
    intro t lo up
    exact ⟨by linarith, by linarith, by linarith⟩
end FibonacciEleven

namespace FibonacciEleven
namespace Test

def h : ℚ := 1/132000
def mass (r L U : ℚ) := 0.0506 * r * (U^2-L^2)
def cost (k : ℚ) := h + 2.6775 * k^2

def pair (i A B s r a b : ℚ) : Prop :=
  0 < i ∧ 0 < B ∧ 2*B ≤ A ∧
    a < mass s (max 0.063 (A-B)) ((3-A)/i) ∧
    b < mass r (max 0.063 B) (min (A-B) ((3-B)/(i+1)))

instance pairDecidable (i A B s r a b : ℚ) : Decidable (pair i A B s r a b) := by
  unfold pair
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem checks :
    pair 2 1.2 0.55 4 2 (1125*h) (1125*h) ∧
    pair 3 1.066 0.492 2 2 (1125*h) (1125*h) ∧
    pair 3 1.137 0.53 2 2 (105*h) (1125*h) ∧
    pair 4 0.55 0.025 2 (1/8) (1125*h) (cost 0.025) ∧
    pair 2 0.962 0.031 1 (1/16) (1125*h) (cost 0.031) ∧
    cost 0.035 < mass (1/32) 0.063 ((3-0.035)/2) ∧
    cost 0.050 < mass (1/16) 0.063 ((3-0.050)/2) ∧
    h < mass (1/2) 0.02 0.03 ∧
    h < mass 4 0.0095 0.012 ∧
    h < mass 2 0.0035 0.0095 ∧
    h < mass 1 0.004 0.021 ∧
    h < mass (1/16) 0.0005 0.0495 := by decide +kernel

theorem degree_checks :
    (1.001 : ℚ) < 1.2-0.160 ∧ (1.001 : ℚ) < 1.066-0.063 ∧
    (1.001 : ℚ) < 1.137-0.102 ∧ (1.001 : ℚ)+4*0.03 < 1.137 ∧
    (1.001 : ℚ) < 1.137-0.160+28*0.02 ∧
    (1/2112000 : ℚ) < 0.0005 := by decide +kernel

end Test

#print axioms cubic_later
#print axioms consecutive
#print axioms odd_low
#print axioms Test.checks
#print axioms Test.degree_checks
end FibonacciEleven
