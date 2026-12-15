import IntegerBound

/-! Very small auxiliaries would vanish at each fixed algebraic orbit point. -/

open NumberField Finset Filter
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable {K : Type*} [Field K] [NumberField K]

def realPlace (σ : K →+* ℝ) : 𝓞 K →+* ℝ := σ.comp (algebraMap (𝓞 K) K)

def Aux.short (P : Aux) (D r : ℕ) : Prop :=
  1 ≤ P.e ∧ D * P.e * r ≤ P.n ∧ P.mass ≤ 2 ^ (P.e * r ^ 2) ∧ P.orderTest

private lemma gap {k J r n e : ℕ} (he : 1 ≤ e) (hn : 4 * (k+15) * e * r ≤ n)
    (hr : 4 * J * (k+1) < r) :
    14 * (e * r ^ 2) + J * e + (e * r ^ 2 + J * (n+e)) * k < r * n := by
  have hr' : 1 ≤ r := by omega
  have hen : e ≤ n := le_trans (le_trans
    (Nat.le_mul_of_pos_left _ (show 0 < 4 * (k+15) by omega))
    (Nat.le_mul_of_pos_right _ hr')) hn
  have h1 := Nat.mul_le_mul_left r hn
  have h2 := Nat.mul_lt_mul_of_pos_right hr (show 0 < n by omega)
  have h3 := Nat.mul_le_mul_left J hen
  have h4 := Nat.mul_le_mul_left (J*k) hen
  nlinarith

private theorem forced_zero_aux (σ : K →+* ℝ) (x y d : 𝓞 K) {m J r : ℕ} (hm : m ≠ 0)
    (hx : realPlace σ x = q ^ m) (hy : realPlace σ y = f (q ^ m) * realPlace σ d)
    (hX : house (x:K) ≤ 2 ^ J) (hY : house (y:K) ≤ 2 ^ J) (hD : house (d:K) ≤ 2 ^ J)
    (habs : |realPlace σ d| ≤ 2 ^ J)
    (hr : 4 * J * ((Module.finrank ℚ K - 1)+1) < r) (P : Aux)
    (hp : P.short (4 * ((Module.finrank ℚ K - 1)+15)) r) :
    P.applyH x y d = 0 := by
  by_contra hne
  obtain ⟨he, hn, hc, ho⟩ := hp
  let k := Module.finrank ℚ K - 1
  let h := P.e * r ^ 2
  have hg : 14 * h + J * P.e + (h + J * (P.n+P.e)) * k < r * P.n := gap he hn hr
  have real_bound : |realPlace σ (P.applyH x y d)| * 2 ^ (r * P.n) ≤
      2 ^ (14 * h + J * P.e) := by
    rw [P.map_applyH, hx, hy, P.homogenize, abs_mul, abs_pow, mul_right_comm, pow_add, pow_mul 2 J]
    exact mul_le_mul (P.small_eval hm (by omega) ho hc)
      (pow_le_pow_left₀ (abs_nonneg _) habs _) (by positivity) (by positivity)
  have other_bound : house (P.applyH x y d : 𝓞 K).val ^ k ≤
      2 ^ ((h + J * (P.n+P.e)) * k) := by
    rw [pow_mul, pow_add, pow_mul 2 J]
    apply pow_le_pow_left₀ (house_nonneg _)
    change house (algebraMap (𝓞 K) K (P.applyH x y d)) ≤ _
    rw [P.map_applyH]
    exact (P.house_bound (x:K) (y:K) (d:K) (one_le_pow₀ (by norm_num)) hX hY hD).trans
      (mul_le_mul_of_nonneg_right hc (show 0 ≤ ((2:ℝ)^J)^(P.n+P.e) by positivity))
  have hi : 1 ≤ |realPlace σ (P.applyH x y d)| * house (P.applyH x y d : 𝓞 K).val ^ k :=
    integer_bound σ _ hne
  have hb := mul_le_mul real_bound other_bound
    (pow_nonneg (house_nonneg _) _) (by positivity)
  rw [mul_right_comm, ← pow_add] at hb
  exact (pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) hg).not_ge
    ((le_mul_of_one_le_left (by positivity) hi).trans hb)

/-- The bound on the coefficient mass has a constant independent of the shift m.
Only the starting value of r may depend on m. -/
theorem forced_zero (σ : K →+* ℝ) (x y d : 𝓞 K) {m : ℕ} (hm : m ≠ 0)
    (hx : realPlace σ x = q ^ m) (hy : realPlace σ y = f (q ^ m) * realPlace σ d) :
    ∀ᶠ r : ℕ in atTop, ∀ P : Aux, P.short (4 * ((Module.finrank ℚ K - 1)+15)) r →
      P.applyH x y d = 0 := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt
    (max (max (house (x:K)) (house (y:K))) (max (house (d:K)) |realPlace σ d|))
    (show (1:ℝ) < 2 by norm_num)
  simp only [max_lt_iff] at hJ
  filter_upwards [eventually_gt_atTop (4 * J * ((Module.finrank ℚ K - 1)+1))] with r hr
  exact forced_zero_aux σ x y d hm hx hy hJ.1.1.le hJ.1.2.le hJ.2.1.le hJ.2.2.le hr

#print axioms forced_zero

end FibonacciNine
