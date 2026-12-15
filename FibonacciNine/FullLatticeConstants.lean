import ObstructionConstants

/-!
Real estimates used in full_lattice.md. The order bounds for the two
second derivatives are deduced here from the implications (14) and (15).
-/

noncomputable section

namespace FibonacciNine
namespace Obstruction

theorem linear_costs :
    forces (1/16) 0.17 0.0779 0 ∧ forces (1/4) 0.0779 0.035 0 ∧
    (0.00001:ℝ)+3*0.0174 < 0.0779 ∧
    (0.00001:ℝ)+2*0.0174 < 0.035 ∧
    (0.00001:ℝ)+4*0.0174 < 0.17 ∧
    h < a/2*(0.0174^2-0.00001^2) := by
  norm_num [forces, a, h]

theorem direction_count :
    4+32*31+(32+16+8+32+16+16+8) = 1124 ∧ (1124:ℕ) < 1200 := by decide

def diagonal (r t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧ 1201*h < r*a*((3-t)^2/4-t^2)

theorem diagonal_costs : diagonal 4 0.982 ∧ diagonal 1 0.93 := by
  norm_num [diagonal, h, a]

def step3 (L T : ℝ) : Prop :=
  0 ≤ L ∧ 2*L ≤ T ∧ T ≤ 0.812 ∧ T-L < 0.982-T ∧
  1201*h < 2*a*((0.982-T)^2-(T-L)^2)

def step4 (T L : ℝ) : Prop :=
  0 ≤ L ∧ T ≤ 0.812 ∧ L < min ((0.982-L)/2) (T-L) ∧
  1201*h < 2*a*((min ((0.982-L)/2) (T-L))^2-L^2)

theorem row3 {L T k u : ℝ} (hs : step3 L T)
    (hk : k < T) (hl : T-L < u) (hu : u < 0.982-T) :
    3*u+k < 3 ∧ k < 2*u ∧ k+u < 0.982 ∧ k-u < L ∧ k < 0.812 := by
  obtain ⟨_, _, _, _, _⟩ := hs
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem row4 {L T k u : ℝ} (hs : step4 T L)
    (hk : k < L) (hl : L < u) (hu : u < min ((0.982-L)/2) (T-L)) :
    4*u+k < 3 ∧ k < u ∧ k+2*u < 0.982 ∧ k+u < T ∧ k+u < 0.812 := by
  obtain ⟨_, _, _, _⟩ := hs
  rw [lt_min_iff] at hu
  obtain ⟨_, _⟩ := hu
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The four successive applications of the two coefficient estimates.
The predicates can also express lower bounds on infinite orders. -/
theorem propagate {A₃ A₄ : ℝ → Prop} (start : A₄ 0)
    (h3 : ∀ {L T}, A₄ L → step3 L T → A₃ T)
    (h4 : ∀ {T L}, A₃ T → step4 T L → A₄ L) :
    A₃ 0.520 ∧ A₄ 0.173 := by
  have b1 : A₃ 0.445 := h3 start (by norm_num [step3, a, h])
  have b2 : A₄ 0.121 := h4 b1 (by norm_num [step4, a, h, min_def])
  have b3 : A₃ 0.499 := h3 b2 (by norm_num [step3, a, h])
  have b4 : A₄ 0.159 := h4 b3 (by norm_num [step4, a, h, min_def])
  have b5 : A₃ 0.515 := h3 b4 (by norm_num [step3, a, h])
  have b6 : A₄ 0.170 := h4 b5 (by norm_num [step4, a, h, min_def])
  have b7 : A₃ 0.520 := h3 b6 (by norm_num [step3, a, h])
  exact ⟨b7, h4 b7 (by norm_num [step4, a, h, min_def])⟩

end Obstruction

#print axioms Obstruction.linear_costs
#print axioms Obstruction.direction_count
#print axioms Obstruction.diagonal_costs
#print axioms Obstruction.row3
#print axioms Obstruction.row4
#print axioms Obstruction.propagate

end FibonacciNine
