import Reduction

/-! Conditional transcendence criterion. The existence of the auxiliaries is open. -/

open Filter NumberField
open scoped NumberField

noncomputable section

namespace FibonacciNine

/--
The prime, its Fibonacci rank, and a bound on the Y-degree are fixed before
the arbitrarily large parameter r. Every individual witness is a finite test.
-/
def PrimeTest : Prop :=
  ∀ D L : ℕ, ∃ p u : ℕ, L < p ∧ GoodPeriod p u ∧
    ∀ N : ℕ, ∃ r ≥ N, ∃ P : Aux, P.short D r ∧ P.e < p ∧ P.survives p u

theorem algebraic_obstruction (h : IsAlgebraic ℚ S) :
    ∃ D L : ℕ, ∀ p u : ℕ, L < p → GoodPeriod p u →
      ∃ N : ℕ, ∀ r ≥ N, ∀ P : Aux, P.short D r → P.e < p → ¬ P.survives p u := by
  obtain ⟨M⟩ := model_of_algebraic h
  refine ⟨4 * ((Module.finrank ℚ M.K - 1)+15), M.D, fun p u hD hp => ?_⟩
  obtain ⟨Q, hQ, hchar⟩ := M.reduction hp.1
  let := Ideal.Quotient.field Q
  exact eventually_atTop.mp (M.no_survivor (Ideal.Quotient.mk Q) hp hD)

/-- This theorem has a hypothesis. It does not assert `PrimeTest`. -/
theorem transcendental_of_primeTest (test : PrimeTest) : Transcendental ℚ S := by
  intro h
  obtain ⟨D, L, block⟩ := algebraic_obstruction h
  obtain ⟨p, u, hL, hp, possible⟩ := test D L
  obtain ⟨N, never⟩ := block p u hL hp
  obtain ⟨r, hr, P, hs, he, hv⟩ := possible N
  exact never r hr P hs he hv

#print axioms algebraic_obstruction
#print axioms transcendental_of_primeTest

end FibonacciNine
