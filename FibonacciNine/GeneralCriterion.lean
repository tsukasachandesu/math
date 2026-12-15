import Progression
import Criterion

/-! A finite-difference height criterion for any fixed bound on the Y-degree. -/

open Filter NumberField
open scoped NumberField

noncomputable section

namespace FibonacciNine

theorem Model.no_survivor_any_degree (M : Model) {L : Type*} [Field L] (ρ : 𝓞 M.K →+* L)
    {p u : ℕ} [CharP L p] (hp : GoodPeriod p u) (hD : M.D < p) (E : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ P : Aux, P.short (4 * ((Module.finrank ℚ M.K - 1)+15)) r →
      P.e ≤ E → ¬P.survives p u := by
  have hta : ρ M.a ^ 2 = 1 - ρ M.a := by rw [← map_pow, root, map_sub, map_one]
  obtain ⟨hz', ha, ha0, hs⟩ := hp.primitive _ hta
  have hz : IsPrimitiveRoot (ρ M.z) u := by rw [z, map_neg, map_pow]; exact hz'
  have hu := hp.2.2.1
  have hd : (M.D:L) ≠ 0 := fun he => hD.not_ge (Nat.le_of_dvd
    (Nat.pos_of_ne_zero M.D_ne) ((CharP.cast_eq_zero_iff L p M.D).mp he))
  have all : ∀ᶠ r : ℕ in atTop, ∀ l : Fin u, ∀ i : Fin (E+1), ∀ P : Aux,
      P.short (4 * ((Module.finrank ℚ M.K - 1)+15)) r →
      P.eval (orbitX u l.val i.val) (orbitY u l.val i.val) = 0 := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun i => ?_
    exact M.orbit_zero_real ρ hz ha hd hu l.val i.val
  filter_upwards [all] with r hr P hP he
  apply P.grid_coeff hu hz
  intro l
  have hX := DiffTop.of_regular hp.1 (M.orbitX_reg ρ hp hz l.val) (M.orbitX_red ρ hz l.val)
  have hY := DiffTop.of_step hp.1 hp.2.1 (M.delta_reg ρ hp hz ha l.val)
    (fun i => ⟨_, M.orbitY_red ρ hz ha hd l.val i⟩) (M.delta_red ρ hz ha hd l.val)
  exact P.diff_line hX hY (neg_ne_zero.mpr (shift_ne hz hu ha ha0 hs))
    (fun i hi => hr l ⟨i, by omega⟩ P hP)

/--
One prime and one finite bound E on the Y-degrees suffice for each D and L.
In particular the prime may be much smaller than E.
-/
def OrbitTest : Prop :=
  ∀ D L : ℕ, ∃ p u E : ℕ, L < p ∧ GoodPeriod p u ∧
    ∀ N : ℕ, ∃ r ≥ N, ∃ P : Aux, P.short D r ∧ P.e ≤ E ∧ P.survives p u

theorem PrimeTest.orbit (h : PrimeTest) : OrbitTest := by
  intro D L
  obtain ⟨p, u, hp, hu, ht⟩ := h D L
  refine ⟨p, u, p, hp, hu, fun N => ?_⟩
  obtain ⟨r, hr, P, hs, he, hv⟩ := ht N
  exact ⟨r, hr, P, hs, he.le, hv⟩

theorem algebraic_obstruction_any_degree (h : IsAlgebraic ℚ S) :
    ∃ D L : ℕ, ∀ p u E : ℕ, L < p → GoodPeriod p u →
      ∃ N : ℕ, ∀ r ≥ N, ∀ P : Aux, P.short D r → P.e ≤ E → ¬P.survives p u := by
  obtain ⟨M⟩ := model_of_algebraic h
  refine ⟨4 * ((Module.finrank ℚ M.K - 1)+15), M.D, fun p u E hD hp => ?_⟩
  obtain ⟨Q, hQ, hchar⟩ := M.reduction hp.1
  let := Ideal.Quotient.field Q
  exact eventually_atTop.mp (M.no_survivor_any_degree (Ideal.Quotient.mk Q) hp hD E)

/-- The hypothesis is an open auxiliary-polynomial existence problem. -/
theorem transcendental_of_orbitTest (test : OrbitTest) : Transcendental ℚ S := by
  intro h
  obtain ⟨D, L, block⟩ := algebraic_obstruction_any_degree h
  obtain ⟨p, u, E, hL, hp, possible⟩ := test D L
  obtain ⟨N, never⟩ := block p u E hL hp
  obtain ⟨r, hr, P, hs, he, hv⟩ := possible N
  exact never r hr P hs he hv

#print axioms Model.no_survivor_any_degree
#print axioms PrimeTest.orbit
#print axioms algebraic_obstruction_any_degree
#print axioms transcendental_of_orbitTest

end FibonacciNine
