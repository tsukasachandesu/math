import NumberModel
import ResidueGrid

/-! Clearing the orbit denominators simultaneously at the real and finite places. -/

open Real Finset Filter NumberField
open scoped goldenRatio NumberField

noncomputable section

namespace FibonacciNine

private lemma clear_step {L : Type*} [Field L] {y d f a b : L} (hy : y = f*d) (hb : b ≠ 0) :
    y*b - a*d = (f - a/b)*(d*b) := by
  rw [hy]
  field_simp

lemma two_t : 2 * t + 1 = √5 := by
  rw [t]
  linarith [goldenRatio_add_goldenConj, goldenRatio_sub_goldenConj]

namespace Model

variable (M : Model) {L : Type*} [Field L] (ρ : 𝓞 M.K →+* L)

private def z := -(M.a^2)

private lemma z_place : realPlace M.σ M.z = q := by
  rw [z, map_neg, map_pow, a_val, q]

private lemma samples {u : ℕ} (hz : IsPrimitiveRoot (ρ M.z) u)
    (ha : (ρ M.a) ^ u ≠ 1) (hd : (M.D:L) ≠ 0) (m : ℕ) :
    ∃ y d : 𝓞 M.K, realPlace M.σ y = f (q ^ m) * realPlace M.σ d ∧ ρ d ≠ 0 ∧
      ρ y = (ρ M.s / M.D - shift (ρ M.a) (ρ M.z) m) * ρ d := by
  induction m with
  | zero =>
    refine ⟨M.s, M.D, ?_, ?_, ?_⟩
    · rw [pow_zero, f_one, s_val, map_natCast]
    · rwa [map_natCast]
    · rw [map_natCast, shift, range_zero, sum_empty, sub_zero, div_mul_cancel₀ _ hd]
  | succ m ih =>
    obtain ⟨y, d, hy, hd', hh⟩ := ih
    let c := M.a * M.z ^ m
    let b := 1 - c
    let v := (2 * M.a + 1) * c
    have hreal : 1 - t * q ^ m ≠ 0 := by
      have ht := small_t_mul (orbit_le m)
      exact sub_ne_zero.mpr ((le_abs_self _).trans_lt ht).ne'
    have hρ : ρ b ≠ 0 := by
      rw [show b = 1 - (M.a * M.z ^ m) by rfl, map_sub, map_one, map_mul, map_pow]
      exact no_pole hz ha m
    refine ⟨y*b - v*d, d*b, ?_, by rw [map_mul]; exact mul_ne_zero hd' hρ, ?_⟩
    · simp only [b, c, v, map_sub, map_mul, map_one, map_pow, map_add, map_ofNat, z_place,
        a_val, two_t, f_orbit]
      exact clear_step hy hreal
    · have h := clear_step (a := ρ v) hh hρ
      simp only [shift, sum_range_succ, sub_add_eq_sub_sub, map_sub, map_mul]
      simpa only [b, c, v, shift, map_sub, map_mul, map_add, map_one, map_ofNat, map_pow] using h

private lemma orbit_zero {u : ℕ} (hz : IsPrimitiveRoot (ρ M.z) u)
    (ha : (ρ M.a) ^ u ≠ 1) (hd : (M.D:L) ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ᶠ r : ℕ in atTop, ∀ P : Aux, P.short (4 * ((Module.finrank ℚ M.K - 1)+15)) r →
      P.eval (ρ M.z ^ m) (ρ M.s / M.D - shift (ρ M.a) (ρ M.z) m) = 0 := by
  obtain ⟨y, d, hy, hd', hh⟩ := M.samples ρ hz ha hd m
  have hx : realPlace M.σ (M.z ^ m) = q ^ m := by rw [map_pow, z_place]
  filter_upwards [forced_zero M.σ (M.z ^ m) y d hm hx hy] with r hr P hp
  have he := congrArg ρ (hr P hp)
  rw [P.map_applyH, map_zero, map_pow, hh, P.homogenize] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hd')

private lemma translate {u : ℕ} (hz : IsPrimitiveRoot (ρ M.z) u) (l k : ℕ) :
    shift (ρ M.a) (ρ M.z) ((k+1)*u+l) =
    ((k:L)+1) * shift (ρ M.a) (ρ M.z) u + shift (ρ M.a) (ρ M.z) l := by
  have he (i : ℕ) : ρ M.z ^ ((k+1)*u+i) = ρ M.z ^ i := by
    rw [pow_add, mul_comm (k+1) u, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  rw [shift, sum_range_add]
  simp_rw [he]
  exact congrArg (· + shift (ρ M.a) (ρ M.z) l)
    (by simpa only [Nat.cast_succ, shift] using shift_blocks hz (ρ M.a) (k+1))

include ρ in
lemma no_survivor {p u : ℕ} [CharP L p] (hp : GoodPeriod p u) (hD : M.D < p) :
    ∀ᶠ r : ℕ in atTop, ∀ P : Aux, P.short (4 * ((Module.finrank ℚ M.K - 1)+15)) r →
      P.e < p → ¬P.survives p u := by
  have hta : ρ M.a ^ 2 = 1 - ρ M.a := by rw [← map_pow, root, map_sub, map_one]
  obtain ⟨hz', ha, ha0, hs⟩ := hp.primitive _ hta
  have hz : IsPrimitiveRoot (ρ M.z) u := by rw [z, map_neg, map_pow]; exact hz'
  have hu := hp.2.2.1
  have hd : (M.D:L) ≠ 0 := fun he => hD.not_ge (Nat.le_of_dvd
    (Nat.pos_of_ne_zero M.D_ne) ((CharP.cast_eq_zero_iff L p M.D).mp he))
  have all : ∀ᶠ r : ℕ in atTop, ∀ l : Fin u, ∀ k : Fin p, ∀ P : Aux,
      P.short (4 * ((Module.finrank ℚ M.K - 1)+15)) r →
      P.eval (ρ M.z ^ ((k.val+1)*u+l.val))
        (ρ M.s / M.D - shift (ρ M.a) (ρ M.z) ((k.val+1)*u+l.val)) = 0 := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun k => ?_
    exact M.orbit_zero ρ hz ha hd _ (by positivity)
  filter_upwards [all] with r hr P hP he
  apply P.grid hu hz he (fun l => ρ M.s / M.D - shift (ρ M.a) (ρ M.z) l.val)
    _ (shift_ne hz hu ha ha0 hs)
  intro l k
  have h := hr l ⟨k.val, by omega⟩ P hP
  change P.eval (ρ M.z ^ ((k.val+1)*u+l.val))
    (ρ M.s / M.D - shift (ρ M.a) (ρ M.z) ((k.val+1)*u+l.val)) = 0 at h
  rw [translate _ _ hz, add_comm (_ * shift _ _ _) (shift _ _ _), sub_add_eq_sub_sub,
    pow_add, mul_comm (k.val+1) u, pow_mul, hz.pow_eq_one, one_pow, one_mul] at h
  exact h

end Model

#print axioms Model.no_survivor

end FibonacciNine
