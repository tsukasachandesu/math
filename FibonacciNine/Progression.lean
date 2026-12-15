import DifferenceLine

/-! The progressions i ↦ q^((i+1)u+l) and i ↦ f(q^((i+1)u+l)). -/

open Finset NumberField Filter
open scoped NumberField

noncomputable section

namespace FibonacciNine

def orbitX (u l i : ℕ) : ℝ := q ^ ((i+1)*u+l)
def orbitY (u l i : ℕ) : ℝ := f (orbitX u l i)

private lemma block (m u : ℕ) :
    f (q ^ (m+u)) = f (q ^ m) -
      ∑ i ∈ range u, √5 * (t * q ^ i * q ^ m) / (1 - t * q ^ i * q ^ m) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [← Nat.add_assoc, f_orbit, ih, sum_range_succ, sub_add_eq_sub_sub, pow_add,
      mul_comm (q ^ m), ← mul_assoc t]

lemma delta_orbitY (u l j : ℕ) :
    delta (orbitY u l) j =
    -(∑ i ∈ range u, √5 * (t * q ^ i * orbitX u l j) / (1 - t * q ^ i * orbitX u l j)) := by
  rw [delta, orbitY, orbitY, orbitX, orbitX, Nat.succ_mul (j+1) u,
    Nat.add_right_comm _ u l, block]
  ring

namespace Model

variable (M : Model) {L : Type*} [Field L] (ρ : 𝓞 M.K →+* L) {p u : ℕ}

lemma red_t : Red M ρ t (ρ M.a) := M.a_val ▸ Red.integral M ρ M.a

lemma red_q : Red M ρ q (ρ M.z) := M.z_place ▸ Red.integral M ρ M.z

lemma orbitX_red (hz : IsPrimitiveRoot (ρ M.z) u) (l j : ℕ) :
    Red M ρ (orbitX u l j) (ρ M.z ^ l) := by
  have h := (M.red_q ρ).pow ((j+1)*u+l)
  rw [pow_add (ρ M.z), mul_comm (j+1) u, pow_mul, hz.pow_eq_one, one_pow, one_mul] at h
  simpa only [orbitX, mul_comm u (j+1)] using h

lemma orbitX_reg (hp : GoodPeriod p u) (hz : IsPrimitiveRoot (ρ M.z) u) (l : ℕ) :
    Regular M ρ p (orbitX u l) := by
  obtain ⟨v, hv⟩ := hp.2.2.2.1
  have ht := M.red_t ρ
  have hs : Red M ρ (2*t+1) (2*ρ M.a+1) := by
    simpa using ((Red.of_nat M ρ 2).mul ht).add (Red.one M ρ)
  have hh := (((ht.pow u).mul hs).mul (Red.of_nat M ρ v)).neg
  refine Regular.geom hh (fun i => ?_) fun i => ⟨_, M.orbitX_red ρ hz l i⟩
  have hb := binet_residue t t_sq u
  rw [hv, Nat.cast_mul] at hb
  have he : q ^ u = 1 + p * -(t ^ u * (2*t+1) * v) := by
    rw [q]
    linear_combination -hb
  rw [orbitX, Nat.succ_mul (i+1) u, Nat.add_right_comm _ u l, pow_add,
    orbitX, he]

lemma orbitY_red (hz : IsPrimitiveRoot (ρ M.z) u)
    (ha : (ρ M.a) ^ u ≠ 1) (hd : (M.D:L) ≠ 0) (l j : ℕ) :
    Red M ρ (orbitY u l j) (ρ M.s / M.D -
      (((j:L)+1) * shift (ρ M.a) (ρ M.z) u + shift (ρ M.a) (ρ M.z) l)) := by
  rw [← M.translate ρ hz]
  exact M.samples ρ hz ha hd _

lemma delta_red (hz : IsPrimitiveRoot (ρ M.z) u)
    (ha : (ρ M.a) ^ u ≠ 1) (hd : (M.D:L) ≠ 0) (l j : ℕ) :
    Red M ρ (delta (orbitY u l) j) (-shift (ρ M.a) (ρ M.z) u) := by
  have h := (M.orbitY_red ρ hz ha hd l (j+1)).sub (M.orbitY_red ρ hz ha hd l j)
  rw [Nat.cast_succ] at h
  rw [delta]
  convert h using 1
  ring

lemma delta_reg (hp : GoodPeriod p u) (hz : IsPrimitiveRoot (ρ M.z) u)
    (ha : (ρ M.a) ^ u ≠ 1) (l : ℕ) :
    Regular M ρ p (delta (orbitY u l)) := by
  rw [funext (delta_orbitY u l)]
  refine Regular.neg (Regular.sum fun i _ => ?_)
  have h0 := (M.red_t ρ).mul ((M.red_q ρ).pow i)
  have hx := (Regular.constant (p := p) h0).mul (M.orbitX_reg ρ hp hz l)
  have hs : Red M ρ (√5) (2 * ρ M.a + 1) := by
    rw [← two_t]
    simpa using ((Red.of_nat M ρ 2).mul (M.red_t ρ)).add (Red.one M ρ)
  have hd := (Regular.constant (p := p) (Red.one M ρ)).add hx.neg
  simp only [← sub_eq_add_neg] at hd
  simp only [div_eq_mul_inv]
  refine ((Regular.constant hs).mul hx).mul (hd.inv fun j => ?_)
  refine ⟨_, (Red.one M ρ).sub (h0.mul (M.orbitX_red ρ hz l j)), ?_⟩
  rw [mul_assoc, ← pow_add]
  exact no_pole hz ha _

lemma orbit_zero_real (hz : IsPrimitiveRoot (ρ M.z) u)
    (ha : (ρ M.a) ^ u ≠ 1) (hd : (M.D:L) ≠ 0) (hu : 0 < u) (l j : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ P : Aux, P.short (4 * ((Module.finrank ℚ M.K - 1)+15)) r →
      P.eval (orbitX u l j) (orbitY u l j) = 0 := by
  let m := (j+1)*u+l
  obtain ⟨y, d, hy, hd', _⟩ := M.samples ρ hz ha hd m
  have hx : realPlace M.σ (M.z ^ m) = q ^ m := by rw [map_pow, z_place]
  filter_upwards [forced_zero M.σ (M.z ^ m) y d (by unfold m; positivity) hx hy] with r hr P hp
  have he := congrArg (realPlace M.σ) (hr P hp)
  rw [P.map_applyH, map_zero, hx, hy, P.homogenize] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ ((Red.integral M ρ d).ne hd'))

end Model

#print axioms Model.orbitX_reg
#print axioms Model.delta_reg
#print axioms Model.orbit_zero_real

end FibonacciNine
