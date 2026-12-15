import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A period in finite characteristic that translates the second coordinate. -/

open Finset

namespace FibonacciNine

/-- A condition on ordinary Fibonacci numbers, independent of the residue field. -/
def GoodPeriod (p u : ℕ) : Prop :=
  p.Prime ∧ 5 < p ∧ 0 < u ∧ p ∣ Nat.fib u ∧
    (∀ j, 0 < j → j < u → ¬p ∣ Nat.fib j) ∧ (Odd u ∨ 4 ∣ u)

variable {L : Type*} [Field L]

private lemma fib_pow (a : L) (ha : a ^ 2 = 1 - a) (n : ℕ) :
    (-a) ^ (n + 1) = Nat.fib (n + 1) * (-a) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n+1) : L) * ha

private lemma small_ne {p : ℕ} [CharP L p] {a : ℕ} (h : 0 < a) (h' : a < p) :
    (a:L) ≠ 0 := fun he => (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff L p a).mp he)).not_gt h'

lemma binet_residue (a : L) (ha : a ^ 2 = 1 - a) (n : ℕ) :
    1 - (-(a^2)) ^ n = a ^ n * (2*a+1) * Nat.fib n := by
  have hb : (-1-a)^2 = 1 - (-1-a) := by linear_combination ha
  have he : (-(-1-a)) ^ n - (-a) ^ n = (2*a+1) * Nat.fib n := by
    cases n with
    | zero => simp
    | succ n => rw [fib_pow _ hb, fib_pow _ ha]; ring
  rw [mul_assoc, ← he, mul_sub, ← mul_pow, ← mul_pow,
    show a * -(-1-a) = 1 by linear_combination ha, one_pow,
    show a * -a = -(a^2) by ring]

lemma GoodPeriod.primitive {p u : ℕ} [CharP L p] (hp : GoodPeriod p u)
    (a : L) (ha : a ^ 2 = 1 - a) :
    IsPrimitiveRoot (-(a^2)) u ∧ a ^ u ≠ 1 ∧ a ≠ 0 ∧ 2*a+1 ≠ 0 := by
  obtain ⟨_, hp5, hu, hd, hl, hpar⟩ := hp
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide), sub_zero] at ha
    exact zero_ne_one ha
  have hs : 2*a+1 ≠ 0 := by
    intro he
    have hne : (5:L) ≠ 0 := by simpa using small_ne (L := L) (by decide) hp5
    exact hne (by linear_combination (2*a+1) * he - 4 * ha)
  have hq : IsPrimitiveRoot (-(a^2)) u := by
    apply IsPrimitiveRoot.mk_of_lt _ hu
    · have h := binet_residue a ha u
      rw [(CharP.cast_eq_zero_iff L p _).mpr hd, mul_zero] at h
      exact (sub_eq_zero.mp h).symm
    · intro j hj hj' he
      have h := binet_residue a ha j
      rw [he, sub_self] at h
      exact hl j hj hj' ((CharP.cast_eq_zero_iff L p _).mp
        ((mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (pow_ne_zero _ ha0) hs)))
  refine ⟨hq, ?_, ha0, hs⟩
  intro he
  rcases hpar with h | ⟨k, hk⟩
  · have ht := hq.pow_eq_one
    rw [h.neg_pow, ← pow_mul, mul_comm, pow_mul, he, one_pow] at ht
    have hne : (2:L) ≠ 0 := by simpa using small_ne (L := L) (a := 2) (by decide) (by omega : 2 < p)
    exact hne (by linear_combination -ht)
  · apply hq.pow_ne_one_of_pos_of_lt (l := 2*k) (by omega) (by omega)
    rw [Even.neg_pow (even_two_mul k), ← pow_mul, show 2 * (2*k) = u by omega, he]

noncomputable def shift (a z : L) (m : ℕ) : L :=
  ∑ i ∈ range m, (2*a+1) * (a * z ^ i) / (1 - a * z ^ i)

variable {a z : L} {u : ℕ}

lemma no_pole (hz : IsPrimitiveRoot z u) (ha : a ^ u ≠ 1) (i : ℕ) :
    1 - a * z ^ i ≠ 0 := by
  intro h
  apply ha
  have ht := congrArg (fun x : L => x ^ u) (sub_eq_zero.mp h).symm
  change (a * z ^ i) ^ u = (1:L) ^ u at ht
  rwa [mul_pow, ← pow_mul, mul_comm i u, pow_mul, hz.pow_eq_one, one_pow, mul_one, one_pow] at ht

private lemma roots_sum (hz : IsPrimitiveRoot z u) (hu : 0 < u) (ha : a ^ u ≠ 1) :
    (∑ i ∈ range u, (1 - a * z ^ i)⁻¹) * (1 - a ^ u) = (u:L) := by
  have hgeom (i : ℕ) :
      (1 - a * z ^ i)⁻¹ * (1 - a ^ u) = ∑ j ∈ range u, a ^ j * (z ^ j) ^ i := by
    apply mul_right_cancel₀ (no_pole hz ha i)
    rw [mul_right_comm, inv_mul_cancel₀ (no_pole hz ha i), one_mul]
    have he (j : ℕ) : a ^ j * (z ^ j) ^ i = (a * z ^ i) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i j]
    simp_rw [he]
    rw [geom_sum_mul_neg, mul_pow, ← pow_mul, mul_comm i u, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  rw [sum_mul]
  simp_rw [hgeom]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hu)]
  · simp
  · intro j hj hj0
    have h1 := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hj0 (mem_range.mp hj)).symm
    have h2 := geom_sum_mul_neg (z ^ j) u
    rw [← pow_mul, mul_comm j u, pow_mul, hz.pow_eq_one, one_pow, sub_self] at h2
    rw [(mul_eq_zero.mp h2).resolve_right h1, mul_zero]

lemma shift_ne (hz : IsPrimitiveRoot z u) (hu : 0 < u) (ha : a ^ u ≠ 1)
    (ha0 : a ≠ 0) (hs : 2*a+1 ≠ 0) : shift a z u ≠ 0 := by
  have he (i : ℕ) : (2*a+1) * (a * z ^ i) / (1 - a * z ^ i) =
      (2*a+1) * ((1 - a * z ^ i)⁻¹ - 1) := by
    have h := no_pole hz ha i
    field_simp
    ring
  unfold shift
  simp_rw [he]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  refine mul_ne_zero hs (sub_ne_zero.mpr fun h => ?_)
  have h1 := roots_sum hz hu ha
  rw [h] at h1
  have : NeZero u := ⟨hu.ne'⟩
  have := hz.neZero'
  exact mul_ne_zero (NeZero.ne (u:L)) (pow_ne_zero _ ha0) (by linear_combination -h1)

lemma shift_blocks (hz : IsPrimitiveRoot z u) (a : L) (k : ℕ) :
    shift a z (k*u) = (k:L) * shift a z u := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [Nat.succ_mul, shift, sum_range_add]
    have he (i : ℕ) : z ^ (k*u+i) = z ^ i := by
      rw [pow_add, mul_comm k u, pow_mul, hz.pow_eq_one, one_pow, one_mul]
    simp_rw [he]
    change shift a z (k*u) + shift a z u = _
    rw [ih, Nat.cast_succ, add_mul, one_mul]

#print axioms GoodPeriod.primitive
#print axioms shift_ne
#print axioms shift_blocks

end FibonacciNine
