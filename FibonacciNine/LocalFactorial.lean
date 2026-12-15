import RegularOrbit
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
The denominator n! does not consume all factors of p in a high difference.
This also holds when the degree is much larger than the residue characteristic.
-/

open NumberField
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable {M : Model} {L : Type*} [Field L] {ρ : 𝓞 M.K →+* L} {p : ℕ} [CharP L p]

private lemma cancel_factorial {n k : ℕ} (hp : p.Prime) (h : padicValNat p n.factorial < k)
    {x y : ℝ} {b : L} (hy : Red M ρ y b)
    (he : (n.factorial:ℝ) * x = (p:ℝ)^k * y) : Red M ρ x 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p n.factorial
  obtain ⟨d, hd⟩ := (show p ^ a ∣ n.factorial from pow_padicValNat_dvd)
  have hnd : ¬p ∣ d := by
    intro hdiv
    apply pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero n)
    rw [pow_succ]
    exact (mul_dvd_mul_left (p ^ a) hdiv).trans (dvd_of_eq hd.symm)
  have hd0 : (d:L) ≠ 0 := mt (CharP.cast_eq_zero_iff L p d).mp hnd
  have hh := Red.of_nat M ρ d
  have hd' : (d:ℝ) ≠ 0 := hh.ne hd0
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show a ≤ k from h.le)
  have hl0 : l ≠ 0 := fun hl0 => h.ne (by change a = k; omega)
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hxy : x = (p:ℝ) ^ l * y / d := by
    apply (eq_div_iff hd').mpr
    apply mul_left_cancel₀ (pow_ne_zero a hp0)
    rw [hd, Nat.cast_mul, Nat.cast_pow, hl, pow_add] at he
    convert he using 1 <;> ring
  have hred := (((Red.of_nat M ρ p).pow l).mul hy).div hh hd0
  rw [CharP.cast_eq_zero L p, zero_pow hl0, zero_mul, zero_div, ← hxy] at hred
  exact hred

lemma Regular.higher {F : StreamR} (hf : Regular M ρ p F) (hp : p.Prime)
    {n : ℕ} (hn : 0 < n) (j : ℕ) : Red M ρ (diff F n j) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, _, hy, he⟩ := hf.scaled n j
  exact cancel_factorial hp (padicValNat_factorial_lt_of_ne_zero p hn.ne') hy he

lemma Regular.primitive_higher {F : StreamR} (hf : Regular M ρ p (delta F)) (hp : p.Prime)
    (hp5 : 5 < p) {n : ℕ} (hn : 1 < n) (j : ℕ) : Red M ρ (diff F n j) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain _ | n := n
  · omega
  obtain ⟨y, c, hy, he⟩ := hf.scaled n j
  have h : padicValNat p (n+1).factorial < n := by
    have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
    change (p - 1) * padicValNat p (n+1).factorial < n + 1 at h1
    have h2 := Nat.mul_le_mul_right (padicValNat p (n+1).factorial) (show 2 ≤ p-1 by omega)
    omega
  refine cancel_factorial hp h hy ?_
  rw [diff.step'] at he
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← he]
  ring

#print axioms Regular.higher
#print axioms Regular.primitive_higher

end FibonacciNine
