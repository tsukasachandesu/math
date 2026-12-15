import Reduction

/-!
Reduction at a prime on the subring of real numbers admitting a denominator
prime to that prime. We only use ordinary fields and finite differences.
-/

open Finset NumberField
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable (M : Model) {L : Type*} [Field L] (ρ : 𝓞 M.K →+* L)

/-- The fraction has a representative with invertible denominator in the residue field. -/
def Red (x : ℝ) (c : L) : Prop :=
  ∃ a d : 𝓞 M.K, realPlace M.σ a = x * realPlace M.σ d ∧ ρ d ≠ 0 ∧ ρ a = c * ρ d

namespace Red

variable {M ρ} {x y : ℝ} {c d : L}

lemma unique (hc : Red M ρ x c) (hd : Red M ρ x d) : c = d := by
  obtain ⟨a, u, ha, hu, hc'⟩ := hc
  obtain ⟨b, v, hb, hv, hd'⟩ := hd
  have hi : Function.Injective (realPlace M.σ) :=
    M.σ.injective.comp (IsFractionRing.injective (𝓞 M.K) M.K)
  have he : a * v = b * u := by
    apply hi
    rw [map_mul, map_mul, ha, hb, mul_right_comm]
  apply mul_right_cancel₀ (mul_ne_zero hu hv)
  have h := congrArg ρ he
  rw [map_mul, map_mul, hc', hd', mul_right_comm d, mul_assoc, mul_assoc] at h
  exact h

lemma of_int (M : Model) (ρ : 𝓞 M.K →+* L) (n : ℤ) : Red M ρ (n:ℝ) (n:L) :=
  ⟨n, 1, by simp, by simp, by simp⟩

lemma of_nat (M : Model) (ρ : 𝓞 M.K →+* L) (n : ℕ) : Red M ρ (n:ℝ) (n:L) :=
  ⟨n, 1, by simp, by simp, by simp⟩

lemma zero (M : Model) (ρ : 𝓞 M.K →+* L) : Red M ρ 0 0 := by simpa using of_nat M ρ 0

lemma one (M : Model) (ρ : 𝓞 M.K →+* L) : Red M ρ 1 1 := by simpa using of_nat M ρ 1

lemma integral (M : Model) (ρ : 𝓞 M.K →+* L) (a : 𝓞 M.K) :
    Red M ρ (realPlace M.σ a) (ρ a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

lemma ne (h : Red M ρ x c) (hc : c ≠ 0) : x ≠ 0 := by
  intro he
  rw [he] at h
  exact hc (h.unique (zero M ρ))

lemma add (h : Red M ρ x c) (k : Red M ρ y d) : Red M ρ (x+y) (c+d) := by
  obtain ⟨a, u, ha, hu, hc'⟩ := h
  obtain ⟨b, v, hb, hv, hd'⟩ := k
  refine ⟨a*v + b*u, u*v, ?_, by rw [map_mul]; exact mul_ne_zero hu hv, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ha, hb]; ring
  · rw [map_add, map_mul, map_mul, map_mul, hc', hd']; ring

lemma neg (h : Red M ρ x c) : Red M ρ (-x) (-c) := by
  obtain ⟨a, u, ha, hu, hc'⟩ := h
  exact ⟨-a, u, by rw [map_neg, ha, neg_mul], hu, by rw [map_neg, hc', neg_mul]⟩

lemma sub (h : Red M ρ x c) (k : Red M ρ y d) : Red M ρ (x-y) (c-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : Red M ρ x c) (k : Red M ρ y d) : Red M ρ (x*y) (c*d) := by
  obtain ⟨a, u, ha, hu, hc'⟩ := h
  obtain ⟨b, v, hb, hv, hd'⟩ := k
  refine ⟨a*b, u*v, ?_, by rw [map_mul]; exact mul_ne_zero hu hv, ?_⟩
  · rw [map_mul, map_mul, ha, hb]; ring
  · rw [map_mul, map_mul, hc', hd']; ring

lemma inv (h : Red M ρ x c) (hc : c ≠ 0) : Red M ρ x⁻¹ c⁻¹ := by
  have hx := h.ne hc
  obtain ⟨a, u, ha, hu, hc'⟩ := h
  refine ⟨u, a, ?_, by rw [hc']; exact mul_ne_zero hc hu, ?_⟩
  · rw [ha, inv_mul_cancel_left₀ hx]
  · rw [hc', inv_mul_cancel_left₀ hc]

lemma div (h : Red M ρ x c) (k : Red M ρ y d) (hd : d ≠ 0) : Red M ρ (x/y) (c/d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv hd)

lemma pow (h : Red M ρ x c) (n : ℕ) : Red M ρ (x^n) (c^n) := by
  induction n with
  | zero => simpa using one M ρ
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} {g : ι → L}
    (h : ∀ i ∈ s, Red M ρ (f i) (g i)) :
    Red M ρ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero M ρ
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Red

#print axioms Red.unique
#print axioms Red.div
#print axioms Red.sum

end FibonacciNine
