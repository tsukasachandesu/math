import GoodPrime
import Auxiliary
import Mathlib.Algebra.Polynomial.Roots

/-!
Interpolation first along the translation direction and then around the orbit.
The conclusion is coefficientwise reduction modulo (p, X^u − 1).
-/

open Finset Polynomial

noncomputable section

namespace FibonacciNine

namespace Aux

def folded (P : Aux) (u j k : ℕ) : ℤ :=
  ∑ i ∈ range (P.n+1), if i % u = k then P.c i j else 0

def survives (P : Aux) (p u : ℕ) : Prop :=
  ∃ j ≤ P.e, ∃ k < u, ¬ (p:ℤ) ∣ P.folded u j k

variable {L : Type*} [Field L] {p : ℕ} [CharP L p]

private lemma inj_cast {k l : ℕ} (hk : k < p) (hl : l < p) (he : (k:L) = (l:L)) : k = l := by
  have h (i j : ℕ) (hj : j < p) (hij : (i:L) = (j:L)) : j ≤ i := by
    by_contra! hi
    have hd : p ∣ j-i := by
      rw [← CharP.cast_eq_zero_iff L p, Nat.cast_sub hi.le, hij, sub_self]
    have := Nat.le_of_dvd (show 0 < j - i by omega) hd
    omega
  exact le_antisymm (h l k hk he.symm) (h k l hl he)

/-- Interpolation on a single vertical line. -/
lemma line (P : Aux) (x y w : L) (hw : w ≠ 0) (he : P.e < p)
    (h : ∀ k : Fin (P.e+1), P.eval x (y - ((k.val:L) + 1) * w) = 0)
    (j : ℕ) (hj : j ≤ P.e) : (∑ i ∈ range (P.n+1), (P.c i j : L) * x ^ i) = 0 := by
  let F : L[X] := ∑ l ∈ range (P.e+1), C (∑ i ∈ range (P.n+1), (P.c i l : L) * x ^ i) * Polynomial.X ^ l
  let v (k : Fin (P.e+1)) := y - ((k.val:L) + 1) * w
  have hv : Function.Injective v := by
    intro k l hkl
    have ht := mul_right_cancel₀ hw (sub_right_inj.mp hkl)
    exact Fin.ext (inj_cast (p := p) (by omega) (by omega) (add_right_cancel ht))
  have hf : F = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hv
    · intro k
      simpa only [F, v, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval, applyH,
        one_pow, mul_one, sum_mul] using h k
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun l hl =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hl)))
  have hh := congrArg (fun g : L[X] => g.coeff j) hf
  simp only [F, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hh
  simpa [Nat.lt_succ_of_le hj] using hh

/-- All powers on the orbit are used, so the condition is weaker than testing at x=1. -/
theorem grid_coeff (P : Aux) {u : ℕ} (hu : 0 < u) {z : L} (hz : IsPrimitiveRoot z u)
    (h : ∀ l : Fin u, ∀ j ≤ P.e, (∑ i ∈ range (P.n+1), (P.c i j : L) * (z ^ l.val) ^ i) = 0) :
    ¬P.survives p u := by
  rintro ⟨j, hj, k, -, hk⟩
  let G : L[X] := ∑ i ∈ range (P.n+1), C (P.c i j : L) * Polynomial.X ^ (i % u)
  have hinj : Function.Injective (fun l : Fin u => z ^ l.val) := fun l m heq =>
    Fin.ext (hz.pow_inj l.isLt m.isLt heq)
  have hg : G = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero G hinj
    · intro l
      have hp (i : ℕ) : (z ^ l.val) ^ (i % u) = (z ^ l.val) ^ i := by
        rw [← pow_mul, ← pow_mul, mul_comm l.val, mul_comm l.val,
          pow_mul, pow_mul]
        congr 1
        rw [hz.eq_orderOf, pow_mod_orderOf]
      simp only [G, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hp]
      exact h l j hj
    · rw [Fintype.card_fin]
      have ht : G.natDegree ≤ u - 1 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (Nat.mod_lt i hu))
      omega
  apply hk
  rw [← CharP.intCast_eq_zero_iff L p]
  have hh := congrArg (fun g : L[X] => g.coeff k) hg
  simpa [G, finsetSum_coeff, coeff_C_mul_X_pow, folded, eq_comm] using hh

theorem grid (P : Aux) {u : ℕ} (hu : 0 < u) {z : L} (hz : IsPrimitiveRoot z u)
    (he : P.e < p) (v : Fin u → L) (w : L) (hw : w ≠ 0)
    (h : ∀ l : Fin u, ∀ k : Fin (P.e+1),
      P.eval (z ^ l.val) (v l - ((k.val:L) + 1) * w) = 0) :
    ¬P.survives p u := by
  exact P.grid_coeff hu hz fun l j hj => P.line _ (v l) w hw he (h l) j hj

end Aux

#print axioms Aux.line
#print axioms Aux.grid_coeff
#print axioms Aux.grid

end FibonacciNine
