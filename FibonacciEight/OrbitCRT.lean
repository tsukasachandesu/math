import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

/-! An algebraic test for shifted specializations.  The ring may have
zero divisors, e.g. a quotient by a prime power. -/
open Polynomial
namespace FibonacciEight
variable {R : Type*} [CommRing R] {I : Type*} [Fintype I]

/-- If a common power survives after shifting back to the same fibre,
sufficiently many coprime translates force that whole fibre to vanish. -/
theorem translated_zero (A G : R[X]) (c : I → R) (p : ℕ)
    (hm : G.Monic)
    (hc : Pairwise fun i j => IsCoprime (taylor (c i) G) (taylor (c j) G))
    (hd : ∀ i, G ^ p ∣ taylor (-c i) A)
    (hdeg : A.natDegree < Fintype.card I * (p * G.natDegree)) : A = 0 := by
  let F (i : I) := (taylor (c i) G) ^ p
  have hf (i) : (F i).Monic := by
    apply Monic.pow
    exact (leadingCoeff_taylor _ _).trans hm
  have hdiv : (∏ i, F i) ∣ A := by
    apply Fintype.prod_dvd_of_coprime (s := F)
    · exact fun i j hij => (hc hij).pow
    · intro i
      obtain ⟨Q, hQ⟩ := hd i
      refine ⟨taylor (c i) Q, ?_⟩
      have h := congrArg (taylor (c i)) hQ
      rw [taylor_taylor, add_neg_cancel, taylor_zero, taylor_mul, taylor_pow] at h
      exact h
  by_contra ha
  have hle := (monic_prod_of_monic _ F (fun i _ => hf i)).natDegree_le_of_dvd ha hdiv
  rw [natDegree_prod_of_monic _ F (fun i _ => hf i)] at hle
  have hdegF (i) : (F i).natDegree = p * G.natDegree := by
    have ht : (taylor (c i) G).Monic := (leadingCoeff_taylor _ _).trans hm
    rw [show F i = _ from rfl, ht.natDegree_pow, natDegree_taylor]
  simp only [hdegF, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  exact (not_le_of_gt hdeg) hle

end FibonacciEight
#print axioms FibonacciEight.translated_zero

namespace FibonacciEight
variable {R : Type*} [CommRing R]

/-- The factor needed when reducing modulo a prime power merges roots.
By multiplicativity, for monic inputs this is a product over unordered pairs. -/
noncomputable def resLoss : List R[X] → R
  | [] => 1
  | f :: fs => f.resultant fs.prod * resLoss fs

theorem product_dvd_with_loss (A : R[X]) (fs : List R[X])
    (hd : ∀ f ∈ fs, f ∣ A) (hpos : ∀ f ∈ fs, f.natDegree ≠ 0) :
    fs.prod ∣ C (resLoss fs) * A := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have h₁ : f ∣ C (resLoss fs) * A :=
      dvd_mul_of_dvd_right (hd f (by simp)) _
    have h₂ := ih (fun g h => hd g (List.mem_cons_of_mem _ h))
      (fun g h => hpos g (List.mem_cons_of_mem _ h))
    obtain ⟨u,v,_,_,huv⟩ := exists_mul_add_mul_eq_C_resultant f fs.prod
      le_rfl le_rfl (Or.inl (hpos f (by simp)))
    rw [List.prod_cons, resLoss, map_mul, mul_assoc, ← huv, add_mul]
    exact dvd_add (mul_dvd_mul (dvd_mul_right _ _) h₂)
      (by rw [mul_comm f]; exact mul_dvd_mul (dvd_mul_right _ _) h₁)

/-- No coprimality hypothesis, valid over rings with zero divisors. -/
theorem zero_with_loss (A : R[X]) (fs : List R[X])
    (hm : ∀ f ∈ fs, f.Monic) (hd : ∀ f ∈ fs, f ∣ A)
    (hpos : ∀ f ∈ fs, f.natDegree ≠ 0)
    (hdeg : A.natDegree < fs.prod.natDegree) : C (resLoss fs) * A = 0 := by
  have monic : fs.prod.Monic := by
    clear hd hpos hdeg
    induction fs with
    | nil => simp
    | cons f fs ih =>
      rw [List.prod_cons]
      exact (hm f (by simp)).mul (ih fun g h => hm g (List.mem_cons_of_mem _ h))
  by_contra hn
  have h := monic.natDegree_le_of_dvd hn (product_dvd_with_loss A fs hd hpos)
  exact (not_le_of_gt hdeg) (h.trans (natDegree_C_mul_le _ _))

/-- A degree certificate may mix specializations from different widths W. -/
theorem no_power_of_combination {K : Type*} [Field K] {J : Type*}
    (s : Finset J) (P U : J → K[X]) (G : K[X]) (p : ℕ)
    (h₀ : ∑ i ∈ s, U i * P i ≠ 0)
    (h₁ : (∑ i ∈ s, U i * P i).natDegree < 4 * p)
    (hG : 4 ≤ G.natDegree) : ¬ ∀ i ∈ s, G ^ p ∣ P i := by
  intro hall
  have h : G ^ p ∣ ∑ i ∈ s, U i * P i :=
    Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hall i hi) _
  have he := Polynomial.natDegree_le_of_dvd h h₀
  rw [natDegree_pow, mul_comm] at he
  exact (not_le_of_gt h₁) ((Nat.mul_le_mul_right p hG).trans he)

end FibonacciEight
#print axioms FibonacciEight.product_dvd_with_loss
#print axioms FibonacciEight.zero_with_loss
#print axioms FibonacciEight.no_power_of_combination
