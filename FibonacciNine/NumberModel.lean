import ForcedZero
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Algebraic.Integral

/-!
If S were algebraic, one number field and one denominator would work for all
the tests. A prime above p gives a common reduction for the whole orbit.
-/

open NumberField Polynomial
open scoped NumberField

noncomputable section

namespace FibonacciNine

private lemma integral_root {K : Type*} [Field K] (x : K) (hx : x ^ 2 = 1 - x) :
    IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 2 + (Polynomial.X - C 1), monic_X_pow_add ?_, ?_⟩
  · rw [degree_X_sub_C]
    norm_num
  · change aeval x (Polynomial.X ^ 2 + (Polynomial.X - C 1) : ℤ[X]) = 0
    rw [map_add, map_pow, aeval_X, map_sub, aeval_X, aeval_C, map_one]
    rw [hx]
    ring

structure Model where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  σ : K →+* ℝ
  a : 𝓞 K
  s : 𝓞 K
  D : ℕ
  D_ne : D ≠ 0
  a_val : realPlace σ a = t
  s_val : realPlace σ s = S * D

attribute [instance] Model.field Model.nf

lemma model_of_algebraic (h : IsAlgebraic ℚ S) : Nonempty Model := by
  let K := IntermediateField.adjoin ℚ ({t,S} : Set ℝ)
  have ht : IsIntegral ℚ t := (integral_root t t_sq).tower_top
  have hf : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ht
    · exact h.isIntegral
  have hn : NumberField K := NumberField.mk
  let a : K := ⟨t, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y : K := ⟨S, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have ha : a ^ 2 = 1 - a := by
    apply K.val.injective
    rw [map_pow, map_sub, map_one]
    exact t_sq
  have hy : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ y)
  obtain ⟨D, s, hD, hs⟩ := hy.exists_nsmul_eq (𝓞 K)
  refine ⟨⟨K, K.val.toRingHom, ⟨a, integral_root _ ha⟩, s, D, hD, rfl, ?_⟩⟩
  change K.val (algebraMap (𝓞 K) K s) = _
  rw [← hs, nsmul_eq_mul, map_mul, map_natCast, mul_comm]
  rfl

namespace Model

variable (M : Model)

lemma root : M.a ^ 2 = 1 - M.a := by
  have hinj : Function.Injective (realPlace M.σ) :=
    M.σ.injective.comp (IsFractionRing.injective (𝓞 M.K) M.K)
  apply hinj
  rw [map_pow, map_sub, map_one, M.a_val, t_sq]

lemma reduction {p : ℕ} (hp : p.Prime) :
    ∃ Q : Ideal (𝓞 M.K), Q.IsMaximal ∧ CharP ((𝓞 M.K) ⧸ Q) p := by
  have : Fact p.Prime := ⟨hp⟩
  let g := Int.castRingHom (ZMod p)
  have : (RingHom.ker g).IsMaximal := RingHom.ker_isMaximal_of_surjective g
    (ZMod.ringHom_surjective g)
  obtain ⟨Q, hQ, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 M.K) (RingHom.ker g)
  refine ⟨Q, hQ, ⟨fun n => ?_⟩⟩
  rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem,
    ← map_natCast (algebraMap ℤ (𝓞 M.K)), ← Ideal.mem_of_liesOver Q (RingHom.ker g),
    RingHom.mem_ker, map_natCast, CharP.cast_eq_zero_iff (ZMod p) p]

end Model

#print axioms model_of_algebraic
#print axioms Model.root
#print axioms Model.reduction

end FibonacciNine
