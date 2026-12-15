import OrbitThree

/-!
# Computing the common divisor of three translates

In characteristic 3 with d² = -1, the map X ↦ X³ + X is invariant under
translation by ±d. This file constructs the coordinate isomorphism, proves
the exact common-divisor test, and combines any finite number of fibres.
-/

open Polynomial
namespace FibonacciEight
noncomputable section
variable {K : Type*} [Field K]

/-- Reassemble three univariate coordinate polynomials in the basis 1, X, X². -/
def assemble3 : (K[X] × K[X] × K[X]) →ₗ[K] K[X] where
  toFun t := t.1.comp (X^3+X) + X * t.2.1.comp (X^3+X) + X^2 * t.2.2.comp (X^3+X)
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_comp]; ring
  map_smul' := by intros; simp [smul_comp, smul_add]

private lemma deg3 : (X^3+X : K[X]).natDegree = 3 := by
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]; decide

private lemma comp3_ne_zero {A : K[X]} (ha : A ≠ 0) : A.comp (X^3+X) ≠ 0 := by
  intro h
  obtain ⟨_,hc⟩ := (comp_eq_zero_iff.mp h).resolve_left ha
  have hn := congrArg natDegree hc
  rw [deg3, natDegree_C] at hn
  omega

theorem assemble3_surjective : Function.Surjective (assemble3 (K := K)) := by
  intro P
  induction P using Polynomial.induction_on with
  | C a => exact ⟨(C a,0,0), by simp [assemble3]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u + v, map_add _ _ _⟩
  | monomial n a ih =>
    obtain ⟨⟨A,B,F⟩,h⟩ := ih
    refine ⟨(X * F, A - F, B), ?_⟩
    rw [pow_succ, ← mul_assoc, ← h]
    simp [assemble3, mul_comp, sub_comp]
    ring

variable [CharP K 3] {d : K}

/-- The inverse extracts the unique three coordinates of any input polynomial. -/
def ternaryEquiv (hd : d^2 = -1) : (K[X] × K[X] × K[X]) ≃ₗ[K] K[X] :=
  LinearEquiv.ofBijective assemble3 ⟨by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨A,B,F⟩ h
    obtain ⟨ha,hb,hf⟩ := triple_test (0 : K[X]) A B F 0 hd h.symm
      (dvd_zero _) (by simp) (by simp)
    simp only [zero_dvd_iff] at ha hb hf
    exact Prod.ext (by_contra fun hn => comp3_ne_zero hn ha)
      (Prod.ext (by_contra fun hn => comp3_ne_zero hn hb)
                (by_contra fun hn => comp3_ne_zero hn hf)), assemble3_surjective⟩

variable [DecidableEq K]

/-- The gcd is taken in the lower-degree coordinate variable. -/
def compressed (hd : d^2 = -1) (P : K[X]) : K[X] :=
  let t := (ternaryEquiv hd).symm P
  gcd t.1 (gcd t.2.1 t.2.2)

omit [CharP K 3] [DecidableEq K] in
private lemma comp_mono {A B : K[X]} (h : A ∣ B) :
    A.comp (X^3+X) ∣ B.comp (X^3+X) := by
  obtain ⟨C,rfl⟩ := h
  rw [mul_comp]
  exact dvd_mul_right _ _

omit [CharP K 3] in
private lemma dvd_comp_gcd (D A B : K[X]) :
    D ∣ (gcd A B).comp (X^3+X) ↔ D ∣ A.comp (X^3+X) ∧ D ∣ B.comp (X^3+X) := by
  constructor
  · exact fun h => ⟨h.trans (comp_mono (gcd_dvd_left _ _)), h.trans (comp_mono (gcd_dvd_right _ _))⟩
  rintro ⟨ha,hb⟩
  have h : EuclideanDomain.gcd A B ∣ gcd A B :=
    dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  apply dvd_trans _ (comp_mono h)
  rw [EuclideanDomain.gcd_eq_gcd_ab, add_comp, mul_comp, mul_comp]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

/-- Equality of common divisors, including all multiplicities. -/
theorem ternary_gcd_test (hd : d^2 = -1) (P D : K[X]) :
    D ∣ (compressed hd P).comp (X^3+X) ↔
      D ∣ P ∧ D ∣ taylor d P ∧ D ∣ taylor (-d) P := by
  let t := (ternaryEquiv hd).symm P
  have he : P = t.1.comp (X^3+X) + X * t.2.1.comp (X^3+X) + X^2 * t.2.2.comp (X^3+X) :=
    ((ternaryEquiv hd).apply_symm_apply P).symm
  unfold compressed
  dsimp only
  rw [dvd_comp_gcd, dvd_comp_gcd]
  constructor
  · rintro ⟨ha,hb,hf⟩
    have aux (x : K[X]) :
        D ∣ t.1.comp (X^3+X) + x * t.2.1.comp (X^3+X) + x^2 * t.2.2.comp (X^3+X) :=
      dvd_add (dvd_add ha (dvd_mul_of_dvd_right hb _)) (dvd_mul_of_dvd_right hf _)
    have hd' : (-d)^2 = -1 := by rwa [neg_sq]
    rw [he]
    constructor
    · exact aux X
    constructor
    · simp only [map_add, taylor_mul, taylor_pow, taylor_X, invariant3 _ hd]
      exact aux _
    · simp only [map_add, taylor_mul, taylor_pow, taylor_X, invariant3 _ hd']
      exact aux _
  rintro ⟨h0,hp,hm⟩
  exact triple_test _ _ _ _ _ hd he h0 hp hm

variable {ι : Type*}

theorem ternary_family_test (hd : d^2 = -1) (s : Finset ι) (P : ι → K[X]) (D : K[X]) :
    D ∣ (s.gcd (fun i => compressed hd (P i))).comp (X^3+X) ↔
      ∀ i ∈ s, D ∣ P i ∧ D ∣ taylor d (P i) ∧ D ∣ taylor (-d) (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.gcd_insert, dvd_comp_gcd, ternary_gcd_test, ih, Finset.forall_mem_insert]

/-- The same family gcd works for every nonzero pivot j. One can take
the least degree loss r - deg(P j) among the pivots. -/
theorem ternary_family_bound (hd : d^2 = -1) (s : Finset ι) (P : ι → K[X])
    (G : K[X]) (p g : ℕ)
    (hall : ∀ i ∈ s, G^p ∣ P i ∧ G^p ∣ taylor d (P i) ∧ G^p ∣ taylor (-d) (P i))
    {j : ι} (hj : j ∈ s) (hne : P j ≠ 0)
    (Q : K[X]) (r : ℕ) (he : P j = G^p * Q) (hq : p*g + Q.natDegree ≤ r) :
    p*g + (P j).natDegree ≤ r + 3 * (s.gcd fun i => compressed hd (P i)).natDegree := by
  let H := s.gcd fun i => compressed hd (P i)
  have hdiv : G^p ∣ H.comp (X^3+X) := (ternary_family_test hd s P _).mpr hall
  have hn : H.comp (X^3+X) ≠ 0 := by
    have h := ((ternary_family_test hd s P (H.comp (X^3+X))).mp (dvd_refl _) j hj).1
    exact fun h0 => hne (zero_dvd_iff.mp (h0 ▸ h))
  have hle := natDegree_le_of_dvd hdiv hn
  rw [natDegree_comp, deg3] at hle
  have hub : (P j).natDegree ≤ (G^p).natDegree + Q.natDegree := by
    rw [he]; exact natDegree_mul_le
  change p*g + (P j).natDegree ≤ r + 3*H.natDegree
  omega

end
end FibonacciEight

#print axioms FibonacciEight.assemble3_surjective
#print axioms FibonacciEight.ternaryEquiv
#print axioms FibonacciEight.ternary_gcd_test
#print axioms FibonacciEight.ternary_family_test
#print axioms FibonacciEight.ternary_family_bound
