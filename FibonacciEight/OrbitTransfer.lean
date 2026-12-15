import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference

/-!
# Modular separation for integral auxiliary polynomials

Use the real span of the Taylor constraint rows as `S`.
The target `t` is one integral linear form on the polynomial coefficients.
Taking the modulus to be 5 tests one coefficient of P(1,Y) modulo 5.
The lower bound on the distance to `modMesh` is a hypothesis.
-/

open OAI.NumberTheory.Transcendence.Arith

namespace FibonacciEight
noncomputable section
variable {ι : Type} [Fintype ι]

def realVec (z : ι → ℤ) : ι → ℝ := fun i => z i

/-- The additive group S + m ℤⁿ. -/
def modMesh (S : Submodule ℝ (ι → ℝ)) (m : ℤ) : AddSubgroup (ι → ℝ) where
  carrier := {x | ∃ s ∈ S, ∃ z : ι → ℤ, x = s + (m : ℝ) • realVec z}
  zero_mem' := ⟨0, S.zero_mem, 0, by ext; simp [realVec]⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,z,rfl⟩ ⟨s',hs',z',rfl⟩
    refine ⟨_, S.add_mem hs hs', z+z', ?_⟩
    ext; simp [realVec]; ring
  neg_mem' := by
    rintro _ ⟨s,hs,z,rfl⟩
    refine ⟨_, S.neg_mem hs, -z, ?_⟩
    ext; simp [realVec, add_comm]

private lemma cast_dot (u v : ι → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℝ) = realVec u ⬝ᵥ realVec v := by
  simp [dotProduct, realVec]

/-- Separation from a translated real target, before choosing its arithmetic form. -/
private theorem separate_real (S : Submodule ℝ (ι → ℝ)) (u : ι → ℝ)
    (m : ℤ) (hm : 0 < m) (B : ℝ) (hB : 0 < B)
    (hfar : ∀ x ∈ modMesh S m,
      (m : ℝ) * (Fintype.card ι : ℝ)^2 / B < ‖x - u‖) :
    ∃ f : ι → ℤ, (∀ i, |(f i : ℝ)| ≤ B) ∧
      (∀ s ∈ S, realVec f ⬝ᵥ s = 0) ∧ ¬ ∃ n : ℤ, realVec f ⬝ᵥ u = (m : ℝ) * n := by
  classical
  let : TransferLaws := TransferLaws.assemblyStep
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨y,hy,hdual,hsep⟩ : ∃ y : ι → ℝ, (∀ i, |y i| ≤ B / m) ∧
      (∀ x ∈ modMesh S m, ∃ n : ℤ, y ⬝ᵥ x = n) ∧
      ¬ ∃ n : ℤ, y ⬝ᵥ u = n := by
    by_contra bad
    obtain ⟨x,hx,h⟩ := TransferLaws.real (modMesh S m).toIntSubmodule
      (u) (B / m) (div_pos hB hm') (by
        intro y hy hd
        obtain ⟨n,hn⟩ : ∃ n : ℤ, y ⬝ᵥ u = n :=
          by_contra fun h => bad ⟨y,hy,hd,h⟩
        exact ⟨n, by rw [hn]; norm_num⟩)
    rw [div_div_eq_mul_div, mul_comm] at h
    exact (hfar x hx).not_ge h
  have hyS (s) (hs : s ∈ S) : y ⬝ᵥ s = 0 := by
    by_contra ne
    let a := (1/2 : ℝ) / (y ⬝ᵥ s)
    obtain ⟨k,hk⟩ := hdual (a • s) ⟨_, S.smul_mem a hs, 0, by ext; simp [realVec]⟩
    rw [dotProduct_smul, smul_eq_mul, show a * (y ⬝ᵥ s) = 1/2 from div_mul_cancel₀ _ ne] at hk
    rcases le_or_gt k 0 with h|h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      linarith
  have hyZ (i : ι) : ∃ n : ℤ, (m : ℝ) * y i = n := by
    obtain ⟨n,hn⟩ := hdual (Pi.single i (m : ℝ)) ⟨0, S.zero_mem, Pi.single i 1, by
      ext j
      by_cases h : j = i <;> simp [realVec, h]⟩
    exact ⟨n, by simpa [mul_comm] using hn⟩
  choose f hf using hyZ
  have he : realVec f = (m : ℝ) • y := funext fun i => (hf i).symm
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    rw [← hf i, abs_mul, abs_of_pos hm', mul_comm]
    exact (le_div_iff₀ hm').mp (hy i)
  · intro s hs
    rw [he, smul_dotProduct, hyS s hs, smul_zero]
  · rintro ⟨k,hk⟩
    rw [he, smul_dotProduct] at hk
    exact hsep ⟨k, mul_left_cancel₀ hm'.ne' hk⟩

/-- If t is far enough from the mesh in sup norm, a short integer vector
annihilates S and pairs nontrivially with t modulo m. -/
theorem exists_short_mod (S : Submodule ℝ (ι → ℝ)) (t : ι → ℤ)
    (m : ℤ) (hm : 0 < m) (B : ℝ) (hB : 0 < B)
    (hfar : ∀ x ∈ modMesh S m,
      (m : ℝ) * (Fintype.card ι : ℝ)^2 / B < ‖x - realVec t‖) :
    ∃ f : ι → ℤ, (∀ i, |(f i : ℝ)| ≤ B) ∧
      (∀ s ∈ S, realVec f ⬝ᵥ s = 0) ∧ ¬ m ∣ f ⬝ᵥ t := by
  obtain ⟨f,hf,hs,hsep⟩ := separate_real S (realVec t) m hm B hB hfar
  refine ⟨f,hf,hs,?_⟩
  rintro ⟨k,hk⟩
  apply hsep
  refine ⟨k, ?_⟩
  rw [← cast_dot, hk, Int.cast_mul]

/-- Real-direction version for the five-function coefficient test.
Here the desired pairing only has to be nonzero over the integers. -/
theorem exists_short_nonzero (S : Submodule ℝ (ι → ℝ)) (t : ι → ℤ)
    (θ B : ℝ) (hB : 0 < B)
    (hfar : ∀ x ∈ modMesh S 1, (Fintype.card ι : ℝ)^2 / B < ‖x - θ • realVec t‖) :
    ∃ f : ι → ℤ, (∀ i, |(f i : ℝ)| ≤ B) ∧
      (∀ s ∈ S, realVec f ⬝ᵥ s = 0) ∧ f ⬝ᵥ t ≠ 0 := by
  obtain ⟨f,hf,hs,hsep⟩ := separate_real S (θ • realVec t) 1 (by decide) B hB
    (by simpa using hfar)
  refine ⟨f,hf,hs,fun he => hsep ⟨0, ?_⟩⟩
  rw [dotProduct_smul, ← cast_dot, he]
  simp

/-- The converse bound loses only a polynomial factor in dimension
for fixed modulus. -/
theorem short_mod_lower_bound (S : Submodule ℝ (ι → ℝ)) (t f : ι → ℤ)
    (m : ℤ) (B : ℝ) (hb : ∀ i, |(f i : ℝ)| ≤ B)
    (hk : ∀ s ∈ S, realVec f ⬝ᵥ s = 0) (hne : ¬ m ∣ f ⬝ᵥ t) :
    ∀ x ∈ modMesh S m, 1 ≤ (Fintype.card ι : ℝ) * B * ‖x - realVec t‖ := by
  rintro x ⟨s,hs,z,rfl⟩
  let w := s + (m : ℝ) • realVec z - realVec t
  have hn : m * (f ⬝ᵥ z) - f ⬝ᵥ t ≠ 0 := fun h => hne ⟨_, (sub_eq_zero.mp h).symm⟩
  have he : ((m * (f ⬝ᵥ z) - f ⬝ᵥ t : ℤ) : ℝ) = realVec f ⬝ᵥ w := by
    unfold w
    rw [Int.cast_sub, Int.cast_mul, cast_dot, cast_dot, dotProduct_sub,
        dotProduct_add, hk _ hs, zero_add, dotProduct_smul, smul_eq_mul]
  calc
    (1 : ℝ) ≤ |realVec f ⬝ᵥ w| := by
      rw [← he]
      exact_mod_cast Int.one_le_abs hn
    _ ≤ ∑ i, |realVec f i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B * ‖w‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hb i) (norm_le_pi_norm w i) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end
end FibonacciEight

#print axioms FibonacciEight.exists_short_mod
#print axioms FibonacciEight.short_mod_lower_bound
#print axioms FibonacciEight.exists_short_nonzero
