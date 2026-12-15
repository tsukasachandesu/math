import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference

/-!
# Short dual generators detect a prescribed coordinate

The subgroup G can be an integer span, or the kernel of a certificate
in a finite quotient. Halving costs a factor three independent of the
number of steps. All norms are Euclidean in the application.
-/

open OAI.NumberTheory.Transcendence.Arith
open scoped RealInnerProductSpace

namespace FibonacciEight.DualChain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every half-scale can be approximated, an initial approximant is
in any subgroup containing all vectors of length at most 3*h. -/
theorem halves (L G : Submodule ℤ E) (h : ℝ) (hh : 0 ≤ h)
    (small : ∀ v ∈ L, ‖v‖ ≤ 3*h → v ∈ G)
    (k : ℕ) (z : E) (hk : ‖z‖ ≤ (2:ℝ)^k*h)
    (cover : ∀ j : ℕ, j ≤ k → ∃ w ∈ L, ‖w - ((2:ℝ)⁻¹)^j • z‖ ≤ h)
    (v : E) (hv : v ∈ L) (near : ‖v-z‖ ≤ h) : v ∈ G := by
  induction k generalizing z v with
  | zero =>
    rw [pow_zero, one_mul] at hk
    apply small v hv
    have le := norm_sub_le (v-z) (-z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at le
    linarith
  | succ k ih =>
    obtain ⟨w,hw,hwz⟩ := cover 1 (Nat.succ_pos _)
    rw [pow_one] at hwz
    have member : w ∈ G := by
      refine ih ((2:ℝ)⁻¹ • z) ?_ ?_ w hw hwz
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
        rw [pow_succ] at hk
        linarith
      · intro j hj
        rw [smul_smul, ← pow_succ]
        exact cover _ (Nat.succ_le_succ hj)
    have step : v - (w+w) ∈ G := by
      refine small _ (L.sub_mem hv (L.add_mem hw hw)) ?_
      let r := w - (2:ℝ)⁻¹ • z
      have he : v - (w+w) = (v-z) - (r+r) := by
        have hz : (2:ℝ)⁻¹ • z + (2:ℝ)⁻¹ • z = z := by
          rw [← add_smul]
          norm_num
        unfold r
        rw [sub_add_sub_comm, hz]
        abel
      rw [he]
      have hr : ‖r‖ ≤ h := hwz
      linarith [norm_sub_le (v-z) (r+r), norm_add_le r r]
    exact sub_add_cancel v (w+w) ▸ G.add_mem step (G.add_mem member member)

/-- An omitted generator gives a short integral functional with nonzero value. -/
theorem exists_of_missing [FiniteDimensional ℝ E] (L G : Submodule ℤ E)
    (z : E) (hz : z ∈ L) (missing : z ∉ G) (B h : ℝ)
    (hB : 0 < B) (hh : 0 ≤ h) (scale : (Module.finrank ℝ E : ℝ)^2/B ≤ h)
    (small : ∀ v ∈ L, ‖v‖ ≤ 3*h → v ∈ G) (k : ℕ) (hk : ‖z‖ ≤ (2:ℝ)^k*h) :
    ∃ y : E, ‖y‖ ≤ B ∧ (∀ v ∈ L, ∃ m : ℤ, ⟪y,v⟫ = m) ∧ ⟪y,z⟫ ≠ 0 := by
  let : TransferLaws := TransferLaws.assemblyStep
  by_contra bad
  refine missing (halves L G h hh small k z hk ?_ z hz (by simpa using hh))
  intro j _
  obtain ⟨w,hw,hwz⟩ := TransferLaws.euclidean L (((2:ℝ)⁻¹)^j • z) B hB (by
    intro y hy hi
    have hz0 : ⟪y,z⟫ = 0 := by_contra fun ne => bad ⟨y,hy,hi,ne⟩
    exact ⟨0, by rw [real_inner_smul_right, hz0]; norm_num⟩)
  exact ⟨w,hw,hwz.trans scale⟩

/-- In the reverse direction every short generator pairs to zero. -/
theorem annihilates (y v : E) (B h : ℝ) (hB : 0 < B) (hh : B*h < 1)
    (hy : ‖y‖ ≤ B) (hv : ‖v‖ ≤ h) (hint : ∃ m : ℤ, ⟪y,v⟫ = m) :
    ⟪y,v⟫ = 0 := by
  have le := (abs_real_inner_le_norm y v).trans
    (mul_le_mul hy hv (norm_nonneg _) hB.le)
  obtain ⟨m,hm⟩ := hint
  rw [hm] at le ⊢
  have me : m = 0 := by
    by_contra hn
    exact (le.trans_lt hh).not_ge (by exact_mod_cast Int.one_le_abs hn)
  simp [me]

end FibonacciEight.DualChain

#print axioms FibonacciEight.DualChain.halves
#print axioms FibonacciEight.DualChain.exists_of_missing
#print axioms FibonacciEight.DualChain.annihilates
