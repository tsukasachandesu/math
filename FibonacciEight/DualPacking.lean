import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference

/-!
# Counting all small extensions at once

In cubic_profile.md, E is the span of the full kernel, L its dual, F the
span of the correction kernel, and p orthogonal projection onto F. Only the
contraction property and the arithmetic separation of the grid are needed.
The primal is written as the set of integral functionals on L.
-/

open OAI.NumberTheory.Transcendence.Arith
open scoped RealInnerProductSpace

namespace FibonacciEight.DualPacking

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T I : Type}

/-- A closed ball intersected with an additive lattice. -/
def points {G : Type} [NormedAddCommGroup G] (L : Submodule ℤ G) (h : ℝ) :=
  {x : G // x ∈ L ∧ ‖x‖ ≤ h}

/-- Distinct grid points stay apart modulo the kernel lattice.
The diagonal case also rules out short nonzero periods. -/
def Separated (L : Submodule ℤ E) (p : E →ₗ[ℝ] F) (z : T → E) (h : ℝ) : Prop :=
  ∀ t t' : T, ∀ v ∈ L, p v = 0 → ‖v - (z t - z t')‖ ≤ 4 * h → t = t' ∧ v = 0

/-- It suffices to test the grid against a family of integral pairings.
In the application the probes are **projections** of the integer lifts. -/
theorem separated_of_probes (L : Submodule ℤ E) (p : E →ₗ[ℝ] F)
    (z : T → E) (u : I → E) (h : ℝ)
    (hint : ∀ v ∈ L, p v = 0 → ∀ i, ∃ m : ℤ, ⟪v, u i⟫ = m)
    (hdet : ∀ v ∈ L, p v = 0 → (∀ i, ⟪v, u i⟫ = 0) → v = 0)
    (hsmall : ∀ i, 4 * h * ‖u i‖ < 1)
    (hgrid : ∀ t t', t ≠ t' → ∃ i, ∀ m : ℤ,
      4 * h * ‖u i‖ < |⟪z t - z t', u i⟫ - m|) :
    Separated L p z h := by
  intro t t' v hv hp hnear
  have bound (i : I) : |⟪z t - z t', u i⟫ - ⟪v, u i⟫| ≤ 4 * h * ‖u i‖ := by
    rw [abs_sub_comm, ← inner_sub_left]
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
  have heq : t = t' := by
    by_contra hne
    obtain ⟨i,hi⟩ := hgrid t t' hne
    obtain ⟨m,hm⟩ := hint v hv hp i
    exact (hi m).not_ge (by rw [← hm]; exact bound i)
  subst t'
  refine ⟨rfl, hdet v hv hp fun i => ?_⟩
  obtain ⟨m,hm⟩ := hint v hv hp i
  have hlt := (bound i).trans_lt (hsmall i)
  rw [sub_self, inner_zero_left, zero_sub, abs_neg, hm] at hlt
  have hm0 : m = 0 := by
    by_contra hne
    exact hlt.not_ge (by exact_mod_cast Int.one_le_abs hne)
  rw [hm, hm0, Int.cast_zero]

/-- Each near lift can be translated by **every** small vector of L.
Separation makes all projected translates distinct, even in a single fibre. -/
theorem packing (L : Submodule ℤ E) (J : Submodule ℤ F)
    (p : E →ₗ[ℝ] F) (z : T → E) (h : ℝ)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (hmap : ∀ x ∈ L, p x ∈ J) (hz : ∀ t, p (z t) = 0)
    (hsep : Separated L p z h) (hcover : ∀ t, ∃ v ∈ L, ‖v - z t‖ ≤ h)
    [Finite (points J (2 * h))] :
    Nat.card T * Nat.card (points L h) ≤ Nat.card (points J (2 * h)) := by
  choose v hv hnear using hcover
  let x (a : T × points L h) := v a.1 + a.2.val
  have hx (a) : x a ∈ L := L.add_mem (hv a.1) a.2.property.1
  have hb (a) : ‖x a - z a.1‖ ≤ 2 * h := by
    rw [show x a - z a.1 = (v a.1 - z a.1) + a.2.val by unfold x; abel, two_mul]
    exact (norm_add_le ..).trans (add_le_add (hnear a.1) a.2.property.2)
  let f (a : T × points L h) : points J (2 * h) :=
    ⟨p (x a), hmap _ (hx a), by
      have le := (hp _).trans (hb a)
      rwa [map_sub, hz, sub_zero] at le⟩
  have inj : Function.Injective f := by
    intro a b he
    have he' : p (x a) = p (x b) := congrArg Subtype.val he
    have hdist : ‖(x a - x b) - (z a.1 - z b.1)‖ ≤ 4 * h := by
      rw [sub_sub_sub_comm, show 4 * h = 2 * h + 2 * h by ring]
      exact (norm_sub_le ..).trans (add_le_add (hb a) (hb b))
    obtain ⟨ht,hx'⟩ := hsep _ _ _ (L.sub_mem (hx a) (hx b))
      (by rw [map_sub, he', sub_self]) hdist
    have eq : v a.1 + a.2.val = v b.1 + b.2.val := sub_eq_zero.mp hx'
    rw [ht] at eq
    exact Prod.ext ht (Subtype.ext (add_left_cancel eq))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f inj

/-- A strict deficit gives a short integral functional seeing the grid.
This uses the OAI Euclidean transference theorem with its dimension loss. -/
theorem exists_short_of_count [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (J : Submodule ℤ F) (p : E →ₗ[ℝ] F) (z : T → E)
    (B h : ℝ) (hB : 0 < B) (hscale : (Module.finrank ℝ E : ℝ)^2 / B ≤ h)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (hmap : ∀ x ∈ L, p x ∈ J) (hz : ∀ t, p (z t) = 0)
    (hsep : Separated L p z h) [Finite (points J (2 * h))]
    (hcount : Nat.card (points J (2 * h)) < Nat.card T * Nat.card (points L h)) :
    ∃ y : E, ‖y‖ ≤ B ∧ (∀ v ∈ L, ∃ m : ℤ, ⟪y, v⟫ = m) ∧ ∃ t, ⟪y, z t⟫ ≠ 0 := by
  classical
  let : TransferLaws := TransferLaws.assemblyStep
  by_contra bad
  refine hcount.not_ge (packing L J p z h hp hmap hz hsep fun t => ?_)
  obtain ⟨v,hv,hd⟩ := TransferLaws.euclidean L (z t) B hB (by
    intro y hy hi
    have zero : ⟪y, z t⟫ = 0 := by_contra fun hne => bad ⟨y,hy,hi,t,hne⟩
    exact ⟨0, by rw [zero]; norm_num⟩)
  exact ⟨v,hv,hd.trans hscale⟩

end
end FibonacciEight.DualPacking

#print axioms FibonacciEight.DualPacking.separated_of_probes
#print axioms FibonacciEight.DualPacking.packing
#print axioms FibonacciEight.DualPacking.exists_short_of_count
