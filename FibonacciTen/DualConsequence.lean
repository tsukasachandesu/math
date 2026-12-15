import DualChain

/-!
The short-dual conclusion of cubic.md. Here L is the dual lattice.
The last hypothesis is the vanishing statement on the primal lattice,
written in terms of all integer-valued pairings on L.
-/

open scoped RealInnerProductSpace

namespace FibonacciTen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem in_integer_span (L : Submodule ℤ E) (z : E) (hz : z ∈ L)
    (B : ℝ) (hB : 0 < B)
    (zero : ∀ y : E, ‖y‖ ≤ B → (∀ v ∈ L, ∃ m : ℤ, ⟪y,v⟫ = m) → ⟪y,z⟫ = 0) :
    z ∈ Submodule.span ℤ
      {v : E | v ∈ L ∧ ‖v‖ ≤ 3*((Module.finrank ℝ E : ℝ)^2/B)} := by
  by_cases h : z = 0
  · rw [h]
    exact Submodule.zero_mem _
  let s := (Module.finrank ℝ E : ℝ)^2/B
  have hn : Nontrivial E := ⟨z,0,h⟩
  have hp : 0 < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hs : 0 < s := div_pos (pow_pos hp _) hB
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖z‖/s) (by norm_num : (1:ℝ) < 2)
  have hk' := (div_lt_iff₀ hs).mp hk
  by_contra missing
  obtain ⟨y,hy,hi,ne⟩ := FibonacciEight.DualChain.exists_of_missing L _ z hz
    missing B s hB hs.le le_rfl (fun _ hv hv' => Submodule.subset_span ⟨hv,hv'⟩)
    k hk'.le
  exact ne (zero y hy hi)

#print axioms in_integer_span
end FibonacciTen
