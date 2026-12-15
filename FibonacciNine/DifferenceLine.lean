import DifferenceDegree

/-!
A vertical line can be recovered even when many of its points reduce to
the same residue. Use the last nonzero coefficient and a finite difference.
-/

open NumberField Finset
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable {M : Model} {L : Type*} [Field L] {ρ : 𝓞 M.K →+* L}
  {U V : StreamR} {x w : L}

private lemma flat_mul {e : ℕ} (h : DiffTop M ρ U 0 0) (k : DiffTop M ρ V e w) (n j : ℕ) :
    Red M ρ (diff (fun i => U i * V i) n j) 0 := by
  have hh (i : ℕ) : Red M ρ (diff U i j) 0 := by
    cases i with
    | zero => exact h.top j
    | succ i => exact h.high _ (Nat.succ_pos _) j
  have ht (i : ℕ) : Red M ρ (diff U i j * diff V (n-i) (j+i)) 0 := by
    obtain ⟨_, hv⟩ := k.integral (n-i) (j+i)
    simpa only [zero_mul] using (hh i).mul hv
  rw [diff.mul]
  simpa only [sum_const_zero] using
    (Red.sum (s := range (n+1)) (g := fun _ => 0) fun i _ => ht i)

private lemma last_coefficient {e : ℕ} (A : ℕ → StreamR) (c : ℕ → L)
    (ha : ∀ i, DiffTop M ρ (A i) 0 (c i)) (hv : DiffTop M ρ V 1 w) (hw : w ≠ 0)
    (hzero : ∀ i ≤ e, (∑ k ∈ range (e+1), A k i * V i ^ k) = 0)
    (j : ℕ) (hj : j ≤ e) : c j = 0 := by
  classical
  by_contra hc
  let J := (range (e+1)).filter (fun k => c k ≠ 0)
  have hJ : J.Nonempty := ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩⟩
  let d := J.max' hJ
  have hd := mem_filter.mp (J.max'_mem hJ)
  have hd1 : d ≤ e := Nat.le_of_lt_succ (mem_range.mp hd.1)
  have hd2 : c d ≠ 0 := hd.2
  let F (k i : ℕ) := A k i * V i ^ k
  have term (k : ℕ) (hk : k ∈ range (e+1)) :
      Red M ρ (diff (F k) d 0) (if k = d then c d * w ^ d else 0) := by
    have h : DiffTop M ρ (F k) k (c k * w ^ k) := by
      simpa only [F, mul_one, Nat.zero_add] using (ha k).mul (hv.pow k)
    rcases lt_trichotomy k d with hlt | he | hgt
    · simp only [hlt.ne, ↓reduceIte]
      exact h.high d hlt 0
    · subst k
      simp only [↓reduceIte]
      exact h.top 0
    · simp only [hgt.ne', ↓reduceIte]
      have hu : c k = 0 := by
        by_contra hn
        exact hgt.not_ge (le_max' J k (mem_filter.mpr ⟨hk, hn⟩))
      have hp := ha k
      rw [hu] at hp
      exact flat_mul hp (hv.pow k) d 0
  have hr := Red.sum term
  rw [← diff.sum, diff.zero_if _ _ _ (by
    intro i hi
    rw [Nat.zero_add]
    exact hzero _ (hi.trans hd1))] at hr
  have he := hr.unique (Red.zero M ρ)
  simp only [sum_ite_eq', mem_range, Nat.lt_succ_of_le hd1, ↓reduceIte] at he
  exact mul_ne_zero hd2 (pow_ne_zero _ hw) he

/-- No bound on e in terms of the characteristic of L. -/
theorem Aux.diff_line (P : Aux) (hu : DiffTop M ρ U 0 x) (hv : DiffTop M ρ V 1 w)
    (hw : w ≠ 0) (hzero : ∀ i ≤ P.e, P.eval (U i) (V i) = 0)
    (j : ℕ) (hj : j ≤ P.e) : (∑ i ∈ range (P.n+1), (P.c i j : L) * x ^ i) = 0 := by
  let A (k m : ℕ) := ∑ i ∈ range (P.n+1), (P.c i k : ℝ) * U m ^ i
  let c (k : ℕ) := ∑ i ∈ range (P.n+1), (P.c i k : L) * x ^ i
  have ha (k : ℕ) : DiffTop M ρ (A k) 0 (c k) := by
    unfold A c
    refine DiffTop.sum fun i _ => ?_
    simpa only [Nat.mul_zero, Nat.zero_add] using
      (DiffTop.of_const (Red.of_int M ρ (P.c i k))).mul (hu.pow i)
  apply last_coefficient A c ha hv hw _ j hj
  intro i hi
  simpa only [A, sum_mul, Aux.eval, Aux.applyH, one_pow, mul_one] using hzero i hi

#print axioms Aux.diff_line

end FibonacciNine
