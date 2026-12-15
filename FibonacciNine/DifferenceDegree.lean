import LocalFactorial

/-!
Top normalized difference after reduction. The product rule has no
factorials, so it holds without a characteristic versus degree restriction.
-/

open NumberField Finset
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable (M : Model) {L : Type*} [Field L] (ρ : 𝓞 M.K →+* L)

structure DiffTop (F : StreamR) (d : ℕ) (c : L) : Prop where
  integral : ∀ n j, ∃ b, Red M ρ (diff F n j) b
  top : ∀ j, Red M ρ (diff F d j) c
  high : ∀ n > d, ∀ j, Red M ρ (diff F n j) 0

namespace DiffTop

variable {M ρ} {F G : StreamR} {d e : ℕ} {c b : L}

lemma of_const {x : ℝ} (h : Red M ρ x c) : DiffTop M ρ (fun _ => x) 0 c := by
  have h0 (n : ℕ) (hn : 0 < n) (j : ℕ) : Red M ρ (diff (fun _ => x) n j) 0 := by
    rw [diff.constant _ hn]; exact Red.zero M ρ
  refine ⟨?_, fun j => by simpa [diff] using h, h0⟩
  rintro (_ | n) j
  · exact ⟨c, by simpa [diff] using h⟩
  · exact ⟨_, h0 _ (Nat.succ_pos n) j⟩

lemma of_regular {p : ℕ} [CharP L p] (hp : p.Prime) (h : Regular M ρ p F)
    (hc : ∀ j, Red M ρ (F j) c) : DiffTop M ρ F 0 c := by
  refine ⟨?_, fun j => by simpa [diff] using hc j, fun _ hn j => h.higher hp hn j⟩
  rintro (_ | n) j
  · exact ⟨c, by simpa [diff] using hc j⟩
  · exact ⟨_, h.higher hp (Nat.succ_pos n) j⟩

lemma of_step {p : ℕ} [CharP L p] (hp : p.Prime) (hp5 : 5 < p)
    (h : Regular M ρ p (delta F)) (hF : ∀ j, ∃ y, Red M ρ (F j) y)
    (hc : ∀ j, Red M ρ (delta F j) c) : DiffTop M ρ F 1 c := by
  have h1 (j : ℕ) : Red M ρ (diff F 1 j) c := by
    simpa [diff, delta] using hc j
  refine ⟨?_, h1, fun _ hn j => h.primitive_higher hp hp5 hn j⟩
  rintro (_ | _ | n) j
  · simpa [diff] using hF j
  · exact ⟨_, h1 j⟩
  · exact ⟨_, h.primitive_higher hp hp5 (by omega) j⟩

lemma mul (hf : DiffTop M ρ F d c) (hg : DiffTop M ρ G e b) :
    DiffTop M ρ (fun j => F j * G j) (d+e) (c*b) := by
  have low (n j : ℕ) : ∃ v, Red M ρ (diff (fun i => F i * G i) n j) v := by
    choose a ha using hf.integral
    choose u hu using hg.integral
    rw [diff.mul]
    exact ⟨_, Red.sum (g := fun k => a k j * u (n-k) (j+k))
      fun k _ => (ha k j).mul (hu (n-k) (j+k))⟩
  have zero (n j k : ℕ) (h : d < k ∨ e < n-k) :
      Red M ρ (diff F k j * diff G (n-k) (j+k)) 0 := by
    rcases h with h | h
    · obtain ⟨_, hv⟩ := hg.integral (n-k) (j+k)
      simpa only [zero_mul] using (hf.high _ h j).mul hv
    · obtain ⟨_, hv⟩ := hf.integral k j
      simpa only [mul_zero] using hv.mul (hg.high _ h (j+k))
  refine ⟨low, ?_, ?_⟩
  · intro j
    rw [diff.mul]
    have ht : (∑ k ∈ range (d+e+1), if k = d then c*b else 0) = c*b := by
      simp [show d < d+e+1 by omega]
    rw [← ht]
    refine Red.sum fun k _ => ?_
    by_cases hk : k = d
    · subst k
      simp only [↓reduceIte, Nat.add_sub_cancel_left]
      exact (hf.top j).mul (hg.top _)
    · simp only [hk, ↓reduceIte]
      exact zero _ _ _ (by omega)
  · intro n hn j
    rw [diff.mul]
    simpa only [sum_const_zero] using
      (Red.sum (s := range (n+1)) (g := fun _ => 0) fun k _ => zero n j k (by omega))

lemma pow (hf : DiffTop M ρ F d c) (k : ℕ) :
    DiffTop M ρ (fun j => F j ^ k) (k*d) (c^k) := by
  induction k with
  | zero => simpa using (of_const (Red.one M ρ))
  | succ k ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {A : ι → StreamR} {c : ι → L}
    (h : ∀ i ∈ s, DiffTop M ρ (A i) d (c i)) :
    DiffTop M ρ (fun j => ∑ i ∈ s, A i j) d (∑ i ∈ s, c i) := by
  constructor
  · intro n j
    choose! v hv using fun i hi => (h i hi).integral n j
    rw [diff.sum]
    exact ⟨_, Red.sum hv⟩
  · intro j
    rw [diff.sum]
    exact Red.sum fun i hi => (h i hi).top j
  · intro n hn j
    rw [diff.sum]
    simpa only [sum_const_zero] using
      (Red.sum (s := s) (g := fun _ => 0) fun i hi => (h i hi).high n hn j)

end DiffTop

#print axioms DiffTop.of_step
#print axioms DiffTop.mul
#print axioms DiffTop.sum

end FibonacciNine
