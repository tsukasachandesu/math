import Differences
import LocalValues

/-!
A class of sequences regular on an arithmetic progression. Each application
of the forward difference lands in p times the same class, so no completion
or choice of a p-adic logarithm is needed.
-/

open Finset NumberField
open scoped NumberField

noncomputable section

namespace FibonacciNine

variable (M : Model) {L : Type*} [Field L] (ρ : 𝓞 M.K →+* L) (p : ℕ)

/--
A regular sequence is built from integral constants and geometric sequences
with ratio 1 mod p, using the ring operations and inversion of units.
-/
inductive Regular : StreamR → Prop
  | constant {x : ℝ} {c : L} (h : Red M ρ x c) : Regular (fun _ => x)
  | geom {F : StreamR} {x : ℝ} {c : L} (h : Red M ρ x c)
      (he : ∀ j, F (j+1) = F j * (1 + p*x))
      (hr : ∀ j, ∃ b, Red M ρ (F j) b) : Regular F
  | add {F G : StreamR} (h : Regular F) (k : Regular G) : Regular (fun i => F i + G i)
  | mul {F G : StreamR} (h : Regular F) (k : Regular G) : Regular (fun i => F i * G i)
  | neg {F : StreamR} (h : Regular F) : Regular (fun i => - F i)
  | inv {F : StreamR} (h : Regular F) (hu : ∀ j, ∃ b, Red M ρ (F j) b ∧ b ≠ 0) :
      Regular (fun i => (F i)⁻¹)

namespace Regular

variable {M ρ p} {F G : StreamR}

lemma value (h : Regular M ρ p F) (j : ℕ) : ∃ c, Red M ρ (F j) c := by
  induction h with
  | constant h => exact ⟨_, h⟩
  | geom _ _ hr => exact hr j
  | add _ _ ih ik =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, k⟩ := ik
    exact ⟨_, h.add k⟩
  | mul _ _ ih ik =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, k⟩ := ik
    exact ⟨_, h.mul k⟩
  | neg _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, h.neg⟩
  | inv _ hu _ =>
    obtain ⟨_, h, hh⟩ := hu j
    exact ⟨_, h.inv hh⟩

lemma next (h : Regular M ρ p F) : Regular M ρ p (fun j => F (j+1)) := by
  induction h with
  | constant h => exact .constant h
  | geom h he hr => exact .geom h (fun j => he (j+1)) (fun j => hr (j+1))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | neg _ ih => exact ih.neg
  | inv _ hu ih => exact ih.inv fun j => hu (j+1)

lemma derivative (h : Regular M ρ p F) :
    ∃ G, Regular M ρ p G ∧ ∀ i, delta F i = (p:ℝ) * G i := by
  induction h with
  | constant _ =>
    exact ⟨_, .constant (Red.zero M ρ), fun i => by simp [delta]⟩
  | geom h he hr =>
    refine ⟨_, (Regular.geom (p := p) h he hr).mul (.constant h), fun i => ?_⟩
    rw [delta, he]; ring
  | add _ _ ih ik =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨f, hf, hk⟩ := ik
    refine ⟨_, hg.add hf, fun i => ?_⟩
    simp only [delta] at he hk ⊢
    linear_combination he i + hk i
  | mul h k ih ik =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨f, hf, hk⟩ := ik
    refine ⟨_, (hg.mul k.next).add (h.mul hf), fun i => ?_⟩
    rw [delta, mul_add, ← mul_assoc, ← he, mul_left_comm (p:ℝ), ← hk, delta, delta]
    ring
  | neg _ ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨_, hg.neg, fun i => ?_⟩
    rw [delta, mul_neg, ← he, delta]
    ring
  | @inv F h hu ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hi := h.inv hu
    refine ⟨_, (hg.neg.mul hi).mul hi.next, fun i => ?_⟩
    have hn (j : ℕ) : F j ≠ 0 := by
      obtain ⟨_, hj, hne⟩ := hu j
      exact hj.ne hne
    rw [delta, ← mul_assoc, ← mul_assoc, mul_neg, ← he, delta]
    have h0 := hn i
    have h1 := hn (i+1)
    field_simp
    ring

lemma scaled (h : Regular M ρ p F) (n j : ℕ) :
    ∃ x c, Red M ρ x c ∧ (n.factorial:ℝ) * diff F n j = (p:ℝ)^n * x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨c, hc⟩ := h.value j
    exact ⟨_, c, hc, by simp [diff]⟩
  | succ n ih =>
    obtain ⟨G, hg, he⟩ := h.derivative
    obtain ⟨x, c, hx, hh⟩ := ih hg
    refine ⟨x, c, hx, ?_⟩
    have hd := diff.step' F n j
    rw [show delta F = (fun i => (p:ℝ) * G i) from funext he, diff.const_mul] at hd
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ', mul_assoc (p:ℝ), ← hh,
      mul_comm ((n:ℝ)+1), mul_assoc, ← hd]
    ring

lemma sum {ι : Type*} {s : Finset ι} {A : ι → StreamR}
    (h : ∀ i ∈ s, Regular M ρ p (A i)) : Regular M ρ p (fun j => ∑ i ∈ s, A i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .constant (Red.zero M ρ)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Regular

#print axioms Regular.derivative
#print axioms Regular.scaled

end FibonacciNine
