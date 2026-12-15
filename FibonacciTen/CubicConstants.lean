import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-!
Exact rational tests for the three directional levels in cubic.md.
Only the arithmetic of the inequalities is asserted here.
-/
namespace FibonacciTen

structure Case where
  p : ℕ
  nu : ℕ
  invH : ℕ
  u : ℚ
  v : ℚ
  c : ℚ
  d : ℚ
  cutoff : ℕ

namespace Case

def α : ℚ := 0.0506

def gap (rate lower upper : ℚ) : ℚ :=
  rate * α * (upper^2 - lower^2)

def check (s : Case) : Bool :=
  let h : ℚ := 1 / s.invH
  let n : ℚ := s.p / 2
  let small := s.nu == 4 || s.p == 8
  let T : ℚ := if s.nu == 4 then 13 + n / 2 else n^2 + 3*n + 4
  let r₁ : ℚ := if small then 1/2 else 2/n
  let r₂ : ℚ := if small then 1/2 else min (1/2) (8/n)
  let l : ℚ := if small then 0.05 else 5.1
  let m : ℚ := if small then 0.085 else 8.25
  let r : ℚ := if small then 0.135 else 13
  let scaleSq := if small then 70400*h else h/α
  let C : ℚ := 0.051 * (3*n+9) / 2
  let R : ℚ := (3*n^2+6*n)/4
  let J : ℚ := s.cutoff
  let extra := if s.cutoff == 0 then T*(T+1)*h
               else (J-1)*R*h+C*(s.u/(J+1))^2
  let b₁ := (T+1)*h
  let b₂ := (T*(T+1)+1)*h+2*C*l^2*scaleSq+extra
  let L := max (m-l) ((r-l)/3)
  let U := min (m/2) (m-l)
  let V := min (r/4) (min ((r-l)/3) ((r-m)/2))
  let u := s.u
  let v := s.v
  let c := s.c
  let d := s.d
  let sep : ℚ := 1/(275*s.nu*(s.p+56))
  let A := max (c-d) (c/3)
  let B := min (c-d) ((v-d)/2)
  decide (0 < h ∧ 0 < scaleSq ∧ 0 < l ∧ l < m ∧ m < r ∧
    m ≤ 2*l ∧ r ≤ 4*l ∧ r-m ≤ 2*l ∧ r-l ≤ 3*l ∧
    L < l ∧ (r-m)/2 < U ∧ 0 < V ∧
    h < gap r₁ L l * scaleSq ∧ h < gap r₂ ((r-m)/2) U * scaleSq ∧
    h < gap (1/2) 0 V * scaleSq ∧
    (J = 0 ∨ (s.nu = s.p ∧ 2 ≤ J)) ∧
    0 < v ∧ v ≤ 0.65 ∧ 2*v ≤ u ∧ 1.37 ≤ u ∧
    b₂ < gap 4 1.37 (3-1.37) ∧ b₂ < gap 1 v (3-v) ∧
    b₁ < gap 4 v (1.37-v) ∧
    b₂ < gap 4 (u-v) (3-u) ∧ b₂ < gap 2 v (min (u-v) ((3-v)/2)) ∧
    0 < d ∧ d < c ∧ c < v ∧ d > sep ∧ r^2*scaleSq < (d-sep)^2 ∧
    A < v-c ∧ d/2 < B ∧ l^2*scaleSq < (min A (d/2))^2 ∧
    b₁ < gap r₁ A (v-c) ∧ b₁ < gap r₂ (d/2) B)

def profile (p nu : ℕ) : Case :=
  let den := 1100*(p+56)
  if p ≤ 128 then ⟨p,nu,den,1.55,0.62,0.30,0.14,0⟩
  else if p ≤ 512 then ⟨p,nu,den,1.50,0.47,0.20,0.08,0⟩
  else ⟨p,nu,den,1.54,0.335,0.16,0.05,0⟩

def rows : List Case := [
  profile 8 8, profile 8 4, profile 16 4, profile 32 4,
  profile 64 4, profile 128 4, profile 256 4, profile 512 4, profile 1024 4,
  ⟨16,16,220000,1.55,0.56,0.28,0.128,24⟩,
  ⟨32,32,1400000,1.50,0.47,0.19,0.07,34⟩,
  ⟨64,64,10000000,1.54,0.335,0.12,0.022,52⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem all_profiles : rows.all check = true := by decide +kernel

theorem valid {s : Case} (hs : s ∈ rows) : s.check = true :=
  List.all_eq_true.mp all_profiles _ hs

end Case

#print axioms Case.all_profiles
#print axioms Case.valid
end FibonacciTen
