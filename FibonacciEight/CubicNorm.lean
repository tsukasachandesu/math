import Init

/-!
# 三次の係数を極で評価したときのノルム

整数多項式 A と φ² = φ+1 を満たす 1 < φ < 2 に対し、
α = ±φ^s とその共役での評価値を ℤ[φ] の二成分で同時に扱う。
最大値原理による α 側の上界は入力である。共役側は係数絶対値和で抑える。
さらに 1 ≤ j ≤ J で s = 2j+1 の各評価が十分小さければ、零点を一つずつ
組立除法で取り除き、最高次係数から高さの下界を導く。
-/

set_option autoImplicit false
namespace FibonacciEight.CubicNorm

open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

private theorem norm_even (a b : Int) (h : a*a + a*b - b*b = 0) :
    a%2 = 0 ∧ b%2 = 0 := by
  have hmod := congrArg (fun x : Int => x % 2) h
  change (a*a+a*b-b*b)%2 = 0 at hmod
  rw [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.mul_emod a b, Int.mul_emod b b] at hmod
  have ha : a%2 = 0 ∨ a%2 = 1 := by omega
  have hb : b%2 = 0 ∨ b%2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] at hmod <;> omega

/-- ノルムが零なら両成分が零。法 2 の降下を使う。 -/
theorem norm_zero (a b : Int) (h : a*a + a*b - b*b = 0) :
    a = 0 ∧ b = 0 := by
  induction heqn : a.natAbs + b.natAbs using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases hn : n = 0
    · omega
    obtain ⟨ha, hb⟩ := norm_even a b h
    obtain ⟨c, hc⟩ : ∃ c : Int, a = 2*c := ⟨a/2, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d : Int, b = 2*d := ⟨b/2, by omega⟩
    have h' : c*c + c*d - d*d = 0 := by
      rw [hc, hd] at h
      grind
    have := ih (c.natAbs+d.natAbs) (by omega) c d h' rfl
    omega

variable {K : Type} [CommRing K]

/-- 二つの実埋め込みに対応する同一の整数対。 -/
def Pair (φ x y : K) : Prop :=
  ∃ a b : Int, x = (a:K) + (b:K)*φ ∧ y = (a:K) + (b:K)*(1-φ)

private theorem Pair.const (φ : K) (c : Int) : Pair φ (c:K) (c:K) := by
  refine ⟨c, 0, ?_⟩
  rw [Ring.intCast_zero]
  grind

private theorem Pair.add {φ x y u v : K} (hx : Pair φ x y) (hu : Pair φ u v) :
    Pair φ (x+u) (y+v) := by
  obtain ⟨a,b,rfl,rfl⟩ := hx
  obtain ⟨c,d,rfl,rfl⟩ := hu
  refine ⟨a+c, b+d, ?_⟩
  simp only [Ring.intCast_add]
  grind

private theorem Pair.mul {φ x y u v : K} (hφ : φ^2 = φ+1)
    (hx : Pair φ x y) (hu : Pair φ u v) : Pair φ (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl⟩ := hx
  obtain ⟨c,d,rfl,rfl⟩ := hu
  refine ⟨a*c+b*d, a*d+b*c+b*d, ?_⟩
  simp only [Ring.intCast_add, Ring.intCast_mul]
  grind

private theorem power_pair (φ : K) (hφ : φ^2 = φ+1) (s : Nat) :
    Pair φ (φ^s) ((1-φ)^s) := by
  induction s with
  | zero =>
    rw [Semiring.pow_zero, Semiring.pow_zero, ← Ring.intCast_one]
    exact Pair.const _ _
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    apply Pair.mul hφ ih
    refine ⟨0,1,?_⟩
    rw [Ring.intCast_zero, Ring.intCast_one]
    grind

/-- 整数係数を定数項から順に並べる。 -/
def eval (x : K) : List Int → K
  | [] => 0
  | a :: A => (a:K) + x * eval x A

private theorem eval_pair {φ x y : K} (hφ : φ^2 = φ+1) (hp : Pair φ x y)
    (A : List Int) : Pair φ (eval x A) (eval y A) := by
  induction A with
  | nil =>
    rw [eval, eval, ← Ring.intCast_zero]
    exact Pair.const _ _
  | cons a A ih =>
    exact (Pair.const φ a).add (Pair.mul hφ hp ih)

section Norm

variable [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem product_bounds {x y A B : K}
    (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) :
    -(A*B) ≤ x*y ∧ x*y ≤ A*B := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ A+x by grind) (show 0 ≤ B+y by grind)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ A-x by grind) (show 0 ≤ B-y by grind)
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ A+x by grind) (show 0 ≤ B-y by grind)
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ A-x by grind) (show 0 ≤ B+y by grind)
  grind

/-- 共役との積の絶対値が 1 未満のとき、両評価値は零である。 -/
theorem zero_of_small_pair {φ x y A B : K} (hφ : φ^2 = φ+1) (hp : Pair φ x y)
    (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) (hs : A*B < 1) :
    x = 0 ∧ y = 0 := by
  have hxy := product_bounds hx hy
  obtain ⟨a,b,ha,hb⟩ := hp
  have he : x*y = ((a*a + a*b - b*b : Int):K) := by
    simp only [Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul]
    grind
  have h₁ : -(1:K) < x*y := by grind
  have h₂ : x*y < 1 := by grind
  rw [he, ← Ring.intCast_one, ← Ring.intCast_neg] at h₁
  rw [he, ← Ring.intCast_one] at h₂
  have := OrderedRing.lt_of_intCast_lt_intCast _ _ h₁
  have := OrderedRing.lt_of_intCast_lt_intCast _ _ h₂
  obtain ⟨rfl,rfl⟩ := norm_zero a b (by omega)
  rw [Ring.intCast_zero] at ha hb
  grind

/-- 係数絶対値和。 -/
def size : List Int → Int
  | [] => 0
  | a :: A => (a.natAbs:Int) + size A

private theorem eval_bound {x : K} (hx : -1 ≤ x ∧ x ≤ 1) (A : List Int) :
    -(size A : K) ≤ eval x A ∧ eval x A ≤ (size A : K) := by
  induction A with
  | nil => rw [eval, size, Ring.intCast_zero]; grind
  | cons a A ih =>
    have := product_bounds hx ih
    have h₁ := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (a.natAbs+a) (by omega)
    have h₂ := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (a.natAbs-a) (by omega)
    rw [Ring.intCast_add] at h₁
    rw [Ring.intCast_sub] at h₂
    rw [eval, size, Ring.intCast_add]
    grind

private theorem power_bound {x : K} (hx : -1 ≤ x ∧ x ≤ 1) (s : Nat) :
    -(1:K) ≤ x^s ∧ x^s ≤ 1 := by
  induction s with
  | zero => rw [Semiring.pow_zero]; grind
  | succ s ih =>
    rw [Semiring.pow_succ]
    have := product_bounds ih hx
    grind

/-- 極 α = ε φ^s における上界 U と係数絶対値和の積が 1 未満なら、
A(α) と共役側の値はともに零。三次の係数には s = 2j+1 を使う。 -/
theorem pole_eval_zero {φ U : K} (hφ : φ^2 = φ+1) (h₁ : 1 < φ) (h₂ : φ < 2)
    (ε : Int) (hε : ε = 1 ∨ ε = -1) (s : Nat) (A : List Int)
    (h : -U ≤ eval ((ε:K)*φ^s) A ∧ eval ((ε:K)*φ^s) A ≤ U)
    (hs : U * (size A : K) < 1) :
    eval ((ε:K)*φ^s) A = 0 ∧ eval ((ε:K)*(1-φ)^s) A = 0 := by
  have hp := Pair.mul hφ (Pair.const φ ε) (power_pair φ hφ s)
  have he : -(1:K) ≤ (ε:K) ∧ (ε:K) ≤ 1 := by
    rcases hε with rfl | rfl
    · rw [Ring.intCast_one]
      grind
    · rw [Ring.intCast_neg, Ring.intCast_one]
      grind
  have hy := product_bounds he (power_bound (show -1 ≤ 1-φ ∧ 1-φ ≤ 1 by grind) s)
  rw [Semiring.one_mul] at hy
  exact zero_of_small_pair hφ (eval_pair hφ hp A) h (eval_bound hy A) hs

end Norm

/- 上位係数 a は別に持ち、残りの係数を定数項から並べる。 -/
private def poly (z a : K) : List K → K
  | [] => a
  | b :: B => b + z * poly z a B

/-- 根 r での組立除法。商の全係数に d を掛けておく。 -/
private def quotient (r d a : K) : List K → List K
  | [] => []
  | b :: B => (d * poly r a (b::B)) :: quotient r d a B

private theorem division (z r d a b : K) (B : List K) :
    d * (poly z a (b::B) - poly r a (b::B)) =
      (z-r) * poly z (d*a) (quotient r d a B) := by
  induction B generalizing b with
  | nil => simp only [poly, quotient]; grind
  | cons c B ih =>
    have he := ih c
    simp only [poly, quotient] at he ⊢
    grind

variable [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private def Fits (H x : K) : Prop := -H ≤ x ∧ x ≤ H

private theorem step_upper {D H r x : K} (hH : 0 ≤ H) (hD : 0 < D)
    (hr : D ≤ r ∨ r ≤ -D) (h : Fits (D*H) (r*x)) : x ≤ H := by
  unfold Fits at h
  by_cases hx : x ≤ H
  · exact hx
  have := OrderedRing.mul_lt_mul_of_pos_left (show H < x by grind) hD
  rcases hr with hr | hr
  · have := OrderedRing.mul_le_mul_of_nonneg_right hr (show 0 ≤ x by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right hr (show 0 ≤ x by grind)
    grind

/-- |r| ≥ d+1, |b| ≤ H, d|b+rx| ≤ H なら d|x| ≤ H。 -/
private theorem step {r d H b x : K} (hd : 0 < d) (hr : d+1 ≤ r ∨ r ≤ -(d+1))
    (hb : Fits H b) (h : Fits H (d*(b+r*x))) : Fits H (d*x) := by
  unfold Fits at hb h
  have hH : 0 ≤ H := by grind
  have hD : 0 < d+1 := by grind
  have hl := OrderedRing.mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ d by grind)
  have hu := OrderedRing.mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ d by grind)
  have h₁ := step_upper hH hD hr (show Fits ((d+1)*H) (r*(d*x)) by unfold Fits; grind)
  have h₂ := step_upper hH hD hr (show Fits ((d+1)*H) (r*(-(d*x))) by unfold Fits; grind)
  unfold Fits
  grind

private theorem quotient_bound {r d H a : K} (hd : 0 < d) (hr : d+1 ≤ r ∨ r ≤ -(d+1))
    (B : List K) (hb : ∀ b ∈ B, Fits H b) (hv : Fits H (d * poly r a B)) :
    Fits H (d*a) ∧ ∀ c ∈ quotient r d a B, Fits H c := by
  induction B with
  | nil => exact ⟨hv, by simp [quotient]⟩
  | cons b B ih =>
    have hs := step hd hr (hb b (by simp)) (show Fits H (d*(b+r*poly r a B)) from hv)
    obtain ⟨h₀, h₁⟩ := ih (fun c hc => hb c (by simp [hc])) hs
    refine ⟨h₀, ?_⟩
    simpa only [quotient, List.forall_mem_cons] using And.intro hv h₁

private theorem of_mul_zero {x y : K} (hx : x ≠ 0) (h : x*y = 0) : y = 0 := by
  by_cases hy : y = 0
  · exact hy
  have := OrderedRing.mul_pos (OrderedRing.sq_pos hx) (OrderedRing.sq_pos hy)
  rw [show x^2 * y^2 = (x*y)^2 by grind, h] at this
  grind

private def weight (d : Nat → K) : Nat → K
  | 0 => 1
  | j+1 => weight d j * d (j+1)

private theorem root_bound (r d : Nat → K)
    (hd : ∀ j, 0 < j → 0 < d j)
    (hr : ∀ j, 0 < j → d j + 1 ≤ r j ∨ r j ≤ -(d j+1))
    (hi : ∀ i j, 0 < i → i < j → r i ≠ r j)
    (J : Nat) (a H : K) (B : List K) (ha : Fits H a) (hb : ∀ c ∈ B, Fits H c)
    (hz : ∀ j, 0 < j → j ≤ J → poly (r j) a B = 0) :
    Fits H (weight d J * a) := by
  induction J generalizing a B with
  | zero => rw [weight, Semiring.one_mul]; exact ha
  | succ J ih =>
    have he := hz (J+1) (by omega) (by omega)
    cases B with
    | nil =>
      rw [poly] at he
      rw [he, Semiring.mul_zero]
      rw [he] at ha
      exact ha
    | cons b B =>
      have h₀ : Fits H (d (J+1) * poly (r (J+1)) a (b::B)) := by
        rw [he, Semiring.mul_zero]
        unfold Fits at ha ⊢
        grind
      rw [poly] at h₀
      have hs := step (hd (J+1) (by omega)) (hr (J+1) (by omega)) (hb b (by simp)) h₀
      have hB := quotient_bound (hd (J+1) (by omega)) (hr (J+1) (by omega))
        B (fun c hc => hb c (by simp [hc])) hs
      rw [weight, Semiring.mul_assoc]
      apply ih _ (quotient (r (J+1)) (d (J+1)) a B) hB.1 hB.2
      intro i hi₀ hi₁
      have hdiv := division (r i) (r (J+1)) (d (J+1)) a b B
      rw [hz i hi₀ (by omega), he, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel,
        Semiring.mul_zero] at hdiv
      have := hi i (J+1) hi₀ (by omega)
      exact of_mul_zero (show r i - r (J+1) ≠ 0 by grind) hdiv.symm

private theorem pow_lower {φ : K} (h : 1 < φ) (j : Nat) : 1 ≤ φ^j := by
  induction j with
  | zero => rw [Semiring.pow_zero]; grind
  | succ j ih =>
    rw [Semiring.pow_succ]
    have := OrderedRing.mul_lt_mul_of_pos_left h (show 0 < φ^j by grind)
    grind

private theorem pow_strict {φ : K} (h : 1 < φ) {i j : Nat} (hij : i < j) :
    φ^i < φ^j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hij)
  have h₁ := pow_lower h i
  have h₂ := pow_lower h (i+1)
  have h₃ := OrderedRing.mul_lt_mul_of_pos_left h (show 0 < φ^i by grind)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (pow_lower h k) (show 0 ≤ φ^(i+1) by grind)
  rw [Semiring.pow_add φ (i+1) k, Semiring.pow_succ]
  rw [Semiring.pow_succ] at h₄
  grind

private theorem pow_gap {φ : K} (hφ : φ^2 = φ+1) (h : 1 < φ)
    {j : Nat} (hj : 0 < j) : φ^(2*j)+1 ≤ φ^(2*j+1) := by
  have := pow_lower h (2*j-1)
  rw [show 2*j+1 = 2*j-1+2 by omega, Semiring.pow_add φ (2*j-1) 2, hφ]
  have he : φ^(2*j) = φ^(2*j-1)*φ := by
    rw [← Semiring.pow_succ, show 2*j-1+1 = 2*j by omega]
  grind

omit [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem weight_eq (φ : K) (J : Nat) :
    weight (fun j => φ^(2*j)) J = φ^(J*(J+1)) := by
  induction J with
  | zero => simp [weight, Semiring.pow_zero]
  | succ J ih =>
    rw [weight, ih, ← Semiring.pow_add]
    congr 1
    grind

private theorem signed_bound {φ H : K} (hφ : φ^2 = φ+1) (h : 1 < φ)
    (ε : Nat → Int) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (J : Nat) (a : K) (B : List K) (ha : Fits H a) (hb : ∀ c ∈ B, Fits H c)
    (hz : ∀ j, 0 < j → j ≤ J → poly ((ε j:K)*φ^(2*j+1)) a B = 0) :
    Fits H (φ^(J*(J+1)) * a) := by
  rw [← weight_eq]
  apply root_bound (fun j => (ε j:K)*φ^(2*j+1)) _ _ _ _ J a H B ha hb hz
  · intro j _
    have := pow_lower h (2*j)
    grind
  · intro j hj
    have := pow_gap hφ h hj
    rcases hε j with he | he
    · rw [he, Ring.intCast_one]
      grind
    · rw [he, Ring.intCast_neg, Ring.intCast_one]
      grind
  · intro i j _ hij
    have := pow_strict h (show 2*i+1 < 2*j+1 by omega)
    have := pow_lower h (2*i+1)
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp only [hi,hj,Ring.intCast_neg,Ring.intCast_one] <;> grind

omit [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eval_eq_poly (z : K) (a : Int) (A : List Int) :
    eval z (A ++ [a]) = poly z (a:K) (A.map fun c : Int => (c:K)) := by
  induction A with
  | nil => simp only [List.nil_append, List.map_nil, poly, eval]; grind
  | cons c A ih =>
    rw [List.cons_append, eval, ih, List.map_cons, poly]

/-- 係数の絶対値が H 以下で最高次係数 a ≠ 0 の整数多項式を考える。
1 ≤ j ≤ J で符号付きの φ^(2j+1) が全て根なら H ≥ φ^(J(J+1))。
マハラー測度の代わりに組立除法を繰り返し、商の係数を直接抑える。 -/
theorem height_of_roots {φ H : K} (hφ : φ^2 = φ+1) (h : 1 < φ)
    (ε : Nat → Int) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (J : Nat) (a : Int) (A : List Int) (ha : a ≠ 0)
    (hb : ∀ c ∈ A ++ [a], -H ≤ (c:K) ∧ (c:K) ≤ H)
    (hz : ∀ j, 0 < j → j ≤ J → eval ((ε j:K)*φ^(2*j+1)) (A ++ [a]) = 0) :
    φ^(J*(J+1)) ≤ H := by
  have hA : ∀ b ∈ A.map (fun c : Int => (c:K)), Fits H b := by
    intro b hmem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hmem
    exact hb c (by simp [hc])
  simp only [eval_eq_poly] at hz
  have hbnd := signed_bound hφ h ε hε J (a:K) _ (hb a (by simp)) hA hz
  unfold Fits at hbnd
  have hpos : 0 ≤ φ^(J*(J+1)) := by
    have := pow_lower h (J*(J+1))
    grind
  by_cases h₀ : 1 ≤ a
  · have h₁ := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (a-1) (by omega)
    rw [Ring.intCast_sub, Ring.intCast_one] at h₁
    have := OrderedRing.mul_nonneg hpos h₁
    grind
  · have h₁ := OrderedRing.nonpos_intCast_of_nonpos (R:=K) (a+1) (by omega)
    rw [Ring.intCast_add, Ring.intCast_one] at h₁
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hpos h₁
    grind

/-- 極での小ささから直接高さの下界を得る。U j は各評価の上界。 -/
theorem height_of_small_values {φ H : K} (hφ : φ^2 = φ+1) (h₁ : 1 < φ) (h₂ : φ < 2)
    (ε : Nat → Int) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (J : Nat) (a : Int) (A : List Int) (ha : a ≠ 0)
    (hb : ∀ c ∈ A ++ [a], -H ≤ (c:K) ∧ (c:K) ≤ H) (U : Nat → K)
    (hs : ∀ j, 0 < j → j ≤ J →
      -U j ≤ eval ((ε j:K)*φ^(2*j+1)) (A ++ [a]) ∧
      eval ((ε j:K)*φ^(2*j+1)) (A ++ [a]) ≤ U j)
    (hu : ∀ j, 0 < j → j ≤ J → U j * (size (A ++ [a]) : K) < 1) :
    φ^(J*(J+1)) ≤ H := by
  apply height_of_roots hφ h₁ ε hε J a A ha hb
  intro j hj hj'
  exact (pole_eval_zero hφ h₁ h₂ _ (hε j) _ _ (hs j hj hj') (hu j hj hj')).1

end FibonacciEight.CubicNorm

#print axioms FibonacciEight.CubicNorm.norm_zero
#print axioms FibonacciEight.CubicNorm.zero_of_small_pair
#print axioms FibonacciEight.CubicNorm.pole_eval_zero
#print axioms FibonacciEight.CubicNorm.height_of_roots
#print axioms FibonacciEight.CubicNorm.height_of_small_values
