import Init

/-!
# 極を通る周期の局所計算

`pole_crt.md` 第 2 節。周期を 2w とし、局所整数環の元を使う。
剰余体での位数、ビネの公式による付値、ガウス付値による
係数の整除を入力とする。数体の構成、中国剰余定理、漸近評価は範囲外。
-/

set_option autoImplicit false
namespace FibonacciSeven.Pole

/-- 一周期の中で極になる添字の候補。負の添字も含む。 -/
theorem pole_index {w i j : Int} (hi : 0 ≤ i) (hi' : i < 2*w)
    (hj : i - 2*w ≤ j) (hj' : j < i)
    (hc : ∃ b : Int, 2*j+1 = w + 2*w*b) :
    2*j+1 = w ∨ 2*j+1 = 3*w ∨ 2*j+1 = -w ∨ 2*j+1 = -(3*w) := by
  obtain ⟨b, hb⟩ := hc
  have hlo : -2 ≤ b := by
    apply Decidable.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show b ≤ -3 by omega) (show 0 ≤ 2*w by omega)
    omega
  have hhi : b ≤ 1 := by
    apply Decidable.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ b by omega) (show 0 ≤ 2*w by omega)
    omega
  have : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

variable {R : Type} [Lean.Grind.CommRing R]

def UnitAt (x : R) : Prop := ∃ y : R, x*y = 1

/-- p が極大イデアルに属する局所環で使う単元の性質。 -/
def LocalAt (p : R) : Prop := ∀ x y : R, UnitAt x → UnitAt (x + p*y)

/-- 離散付値環で p が一様化元ならば、付値がちょうど h。 -/
def Exact (p : R) (h : Nat) (x : R) : Prop := ∃ u : R, x = p^h*u ∧ UnitAt u

private theorem exact_mul {p x y : R} {h : Nat} (hy : UnitAt y) :
    Exact p h (x*y) ↔ Exact p h x := by
  obtain ⟨v, hv⟩ := hy
  constructor
  · rintro ⟨u, hu, w, hw⟩
    exact ⟨u*v, by grind, w*y, by grind⟩
  · rintro ⟨u, hu, w, hw⟩
    exact ⟨u*y, by grind, w*v, by grind⟩

/-- 正負の一倍・三倍の指数に対応する四通り。 -/
theorem pole_factor {p x y : R} {h : Nat} (hp : LocalAt p)
    (h2 : UnitAt (2 : R)) (h3 : UnitAt (3 : R))
    (hx : ∃ a : R, x + 1 = p*a) (hv : Exact p h (x^2-1))
    (hy : y = x ∨ y = x^3 ∨ y*x = 1 ∨ y*x^3 = 1) :
    Exact p h (1+y) := by
  obtain ⟨a, ha⟩ := hx
  have hneg : UnitAt (-2 : R) := by
    obtain ⟨b, hb⟩ := h2
    exact ⟨-b, by grind⟩
  have hminus : UnitAt (x-1) := by
    rw [show x-1 = -2+p*a by grind]
    exact hp _ _ hneg
  have hplus : Exact p h (1+x) := by
    rw [show x^2-1 = (1+x)*(x-1) by grind] at hv
    exact (exact_mul hminus).mp hv
  have hcube : Exact p h (1+x^3) := by
    have hunit : UnitAt (x^2-x+1) := by
      rw [show x^2-x+1 = 3+p*(a*(x-2)) by grind]
      exact hp _ _ h3
    rw [show 1+x^3 = (1+x)*(x^2-x+1) by grind]
    exact (exact_mul hunit).mpr hplus
  rcases hy with rfl | rfl | hy | hy
  · exact hplus
  · exact hcube
  · apply (exact_mul (show UnitAt x from ⟨y, by grind⟩)).mp
    rw [show (1+y)*x = 1+x by grind]
    exact hplus
  · apply (exact_mul (show UnitAt (x^3) from ⟨y, by grind⟩)).mp
    rw [show (1+y)*x^3 = 1+x^3 by grind]
    exact hcube

/-- q の還元の位数が 2w であることから使う条件。Q j = q^j。 -/
def OrderAt (p : R) (Q : Int → R) (w : Int) : Prop :=
  ∀ a b : Int, (∃ z : R, Q a - Q b = p*z) → ∃ k : Int, a = b + 2*w*k

/-- p による剰余環には零因子がない。 -/
def PrimeAt (p : R) : Prop :=
  ∀ x y : R, (∃ a : R, x*y = p*a) → (∃ a : R, x = p*a) ∨ (∃ a : R, y = p*a)

private theorem half_period {p : R}
    (hprime : PrimeAt p)
    {Q : Int → R} (h0 : Q 0 = 1) {w : Int} (hw : 0 < w) (ho : OrderAt p Q w)
    {h : Nat} (hh : 0 < h) (hv : Exact p h (Q w ^ 2 - 1)) :
    ∃ a : R, Q w + 1 = p*a := by
  obtain ⟨u, hu, _⟩ := hv
  cases h with
  | zero => omega
  | succ n =>
    rw [Lean.Grind.Semiring.pow_succ] at hu
    have hd : ∃ a : R, (Q w-1)*(Q w+1) = p*a := ⟨p^n*u, by grind⟩
    rcases hprime _ _ hd with hminus | hplus
    · rw [← h0] at hminus
      obtain ⟨k, hk⟩ := ho w 0 hminus
      by_cases hk' : k ≤ 0
      · have := Int.mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2*w by omega)
        omega
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 2*w by omega)
        omega
    · exact hplus

/-- w が奇数なら、区間 [i−2w, i) の中に極が一つだけある。
a = (w−1)/2 で t q^a の二乗が 1 に還元されるため、a と a+w で足りる。 -/
theorem unique_pole {p t : R} {h : Nat}
    (hprime : PrimeAt p)
    (Q : Int → R) (h0 : Q 0 = 1) (hadd : ∀ a b, Q (a+b) = Q a * Q b)
    (ht : t^2 = -Q 1) {w i : Int} (hi : 0 ≤ i) (hi' : i < 2*w)
    (hw : w % 2 = 1) (ho : OrderAt p Q w) (hh : 0 < h)
    (hv : Exact p h (Q (2*w)-1)) :
    ∃ j : Int, i-2*w ≤ j ∧ j < i ∧ (∃ c : R, t*Q j - 1 = p*c) ∧
      ∀ k : Int, i-2*w ≤ k → k < i → (∃ d : R, t*Q k - 1 = p*d) → k = j := by
  have hsq : Q (2*w) = Q w ^ 2 := by
    rw [show 2*w = w+w by omega, hadd]
    grind
  rw [hsq] at hv
  obtain ⟨b, hb⟩ := half_period hprime h0 (by omega) ho hh hv
  let a := w / 2
  have ha : w = a+a+1 := by unfold a; omega
  have hs : Q w = -(t*Q a)^2 := by
    rw [ha, hadd, hadd]
    grind
  have hfirst : ∃ j : Int, 0 ≤ j ∧ j < 2*w ∧ ∃ c : R, t*Q j - 1 = p*c := by
    rcases hprime (t*Q a-1) (t*Q a+1) ⟨-b, by grind⟩ with hpos | hneg
    · exact ⟨a, by omega, by omega, hpos⟩
    · obtain ⟨c, hc⟩ := hneg
      refine ⟨a+w, by omega, by omega, c*Q w-b, ?_⟩
      rw [hadd]
      grind
  have hinterval : ∃ j : Int, i-2*w ≤ j ∧ j < i ∧ ∃ c : R, t*Q j - 1 = p*c := by
    obtain ⟨j, hj, hj', c, hc⟩ := hfirst
    by_cases hji : j < i
    · exact ⟨j, by omega, hji, c, hc⟩
    · refine ⟨j-2*w, by omega, by omega, c-t*Q (j-2*w)*b*(Q w-1), ?_⟩
      have hstep : Q (j-2*w) * Q (2*w) = Q j := by rw [← hadd, Int.sub_add_cancel]
      rw [← hstep, hsq] at hc
      clear hadd hs ht hstep hsq
      grind
  obtain ⟨j, hj, hj', c, hc⟩ := hinterval
  refine ⟨j, hj, hj', ⟨c, hc⟩, ?_⟩
  rintro k hk hk' ⟨d, hd⟩
  clear hfirst hadd hs ht hsq hb
  obtain ⟨m, hm⟩ := ho k j ⟨d*Q j-c*Q k, by grind⟩
  by_cases hm₁ : m ≤ -1
  · have := Int.mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ 2*w by omega)
    omega
  by_cases hm₂ : 1 ≤ m
  · have := Int.mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ 2*w by omega)
    omega
  rw [show m = 0 by omega] at hm
  omega

/-- Q j = q^j。極の分母 1−tq^j の付値を q^(2w)−1 の付値から求める。 -/
theorem pole_denominator {p t : R} {h : Nat} (hp : LocalAt p)
    (h2 : UnitAt (2 : R)) (h3 : UnitAt (3 : R))
    (hprime : PrimeAt p)
    (Q : Int → R) (h0 : Q 0 = 1) (hadd : ∀ a b, Q (a+b) = Q a * Q b)
    (ht : t^2 = -Q 1) {w i j : Int} (hi : 0 ≤ i) (hi' : i < 2*w)
    (hj : i - 2*w ≤ j) (hj' : j < i)
    (ho : OrderAt p Q w) (hh : 0 < h) (hv : Exact p h (Q (2*w)-1))
    (hz : ∃ c : R, t*Q j - 1 = p*c) :
    Exact p h (1-t*Q j) := by
  have hsq : Q (2*w) = Q w ^ 2 := by
    rw [show 2*w = w+w by omega, hadd]
    grind
  have hcu : Q (3*w) = Q w ^ 3 := by
    rw [show 3*w = 2*w+w by omega, hadd, hsq]
    grind
  rw [hsq] at hv
  have hx := half_period hprime h0 (by omega) ho hh hv
  obtain ⟨c, hc'⟩ := hz
  have h2j : Q (2*j+1) = -(t*Q j)^2 := by
    rw [show 2*j+1 = (j+j)+1 by omega, hadd, hadd]
    grind
  have hc : ∃ b : Int, 2*j+1 = w + 2*w*b := by
    obtain ⟨a, ha⟩ := hx
    exact ho _ _ ⟨-c*(1+t*Q j)-a, by grind⟩
  have hy : Q (2*j+1) = Q w ∨ Q (2*j+1) = Q w ^ 3 ∨
      Q (2*j+1)*Q w = 1 ∨ Q (2*j+1)*Q w^3 = 1 := by
    rcases pole_index hi hi' hj hj' hc with h | h | h | h
    · exact .inl (by rw [h])
    · exact .inr (.inl (by rw [h, hcu]))
    · exact .inr (.inr (.inl (by rw [← hadd, show 2*j+1+w = 0 by omega, h0])))
    · exact .inr (.inr (.inr (by rw [← hcu, ← hadd, show 2*j+1+3*w = 0 by omega, h0])))
  have hval := pole_factor hp h2 h3 hx hv hy
  have hunit : UnitAt (1+t*Q j) := by
    rw [show 1+t*Q j = 2+p*c by grind]
    exact hp _ _ h2
  apply (exact_mul hunit).mp
  have he : (1-t*Q j)*(1+t*Q j) = 1+Q (2*j+1) := by grind
  rw [he]
  exact hval

/-- 式 (3) の指数の比較。自然数の引き算は 0 で打ち切る。 -/
theorem leading_exponent (M b d k : Nat) (hd : 0 < d) :
    M - b/d - k ≤ d*(M-k) - b := by
  by_cases h : M-k ≤ b/d
  · omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show b/d + 1 ≤ M-k by omega)
  have hm := Nat.mod_lt b hd
  have hb := Nat.div_add_mod b d
  have he : d*(M-k) = d*(b/d) + d + d*a := by rw [ha, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have := Nat.le_mul_of_pos_left a hd
  omega

/-- 式 (3) から別の中心での係数の整除を得る。P = p^h、δ は二中心の差、
B j は元の中心での j 次係数、C a は通常 (k+a choose k)。
任意の重みと有限和に対して成り立つ。 -/
theorem translate_leading {M b d : Nat} (hd : 0 < d)
    {P δ : R} (hδ : ∃ u : R, δ = P*u) (B C : Nat → R)
    (hB : ∀ j, ∃ v : R, B j = P^(d*(M-j) - b)*v)
    (k : Nat) (terms : List Nat) :
    ∃ z : R, (terms.map fun a => C a * δ^a * B (k+a)).sum = P^(M - b/d - k)*z := by
  obtain ⟨u, rfl⟩ := hδ
  induction terms with
  | nil => exact ⟨0, by simp only [List.map_nil, List.sum_nil]; grind⟩
  | cons a terms ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨v, hv⟩ := hB (k+a)
    have hle : M - b/d - k ≤ a + (d*(M-(k+a)) - b) := by
      have := leading_exponent M b d (k+a) hd
      omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
    have he : P^a * P^(d*(M-(k+a)) - b) = P^(M-b/d-k) * P^s := by
      rw [← Lean.Grind.Semiring.pow_add, hs, Lean.Grind.Semiring.pow_add]
    refine ⟨C a * u^a * v * P^s + z, ?_⟩
    rw [List.map_cons, List.sum_cons, hz, hv, Lean.Grind.CommSemiring.mul_pow]
    grind

end FibonacciSeven.Pole

#print axioms FibonacciSeven.Pole.pole_index
#print axioms FibonacciSeven.Pole.pole_factor
#print axioms FibonacciSeven.Pole.unique_pole
#print axioms FibonacciSeven.Pole.pole_denominator
#print axioms FibonacciSeven.Pole.leading_exponent
#print axioms FibonacciSeven.Pole.translate_leading
