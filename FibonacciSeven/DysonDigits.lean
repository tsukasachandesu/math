import Init

/-!
# Dyson 型の多重和で使う 5 進付値の比較

`dyson_refinement.md` 第 2 節の整数の計算部分。ここでの `legendre n` は
ルジャンドルの公式の右辺 ∑_{i ≥ 1} ⌊n / 5^i⌋ であり、`digits n` は
5 進表示の各桁の和である。フィボナッチ数とその階乗の付値も証明する。
パデ近似、共通分母の構成、解析的評価、極限はこのファイルの範囲外である。
-/

set_option autoImplicit false
namespace FibonacciSeven.Dyson

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

private theorem fib_step (n : Nat) : fib (n+2) = fib n + fib (n+1) := rfl

private theorem fib_add (m n : Nat) :
    fib (m+n+1) = fib m * fib n + fib (m+1) * fib (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [fib]
    | 1 => simp [fib]
    | n + 2 =>
      have h₀ := ih n (by omega)
      have h₁ := ih (n+1) (by omega)
      rw [show m+(n+2)+1 = m+n+1+2 by omega, fib_step (m+n+1), h₀,
        show m+n+1+1 = m+(n+1)+1 by omega, h₁,
        show n+2+1 = n+1+2 by omega, fib_step (n+1),
        show n+1+1 = n+2 by omega, fib_step n]
      grind

private def unitFactor (a b : Nat) : Nat :=
  a^4 + 2*a^3*b + 4*a^2*b^2 + 3*a*b^3 + b^4

private theorem unitFactor_mod (n : Nat) : unitFactor (fib n) (fib (n+1)) % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have step (a b : Nat) : unitFactor b (a+b) =
        unitFactor a b + 5*(a^3*b + 3*a^2*b^2 + 4*a*b^3 + 2*b^4) := by
      unfold unitFactor
      grind
    rw [fib_step n, step, Nat.add_mul_mod_self_left, ih]

private theorem fib_five (n : Nat) :
    fib (5 * (n+1)) = 5 * fib (n+1) * unitFactor (fib n) (fib (n+1)) := by
  have step (k : Nat) :
      fib (k+1+n+1) = fib k * fib (n+1) + fib (k+1) * (fib n + fib (n+1)) := by
    rw [show k+1+n+1 = k+(n+1)+1 by omega, fib_add k (n+1), fib_step n]
  rw [show 5 * (n+1) = (((n+1+n+1)+n+1)+n+1)+n+1 by omega]
  have prev (k : Nat) : fib (k+1+n) = fib k * fib n + fib (k+1) * fib (n+1) := by
    rw [show k+1+n = k+n+1 by omega, fib_add k n]
  simp only [step, prev]
  unfold unitFactor
  grind

private theorem nonzero_mul {a b : Nat} (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) :
    a * b % 5 ≠ 0 := by
  have h : ∀ m n : Fin 5, m.val ≠ 0 → n.val ≠ 0 → m.val * n.val % 5 ≠ 0 := by decide
  rw [Nat.mul_mod]
  exact h ⟨a % 5, Nat.mod_lt a (by decide)⟩ ⟨b % 5, Nat.mod_lt b (by decide)⟩ ha hb

private theorem fib_unit (n : Nat) (h : n % 5 ≠ 0) : fib n % 5 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 5
    · have hs : ∀ i : Fin 5, i.val % 5 ≠ 0 → fib i.val % 5 ≠ 0 := by decide
      exact hs ⟨n, hn⟩ h
    · let m := n - 5
      have hu := ih m (by omega) (by omega)
      have hstep : fib (m+5) = 3 * fib m + 5 * fib (m+1) := by
        rw [fib_step (m+3), fib_step (m+2), fib_step (m+1), fib_step m]
        omega
      rw [show n = m+5 by omega, hstep, Nat.add_mul_mod_self_left]
      exact nonzero_mul (by decide) hu

/-- P は 5^v で割り切れるが 5^(v+1) では割り切れない。 -/
def ExactFive (P v : Nat) : Prop := ∃ u, P = 5^v * u ∧ u % 5 ≠ 0

theorem ExactFive.mul {a b r s : Nat} (ha : ExactFive a r) (hb : ExactFive b s) :
    ExactFive (a*b) (r+s) := by
  obtain ⟨x, rfl, hx⟩ := ha
  obtain ⟨y, rfl, hy⟩ := hb
  refine ⟨x*y, ?_, nonzero_mul hx hy⟩
  rw [Nat.pow_add]
  ac_rfl

/-- フィボナッチ数の 5 進付値は添字の 5 進付値に等しい。 -/
theorem fib_exact {n v : Nat} (h : ExactFive n v) : ExactFive (fib n) v := by
  induction v generalizing n with
  | zero =>
    obtain ⟨u, hu, hmod⟩ := h
    simp at hu
    subst n
    exact ⟨fib u, by simp, fib_unit u hmod⟩
  | succ v ih =>
    obtain ⟨u, rfl, hmod⟩ := h
    have hp : 0 < 5^v * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 5^v * u ≠ 0)
    have hf := ih (n := k+1) ⟨u, hk.symm, hmod⟩
    obtain ⟨w, hw, hw'⟩ := hf
    have hq := unitFactor_mod k
    refine ⟨w * unitFactor (fib k) (fib (k+1)), ?_, nonzero_mul hw' (by omega)⟩
    rw [Nat.pow_succ, Nat.mul_comm (5^v) 5, Nat.mul_assoc 5 (5^v), hk, fib_five, hw]
    ac_rfl

def legendre (n : Nat) : Nat :=
  if n = 0 then 0 else n / 5 + legendre (n / 5)
termination_by n
decreasing_by omega

private theorem legendre_step (n : Nat) : legendre n = n / 5 + legendre (n / 5) := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [legendre, ite_eq_right hn]

private theorem legendre_increment (n : Nat) (hn : 0 < n) :
    ∃ v, ExactFive n v ∧ legendre (n-1) + v = legendre n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [legendre_step n, legendre_step (n-1)]
    by_cases hu : n % 5 = 0
    · obtain ⟨v, ⟨u, he, hmod⟩, hv⟩ := ih (n/5) (by omega) (by omega)
      refine ⟨v+1, ⟨u, ?_, hmod⟩, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm (5^v) 5, Nat.mul_assoc, ← he]
        omega
      · rw [show (n-1)/5 = n/5 - 1 by omega]
        omega
    · refine ⟨0, ⟨n, by simp, hu⟩, ?_⟩
      rw [show (n-1)/5 = n/5 by omega]
      omega

def fibFactorial : Nat → Nat
  | 0 => 1
  | n+1 => fibFactorial n * fib (n+1)

/-- フィボナッチ数の階乗とルジャンドルの公式。 -/
theorem fibFactorial_exact (n : Nat) : ExactFive (fibFactorial n) (legendre n) := by
  induction n with
  | zero => exact ⟨1, by rw [legendre, fibFactorial]; rfl, by decide⟩
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := legendre_increment (n+1) (by omega)
    rw [fibFactorial, ← he]
    exact ih.mul (fib_exact hv)

def digits (n : Nat) : Nat :=
  if n = 0 then 0 else n % 5 + digits (n / 5)
termination_by n
decreasing_by omega

theorem digits_step (n : Nat) : digits n = n % 5 + digits (n / 5) := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [digits, ite_eq_right hn]

theorem legendre_digits (n : Nat) : 4 * legendre n + digits n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [legendre, digits]
      decide
    · have h := ih (n / 5) (by omega)
      rw [legendre, ite_eq_right hn, digits_step n]
      omega

private theorem digits_small (n : Nat) (hn : n < 5) : digits n = n := by
  rw [digits_step n, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, show digits 0 = 0 by rw [digits]; rfl]
  simp

/-- 0 ≤ k < a⋅5^d における桁和の最大値と、それを与える唯一の整数。 -/
theorem digits_max (d a k : Nat) (ha : 1 ≤ a) (ha' : a ≤ 5) (hk : k < a * 5^d) :
    digits k ≤ 4*d + (a-1) ∧ (digits k = 4*d + (a-1) ↔ k = a * 5^d - 1) := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at *
    rw [digits_small k (by omega)]
    omega
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hk ⊢
    obtain ⟨hu, he⟩ := ih (k / 5) (by omega)
    rw [digits_step k]
    omega

def center (d : Nat) : Nat := 2 * 5^d - 1

theorem digits_center (d : Nat) : digits (center d) = 4*d + 1 := by
  have hp : 0 < 5^d := Nat.pow_pos (by decide)
  exact (digits_max d 2 (center d) (by decide) (by decide)
    (by unfold center; omega)).2.mpr rfl

/-- 上端 3⋅5^d−1 は含めない。中心より小さい添字では桁和も真に小さい。 -/
theorem digits_bound (d k : Nat) (hk : k < 3 * 5^d - 1) :
    digits k ≤ digits (center d) ∧ (k < center d → digits k < digits (center d)) := by
  rw [digits_center]
  unfold center
  have h₃ := digits_max d 3 k (by decide) (by decide) (by omega)
  refine ⟨by omega, ?_⟩
  intro h
  have h₂ := digits_max d 2 k (by decide) (by decide) (by omega)
  omega

private theorem sum_digits (d : Nat) (ks : List Nat)
    (h : ∀ k ∈ ks, k < 3 * 5^d - 1) :
    (ks.map digits).sum ≤ ks.length * digits (center d) ∧
    ((ks.map digits).sum = ks.length * digits (center d) →
      ks.length * center d ≤ ks.sum ∧
      (ks.sum = ks.length * center d → ∀ k ∈ ks, k = center d)) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨hk, hlo⟩ := digits_bound d k h.1
    obtain ⟨ht, he⟩ := ih h.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, ?_⟩
    intro hsum
    obtain ⟨hge, heq⟩ := he (by omega)
    exact ⟨by omega, fun hs => ⟨by omega, heq (by omega)⟩⟩

private theorem sum_legendre_digits (ks : List Nat) :
    4 * (ks.map legendre).sum + (ks.map digits).sum = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    have := legendre_digits k
    omega

/-- 式 (3) に必要な比較。和を固定したとき、全添字が中心に等しい場合に限り
ルジャンドルの公式による付値の和が最小となる。 -/
theorem central_minimum (d : Nat) (ks : List Nat)
    (h : ∀ k ∈ ks, k < 3 * 5^d - 1) (hs : ks.sum = ks.length * center d) :
    ks.length * legendre (center d) ≤ (ks.map legendre).sum ∧
    (ks.length * legendre (center d) = (ks.map legendre).sum ↔
      ∀ k ∈ ks, k = center d) := by
  obtain ⟨hu, he⟩ := sum_digits d ks h
  have hv := sum_legendre_digits ks
  have hc := congrArg (ks.length * ·) (legendre_digits (center d))
  rw [Nat.mul_add, Nat.mul_left_comm ks.length 4] at hc
  refine ⟨by omega, ⟨fun _ => (he (by omega)).2 hs, ?_⟩⟩
  intro hall
  clear hs h hv hc hu he
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hall
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, hall.1, ih hall.2]
    exact Nat.add_comm _ _

private theorem digits_complement (d j k : Nat) (h : j + k = center d) :
    digits j + digits k = 4*d + 1 := by
  unfold center at h
  induction d generalizing j k with
  | zero =>
    simp at h
    rw [digits_small j (by omega), digits_small k (by omega)]
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at h
    have hp : 0 < 5^d := Nat.pow_pos (by decide)
    have hsum := ih (j / 5) (k / 5) (by omega)
    rw [digits_step j, digits_step k]
    omega

private theorem digits_leading_one (d k : Nat) (h : 5^d ≤ k) (h' : k < 2 * 5^d) :
    1 ≤ digits k ∧ (digits k = 1 ↔ k = 5^d) := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.pow_zero] at *
    rw [digits_small k (by omega)]
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at h h' ⊢
    have hstep := ih (k / 5) (by omega) (by omega)
    rw [digits_step k]
    omega

/-- 中央項の係数 [z^j] A_m で j < 5^d とすると、二つの二項係数の積に
対応する付値が 0 になるのは j = 5^d−1 だけである。引き算による切り捨てを
避けるため、分子と分母の付値を別々に記述する。 -/
theorem central_coefficient (d j : Nat) (hj : j < 5^d) :
    legendre j + 2 * legendre (center d - j) ≤ legendre (2 * center d - j) ∧
    (legendre j + 2 * legendre (center d - j) = legendre (2 * center d - j) ↔
      j = 5^d - 1) := by
  have hsum := digits_complement d j (center d - j) (by unfold center; omega)
  have htop := digits_leading_one d (center d - j) (by unfold center; omega)
    (by unfold center; omega)
  have hj' := legendre_digits j
  have hk := legendre_digits (center d - j)
  have ht := legendre_digits (2 * center d - j)
  have h₄ := digits_max d 4 (2 * center d - j) (by decide) (by decide)
    (by unfold center; omega)
  unfold center at *
  by_cases heq : j = 5^d - 1
  · have h₃ := digits_max d 3 (2 * (2 * 5^d - 1) - j) (by decide) (by decide) (by omega)
    omega
  · omega

private theorem quotient_unit {A B u v q : Nat} (ha : ExactFive A u) (hb : ExactFive B v)
    (hle : u ≤ v) (h : B = A*q) : q % 5 ≠ 0 ↔ u = v := by
  obtain ⟨a, rfl, ha⟩ := ha
  obtain ⟨b, rfl, hb⟩ := hb
  rw [Nat.mul_assoc] at h
  by_cases he : u = v
  · subst v
    have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide)) h
    rw [eq, Nat.mul_mod] at hb
    exact ⟨fun _ => rfl, fun _ hq => hb (by simp [hq])⟩
  · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v by omega)
    rw [hw, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc] at h
    have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide)) h
    refine ⟨fun hq => False.elim (nonzero_mul ha hq ?_), fun hv => (he hv).elim⟩
    rw [← eq, Nat.mul_mod_right]

private theorem exact_product (ks : List Nat) :
    ExactFive (ks.map fibFactorial).prod (ks.map legendre).sum := by
  induction ks with
  | nil => exact ⟨1, rfl, by decide⟩
  | cons k ks ih => exact (fibFactorial_exact k).mul ih

/-- 式 (3) の 5 進単元判定。A には C と各 D_{k_i} の積を取る。
整数商 q の存在と A の 5 進付値は仮定として明記してある。 -/
theorem central_product_unit (d : Nat) (ks : List Nat) (A q : Nat)
    (h : ∀ k ∈ ks, k < 3 * 5^d - 1) (hs : ks.sum = ks.length * center d)
    (hA : ExactFive A (ks.length * legendre (center d)))
    (hq : (ks.map fibFactorial).prod = A*q) :
    q % 5 ≠ 0 ↔ ∀ k ∈ ks, k = center d := by
  obtain ⟨hle, heq⟩ := central_minimum d ks h hs
  exact (quotient_unit hA (exact_product ks) hle hq).trans heq

/-- 整数商 c は |[z^j] A_m| に対応する。 -/
theorem central_coefficient_unit (d j c : Nat) (hj : j < 5^d)
    (hc : fibFactorial (2 * center d - j) =
      fibFactorial j * (fibFactorial (center d - j))^2 * c) :
    c % 5 ≠ 0 ↔ j = 5^d - 1 := by
  obtain ⟨hle, heq⟩ := central_coefficient d j hj
  have h := fibFactorial_exact (center d - j)
  rw [Nat.pow_two] at hc
  rw [Nat.two_mul] at hle heq
  exact (quotient_unit ((fibFactorial_exact j).mul (h.mul h))
    (fibFactorial_exact _) hle hc).trans heq

end FibonacciSeven.Dyson

#print axioms FibonacciSeven.Dyson.digits_bound
#print axioms FibonacciSeven.Dyson.central_minimum
#print axioms FibonacciSeven.Dyson.central_coefficient
#print axioms FibonacciSeven.Dyson.fibFactorial_exact
#print axioms FibonacciSeven.Dyson.central_product_unit
#print axioms FibonacciSeven.Dyson.central_coefficient_unit
