import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-!
Rational interval certificates for third.md. Entries give the next
lower endpoint. The final transition checks the first omitted term.
-/
namespace FibonacciEleven.Third

def step (g i : ℕ) : ℕ := if g = 0 ∧ i % 4 = 2 then 2 else 1

def denom (g i : ℕ) (special : Bool) : ℚ :=
  if g = 0 then
    if special ∧ (i = 25 ∨ i = 29) then 4 else 8
  else if g = 2 then 32 else 16

def test (g : ℕ) (special : Bool) (i : ℕ) (w U : ℚ) : List ℚ → Bool
  | [] => decide (w = 0)
  | l :: ls =>
    decide (0 < w ∧ 0 < l ∧ l < U ∧ i*U+w ≤ 3 ∧
      denom g i special / 132000 < 0.0506*(U^2-l^2)) &&
    test g special (i + step g i) (w - step g i*l) l ls

def certify (g i : ℕ) (ls : List ℚ) : Bool :=
  test g (decide (i = 18)) i 1.001 ((3-1.001)/i) ls

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem g0i14 : certify 0 14 [
    (138527/1000000), (134133/1000000), (12959/100000), (62441/500000),
    (119989/1000000), (9047/100000)
  ] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem g0i16 : certify 0 16 [
    (120047/1000000), (114949/1000000), (54807/500000), (52003/500000),
    (49039/500000), (91767/1000000), (84989/1000000), (76169/1000000)
  ] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem g0i17 : certify 0 17 [
    (56189/500000), (21383/200000), (101157/1000000), (95051/1000000),
    (3541/40000), (40739/500000), (73761/1000000), (4071/62500),
    (16023/1000000)
  ] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem g0i18 : certify 0 18 [
    (26381/250000), (49843/500000), (23371/250000), (2171/25000),
    (19911/250000), (7579/100000), (2697/40000), (7233/125000),
    (52433/1000000), (22521/2000000)
  ] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem g1i12 : certify 1 12 [
    (159229/1000000), (151519/1000000), (28679/200000), (67391/500000),
    (6279/50000), (1807/15625), (104779/1000000), (16517/250000)
  ] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem g2i10 : certify 2 10 [
    (187533/1000000), (17429/100000), (31991/200000), (72101/500000),
    (63251/500000), (26471/250000), (40063/500000), (5627/250000)
  ] = true := by decide +kernel

end FibonacciEleven.Third
namespace FibonacciEleven
#print axioms Third.g0i14
#print axioms Third.g0i16
#print axioms Third.g0i17
#print axioms Third.g0i18
#print axioms Third.g1i12
#print axioms Third.g2i10
end FibonacciEleven
