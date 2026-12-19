import Mathlib
import OAI.NumberTheory.Transcendence.MixedTate.Four
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-!
# OEIS A000705. Consecutive superior highly composite numbers

The definition and target below follow @Dugongue's statement, verbatim.
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a000705.lean

The proof allows ties in the definition of IsSHC. It uses the complex
four exponentials theorem from family 382 of this repository, as in the
corollary "Logarithms and four exponentials" in the Schanuel preprint.
We use the two constituent lemmas from the library directly, avoiding
the unrelated imports of Proofs.JointPeriods.

The proof up to and including SHC.of_four_exponentials uses only Mathlib.
-/

namespace OMA.S_oeis_a000705

/-- Superior highly composite numbers. -/
def IsSHC (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

noncomputable section

namespace SHC

open Real

private def shcScore (t : ℝ) (n : ℕ) : ℝ := (n.divisors.card : ℝ) / (n : ℝ) ^ t

private def line (t : ℝ) (k : ℕ) := log (k.divisors.card : ℝ) - t * log k

private theorem tau_pos {k : ℕ} (hk : 0 < k) : 0 < (k.divisors.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩

private theorem score_pos {k : ℕ} (hk : 0 < k) (t : ℝ) : 0 < shcScore t k :=
  div_pos (tau_pos hk) (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)

private theorem log_score {k : ℕ} (hk : 0 < k) (t : ℝ) :
    log (shcScore t k) = line t k := by
  have h : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [shcScore, log_div (tau_pos hk).ne' (Real.rpow_pos_of_pos h t).ne', log_rpow h, line]

private theorem compare {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (t : ℝ) :
    shcScore t k ≤ shcScore t l ↔ line t k ≤ line t l := by
  rw [← log_le_log_iff (score_pos hk t) (score_pos hl t), log_score hk, log_score hl]

private def Best (t : ℝ) (k : ℕ) :=
  ∀ j : ℕ, 0 < j → shcScore t j ≤ shcScore t k

/-- At the crossing of the two affine functions both endpoints maximize.
If an interior point lay above the crossing, a maximizer on the finite
interval would itself be an intervening SHC number. -/
private theorem common_best {m n : ℕ} (hm : IsSHC m) (hn : IsSHC n) (hmn : m < n)
    (gap : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ t : ℝ, 0 < t ∧ Best t m ∧ Best t n := by
  obtain ⟨hm, a, _, ha⟩ := hm
  obtain ⟨hn, b, hb, hbmax⟩ := hn
  let t := (log (n.divisors.card : ℝ) - log (m.divisors.card : ℝ)) /
    (log (n : ℝ) - log (m : ℝ))
  have hd : 0 < log (n : ℝ) - log (m : ℝ) :=
    sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast hmn))
  have hta : t ≤ a := by
    apply (div_le_iff₀ hd).mpr
    have h := (compare hn hm a).mp (ha n hn)
    unfold line at h
    linarith
  have hbt : b ≤ t := by
    apply (le_div_iff₀ hd).mpr
    have h := (compare hm hn b).mp (hbmax m hm)
    unfold line at h
    linarith
  have ht : 0 < t := hb.trans_le hbt
  have cross : line t n = line t m := by
    have h : t * (log (n : ℝ) - log (m : ℝ)) =
        log (n.divisors.card : ℝ) - log (m.divisors.card : ℝ) := div_mul_cancel₀ _ hd.ne'
    unfold line
    linarith
  have left : ∀ j : ℕ, 0 < j → j ≤ m → line t j ≤ line t m := by
    intro j hj hjm
    have h := (compare hj hm a).mp (ha j hj)
    have hl : log (j : ℝ) ≤ log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast hj) (by exact_mod_cast hjm)
    unfold line at h ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr hl)]
  have right : ∀ j : ℕ, n ≤ j → line t j ≤ line t m := by
    intro j hnj
    have h := (compare (lt_of_lt_of_le hn hnj) hn b).mp (hbmax j (lt_of_lt_of_le hn hnj))
    have hl : log (n : ℝ) ≤ log (j : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnj)
    rw [← cross]
    unfold line at h ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hbt) (sub_nonneg.mpr hl)]
  obtain ⟨k, hk, hkmax⟩ := (Finset.Icc m n).exists_max_image
    (line t) ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, hmn.le⟩⟩
  have global_max (j : ℕ) (hj : 0 < j) : line t j ≤ line t k := by
    have hmk := hkmax m (Finset.mem_Icc.mpr ⟨le_rfl, hmn.le⟩)
    rcases le_total j m with hjm | hmj
    · exact (left j hj hjm).trans hmk
    rcases le_total n j with hnj | hjn
    · exact (right j hnj).trans hmk
    exact hkmax j (Finset.mem_Icc.mpr ⟨hmj, hjn⟩)
  have hk₀ : 0 < k := lt_of_lt_of_le hm (Finset.mem_Icc.mp hk).1
  have hkSHC : IsSHC k := ⟨hk₀, t, ht, fun j hj => (compare hj hk₀ t).mpr (global_max j hj)⟩
  have bound : line t k ≤ line t m := by
    by_contra! h
    have hmk : m < k := lt_of_not_ge fun h' => h.not_ge (left k hk₀ h')
    have hkn : k < n := lt_of_not_ge fun h' => h.not_ge (right k h')
    exact gap k hmk hkn hkSHC
  have all_le (j : ℕ) (hj : 0 < j) : line t j ≤ line t m :=
    (global_max j hj).trans bound
  exact ⟨t, ht, fun j hj => (compare hj hm t).mpr (all_le j hj),
    fun j hj => (compare hj hn t).mpr ((all_le j hj).trans_eq cross.symm)⟩

/-- The gain in divisor count from increasing a prime exponent by one. -/
private def gain (a : ℕ) : ℝ := ((a : ℝ) + 2) / ((a : ℝ) + 1)

private theorem gain_anti : StrictAnti gain := by
  intro a b hab
  have h : (a : ℝ) < b := by exact_mod_cast hab
  unfold gain
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

private theorem score_mul {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (t : ℝ) :
    shcScore t (p * k) * (p : ℝ) ^ t = shcScore t k * gain (k.factorization p) := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have hu₀ : u ≠ 0 := right_ne_zero_of_mul hk.ne'
  have hcop := hp.coprime_iff_not_dvd.mpr hu
  have hval : (p ^ a * u).factorization p = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu₀, Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
  have hdiv (e : ℕ) : (p ^ e * u).divisors.card = (e + 1) * u.divisors.card := by
    rw [(hcop.pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map,
      Finset.card_range]
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hk₀ : 0 < ((p ^ a * u : ℕ) : ℝ) := by exact_mod_cast hk
  have hmul : ((p * (p ^ a * u) : ℕ) : ℝ) ^ t =
      (p : ℝ) ^ t * ((p ^ a * u : ℕ) : ℝ) ^ t := by
    rw [Nat.cast_mul, Real.mul_rpow hp₀.le hk₀.le]
  unfold shcScore
  rw [hval, hmul, ← mul_assoc, ← pow_succ', hdiv, hdiv, gain]
  push_cast
  have hu' : 0 < (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu₀
  field_simp
  ring

/-- Two maximizers at the same exponent differ by at most one at each
prime. A change forces the corresponding local gain to equal p^t. -/
private theorem jump {m n p : ℕ} {t : ℝ} (hm : 0 < m) (hn : 0 < n)
    (bm : Best t m) (bn : Best t n) (hp : p.Prime)
    (h : m.factorization p < n.factorization p) :
    n.factorization p = m.factorization p + 1 ∧ (p : ℝ) ^ t = gain (m.factorization p) := by
  have lo : gain (m.factorization p) ≤ (p : ℝ) ^ t := by
    apply le_of_mul_le_mul_left _ (score_pos hm t)
    rw [← score_mul hm hp t]
    exact mul_le_mul_of_nonneg_right (bm _ (Nat.mul_pos hp.pos hm)) (by positivity)
  obtain ⟨u, rfl⟩ := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hu : 0 < u := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
  have hv : (p * u).factorization p = u.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hu.ne', Finsupp.add_apply, hp.factorization_self,
      add_comm]
  have hi : (p : ℝ) ^ t ≤ gain (u.factorization p) := by
    apply le_of_mul_le_mul_left _ (score_pos hu t)
    rw [← score_mul hu hp t]
    exact mul_le_mul_of_nonneg_right (bn u hu) (by positivity)
  have he : u.factorization p = m.factorization p := by
    apply le_antisymm _ (by omega)
    exact le_of_not_gt fun h' => (gain_anti h').not_ge (lo.trans hi)
  rw [he] at hi hv
  exact ⟨hv, le_antisymm hi lo⟩

private theorem clear_denominator {q : ℚ} (hq : 0 ≤ (q : ℝ)) :
    (q : ℝ) * q.den = (q.num.toNat : ℝ) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq)
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne', ← Int.cast_natCast, Int.toNat_of_nonneg hnum]

/-- If the exponent is rational, raising the gain to its denominator
makes it an integer. Consecutive integers are coprime, so the denominator
a + 1 of the gain must already be one. -/
private theorem rational_gain {t : ℝ} (ht : 0 < t) (hr : ¬ Irrational t)
    {p a : ℕ} (h : (p : ℝ) ^ t = gain a) : (p : ℝ) ^ t = 2 := by
  obtain ⟨q, rfl⟩ := not_not.mp hr
  have he := clear_denominator ht.le
  have hpow : gain a ^ q.den = (p : ℝ) ^ q.num.toNat := by
    rw [← h, ← Real.rpow_mul_natCast (by positivity), he, Real.rpow_natCast]
  have hnat : (a + 2) ^ q.den = p ^ q.num.toNat * (a + 1) ^ q.den := by
    rw [gain, div_pow, div_eq_iff (by positivity)] at hpow
    exact_mod_cast hpow
  have hdvd : a + 1 ∣ a + 2 := by
    apply (Nat.pow_dvd_pow_iff q.den_ne_zero).mp
    exact Dvd.intro_left _ hnat.symm
  have hone : a + 1 ∣ 1 := by
    exact (Nat.dvd_add_right (dvd_refl (a + 1))).mp hdvd
  have ha : a = 0 := by
    have := Nat.eq_one_of_dvd_one hone
    omega
  rw [h, ha]
  norm_num [gain]

/-- A rational dependence of the two logarithms would give equal
positive powers of distinct primes. -/
private theorem prime_logs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    LinearIndependent ℚ ![(log (p : ℝ) : ℂ), (log (q : ℝ) : ℂ)] := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hpl : 0 < log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hql : 0 < log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  refine linearIndependent_fin2.mpr ⟨?_, ?_⟩
  · change (log (q : ℝ) : ℂ) ≠ 0
    exact_mod_cast hql.ne'
  intro r h
  change r • (log (q : ℝ) : ℂ) = (log (p : ℝ) : ℂ) at h
  have hr : (r : ℝ) * log (q : ℝ) = log (p : ℝ) := by
    apply Complex.ofReal_injective
    simpa [Rat.smul_def] using h
  have hr₀ : 0 < (r : ℝ) := pos_of_mul_pos_left (hr.symm ▸ hpl) hql.le
  have hpow : (q : ℝ) ^ (r : ℝ) = p := by
    rw [Real.rpow_def_of_pos hq₀, mul_comm, hr, Real.exp_log hp₀]
  have heq : (q : ℝ) ^ r.num.toNat = (p : ℝ) ^ r.den := by
    rw [← Real.rpow_natCast, ← clear_denominator hr₀.le,
      Real.rpow_mul_natCast hq₀.le, hpow]
  have hnat : q ^ r.num.toNat = p ^ r.den := by exact_mod_cast heq
  have hd : p ∣ q ^ r.num.toNat := hnat.symm ▸ dvd_pow_self p r.den_ne_zero
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

/-- The precise input from the four exponentials theorem. -/
def FourExponentials : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

private theorem alg_gain (a : ℕ) : IsAlgebraic ℚ (gain a : ℂ) := by
  have h := isAlgebraic_ratCast ℚ (A := ℂ) (((a : ℚ) + 2) / ((a : ℚ) + 1))
  push_cast at h
  simpa [gain] using h

/-- Distinct primes cannot have a simultaneous change. For irrational
t the four exponentials would all be rational numbers. -/
private theorem unique_prime (four : FourExponentials) {p q a b : ℕ} {t : ℝ}
    (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (ep : (p : ℝ) ^ t = gain a) (eq : (q : ℝ) ^ t = gain b) : p = q := by
  by_cases hi : Irrational t
  · by_contra hne
    have hx := prime_logs hp hq hne
    have hy : LinearIndependent ℚ ![(t : ℂ), 1] := by
      refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
      intro r h
      change r • (1 : ℂ) = (t : ℂ) at h
      apply hi
      refine ⟨r, Complex.ofReal_injective ?_⟩
      simpa [Rat.smul_def] using h
    have halg (r a : ℕ) (hr : r.Prime) (he : (r : ℝ) ^ t = gain a) (j : Fin 2) :
        IsAlgebraic ℚ (Complex.exp ((log (r : ℝ) : ℂ) * ![(t : ℂ), 1] j)) := by
      have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr.pos
      fin_cases j
      · change IsAlgebraic ℚ (Complex.exp ((log (r : ℝ) : ℂ) * (t : ℂ)))
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr₀, he]
        exact alg_gain a
      · change IsAlgebraic ℚ (Complex.exp ((log (r : ℝ) : ℂ) * 1))
        rw [mul_one, ← Complex.ofReal_exp, Real.exp_log hr₀, Complex.ofReal_natCast]
        exact isAlgebraic_natCast _
    obtain ⟨i, j, hij⟩ := four _ _ hx hy
    fin_cases i
    · exact hij (halg p a hp ep j)
    · exact hij (halg q b hq eq j)
  · have h := (rational_gain ht hi ep).trans (rational_gain ht hi eq).symm
    exact_mod_cast (Real.rpow_left_inj (by positivity) (by positivity) ht.ne').mp h

/-- The arithmetic and optimization argument, with its transcendence
input displayed as an explicit argument. -/
theorem of_four_exponentials (four : FourExponentials) :
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m := by
  intro m n hm hn hmn gap
  obtain ⟨t, ht, bm, bn⟩ := common_best hm hn hmn gap
  have hm₀ : 0 < m := hm.1
  have hn₀ : 0 < n := hn.1
  have hex : ∃ p, m.factorization p < n.factorization p := by
    by_contra! h
    have hdvd := (Nat.factorization_le_iff_dvd hn₀.ne' hm₀.ne').mp (Finsupp.le_def.mpr h)
    exact hmn.not_ge (Nat.le_of_dvd hm₀ hdvd)
  obtain ⟨p, hdiff⟩ := hex
  have hp : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hdiff
    omega
  obtain ⟨hv, ep⟩ := jump hm₀ hn₀ bm bn hp hdiff
  refine ⟨p, hp, Nat.eq_of_factorization_eq hn₀.ne' (mul_ne_zero hp.ne_zero hm₀.ne') ?_⟩
  intro q
  rw [Nat.factorization_mul hp.ne_zero hm₀.ne', Finsupp.add_apply]
  by_cases he : q = p
  · subst q
    rw [hp.factorization_self, add_comm, hv]
  rw [hp.factorization, Finsupp.single_eq_of_ne he, zero_add]
  by_cases hq : q.Prime
  · rcases lt_trichotomy (n.factorization q) (m.factorization q) with h | h | h
    · exact (he (unique_prime four ht hq hp (jump hn₀ hm₀ bn bm hq h).2 ep)).elim
    · exact h
    · exact (he (unique_prime four ht hq hp (jump hm₀ hn₀ bm bn hq h).2 ep)).elim
  · rw [Nat.factorization_eq_zero_of_not_prime n hq, Nat.factorization_eq_zero_of_not_prime m hq]

end SHC

end

/-- Complex four exponentials, assembled as in the library's
`MixedTate.FourExponentials.assembled` and `Exponential.four_exponentials`. -/
private theorem shcFourExponentials : SHC.FourExponentials :=
  (OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assemblyStep
    OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0}).1

theorem main :
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m := by
  exact SHC.of_four_exponentials shcFourExponentials

end OMA.S_oeis_a000705
