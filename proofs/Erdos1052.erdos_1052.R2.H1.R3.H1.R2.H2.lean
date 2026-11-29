import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R2
-- Credit: @josephcsoti

namespace OMA.P_R2_H1_R3_H1_R2_H2

/-- Telescoping bound for the product of `1 + 1/k^2` over the odd `k = 3, 5, ..., 2N+1`. -/
lemma tele (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + (((2 * j + 3 : ℕ) : ℚ) ^ 2)⁻¹) ≤ 4 / 3 * ((4 * N + 3) / (4 * N + 4)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have h1 : (0 : ℚ) ≤ 1 + (((2 * N + 3 : ℕ) : ℚ) ^ 2)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_right ih h1).trans ?_
    push_cast
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    rw [show (1 : ℚ) + ((2 * (N : ℚ) + 3) ^ 2)⁻¹ = ((2 * (N : ℚ) + 3) ^ 2 + 1) / (2 * (N : ℚ) + 3) ^ 2 by
      field_simp]
    rw [mul_assoc, div_mul_div_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hN hN, mul_nonneg (mul_nonneg hN hN) hN]

/-- The product of `1 + 1/q^2` over any finite set of odd numbers at least three is at most `4/3`. -/
lemma odd_prod_le (R : Finset ℕ) (hR : ∀ q ∈ R, q % 2 = 1 ∧ 3 ≤ q) :
    ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) ≤ 4 / 3 := by
  have hsub : R ⊆ (Finset.range (R.sup id + 1)).image (fun j => 2 * j + 3) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hR q hq
    have hle : q ≤ R.sup id := Finset.le_sup (f := id) hq
    refine Finset.mem_image.mpr ⟨(q - 3) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have h2 : ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) ≤
      ∏ q ∈ (Finset.range (R.sup id + 1)).image (fun j : ℕ => 2 * j + 3), (1 + (((q : ℕ) : ℚ) ^ 2)⁻¹) := by
    calc ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)
        = ∏ q ∈ (Finset.range (R.sup id + 1)).image (fun j : ℕ => 2 * j + 3),
            (if q ∈ R then (1 + (((q : ℕ) : ℚ) ^ 2)⁻¹) else 1) := by
          rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
      _ ≤ _ := by
          refine Finset.prod_le_prod (fun i _ => by split_ifs <;> positivity) (fun i _ => ?_)
          have : (0 : ℚ) ≤ ((i : ℚ) ^ 2)⁻¹ := by positivity
          split_ifs <;> linarith
  rw [Finset.prod_image (by intro a _ b _ h; simpa using h)] at h2
  refine h2.trans ((tele _).trans ?_)
  have hpos : (0 : ℚ) < 4 * ((R.sup id + 1 : ℕ) : ℚ) + 4 := by positivity
  have : (4 * ((R.sup id + 1 : ℕ) : ℚ) + 3) / (4 * ((R.sup id + 1 : ℕ) : ℚ) + 4) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  linarith

end OMA.P_R2_H1_R3_H1_R2_H2

open OMA.P_R2_H1_R3_H1_R2_H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2.H2 := by
  intro n _ S R hS hid
  have hSmem : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1⟩
  have hRmem : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
    intro q hq
    have h := Finset.mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors h.1
    have hpos : 0 < n.factorization q :=
      hp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h.1).2.2 (Nat.dvd_of_mem_primeFactors h.1)
    have := h.2.2
    exact ⟨hp, h.2.1, by omega⟩
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → p % 2 = 1 ∧ 3 ≤ p := by
    intro p hp h2
    have := hp.eq_two_or_odd
    have := hp.two_le
    omega
  -- the bound on the repeated part
  have hRle : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    refine le_trans (Finset.prod_le_prod ?_ ?_) (odd_prod_le R fun q hq => hodd q (hRmem q hq).1 (hRmem q hq).2.1)
    · intro q _; positivity
    · intro q hq
      obtain ⟨hp, h2, he⟩ := hRmem q hq
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hp.one_lt.le
      have : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 he)
      linarith
  -- the 2-adic count
  have ha : 3 ≤ n.factorization 2 := by
    set a := n.factorization 2 with ha_def
    have hnat : (2 ^ a + 1) * (∏ q ∈ R, (q ^ n.factorization q + 1)) * (∏ p ∈ S, (p + 1)) =
        2 ^ (a + 1) * ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p) := by
      have hR0 : (∏ q ∈ R, ((q : ℚ) ^ n.factorization q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hRmem q hq).1.ne_zero)
      have hS0 : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => Nat.cast_ne_zero.mpr (hSmem p hp).1.ne_zero
      have e1 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ q ∈ R, ((q : ℚ) ^ n.factorization q)) =
          ∏ q ∈ R, ((q : ℚ) ^ n.factorization q + 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        have : ((q : ℚ) ^ n.factorization q) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (hRmem q hq).1.ne_zero)
        field_simp
      have e2 : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) * (∏ p ∈ S, (p : ℚ)) = ∏ p ∈ S, ((p : ℚ) + 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hSmem p hp).1.ne_zero
        field_simp
      have e3 : ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) * 2 ^ a = 2 ^ a + 1 := by
        have : ((2 : ℚ) ^ a) ≠ 0 := by positivity
        field_simp
      have hq : (((2 ^ a + 1) * (∏ q ∈ R, (q ^ n.factorization q + 1)) * (∏ p ∈ S, (p + 1)) : ℕ) : ℚ) =
          ((2 ^ (a + 1) * ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p) : ℕ) : ℚ) := by
        push_cast
        rw [← e1, ← e2, ← e3]
        have this : ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) * (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
            (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) * (2 ^ a * ((∏ q ∈ R, ((q : ℚ) ^ n.factorization q)) * ∏ p ∈ S, (p : ℚ))) =
            2 * (2 ^ a * ((∏ q ∈ R, ((q : ℚ) ^ n.factorization q)) * ∏ p ∈ S, (p : ℚ))) := by rw [hid]
        rw [pow_succ]
        linear_combination this
      exact_mod_cast hq
    have h16 : 2 ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have := hodd p (hSmem p hp).1 (hSmem p hp).2
      omega
    have hdvd : 2 ^ 4 ∣ 2 ^ (a + 1) * ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p) := by
      rw [← hnat]
      exact Dvd.dvd.mul_left ((pow_dvd_pow 2 hS).trans h16) _
    have hcop : Nat.Coprime (2 ^ 4) ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p) := by
      refine Nat.Coprime.pow_left 4 (Nat.Coprime.mul_right ?_ ?_)
      · refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right _ ?_
        exact (Nat.coprime_primes Nat.prime_two (hRmem q hq).1).mpr (Ne.symm (hRmem q hq).2.1)
      · refine Nat.Coprime.prod_right fun p hp => ?_
        exact (Nat.coprime_primes Nat.prime_two (hSmem p hp).1).mpr (Ne.symm (hSmem p hp).2)
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hdvd)
    omega
  refine ⟨ha, hRle, ?_⟩
  -- the simple part
  have hx : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    have h8 : (8 : ℚ) ≤ 2 ^ n.factorization 2 := by
      calc (8 : ℚ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
    have : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ (8 : ℚ)⁻¹ := inv_anti₀ (by norm_num) h8
    linarith
  have hx0 : (0 : ℚ) ≤ 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hy0 : (0 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.prod_nonneg fun q _ => by positivity
  have hz0 : (0 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := Finset.prod_nonneg fun p _ => by positivity
  have hxy : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤
      9 / 8 * (4 / 3) := mul_le_mul hx hRle hy0 (by norm_num)
  have := mul_le_mul_of_nonneg_right hxy hz0
  rw [hid] at this
  linarith
