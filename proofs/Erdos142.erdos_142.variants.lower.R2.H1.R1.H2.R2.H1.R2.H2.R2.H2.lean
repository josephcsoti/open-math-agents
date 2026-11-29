import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2
-- Credit: @josephcsoti
-- One colour and no exceptional pairs: B is the part of A inside the best translate of a
-- three-AP-free set of maximal size in range (N + 1), whose size is bounded below by Behrend.

namespace OMA.Step142

open Finset

lemma exp_bound (N : ℕ) (hN : 0 < N) :
    Real.exp (24 * √(Real.log ((N + 1 : ℕ) : ℝ))) ≤ 2 * Real.exp 144 * N := by
  have hM : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hL0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg hM
  have h1 : 24 * √(Real.log ((N + 1 : ℕ) : ℝ)) ≤ Real.log ((N + 1 : ℕ) : ℝ) + 144 := by
    nlinarith [sq_nonneg (√(Real.log ((N + 1 : ℕ) : ℝ)) - 12), Real.sq_sqrt hL0]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc Real.exp (24 * √(Real.log ((N + 1 : ℕ) : ℝ)))
      ≤ Real.exp (Real.log ((N + 1 : ℕ) : ℝ) + 144) := Real.exp_le_exp.mpr h1
    _ = ((N + 1 : ℕ) : ℝ) * Real.exp 144 := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ 2 * Real.exp 144 * N := by
        push_cast
        nlinarith [Real.exp_pos 144]

lemma shift_exists (M : ℕ) (A S : Finset ℕ) (hA : ∀ y ∈ A, y < M) (hS : ∀ s ∈ S, s < M) :
    ∃ x, A.card * S.card ≤ 2 * M * (A.filter (fun y => ∃ s ∈ S, y + x = s + M)).card := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hinj : (A ×ˢ S).card ≤
      ((A ×ˢ range (2 * M)).filter (fun p => ∃ s ∈ S, p.1 + p.2 = s + M)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2 + M - p.1))
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      have h1 := hA _ hp'.1
      have h2 := hS _ hp'.2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hp'.1, Finset.mem_range.mpr ?_⟩, p.2, hp'.2, ?_⟩)
      · show p.2 + M - p.1 < 2 * M
        omega
      · show p.1 + (p.2 + M - p.1) = p.2 + M
        omega
    · intro p hp q hq hpq
      have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      have h1 := hA _ hp'.1
      have h2 := hA _ hq'.1
      have hpq' : (p.1, p.2 + M - p.1) = (q.1, q.2 + M - q.1) := hpq
      have e1 : p.1 = q.1 := (Prod.mk.inj hpq').1
      have e2 : p.2 + M - p.1 = q.2 + M - q.1 := (Prod.mk.inj hpq').2
      exact Prod.ext e1 (by omega)
  have hfib : ((A ×ˢ range (2 * M)).filter (fun p => ∃ s ∈ S, p.1 + p.2 = s + M)).card =
      ∑ x ∈ range (2 * M), (((A ×ˢ range (2 * M)).filter
        (fun p => ∃ s ∈ S, p.1 + p.2 = s + M)).filter (fun p => p.2 = x)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hle : ∀ x ∈ range (2 * M), (((A ×ˢ range (2 * M)).filter
        (fun p => ∃ s ∈ S, p.1 + p.2 = s + M)).filter (fun p => p.2 = x)).card ≤
      (A.filter (fun y => ∃ s ∈ S, y + x = s + M)).card := by
    intro x _
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hp1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp2 := Finset.mem_filter.mp hp1.1
      have hx : p.2 = x := hp1.2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp2.1).1, ?_⟩)
      rw [← hx]
      exact hp2.2
    · intro p hp q hq hpq
      have hp1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have hx : p.2 = x := hp1.2
      have hy : q.2 = x := hq1.2
      exact Prod.ext hpq (hx.trans hy.symm)
  have hsum : A.card * S.card ≤
      ∑ x ∈ range (2 * M), (A.filter (fun y => ∃ s ∈ S, y + x = s + M)).card := by
    calc A.card * S.card = (A ×ˢ S).card := (Finset.card_product A S).symm
      _ ≤ _ := hinj
      _ = _ := hfib
      _ ≤ _ := Finset.sum_le_sum hle
  have hpos : 1 ≤ A.card * S.card := by
    have := h 0
    omega
  have hbound : ∑ x ∈ range (2 * M),
      2 * M * (A.filter (fun y => ∃ s ∈ S, y + x = s + M)).card ≤
      ∑ _x ∈ range (2 * M), (A.card * S.card - 1) := by
    apply Finset.sum_le_sum
    intro x _
    have := h x
    omega
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hbound
  have h3 : 2 * M * (A.card * S.card) ≤ 2 * M * (A.card * S.card - 1) :=
    (Nat.mul_le_mul_left _ hsum).trans hbound
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hc : A.card = 0 := by
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have := hA y hy
      omega
    rw [hc, Nat.zero_mul] at hpos
    omega
  · have h4 : A.card * S.card ≤ A.card * S.card - 1 :=
      Nat.le_of_mul_le_mul_left h3 (by omega)
    omega

end OMA.Step142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2 := by
  refine ⟨⌈8 * Real.exp 48⌉₊, ?_⟩
  intro N A hN hA _ _ _ hNA _ hsum
  obtain ⟨S, hSsub, hScard, hSfree⟩ := rothNumberNat_spec (N + 1)
  obtain ⟨x, hx⟩ := OMA.Step142.shift_exists (N + 1) A S
    (fun y hy => by have := Finset.mem_Icc.mp (hA hy); omega)
    (fun s hs => Finset.mem_range.mp (hSsub hs))
  have hbeh := @Behrend.roth_lower_bound (N + 1)
  rw [← hScard] at hbeh
  have hexp := OMA.Step142.exp_bound N hN
  -- the sumset lies in [1, 2N]
  have himg : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤ 2 * N := by
    have hsub : (A ×ˢ A).image (fun p => p.1 + p.2) ⊆ Finset.Icc 1 (2 * N) := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      have hp' := Finset.mem_product.mp hp
      have h1 := Finset.mem_Icc.mp (hA hp'.1)
      have h2 := Finset.mem_Icc.mp (hA hp'.2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := Finset.card_le_card hsub
    simpa using this
  have ha3 : A.card ^ 3 < (2 * N) ^ 2 :=
    hsum.trans_le (Nat.pow_le_pow_left himg 2)
  have hapos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0] at hNA
      omega
    · exact h0
  set B := A.filter (fun y => ∃ s ∈ S, y + x = s + (N + 1)) with hB
  -- real-number bookkeeping
  have ha3R : (A.card : ℝ) ^ 3 ≤ 4 * (N : ℝ) ^ 2 := by
    have : ((A.card ^ 3 : ℕ) : ℝ) ≤ (((2 * N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast ha3.le
    push_cast at this
    nlinarith
  have hxR : (A.card : ℝ) * S.card ≤ 2 * ((N : ℝ) + 1) * B.card := by
    have : ((A.card * S.card : ℕ) : ℝ) ≤ ((2 * (N + 1) * B.card : ℕ) : ℝ) := by exact_mod_cast hx
    push_cast at this
    linarith
  have hbehR : ((N : ℝ) + 1) * Real.exp (-4 * √(Real.log ((N + 1 : ℕ) : ℝ))) ≤ S.card := by
    have := hbeh
    push_cast at this ⊢
    linarith
  set r := √(Real.log ((N + 1 : ℕ) : ℝ)) with hr
  have hw : 0 < Real.exp (-4 * r) := Real.exp_pos _
  have hE : 0 < Real.exp (8 * r) := Real.exp_pos _
  have hwE : Real.exp (-4 * r) * Real.exp (-4 * r) * Real.exp (8 * r) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have : -4 * r + -4 * r + 8 * r = 0 := by ring
    rw [this, Real.exp_zero]
  have hE3 : Real.exp (8 * r) ^ 3 = Real.exp (24 * r) := by
    have : Real.exp (8 * r) ^ 3 = Real.exp (8 * r) * Real.exp (8 * r) * Real.exp (8 * r) := by ring
    rw [this, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have haR : (0 : ℝ) < A.card := by exact_mod_cast hapos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hbR0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  -- a * w ≤ 2 * b
  have haw : (A.card : ℝ) * Real.exp (-4 * r) ≤ 2 * B.card := by
    have h1 : (A.card : ℝ) * (((N : ℝ) + 1) * Real.exp (-4 * r)) ≤ 2 * ((N : ℝ) + 1) * B.card :=
      (mul_le_mul_of_nonneg_left hbehR haR.le).trans hxR
    have h2 : ((N : ℝ) + 1) * ((A.card : ℝ) * Real.exp (-4 * r)) ≤ ((N : ℝ) + 1) * (2 * B.card) := by
      linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hbpos : (0 : ℝ) < B.card := by
    have : 0 < (A.card : ℝ) * Real.exp (-4 * r) := mul_pos haR hw
    linarith
  -- 4 * a * E ≤ K * N
  have hK : 8 * Real.exp 48 ≤ (⌈8 * Real.exp 48⌉₊ : ℝ) := Nat.le_ceil _
  have h48 : (8 * Real.exp 48) ^ 3 = 512 * Real.exp 144 := by
    have : (8 * Real.exp 48) ^ 3 = 512 * (Real.exp 48 * Real.exp 48 * Real.exp 48) := by ring
    rw [this, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hcube : (4 * (A.card : ℝ) * Real.exp (8 * r)) ^ 3 ≤ (8 * Real.exp 48 * N) ^ 3 := by
    have e1 : (4 * (A.card : ℝ) * Real.exp (8 * r)) ^ 3 =
        64 * (A.card : ℝ) ^ 3 * Real.exp (24 * r) := by
      rw [← hE3]
      ring
    have e2 : (8 * Real.exp 48 * (N : ℝ)) ^ 3 = 512 * Real.exp 144 * (N : ℝ) ^ 3 := by
      rw [← h48]
      ring
    rw [e1, e2]
    have hE24 : 0 < Real.exp (24 * r) := Real.exp_pos _
    have s1 : 64 * (A.card : ℝ) ^ 3 * Real.exp (24 * r) ≤
        64 * (4 * (N : ℝ) ^ 2) * Real.exp (24 * r) := by
      apply mul_le_mul_of_nonneg_right _ hE24.le
      linarith
    have s2 : 64 * (4 * (N : ℝ) ^ 2) * Real.exp (24 * r) ≤
        64 * (4 * (N : ℝ) ^ 2) * (2 * Real.exp 144 * N) := by
      apply mul_le_mul_of_nonneg_left hexp
      positivity
    calc 64 * (A.card : ℝ) ^ 3 * Real.exp (24 * r)
        ≤ 64 * (4 * (N : ℝ) ^ 2) * (2 * Real.exp 144 * N) := s1.trans s2
      _ = 512 * Real.exp 144 * (N : ℝ) ^ 3 := by ring
  have h4aE : 4 * (A.card : ℝ) * Real.exp (8 * r) ≤ (⌈8 * Real.exp 48⌉₊ : ℝ) * N := by
    have hb : (0 : ℝ) ≤ 8 * Real.exp 48 * N := by positivity
    have : 4 * (A.card : ℝ) * Real.exp (8 * r) ≤ 8 * Real.exp 48 * N := by
      by_contra hcon
      rw [not_le] at hcon
      have := pow_lt_pow_left₀ hcon hb (by norm_num : (3 : ℕ) ≠ 0)
      linarith
    exact this.trans (mul_le_mul_of_nonneg_right hK hNR.le)
  -- a ^ 2 ≤ 4 * b ^ 2 * E
  have ha2 : (A.card : ℝ) ^ 2 ≤ 4 * (B.card : ℝ) ^ 2 * Real.exp (8 * r) := by
    have hsq : ((A.card : ℝ) * Real.exp (-4 * r)) ^ 2 ≤ (2 * (B.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_pos haR hw).le haw 2
    have h1 : ((A.card : ℝ) * Real.exp (-4 * r)) ^ 2 * Real.exp (8 * r) ≤
        (2 * (B.card : ℝ)) ^ 2 * Real.exp (8 * r) :=
      mul_le_mul_of_nonneg_right hsq hE.le
    have h2 : ((A.card : ℝ) * Real.exp (-4 * r)) ^ 2 * Real.exp (8 * r) = (A.card : ℝ) ^ 2 := by
      calc ((A.card : ℝ) * Real.exp (-4 * r)) ^ 2 * Real.exp (8 * r)
          = (A.card : ℝ) ^ 2 * (Real.exp (-4 * r) * Real.exp (-4 * r) * Real.exp (8 * r)) := by ring
        _ = (A.card : ℝ) ^ 2 := by rw [hwE, mul_one]
    rw [h2] at h1
    linarith
  have hfinal : (A.card : ℝ) ^ 3 * B.card ≤ (⌈8 * Real.exp 48⌉₊ : ℝ) * N * (B.card : ℝ) ^ 3 := by
    have hb3 : (0 : ℝ) ≤ (B.card : ℝ) ^ 3 := by positivity
    calc (A.card : ℝ) ^ 3 * B.card = (A.card : ℝ) * (A.card : ℝ) ^ 2 * B.card := by ring
      _ ≤ (A.card : ℝ) * (4 * (B.card : ℝ) ^ 2 * Real.exp (8 * r)) * B.card := by
          apply mul_le_mul_of_nonneg_right _ hbR0
          exact mul_le_mul_of_nonneg_left ha2 haR.le
      _ = (4 * (A.card : ℝ) * Real.exp (8 * r)) * (B.card : ℝ) ^ 3 := by ring
      _ ≤ (⌈8 * Real.exp 48⌉₊ : ℝ) * N * (B.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h4aE hb3
  refine ⟨B, Finset.filter_subset _ _, ?_, 1, fun _ => 0, ∅, ?_, ?_⟩
  · apply Finset.card_pos.mp
    exact_mod_cast hbpos
  · intro a t ht ha hat ha2t _ _
    exfalso
    obtain ⟨s1, hs1, e1⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨s2, hs2, e2⟩ := (Finset.mem_filter.mp hat).2
    obtain ⟨s3, hs3, e3⟩ := (Finset.mem_filter.mp ha2t).2
    have := hSfree (Finset.mem_coe.mpr hs1) (Finset.mem_coe.mpr hs2) (Finset.mem_coe.mpr hs3)
      (by omega)
    omega
  · have : ((A.card ^ 3 * B.card : ℕ) : ℝ) ≤
        ((⌈8 * Real.exp 48⌉₊ * N * B.card ^ 3 : ℕ) : ℝ) := by
      push_cast
      exact hfinal
    have hnat : A.card ^ 3 * B.card ≤ ⌈8 * Real.exp 48⌉₊ * N * B.card ^ 3 := by
      exact_mod_cast this
    simpa using hnat
