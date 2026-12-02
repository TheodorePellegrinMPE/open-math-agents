import OMAReductions.R_oeis_a097977_R1

-- Step oeis-a097977.R1.H1: hypothesis H1 of reduction oeis-a097977.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n
-- For each n the least prime p with p + n squarefree with n prime factors is given; the factorization is computed by simp.

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨2, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨67, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨1151, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨9277, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨1616609, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
