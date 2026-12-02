import OMAReductions.R_oeis_a285797_R1

-- Step oeis-a285797.R1.H1: hypothesis H1 of reduction oeis-a285797.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, n ≤ 300 → 57 < n → ∃ a b : ℕ, IsOddDistinctPrimeProduct a ∧ IsOddDistinctPrimeProduct b ∧ n = a + b
-- For each n an explicit split n = a + b is given; squarefreeness and the number of prime factors are computed from the factorization by simp.

open OMA.S_oeis_a285797 in
theorem OMA.solution : OMA.R_oeis_a285797_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨5, 53, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 42, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 53, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 59, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 59, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 61, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 61, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨23, 42, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 61, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨30, 37, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 66, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 67, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 67, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 66, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 70, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 71, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 71, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 73, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 73, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 70, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 73, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 66, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 78, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 79, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 79, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 78, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 79, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 83, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 83, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 70, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 83, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 78, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 83, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 89, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 89, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨23, 70, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 89, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 78, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 89, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨19, 78, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨19, 79, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 97, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 97, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨23, 78, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 97, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 101, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 102, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 103, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 103, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 105, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 105, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 107, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 107, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 109, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 110, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 110, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 109, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 113, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 113, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 113, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 109, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 110, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 113, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 113, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨19, 109, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 127, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 127, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 114, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 130, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 131, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 131, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 130, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 131, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 130, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 131, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 137, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 138, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 139, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 139, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 138, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 139, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 138, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 139, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 130, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 137, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 138, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 139, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 149, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 149, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 151, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 151, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 138, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 154, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 154, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 151, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 157, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 157, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 154, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 157, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨53, 110, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 157, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 163, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 163, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 165, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 165, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 167, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 167, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 154, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 170, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 170, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 167, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 173, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 174, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 174, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 173, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 174, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 173, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 179, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 179, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 181, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 182, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 182, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 181, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 182, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 186, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 186, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 179, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 186, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 190, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 191, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 191, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 193, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 193, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 195, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 195, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 197, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 197, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 199, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 199, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 190, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 199, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨19, 186, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 199, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 190, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 197, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨19, 190, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 199, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨29, 182, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 199, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 211, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 211, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨29, 186, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 211, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨31, 186, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 211, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨29, 190, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨23, 197, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨30, 191, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 211, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨30, 193, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 222, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 223, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 223, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 222, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 223, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 227, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 227, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 229, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 230, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 231, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 231, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 233, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 233, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 230, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 233, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 222, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 238, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 239, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 239, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 241, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 241, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 238, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 241, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 230, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 246, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 246, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 239, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 246, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 241, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 251, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 251, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨17, 238, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 251, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 255, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 255, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 257, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 258, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 258, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 257, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 258, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 257, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 263, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 263, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨29, 238, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 266, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 266, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 263, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 269, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 269, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 271, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 271, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 273, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 273, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 266, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 273, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 277, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 277, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨23, 258, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 277, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 281, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 282, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 283, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 283, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 285, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 286, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 286, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 285, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 286, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 290, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 290, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨11, 283, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨2, 293, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨3, 293, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 290, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨5, 293, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨13, 286, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
  · exact ⟨7, 293, ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩,
    ⟨by rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat],
      by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide⟩, rfl⟩
