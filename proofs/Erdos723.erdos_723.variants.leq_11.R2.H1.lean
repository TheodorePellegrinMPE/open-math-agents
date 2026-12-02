import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 11 → IsPrimePow n ∨ n = 6 ∨ n = 10
-- Case split: 6 and 10 are listed; every other n is a prime power p ^ k given explicitly.

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Or.inl ⟨2, 1, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩
  · exact Or.inl ⟨3, 1, (by norm_num : Nat.Prime 3).prime, by norm_num, by norm_num⟩
  · exact Or.inl ⟨2, 2, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩
  · exact Or.inl ⟨5, 1, (by norm_num : Nat.Prime 5).prime, by norm_num, by norm_num⟩
  · simp
  · exact Or.inl ⟨7, 1, (by norm_num : Nat.Prime 7).prime, by norm_num, by norm_num⟩
  · exact Or.inl ⟨2, 3, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩
  · exact Or.inl ⟨3, 2, (by norm_num : Nat.Prime 3).prime, by norm_num, by norm_num⟩
  · simp
  · exact Or.inl ⟨11, 1, (by norm_num : Nat.Prime 11).prime, by norm_num, by norm_num⟩
