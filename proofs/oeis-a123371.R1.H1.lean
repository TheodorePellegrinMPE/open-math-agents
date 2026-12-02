import OMAReductions.R_oeis_a123371_R1

-- Step oeis-a123371.R1.H1: hypothesis H1 of reduction oeis-a123371.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime
-- For each n an explicit k is given; the power sum is evaluated by the kernel and primality by norm_num.

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, by norm_num, by
      rw [show (∑ i ∈ Finset.Icc 1 3, i ^ (2 * 1 - 1)) = 6 from by decide +kernel]; norm_num⟩
  · exact ⟨3, by norm_num, by
      rw [show (∑ i ∈ Finset.Icc 1 3, i ^ (2 * 2 - 1)) = 36 from by decide +kernel]; norm_num⟩
  · exact ⟨3, by norm_num, by
      rw [show (∑ i ∈ Finset.Icc 1 3, i ^ (2 * 3 - 1)) = 276 from by decide +kernel]; norm_num⟩
  · exact ⟨4, by norm_num, by
      rw [show (∑ i ∈ Finset.Icc 1 4, i ^ (2 * 4 - 1)) = 18700 from by decide +kernel]; norm_num⟩
