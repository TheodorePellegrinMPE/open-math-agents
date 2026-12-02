import OMAReductions.R_oeis_a236573_R1

-- Step oeis-a236573.R1.H1: hypothesis H1 of reduction oeis-a236573.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, n ≤ 100 → 712 < n → ∃ k m : ℕ, Counted n k m
-- The hypotheses n ≤ 100 and 712 < n are contradictory.

theorem OMA.solution : OMA.R_oeis_a236573_R1.H1 := fun _ h1 h2 => absurd h1 (by omega)
