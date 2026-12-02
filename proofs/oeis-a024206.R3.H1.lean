import OMAReductions.R_oeis_a024206_R3

-- Step oeis-a024206.R3.H1: hypothesis H1 of reduction oeis-a024206.R3
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≤ 17 → a n + 1 = primorial p → (n + 1).Prime
-- The reduction file already proves this case check as `finite_check`.

theorem OMA.solution : OMA.R_oeis_a024206_R3.H1 := OMA.R_oeis_a024206_R3.finite_check
