import OMAReductions.R_oeis_a235709_R1

-- Step oeis-a235709.R1.H1: hypothesis H1 of reduction oeis-a235709.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ p : ℕ, p ≤ 700 → Nat.Prime p → 7 < p → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p
-- Case split on p; non-primes are refuted by norm_num, and for each prime p a prime q < p and a square root x of 2 ^ q - 1 mod p are given.

open OMA.S_oeis_a235709 in
theorem OMA.solution : OMA.R_oeis_a235709_R1.H1 := by
  intro p h1 hp h2
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 5, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 4, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 5, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 8, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 7, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 6, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 10, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 15, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 20, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 17, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 12, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 22, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 11, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 8, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 23, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 28, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 21, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 30, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 13, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨23, by norm_num, by norm_num, by norm_num, 1, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 10, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 43, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 25, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 18, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 49, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 32, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 44, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 38, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 12, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 29, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 56, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 22, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 72, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11, by norm_num, by norm_num, by norm_num, 55, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 62, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 66, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 19, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 33, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 24, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 14, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 91, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 87, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11, by norm_num, by norm_num, by norm_num, 88, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 26, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 50, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 71, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 70, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 106, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 56, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 76, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 51, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 23, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 76, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 121, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 130, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 102, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 63, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 18, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 43, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 25, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 83, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 18, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 32, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 45, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 95, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 165, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 132, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 163, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 47, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 131, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 49, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 159, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 120, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 20, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 85, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 168, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 29, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 74, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 36, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 51, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 165, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 171, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 160, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 145, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11, by norm_num, by norm_num, by norm_num, 184, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 53, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 166, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 31, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 121, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 113, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 55, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 232, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 104, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 97, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 141, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 57, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 180, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 243, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 121, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 24, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 131, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 138, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 42, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 140, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 188, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 115, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 282, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 294, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 161, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 61, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 250, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 76, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 44, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 122, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 230, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 176, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 63, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 26, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 169, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 37, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 207, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
