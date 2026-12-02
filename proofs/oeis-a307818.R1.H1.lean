import OMAReductions.R_oeis_a307818_R1

-- Step oeis-a307818.R1.H1: hypothesis H1 of reduction oeis-a307818.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ k : ℕ, 31637 < k → k ≤ 60000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2
-- For each k the least prime p with 2 k - p prime is given (always below 400); `OMA.W` checks it by norm_num. Blocks of 100, grouped by 20.

/-- A witness `p` (with `q = 2 k - p`), checked by norm_num. -/
theorem OMA.W {k : ℕ} (p : ℕ)
    (h : Nat.Prime p ∧ Nat.Prime (2 * k - p) ∧ p ≤ 2 * k ∧ p ^ 2 < 2 * k - 2 := by norm_num) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := ⟨p, 2 * k - p, h.1, h.2.1, by omega, h.2.2.2⟩

open OMA in
theorem OMA.b0 : ∀ k : ℕ, 31638 ≤ k → k ≤ 31700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b1 : ∀ k : ℕ, 31701 ≤ k → k ≤ 31800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 43
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 67; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b2 : ∀ k : ℕ, 31801 ≤ k → k ≤ 31900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 73; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b3 : ∀ k : ℕ, 31901 ≤ k → k ≤ 32000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 31; exact W 37; exact W 29; exact W 31; exact W 43
  exact W 41; exact W 37; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 71
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 101; exact W 17; exact W 19; exact W 41; exact W 23; exact W 61; exact W 47
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 97; exact W 3

open OMA in
theorem OMA.b4 : ∀ k : ℕ, 32001 ≤ k → k ≤ 32100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 53
  exact W 23; exact W 67; exact W 41; exact W 29; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b5 : ∀ k : ℕ, 32101 ≤ k → k ≤ 32200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 43; exact W 29
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 41
  exact W 29; exact W 31; exact W 47; exact W 41; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 97
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 53; exact W 23; exact W 31; exact W 41
  exact W 29; exact W 31; exact W 47; exact W 41; exact W 37; exact W 53; exact W 41; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19

open OMA in
theorem OMA.b6 : ∀ k : ℕ, 32201 ≤ k → k ≤ 32300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 43; exact W 23; exact W 29; exact W 31; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 67
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 79; exact W 29
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 83; exact W 23; exact W 139; exact W 41; exact W 29; exact W 31
  exact W 47; exact W 59; exact W 37; exact W 53; exact W 41; exact W 3; exact W 5; exact W 7
  exact W 73; exact W 11; exact W 13; exact W 79; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b7 : ∀ k : ℕ, 32301 ≤ k → k ≤ 32400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 47
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 47; exact W 29; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 97; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 79; exact W 83
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b8 : ∀ k : ℕ, 32401 ≤ k → k ≤ 32500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 139
  exact W 17; exact W 19; exact W 211; exact W 23; exact W 31; exact W 61; exact W 29; exact W 31
  exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23
  exact W 43; exact W 59; exact W 29; exact W 3

open OMA in
theorem OMA.b9 : ∀ k : ℕ, 32501 ≤ k → k ≤ 32600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 71; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 67; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17

open OMA in
theorem OMA.b10 : ∀ k : ℕ, 32601 ≤ k → k ≤ 32700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 59; exact W 37; exact W 3; exact W 5; exact W 7; exact W 101
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 89; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 61; exact W 23; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b11 : ∀ k : ℕ, 32701 ≤ k → k ≤ 32800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 37; exact W 29; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 89
  exact W 17; exact W 19; exact W 71; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b12 : ∀ k : ℕ, 32801 ≤ k → k ≤ 32900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37; exact W 29; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11

open OMA in
theorem OMA.b13 : ∀ k : ℕ, 32901 ≤ k → k ≤ 33000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 79; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 79; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b14 : ∀ k : ℕ, 33001 ≤ k → k ≤ 33100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 11; exact W 13; exact W 79; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 37; exact W 37; exact W 29; exact W 31; exact W 43; exact W 47; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 109; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 79; exact W 17
  exact W 19; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 31; exact W 29; exact W 29; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 229; exact W 23
  exact W 53; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31

open OMA in
theorem OMA.b15 : ∀ k : ℕ, 33101 ≤ k → k ≤ 33200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 37
  exact W 109; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11
  exact W 13; exact W 67; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 79
  exact W 11; exact W 13; exact W 151; exact W 17; exact W 19; exact W 151; exact W 23; exact W 43
  exact W 97; exact W 29; exact W 31; exact W 103; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 157; exact W 89
  exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 37; exact W 17

open OMA in
theorem OMA.b16 : ∀ k : ℕ, 33201 ≤ k → k ≤ 33300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 97; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 59; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b17 : ∀ k : ℕ, 33301 ≤ k → k ≤ 33400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 67; exact W 17; exact W 19; exact W 31; exact W 23; exact W 61; exact W 37
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 139; exact W 11; exact W 13
  exact W 97; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 71; exact W 23; exact W 37; exact W 41; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b18 : ∀ k : ℕ, 33401 ≤ k → k ≤ 33500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 67; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11
  exact W 13; exact W 73; exact W 17; exact W 19; exact W 79; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23
  exact W 31; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 67; exact W 23

open OMA in
theorem OMA.b19 : ∀ k : ℕ, 33501 ≤ k → k ≤ 33600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 83; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 43; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 79
  exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 73; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b20 : ∀ k : ℕ, 33601 ≤ k → k ≤ 33700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 67
  exact W 23; exact W 43; exact W 61; exact W 29; exact W 31; exact W 67; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 103; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31

open OMA in
theorem OMA.b21 : ∀ k : ℕ, 33701 ≤ k → k ≤ 33800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b22 : ∀ k : ℕ, 33801 ≤ k → k ≤ 33900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 67; exact W 17
  exact W 19; exact W 73; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 19; exact W 41; exact W 23; exact W 97; exact W 47; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 163; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 73; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11

open OMA in
theorem OMA.b23 : ∀ k : ℕ, 33901 ≤ k → k ≤ 34000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 73; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 73; exact W 17; exact W 19; exact W 31; exact W 23; exact W 43; exact W 37
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b24 : ∀ k : ℕ, 34001 ≤ k → k ≤ 34100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 47; exact W 23
  exact W 31; exact W 41; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 59; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 71; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 89; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 101
  exact W 11; exact W 13; exact W 107; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 67; exact W 29; exact W 29; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 103; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 83; exact W 37; exact W 29

open OMA in
theorem OMA.b25 : ∀ k : ℕ, 34101 ≤ k → k ≤ 34200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 43; exact W 59; exact W 37; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 67; exact W 29; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 83
  exact W 17; exact W 19; exact W 71; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 107; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 47; exact W 11

open OMA in
theorem OMA.b26 : ∀ k : ℕ, 34201 ≤ k → k ≤ 34300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 53; exact W 37; exact W 29; exact W 31; exact W 43
  exact W 83; exact W 37; exact W 67; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 43; exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3

open OMA in
theorem OMA.b27 : ∀ k : ℕ, 34301 ≤ k → k ≤ 34400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 89
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 79; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 73; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 53; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b28 : ∀ k : ℕ, 34401 ≤ k → k ≤ 34500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 79; exact W 29
  exact W 29; exact W 31; exact W 41; exact W 37; exact W 37; exact W 41; exact W 41; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 41; exact W 43; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b29 : ∀ k : ℕ, 34501 ≤ k → k ≤ 34600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 103; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 37; exact W 29; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19; exact W 83; exact W 23
  exact W 31; exact W 71; exact W 29; exact W 31; exact W 113; exact W 41; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 89; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 37; exact W 41; exact W 29
  exact W 3; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b30 : ∀ k : ℕ, 34601 ≤ k → k ≤ 34700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 67; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 97
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 37; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37
  exact W 41; exact W 37; exact W 43; exact W 41; exact W 43; exact W 61; exact W 47; exact W 53
  exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 79; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 103; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b31 : ∀ k : ℕ, 34701 ≤ k → k ≤ 34800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 181; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29
  exact W 31; exact W 41; exact W 37; exact W 37; exact W 41; exact W 41; exact W 3; exact W 5
  exact W 7; exact W 67; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19
  exact W 79; exact W 23; exact W 43; exact W 103; exact W 29; exact W 31; exact W 97; exact W 53
  exact W 37; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b32 : ∀ k : ℕ, 34801 ≤ k → k ≤ 34900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 103; exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 151; exact W 23
  exact W 61; exact W 127; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 139
  exact W 11; exact W 13; exact W 139; exact W 17; exact W 19; exact W 151; exact W 23; exact W 109
  exact W 151; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 163; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 193; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19
  exact W 53; exact W 23; exact W 37; exact W 59; exact W 29; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 37

open OMA in
theorem OMA.b33 : ∀ k : ℕ, 34901 ≤ k → k ≤ 35000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 37; exact W 43; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 67; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 79; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 103; exact W 23; exact W 43; exact W 109; exact W 29; exact W 31; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b34 : ∀ k : ℕ, 35001 ≤ k → k ≤ 35100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17

open OMA in
theorem OMA.b35 : ∀ k : ℕ, 35101 ≤ k → k ≤ 35200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 19; exact W 59; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 59; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b36 : ∀ k : ℕ, 35201 ≤ k → k ≤ 35300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 37; exact W 41; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 41
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 83; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 11

open OMA in
theorem OMA.b37 : ∀ k : ℕ, 35301 ≤ k → k ≤ 35400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 83; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 137
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b38 : ∀ k : ℕ, 35401 ≤ k → k ≤ 35500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 11; exact W 13; exact W 79; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 89; exact W 37; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 79
  exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 67; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b39 : ∀ k : ℕ, 35501 ≤ k → k ≤ 35600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 103; exact W 47; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 163
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 29

open OMA in
theorem OMA.b40 : ∀ k : ℕ, 35601 ≤ k → k ≤ 35700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 59; exact W 23
  exact W 43; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19
  exact W 53; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b41 : ∀ k : ℕ, 35701 ≤ k → k ≤ 35800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 41; exact W 23; exact W 109
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 31; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b42 : ∀ k : ℕ, 35801 ≤ k → k ≤ 35900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 67; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 83
  exact W 37; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 79
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 83
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11

open OMA in
theorem OMA.b43 : ∀ k : ℕ, 35901 ≤ k → k ≤ 36000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b44 : ∀ k : ℕ, 36001 ≤ k → k ≤ 36100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 31; exact W 47; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 59
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 103; exact W 23; exact W 29; exact W 31

open OMA in
theorem OMA.b45 : ∀ k : ℕ, 36101 ≤ k → k ≤ 36200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 31; exact W 37; exact W 41; exact W 37; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 47; exact W 23; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 109; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17

open OMA in
theorem OMA.b46 : ∀ k : ℕ, 36201 ≤ k → k ≤ 36300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 37; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37
  exact W 131; exact W 37; exact W 43; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 73; exact W 37; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31
  exact W 37; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11
  exact W 13; exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 47; exact W 23

open OMA in
theorem OMA.b47 : ∀ k : ℕ, 36301 ≤ k → k ≤ 36400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 53; exact W 29; exact W 31; exact W 59; exact W 53; exact W 37; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 67
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 41
  exact W 23; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23; exact W 29
  exact W 31; exact W 29; exact W 31; exact W 3

open OMA in
theorem OMA.b48 : ∀ k : ℕ, 36401 ≤ k → k ≤ 36500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 113
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 31
  exact W 53; exact W 29; exact W 31; exact W 59; exact W 41; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 71; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 61; exact W 3

open OMA in
theorem OMA.b49 : ∀ k : ℕ, 36501 ≤ k → k ≤ 36600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 37; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 73
  exact W 23; exact W 37; exact W 79; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 103; exact W 41; exact W 29; exact W 31; exact W 41; exact W 43
  exact W 37; exact W 47; exact W 41; exact W 3; exact W 5; exact W 7; exact W 127; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11

open OMA in
theorem OMA.b50 : ∀ k : ℕ, 36601 ≤ k → k ≤ 36700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 73; exact W 83
  exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47; exact W 41; exact W 43
  exact W 53; exact W 47; exact W 97; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 71; exact W 11; exact W 13; exact W 131; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 103; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b51 : ∀ k : ℕ, 36701 ≤ k → k ≤ 36800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 43; exact W 53; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13
  exact W 137; exact W 17; exact W 19; exact W 71; exact W 23; exact W 31; exact W 89; exact W 29
  exact W 31; exact W 83; exact W 41; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 3

open OMA in
theorem OMA.b52 : ∀ k : ℕ, 36801 ≤ k → k ≤ 36900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 37; exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 67; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 41; exact W 17

open OMA in
theorem OMA.b53 : ∀ k : ℕ, 36901 ≤ k → k ≤ 37000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 47; exact W 23; exact W 37; exact W 53; exact W 29; exact W 31; exact W 59
  exact W 47; exact W 37; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23; exact W 29
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 73; exact W 37; exact W 29; exact W 31; exact W 43; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 23; exact W 37; exact W 61

open OMA in
theorem OMA.b54 : ∀ k : ℕ, 37001 ≤ k → k ≤ 37100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 73; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 79; exact W 29
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3

open OMA in
theorem OMA.b55 : ∀ k : ℕ, 37101 ≤ k → k ≤ 37200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 43; exact W 23; exact W 37; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47
  exact W 23; exact W 31; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 61; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17

open OMA in
theorem OMA.b56 : ∀ k : ℕ, 37201 ≤ k → k ≤ 37300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 11; exact W 13; exact W 127; exact W 17; exact W 19; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3

open OMA in
theorem OMA.b57 : ∀ k : ℕ, 37301 ≤ k → k ≤ 37400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 47; exact W 23; exact W 37
  exact W 41; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11
  exact W 13; exact W 59; exact W 17; exact W 19; exact W 101; exact W 23; exact W 67; exact W 71
  exact W 29; exact W 31; exact W 89; exact W 79; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 97; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 3

open OMA in
theorem OMA.b58 : ∀ k : ℕ, 37401 ≤ k → k ≤ 37500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 47; exact W 23; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 47; exact W 23; exact W 43; exact W 53; exact W 29; exact W 31; exact W 59
  exact W 53; exact W 37; exact W 101; exact W 41

open OMA in
theorem OMA.b59 : ∀ k : ℕ, 37501 ≤ k → k ≤ 37600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 71; exact W 47; exact W 67; exact W 107; exact W 53; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 103; exact W 23
  exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 47; exact W 37; exact W 43
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 67; exact W 23; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 89; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 47; exact W 23; exact W 97; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11
  exact W 13; exact W 107; exact W 17; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b60 : ∀ k : ℕ, 37601 ≤ k → k ≤ 37700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 137; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 73; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b61 : ∀ k : ℕ, 37701 ≤ k → k ≤ 37800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 37; exact W 23; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11
  exact W 13; exact W 61; exact W 17; exact W 19; exact W 67; exact W 23; exact W 31; exact W 61
  exact W 29; exact W 31; exact W 67; exact W 41; exact W 37; exact W 73; exact W 41; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13; exact W 103; exact W 17
  exact W 19; exact W 97; exact W 23; exact W 67; exact W 3; exact W 5; exact W 7; exact W 109
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 41; exact W 17

open OMA in
theorem OMA.b62 : ∀ k : ℕ, 37801 ≤ k → k ≤ 37900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 47; exact W 23; exact W 31; exact W 53; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 97; exact W 11; exact W 13; exact W 97; exact W 17; exact W 19; exact W 61
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 127; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 43; exact W 23; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b63 : ∀ k : ℕ, 37901 ≤ k → k ≤ 38000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 47; exact W 17; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 71; exact W 23; exact W 127; exact W 41; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 107
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b64 : ∀ k : ℕ, 38001 ≤ k → k ≤ 38100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 61
  exact W 83; exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47; exact W 41
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 37; exact W 23; exact W 29; exact W 31; exact W 29
  exact W 31; exact W 37; exact W 41; exact W 37

open OMA in
theorem OMA.b65 : ∀ k : ℕ, 38101 ≤ k → k ≤ 38200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 41; exact W 43; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 71; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 83; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 67
  exact W 41; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 97; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 79; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b66 : ∀ k : ℕ, 38201 ≤ k → k ≤ 38300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 17; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 83
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 19; exact W 3

open OMA in
theorem OMA.b67 : ∀ k : ℕ, 38301 ≤ k → k ≤ 38400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 103; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 67; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 53; exact W 17; exact W 3; exact W 5; exact W 7; exact W 139; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19

open OMA in
theorem OMA.b68 : ∀ k : ℕ, 38401 ≤ k → k ≤ 38500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 59
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 41; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 97
  exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 67; exact W 23; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 127; exact W 11
  exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 151; exact W 29; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 37

open OMA in
theorem OMA.b69 : ∀ k : ℕ, 38501 ≤ k → k ≤ 38600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 139; exact W 11; exact W 13
  exact W 181; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17
  exact W 19; exact W 107; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 79; exact W 47
  exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 151
  exact W 3; exact W 5; exact W 7; exact W 29

open OMA in
theorem OMA.b70 : ∀ k : ℕ, 38601 ≤ k → k ≤ 38700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 23; exact W 37; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43
  exact W 23; exact W 37; exact W 79; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17

open OMA in
theorem OMA.b71 : ∀ k : ℕ, 38701 ≤ k → k ≤ 38800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 53; exact W 23; exact W 31; exact W 41; exact W 29; exact W 31; exact W 47
  exact W 41; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 23; exact W 41; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13

open OMA in
theorem OMA.b72 : ∀ k : ℕ, 38801 ≤ k → k ≤ 38900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 83; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 59
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 37; exact W 3

open OMA in
theorem OMA.b73 : ∀ k : ℕ, 38901 ≤ k → k ≤ 39000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19
  exact W 37; exact W 23; exact W 37; exact W 43; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 67
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 127; exact W 23; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 31; exact W 59; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17

open OMA in
theorem OMA.b74 : ∀ k : ℕ, 39001 ≤ k → k ≤ 39100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 103
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 137; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b75 : ∀ k : ℕ, 39101 ≤ k → k ≤ 39200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 89; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13
  exact W 107; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23; exact W 109
  exact W 47; exact W 29; exact W 31; exact W 53

open OMA in
theorem OMA.b76 : ∀ k : ℕ, 39201 ≤ k → k ≤ 39300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 109
  exact W 17; exact W 19; exact W 139; exact W 23; exact W 59; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 89; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 29; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b77 : ∀ k : ℕ, 39301 ≤ k → k ≤ 39400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 31
  exact W 29; exact W 31; exact W 37; exact W 149; exact W 37; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 97; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23
  exact W 41; exact W 43; exact W 29; exact W 31; exact W 73; exact W 59; exact W 37; exact W 79
  exact W 41; exact W 43; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b78 : ∀ k : ℕ, 39401 ≤ k → k ≤ 39500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 97; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 23; exact W 37; exact W 67; exact W 29; exact W 31; exact W 73; exact W 47
  exact W 37; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b79 : ∀ k : ℕ, 39501 ≤ k → k ≤ 39600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 103; exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37
  exact W 29; exact W 31; exact W 43; exact W 47; exact W 37; exact W 109; exact W 41; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 163
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 47; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 109; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 59; exact W 17; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b80 : ∀ k : ℕ, 39601 ≤ k → k ≤ 39700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 67; exact W 41; exact W 29; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 97; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b81 : ∀ k : ℕ, 39701 ≤ k → k ≤ 39800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 61; exact W 23; exact W 43; exact W 67; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 97; exact W 17; exact W 19
  exact W 103; exact W 23; exact W 37; exact W 97; exact W 29; exact W 31; exact W 103; exact W 47
  exact W 37; exact W 109; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 107; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b82 : ∀ k : ℕ, 39801 ≤ k → k ≤ 39900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 13; exact W 53; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29
  exact W 31; exact W 41; exact W 37; exact W 37; exact W 41; exact W 41; exact W 43; exact W 47
  exact W 47; exact W 61; exact W 53; exact W 53; exact W 61; exact W 59; exact W 59; exact W 3
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23

open OMA in
theorem OMA.b83 : ∀ k : ℕ, 39901 ≤ k → k ≤ 40000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 103; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61
  exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 61; exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 127; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3

open OMA in
theorem OMA.b84 : ∀ k : ℕ, 40001 ≤ k → k ≤ 40100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13
  exact W 67; exact W 17; exact W 19; exact W 73; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 47; exact W 23; exact W 31; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 61; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b85 : ∀ k : ℕ, 40101 ≤ k → k ≤ 40200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 67; exact W 11; exact W 13

open OMA in
theorem OMA.b86 : ∀ k : ℕ, 40201 ≤ k → k ≤ 40300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 61; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 31; exact W 23; exact W 79
  exact W 37; exact W 29; exact W 31; exact W 43

open OMA in
theorem OMA.b87 : ∀ k : ℕ, 40301 ≤ k → k ≤ 40400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 47; exact W 23; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 59; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b88 : ∀ k : ℕ, 40401 ≤ k → k ≤ 40500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 19; exact W 53; exact W 23; exact W 79; exact W 41; exact W 29; exact W 31; exact W 47
  exact W 67; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 31; exact W 23; exact W 59; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 89; exact W 11

open OMA in
theorem OMA.b89 : ∀ k : ℕ, 40501 ≤ k → k ≤ 40600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 97; exact W 17; exact W 19; exact W 103; exact W 23; exact W 37; exact W 61; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 3

open OMA in
theorem OMA.b90 : ∀ k : ℕ, 40601 ≤ k → k ≤ 40700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 67
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 31
  exact W 43; exact W 29; exact W 31; exact W 73; exact W 41; exact W 37; exact W 79; exact W 41
  exact W 43; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 109; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 109; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 67; exact W 29

open OMA in
theorem OMA.b91 : ∀ k : ℕ, 40701 ≤ k → k ≤ 40800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 83; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13; exact W 107; exact W 17
  exact W 19; exact W 83; exact W 23; exact W 31; exact W 89; exact W 29; exact W 31; exact W 137
  exact W 41; exact W 37; exact W 101; exact W 41; exact W 43; exact W 107; exact W 47; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 31; exact W 37; exact W 29; exact W 31

open OMA in
theorem OMA.b92 : ∀ k : ℕ, 40801 ≤ k → k ≤ 40900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 41; exact W 37; exact W 61; exact W 41; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 67; exact W 23; exact W 29; exact W 31

open OMA in
theorem OMA.b93 : ∀ k : ℕ, 40901 ≤ k → k ≤ 41000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59
  exact W 17; exact W 19; exact W 89; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 31; exact W 29

open OMA in
theorem OMA.b94 : ∀ k : ℕ, 41001 ≤ k → k ≤ 41100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 23
  exact W 31; exact W 61; exact W 29; exact W 31; exact W 67; exact W 41; exact W 37; exact W 61
  exact W 41; exact W 43; exact W 67; exact W 47; exact W 71; exact W 73; exact W 53; exact W 61
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b95 : ∀ k : ℕ, 41101 ≤ k → k ≤ 41200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 59; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 61
  exact W 23; exact W 31; exact W 67; exact W 29; exact W 31; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b96 : ∀ k : ℕ, 41201 ≤ k → k ≤ 41300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 31; exact W 47; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 103; exact W 23; exact W 53; exact W 61
  exact W 29; exact W 31; exact W 61; exact W 83; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 29

open OMA in
theorem OMA.b97 : ∀ k : ℕ, 41301 ≤ k → k ≤ 41400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 59; exact W 23
  exact W 31; exact W 71; exact W 29; exact W 31; exact W 71; exact W 41; exact W 37; exact W 83
  exact W 41; exact W 43; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13
  exact W 101; exact W 17; exact W 19; exact W 101; exact W 23; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b98 : ∀ k : ℕ, 41401 ≤ k → k ≤ 41500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 79; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 103; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 59; exact W 37; exact W 29; exact W 31; exact W 43
  exact W 71; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 47; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 59; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47
  exact W 23; exact W 61; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13
  exact W 89; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 101; exact W 11
  exact W 13; exact W 83; exact W 17; exact W 3

open OMA in
theorem OMA.b99 : ∀ k : ℕ, 41501 ≤ k → k ≤ 41600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 67
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 61; exact W 47; exact W 29; exact W 31; exact W 53; exact W 71; exact W 37; exact W 59
  exact W 41; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13; exact W 103
  exact W 17; exact W 19; exact W 61; exact W 23

open OMA in
theorem OMA.b100 : ∀ k : ℕ, 41601 ≤ k → k ≤ 41700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 101; exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 37; exact W 23
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 59; exact W 23; exact W 37; exact W 71; exact W 29; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19
  exact W 37; exact W 23; exact W 41; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11

open OMA in
theorem OMA.b101 : ∀ k : ℕ, 41701 ≤ k → k ≤ 41800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 73; exact W 47; exact W 29; exact W 31
  exact W 53; exact W 61; exact W 37; exact W 59; exact W 41; exact W 3; exact W 5; exact W 7
  exact W 97; exact W 11; exact W 13; exact W 103; exact W 17; exact W 19; exact W 61; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b102 : ∀ k : ℕ, 41801 ≤ k → k ≤ 41900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 47; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 59; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 13; exact W 53; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 89; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b103 : ∀ k : ℕ, 41901 ≤ k → k ≤ 42000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 149; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 103
  exact W 23; exact W 31; exact W 97; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 67; exact W 11; exact W 13; exact W 73; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13

open OMA in
theorem OMA.b104 : ∀ k : ℕ, 42001 ≤ k → k ≤ 42100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 17; exact W 19; exact W 97; exact W 23; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 163
  exact W 17; exact W 19; exact W 127; exact W 23; exact W 31; exact W 61; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 23
  exact W 47; exact W 283; exact W 29; exact W 31; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19

open OMA in
theorem OMA.b105 : ∀ k : ℕ, 42101 ≤ k → k ≤ 42200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 23; exact W 41; exact W 43; exact W 29; exact W 31; exact W 67
  exact W 59; exact W 37; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31
  exact W 29; exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 61; exact W 29
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b106 : ∀ k : ℕ, 42201 ≤ k → k ≤ 42300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 67
  exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 67; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 61; exact W 53; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 47; exact W 11

open OMA in
theorem OMA.b107 : ∀ k : ℕ, 42301 ≤ k → k ≤ 42400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 53; exact W 17; exact W 19; exact W 59; exact W 23; exact W 151; exact W 83
  exact W 29; exact W 31; exact W 71; exact W 73; exact W 37; exact W 107; exact W 41; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 73; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 79
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 67; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b108 : ∀ k : ℕ, 42401 ≤ k → k ≤ 42500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 41; exact W 43; exact W 29; exact W 31; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 29; exact W 29; exact W 31; exact W 47; exact W 37; exact W 37; exact W 41; exact W 41
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 13; exact W 107; exact W 17; exact W 19; exact W 71; exact W 23; exact W 31
  exact W 89; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b109 : ∀ k : ℕ, 42501 ≤ k → k ≤ 42600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 59; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11
  exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 47; exact W 23; exact W 37; exact W 53; exact W 29; exact W 31; exact W 59
  exact W 47; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b110 : ∀ k : ℕ, 42601 ≤ k → k ≤ 42700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 37; exact W 43; exact W 29; exact W 31; exact W 79; exact W 47; exact W 37
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 61; exact W 29
  exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 83; exact W 17; exact W 19

open OMA in
theorem OMA.b111 : ∀ k : ℕ, 42701 ≤ k → k ≤ 42800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 23; exact W 37; exact W 47; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 59; exact W 11; exact W 13; exact W 113; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 61; exact W 23; exact W 43
  exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 67; exact W 3

open OMA in
theorem OMA.b112 : ∀ k : ℕ, 42801 ≤ k → k ≤ 42900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 97; exact W 17; exact W 19; exact W 61; exact W 23; exact W 43
  exact W 61; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b113 : ∀ k : ℕ, 42901 ≤ k → k ≤ 43000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 163; exact W 11; exact W 13; exact W 97; exact W 17; exact W 19; exact W 97; exact W 23
  exact W 37; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31; exact W 37
  exact W 29; exact W 31; exact W 43; exact W 41; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 71; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 127; exact W 29
  exact W 29; exact W 31; exact W 113; exact W 37; exact W 37; exact W 41; exact W 41; exact W 43
  exact W 47; exact W 47; exact W 73; exact W 53; exact W 53; exact W 79; exact W 59; exact W 59
  exact W 3; exact W 5; exact W 7; exact W 67

open OMA in
theorem OMA.b114 : ∀ k : ℕ, 43001 ≤ k → k ≤ 43100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 137; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 37; exact W 29; exact W 29; exact W 31; exact W 71; exact W 37
  exact W 37; exact W 41; exact W 41; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 113; exact W 23; exact W 31; exact W 41; exact W 29
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3

open OMA in
theorem OMA.b115 : ∀ k : ℕ, 43101 ≤ k → k ≤ 43200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 37; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 53; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11

open OMA in
theorem OMA.b116 : ∀ k : ℕ, 43201 ≤ k → k ≤ 43300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 73; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b117 : ∀ k : ℕ, 43301 ≤ k → k ≤ 43400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 37; exact W 47; exact W 29; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 67; exact W 29; exact W 29; exact W 31; exact W 83; exact W 37
  exact W 37; exact W 41; exact W 41; exact W 43; exact W 47; exact W 47; exact W 79; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 67
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 79; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 11; exact W 13; exact W 31; exact W 17

open OMA in
theorem OMA.b118 : ∀ k : ℕ, 43401 ≤ k → k ≤ 43500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 37; exact W 23; exact W 37; exact W 43; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19
  exact W 67; exact W 23; exact W 67; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 109; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 37; exact W 53
  exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47; exact W 41; exact W 43
  exact W 53; exact W 47; exact W 61; exact W 59; exact W 53; exact W 67; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b119 : ∀ k : ℕ, 43501 ≤ k → k ≤ 43600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 11; exact W 13; exact W 79; exact W 17; exact W 19; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 79; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 67; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 43
  exact W 29; exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b120 : ∀ k : ℕ, 43601 ≤ k → k ≤ 43700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 29; exact W 29; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 67; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 43; exact W 23; exact W 47; exact W 3; exact W 5; exact W 7; exact W 79
  exact W 11; exact W 13; exact W 61; exact W 17

open OMA in
theorem OMA.b121 : ∀ k : ℕ, 43701 ≤ k → k ≤ 43800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 41; exact W 37; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 31; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b122 : ∀ k : ℕ, 43801 ≤ k → k ≤ 43900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 83; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 41
  exact W 43; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b123 : ∀ k : ℕ, 43901 ≤ k → k ≤ 44000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 71; exact W 17; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11
  exact W 13; exact W 79; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b124 : ∀ k : ℕ, 44001 ≤ k → k ≤ 44100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11
  exact W 13; exact W 61; exact W 17; exact W 19; exact W 67; exact W 23; exact W 43; exact W 61
  exact W 29; exact W 31; exact W 67; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 103; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19
  exact W 107; exact W 23; exact W 127; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 107
  exact W 17; exact W 19; exact W 71; exact W 23; exact W 37; exact W 137; exact W 29; exact W 31
  exact W 83; exact W 47; exact W 37; exact W 89; exact W 41; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23

open OMA in
theorem OMA.b125 : ∀ k : ℕ, 44101 ≤ k → k ≤ 44200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 73; exact W 167; exact W 29; exact W 31; exact W 41; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 103
  exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 109; exact W 29; exact W 29; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11
  exact W 13; exact W 79; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 37; exact W 29; exact W 29; exact W 31; exact W 71; exact W 37; exact W 37
  exact W 41; exact W 41; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13
  exact W 67; exact W 17; exact W 19; exact W 3

open OMA in
theorem OMA.b126 : ∀ k : ℕ, 44201 ≤ k → k ≤ 44300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 83; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 79; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 139; exact W 17; exact W 19; exact W 97; exact W 23; exact W 59; exact W 61; exact W 29
  exact W 31; exact W 67; exact W 59; exact W 37; exact W 73; exact W 41; exact W 43; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b127 : ∀ k : ℕ, 44301 ≤ k → k ≤ 44400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 43; exact W 29; exact W 29; exact W 31; exact W 53; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 43; exact W 41; exact W 29; exact W 31
  exact W 47; exact W 53; exact W 37; exact W 53; exact W 41; exact W 3; exact W 5; exact W 7
  exact W 67; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 59; exact W 11; exact W 13; exact W 179; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b128 : ∀ k : ℕ, 44401 ≤ k → k ≤ 44500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 101; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 11; exact W 13; exact W 79; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23
  exact W 43; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b129 : ∀ k : ℕ, 44501 ≤ k → k ≤ 44600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 73; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 73; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23
  exact W 41; exact W 43; exact W 29; exact W 31; exact W 67; exact W 101; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 11

open OMA in
theorem OMA.b130 : ∀ k : ℕ, 44601 ≤ k → k ≤ 44700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 67; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 67; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 109; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 101; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 47; exact W 23; exact W 37; exact W 53; exact W 29; exact W 31
  exact W 59; exact W 47; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b131 : ∀ k : ℕ, 44701 ≤ k → k ≤ 44800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 41
  exact W 29; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b132 : ∀ k : ℕ, 44801 ≤ k → k ≤ 44900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 43; exact W 47; exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47
  exact W 41; exact W 43; exact W 53; exact W 47; exact W 67; exact W 59; exact W 53; exact W 73
  exact W 89; exact W 59; exact W 61; exact W 71; exact W 73; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3

open OMA in
theorem OMA.b133 : ∀ k : ℕ, 44901 ≤ k → k ≤ 45000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 59; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 67; exact W 23; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11

open OMA in
theorem OMA.b134 : ∀ k : ℕ, 45001 ≤ k → k ≤ 45100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 103; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b135 : ∀ k : ℕ, 45101 ≤ k → k ≤ 45200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 73; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47
  exact W 17; exact W 19; exact W 53; exact W 23; exact W 67; exact W 59; exact W 29; exact W 31
  exact W 83; exact W 59; exact W 37; exact W 71; exact W 41; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 3

open OMA in
theorem OMA.b136 : ∀ k : ℕ, 45201 ≤ k → k ≤ 45300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29
  exact W 31; exact W 29; exact W 31; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 61
  exact W 29; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 43; exact W 41; exact W 29
  exact W 31; exact W 47; exact W 53; exact W 37; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 13; exact W 71; exact W 17

open OMA in
theorem OMA.b137 : ∀ k : ℕ, 45301 ≤ k → k ≤ 45400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19
  exact W 53; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11
  exact W 13; exact W 61; exact W 17; exact W 19; exact W 61; exact W 23; exact W 43; exact W 67
  exact W 29; exact W 31; exact W 73; exact W 53; exact W 37; exact W 79; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b138 : ∀ k : ℕ, 45401 ≤ k → k ≤ 45500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 53; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 23; exact W 41; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 109; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 41; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 67; exact W 3

open OMA in
theorem OMA.b139 : ∀ k : ℕ, 45501 ≤ k → k ≤ 45600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 37; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 83; exact W 23; exact W 61; exact W 41; exact W 29; exact W 31
  exact W 47; exact W 59; exact W 37; exact W 53; exact W 41; exact W 43; exact W 59; exact W 47
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b140 : ∀ k : ℕ, 45601 ≤ k → k ≤ 45700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 23; exact W 31; exact W 43; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 31
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 89; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 47; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 47; exact W 61; exact W 29
  exact W 31; exact W 61; exact W 83; exact W 37; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b141 : ∀ k : ℕ, 45701 ≤ k → k ≤ 45800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 103; exact W 23; exact W 37; exact W 109; exact W 29; exact W 31; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17

open OMA in
theorem OMA.b142 : ∀ k : ℕ, 45801 ≤ k → k ≤ 45900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 43
  exact W 41; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 43
  exact W 83; exact W 29; exact W 31; exact W 41; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19

open OMA in
theorem OMA.b143 : ∀ k : ℕ, 45901 ≤ k → k ≤ 46000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23
  exact W 31; exact W 59; exact W 29; exact W 31; exact W 83; exact W 41; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 107; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 89; exact W 11; exact W 13; exact W 113; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 37; exact W 29; exact W 29; exact W 3

open OMA in
theorem OMA.b144 : ∀ k : ℕ, 46001 ≤ k → k ≤ 46100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 61; exact W 23
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 73; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 97; exact W 17; exact W 19; exact W 31; exact W 23; exact W 43; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 31; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b145 : ∀ k : ℕ, 46101 ≤ k → k ≤ 46200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 43; exact W 53
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 89; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13

open OMA in
theorem OMA.b146 : ∀ k : ℕ, 46201 ≤ k → k ≤ 46300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17
  exact W 19; exact W 53; exact W 23; exact W 37; exact W 59; exact W 29; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61
  exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 53; exact W 37
  exact W 43; exact W 41; exact W 43; exact W 73; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b147 : ∀ k : ℕ, 46301 ≤ k → k ≤ 46400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 113; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23
  exact W 37; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b148 : ∀ k : ℕ, 46401 ≤ k → k ≤ 46500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 43; exact W 29; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b149 : ∀ k : ℕ, 46501 ≤ k → k ≤ 46600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 67; exact W 41; exact W 29; exact W 31
  exact W 41; exact W 43; exact W 37; exact W 47; exact W 41; exact W 43; exact W 53; exact W 47
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 67; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 97; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b150 : ∀ k : ℕ, 46601 ≤ k → k ≤ 46700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 83; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 37; exact W 47; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 67; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 43; exact W 41; exact W 29; exact W 31; exact W 41; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 11; exact W 13; exact W 61; exact W 17

open OMA in
theorem OMA.b151 : ∀ k : ℕ, 46701 ≤ k → k ≤ 46800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 67; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 79
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 109; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 199; exact W 47; exact W 29; exact W 31; exact W 41; exact W 43; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 47; exact W 23; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19

open OMA in
theorem OMA.b152 : ∀ k : ℕ, 46801 ≤ k → k ≤ 46900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 61; exact W 83
  exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47; exact W 41; exact W 43
  exact W 53; exact W 47; exact W 3; exact W 5; exact W 7; exact W 139; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 127
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19; exact W 41
  exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 151; exact W 3; exact W 5
  exact W 7; exact W 113; exact W 11; exact W 13

open OMA in
theorem OMA.b153 : ∀ k : ℕ, 46901 ≤ k → k ≤ 47000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 73; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 41; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13
  exact W 79; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 59; exact W 17; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3

open OMA in
theorem OMA.b154 : ∀ k : ℕ, 47001 ≤ k → k ≤ 47100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 37; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 29; exact W 31; exact W 29; exact W 31; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23
  exact W 41; exact W 43; exact W 29; exact W 31

open OMA in
theorem OMA.b155 : ∀ k : ℕ, 47101 ≤ k → k ≤ 47200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 103; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 47; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 67
  exact W 29; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 3

open OMA in
theorem OMA.b156 : ∀ k : ℕ, 47201 ≤ k → k ≤ 47300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 59; exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 47; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 89
  exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 37; exact W 3

open OMA in
theorem OMA.b157 : ∀ k : ℕ, 47301 ≤ k → k ≤ 47400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 43; exact W 89
  exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 73; exact W 29; exact W 29
  exact W 31; exact W 71; exact W 37; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 19; exact W 41; exact W 23; exact W 79; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b158 : ∀ k : ℕ, 47401 ≤ k → k ≤ 47500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 79
  exact W 23; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 29; exact W 31
  exact W 43; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b159 : ∀ k : ℕ, 47501 ≤ k → k ≤ 47600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 97
  exact W 23; exact W 31; exact W 61; exact W 29; exact W 31; exact W 61; exact W 41; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 73; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 47; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b160 : ∀ k : ℕ, 47601 ≤ k → k ≤ 47700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 73
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43
  exact W 23; exact W 37; exact W 79; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 61; exact W 11; exact W 13; exact W 67; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b161 : ∀ k : ℕ, 47701 ≤ k → k ≤ 47800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 37; exact W 23; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 61
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 47; exact W 17; exact W 3

open OMA in
theorem OMA.b162 : ∀ k : ℕ, 47801 ≤ k → k ≤ 47900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 43; exact W 61; exact W 29
  exact W 31; exact W 67; exact W 53; exact W 37; exact W 61; exact W 41; exact W 43; exact W 67
  exact W 47; exact W 67; exact W 73; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 31; exact W 23; exact W 41; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b163 : ∀ k : ℕ, 47901 ≤ k → k ≤ 48000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 31; exact W 43; exact W 29
  exact W 31; exact W 61; exact W 41; exact W 37; exact W 67; exact W 3; exact W 5; exact W 7
  exact W 47; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 83; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b164 : ∀ k : ℕ, 48001 ≤ k → k ≤ 48100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 37; exact W 23; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 179; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 67; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53
  exact W 17; exact W 19; exact W 59; exact W 23; exact W 43; exact W 71; exact W 29; exact W 31
  exact W 71; exact W 53; exact W 37; exact W 83; exact W 41; exact W 3; exact W 5; exact W 7
  exact W 67; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19

open OMA in
theorem OMA.b165 : ∀ k : ℕ, 48101 ≤ k → k ≤ 48200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 103; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23
  exact W 41; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 61; exact W 23

open OMA in
theorem OMA.b166 : ∀ k : ℕ, 48201 ≤ k → k ≤ 48300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 71; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 79
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 103; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 163; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 73; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 59; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 61; exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b167 : ∀ k : ℕ, 48301 ≤ k → k ≤ 48400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 37; exact W 41; exact W 29; exact W 31
  exact W 47; exact W 47; exact W 37; exact W 53; exact W 41; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 71; exact W 11; exact W 13; exact W 71; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 31
  exact W 59; exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3

open OMA in
theorem OMA.b168 : ∀ k : ℕ, 48401 ≤ k → k ≤ 48500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 31; exact W 37; exact W 29; exact W 31; exact W 43; exact W 41; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 109; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3

open OMA in
theorem OMA.b169 : ∀ k : ℕ, 48501 ≤ k → k ≤ 48600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23; exact W 43
  exact W 59; exact W 29; exact W 31; exact W 71; exact W 53; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 71; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13

open OMA in
theorem OMA.b170 : ∀ k : ℕ, 48601 ≤ k → k ≤ 48700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 17; exact W 19; exact W 31; exact W 23; exact W 41; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 67
  exact W 23; exact W 43; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13
  exact W 67; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 97
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 47; exact W 23; exact W 139; exact W 53; exact W 29; exact W 31; exact W 59
  exact W 59; exact W 37; exact W 83; exact W 41; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3

open OMA in
theorem OMA.b171 : ∀ k : ℕ, 48701 ≤ k → k ≤ 48800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 41; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37
  exact W 101; exact W 37; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43
  exact W 23; exact W 37; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17

open OMA in
theorem OMA.b172 : ∀ k : ℕ, 48801 ≤ k → k ≤ 48900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 43; exact W 23; exact W 29; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 73; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 41
  exact W 37; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 59; exact W 23; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13; exact W 71
  exact W 17; exact W 19; exact W 101; exact W 23; exact W 43; exact W 83; exact W 29; exact W 31
  exact W 89; exact W 53; exact W 37; exact W 191; exact W 41; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 113; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b173 : ∀ k : ℕ, 48901 ≤ k → k ≤ 49000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 149; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 43; exact W 23; exact W 29; exact W 31; exact W 29
  exact W 31; exact W 37; exact W 47; exact W 37; exact W 3; exact W 5; exact W 7; exact W 67
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 103; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13

open OMA in
theorem OMA.b174 : ∀ k : ℕ, 49001 ≤ k → k ≤ 49100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 41; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 79
  exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 59; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 67; exact W 41; exact W 29; exact W 31; exact W 47
  exact W 97; exact W 37; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13
  exact W 71; exact W 17; exact W 19; exact W 71

open OMA in
theorem OMA.b175 : ∀ k : ℕ, 49101 ≤ k → k ≤ 49200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 61; exact W 83; exact W 29; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 41
  exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11
  exact W 13; exact W 71; exact W 17; exact W 19; exact W 83; exact W 23; exact W 37; exact W 83
  exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b176 : ∀ k : ℕ, 49201 ≤ k → k ≤ 49300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 97; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 37; exact W 3

open OMA in
theorem OMA.b177 : ∀ k : ℕ, 49301 ≤ k → k ≤ 49400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 79; exact W 17; exact W 19
  exact W 127; exact W 23; exact W 59; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 73; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 127; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 31; exact W 47; exact W 29; exact W 31; exact W 41; exact W 41; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13
  exact W 83; exact W 17; exact W 19; exact W 71

open OMA in
theorem OMA.b178 : ∀ k : ℕ, 49401 ≤ k → k ≤ 49500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 61; exact W 29; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 127
  exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b179 : ∀ k : ℕ, 49501 ≤ k → k ≤ 49600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 61; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 109; exact W 11
  exact W 13; exact W 139; exact W 17; exact W 19; exact W 61; exact W 23; exact W 37; exact W 67
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 151; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19

open OMA in
theorem OMA.b180 : ∀ k : ℕ, 49601 ≤ k → k ≤ 49700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 31; exact W 23; exact W 43
  exact W 37; exact W 29; exact W 31; exact W 43; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 53; exact W 23
  exact W 37; exact W 59; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 61; exact W 23; exact W 53; exact W 67
  exact W 29; exact W 31; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b181 : ∀ k : ℕ, 49701 ≤ k → k ≤ 49800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 67
  exact W 89; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 13; exact W 53; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 149
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 53; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19

open OMA in
theorem OMA.b182 : ∀ k : ℕ, 49801 ≤ k → k ≤ 49900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 23; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 107; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 37; exact W 41
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 67; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b183 : ∀ k : ℕ, 49901 ≤ k → k ≤ 50000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 83; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 23; exact W 31; exact W 79; exact W 29; exact W 31
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 79; exact W 17; exact W 19; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b184 : ∀ k : ℕ, 50001 ≤ k → k ≤ 50100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 41; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23; exact W 37; exact W 47
  exact W 29; exact W 31; exact W 53; exact W 47; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 109; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b185 : ∀ k : ℕ, 50101 ≤ k → k ≤ 50200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11
  exact W 13; exact W 59; exact W 17; exact W 19; exact W 89; exact W 23; exact W 73; exact W 71
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 113; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b186 : ∀ k : ℕ, 50201 ≤ k → k ≤ 50300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 47; exact W 23; exact W 31; exact W 41; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 89; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 29; exact W 31; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 41

open OMA in
theorem OMA.b187 : ∀ k : ℕ, 50301 ≤ k → k ≤ 50400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 37; exact W 89
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 73; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29
  exact W 31; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 251; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 97; exact W 11; exact W 13

open OMA in
theorem OMA.b188 : ∀ k : ℕ, 50401 ≤ k → k ≤ 50500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11
  exact W 13; exact W 67; exact W 17; exact W 19; exact W 73; exact W 23; exact W 31; exact W 79
  exact W 29; exact W 31; exact W 139; exact W 41; exact W 37; exact W 151; exact W 41; exact W 43
  exact W 97; exact W 47; exact W 73; exact W 103; exact W 53; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 181; exact W 11; exact W 13; exact W 127
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 151; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 181; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 13

open OMA in
theorem OMA.b189 : ∀ k : ℕ, 50501 ≤ k → k ≤ 50600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 61
  exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 79; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 103; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 37; exact W 3

open OMA in
theorem OMA.b190 : ∀ k : ℕ, 50601 ≤ k → k ≤ 50700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 59; exact W 23; exact W 37; exact W 41
  exact W 29; exact W 31; exact W 47; exact W 47; exact W 37; exact W 53; exact W 41; exact W 43
  exact W 59; exact W 47; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 31; exact W 41; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 131; exact W 17

open OMA in
theorem OMA.b191 : ∀ k : ℕ, 50701 ≤ k → k ≤ 50800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19

open OMA in
theorem OMA.b192 : ∀ k : ℕ, 50801 ≤ k → k ≤ 50900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 3

open OMA in
theorem OMA.b193 : ∀ k : ℕ, 50901 ≤ k → k ≤ 51000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 31; exact W 23; exact W 43
  exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43
  exact W 23; exact W 37; exact W 79; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13

open OMA in
theorem OMA.b194 : ∀ k : ℕ, 51001 ≤ k → k ≤ 51100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 59; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b195 : ∀ k : ℕ, 51101 ≤ k → k ≤ 51200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 31; exact W 53; exact W 29; exact W 31; exact W 41; exact W 41; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 139
  exact W 101; exact W 29; exact W 31; exact W 3

open OMA in
theorem OMA.b196 : ∀ k : ℕ, 51201 ≤ k → k ≤ 51300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 37; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 59
  exact W 17; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 37; exact W 23; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b197 : ∀ k : ℕ, 51301 ≤ k → k ≤ 51400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 73
  exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 47; exact W 61
  exact W 29; exact W 31; exact W 61; exact W 59; exact W 37; exact W 61; exact W 41; exact W 43
  exact W 67; exact W 47; exact W 71; exact W 73; exact W 53; exact W 79; exact W 79; exact W 59
  exact W 61; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 31; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b198 : ∀ k : ℕ, 51401 ≤ k → k ≤ 51500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 71; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 31; exact W 29; exact W 31
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 31; exact W 17

open OMA in
theorem OMA.b199 : ∀ k : ℕ, 51501 ≤ k → k ≤ 51600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 103
  exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 61; exact W 23; exact W 31
  exact W 67; exact W 29; exact W 31; exact W 73; exact W 41; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 127; exact W 11; exact W 13; exact W 97
  exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 89; exact W 17; exact W 19
  exact W 71; exact W 23; exact W 43; exact W 89; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 101
  exact W 11; exact W 13; exact W 107; exact W 17

open OMA in
theorem OMA.b200 : ∀ k : ℕ, 51601 ≤ k → k ≤ 51700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 113; exact W 23; exact W 31; exact W 131; exact W 29; exact W 31; exact W 137
  exact W 41; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 173; exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 47
  exact W 29; exact W 31; exact W 53; exact W 41; exact W 37; exact W 59; exact W 41; exact W 43
  exact W 191; exact W 47; exact W 103; exact W 71; exact W 53; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 79; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 151; exact W 167; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b201 : ∀ k : ℕ, 51701 ≤ k → k ≤ 51800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 61
  exact W 29; exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 11; exact W 13; exact W 73; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 37; exact W 53; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 67; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17

open OMA in
theorem OMA.b202 : ∀ k : ℕ, 51801 ≤ k → k ≤ 51900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 67; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 227; exact W 17; exact W 19; exact W 41
  exact W 23; exact W 61; exact W 47; exact W 29; exact W 31; exact W 53; exact W 59; exact W 37
  exact W 59; exact W 41; exact W 43; exact W 149; exact W 47; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 73; exact W 11; exact W 13

open OMA in
theorem OMA.b203 : ∀ k : ℕ, 51901 ≤ k → k ≤ 52000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 31
  exact W 43; exact W 29; exact W 31; exact W 109; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b204 : ∀ k : ℕ, 52001 ≤ k → k ≤ 52100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 67
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47
  exact W 23; exact W 31; exact W 53; exact W 29; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17

open OMA in
theorem OMA.b205 : ∀ k : ℕ, 52101 ≤ k → k ≤ 52200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 31; exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 67; exact W 23; exact W 53
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 47; exact W 37
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 37; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 53; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b206 : ∀ k : ℕ, 52201 ≤ k → k ≤ 52300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 109
  exact W 17; exact W 19; exact W 127; exact W 23; exact W 43; exact W 61; exact W 29; exact W 31
  exact W 67; exact W 53; exact W 37; exact W 73; exact W 41; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 157; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 41
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 97
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b207 : ∀ k : ℕ, 52301 ≤ k → k ≤ 52400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 67; exact W 23; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5; exact W 7; exact W 97
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11

open OMA in
theorem OMA.b208 : ∀ k : ℕ, 52401 ≤ k → k ≤ 52500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 67; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 13; exact W 41; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13

open OMA in
theorem OMA.b209 : ∀ k : ℕ, 52501 ≤ k → k ≤ 52600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 59; exact W 23; exact W 31; exact W 41
  exact W 29; exact W 31; exact W 47; exact W 41; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 61; exact W 23; exact W 59
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 83; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 103; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 61; exact W 37; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 181; exact W 11; exact W 13; exact W 61; exact W 17
  exact W 19; exact W 67; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 151; exact W 11; exact W 13; exact W 151; exact W 17; exact W 19
  exact W 97; exact W 23; exact W 31; exact W 103

open OMA in
theorem OMA.b210 : ∀ k : ℕ, 52601 ≤ k → k ≤ 52700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 73; exact W 41; exact W 29; exact W 31; exact W 41; exact W 43
  exact W 37; exact W 47; exact W 41; exact W 43; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3

open OMA in
theorem OMA.b211 : ∀ k : ℕ, 52701 ≤ k → k ≤ 52800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31
  exact W 37; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 67
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13
  exact W 103; exact W 17; exact W 19; exact W 109; exact W 23; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 103; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 31; exact W 61; exact W 29
  exact W 31; exact W 67; exact W 41; exact W 37

open OMA in
theorem OMA.b212 : ∀ k : ℕ, 52801 ≤ k → k ≤ 52900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13
  exact W 71; exact W 17; exact W 19; exact W 83; exact W 23; exact W 31; exact W 83; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 31; exact W 23; exact W 43; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 13; exact W 47; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23
  exact W 43; exact W 29; exact W 29; exact W 31

open OMA in
theorem OMA.b213 : ∀ k : ℕ, 52901 ≤ k → k ≤ 53000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 37; exact W 37; exact W 41; exact W 41; exact W 43; exact W 47; exact W 47
  exact W 67; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 71; exact W 11; exact W 13; exact W 83; exact W 17; exact W 19
  exact W 83; exact W 23; exact W 37; exact W 89; exact W 29; exact W 31; exact W 101; exact W 47
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 131; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 79
  exact W 11; exact W 13; exact W 31; exact W 3

open OMA in
theorem OMA.b214 : ∀ k : ℕ, 53001 ≤ k → k ≤ 53100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 23; exact W 23; exact W 61; exact W 29; exact W 29; exact W 31
  exact W 47; exact W 37; exact W 37; exact W 41; exact W 41; exact W 43; exact W 47; exact W 47
  exact W 139; exact W 53; exact W 53; exact W 181; exact W 3; exact W 5; exact W 7; exact W 83
  exact W 11; exact W 13; exact W 71; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 31; exact W 47; exact W 29; exact W 31
  exact W 41; exact W 41; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 181; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11

open OMA in
theorem OMA.b215 : ∀ k : ℕ, 53101 ≤ k → k ≤ 53200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 71; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b216 : ∀ k : ℕ, 53201 ≤ k → k ≤ 53300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 109; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37; exact W 29
  exact W 29; exact W 31; exact W 53; exact W 37; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 71; exact W 23; exact W 73; exact W 41
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29; exact W 31; exact W 89
  exact W 37; exact W 37; exact W 41; exact W 41; exact W 43; exact W 47; exact W 47; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 59

open OMA in
theorem OMA.b217 : ∀ k : ℕ, 53301 ≤ k → k ≤ 53400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 173; exact W 17; exact W 19; exact W 71; exact W 23; exact W 73
  exact W 131; exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 67; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13

open OMA in
theorem OMA.b218 : ∀ k : ℕ, 53401 ≤ k → k ≤ 53500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 47
  exact W 67; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 31; exact W 37; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 31; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b219 : ∀ k : ℕ, 53501 ≤ k → k ≤ 53600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 53; exact W 23
  exact W 61; exact W 41; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 127
  exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 59; exact W 23
  exact W 43; exact W 41; exact W 29; exact W 31; exact W 47; exact W 53; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 11; exact W 13; exact W 61; exact W 3

open OMA in
theorem OMA.b220 : ∀ k : ℕ, 53601 ≤ k → k ≤ 53700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 31; exact W 23; exact W 31; exact W 37; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 79; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 103; exact W 17; exact W 19
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 41
  exact W 17; exact W 19; exact W 41; exact W 23

open OMA in
theorem OMA.b221 : ∀ k : ℕ, 53701 ≤ k → k ≤ 53800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 79; exact W 47; exact W 29; exact W 31; exact W 53; exact W 61; exact W 37; exact W 59
  exact W 41; exact W 43; exact W 71; exact W 47; exact W 79; exact W 71; exact W 53; exact W 109
  exact W 83; exact W 59; exact W 61; exact W 83; exact W 103; exact W 3; exact W 5; exact W 7
  exact W 73; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 31; exact W 47; exact W 29; exact W 31; exact W 53; exact W 41; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 61; exact W 29; exact W 29; exact W 31; exact W 89; exact W 37
  exact W 37; exact W 41; exact W 41; exact W 43; exact W 47; exact W 47; exact W 109; exact W 53
  exact W 53; exact W 97; exact W 3; exact W 5; exact W 7; exact W 131; exact W 11; exact W 13
  exact W 71; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 83; exact W 11
  exact W 13; exact W 89; exact W 17; exact W 19

open OMA in
theorem OMA.b222 : ∀ k : ℕ, 53801 ≤ k → k ≤ 53900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 47; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 13; exact W 83; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23

open OMA in
theorem OMA.b223 : ∀ k : ℕ, 53901 ≤ k → k ≤ 54000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 71; exact W 23; exact W 43
  exact W 41; exact W 29; exact W 31; exact W 47; exact W 53; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 59; exact W 11; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 73; exact W 17; exact W 19

open OMA in
theorem OMA.b224 : ∀ k : ℕ, 54001 ≤ k → k ≤ 54100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 139; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b225 : ∀ k : ℕ, 54101 ≤ k → k ≤ 54200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 37; exact W 41
  exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47; exact W 41; exact W 43
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23

open OMA in
theorem OMA.b226 : ∀ k : ℕ, 54201 ≤ k → k ≤ 54300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17
  exact W 19; exact W 23; exact W 23; exact W 31; exact W 29; exact W 29; exact W 31; exact W 83
  exact W 37; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13

open OMA in
theorem OMA.b227 : ∀ k : ℕ, 54301 ≤ k → k ≤ 54400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 41; exact W 43; exact W 29
  exact W 31; exact W 67; exact W 89; exact W 37; exact W 73; exact W 41; exact W 43; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13; exact W 107
  exact W 17; exact W 19; exact W 83; exact W 23; exact W 31; exact W 89; exact W 29; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 61; exact W 23; exact W 53; exact W 61; exact W 29; exact W 31; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 53
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23
  exact W 3; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b228 : ∀ k : ℕ, 54401 ≤ k → k ≤ 54500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 79
  exact W 23; exact W 31; exact W 61; exact W 29; exact W 31; exact W 61; exact W 41; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 29

open OMA in
theorem OMA.b229 : ∀ k : ℕ, 54501 ≤ k → k ≤ 54600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 23; exact W 37; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 97; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 151
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 37; exact W 29; exact W 29

open OMA in
theorem OMA.b230 : ∀ k : ℕ, 54601 ≤ k → k ≤ 54700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 79; exact W 23; exact W 43; exact W 3; exact W 5; exact W 7; exact W 61; exact W 11
  exact W 13; exact W 67; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 31; exact W 23; exact W 43; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b231 : ∀ k : ℕ, 54701 ≤ k → k ≤ 54800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 109; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 31; exact W 37; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3

open OMA in
theorem OMA.b232 : ∀ k : ℕ, 54801 ≤ k → k ≤ 54900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 71; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 37; exact W 37; exact W 29; exact W 31; exact W 43; exact W 47; exact W 37; exact W 73
  exact W 41; exact W 43; exact W 79; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 79; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 103; exact W 17; exact W 19; exact W 31; exact W 23; exact W 59
  exact W 37; exact W 29; exact W 31; exact W 43; exact W 113; exact W 37; exact W 73; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b233 : ∀ k : ℕ, 54901 ≤ k → k ≤ 55000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 107; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 61; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73
  exact W 17; exact W 19; exact W 79; exact W 23; exact W 43; exact W 97; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 13

open OMA in
theorem OMA.b234 : ∀ k : ℕ, 55001 ≤ k → k ≤ 55100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 109; exact W 53; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 71
  exact W 11; exact W 13; exact W 101; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 41; exact W 23; exact W 211; exact W 41; exact W 29
  exact W 31; exact W 47; exact W 59; exact W 37; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 71; exact W 37; exact W 29; exact W 31
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47
  exact W 17; exact W 19; exact W 53; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 17

open OMA in
theorem OMA.b235 : ∀ k : ℕ, 55101 ≤ k → k ≤ 55200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 43; exact W 23; exact W 47; exact W 127; exact W 29; exact W 31; exact W 97
  exact W 89; exact W 37; exact W 61; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 61; exact W 47; exact W 29; exact W 31; exact W 53
  exact W 71; exact W 37; exact W 59; exact W 41

open OMA in
theorem OMA.b236 : ∀ k : ℕ, 55201 ≤ k → k ≤ 55300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 43; exact W 83; exact W 47; exact W 97; exact W 71; exact W 53; exact W 103; exact W 179
  exact W 59; exact W 61; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 3

open OMA in
theorem OMA.b237 : ∀ k : ℕ, 55301 ≤ k → k ≤ 55400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 31; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 67
  exact W 17; exact W 19; exact W 61; exact W 23; exact W 59; exact W 61; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13; exact W 79; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 17; exact W 19; exact W 67; exact W 23

open OMA in
theorem OMA.b238 : ∀ k : ℕ, 55401 ≤ k → k ≤ 55500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 73; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 97; exact W 29
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11

open OMA in
theorem OMA.b239 : ∀ k : ℕ, 55501 ≤ k → k ≤ 55600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 53; exact W 17; exact W 19; exact W 41; exact W 23; exact W 37; exact W 47
  exact W 29; exact W 31; exact W 53; exact W 47; exact W 37; exact W 59; exact W 41; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 23; exact W 29; exact W 31
  exact W 29; exact W 31; exact W 37; exact W 59; exact W 37; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 89; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 23; exact W 31; exact W 67
  exact W 29; exact W 31; exact W 61; exact W 41; exact W 37; exact W 61; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13

open OMA in
theorem OMA.b240 : ∀ k : ℕ, 55601 ≤ k → k ≤ 55700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 103; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 83; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 37; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 43
  exact W 29; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 13; exact W 47; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 47; exact W 23; exact W 61; exact W 53

open OMA in
theorem OMA.b241 : ∀ k : ℕ, 55701 ≤ k → k ≤ 55800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 31; exact W 59; exact W 61; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 71; exact W 11; exact W 13; exact W 83; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 37; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 67
  exact W 23; exact W 31; exact W 73; exact W 29; exact W 31; exact W 79; exact W 41; exact W 37
  exact W 139; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b242 : ∀ k : ℕ, 55801 ≤ k → k ≤ 55900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 139
  exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 199; exact W 41; exact W 29
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53
  exact W 17; exact W 19; exact W 59; exact W 23; exact W 229; exact W 3; exact W 5; exact W 7
  exact W 71; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 107; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 3; exact W 5; exact W 7; exact W 19

open OMA in
theorem OMA.b243 : ∀ k : ℕ, 55901 ≤ k → k ≤ 56000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 59
  exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 31
  exact W 53; exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 79; exact W 3

open OMA in
theorem OMA.b244 : ∀ k : ℕ, 56001 ≤ k → k ≤ 56100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 73; exact W 17
  exact W 19; exact W 79; exact W 23; exact W 37; exact W 61; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 67; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19

open OMA in
theorem OMA.b245 : ∀ k : ℕ, 56101 ≤ k → k ≤ 56200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 71; exact W 23; exact W 31
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 61; exact W 29; exact W 29
  exact W 31; exact W 47; exact W 37; exact W 3

open OMA in
theorem OMA.b246 : ∀ k : ℕ, 56201 ≤ k → k ≤ 56300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 73; exact W 11; exact W 13
  exact W 79; exact W 17; exact W 19; exact W 61; exact W 23; exact W 31; exact W 67; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19
  exact W 47; exact W 23; exact W 127; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 71; exact W 11; exact W 13; exact W 71; exact W 17; exact W 19; exact W 83
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 113; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47
  exact W 23; exact W 31; exact W 53; exact W 29; exact W 31; exact W 59; exact W 41; exact W 37
  exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13; exact W 197; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 97; exact W 11

open OMA in
theorem OMA.b247 : ∀ k : ℕ, 56301 ≤ k → k ≤ 56400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 47; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 89; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 109
  exact W 23; exact W 29; exact W 31; exact W 29; exact W 31; exact W 37; exact W 83; exact W 37
  exact W 43; exact W 41; exact W 43; exact W 73; exact W 47; exact W 53; exact W 79; exact W 3
  exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 113; exact W 17; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13

open OMA in
theorem OMA.b248 : ∀ k : ℕ, 56401 ≤ k → k ≤ 56500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19
  exact W 67; exact W 23; exact W 43; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 47; exact W 17; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 17; exact W 19; exact W 3

open OMA in
theorem OMA.b249 : ∀ k : ℕ, 56501 ≤ k → k ≤ 56600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11

open OMA in
theorem OMA.b250 : ∀ k : ℕ, 56601 ≤ k → k ≤ 56700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 59
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 31; exact W 47; exact W 29; exact W 31
  exact W 53; exact W 41; exact W 37; exact W 59; exact W 41; exact W 43; exact W 89; exact W 47
  exact W 3; exact W 5; exact W 7; exact W 61; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 79
  exact W 101; exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 47; exact W 41
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17

open OMA in
theorem OMA.b251 : ∀ k : ℕ, 56701 ≤ k → k ≤ 56800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 23; exact W 23; exact W 37; exact W 29; exact W 29; exact W 31; exact W 53
  exact W 37; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 67; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 71; exact W 17; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11
  exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 19; exact W 71; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 139; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 37; exact W 23; exact W 37; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 31; exact W 23; exact W 53
  exact W 3; exact W 5; exact W 7; exact W 43

open OMA in
theorem OMA.b252 : ∀ k : ℕ, 56801 ≤ k → k ≤ 56900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 73; exact W 23; exact W 59
  exact W 61; exact W 29; exact W 31; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 109
  exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 313; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 59; exact W 37; exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 13
  exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 61; exact W 53; exact W 29
  exact W 31; exact W 59; exact W 61; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 3

open OMA in
theorem OMA.b253 : ∀ k : ℕ, 56901 ≤ k → k ≤ 57000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 37; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 43; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 67
  exact W 23; exact W 31; exact W 61; exact W 29; exact W 31; exact W 67; exact W 41; exact W 37
  exact W 73; exact W 41; exact W 43; exact W 79; exact W 47; exact W 73; exact W 3; exact W 5
  exact W 7; exact W 103; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11
  exact W 13; exact W 139; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11

open OMA in
theorem OMA.b254 : ∀ k : ℕ, 57001 ≤ k → k ≤ 57100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 71; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 61
  exact W 17; exact W 19; exact W 61; exact W 23; exact W 61; exact W 67; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 127; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 109; exact W 17; exact W 19; exact W 31; exact W 23; exact W 31
  exact W 37; exact W 3; exact W 5; exact W 3

open OMA in
theorem OMA.b255 : ∀ k : ℕ, 57101 ≤ k → k ≤ 57200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 37; exact W 53; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 67
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17
  exact W 19; exact W 53; exact W 23; exact W 109; exact W 41; exact W 29; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 73
  exact W 17; exact W 19; exact W 79; exact W 23

open OMA in
theorem OMA.b256 : ∀ k : ℕ, 57201 ≤ k → k ≤ 57300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 61; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 73
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 109; exact W 11; exact W 13
  exact W 157; exact W 17; exact W 19; exact W 97; exact W 23; exact W 37; exact W 103; exact W 29
  exact W 31; exact W 109; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 31; exact W 41; exact W 29; exact W 31; exact W 47; exact W 41
  exact W 37; exact W 53; exact W 41; exact W 43; exact W 59; exact W 47; exact W 199; exact W 71
  exact W 53; exact W 61; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 83; exact W 11; exact W 13; exact W 89; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 107; exact W 11; exact W 13; exact W 113
  exact W 17; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b257 : ∀ k : ℕ, 57301 ≤ k → k ≤ 57400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19
  exact W 17; exact W 19; exact W 37; exact W 23; exact W 29; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 23; exact W 47; exact W 61; exact W 29; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 3

open OMA in
theorem OMA.b258 : ∀ k : ℕ, 57401 ≤ k → k ≤ 57500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 67
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 47
  exact W 23; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 71; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 83; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 89; exact W 11; exact W 13; exact W 101
  exact W 17; exact W 19; exact W 101; exact W 23; exact W 37; exact W 107; exact W 29; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 61; exact W 23; exact W 53; exact W 67; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19
  exact W 53; exact W 23; exact W 31; exact W 3

open OMA in
theorem OMA.b259 : ∀ k : ℕ, 57501 ≤ k → k ≤ 57600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 73; exact W 29
  exact W 29; exact W 31; exact W 41; exact W 37; exact W 37; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17
  exact W 19; exact W 43; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 61; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29
  exact W 11; exact W 13; exact W 47; exact W 17

open OMA in
theorem OMA.b260 : ∀ k : ℕ, 57601 ≤ k → k ≤ 57700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 71; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 17
  exact W 19; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 61; exact W 29; exact W 29
  exact W 31; exact W 53; exact W 37; exact W 37

open OMA in
theorem OMA.b261 : ∀ k : ℕ, 57701 ≤ k → k ≤ 57800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 59; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19
  exact W 29; exact W 23; exact W 127; exact W 113; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 29; exact W 29; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 43; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 67; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 79; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 103; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 73; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 3

open OMA in
theorem OMA.b262 : ∀ k : ℕ, 57801 ≤ k → k ≤ 57900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11
  exact W 13; exact W 139; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 41; exact W 17
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19
  exact W 83; exact W 23; exact W 61; exact W 41; exact W 29; exact W 31; exact W 47; exact W 71
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 79; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b263 : ∀ k : ℕ, 57901 ≤ k → k ≤ 58000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 19; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 29; exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 67; exact W 29
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13
  exact W 47; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13

open OMA in
theorem OMA.b264 : ∀ k : ℕ, 58001 ≤ k → k ≤ 58100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 73; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53; exact W 17
  exact W 19; exact W 41; exact W 23; exact W 31; exact W 47; exact W 29; exact W 31; exact W 53
  exact W 41; exact W 37; exact W 59; exact W 41; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 71; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 43; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b265 : ∀ k : ℕ, 58101 ≤ k → k ≤ 58200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 103
  exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 29; exact W 31
  exact W 43; exact W 47; exact W 37; exact W 73; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 61; exact W 41; exact W 29; exact W 31; exact W 47; exact W 59
  exact W 37; exact W 3; exact W 5; exact W 7; exact W 59; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 71; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 37; exact W 11; exact W 13

open OMA in
theorem OMA.b266 : ∀ k : ℕ, 58201 ≤ k → k ≤ 58300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 61; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 61
  exact W 11; exact W 13; exact W 67; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 73; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 41; exact W 3; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 97; exact W 11; exact W 13
  exact W 61; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b267 : ∀ k : ℕ, 58301 ≤ k → k ≤ 58400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 23; exact W 11; exact W 13; exact W 29; exact W 17; exact W 19; exact W 83; exact W 23
  exact W 79; exact W 41; exact W 29; exact W 31; exact W 47; exact W 79; exact W 37; exact W 53
  exact W 41; exact W 43; exact W 59; exact W 47; exact W 3; exact W 5; exact W 7; exact W 109
  exact W 11; exact W 13; exact W 61; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 139; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 29; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 41
  exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 53; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13
  exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 31; exact W 43; exact W 29
  exact W 31; exact W 61; exact W 41; exact W 37; exact W 67; exact W 41; exact W 43; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 3

open OMA in
theorem OMA.b268 : ∀ k : ℕ, 58401 ≤ k → k ≤ 58500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 53; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11
  exact W 13; exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3
  exact W 5; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b269 : ∀ k : ℕ, 58501 ≤ k → k ≤ 58600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23
  exact W 29; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 43
  exact W 11; exact W 13; exact W 79; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 37
  exact W 11; exact W 13; exact W 43; exact W 17; exact W 19; exact W 103; exact W 23; exact W 43
  exact W 61; exact W 29; exact W 31; exact W 3; exact W 5; exact W 7; exact W 67; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 29; exact W 17; exact W 19; exact W 53; exact W 23; exact W 31; exact W 41
  exact W 29; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 61; exact W 23; exact W 29
  exact W 3; exact W 3; exact W 5; exact W 7

open OMA in
theorem OMA.b270 : ∀ k : ℕ, 58601 ≤ k → k ≤ 58700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 109; exact W 11; exact W 13; exact W 31; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 13; exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37
  exact W 17; exact W 19; exact W 43; exact W 23; exact W 37; exact W 67; exact W 3; exact W 5
  exact W 7; exact W 47; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 47
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5; exact W 7
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 11

open OMA in
theorem OMA.b271 : ∀ k : ℕ, 58701 ≤ k → k ≤ 58800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 31; exact W 17; exact W 19; exact W 37; exact W 23; exact W 41; exact W 3
  exact W 5; exact W 7; exact W 61; exact W 11; exact W 13; exact W 67; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 79; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 37
  exact W 23; exact W 31; exact W 43; exact W 29; exact W 31; exact W 103; exact W 41; exact W 37
  exact W 109; exact W 41; exact W 43; exact W 61; exact W 47; exact W 61; exact W 67; exact W 53
  exact W 61; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19
  exact W 23; exact W 23; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 59; exact W 23

open OMA in
theorem OMA.b272 : ∀ k : ℕ, 58801 ≤ k → k ≤ 58900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 31; exact W 41; exact W 29; exact W 31; exact W 47; exact W 41; exact W 37; exact W 53
  exact W 41; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 67; exact W 3; exact W 5
  exact W 7; exact W 89; exact W 11; exact W 13; exact W 41; exact W 17; exact W 3; exact W 5
  exact W 7; exact W 97; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17
  exact W 19; exact W 29; exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3

open OMA in
theorem OMA.b273 : ∀ k : ℕ, 58901 ≤ k → k ≤ 59000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23
  exact W 23; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 79; exact W 17; exact W 19; exact W 31; exact W 23; exact W 37; exact W 37; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 17; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 37; exact W 11
  exact W 13; exact W 43; exact W 17; exact W 19; exact W 61; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 3; exact W 5; exact W 7; exact W 11

open OMA in
theorem OMA.b274 : ∀ k : ℕ, 59001 ≤ k → k ≤ 59100 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 37
  exact W 29; exact W 29; exact W 31; exact W 47; exact W 37; exact W 37; exact W 41; exact W 41
  exact W 43; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 3
  exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 47; exact W 17; exact W 19
  exact W 53; exact W 23; exact W 37; exact W 59; exact W 29; exact W 31; exact W 83; exact W 47
  exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13; exact W 61; exact W 17
  exact W 19; exact W 67; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 101; exact W 17; exact W 3; exact W 5; exact W 7; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 17; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11

open OMA in
theorem OMA.b275 : ∀ k : ℕ, 59101 ≤ k → k ≤ 59200 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13
  exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 31; exact W 83; exact W 29
  exact W 3; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 61; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19
  exact W 79; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 53
  exact W 17; exact W 19; exact W 41; exact W 23; exact W 73; exact W 47; exact W 29; exact W 31
  exact W 53; exact W 59; exact W 37; exact W 59; exact W 41; exact W 43; exact W 83; exact W 47
  exact W 3; exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 61; exact W 17
  exact W 19; exact W 3; exact W 5; exact W 7; exact W 73; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 23; exact W 11; exact W 13

open OMA in
theorem OMA.b276 : ∀ k : ℕ, 59201 ≤ k → k ≤ 59300 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 5; exact W 7; exact W 47; exact W 11; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 13; exact W 71; exact W 17; exact W 19
  exact W 41; exact W 23; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19
  exact W 43; exact W 23; exact W 47; exact W 67; exact W 29; exact W 31; exact W 73; exact W 71
  exact W 37; exact W 3; exact W 5; exact W 7; exact W 67; exact W 11; exact W 13; exact W 73
  exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 71; exact W 17; exact W 19; exact W 41; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 127; exact W 11

open OMA in
theorem OMA.b277 : ∀ k : ℕ, 59301 ≤ k → k ≤ 59400 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 61; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13
  exact W 29; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 29
  exact W 17; exact W 19; exact W 71; exact W 23; exact W 37; exact W 41; exact W 29; exact W 3
  exact W 5; exact W 7; exact W 37; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 31; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11
  exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 103; exact W 17; exact W 19
  exact W 31; exact W 23; exact W 31; exact W 37; exact W 29; exact W 31; exact W 3; exact W 5
  exact W 7; exact W 79; exact W 11; exact W 13

open OMA in
theorem OMA.b278 : ∀ k : ℕ, 59401 ≤ k → k ≤ 59500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13; exact W 17
  exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 13; exact W 3; exact W 5
  exact W 7; exact W 53; exact W 11; exact W 13; exact W 59; exact W 17; exact W 19; exact W 3
  exact W 5; exact W 7; exact W 71; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7
  exact W 83; exact W 11; exact W 13; exact W 89; exact W 17; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 31
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 61; exact W 23; exact W 29; exact W 31; exact W 29
  exact W 31; exact W 37; exact W 53; exact W 37; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 79; exact W 11; exact W 13; exact W 61; exact W 17; exact W 19
  exact W 67; exact W 23; exact W 31; exact W 73

open OMA in
theorem OMA.b279 : ∀ k : ℕ, 59501 ≤ k → k ≤ 59600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 29; exact W 31; exact W 79; exact W 41; exact W 37; exact W 109; exact W 41; exact W 43
  exact W 127; exact W 47; exact W 109; exact W 97; exact W 53; exact W 61; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 151
  exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11
  exact W 13; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29
  exact W 23; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 67; exact W 29; exact W 29
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 17

open OMA in
theorem OMA.b280 : ∀ k : ℕ, 59601 ≤ k → k ≤ 59700 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 23; exact W 17; exact W 19; exact W 29; exact W 23; exact W 37
  exact W 59; exact W 29; exact W 31; exact W 41; exact W 43; exact W 37; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 31; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 31; exact W 3; exact W 5; exact W 7; exact W 43; exact W 11; exact W 13
  exact W 103; exact W 17; exact W 19; exact W 61; exact W 23; exact W 59; exact W 3; exact W 3
  exact W 5; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 23; exact W 11; exact W 3; exact W 5; exact W 7
  exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31; exact W 23
  exact W 47; exact W 37; exact W 29; exact W 31; exact W 43; exact W 59; exact W 37; exact W 61
  exact W 3; exact W 5; exact W 3; exact W 5; exact W 7; exact W 13; exact W 11; exact W 13
  exact W 19; exact W 17; exact W 19; exact W 73; exact W 23; exact W 29; exact W 31; exact W 3
  exact W 5; exact W 7; exact W 101; exact W 11

open OMA in
theorem OMA.b281 : ∀ k : ℕ, 59701 ≤ k → k ≤ 59800 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 13; exact W 41; exact W 17; exact W 19; exact W 47; exact W 23; exact W 103; exact W 53
  exact W 29; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 3
  exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 151; exact W 17; exact W 19
  exact W 3; exact W 5; exact W 7; exact W 37; exact W 11; exact W 13; exact W 43; exact W 17
  exact W 19; exact W 79; exact W 23; exact W 43; exact W 163; exact W 29; exact W 31; exact W 61
  exact W 53; exact W 37; exact W 67; exact W 41; exact W 43; exact W 3; exact W 5; exact W 7
  exact W 79; exact W 11; exact W 13; exact W 193; exact W 3; exact W 5; exact W 7; exact W 23
  exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13; exact W 109
  exact W 17; exact W 19; exact W 31; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 59; exact W 17; exact W 3; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 3; exact W 5; exact W 7; exact W 3; exact W 5; exact W 7
  exact W 29; exact W 11; exact W 13; exact W 71; exact W 17; exact W 19; exact W 41; exact W 23
  exact W 3; exact W 5; exact W 7; exact W 31

open OMA in
theorem OMA.b282 : ∀ k : ℕ, 59801 ≤ k → k ≤ 59900 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 43; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 113; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 31
  exact W 17; exact W 19; exact W 37; exact W 3; exact W 5; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 11; exact W 11; exact W 13; exact W 3; exact W 5; exact W 7; exact W 3
  exact W 5; exact W 7; exact W 29; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7
  exact W 11; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11
  exact W 13; exact W 17; exact W 17; exact W 19; exact W 23; exact W 23; exact W 3; exact W 5
  exact W 7; exact W 31; exact W 11; exact W 13; exact W 37; exact W 3; exact W 5; exact W 7
  exact W 23; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 11; exact W 13
  exact W 3; exact W 5; exact W 7; exact W 31; exact W 11; exact W 13; exact W 3; exact W 3
  exact W 5; exact W 7; exact W 11; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19
  exact W 11; exact W 13; exact W 61; exact W 3

open OMA in
theorem OMA.b283 : ∀ k : ℕ, 59901 ≤ k → k ≤ 60000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  interval_cases k
  exact W 5; exact W 7; exact W 23; exact W 11; exact W 13; exact W 3; exact W 5; exact W 3
  exact W 5; exact W 7; exact W 13; exact W 11; exact W 13; exact W 19; exact W 3; exact W 5
  exact W 3; exact W 5; exact W 7; exact W 13; exact W 3; exact W 5; exact W 7; exact W 17
  exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11; exact W 11; exact W 13
  exact W 17; exact W 17; exact W 19; exact W 3; exact W 5; exact W 7; exact W 29; exact W 11
  exact W 13; exact W 3; exact W 5; exact W 7; exact W 41; exact W 11; exact W 3; exact W 5
  exact W 7; exact W 19; exact W 11; exact W 13; exact W 37; exact W 17; exact W 19; exact W 31
  exact W 23; exact W 47; exact W 37; exact W 29; exact W 31; exact W 3; exact W 3; exact W 5
  exact W 7; exact W 3; exact W 5; exact W 7; exact W 17; exact W 11; exact W 13; exact W 23
  exact W 17; exact W 19; exact W 29; exact W 23; exact W 31; exact W 3; exact W 5; exact W 7
  exact W 41; exact W 11; exact W 3; exact W 5; exact W 7; exact W 19; exact W 3; exact W 5
  exact W 7; exact W 17; exact W 11; exact W 3; exact W 3; exact W 5; exact W 7; exact W 11
  exact W 11; exact W 3; exact W 5; exact W 7

theorem OMA.s0 : ∀ k : ℕ, 31638 ≤ k → k ≤ 33600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g0 : k ≤ 31700
  · exact OMA.b0 k (by omega) g0
  by_cases g1 : k ≤ 31800
  · exact OMA.b1 k (by omega) g1
  by_cases g2 : k ≤ 31900
  · exact OMA.b2 k (by omega) g2
  by_cases g3 : k ≤ 32000
  · exact OMA.b3 k (by omega) g3
  by_cases g4 : k ≤ 32100
  · exact OMA.b4 k (by omega) g4
  by_cases g5 : k ≤ 32200
  · exact OMA.b5 k (by omega) g5
  by_cases g6 : k ≤ 32300
  · exact OMA.b6 k (by omega) g6
  by_cases g7 : k ≤ 32400
  · exact OMA.b7 k (by omega) g7
  by_cases g8 : k ≤ 32500
  · exact OMA.b8 k (by omega) g8
  by_cases g9 : k ≤ 32600
  · exact OMA.b9 k (by omega) g9
  by_cases g10 : k ≤ 32700
  · exact OMA.b10 k (by omega) g10
  by_cases g11 : k ≤ 32800
  · exact OMA.b11 k (by omega) g11
  by_cases g12 : k ≤ 32900
  · exact OMA.b12 k (by omega) g12
  by_cases g13 : k ≤ 33000
  · exact OMA.b13 k (by omega) g13
  by_cases g14 : k ≤ 33100
  · exact OMA.b14 k (by omega) g14
  by_cases g15 : k ≤ 33200
  · exact OMA.b15 k (by omega) g15
  by_cases g16 : k ≤ 33300
  · exact OMA.b16 k (by omega) g16
  by_cases g17 : k ≤ 33400
  · exact OMA.b17 k (by omega) g17
  by_cases g18 : k ≤ 33500
  · exact OMA.b18 k (by omega) g18
  exact OMA.b19 k (by omega) h2

theorem OMA.s1 : ∀ k : ℕ, 33601 ≤ k → k ≤ 35600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g20 : k ≤ 33700
  · exact OMA.b20 k (by omega) g20
  by_cases g21 : k ≤ 33800
  · exact OMA.b21 k (by omega) g21
  by_cases g22 : k ≤ 33900
  · exact OMA.b22 k (by omega) g22
  by_cases g23 : k ≤ 34000
  · exact OMA.b23 k (by omega) g23
  by_cases g24 : k ≤ 34100
  · exact OMA.b24 k (by omega) g24
  by_cases g25 : k ≤ 34200
  · exact OMA.b25 k (by omega) g25
  by_cases g26 : k ≤ 34300
  · exact OMA.b26 k (by omega) g26
  by_cases g27 : k ≤ 34400
  · exact OMA.b27 k (by omega) g27
  by_cases g28 : k ≤ 34500
  · exact OMA.b28 k (by omega) g28
  by_cases g29 : k ≤ 34600
  · exact OMA.b29 k (by omega) g29
  by_cases g30 : k ≤ 34700
  · exact OMA.b30 k (by omega) g30
  by_cases g31 : k ≤ 34800
  · exact OMA.b31 k (by omega) g31
  by_cases g32 : k ≤ 34900
  · exact OMA.b32 k (by omega) g32
  by_cases g33 : k ≤ 35000
  · exact OMA.b33 k (by omega) g33
  by_cases g34 : k ≤ 35100
  · exact OMA.b34 k (by omega) g34
  by_cases g35 : k ≤ 35200
  · exact OMA.b35 k (by omega) g35
  by_cases g36 : k ≤ 35300
  · exact OMA.b36 k (by omega) g36
  by_cases g37 : k ≤ 35400
  · exact OMA.b37 k (by omega) g37
  by_cases g38 : k ≤ 35500
  · exact OMA.b38 k (by omega) g38
  exact OMA.b39 k (by omega) h2

theorem OMA.s2 : ∀ k : ℕ, 35601 ≤ k → k ≤ 37600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g40 : k ≤ 35700
  · exact OMA.b40 k (by omega) g40
  by_cases g41 : k ≤ 35800
  · exact OMA.b41 k (by omega) g41
  by_cases g42 : k ≤ 35900
  · exact OMA.b42 k (by omega) g42
  by_cases g43 : k ≤ 36000
  · exact OMA.b43 k (by omega) g43
  by_cases g44 : k ≤ 36100
  · exact OMA.b44 k (by omega) g44
  by_cases g45 : k ≤ 36200
  · exact OMA.b45 k (by omega) g45
  by_cases g46 : k ≤ 36300
  · exact OMA.b46 k (by omega) g46
  by_cases g47 : k ≤ 36400
  · exact OMA.b47 k (by omega) g47
  by_cases g48 : k ≤ 36500
  · exact OMA.b48 k (by omega) g48
  by_cases g49 : k ≤ 36600
  · exact OMA.b49 k (by omega) g49
  by_cases g50 : k ≤ 36700
  · exact OMA.b50 k (by omega) g50
  by_cases g51 : k ≤ 36800
  · exact OMA.b51 k (by omega) g51
  by_cases g52 : k ≤ 36900
  · exact OMA.b52 k (by omega) g52
  by_cases g53 : k ≤ 37000
  · exact OMA.b53 k (by omega) g53
  by_cases g54 : k ≤ 37100
  · exact OMA.b54 k (by omega) g54
  by_cases g55 : k ≤ 37200
  · exact OMA.b55 k (by omega) g55
  by_cases g56 : k ≤ 37300
  · exact OMA.b56 k (by omega) g56
  by_cases g57 : k ≤ 37400
  · exact OMA.b57 k (by omega) g57
  by_cases g58 : k ≤ 37500
  · exact OMA.b58 k (by omega) g58
  exact OMA.b59 k (by omega) h2

theorem OMA.s3 : ∀ k : ℕ, 37601 ≤ k → k ≤ 39600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g60 : k ≤ 37700
  · exact OMA.b60 k (by omega) g60
  by_cases g61 : k ≤ 37800
  · exact OMA.b61 k (by omega) g61
  by_cases g62 : k ≤ 37900
  · exact OMA.b62 k (by omega) g62
  by_cases g63 : k ≤ 38000
  · exact OMA.b63 k (by omega) g63
  by_cases g64 : k ≤ 38100
  · exact OMA.b64 k (by omega) g64
  by_cases g65 : k ≤ 38200
  · exact OMA.b65 k (by omega) g65
  by_cases g66 : k ≤ 38300
  · exact OMA.b66 k (by omega) g66
  by_cases g67 : k ≤ 38400
  · exact OMA.b67 k (by omega) g67
  by_cases g68 : k ≤ 38500
  · exact OMA.b68 k (by omega) g68
  by_cases g69 : k ≤ 38600
  · exact OMA.b69 k (by omega) g69
  by_cases g70 : k ≤ 38700
  · exact OMA.b70 k (by omega) g70
  by_cases g71 : k ≤ 38800
  · exact OMA.b71 k (by omega) g71
  by_cases g72 : k ≤ 38900
  · exact OMA.b72 k (by omega) g72
  by_cases g73 : k ≤ 39000
  · exact OMA.b73 k (by omega) g73
  by_cases g74 : k ≤ 39100
  · exact OMA.b74 k (by omega) g74
  by_cases g75 : k ≤ 39200
  · exact OMA.b75 k (by omega) g75
  by_cases g76 : k ≤ 39300
  · exact OMA.b76 k (by omega) g76
  by_cases g77 : k ≤ 39400
  · exact OMA.b77 k (by omega) g77
  by_cases g78 : k ≤ 39500
  · exact OMA.b78 k (by omega) g78
  exact OMA.b79 k (by omega) h2

theorem OMA.s4 : ∀ k : ℕ, 39601 ≤ k → k ≤ 41600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g80 : k ≤ 39700
  · exact OMA.b80 k (by omega) g80
  by_cases g81 : k ≤ 39800
  · exact OMA.b81 k (by omega) g81
  by_cases g82 : k ≤ 39900
  · exact OMA.b82 k (by omega) g82
  by_cases g83 : k ≤ 40000
  · exact OMA.b83 k (by omega) g83
  by_cases g84 : k ≤ 40100
  · exact OMA.b84 k (by omega) g84
  by_cases g85 : k ≤ 40200
  · exact OMA.b85 k (by omega) g85
  by_cases g86 : k ≤ 40300
  · exact OMA.b86 k (by omega) g86
  by_cases g87 : k ≤ 40400
  · exact OMA.b87 k (by omega) g87
  by_cases g88 : k ≤ 40500
  · exact OMA.b88 k (by omega) g88
  by_cases g89 : k ≤ 40600
  · exact OMA.b89 k (by omega) g89
  by_cases g90 : k ≤ 40700
  · exact OMA.b90 k (by omega) g90
  by_cases g91 : k ≤ 40800
  · exact OMA.b91 k (by omega) g91
  by_cases g92 : k ≤ 40900
  · exact OMA.b92 k (by omega) g92
  by_cases g93 : k ≤ 41000
  · exact OMA.b93 k (by omega) g93
  by_cases g94 : k ≤ 41100
  · exact OMA.b94 k (by omega) g94
  by_cases g95 : k ≤ 41200
  · exact OMA.b95 k (by omega) g95
  by_cases g96 : k ≤ 41300
  · exact OMA.b96 k (by omega) g96
  by_cases g97 : k ≤ 41400
  · exact OMA.b97 k (by omega) g97
  by_cases g98 : k ≤ 41500
  · exact OMA.b98 k (by omega) g98
  exact OMA.b99 k (by omega) h2

theorem OMA.s5 : ∀ k : ℕ, 41601 ≤ k → k ≤ 43600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g100 : k ≤ 41700
  · exact OMA.b100 k (by omega) g100
  by_cases g101 : k ≤ 41800
  · exact OMA.b101 k (by omega) g101
  by_cases g102 : k ≤ 41900
  · exact OMA.b102 k (by omega) g102
  by_cases g103 : k ≤ 42000
  · exact OMA.b103 k (by omega) g103
  by_cases g104 : k ≤ 42100
  · exact OMA.b104 k (by omega) g104
  by_cases g105 : k ≤ 42200
  · exact OMA.b105 k (by omega) g105
  by_cases g106 : k ≤ 42300
  · exact OMA.b106 k (by omega) g106
  by_cases g107 : k ≤ 42400
  · exact OMA.b107 k (by omega) g107
  by_cases g108 : k ≤ 42500
  · exact OMA.b108 k (by omega) g108
  by_cases g109 : k ≤ 42600
  · exact OMA.b109 k (by omega) g109
  by_cases g110 : k ≤ 42700
  · exact OMA.b110 k (by omega) g110
  by_cases g111 : k ≤ 42800
  · exact OMA.b111 k (by omega) g111
  by_cases g112 : k ≤ 42900
  · exact OMA.b112 k (by omega) g112
  by_cases g113 : k ≤ 43000
  · exact OMA.b113 k (by omega) g113
  by_cases g114 : k ≤ 43100
  · exact OMA.b114 k (by omega) g114
  by_cases g115 : k ≤ 43200
  · exact OMA.b115 k (by omega) g115
  by_cases g116 : k ≤ 43300
  · exact OMA.b116 k (by omega) g116
  by_cases g117 : k ≤ 43400
  · exact OMA.b117 k (by omega) g117
  by_cases g118 : k ≤ 43500
  · exact OMA.b118 k (by omega) g118
  exact OMA.b119 k (by omega) h2

theorem OMA.s6 : ∀ k : ℕ, 43601 ≤ k → k ≤ 45600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g120 : k ≤ 43700
  · exact OMA.b120 k (by omega) g120
  by_cases g121 : k ≤ 43800
  · exact OMA.b121 k (by omega) g121
  by_cases g122 : k ≤ 43900
  · exact OMA.b122 k (by omega) g122
  by_cases g123 : k ≤ 44000
  · exact OMA.b123 k (by omega) g123
  by_cases g124 : k ≤ 44100
  · exact OMA.b124 k (by omega) g124
  by_cases g125 : k ≤ 44200
  · exact OMA.b125 k (by omega) g125
  by_cases g126 : k ≤ 44300
  · exact OMA.b126 k (by omega) g126
  by_cases g127 : k ≤ 44400
  · exact OMA.b127 k (by omega) g127
  by_cases g128 : k ≤ 44500
  · exact OMA.b128 k (by omega) g128
  by_cases g129 : k ≤ 44600
  · exact OMA.b129 k (by omega) g129
  by_cases g130 : k ≤ 44700
  · exact OMA.b130 k (by omega) g130
  by_cases g131 : k ≤ 44800
  · exact OMA.b131 k (by omega) g131
  by_cases g132 : k ≤ 44900
  · exact OMA.b132 k (by omega) g132
  by_cases g133 : k ≤ 45000
  · exact OMA.b133 k (by omega) g133
  by_cases g134 : k ≤ 45100
  · exact OMA.b134 k (by omega) g134
  by_cases g135 : k ≤ 45200
  · exact OMA.b135 k (by omega) g135
  by_cases g136 : k ≤ 45300
  · exact OMA.b136 k (by omega) g136
  by_cases g137 : k ≤ 45400
  · exact OMA.b137 k (by omega) g137
  by_cases g138 : k ≤ 45500
  · exact OMA.b138 k (by omega) g138
  exact OMA.b139 k (by omega) h2

theorem OMA.s7 : ∀ k : ℕ, 45601 ≤ k → k ≤ 47600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g140 : k ≤ 45700
  · exact OMA.b140 k (by omega) g140
  by_cases g141 : k ≤ 45800
  · exact OMA.b141 k (by omega) g141
  by_cases g142 : k ≤ 45900
  · exact OMA.b142 k (by omega) g142
  by_cases g143 : k ≤ 46000
  · exact OMA.b143 k (by omega) g143
  by_cases g144 : k ≤ 46100
  · exact OMA.b144 k (by omega) g144
  by_cases g145 : k ≤ 46200
  · exact OMA.b145 k (by omega) g145
  by_cases g146 : k ≤ 46300
  · exact OMA.b146 k (by omega) g146
  by_cases g147 : k ≤ 46400
  · exact OMA.b147 k (by omega) g147
  by_cases g148 : k ≤ 46500
  · exact OMA.b148 k (by omega) g148
  by_cases g149 : k ≤ 46600
  · exact OMA.b149 k (by omega) g149
  by_cases g150 : k ≤ 46700
  · exact OMA.b150 k (by omega) g150
  by_cases g151 : k ≤ 46800
  · exact OMA.b151 k (by omega) g151
  by_cases g152 : k ≤ 46900
  · exact OMA.b152 k (by omega) g152
  by_cases g153 : k ≤ 47000
  · exact OMA.b153 k (by omega) g153
  by_cases g154 : k ≤ 47100
  · exact OMA.b154 k (by omega) g154
  by_cases g155 : k ≤ 47200
  · exact OMA.b155 k (by omega) g155
  by_cases g156 : k ≤ 47300
  · exact OMA.b156 k (by omega) g156
  by_cases g157 : k ≤ 47400
  · exact OMA.b157 k (by omega) g157
  by_cases g158 : k ≤ 47500
  · exact OMA.b158 k (by omega) g158
  exact OMA.b159 k (by omega) h2

theorem OMA.s8 : ∀ k : ℕ, 47601 ≤ k → k ≤ 49600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g160 : k ≤ 47700
  · exact OMA.b160 k (by omega) g160
  by_cases g161 : k ≤ 47800
  · exact OMA.b161 k (by omega) g161
  by_cases g162 : k ≤ 47900
  · exact OMA.b162 k (by omega) g162
  by_cases g163 : k ≤ 48000
  · exact OMA.b163 k (by omega) g163
  by_cases g164 : k ≤ 48100
  · exact OMA.b164 k (by omega) g164
  by_cases g165 : k ≤ 48200
  · exact OMA.b165 k (by omega) g165
  by_cases g166 : k ≤ 48300
  · exact OMA.b166 k (by omega) g166
  by_cases g167 : k ≤ 48400
  · exact OMA.b167 k (by omega) g167
  by_cases g168 : k ≤ 48500
  · exact OMA.b168 k (by omega) g168
  by_cases g169 : k ≤ 48600
  · exact OMA.b169 k (by omega) g169
  by_cases g170 : k ≤ 48700
  · exact OMA.b170 k (by omega) g170
  by_cases g171 : k ≤ 48800
  · exact OMA.b171 k (by omega) g171
  by_cases g172 : k ≤ 48900
  · exact OMA.b172 k (by omega) g172
  by_cases g173 : k ≤ 49000
  · exact OMA.b173 k (by omega) g173
  by_cases g174 : k ≤ 49100
  · exact OMA.b174 k (by omega) g174
  by_cases g175 : k ≤ 49200
  · exact OMA.b175 k (by omega) g175
  by_cases g176 : k ≤ 49300
  · exact OMA.b176 k (by omega) g176
  by_cases g177 : k ≤ 49400
  · exact OMA.b177 k (by omega) g177
  by_cases g178 : k ≤ 49500
  · exact OMA.b178 k (by omega) g178
  exact OMA.b179 k (by omega) h2

theorem OMA.s9 : ∀ k : ℕ, 49601 ≤ k → k ≤ 51600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g180 : k ≤ 49700
  · exact OMA.b180 k (by omega) g180
  by_cases g181 : k ≤ 49800
  · exact OMA.b181 k (by omega) g181
  by_cases g182 : k ≤ 49900
  · exact OMA.b182 k (by omega) g182
  by_cases g183 : k ≤ 50000
  · exact OMA.b183 k (by omega) g183
  by_cases g184 : k ≤ 50100
  · exact OMA.b184 k (by omega) g184
  by_cases g185 : k ≤ 50200
  · exact OMA.b185 k (by omega) g185
  by_cases g186 : k ≤ 50300
  · exact OMA.b186 k (by omega) g186
  by_cases g187 : k ≤ 50400
  · exact OMA.b187 k (by omega) g187
  by_cases g188 : k ≤ 50500
  · exact OMA.b188 k (by omega) g188
  by_cases g189 : k ≤ 50600
  · exact OMA.b189 k (by omega) g189
  by_cases g190 : k ≤ 50700
  · exact OMA.b190 k (by omega) g190
  by_cases g191 : k ≤ 50800
  · exact OMA.b191 k (by omega) g191
  by_cases g192 : k ≤ 50900
  · exact OMA.b192 k (by omega) g192
  by_cases g193 : k ≤ 51000
  · exact OMA.b193 k (by omega) g193
  by_cases g194 : k ≤ 51100
  · exact OMA.b194 k (by omega) g194
  by_cases g195 : k ≤ 51200
  · exact OMA.b195 k (by omega) g195
  by_cases g196 : k ≤ 51300
  · exact OMA.b196 k (by omega) g196
  by_cases g197 : k ≤ 51400
  · exact OMA.b197 k (by omega) g197
  by_cases g198 : k ≤ 51500
  · exact OMA.b198 k (by omega) g198
  exact OMA.b199 k (by omega) h2

theorem OMA.s10 : ∀ k : ℕ, 51601 ≤ k → k ≤ 53600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g200 : k ≤ 51700
  · exact OMA.b200 k (by omega) g200
  by_cases g201 : k ≤ 51800
  · exact OMA.b201 k (by omega) g201
  by_cases g202 : k ≤ 51900
  · exact OMA.b202 k (by omega) g202
  by_cases g203 : k ≤ 52000
  · exact OMA.b203 k (by omega) g203
  by_cases g204 : k ≤ 52100
  · exact OMA.b204 k (by omega) g204
  by_cases g205 : k ≤ 52200
  · exact OMA.b205 k (by omega) g205
  by_cases g206 : k ≤ 52300
  · exact OMA.b206 k (by omega) g206
  by_cases g207 : k ≤ 52400
  · exact OMA.b207 k (by omega) g207
  by_cases g208 : k ≤ 52500
  · exact OMA.b208 k (by omega) g208
  by_cases g209 : k ≤ 52600
  · exact OMA.b209 k (by omega) g209
  by_cases g210 : k ≤ 52700
  · exact OMA.b210 k (by omega) g210
  by_cases g211 : k ≤ 52800
  · exact OMA.b211 k (by omega) g211
  by_cases g212 : k ≤ 52900
  · exact OMA.b212 k (by omega) g212
  by_cases g213 : k ≤ 53000
  · exact OMA.b213 k (by omega) g213
  by_cases g214 : k ≤ 53100
  · exact OMA.b214 k (by omega) g214
  by_cases g215 : k ≤ 53200
  · exact OMA.b215 k (by omega) g215
  by_cases g216 : k ≤ 53300
  · exact OMA.b216 k (by omega) g216
  by_cases g217 : k ≤ 53400
  · exact OMA.b217 k (by omega) g217
  by_cases g218 : k ≤ 53500
  · exact OMA.b218 k (by omega) g218
  exact OMA.b219 k (by omega) h2

theorem OMA.s11 : ∀ k : ℕ, 53601 ≤ k → k ≤ 55600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g220 : k ≤ 53700
  · exact OMA.b220 k (by omega) g220
  by_cases g221 : k ≤ 53800
  · exact OMA.b221 k (by omega) g221
  by_cases g222 : k ≤ 53900
  · exact OMA.b222 k (by omega) g222
  by_cases g223 : k ≤ 54000
  · exact OMA.b223 k (by omega) g223
  by_cases g224 : k ≤ 54100
  · exact OMA.b224 k (by omega) g224
  by_cases g225 : k ≤ 54200
  · exact OMA.b225 k (by omega) g225
  by_cases g226 : k ≤ 54300
  · exact OMA.b226 k (by omega) g226
  by_cases g227 : k ≤ 54400
  · exact OMA.b227 k (by omega) g227
  by_cases g228 : k ≤ 54500
  · exact OMA.b228 k (by omega) g228
  by_cases g229 : k ≤ 54600
  · exact OMA.b229 k (by omega) g229
  by_cases g230 : k ≤ 54700
  · exact OMA.b230 k (by omega) g230
  by_cases g231 : k ≤ 54800
  · exact OMA.b231 k (by omega) g231
  by_cases g232 : k ≤ 54900
  · exact OMA.b232 k (by omega) g232
  by_cases g233 : k ≤ 55000
  · exact OMA.b233 k (by omega) g233
  by_cases g234 : k ≤ 55100
  · exact OMA.b234 k (by omega) g234
  by_cases g235 : k ≤ 55200
  · exact OMA.b235 k (by omega) g235
  by_cases g236 : k ≤ 55300
  · exact OMA.b236 k (by omega) g236
  by_cases g237 : k ≤ 55400
  · exact OMA.b237 k (by omega) g237
  by_cases g238 : k ≤ 55500
  · exact OMA.b238 k (by omega) g238
  exact OMA.b239 k (by omega) h2

theorem OMA.s12 : ∀ k : ℕ, 55601 ≤ k → k ≤ 57600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g240 : k ≤ 55700
  · exact OMA.b240 k (by omega) g240
  by_cases g241 : k ≤ 55800
  · exact OMA.b241 k (by omega) g241
  by_cases g242 : k ≤ 55900
  · exact OMA.b242 k (by omega) g242
  by_cases g243 : k ≤ 56000
  · exact OMA.b243 k (by omega) g243
  by_cases g244 : k ≤ 56100
  · exact OMA.b244 k (by omega) g244
  by_cases g245 : k ≤ 56200
  · exact OMA.b245 k (by omega) g245
  by_cases g246 : k ≤ 56300
  · exact OMA.b246 k (by omega) g246
  by_cases g247 : k ≤ 56400
  · exact OMA.b247 k (by omega) g247
  by_cases g248 : k ≤ 56500
  · exact OMA.b248 k (by omega) g248
  by_cases g249 : k ≤ 56600
  · exact OMA.b249 k (by omega) g249
  by_cases g250 : k ≤ 56700
  · exact OMA.b250 k (by omega) g250
  by_cases g251 : k ≤ 56800
  · exact OMA.b251 k (by omega) g251
  by_cases g252 : k ≤ 56900
  · exact OMA.b252 k (by omega) g252
  by_cases g253 : k ≤ 57000
  · exact OMA.b253 k (by omega) g253
  by_cases g254 : k ≤ 57100
  · exact OMA.b254 k (by omega) g254
  by_cases g255 : k ≤ 57200
  · exact OMA.b255 k (by omega) g255
  by_cases g256 : k ≤ 57300
  · exact OMA.b256 k (by omega) g256
  by_cases g257 : k ≤ 57400
  · exact OMA.b257 k (by omega) g257
  by_cases g258 : k ≤ 57500
  · exact OMA.b258 k (by omega) g258
  exact OMA.b259 k (by omega) h2

theorem OMA.s13 : ∀ k : ℕ, 57601 ≤ k → k ≤ 59600 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g260 : k ≤ 57700
  · exact OMA.b260 k (by omega) g260
  by_cases g261 : k ≤ 57800
  · exact OMA.b261 k (by omega) g261
  by_cases g262 : k ≤ 57900
  · exact OMA.b262 k (by omega) g262
  by_cases g263 : k ≤ 58000
  · exact OMA.b263 k (by omega) g263
  by_cases g264 : k ≤ 58100
  · exact OMA.b264 k (by omega) g264
  by_cases g265 : k ≤ 58200
  · exact OMA.b265 k (by omega) g265
  by_cases g266 : k ≤ 58300
  · exact OMA.b266 k (by omega) g266
  by_cases g267 : k ≤ 58400
  · exact OMA.b267 k (by omega) g267
  by_cases g268 : k ≤ 58500
  · exact OMA.b268 k (by omega) g268
  by_cases g269 : k ≤ 58600
  · exact OMA.b269 k (by omega) g269
  by_cases g270 : k ≤ 58700
  · exact OMA.b270 k (by omega) g270
  by_cases g271 : k ≤ 58800
  · exact OMA.b271 k (by omega) g271
  by_cases g272 : k ≤ 58900
  · exact OMA.b272 k (by omega) g272
  by_cases g273 : k ≤ 59000
  · exact OMA.b273 k (by omega) g273
  by_cases g274 : k ≤ 59100
  · exact OMA.b274 k (by omega) g274
  by_cases g275 : k ≤ 59200
  · exact OMA.b275 k (by omega) g275
  by_cases g276 : k ≤ 59300
  · exact OMA.b276 k (by omega) g276
  by_cases g277 : k ≤ 59400
  · exact OMA.b277 k (by omega) g277
  by_cases g278 : k ≤ 59500
  · exact OMA.b278 k (by omega) g278
  exact OMA.b279 k (by omega) h2

theorem OMA.s14 : ∀ k : ℕ, 59601 ≤ k → k ≤ 60000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2 := by
  intro k h1 h2
  by_cases g280 : k ≤ 59700
  · exact OMA.b280 k (by omega) g280
  by_cases g281 : k ≤ 59800
  · exact OMA.b281 k (by omega) g281
  by_cases g282 : k ≤ 59900
  · exact OMA.b282 k (by omega) g282
  exact OMA.b283 k (by omega) h2

theorem OMA.solution : OMA.R_oeis_a307818_R1.H1 := by
  intro k h1 h2
  by_cases g0 : k ≤ 33600
  · exact OMA.s0 k (by omega) g0
  by_cases g1 : k ≤ 35600
  · exact OMA.s1 k (by omega) g1
  by_cases g2 : k ≤ 37600
  · exact OMA.s2 k (by omega) g2
  by_cases g3 : k ≤ 39600
  · exact OMA.s3 k (by omega) g3
  by_cases g4 : k ≤ 41600
  · exact OMA.s4 k (by omega) g4
  by_cases g5 : k ≤ 43600
  · exact OMA.s5 k (by omega) g5
  by_cases g6 : k ≤ 45600
  · exact OMA.s6 k (by omega) g6
  by_cases g7 : k ≤ 47600
  · exact OMA.s7 k (by omega) g7
  by_cases g8 : k ≤ 49600
  · exact OMA.s8 k (by omega) g8
  by_cases g9 : k ≤ 51600
  · exact OMA.s9 k (by omega) g9
  by_cases g10 : k ≤ 53600
  · exact OMA.s10 k (by omega) g10
  by_cases g11 : k ≤ 55600
  · exact OMA.s11 k (by omega) g11
  by_cases g12 : k ≤ 57600
  · exact OMA.s12 k (by omega) g12
  by_cases g13 : k ≤ 59600
  · exact OMA.s13 k (by omega) g13
  exact OMA.s14 k (by omega) h2
