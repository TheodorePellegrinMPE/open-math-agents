import OMAReductions.R_oeis_a047949_R2

-- Step oeis-a047949.R2.H1: hypothesis H1 of reduction oeis-a047949.R2
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 20000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)
-- For each n the least m with n - m and n + m both prime is given; `OMA.W` checks it by norm_num. Blocks of 100, grouped by 20.

/-- A witness `m`, checked by norm_num. -/
theorem OMA.W {n : ℕ} (m : ℕ)
    (h : m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by norm_num) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := ⟨m, h⟩

open OMA in
theorem OMA.b0 : ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 0; exact W 1; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2
  exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0
  exact W 1; exact W 0; exact W 3; exact W 2; exact W 9; exact W 0; exact W 5; exact W 6
  exact W 3; exact W 4; exact W 9; exact W 0; exact W 1; exact W 0; exact W 9; exact W 4
  exact W 3; exact W 6; exact W 5; exact W 0; exact W 9; exact W 2; exact W 3; exact W 0
  exact W 1; exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 5; exact W 12
  exact W 3; exact W 8; exact W 9; exact W 0; exact W 7; exact W 12; exact W 3; exact W 4
  exact W 15; exact W 0; exact W 1; exact W 0; exact W 9; exact W 4; exact W 3; exact W 6
  exact W 5; exact W 0; exact W 15; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0
  exact W 15; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 9; exact W 2
  exact W 15; exact W 0; exact W 5; exact W 12; exact W 3; exact W 14; exact W 9; exact W 0
  exact W 7; exact W 12; exact W 9; exact W 4; exact W 15; exact W 6; exact W 7; exact W 0
  exact W 9; exact W 2; exact W 3

open OMA in
theorem OMA.b1 : ∀ n : ℕ, 101 ≤ n → n ≤ 200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 13; exact W 12; exact W 15
  exact W 10; exact W 9; exact W 12; exact W 7; exact W 18; exact W 9; exact W 14; exact W 15
  exact W 12; exact W 13; exact W 0; exact W 21; exact W 2; exact W 21; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 27; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 10; exact W 15; exact W 6; exact W 5; exact W 6; exact W 33; exact W 10; exact W 9
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 4; exact W 3; exact W 18; exact W 7
  exact W 0; exact W 9; exact W 8; exact W 3; exact W 12; exact W 5; exact W 0; exact W 15
  exact W 2; exact W 15; exact W 0; exact W 5; exact W 12; exact W 3; exact W 8; exact W 9
  exact W 0; exact W 7; exact W 18; exact W 3; exact W 4; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 10; exact W 27; exact W 6; exact W 5; exact W 6; exact W 9
  exact W 8; exact W 9; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 27

open OMA in
theorem OMA.b2 : ∀ n : ℕ, 201 ≤ n → n ≤ 300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 9; exact W 24; exact W 7; exact W 6; exact W 27; exact W 16; exact W 15
  exact W 18; exact W 13; exact W 0; exact W 15; exact W 14; exact W 15; exact W 18; exact W 17
  exact W 6; exact W 21; exact W 8; exact W 9; exact W 30; exact W 11; exact W 0; exact W 27
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 9
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 14; exact W 33; exact W 6; exact W 5; exact W 24; exact W 9
  exact W 8; exact W 21; exact W 0; exact W 11; exact W 24; exact W 3; exact W 14; exact W 15
  exact W 0; exact W 19; exact W 18; exact W 3; exact W 10; exact W 21; exact W 0; exact W 7
  exact W 42; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 15; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 8; exact W 45; exact W 6; exact W 5
  exact W 18; exact W 21; exact W 20; exact W 15; exact W 0; exact W 13; exact W 12; exact W 15
  exact W 14; exact W 15; exact W 18; exact W 7

open OMA in
theorem OMA.b3 : ∀ n : ℕ, 301 ≤ n → n ≤ 400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 9; exact W 10; exact W 27; exact W 12; exact W 25; exact W 0; exact W 39
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 33
  exact W 0; exact W 35; exact W 12; exact W 27; exact W 10; exact W 9; exact W 30; exact W 7
  exact W 12; exact W 33; exact W 10; exact W 21; exact W 18; exact W 17; exact W 0; exact W 15
  exact W 16; exact W 3; exact W 18; exact W 23; exact W 0; exact W 21; exact W 8; exact W 9
  exact W 48; exact W 5; exact W 6; exact W 75; exact W 8; exact W 33; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 5; exact W 18; exact W 3
  exact W 10; exact W 9; exact W 0; exact W 7; exact W 12; exact W 69; exact W 4; exact W 15
  exact W 18; exact W 7; exact W 0; exact W 15; exact W 10; exact W 3; exact W 12; exact W 25
  exact W 0; exact W 15; exact W 8; exact W 3; exact W 24; exact W 5; exact W 0; exact W 21
  exact W 2; exact W 15; exact W 0; exact W 5; exact W 12; exact W 3; exact W 14; exact W 9
  exact W 0; exact W 7; exact W 18; exact W 9; exact W 4; exact W 15; exact W 6; exact W 13
  exact W 0; exact W 45; exact W 2; exact W 21

open OMA in
theorem OMA.b4 : ∀ n : ℕ, 401 ≤ n → n ≤ 500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 19; exact W 6; exact W 15; exact W 4; exact W 27; exact W 24; exact W 11
  exact W 0; exact W 9; exact W 10; exact W 45; exact W 30; exact W 5; exact W 6; exact W 15
  exact W 16; exact W 21; exact W 0; exact W 1; exact W 0; exact W 21; exact W 26; exact W 15
  exact W 6; exact W 5; exact W 6; exact W 39; exact W 10; exact W 9; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 9
  exact W 2; exact W 21; exact W 0; exact W 5; exact W 12; exact W 3; exact W 14; exact W 9
  exact W 0; exact W 7; exact W 12; exact W 9; exact W 4; exact W 33; exact W 6; exact W 7
  exact W 0; exact W 9; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 33; exact W 0; exact W 11; exact W 30; exact W 9; exact W 8; exact W 15
  exact W 6; exact W 13; exact W 12; exact W 15; exact W 10; exact W 21; exact W 0; exact W 19
  exact W 18; exact W 21; exact W 4; exact W 63; exact W 6; exact W 23; exact W 0; exact W 21
  exact W 2; exact W 33; exact W 0; exact W 29; exact W 6; exact W 15; exact W 4; exact W 75
  exact W 6; exact W 11; exact W 0; exact W 9

open OMA in
theorem OMA.b5 : ∀ n : ℕ, 501 ≤ n → n ≤ 600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 18; exact W 3; exact W 16; exact W 69
  exact W 0; exact W 11; exact W 12; exact W 9; exact W 10; exact W 27; exact W 6; exact W 7
  exact W 30; exact W 39; exact W 28; exact W 21; exact W 0; exact W 1; exact W 0; exact W 33
  exact W 16; exact W 87; exact W 36; exact W 19; exact W 42; exact W 27; exact W 10; exact W 9
  exact W 24; exact W 13; exact W 12; exact W 27; exact W 34; exact W 39; exact W 18; exact W 17
  exact W 0; exact W 21; exact W 20; exact W 3; exact W 24; exact W 23; exact W 0; exact W 39
  exact W 8; exact W 27; exact W 42; exact W 5; exact W 54; exact W 33; exact W 8; exact W 15
  exact W 0; exact W 11; exact W 12; exact W 3; exact W 38; exact W 15; exact W 0; exact W 7
  exact W 42; exact W 3; exact W 4; exact W 45; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 4; exact W 3; exact W 12; exact W 55; exact W 0; exact W 9; exact W 8; exact W 33
  exact W 12; exact W 5; exact W 36; exact W 15; exact W 8; exact W 15; exact W 0; exact W 11
  exact W 12; exact W 3; exact W 22; exact W 15; exact W 0; exact W 7; exact W 18; exact W 3
  exact W 4; exact W 21; exact W 0; exact W 1

open OMA in
theorem OMA.b6 : ∀ n : ℕ, 601 ≤ n → n ≤ 700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 15; exact W 4; exact W 3; exact W 12; exact W 7; exact W 0; exact W 9
  exact W 8; exact W 3; exact W 42; exact W 5; exact W 0; exact W 27; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 20; exact W 9; exact W 24; exact W 7
  exact W 6; exact W 27; exact W 14; exact W 15; exact W 12; exact W 11; exact W 0; exact W 15
  exact W 14; exact W 27; exact W 18; exact W 5; exact W 6; exact W 21; exact W 8; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 5
  exact W 42; exact W 3; exact W 8; exact W 9; exact W 0; exact W 7; exact W 36; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 15; exact W 10; exact W 45
  exact W 12; exact W 7; exact W 6; exact W 9; exact W 8; exact W 39; exact W 12; exact W 11
  exact W 0; exact W 27; exact W 2; exact W 15; exact W 0; exact W 5; exact W 48; exact W 3
  exact W 20; exact W 9; exact W 0; exact W 7; exact W 24; exact W 33; exact W 4; exact W 45
  exact W 12; exact W 29; exact W 0; exact W 9; exact W 16; exact W 33; exact W 48; exact W 5
  exact W 36; exact W 21; exact W 40; exact W 9

open OMA in
theorem OMA.b7 : ∀ n : ℕ, 701 ≤ n → n ≤ 800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 25; exact W 30; exact W 57; exact W 4; exact W 33; exact W 54; exact W 25
  exact W 0; exact W 9; exact W 28; exact W 21; exact W 30; exact W 5; exact W 24; exact W 57
  exact W 16; exact W 9; exact W 0; exact W 19; exact W 12; exact W 21; exact W 4; exact W 15
  exact W 48; exact W 7; exact W 0; exact W 45; exact W 10; exact W 3; exact W 12; exact W 41
  exact W 0; exact W 75; exact W 8; exact W 3; exact W 36; exact W 5; exact W 0; exact W 21
  exact W 2; exact W 9; exact W 0; exact W 17; exact W 6; exact W 27; exact W 4; exact W 9
  exact W 48; exact W 7; exact W 0; exact W 9; exact W 20; exact W 3; exact W 54; exact W 5
  exact W 0; exact W 15; exact W 2; exact W 9; exact W 0; exact W 11; exact W 6; exact W 45
  exact W 4; exact W 57; exact W 6; exact W 29; exact W 0; exact W 27; exact W 2; exact W 15
  exact W 0; exact W 13; exact W 36; exact W 33; exact W 20; exact W 9; exact W 18; exact W 7
  exact W 30; exact W 39; exact W 14; exact W 27; exact W 12; exact W 25; exact W 0; exact W 69
  exact W 20; exact W 21; exact W 18; exact W 5; exact W 36; exact W 33; exact W 26; exact W 27
  exact W 0; exact W 11; exact W 12; exact W 27

open OMA in
theorem OMA.b8 : ∀ n : ℕ, 801 ≤ n → n ≤ 900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 28; exact W 51; exact W 6; exact W 7; exact W 18; exact W 33; exact W 20; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 16; exact W 45; exact W 6; exact W 5
  exact W 6; exact W 9; exact W 8; exact W 9; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 9; exact W 8; exact W 21
  exact W 6; exact W 5; exact W 24; exact W 27; exact W 16; exact W 15; exact W 0; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 15; exact W 18; exact W 7; exact W 36; exact W 9
  exact W 10; exact W 27; exact W 12; exact W 25; exact W 0; exact W 27; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 75; exact W 0; exact W 43
  exact W 12; exact W 45; exact W 10; exact W 9; exact W 12; exact W 7; exact W 12; exact W 9
  exact W 10; exact W 45; exact W 12; exact W 53; exact W 0; exact W 51; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 33; exact W 0; exact W 31
  exact W 30; exact W 51; exact W 28; exact W 15; exact W 36; exact W 13; exact W 12; exact W 15
  exact W 10; exact W 21; exact W 12; exact W 19

open OMA in
theorem OMA.b9 : ∀ n : ℕ, 901 ≤ n → n ≤ 1000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 39; exact W 16; exact W 93; exact W 24; exact W 23; exact W 0; exact W 21
  exact W 2; exact W 27; exact W 0; exact W 25; exact W 6; exact W 27; exact W 4; exact W 93
  exact W 30; exact W 11; exact W 0; exact W 9; exact W 62; exact W 15; exact W 60; exact W 5
  exact W 42; exact W 15; exact W 20; exact W 9; exact W 0; exact W 11; exact W 78; exact W 21
  exact W 4; exact W 57; exact W 6; exact W 17; exact W 0; exact W 9; exact W 2; exact W 57
  exact W 0; exact W 5; exact W 24; exact W 3; exact W 8; exact W 63; exact W 0; exact W 19
  exact W 42; exact W 3; exact W 32; exact W 15; exact W 0; exact W 13; exact W 36; exact W 15
  exact W 10; exact W 39; exact W 12; exact W 7; exact W 78; exact W 9; exact W 34; exact W 27
  exact W 12; exact W 25; exact W 0; exact W 15; exact W 2; exact W 51; exact W 0; exact W 5
  exact W 36; exact W 3; exact W 8; exact W 57; exact W 0; exact W 31; exact W 12; exact W 3
  exact W 10; exact W 15; exact W 0; exact W 7; exact W 48; exact W 33; exact W 4; exact W 21
  exact W 42; exact W 7; exact W 0; exact W 21; exact W 16; exact W 3; exact W 18; exact W 13
  exact W 0; exact W 15; exact W 22; exact W 9

open OMA in
theorem OMA.b10 : ∀ n : ℕ, 1001 ≤ n → n ≤ 1100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 11; exact W 6; exact W 27; exact W 8; exact W 15; exact W 24; exact W 11
  exact W 0; exact W 39; exact W 2; exact W 21; exact W 0; exact W 5; exact W 6; exact W 3
  exact W 4; exact W 21; exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 15
  exact W 6; exact W 5; exact W 6; exact W 75; exact W 10; exact W 9; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 4; exact W 3; exact W 24; exact W 25; exact W 0; exact W 9
  exact W 8; exact W 9; exact W 60; exact W 5; exact W 6; exact W 15; exact W 14; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 39; exact W 34; exact W 15; exact W 6; exact W 5
  exact W 6; exact W 39; exact W 10; exact W 9; exact W 0; exact W 1; exact W 0; exact W 33
  exact W 4; exact W 3; exact W 36; exact W 19; exact W 0; exact W 21; exact W 20; exact W 21
  exact W 24; exact W 13; exact W 12; exact W 15; exact W 14; exact W 9; exact W 18; exact W 11
  exact W 12; exact W 21; exact W 14; exact W 33; exact W 24; exact W 17; exact W 0; exact W 75
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 27
  exact W 0; exact W 5; exact W 30; exact W 3

open OMA in
theorem OMA.b11 : ∀ n : ℕ, 1101 ≤ n → n ≤ 1200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 8; exact W 15; exact W 0; exact W 13; exact W 12; exact W 3; exact W 10; exact W 15
  exact W 0; exact W 7; exact W 18; exact W 51; exact W 4; exact W 117; exact W 66; exact W 7
  exact W 0; exact W 69; exact W 10; exact W 3; exact W 30; exact W 29; exact W 0; exact W 27
  exact W 28; exact W 3; exact W 24; exact W 25; exact W 0; exact W 21; exact W 22; exact W 39
  exact W 30; exact W 17; exact W 18; exact W 27; exact W 14; exact W 15; exact W 42; exact W 11
  exact W 12; exact W 39; exact W 20; exact W 27; exact W 36; exact W 17; exact W 24; exact W 39
  exact W 32; exact W 21; exact W 0; exact W 1; exact W 0; exact W 63; exact W 26; exact W 93
  exact W 6; exact W 5; exact W 42; exact W 57; exact W 10; exact W 9; exact W 0; exact W 67
  exact W 36; exact W 15; exact W 4; exact W 45; exact W 18; exact W 17; exact W 0; exact W 9
  exact W 20; exact W 57; exact W 12; exact W 5; exact W 24; exact W 15; exact W 8; exact W 51
  exact W 0; exact W 11; exact W 30; exact W 3; exact W 32; exact W 15; exact W 0; exact W 25
  exact W 60; exact W 3; exact W 10; exact W 21; exact W 0; exact W 7; exact W 42; exact W 33
  exact W 4; exact W 81; exact W 18; exact W 13

open OMA in
theorem OMA.b12 : ∀ n : ℕ, 1201 ≤ n → n ≤ 1300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 15; exact W 10; exact W 33; exact W 12; exact W 25; exact W 6; exact W 15
  exact W 8; exact W 39; exact W 18; exact W 11; exact W 0; exact W 63; exact W 2; exact W 15
  exact W 0; exact W 5; exact W 18; exact W 3; exact W 8; exact W 9; exact W 0; exact W 7
  exact W 12; exact W 3; exact W 4; exact W 75; exact W 0; exact W 1; exact W 0; exact W 45
  exact W 4; exact W 3; exact W 42; exact W 13; exact W 0; exact W 21; exact W 10; exact W 9
  exact W 18; exact W 41; exact W 6; exact W 15; exact W 14; exact W 33; exact W 30; exact W 11
  exact W 0; exact W 27; exact W 28; exact W 39; exact W 24; exact W 5; exact W 24; exact W 27
  exact W 20; exact W 21; exact W 0; exact W 23; exact W 30; exact W 39; exact W 14; exact W 15
  exact W 36; exact W 17; exact W 30; exact W 9; exact W 10; exact W 21; exact W 12; exact W 35
  exact W 24; exact W 15; exact W 16; exact W 27; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 45; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 9
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 4; exact W 3; exact W 6; exact W 5
  exact W 0; exact W 9; exact W 2; exact W 3

open OMA in
theorem OMA.b13 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 11
  exact W 12; exact W 9; exact W 8; exact W 9; exact W 6; exact W 7; exact W 12; exact W 57
  exact W 10; exact W 81; exact W 0; exact W 1; exact W 0; exact W 39; exact W 4; exact W 3
  exact W 36; exact W 35; exact W 0; exact W 39; exact W 32; exact W 51; exact W 30; exact W 29
  exact W 96; exact W 27; exact W 32; exact W 45; exact W 30; exact W 35; exact W 42; exact W 21
  exact W 20; exact W 39; exact W 24; exact W 17; exact W 54; exact W 27; exact W 20; exact W 51
  exact W 60; exact W 23; exact W 30; exact W 75; exact W 46; exact W 27; exact W 54; exact W 53
  exact W 66; exact W 51; exact W 40; exact W 39; exact W 0; exact W 61; exact W 36; exact W 3
  exact W 44; exact W 63; exact W 0; exact W 41; exact W 78; exact W 3; exact W 10; exact W 51
  exact W 0; exact W 7; exact W 48; exact W 57; exact W 4; exact W 51; exact W 60; exact W 19
  exact W 0; exact W 99; exact W 16; exact W 63; exact W 24; exact W 13; exact W 60; exact W 21
  exact W 62; exact W 9; exact W 18; exact W 31; exact W 66; exact W 33; exact W 14; exact W 75
  exact W 30; exact W 25; exact W 0; exact W 27

open OMA in
theorem OMA.b14 : ∀ n : ℕ, 1401 ≤ n → n ≤ 1500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 28; exact W 21; exact W 30; exact W 5; exact W 24; exact W 33; exact W 26; exact W 81
  exact W 0; exact W 29; exact W 12; exact W 39; exact W 14; exact W 15; exact W 96; exact W 7
  exact W 36; exact W 9; exact W 10; exact W 39; exact W 12; exact W 49; exact W 0; exact W 15
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 51
  exact W 0; exact W 5; exact W 12; exact W 3; exact W 10; exact W 9; exact W 0; exact W 7
  exact W 12; exact W 9; exact W 4; exact W 15; exact W 6; exact W 7; exact W 0; exact W 39
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 27; exact W 4; exact W 3
  exact W 24; exact W 25; exact W 0; exact W 21; exact W 10; exact W 9; exact W 24; exact W 17
  exact W 6; exact W 15; exact W 14; exact W 15; exact W 18; exact W 11; exact W 0; exact W 21
  exact W 14; exact W 15; exact W 24; exact W 5; exact W 6; exact W 45; exact W 8; exact W 9
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 39; exact W 0; exact W 5; exact W 36; exact W 3
  exact W 14; exact W 45; exact W 0; exact W 11

open OMA in
theorem OMA.b15 : ∀ n : ℕ, 1501 ≤ n → n ≤ 1600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 9; exact W 20; exact W 45; exact W 6; exact W 17; exact W 24; exact W 15
  exact W 22; exact W 21; exact W 0; exact W 19; exact W 30; exact W 87; exact W 16; exact W 27
  exact W 6; exact W 25; exact W 30; exact W 33; exact W 10; exact W 75; exact W 0; exact W 25
  exact W 42; exact W 27; exact W 4; exact W 39; exact W 30; exact W 19; exact W 0; exact W 21
  exact W 10; exact W 45; exact W 24; exact W 13; exact W 6; exact W 15; exact W 28; exact W 9
  exact W 18; exact W 11; exact W 0; exact W 57; exact W 14; exact W 3; exact W 24; exact W 5
  exact W 0; exact W 51; exact W 2; exact W 69; exact W 0; exact W 5; exact W 12; exact W 3
  exact W 14; exact W 9; exact W 0; exact W 7; exact W 18; exact W 9; exact W 4; exact W 15
  exact W 6; exact W 13; exact W 0; exact W 15; exact W 2; exact W 27; exact W 0; exact W 29
  exact W 6; exact W 63; exact W 4; exact W 33; exact W 6; exact W 19; exact W 0; exact W 21
  exact W 2; exact W 15; exact W 0; exact W 13; exact W 36; exact W 15; exact W 20; exact W 9
  exact W 18; exact W 7; exact W 102; exact W 9; exact W 14; exact W 15; exact W 12; exact W 13
  exact W 0; exact W 15; exact W 2; exact W 21

open OMA in
theorem OMA.b16 : ∀ n : ℕ, 1601 ≤ n → n ≤ 1700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 57; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 5; exact W 6; exact W 3
  exact W 4; exact W 9; exact W 0; exact W 1; exact W 0; exact W 15; exact W 4; exact W 3
  exact W 12; exact W 43; exact W 0; exact W 9; exact W 8; exact W 33; exact W 78; exact W 5
  exact W 24; exact W 33; exact W 22; exact W 27; exact W 0; exact W 19; exact W 18; exact W 27
  exact W 22; exact W 15; exact W 24; exact W 23; exact W 18; exact W 63; exact W 10; exact W 21
  exact W 48; exact W 13; exact W 42; exact W 15; exact W 16; exact W 45; exact W 42; exact W 37
  exact W 0; exact W 39; exact W 38; exact W 3; exact W 48; exact W 5; exact W 0; exact W 45
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 51; exact W 50; exact W 51
  exact W 36; exact W 47; exact W 18; exact W 57; exact W 20; exact W 15; exact W 42; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 15; exact W 48; exact W 23; exact W 60; exact W 21
  exact W 20; exact W 33; exact W 120; exact W 29; exact W 0; exact W 27; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 33

open OMA in
theorem OMA.b17 : ∀ n : ℕ, 1701 ≤ n → n ≤ 1800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 8; exact W 39; exact W 6; exact W 5; exact W 36; exact W 105; exact W 14; exact W 15
  exact W 0; exact W 11; exact W 12; exact W 75; exact W 20; exact W 45; exact W 6; exact W 7
  exact W 24; exact W 105; exact W 22; exact W 21; exact W 0; exact W 1; exact W 0; exact W 87
  exact W 16; exact W 27; exact W 6; exact W 5; exact W 30; exact W 93; exact W 10; exact W 9
  exact W 0; exact W 13; exact W 12; exact W 135; exact W 4; exact W 15; exact W 72; exact W 7
  exact W 0; exact W 45; exact W 10; exact W 3; exact W 78; exact W 13; exact W 0; exact W 39
  exact W 28; exact W 3; exact W 138; exact W 31; exact W 0; exact W 33; exact W 22; exact W 3
  exact W 90; exact W 25; exact W 0; exact W 27; exact W 28; exact W 15; exact W 126; exact W 23
  exact W 12; exact W 45; exact W 20; exact W 9; exact W 102; exact W 17; exact W 12; exact W 39
  exact W 14; exact W 15; exact W 138; exact W 35; exact W 0; exact W 45; exact W 32; exact W 3
  exact W 168; exact W 5; exact W 0; exact W 63; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 57; exact W 32; exact W 9; exact W 84; exact W 7; exact W 6; exact W 75
  exact W 14; exact W 75; exact W 12; exact W 11

open OMA in
theorem OMA.b18 : ∀ n : ℕ, 1801 ≤ n → n ≤ 1900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 69; exact W 20; exact W 27; exact W 18; exact W 5; exact W 24; exact W 99
  exact W 22; exact W 21; exact W 0; exact W 11; exact W 54; exact W 93; exact W 32; exact W 15
  exact W 6; exact W 29; exact W 42; exact W 87; exact W 10; exact W 39; exact W 0; exact W 23
  exact W 36; exact W 105; exact W 4; exact W 39; exact W 18; exact W 41; exact W 0; exact W 45
  exact W 44; exact W 33; exact W 12; exact W 25; exact W 36; exact W 51; exact W 8; exact W 39
  exact W 30; exact W 19; exact W 90; exact W 33; exact W 22; exact W 15; exact W 0; exact W 25
  exact W 18; exact W 27; exact W 20; exact W 21; exact W 120; exact W 7; exact W 24; exact W 33
  exact W 10; exact W 75; exact W 12; exact W 13; exact W 0; exact W 15; exact W 16; exact W 3
  exact W 42; exact W 5; exact W 0; exact W 21; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 8; exact W 51; exact W 6; exact W 5; exact W 102; exact W 15; exact W 14; exact W 99
  exact W 0; exact W 11; exact W 60; exact W 15; exact W 14; exact W 93; exact W 6; exact W 17
  exact W 36; exact W 9; exact W 32; exact W 33

open OMA in
theorem OMA.b19 : ∀ n : ℕ, 1901 ≤ n → n ≤ 2000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 29; exact W 30; exact W 3; exact W 26; exact W 27; exact W 0; exact W 41
  exact W 42; exact W 3; exact W 22; exact W 39; exact W 0; exact W 35; exact W 36; exact W 15
  exact W 16; exact W 135; exact W 12; exact W 13; exact W 90; exact W 9; exact W 10; exact W 63
  exact W 24; exact W 25; exact W 60; exact W 21; exact W 22; exact W 57; exact W 0; exact W 1
  exact W 0; exact W 45; exact W 58; exact W 57; exact W 36; exact W 49; exact W 60; exact W 9
  exact W 8; exact W 9; exact W 30; exact W 43; exact W 66; exact W 33; exact W 40; exact W 69
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 20; exact W 75; exact W 24; exact W 23
  exact W 96; exact W 45; exact W 28; exact W 27; exact W 12; exact W 11; exact W 30; exact W 15
  exact W 14; exact W 33; exact W 36; exact W 19; exact W 18; exact W 57; exact W 22; exact W 21
  exact W 0; exact W 23; exact W 24; exact W 3; exact W 26; exact W 105; exact W 0; exact W 7
  exact W 30; exact W 81; exact W 4; exact W 33; exact W 12; exact W 7; exact W 0; exact W 9
  exact W 10; exact W 3; exact W 12; exact W 5; exact W 0; exact W 45; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 3

open OMA in
theorem OMA.b20 : ∀ n : ℕ, 2001 ≤ n → n ≤ 2100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 9; exact W 0; exact W 7; exact W 6; exact W 33; exact W 4; exact W 9
  exact W 30; exact W 7; exact W 0; exact W 15; exact W 14; exact W 3; exact W 12; exact W 13
  exact W 0; exact W 21; exact W 8; exact W 9; exact W 18; exact W 5; exact W 6; exact W 45
  exact W 14; exact W 27; exact W 0; exact W 1; exact W 0; exact W 33; exact W 32; exact W 21
  exact W 6; exact W 5; exact W 18; exact W 33; exact W 26; exact W 45; exact W 0; exact W 13
  exact W 12; exact W 39; exact W 26; exact W 45; exact W 18; exact W 7; exact W 36; exact W 21
  exact W 20; exact W 33; exact W 12; exact W 35; exact W 0; exact W 15; exact W 26; exact W 27
  exact W 30; exact W 5; exact W 30; exact W 21; exact W 8; exact W 51; exact W 0; exact W 25
  exact W 48; exact W 3; exact W 14; exact W 15; exact W 0; exact W 17; exact W 18; exact W 9
  exact W 10; exact W 57; exact W 6; exact W 7; exact W 60; exact W 9; exact W 10; exact W 51
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 8; exact W 39; exact W 6; exact W 5; exact W 42; exact W 15
  exact W 14; exact W 15; exact W 0; exact W 11

open OMA in
theorem OMA.b21 : ∀ n : ℕ, 2101 ≤ n → n ≤ 2200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 39; exact W 34; exact W 75; exact W 6; exact W 7; exact W 24; exact W 21
  exact W 20; exact W 21; exact W 0; exact W 1; exact W 0; exact W 15; exact W 16; exact W 27
  exact W 36; exact W 19; exact W 102; exact W 9; exact W 8; exact W 9; exact W 84; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 15; exact W 0; exact W 1; exact W 0; exact W 21
  exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 69; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 63; exact W 8; exact W 15; exact W 6; exact W 5
  exact W 12; exact W 63; exact W 10; exact W 9; exact W 0; exact W 25; exact W 24; exact W 57
  exact W 4; exact W 21; exact W 48; exact W 19; exact W 0; exact W 51; exact W 50; exact W 75
  exact W 78; exact W 13; exact W 36; exact W 39; exact W 38; exact W 9; exact W 42; exact W 31
  exact W 30; exact W 33; exact W 32; exact W 45; exact W 36; exact W 25; exact W 0; exact W 27
  exact W 40; exact W 21; exact W 30; exact W 23; exact W 54; exact W 57; exact W 26; exact W 51
  exact W 48; exact W 47; exact W 12; exact W 51; exact W 14; exact W 57; exact W 42; exact W 17
  exact W 54; exact W 45; exact W 38; exact W 21

open OMA in
theorem OMA.b22 : ∀ n : ℕ, 2201 ≤ n → n ≤ 2300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 72; exact W 41; exact W 0; exact W 63; exact W 2; exact W 45; exact W 0; exact W 5
  exact W 30; exact W 3; exact W 32; exact W 9; exact W 0; exact W 7; exact W 36; exact W 117
  exact W 4; exact W 75; exact W 78; exact W 17; exact W 0; exact W 15; exact W 16; exact W 45
  exact W 12; exact W 13; exact W 24; exact W 15; exact W 8; exact W 9; exact W 78; exact W 11
  exact W 54; exact W 105; exact W 32; exact W 15; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 39; exact W 0; exact W 7; exact W 6; exact W 93; exact W 4; exact W 45
  exact W 108; exact W 37; exact W 0; exact W 15; exact W 14; exact W 15; exact W 12; exact W 13
  exact W 36; exact W 15; exact W 8; exact W 9; exact W 48; exact W 11; exact W 24; exact W 135
  exact W 22; exact W 15; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 21
  exact W 0; exact W 7; exact W 6; exact W 33; exact W 4; exact W 9; exact W 72; exact W 7
  exact W 0; exact W 15; exact W 10; exact W 3; exact W 12; exact W 47; exact W 0; exact W 21
  exact W 8; exact W 3; exact W 18; exact W 5; exact W 0; exact W 57; exact W 2; exact W 15
  exact W 0; exact W 11; exact W 12; exact W 33

open OMA in
theorem OMA.b23 : ∀ n : ℕ, 2301 ≤ n → n ≤ 2400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 8; exact W 9; exact W 6; exact W 7; exact W 36; exact W 33; exact W 26; exact W 39
  exact W 0; exact W 1; exact W 0; exact W 39; exact W 20; exact W 27; exact W 18; exact W 23
  exact W 24; exact W 21; exact W 22; exact W 27; exact W 12; exact W 11; exact W 54; exact W 15
  exact W 14; exact W 15; exact W 30; exact W 19; exact W 18; exact W 21; exact W 20; exact W 39
  exact W 0; exact W 23; exact W 42; exact W 3; exact W 4; exact W 45; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 9
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 84; exact W 3; exact W 16; exact W 15
  exact W 0; exact W 19; exact W 12; exact W 21; exact W 10; exact W 15; exact W 30; exact W 7
  exact W 18; exact W 15; exact W 10; exact W 21; exact W 12; exact W 13; exact W 0; exact W 21
  exact W 16; exact W 3; exact W 18; exact W 5; exact W 0; exact W 21; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 4; exact W 3; exact W 6; exact W 5
  exact W 0; exact W 9; exact W 2; exact W 45; exact W 0; exact W 5; exact W 108; exact W 3
  exact W 14; exact W 105; exact W 0; exact W 11

open OMA in
theorem OMA.b24 : ∀ n : ℕ, 2401 ≤ n → n ≤ 2500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 120; exact W 9; exact W 14; exact W 33; exact W 6; exact W 17; exact W 30; exact W 9
  exact W 28; exact W 27; exact W 0; exact W 29; exact W 24; exact W 3; exact W 22; exact W 105
  exact W 0; exact W 19; exact W 48; exact W 3; exact W 38; exact W 45; exact W 0; exact W 13
  exact W 42; exact W 15; exact W 10; exact W 39; exact W 12; exact W 7; exact W 42; exact W 9
  exact W 34; exact W 87; exact W 12; exact W 37; exact W 0; exact W 21; exact W 2; exact W 63
  exact W 0; exact W 5; exact W 60; exact W 3; exact W 22; exact W 57; exact W 0; exact W 11
  exact W 72; exact W 9; exact W 52; exact W 15; exact W 6; exact W 13; exact W 18; exact W 75
  exact W 10; exact W 81; exact W 0; exact W 13; exact W 78; exact W 15; exact W 4; exact W 75
  exact W 66; exact W 7; exact W 0; exact W 9; exact W 52; exact W 3; exact W 60; exact W 5
  exact W 0; exact W 57; exact W 2; exact W 183; exact W 0; exact W 61; exact W 42; exact W 63
  exact W 22; exact W 111; exact W 60; exact W 37; exact W 18; exact W 45; exact W 64; exact W 15
  exact W 42; exact W 13; exact W 102; exact W 51; exact W 46; exact W 27; exact W 36; exact W 55
  exact W 24; exact W 51; exact W 22; exact W 117

open OMA in
theorem OMA.b25 : ∀ n : ℕ, 2501 ≤ n → n ≤ 2600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 29; exact W 0; exact W 27; exact W 38; exact W 33; exact W 84; exact W 31
  exact W 42; exact W 33; exact W 38; exact W 9; exact W 36; exact W 37; exact W 42; exact W 75
  exact W 14; exact W 129; exact W 60; exact W 73; exact W 0; exact W 99; exact W 20; exact W 135
  exact W 66; exact W 5; exact W 24; exact W 51; exact W 62; exact W 9; exact W 0; exact W 11
  exact W 60; exact W 57; exact W 4; exact W 15; exact W 6; exact W 71; exact W 0; exact W 9
  exact W 2; exact W 75; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 9
  exact W 0; exact W 1; exact W 0; exact W 105; exact W 4; exact W 3; exact W 24; exact W 35
  exact W 0; exact W 99; exact W 20; exact W 57; exact W 18; exact W 31; exact W 96; exact W 15
  exact W 14; exact W 27; exact W 24; exact W 11; exact W 48; exact W 21; exact W 20; exact W 21
  exact W 114; exact W 17; exact W 18; exact W 33; exact W 56; exact W 39; exact W 0; exact W 29
  exact W 78; exact W 39; exact W 26; exact W 33; exact W 6; exact W 7; exact W 30; exact W 45
  exact W 32; exact W 69; exact W 0; exact W 1; exact W 0; exact W 15; exact W 38; exact W 75
  exact W 66; exact W 19; exact W 48; exact W 9

open OMA in
theorem OMA.b26 : ∀ n : ℕ, 2601 ≤ n → n ≤ 2700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 8; exact W 45; exact W 54; exact W 13; exact W 12; exact W 15; exact W 14; exact W 51
  exact W 0; exact W 53; exact W 60; exact W 21; exact W 4; exact W 57; exact W 6; exact W 67
  exact W 0; exact W 39; exact W 2; exact W 27; exact W 0; exact W 65; exact W 66; exact W 33
  exact W 8; exact W 33; exact W 6; exact W 19; exact W 78; exact W 81; exact W 40; exact W 15
  exact W 0; exact W 13; exact W 42; exact W 27; exact W 20; exact W 21; exact W 18; exact W 7
  exact W 48; exact W 21; exact W 34; exact W 27; exact W 12; exact W 13; exact W 0; exact W 15
  exact W 28; exact W 33; exact W 42; exact W 5; exact W 6; exact W 33; exact W 8; exact W 63
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 7
  exact W 6; exact W 33; exact W 4; exact W 9; exact W 60; exact W 7; exact W 0; exact W 15
  exact W 10; exact W 3; exact W 12; exact W 13; exact W 0; exact W 15; exact W 8; exact W 3
  exact W 18; exact W 5; exact W 0; exact W 27; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 15; exact W 0; exact W 5; exact W 12; exact W 3
  exact W 10; exact W 9; exact W 0; exact W 7

open OMA in
theorem OMA.b27 : ∀ n : ℕ, 2701 ≤ n → n ≤ 2800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 9; exact W 4; exact W 15; exact W 6; exact W 7; exact W 0; exact W 21
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 15; exact W 4; exact W 3
  exact W 24; exact W 11; exact W 0; exact W 9; exact W 8; exact W 9; exact W 30; exact W 5
  exact W 6; exact W 15; exact W 14; exact W 21; exact W 0; exact W 1; exact W 0; exact W 21
  exact W 20; exact W 15; exact W 6; exact W 5; exact W 30; exact W 39; exact W 10; exact W 9
  exact W 0; exact W 11; exact W 24; exact W 33; exact W 4; exact W 57; exact W 6; exact W 19
  exact W 0; exact W 39; exact W 2; exact W 39; exact W 0; exact W 13; exact W 36; exact W 45
  exact W 44; exact W 9; exact W 18; exact W 7; exact W 30; exact W 75; exact W 14; exact W 33
  exact W 12; exact W 25; exact W 0; exact W 69; exact W 20; exact W 21; exact W 18; exact W 5
  exact W 24; exact W 45; exact W 22; exact W 27; exact W 0; exact W 11; exact W 12; exact W 39
  exact W 52; exact W 15; exact W 6; exact W 7; exact W 18; exact W 33; exact W 10; exact W 69
  exact W 0; exact W 1; exact W 0; exact W 51; exact W 4; exact W 3; exact W 6; exact W 5
  exact W 0; exact W 21; exact W 2; exact W 3

open OMA in
theorem OMA.b28 : ∀ n : ℕ, 2801 ≤ n → n ≤ 2900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 14; exact W 147; exact W 30; exact W 11
  exact W 42; exact W 9; exact W 8; exact W 21; exact W 24; exact W 23; exact W 18; exact W 27
  exact W 16; exact W 15; exact W 0; exact W 17; exact W 30; exact W 21; exact W 20; exact W 27
  exact W 36; exact W 7; exact W 24; exact W 9; exact W 28; exact W 27; exact W 12; exact W 29
  exact W 0; exact W 45; exact W 2; exact W 117; exact W 0; exact W 5; exact W 48; exact W 3
  exact W 38; exact W 9; exact W 0; exact W 7; exact W 12; exact W 57; exact W 4; exact W 171
  exact W 12; exact W 7; exact W 0; exact W 9; exact W 34; exact W 3; exact W 54; exact W 5
  exact W 0; exact W 21; exact W 2; exact W 27; exact W 0; exact W 25; exact W 156; exact W 45
  exact W 14; exact W 135; exact W 30; exact W 11; exact W 18; exact W 9; exact W 38; exact W 15
  exact W 30; exact W 13; exact W 42; exact W 33; exact W 20; exact W 75; exact W 0; exact W 23
  exact W 90; exact W 21; exact W 4; exact W 33; exact W 24; exact W 53; exact W 0; exact W 9
  exact W 28; exact W 159; exact W 12; exact W 5; exact W 60; exact W 15; exact W 8; exact W 105
  exact W 0; exact W 11; exact W 102; exact W 3

open OMA in
theorem OMA.b29 : ∀ n : ℕ, 2901 ≤ n → n ≤ 3000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 68; exact W 15; exact W 0; exact W 53; exact W 48; exact W 3; exact W 10; exact W 111
  exact W 0; exact W 7; exact W 60; exact W 15; exact W 4; exact W 57; exact W 12; exact W 37
  exact W 0; exact W 9; exact W 82; exact W 33; exact W 18; exact W 5; exact W 126; exact W 15
  exact W 28; exact W 75; exact W 0; exact W 11; exact W 42; exact W 27; exact W 22; exact W 129
  exact W 6; exact W 37; exact W 18; exact W 27; exact W 20; exact W 81; exact W 0; exact W 13
  exact W 108; exact W 15; exact W 26; exact W 27; exact W 18; exact W 7; exact W 90; exact W 9
  exact W 22; exact W 99; exact W 12; exact W 49; exact W 0; exact W 15; exact W 2; exact W 105
  exact W 0; exact W 5; exact W 42; exact W 3; exact W 8; exact W 9; exact W 0; exact W 7
  exact W 114; exact W 3; exact W 4; exact W 51; exact W 0; exact W 1; exact W 0; exact W 69
  exact W 46; exact W 87; exact W 36; exact W 23; exact W 24; exact W 21; exact W 22; exact W 129
  exact W 18; exact W 19; exact W 66; exact W 15; exact W 14; exact W 15; exact W 24; exact W 31
  exact W 72; exact W 21; exact W 20; exact W 75; exact W 30; exact W 25; exact W 24; exact W 27
  exact W 26; exact W 81; exact W 0; exact W 1

open OMA in
theorem OMA.b30 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 39; exact W 34; exact W 33; exact W 6; exact W 5; exact W 54; exact W 81
  exact W 10; exact W 9; exact W 0; exact W 11; exact W 96; exact W 75; exact W 4; exact W 45
  exact W 6; exact W 19; exact W 0; exact W 21; exact W 2; exact W 165; exact W 0; exact W 13
  exact W 24; exact W 15; exact W 56; exact W 9; exact W 60; exact W 7; exact W 30; exact W 9
  exact W 34; exact W 15; exact W 132; exact W 13; exact W 0; exact W 81; exact W 2; exact W 21
  exact W 0; exact W 19; exact W 6; exact W 45; exact W 4; exact W 75; exact W 36; exact W 121
  exact W 0; exact W 39; exact W 10; exact W 15; exact W 30; exact W 13; exact W 6; exact W 33
  exact W 130; exact W 9; exact W 60; exact W 19; exact W 0; exact W 21; exact W 26; exact W 3
  exact W 24; exact W 17; exact W 0; exact W 69; exact W 20; exact W 9; exact W 48; exact W 11
  exact W 6; exact W 63; exact W 8; exact W 105; exact W 114; exact W 11; exact W 0; exact W 39
  exact W 2; exact W 81; exact W 0; exact W 5; exact W 24; exact W 3; exact W 50; exact W 21
  exact W 0; exact W 29; exact W 30; exact W 129; exact W 26; exact W 15; exact W 72; exact W 13
  exact W 210; exact W 159; exact W 10; exact W 21

open OMA in
theorem OMA.b31 : ∀ n : ℕ, 3101 ≤ n → n ≤ 3200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 19; exact W 66; exact W 15; exact W 16; exact W 57; exact W 84; exact W 29
  exact W 0; exact W 27; exact W 70; exact W 51; exact W 24; exact W 5; exact W 6; exact W 75
  exact W 50; exact W 51; exact W 0; exact W 1; exact W 0; exact W 81; exact W 14; exact W 45
  exact W 42; exact W 37; exact W 60; exact W 9; exact W 8; exact W 51; exact W 90; exact W 49
  exact W 54; exact W 123; exact W 46; exact W 27; exact W 0; exact W 29; exact W 30; exact W 51
  exact W 22; exact W 21; exact W 24; exact W 23; exact W 24; exact W 57; exact W 106; exact W 39
  exact W 60; exact W 13; exact W 30; exact W 15; exact W 16; exact W 33; exact W 36; exact W 35
  exact W 96; exact W 189; exact W 22; exact W 93; exact W 42; exact W 25; exact W 0; exact W 27
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 33; exact W 50; exact W 9
  exact W 36; exact W 7; exact W 6; exact W 153; exact W 10; exact W 9; exact W 12; exact W 11
  exact W 0; exact W 141; exact W 20; exact W 3; exact W 18; exact W 5; exact W 0; exact W 21
  exact W 2; exact W 27; exact W 0; exact W 11; exact W 24; exact W 27; exact W 8; exact W 33
  exact W 6; exact W 11; exact W 18; exact W 9

open OMA in
theorem OMA.b32 : ∀ n : ℕ, 3201 ≤ n → n ≤ 3300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 15; exact W 0; exact W 13; exact W 24; exact W 3; exact W 44; exact W 21
  exact W 0; exact W 7; exact W 42; exact W 9; exact W 4; exact W 45; exact W 6; exact W 13
  exact W 0; exact W 81; exact W 2; exact W 33; exact W 0; exact W 31; exact W 6; exact W 33
  exact W 4; exact W 45; exact W 24; exact W 25; exact W 0; exact W 21; exact W 22; exact W 69
  exact W 24; exact W 17; exact W 18; exact W 15; exact W 16; exact W 21; exact W 18; exact W 11
  exact W 12; exact W 105; exact W 14; exact W 15; exact W 54; exact W 25; exact W 60; exact W 81
  exact W 58; exact W 21; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 39; exact W 10; exact W 9; exact W 60; exact W 7
  exact W 6; exact W 57; exact W 46; exact W 39; exact W 60; exact W 49; exact W 0; exact W 51
  exact W 56; exact W 45; exact W 24; exact W 23; exact W 24; exact W 21; exact W 20; exact W 21
  exact W 78; exact W 25; exact W 24; exact W 63; exact W 14; exact W 15; exact W 36; exact W 31
  exact W 18; exact W 33; exact W 32; exact W 21; exact W 36; exact W 35; exact W 24; exact W 75
  exact W 26; exact W 45; exact W 0; exact W 1

open OMA in
theorem OMA.b33 : ∀ n : ℕ, 3301 ≤ n → n ≤ 3400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 45; exact W 4; exact W 3; exact W 54; exact W 7; exact W 0; exact W 51
  exact W 10; exact W 3; exact W 12; exact W 11; exact W 0; exact W 15; exact W 8; exact W 3
  exact W 96; exact W 5; exact W 0; exact W 69; exact W 2; exact W 9; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 75
  exact W 10; exact W 27; exact W 12; exact W 7; exact W 6; exact W 9; exact W 8; exact W 21
  exact W 18; exact W 19; exact W 0; exact W 15; exact W 2; exact W 15; exact W 0; exact W 25
  exact W 42; exact W 21; exact W 8; exact W 9; exact W 6; exact W 7; exact W 36; exact W 33
  exact W 14; exact W 15; exact W 0; exact W 1; exact W 0; exact W 105; exact W 44; exact W 93
  exact W 6; exact W 5; exact W 6; exact W 21; exact W 22; exact W 63; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 14; exact W 15; exact W 30; exact W 35; exact W 78; exact W 9
  exact W 8; exact W 9; exact W 24; exact W 23; exact W 72; exact W 27; exact W 26; exact W 45
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 20; exact W 63; exact W 66; exact W 37
  exact W 36; exact W 9; exact W 8; exact W 57

open OMA in
theorem OMA.b34 : ∀ n : ℕ, 3401 ≤ n → n ≤ 3500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 11; exact W 30; exact W 45; exact W 44; exact W 63; exact W 0; exact W 49
  exact W 48; exact W 3; exact W 22; exact W 21; exact W 0; exact W 43; exact W 42; exact W 45
  exact W 44; exact W 45; exact W 30; exact W 13; exact W 48; exact W 171; exact W 10; exact W 33
  exact W 36; exact W 35; exact W 36; exact W 21; exact W 38; exact W 39; exact W 18; exact W 25
  exact W 0; exact W 27; exact W 22; exact W 63; exact W 24; exact W 25; exact W 78; exact W 27
  exact W 8; exact W 69; exact W 84; exact W 55; exact W 12; exact W 87; exact W 14; exact W 15
  exact W 0; exact W 17; exact W 18; exact W 39; exact W 4; exact W 63; exact W 6; exact W 7
  exact W 0; exact W 9; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 21; exact W 58; exact W 39
  exact W 60; exact W 17; exact W 42; exact W 15; exact W 14; exact W 21; exact W 12; exact W 11
  exact W 18; exact W 75; exact W 16; exact W 15; exact W 72; exact W 25; exact W 24; exact W 39
  exact W 22; exact W 21; exact W 0; exact W 25; exact W 24; exact W 33; exact W 4; exact W 33
  exact W 30; exact W 29; exact W 0; exact W 33

open OMA in
theorem OMA.b35 : ∀ n : ℕ, 3501 ≤ n → n ≤ 3600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 39; exact W 36; exact W 13; exact W 6; exact W 117; exact W 40; exact W 9
  exact W 18; exact W 19; exact W 0; exact W 21; exact W 14; exact W 3; exact W 24; exact W 17
  exact W 0; exact W 105; exact W 8; exact W 9; exact W 60; exact W 5; exact W 6; exact W 33
  exact W 8; exact W 15; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 9; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 4; exact W 3; exact W 12; exact W 13; exact W 0; exact W 9
  exact W 8; exact W 9; exact W 228; exact W 5; exact W 6; exact W 27; exact W 16; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 20; exact W 21; exact W 30; exact W 7
  exact W 6; exact W 27; exact W 26; exact W 39; exact W 12; exact W 11; exact W 0; exact W 45
  exact W 34; exact W 33; exact W 18; exact W 5; exact W 6; exact W 39; exact W 38; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 93; exact W 28; exact W 27; exact W 6; exact W 5
  exact W 18; exact W 33; exact W 32; exact W 21; exact W 0; exact W 13; exact W 12; exact W 63
  exact W 16; exact W 15; exact W 18; exact W 7

open OMA in
theorem OMA.b36 : ∀ n : ℕ, 3601 ≤ n → n ≤ 3700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 21; exact W 10; exact W 33; exact W 12; exact W 25; exact W 0; exact W 15
  exact W 28; exact W 3; exact W 150; exact W 5; exact W 0; exact W 57; exact W 2; exact W 57
  exact W 0; exact W 5; exact W 12; exact W 3; exact W 38; exact W 9; exact W 0; exact W 7
  exact W 12; exact W 33; exact W 4; exact W 15; exact W 48; exact W 7; exact W 0; exact W 39
  exact W 10; exact W 3; exact W 42; exact W 23; exact W 0; exact W 21; exact W 32; exact W 3
  exact W 18; exact W 29; exact W 0; exact W 27; exact W 14; exact W 63; exact W 24; exact W 11
  exact W 42; exact W 27; exact W 8; exact W 21; exact W 114; exact W 17; exact W 18; exact W 63
  exact W 14; exact W 15; exact W 0; exact W 17; exact W 30; exact W 39; exact W 46; exact W 27
  exact W 6; exact W 7; exact W 24; exact W 9; exact W 32; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 33; exact W 0; exact W 19; exact W 48; exact W 21
  exact W 10; exact W 9; exact W 150; exact W 7; exact W 12; exact W 15; exact W 10; exact W 45
  exact W 12; exact W 19; exact W 0; exact W 69; exact W 16; exact W 3; exact W 24; exact W 5
  exact W 0; exact W 21; exact W 2; exact W 9

open OMA in
theorem OMA.b37 : ∀ n : ℕ, 3701 ≤ n → n ≤ 3800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 25; exact W 6; exact W 147; exact W 4; exact W 33; exact W 90; exact W 11
  exact W 0; exact W 9; exact W 68; exact W 15; exact W 54; exact W 5; exact W 18; exact W 45
  exact W 16; exact W 9; exact W 0; exact W 19; exact W 12; exact W 45; exact W 4; exact W 15
  exact W 54; exact W 7; exact W 0; exact W 51; exact W 10; exact W 3; exact W 30; exact W 35
  exact W 0; exact W 33; exact W 26; exact W 3; exact W 60; exact W 29; exact W 0; exact W 21
  exact W 82; exact W 51; exact W 24; exact W 17; exact W 48; exact W 75; exact W 14; exact W 21
  exact W 30; exact W 11; exact W 18; exact W 51; exact W 14; exact W 15; exact W 78; exact W 23
  exact W 66; exact W 39; exact W 20; exact W 33; exact W 0; exact W 35; exact W 30; exact W 3
  exact W 4; exact W 27; exact W 0; exact W 1; exact W 0; exact W 9; exact W 32; exact W 75
  exact W 6; exact W 5; exact W 48; exact W 57; exact W 16; exact W 45; exact W 0; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 93; exact W 18; exact W 7; exact W 60; exact W 9
  exact W 62; exact W 57; exact W 12; exact W 31; exact W 0; exact W 27; exact W 2; exact W 27
  exact W 0; exact W 5; exact W 90; exact W 3

open OMA in
theorem OMA.b38 : ∀ n : ℕ, 3801 ≤ n → n ≤ 3900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 75; exact W 0; exact W 43; exact W 72; exact W 27; exact W 14; exact W 15
  exact W 12; exact W 13; exact W 42; exact W 9; exact W 10; exact W 75; exact W 18; exact W 37
  exact W 90; exact W 15; exact W 58; exact W 27; exact W 0; exact W 1; exact W 0; exact W 27
  exact W 22; exact W 93; exact W 6; exact W 5; exact W 60; exact W 33; exact W 92; exact W 99
  exact W 0; exact W 13; exact W 12; exact W 15; exact W 14; exact W 15; exact W 42; exact W 7
  exact W 48; exact W 9; exact W 10; exact W 75; exact W 66; exact W 43; exact W 0; exact W 15
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 57; exact W 8; exact W 33
  exact W 6; exact W 5; exact W 162; exact W 57; exact W 28; exact W 15; exact W 0; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 21; exact W 48; exact W 7; exact W 18; exact W 9
  exact W 50; exact W 147; exact W 42; exact W 13; exact W 0; exact W 45; exact W 2; exact W 27
  exact W 0; exact W 29; exact W 6; exact W 33; exact W 4; exact W 33; exact W 24; exact W 35
  exact W 0; exact W 27; exact W 28; exact W 15; exact W 30; exact W 13; exact W 48; exact W 15
  exact W 20; exact W 9; exact W 18; exact W 11

open OMA in
theorem OMA.b39 : ∀ n : ℕ, 3901 ≤ n → n ≤ 4000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 192; exact W 21; exact W 14; exact W 15; exact W 24; exact W 17; exact W 0; exact W 105
  exact W 2; exact W 21; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 27
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 45; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 10; exact W 87; exact W 12; exact W 7; exact W 6; exact W 9; exact W 8; exact W 63
  exact W 60; exact W 25; exact W 0; exact W 63; exact W 2; exact W 57; exact W 0; exact W 19
  exact W 18; exact W 39; exact W 62; exact W 75; exact W 36; exact W 35; exact W 12; exact W 33
  exact W 10; exact W 69; exact W 30; exact W 29; exact W 42; exact W 39; exact W 40; exact W 57
  exact W 36; exact W 23; exact W 0; exact W 21; exact W 38; exact W 51; exact W 42; exact W 29
  exact W 30; exact W 27; exact W 28; exact W 45; exact W 30; exact W 11; exact W 48; exact W 33
  exact W 38; exact W 39; exact W 36; exact W 17; exact W 18; exact W 63; exact W 20; exact W 69
  exact W 0; exact W 23; exact W 60; exact W 81; exact W 26; exact W 27; exact W 6; exact W 7
  exact W 30; exact W 9; exact W 52; exact W 57

open OMA in
theorem OMA.b40 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 87; exact W 0; exact W 5
  exact W 42; exact W 3; exact W 8; exact W 9; exact W 0; exact W 7; exact W 12; exact W 3
  exact W 4; exact W 75; exact W 0; exact W 1; exact W 0; exact W 105; exact W 4; exact W 3
  exact W 24; exact W 23; exact W 0; exact W 21; exact W 22; exact W 27; exact W 18; exact W 19
  exact W 66; exact W 15; exact W 14; exact W 15; exact W 36; exact W 11; exact W 12; exact W 33
  exact W 38; exact W 15; exact W 30; exact W 55; exact W 114; exact W 27; exact W 26; exact W 45
  exact W 0; exact W 1; exact W 0; exact W 39; exact W 4; exact W 3; exact W 36; exact W 35
  exact W 0; exact W 69; exact W 32; exact W 33; exact W 12; exact W 11; exact W 36; exact W 15
  exact W 8; exact W 45; exact W 60; exact W 11; exact W 42; exact W 21; exact W 20; exact W 21
  exact W 0; exact W 17; exact W 18; exact W 3; exact W 50; exact W 21; exact W 0; exact W 31
  exact W 30; exact W 9; exact W 10; exact W 27; exact W 6; exact W 7; exact W 66; exact W 39
  exact W 10; exact W 39; exact W 0; exact W 1; exact W 0; exact W 45; exact W 4; exact W 3
  exact W 174; exact W 41; exact W 0; exact W 27

open OMA in
theorem OMA.b41 : ∀ n : ℕ, 4101 ≤ n → n ≤ 4200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 9; exact W 24; exact W 25; exact W 6; exact W 27; exact W 50; exact W 51
  exact W 18; exact W 17; exact W 0; exact W 21; exact W 14; exact W 15; exact W 24; exact W 17
  exact W 60; exact W 39; exact W 8; exact W 9; exact W 108; exact W 11; exact W 30; exact W 33
  exact W 14; exact W 27; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 21
  exact W 0; exact W 5; exact W 24; exact W 3; exact W 64; exact W 39; exact W 0; exact W 13
  exact W 12; exact W 15; exact W 10; exact W 15; exact W 12; exact W 7; exact W 54; exact W 9
  exact W 10; exact W 51; exact W 60; exact W 25; exact W 0; exact W 63; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 69; exact W 50; exact W 69; exact W 90; exact W 37
  exact W 12; exact W 75; exact W 10; exact W 9; exact W 42; exact W 31; exact W 60; exact W 39
  exact W 44; exact W 45; exact W 36; exact W 43; exact W 0; exact W 39; exact W 22; exact W 21
  exact W 48; exact W 29; exact W 90; exact W 27; exact W 26; exact W 33; exact W 30; exact W 29
  exact W 12; exact W 51; exact W 38; exact W 39; exact W 36; exact W 17; exact W 36; exact W 57
  exact W 20; exact W 21; exact W 42; exact W 41

open OMA in
theorem OMA.b42 : ∀ n : ℕ, 4201 ≤ n → n ≤ 4300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 69; exact W 26; exact W 27; exact W 48; exact W 5; exact W 54; exact W 51
  exact W 8; exact W 9; exact W 0; exact W 59; exact W 60; exact W 3; exact W 4; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 21; exact W 6; exact W 5
  exact W 6; exact W 15; exact W 16; exact W 69; exact W 0; exact W 1; exact W 0; exact W 21
  exact W 56; exact W 105; exact W 6; exact W 5; exact W 6; exact W 21; exact W 20; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 14; exact W 15; exact W 6; exact W 5
  exact W 48; exact W 9; exact W 8; exact W 9; exact W 0; exact W 35; exact W 102; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 33
  exact W 6; exact W 5; exact W 6; exact W 15; exact W 28; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 14; exact W 147; exact W 6; exact W 5; exact W 18; exact W 9
  exact W 8; exact W 81; exact W 0; exact W 13; exact W 12; exact W 3; exact W 70; exact W 69
  exact W 0; exact W 7; exact W 48; exact W 81; exact W 4; exact W 33; exact W 42; exact W 43
  exact W 0; exact W 39; exact W 28; exact W 27

open OMA in
theorem OMA.b43 : ∀ n : ℕ, 4301 ≤ n → n ≤ 4400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 48; exact W 61; exact W 60; exact W 33; exact W 22; exact W 33; exact W 66; exact W 19
  exact W 48; exact W 27; exact W 28; exact W 15; exact W 24; exact W 25; exact W 42; exact W 33
  exact W 20; exact W 21; exact W 30; exact W 37; exact W 102; exact W 51; exact W 26; exact W 123
  exact W 66; exact W 37; exact W 0; exact W 45; exact W 68; exact W 33; exact W 42; exact W 5
  exact W 6; exact W 63; exact W 38; exact W 105; exact W 0; exact W 1; exact W 0; exact W 51
  exact W 68; exact W 15; exact W 6; exact W 5; exact W 18; exact W 63; exact W 10; exact W 9
  exact W 0; exact W 13; exact W 12; exact W 69; exact W 4; exact W 93; exact W 18; exact W 7
  exact W 0; exact W 99; exact W 32; exact W 3; exact W 12; exact W 35; exact W 0; exact W 27
  exact W 8; exact W 147; exact W 30; exact W 5; exact W 72; exact W 21; exact W 110; exact W 75
  exact W 0; exact W 17; exact W 48; exact W 87; exact W 14; exact W 105; exact W 30; exact W 17
  exact W 42; exact W 9; exact W 26; exact W 57; exact W 12; exact W 23; exact W 60; exact W 105
  exact W 32; exact W 33; exact W 0; exact W 29; exact W 30; exact W 3; exact W 46; exact W 123
  exact W 0; exact W 25; exact W 42; exact W 9

open OMA in
theorem OMA.b44 : ∀ n : ℕ, 4401 ≤ n → n ≤ 4500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 62; exact W 39; exact W 6; exact W 47; exact W 42; exact W 15; exact W 16; exact W 111
  exact W 0; exact W 13; exact W 72; exact W 39; exact W 50; exact W 153; exact W 6; exact W 7
  exact W 90; exact W 45; exact W 22; exact W 63; exact W 0; exact W 1; exact W 0; exact W 27
  exact W 16; exact W 87; exact W 30; exact W 19; exact W 90; exact W 21; exact W 10; exact W 9
  exact W 24; exact W 13; exact W 12; exact W 15; exact W 14; exact W 75; exact W 18; exact W 17
  exact W 0; exact W 21; exact W 20; exact W 3; exact W 36; exact W 5; exact W 0; exact W 75
  exact W 2; exact W 111; exact W 0; exact W 5; exact W 30; exact W 3; exact W 8; exact W 93
  exact W 0; exact W 35; exact W 102; exact W 3; exact W 20; exact W 21; exact W 0; exact W 17
  exact W 18; exact W 15; exact W 16; exact W 45; exact W 12; exact W 13; exact W 48; exact W 9
  exact W 10; exact W 33; exact W 18; exact W 85; exact W 30; exact W 15; exact W 28; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 33; exact W 22; exact W 63; exact W 6; exact W 5
  exact W 132; exact W 27; exact W 28; exact W 69; exact W 0; exact W 13; exact W 12; exact W 87
  exact W 16; exact W 15; exact W 18; exact W 7

open OMA in
theorem OMA.b45 : ∀ n : ℕ, 4501 ≤ n → n ≤ 4600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 21; exact W 10; exact W 57; exact W 12; exact W 13; exact W 0; exact W 15
  exact W 52; exact W 3; exact W 138; exact W 5; exact W 0; exact W 33; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 39; exact W 0; exact W 43
  exact W 42; exact W 117; exact W 20; exact W 21; exact W 108; exact W 17; exact W 18; exact W 15
  exact W 14; exact W 15; exact W 12; exact W 13; exact W 24; exact W 45; exact W 22; exact W 21
  exact W 132; exact W 19; exact W 24; exact W 93; exact W 22; exact W 105; exact W 0; exact W 1
  exact W 0; exact W 33; exact W 32; exact W 39; exact W 30; exact W 7; exact W 6; exact W 93
  exact W 10; exact W 9; exact W 78; exact W 37; exact W 0; exact W 81; exact W 40; exact W 3
  exact W 18; exact W 17; exact W 0; exact W 75; exact W 22; exact W 21; exact W 78; exact W 11
  exact W 24; exact W 117; exact W 8; exact W 15; exact W 60; exact W 59; exact W 12; exact W 57
  exact W 58; exact W 15; exact W 0; exact W 37; exact W 18; exact W 63; exact W 4; exact W 69
  exact W 132; exact W 7; exact W 0; exact W 45; exact W 10; exact W 3; exact W 48; exact W 47
  exact W 0; exact W 51; exact W 38; exact W 3

open OMA in
theorem OMA.b46 : ∀ n : ℕ, 4601 ≤ n → n ≤ 4700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 78; exact W 19; exact W 0; exact W 87; exact W 38; exact W 15; exact W 84; exact W 41
  exact W 12; exact W 27; exact W 28; exact W 9; exact W 30; exact W 23; exact W 24; exact W 33
  exact W 20; exact W 21; exact W 72; exact W 17; exact W 0; exact W 99; exact W 20; exact W 27
  exact W 78; exact W 23; exact W 24; exact W 45; exact W 8; exact W 9; exact W 48; exact W 11
  exact W 30; exact W 87; exact W 14; exact W 15; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 21; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 9
  exact W 0; exact W 1; exact W 0; exact W 69; exact W 4; exact W 3; exact W 18; exact W 7
  exact W 0; exact W 15; exact W 20; exact W 3; exact W 12; exact W 11; exact W 0; exact W 15
  exact W 8; exact W 63; exact W 24; exact W 5; exact W 120; exact W 21; exact W 8; exact W 51
  exact W 0; exact W 17; exact W 54; exact W 3; exact W 14; exact W 81; exact W 0; exact W 23
  exact W 42; exact W 9; exact W 20; exact W 45; exact W 6; exact W 35; exact W 36; exact W 15
  exact W 32; exact W 33; exact W 0; exact W 29; exact W 30; exact W 57; exact W 38; exact W 33
  exact W 6; exact W 25; exact W 60; exact W 21

open OMA in
theorem OMA.b47 : ∀ n : ℕ, 4701 ≤ n → n ≤ 4800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 81; exact W 0; exact W 25; exact W 54; exact W 15; exact W 16; exact W 51
  exact W 162; exact W 19; exact W 48; exact W 9; exact W 10; exact W 75; exact W 36; exact W 13
  exact W 66; exact W 15; exact W 40; exact W 63; exact W 0; exact W 1; exact W 0; exact W 75
  exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 57; exact W 2; exact W 69
  exact W 0; exact W 55; exact W 78; exact W 15; exact W 14; exact W 75; exact W 48; exact W 11
  exact W 18; exact W 9; exact W 40; exact W 15; exact W 42; exact W 13; exact W 84; exact W 45
  exact W 112; exact W 111; exact W 0; exact W 31; exact W 30; exact W 33; exact W 4; exact W 27
  exact W 36; exact W 25; exact W 0; exact W 27; exact W 28; exact W 39; exact W 30; exact W 35
  exact W 36; exact W 33; exact W 16; exact W 45; exact W 18; exact W 19; exact W 12; exact W 21
  exact W 14; exact W 15; exact W 24; exact W 17; exact W 54; exact W 99; exact W 20; exact W 21
  exact W 90; exact W 31; exact W 0; exact W 33; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 9; exact W 0; exact W 5; exact W 6; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1

open OMA in
theorem OMA.b48 : ∀ n : ℕ, 4801 ≤ n → n ≤ 4900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 15; exact W 10; exact W 147; exact W 12; exact W 7; exact W 6; exact W 9
  exact W 8; exact W 21; exact W 60; exact W 19; exact W 0; exact W 63; exact W 2; exact W 15
  exact W 0; exact W 59; exact W 90; exact W 69; exact W 88; exact W 9; exact W 120; exact W 7
  exact W 36; exact W 93; exact W 34; exact W 105; exact W 42; exact W 31; exact W 0; exact W 39
  exact W 44; exact W 75; exact W 36; exact W 35; exact W 24; exact W 39; exact W 22; exact W 111
  exact W 48; exact W 29; exact W 60; exact W 27; exact W 32; exact W 15; exact W 30; exact W 55
  exact W 60; exact W 117; exact W 20; exact W 51; exact W 36; exact W 23; exact W 54; exact W 63
  exact W 74; exact W 45; exact W 60; exact W 29; exact W 0; exact W 69; exact W 46; exact W 105
  exact W 66; exact W 5; exact W 36; exact W 51; exact W 8; exact W 39; exact W 0; exact W 59
  exact W 60; exact W 3; exact W 14; exact W 75; exact W 0; exact W 65; exact W 78; exact W 9
  exact W 50; exact W 21; exact W 6; exact W 53; exact W 24; exact W 87; exact W 16; exact W 99
  exact W 0; exact W 13; exact W 60; exact W 75; exact W 16; exact W 63; exact W 24; exact W 7
  exact W 36; exact W 21; exact W 10; exact W 69

open OMA in
theorem OMA.b49 : ∀ n : ℕ, 4901 ≤ n → n ≤ 5000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 31; exact W 0; exact W 15; exact W 28; exact W 3; exact W 30; exact W 91
  exact W 0; exact W 21; exact W 8; exact W 81; exact W 24; exact W 5; exact W 54; exact W 27
  exact W 14; exact W 15; exact W 0; exact W 11; exact W 12; exact W 45; exact W 14; exact W 63
  exact W 6; exact W 7; exact W 24; exact W 9; exact W 40; exact W 21; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 33; exact W 0; exact W 5; exact W 30; exact W 3
  exact W 10; exact W 9; exact W 0; exact W 7; exact W 12; exact W 27; exact W 4; exact W 39
  exact W 18; exact W 7; exact W 0; exact W 15; exact W 16; exact W 3; exact W 12; exact W 13
  exact W 0; exact W 15; exact W 8; exact W 9; exact W 42; exact W 5; exact W 6; exact W 45
  exact W 8; exact W 33; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15
  exact W 0; exact W 37; exact W 18; exact W 33; exact W 10; exact W 9; exact W 42; exact W 7
  exact W 12; exact W 39; exact W 10; exact W 15; exact W 18; exact W 13; exact W 0; exact W 15
  exact W 20; exact W 3; exact W 18; exact W 19; exact W 0; exact W 27; exact W 8; exact W 3
  exact W 24; exact W 5; exact W 0; exact W 81

open OMA in
theorem OMA.b50 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 9; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 45; exact W 6; exact W 5
  exact W 6; exact W 81; exact W 20; exact W 87; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 14; exact W 33; exact W 24; exact W 59; exact W 30; exact W 9; exact W 8; exact W 45
  exact W 66; exact W 25; exact W 24; exact W 15; exact W 14; exact W 39; exact W 0; exact W 19
  exact W 18; exact W 39; exact W 34; exact W 33; exact W 6; exact W 35; exact W 54; exact W 39
  exact W 10; exact W 27; exact W 0; exact W 29; exact W 54; exact W 33; exact W 4; exact W 45
  exact W 90; exact W 19; exact W 0; exact W 21; exact W 38; exact W 39; exact W 24; exact W 13
  exact W 42; exact W 15; exact W 46; exact W 9; exact W 18; exact W 11; exact W 48; exact W 99
  exact W 14; exact W 105; exact W 24; exact W 25; exact W 0; exact W 69; exact W 2; exact W 21
  exact W 0; exact W 5; exact W 24; exact W 3; exact W 34; exact W 27; exact W 0; exact W 11
  exact W 12; exact W 9; exact W 10; exact W 15; exact W 6; exact W 7; exact W 18; exact W 57
  exact W 10; exact W 21; exact W 0; exact W 1

open OMA in
theorem OMA.b51 : ∀ n : ℕ, 5101 ≤ n → n ≤ 5200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 51; exact W 4; exact W 3; exact W 66; exact W 7; exact W 0; exact W 165
  exact W 10; exact W 3; exact W 60; exact W 35; exact W 0; exact W 33; exact W 38; exact W 3
  exact W 30; exact W 79; exact W 0; exact W 33; exact W 110; exact W 45; exact W 24; exact W 23
  exact W 102; exact W 27; exact W 20; exact W 51; exact W 42; exact W 17; exact W 300; exact W 129
  exact W 14; exact W 33; exact W 36; exact W 17; exact W 30; exact W 51; exact W 32; exact W 27
  exact W 90; exact W 29; exact W 24; exact W 45; exact W 26; exact W 33; exact W 0; exact W 41
  exact W 30; exact W 3; exact W 38; exact W 45; exact W 0; exact W 35; exact W 42; exact W 75
  exact W 10; exact W 39; exact W 12; exact W 7; exact W 48; exact W 9; exact W 16; exact W 45
  exact W 66; exact W 13; exact W 0; exact W 21; exact W 2; exact W 57; exact W 0; exact W 25
  exact W 6; exact W 87; exact W 4; exact W 57; exact W 96; exact W 11; exact W 0; exact W 9
  exact W 28; exact W 15; exact W 96; exact W 5; exact W 162; exact W 87; exact W 40; exact W 9
  exact W 0; exact W 19; exact W 90; exact W 39; exact W 4; exact W 15; exact W 42; exact W 77
  exact W 0; exact W 99; exact W 10; exact W 33

open OMA in
theorem OMA.b52 : ∀ n : ℕ, 5201 ≤ n → n ≤ 5300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 31; exact W 6; exact W 33; exact W 26; exact W 27; exact W 54; exact W 19
  exact W 0; exact W 21; exact W 22; exact W 15; exact W 24; exact W 17; exact W 18; exact W 45
  exact W 20; exact W 9; exact W 132; exact W 11; exact W 12; exact W 51; exact W 14; exact W 57
  exact W 36; exact W 47; exact W 0; exact W 75; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 177; exact W 0; exact W 41; exact W 42; exact W 69
  exact W 32; exact W 165; exact W 54; exact W 17; exact W 36; exact W 15; exact W 14; exact W 171
  exact W 12; exact W 23; exact W 72; exact W 21; exact W 20; exact W 27; exact W 18; exact W 23
  exact W 24; exact W 21; exact W 22; exact W 63; exact W 0; exact W 35; exact W 84; exact W 33
  exact W 32; exact W 57; exact W 6; exact W 35; exact W 150; exact W 9; exact W 10; exact W 75
  exact W 0; exact W 77; exact W 48; exact W 3; exact W 4; exact W 45; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 50; exact W 165; exact W 12; exact W 107; exact W 60; exact W 9
  exact W 8; exact W 57; exact W 12; exact W 11; exact W 114; exact W 15; exact W 14; exact W 117
  exact W 0; exact W 25; exact W 120; exact W 3

open OMA in
theorem OMA.b53 : ∀ n : ℕ, 5301 ≤ n → n ≤ 5400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 21; exact W 0; exact W 43; exact W 108; exact W 3; exact W 26; exact W 99
  exact W 0; exact W 13; exact W 102; exact W 39; exact W 10; exact W 33; exact W 18; exact W 7
  exact W 90; exact W 15; exact W 88; exact W 87; exact W 12; exact W 25; exact W 0; exact W 27
  exact W 22; exact W 93; exact W 24; exact W 5; exact W 102; exact W 21; exact W 50; exact W 99
  exact W 0; exact W 53; exact W 12; exact W 57; exact W 14; exact W 105; exact W 42; exact W 7
  exact W 108; exact W 9; exact W 64; exact W 63; exact W 36; exact W 67; exact W 0; exact W 39
  exact W 2; exact W 69; exact W 0; exact W 29; exact W 126; exact W 45; exact W 32; exact W 75
  exact W 24; exact W 35; exact W 78; exact W 27; exact W 38; exact W 81; exact W 30; exact W 17
  exact W 42; exact W 15; exact W 20; exact W 45; exact W 18; exact W 23; exact W 48; exact W 21
  exact W 26; exact W 147; exact W 24; exact W 43; exact W 30; exact W 99; exact W 28; exact W 33
  exact W 0; exact W 31; exact W 36; exact W 3; exact W 34; exact W 63; exact W 0; exact W 55
  exact W 42; exact W 3; exact W 40; exact W 45; exact W 0; exact W 13; exact W 48; exact W 3
  exact W 10; exact W 51; exact W 0; exact W 7

open OMA in
theorem OMA.b54 : ∀ n : ℕ, 5401 ≤ n → n ≤ 5500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 78; exact W 15; exact W 4; exact W 123; exact W 12; exact W 7; exact W 0; exact W 9
  exact W 10; exact W 3; exact W 30; exact W 5; exact W 0; exact W 27; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 22; exact W 9; exact W 150; exact W 7
  exact W 6; exact W 45; exact W 10; exact W 9; exact W 12; exact W 11; exact W 0; exact W 39
  exact W 16; exact W 3; exact W 36; exact W 5; exact W 0; exact W 39; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 4; exact W 3; exact W 30; exact W 29
  exact W 0; exact W 33; exact W 20; exact W 105; exact W 54; exact W 17; exact W 24; exact W 15
  exact W 14; exact W 21; exact W 18; exact W 11; exact W 18; exact W 21; exact W 14; exact W 15
  exact W 66; exact W 17; exact W 36; exact W 51; exact W 32; exact W 33; exact W 0; exact W 29
  exact W 30; exact W 3; exact W 4; exact W 27; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 39; exact W 0; exact W 35; exact W 36; exact W 15; exact W 16; exact W 39
  exact W 12; exact W 11; exact W 12; exact W 9; exact W 10; exact W 63; exact W 12; exact W 25
  exact W 60; exact W 21; exact W 20; exact W 21

open OMA in
theorem OMA.b55 : ∀ n : ℕ, 5501 ≤ n → n ≤ 5600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 57; exact W 0; exact W 65
  exact W 60; exact W 9; exact W 8; exact W 9; exact W 6; exact W 7; exact W 12; exact W 15
  exact W 10; exact W 39; exact W 0; exact W 1; exact W 0; exact W 51; exact W 4; exact W 3
  exact W 6; exact W 5; exact W 0; exact W 45; exact W 2; exact W 27; exact W 0; exact W 25
  exact W 30; exact W 57; exact W 28; exact W 33; exact W 36; exact W 19; exact W 18; exact W 33
  exact W 22; exact W 15; exact W 126; exact W 13; exact W 18; exact W 27; exact W 16; exact W 21
  exact W 42; exact W 19; exact W 30; exact W 21; exact W 70; exact W 27; exact W 36; exact W 25
  exact W 0; exact W 81; exact W 32; exact W 3; exact W 30; exact W 61; exact W 0; exact W 87
  exact W 8; exact W 3; exact W 84; exact W 5; exact W 0; exact W 69; exact W 2; exact W 9
  exact W 0; exact W 17; exact W 6; exact W 75; exact W 4; exact W 75; exact W 60; exact W 11
  exact W 0; exact W 9; exact W 56; exact W 57; exact W 54; exact W 5; exact W 60; exact W 69
  exact W 58; exact W 33; exact W 0; exact W 61; exact W 30; exact W 63; exact W 64; exact W 27
  exact W 96; exact W 25; exact W 42; exact W 69

open OMA in
theorem OMA.b56 : ∀ n : ℕ, 5601 ≤ n → n ≤ 5700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 38; exact W 21; exact W 204; exact W 35; exact W 36; exact W 33; exact W 16; exact W 39
  exact W 102; exact W 29; exact W 30; exact W 39; exact W 40; exact W 33; exact W 24; exact W 25
  exact W 36; exact W 99; exact W 28; exact W 39; exact W 30; exact W 31; exact W 0; exact W 33
  exact W 34; exact W 57; exact W 156; exact W 55; exact W 60; exact W 39; exact W 8; exact W 9
  exact W 60; exact W 77; exact W 12; exact W 105; exact W 14; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 51; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 9
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 8; exact W 21; exact W 6; exact W 5
  exact W 18; exact W 27; exact W 16; exact W 15; exact W 0; exact W 13; exact W 12; exact W 21
  exact W 16; exact W 15; exact W 18; exact W 7; exact W 24; exact W 39; exact W 10; exact W 21
  exact W 12; exact W 29; exact W 0; exact W 27; exact W 16; exact W 3; exact W 30; exact W 5
  exact W 0; exact W 21; exact W 2; exact W 9; exact W 0; exact W 43; exact W 6; exact W 45
  exact W 4; exact W 39; exact W 42; exact W 11

open OMA in
theorem OMA.b57 : ∀ n : ℕ, 5701 ≤ n → n ≤ 5800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 9; exact W 14; exact W 45; exact W 12; exact W 5; exact W 84; exact W 135
  exact W 8; exact W 27; exact W 0; exact W 29; exact W 24; exact W 3; exact W 22; exact W 27
  exact W 0; exact W 25; exact W 18; exact W 63; exact W 20; exact W 21; exact W 84; exact W 13
  exact W 24; exact W 15; exact W 10; exact W 225; exact W 12; exact W 13; exact W 48; exact W 75
  exact W 16; exact W 45; exact W 66; exact W 43; exact W 0; exact W 45; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 105; exact W 4; exact W 3; exact W 36; exact W 31
  exact W 0; exact W 33; exact W 40; exact W 69; exact W 60; exact W 37; exact W 66; exact W 45
  exact W 56; exact W 21; exact W 42; exact W 19; exact W 18; exact W 21; exact W 20; exact W 15
  exact W 48; exact W 17; exact W 24; exact W 75; exact W 32; exact W 21; exact W 30; exact W 29
  exact W 84; exact W 33; exact W 26; exact W 75; exact W 36; exact W 29; exact W 0; exact W 63
  exact W 2; exact W 39; exact W 0; exact W 43; exact W 6; exact W 75; exact W 4; exact W 39
  exact W 72; exact W 11; exact W 0; exact W 9; exact W 14; exact W 45; exact W 12; exact W 5
  exact W 54; exact W 15; exact W 8; exact W 21

open OMA in
theorem OMA.b58 : ∀ n : ℕ, 5801 ≤ n → n ≤ 5900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 11; exact W 24; exact W 3; exact W 22; exact W 15; exact W 0; exact W 59
  exact W 18; exact W 3; exact W 10; exact W 69; exact W 0; exact W 7; exact W 24; exact W 33
  exact W 4; exact W 39; exact W 78; exact W 7; exact W 0; exact W 21; exact W 16; exact W 3
  exact W 18; exact W 13; exact W 0; exact W 15; exact W 22; exact W 9; exact W 18; exact W 11
  exact W 6; exact W 27; exact W 8; exact W 15; exact W 24; exact W 11; exact W 0; exact W 27
  exact W 2; exact W 15; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 9
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 4; exact W 3; exact W 6; exact W 5
  exact W 0; exact W 9; exact W 2; exact W 9; exact W 0; exact W 5; exact W 6; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 51
  exact W 6; exact W 5; exact W 6; exact W 27; exact W 20; exact W 129; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 14; exact W 183; exact W 18; exact W 17; exact W 36; exact W 9
  exact W 8; exact W 33; exact W 12; exact W 11; exact W 114; exact W 33; exact W 28; exact W 27
  exact W 0; exact W 29; exact W 108; exact W 3

open OMA in
theorem OMA.b59 : ∀ n : ℕ, 5901 ≤ n → n ≤ 6000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 21; exact W 0; exact W 23; exact W 48; exact W 105; exact W 46; exact W 129
  exact W 30; exact W 13; exact W 42; exact W 15; exact W 10; exact W 93; exact W 12; exact W 37
  exact W 36; exact W 21; exact W 62; exact W 171; exact W 18; exact W 65; exact W 0; exact W 57
  exact W 2; exact W 147; exact W 0; exact W 25; exact W 78; exact W 51; exact W 8; exact W 75
  exact W 6; exact W 53; exact W 108; exact W 75; exact W 70; exact W 15; exact W 0; exact W 13
  exact W 102; exact W 39; exact W 64; exact W 63; exact W 42; exact W 7; exact W 90; exact W 81
  exact W 80; exact W 93; exact W 102; exact W 29; exact W 0; exact W 27; exact W 32; exact W 87
  exact W 30; exact W 79; exact W 78; exact W 21; exact W 82; exact W 81; exact W 24; exact W 83
  exact W 42; exact W 63; exact W 14; exact W 99; exact W 42; exact W 17; exact W 102; exact W 75
  exact W 34; exact W 93; exact W 36; exact W 53; exact W 96; exact W 51; exact W 100; exact W 27
  exact W 0; exact W 29; exact W 60; exact W 3; exact W 58; exact W 105; exact W 0; exact W 49
  exact W 132; exact W 63; exact W 38; exact W 141; exact W 54; exact W 13; exact W 42; exact W 15
  exact W 10; exact W 45; exact W 12; exact W 47

open OMA in
theorem OMA.b60 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 78; exact W 99; exact W 50; exact W 147; exact W 24; exact W 67; exact W 0; exact W 21
  exact W 2; exact W 57; exact W 0; exact W 25; exact W 60; exact W 33; exact W 28; exact W 63
  exact W 30; exact W 11; exact W 180; exact W 9; exact W 68; exact W 15; exact W 120; exact W 13
  exact W 18; exact W 87; exact W 16; exact W 105; exact W 0; exact W 23; exact W 180; exact W 21
  exact W 4; exact W 165; exact W 54; exact W 7; exact W 0; exact W 9; exact W 28; exact W 3
  exact W 12; exact W 5; exact W 0; exact W 57; exact W 2; exact W 165; exact W 0; exact W 5
  exact W 42; exact W 3; exact W 22; exact W 15; exact W 0; exact W 25; exact W 12; exact W 45
  exact W 10; exact W 15; exact W 30; exact W 7; exact W 18; exact W 51; exact W 10; exact W 27
  exact W 36; exact W 13; exact W 0; exact W 21; exact W 22; exact W 3; exact W 18; exact W 19
  exact W 0; exact W 27; exact W 38; exact W 3; exact W 24; exact W 11; exact W 0; exact W 33
  exact W 8; exact W 9; exact W 30; exact W 5; exact W 6; exact W 57; exact W 14; exact W 45
  exact W 0; exact W 1; exact W 0; exact W 39; exact W 20; exact W 27; exact W 6; exact W 5
  exact W 24; exact W 45; exact W 32; exact W 21

open OMA in
theorem OMA.b61 : ∀ n : ℕ, 6101 ≤ n → n ≤ 6200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 11; exact W 30; exact W 93; exact W 16; exact W 15; exact W 6; exact W 35
  exact W 42; exact W 21; exact W 10; exact W 21; exact W 0; exact W 85; exact W 36; exact W 15
  exact W 4; exact W 45; exact W 138; exact W 31; exact W 0; exact W 9; exact W 10; exact W 87
  exact W 72; exact W 5; exact W 6; exact W 15; exact W 82; exact W 87; exact W 0; exact W 1
  exact W 0; exact W 87; exact W 62; exact W 15; exact W 6; exact W 5; exact W 60; exact W 129
  exact W 10; exact W 9; exact W 0; exact W 53; exact W 54; exact W 57; exact W 4; exact W 15
  exact W 48; exact W 49; exact W 0; exact W 21; exact W 10; exact W 63; exact W 42; exact W 43
  exact W 6; exact W 15; exact W 38; exact W 39; exact W 60; exact W 11; exact W 0; exact W 33
  exact W 32; exact W 33; exact W 36; exact W 5; exact W 48; exact W 27; exact W 28; exact W 39
  exact W 0; exact W 23; exact W 24; exact W 45; exact W 26; exact W 99; exact W 78; exact W 17
  exact W 18; exact W 39; exact W 20; exact W 33; exact W 12; exact W 13; exact W 24; exact W 15
  exact W 58; exact W 27; exact W 78; exact W 19; exact W 150; exact W 63; exact W 22; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 3

open OMA in
theorem OMA.b62 : ∀ n : ℕ, 6201 ≤ n → n ≤ 6300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 69; exact W 0; exact W 7; exact W 6; exact W 63; exact W 4; exact W 9
  exact W 12; exact W 7; exact W 0; exact W 9; exact W 16; exact W 3; exact W 42; exact W 5
  exact W 0; exact W 45; exact W 2; exact W 9; exact W 0; exact W 25; exact W 6; exact W 93
  exact W 4; exact W 75; exact W 30; exact W 29; exact W 0; exact W 27; exact W 32; exact W 15
  exact W 30; exact W 13; exact W 36; exact W 33; exact W 20; exact W 9; exact W 18; exact W 23
  exact W 30; exact W 21; exact W 14; exact W 27; exact W 24; exact W 17; exact W 0; exact W 51
  exact W 20; exact W 21; exact W 48; exact W 5; exact W 24; exact W 33; exact W 8; exact W 45
  exact W 0; exact W 11; exact W 12; exact W 3; exact W 40; exact W 15; exact W 0; exact W 7
  exact W 36; exact W 3; exact W 4; exact W 69; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 4; exact W 3; exact W 12; exact W 47; exact W 0; exact W 9; exact W 8; exact W 63
  exact W 18; exact W 5; exact W 54; exact W 15; exact W 14; exact W 15; exact W 0; exact W 11
  exact W 12; exact W 21; exact W 20; exact W 45; exact W 6; exact W 7; exact W 48; exact W 27
  exact W 20; exact W 69; exact W 0; exact W 1

open OMA in
theorem OMA.b63 : ∀ n : ℕ, 6301 ≤ n → n ≤ 6400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 15; exact W 26; exact W 33; exact W 6; exact W 5; exact W 30; exact W 9
  exact W 8; exact W 33; exact W 0; exact W 11; exact W 66; exact W 3; exact W 14; exact W 45
  exact W 0; exact W 19; exact W 18; exact W 3; exact W 22; exact W 21; exact W 0; exact W 13
  exact W 48; exact W 3; exact W 10; exact W 51; exact W 0; exact W 7; exact W 30; exact W 21
  exact W 4; exact W 33; exact W 18; exact W 7; exact W 0; exact W 15; exact W 22; exact W 3
  exact W 12; exact W 19; exact W 0; exact W 15; exact W 8; exact W 75; exact W 126; exact W 5
  exact W 12; exact W 39; exact W 8; exact W 9; exact W 0; exact W 25; exact W 12; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 159; exact W 4; exact W 3
  exact W 108; exact W 7; exact W 0; exact W 81; exact W 10; exact W 3; exact W 18; exact W 49
  exact W 0; exact W 15; exact W 14; exact W 3; exact W 114; exact W 11; exact W 0; exact W 69
  exact W 8; exact W 15; exact W 66; exact W 5; exact W 12; exact W 63; exact W 34; exact W 9
  exact W 0; exact W 31; exact W 30; exact W 81; exact W 4; exact W 27; exact W 78; exact W 53
  exact W 0; exact W 75; exact W 70; exact W 21

open OMA in
theorem OMA.b64 : ∀ n : ℕ, 6401 ≤ n → n ≤ 6500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 48; exact W 49; exact W 24; exact W 45; exact W 16; exact W 45; exact W 84; exact W 19
  exact W 12; exact W 81; exact W 38; exact W 15; exact W 60; exact W 35; exact W 36; exact W 57
  exact W 56; exact W 51; exact W 30; exact W 31; exact W 0; exact W 69; exact W 26; exact W 3
  exact W 66; exact W 47; exact W 0; exact W 141; exact W 40; exact W 51; exact W 42; exact W 59
  exact W 36; exact W 117; exact W 14; exact W 15; exact W 84; exact W 11; exact W 12; exact W 51
  exact W 80; exact W 105; exact W 120; exact W 47; exact W 24; exact W 117; exact W 26; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 99; exact W 94; exact W 27; exact W 66; exact W 35
  exact W 90; exact W 105; exact W 10; exact W 9; exact W 12; exact W 11; exact W 66; exact W 105
  exact W 16; exact W 15; exact W 114; exact W 79; exact W 0; exact W 21; exact W 2; exact W 75
  exact W 0; exact W 47; exact W 6; exact W 87; exact W 4; exact W 51; exact W 90; exact W 11
  exact W 0; exact W 9; exact W 86; exact W 63; exact W 36; exact W 5; exact W 60; exact W 165
  exact W 40; exact W 39; exact W 0; exact W 71; exact W 114; exact W 105; exact W 26; exact W 75
  exact W 24; exact W 49; exact W 30; exact W 51

open OMA in
theorem OMA.b65 : ∀ n : ℕ, 6501 ≤ n → n ≤ 6600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 51; exact W 150; exact W 77; exact W 24; exact W 15; exact W 56; exact W 39
  exact W 60; exact W 19; exact W 42; exact W 39; exact W 40; exact W 33; exact W 66; exact W 35
  exact W 36; exact W 45; exact W 28; exact W 51; exact W 0; exact W 31; exact W 54; exact W 75
  exact W 4; exact W 45; exact W 36; exact W 79; exact W 0; exact W 39; exact W 40; exact W 105
  exact W 204; exact W 13; exact W 84; exact W 15; exact W 16; exact W 9; exact W 150; exact W 11
  exact W 12; exact W 21; exact W 94; exact W 63; exact W 24; exact W 17; exact W 0; exact W 189
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 105; exact W 8; exact W 105
  exact W 6; exact W 5; exact W 12; exact W 9; exact W 8; exact W 9; exact W 0; exact W 13
  exact W 12; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 225; exact W 2; exact W 27
  exact W 0; exact W 91; exact W 36; exact W 15; exact W 14; exact W 33; exact W 66; exact W 11
  exact W 18; exact W 9; exact W 28; exact W 15; exact W 144; exact W 13; exact W 24; exact W 105
  exact W 76; exact W 21; exact W 0; exact W 19

open OMA in
theorem OMA.b66 : ∀ n : ℕ, 6601 ≤ n → n ≤ 6700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 72; exact W 51; exact W 4; exact W 33; exact W 54; exact W 53; exact W 0; exact W 45
  exact W 10; exact W 63; exact W 42; exact W 41; exact W 6; exact W 45; exact W 38; exact W 45
  exact W 36; exact W 19; exact W 0; exact W 39; exact W 40; exact W 15; exact W 234; exact W 55
  exact W 48; exact W 27; exact W 46; exact W 9; exact W 30; exact W 23; exact W 60; exact W 69
  exact W 26; exact W 27; exact W 54; exact W 17; exact W 0; exact W 165; exact W 20; exact W 21
  exact W 60; exact W 61; exact W 36; exact W 45; exact W 8; exact W 27; exact W 156; exact W 11
  exact W 12; exact W 51; exact W 52; exact W 81; exact W 0; exact W 35; exact W 18; exact W 3
  exact W 4; exact W 21; exact W 0; exact W 1; exact W 0; exact W 99; exact W 10; exact W 27
  exact W 96; exact W 7; exact W 6; exact W 69; exact W 10; exact W 9; exact W 18; exact W 19
  exact W 0; exact W 15; exact W 14; exact W 3; exact W 24; exact W 25; exact W 0; exact W 21
  exact W 8; exact W 9; exact W 120; exact W 5; exact W 6; exact W 33; exact W 14; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 111; exact W 40; exact W 15; exact W 6; exact W 5
  exact W 6; exact W 39; exact W 10; exact W 9

open OMA in
theorem OMA.b67 : ∀ n : ℕ, 6701 ≤ n → n ≤ 6800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 4; exact W 3; exact W 54; exact W 29
  exact W 0; exact W 9; exact W 8; exact W 21; exact W 24; exact W 5; exact W 78; exact W 63
  exact W 16; exact W 15; exact W 0; exact W 17; exact W 12; exact W 69; exact W 14; exact W 105
  exact W 36; exact W 7; exact W 36; exact W 9; exact W 50; exact W 51; exact W 30; exact W 29
  exact W 0; exact W 45; exact W 2; exact W 27; exact W 0; exact W 65; exact W 102; exact W 21
  exact W 22; exact W 39; exact W 84; exact W 35; exact W 36; exact W 45; exact W 14; exact W 15
  exact W 12; exact W 13; exact W 42; exact W 51; exact W 50; exact W 75; exact W 36; exact W 23
  exact W 24; exact W 21; exact W 22; exact W 69; exact W 0; exact W 1; exact W 0; exact W 27
  exact W 28; exact W 57; exact W 66; exact W 35; exact W 60; exact W 9; exact W 8; exact W 9
  exact W 54; exact W 55; exact W 66; exact W 15; exact W 14; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 20; exact W 123; exact W 6; exact W 5; exact W 6; exact W 69
  exact W 52; exact W 81; exact W 0; exact W 1; exact W 0; exact W 33; exact W 32; exact W 33
  exact W 6; exact W 5; exact W 108; exact W 63

open OMA in
theorem OMA.b68 : ∀ n : ℕ, 6801 ≤ n → n ≤ 6900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 21; exact W 0; exact W 23; exact W 24; exact W 27; exact W 16; exact W 15
  exact W 18; exact W 17; exact W 18; exact W 21; exact W 10; exact W 135; exact W 12; exact W 13
  exact W 24; exact W 15; exact W 38; exact W 87; exact W 42; exact W 19; exact W 0; exact W 33
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 9
  exact W 0; exact W 7; exact W 6; exact W 33; exact W 4; exact W 45; exact W 60; exact W 17
  exact W 0; exact W 15; exact W 14; exact W 63; exact W 12; exact W 17; exact W 24; exact W 15
  exact W 8; exact W 21; exact W 18; exact W 11; exact W 30; exact W 63; exact W 14; exact W 15
  exact W 0; exact W 25; exact W 168; exact W 3; exact W 38; exact W 21; exact W 0; exact W 7
  exact W 42; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 39
  exact W 10; exact W 33; exact W 42; exact W 7; exact W 6; exact W 21; exact W 38; exact W 87
  exact W 18; exact W 25; exact W 0; exact W 15; exact W 14; exact W 63; exact W 24; exact W 19
  exact W 18; exact W 21; exact W 8; exact W 69; exact W 24; exact W 23; exact W 12; exact W 63
  exact W 14; exact W 69; exact W 0; exact W 17

open OMA in
theorem OMA.b69 : ∀ n : ℕ, 6901 ≤ n → n ≤ 7000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 60; exact W 45; exact W 4; exact W 63; exact W 6; exact W 43; exact W 0; exact W 9
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 84; exact W 3; exact W 32; exact W 33
  exact W 0; exact W 49; exact W 48; exact W 51; exact W 38; exact W 39; exact W 24; exact W 25
  exact W 42; exact W 57; exact W 20; exact W 21; exact W 18; exact W 19; exact W 60; exact W 15
  exact W 16; exact W 27; exact W 24; exact W 25; exact W 30; exact W 21; exact W 22; exact W 57
  exact W 30; exact W 25; exact W 114; exact W 27; exact W 38; exact W 123; exact W 0; exact W 1
  exact W 0; exact W 33; exact W 40; exact W 45; exact W 6; exact W 5; exact W 6; exact W 45
  exact W 10; exact W 9; exact W 0; exact W 1; exact W 0; exact W 15; exact W 4; exact W 3
  exact W 6; exact W 5; exact W 0; exact W 9; exact W 2; exact W 21; exact W 0; exact W 5
  exact W 24; exact W 3; exact W 8; exact W 15; exact W 0; exact W 19; exact W 12; exact W 3
  exact W 10; exact W 15; exact W 0; exact W 7; exact W 144; exact W 15; exact W 4; exact W 39
  exact W 12; exact W 7; exact W 0; exact W 9; exact W 26; exact W 3; exact W 18; exact W 5
  exact W 0; exact W 15; exact W 2; exact W 39

open OMA in
theorem OMA.b70 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 11; exact W 36; exact W 105; exact W 8; exact W 123; exact W 6; exact W 11
  exact W 18; exact W 9; exact W 28; exact W 15; exact W 0; exact W 13; exact W 24; exact W 3
  exact W 26; exact W 21; exact W 0; exact W 7; exact W 138; exact W 21; exact W 4; exact W 33
  exact W 54; exact W 13; exact W 0; exact W 15; exact W 10; exact W 39; exact W 12; exact W 71
  exact W 6; exact W 75; exact W 8; exact W 207; exact W 66; exact W 19; exact W 0; exact W 39
  exact W 2; exact W 15; exact W 0; exact W 25; exact W 84; exact W 33; exact W 56; exact W 9
  exact W 30; exact W 7; exact W 168; exact W 51; exact W 26; exact W 15; exact W 54; exact W 13
  exact W 0; exact W 45; exact W 20; exact W 69; exact W 18; exact W 65; exact W 6; exact W 45
  exact W 38; exact W 243; exact W 54; exact W 11; exact W 0; exact W 51; exact W 32; exact W 105
  exact W 30; exact W 5; exact W 84; exact W 33; exact W 50; exact W 51; exact W 0; exact W 23
  exact W 132; exact W 39; exact W 26; exact W 45; exact W 42; exact W 17; exact W 90; exact W 105
  exact W 20; exact W 123; exact W 12; exact W 35; exact W 36; exact W 15; exact W 26; exact W 147
  exact W 54; exact W 29; exact W 30; exact W 21

open OMA in
theorem OMA.b71 : ∀ n : ℕ, 7101 ≤ n → n ≤ 7200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 58; exact W 75; exact W 0; exact W 25; exact W 108; exact W 3; exact W 80; exact W 51
  exact W 0; exact W 41; exact W 240; exact W 9; exact W 74; exact W 45; exact W 6; exact W 13
  exact W 60; exact W 9; exact W 10; exact W 93; exact W 0; exact W 65; exact W 54; exact W 3
  exact W 4; exact W 87; exact W 0; exact W 1; exact W 0; exact W 21; exact W 28; exact W 75
  exact W 54; exact W 25; exact W 78; exact W 15; exact W 110; exact W 69; exact W 12; exact W 11
  exact W 72; exact W 141; exact W 16; exact W 15; exact W 42; exact W 67; exact W 90; exact W 39
  exact W 28; exact W 93; exact W 0; exact W 25; exact W 24; exact W 33; exact W 4; exact W 87
  exact W 30; exact W 29; exact W 0; exact W 33; exact W 32; exact W 135; exact W 84; exact W 13
  exact W 168; exact W 45; exact W 40; exact W 9; exact W 18; exact W 41; exact W 42; exact W 21
  exact W 14; exact W 45; exact W 54; exact W 17; exact W 0; exact W 51; exact W 28; exact W 141
  exact W 30; exact W 5; exact W 24; exact W 63; exact W 8; exact W 27; exact W 0; exact W 59
  exact W 30; exact W 3; exact W 62; exact W 15; exact W 0; exact W 17; exact W 18; exact W 87
  exact W 10; exact W 21; exact W 12; exact W 7

open OMA in
theorem OMA.b72 : ∀ n : ℕ, 7201 ≤ n → n ≤ 7300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 9; exact W 10; exact W 147; exact W 78; exact W 13; exact W 0; exact W 21
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 93; exact W 4; exact W 3
  exact W 30; exact W 11; exact W 0; exact W 9; exact W 8; exact W 15; exact W 30; exact W 5
  exact W 12; exact W 105; exact W 16; exact W 9; exact W 0; exact W 17; exact W 12; exact W 21
  exact W 4; exact W 75; exact W 48; exact W 7; exact W 0; exact W 9; exact W 110; exact W 3
  exact W 12; exact W 5; exact W 0; exact W 243; exact W 2; exact W 87; exact W 0; exact W 5
  exact W 72; exact W 3; exact W 32; exact W 45; exact W 0; exact W 43; exact W 42; exact W 27
  exact W 50; exact W 39; exact W 48; exact W 23; exact W 48; exact W 69; exact W 20; exact W 45
  exact W 18; exact W 55; exact W 30; exact W 15; exact W 40; exact W 27; exact W 60; exact W 25
  exact W 36; exact W 255; exact W 22; exact W 33; exact W 30; exact W 31; exact W 42; exact W 27
  exact W 28; exact W 39; exact W 0; exact W 37; exact W 48; exact W 165; exact W 34; exact W 45
  exact W 42; exact W 7; exact W 78; exact W 39; exact W 40; exact W 57; exact W 12; exact W 13
  exact W 0; exact W 51; exact W 52; exact W 93

open OMA in
theorem OMA.b73 : ∀ n : ℕ, 7301 ≤ n → n ≤ 7400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 48; exact W 5; exact W 6; exact W 153; exact W 112; exact W 63; exact W 0; exact W 1
  exact W 0; exact W 123; exact W 58; exact W 99; exact W 120; exact W 7; exact W 6; exact W 33
  exact W 34; exact W 75; exact W 12; exact W 11; exact W 0; exact W 111; exact W 26; exact W 27
  exact W 132; exact W 5; exact W 6; exact W 21; exact W 20; exact W 21; exact W 0; exact W 1
  exact W 0; exact W 123; exact W 14; exact W 15; exact W 144; exact W 31; exact W 30; exact W 9
  exact W 8; exact W 9; exact W 90; exact W 107; exact W 24; exact W 135; exact W 64; exact W 111
  exact W 0; exact W 1; exact W 0; exact W 99; exact W 106; exact W 57; exact W 102; exact W 103
  exact W 36; exact W 75; exact W 10; exact W 9; exact W 168; exact W 31; exact W 30; exact W 117
  exact W 68; exact W 45; exact W 84; exact W 121; exact W 0; exact W 63; exact W 22; exact W 21
  exact W 126; exact W 43; exact W 42; exact W 123; exact W 56; exact W 81; exact W 72; exact W 31
  exact W 12; exact W 51; exact W 34; exact W 33; exact W 102; exact W 65; exact W 90; exact W 135
  exact W 68; exact W 21; exact W 42; exact W 41; exact W 0; exact W 63; exact W 62; exact W 63
  exact W 90; exact W 89; exact W 78; exact W 51

open OMA in
theorem OMA.b74 : ∀ n : ℕ, 7401 ≤ n → n ≤ 7500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 32; exact W 9; exact W 54; exact W 53; exact W 12; exact W 75; exact W 74; exact W 99
  exact W 78; exact W 41; exact W 0; exact W 105; exact W 20; exact W 3; exact W 66; exact W 65
  exact W 0; exact W 69; exact W 68; exact W 69; exact W 138; exact W 11; exact W 54; exact W 75
  exact W 8; exact W 33; exact W 96; exact W 59; exact W 60; exact W 99; exact W 20; exact W 189
  exact W 0; exact W 17; exact W 24; exact W 87; exact W 20; exact W 21; exact W 90; exact W 47
  exact W 48; exact W 9; exact W 74; exact W 33; exact W 12; exact W 13; exact W 30; exact W 99
  exact W 32; exact W 39; exact W 0; exact W 35; exact W 36; exact W 3; exact W 4; exact W 105
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 28; exact W 45; exact W 114; exact W 13
  exact W 72; exact W 15; exact W 10; exact W 9; exact W 12; exact W 11; exact W 78; exact W 15
  exact W 14; exact W 15; exact W 24; exact W 65; exact W 0; exact W 21; exact W 2; exact W 69
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 75; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 32; exact W 15; exact W 6; exact W 5; exact W 78; exact W 45
  exact W 10; exact W 9; exact W 0; exact W 23

open OMA in
theorem OMA.b75 : ∀ n : ℕ, 7501 ≤ n → n ≤ 7600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 90; exact W 15; exact W 4; exact W 45; exact W 18; exact W 17; exact W 0; exact W 9
  exact W 20; exact W 51; exact W 12; exact W 5; exact W 24; exact W 15; exact W 8; exact W 57
  exact W 0; exact W 11; exact W 30; exact W 3; exact W 40; exact W 15; exact W 0; exact W 17
  exact W 36; exact W 3; exact W 10; exact W 21; exact W 0; exact W 7; exact W 42; exact W 9
  exact W 4; exact W 27; exact W 6; exact W 13; exact W 0; exact W 9; exact W 2; exact W 33
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 57; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 10; exact W 135; exact W 6; exact W 5; exact W 6; exact W 27
  exact W 16; exact W 81; exact W 0; exact W 1; exact W 0; exact W 15; exact W 14; exact W 27
  exact W 18; exact W 7; exact W 6; exact W 9; exact W 8; exact W 21; exact W 12; exact W 11
  exact W 0; exact W 15; exact W 2; exact W 15; exact W 0; exact W 5; exact W 42; exact W 3
  exact W 8; exact W 9; exact W 0; exact W 7; exact W 36; exact W 3; exact W 4; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 10; exact W 45; exact W 12; exact W 7
  exact W 6; exact W 9; exact W 8; exact W 39

open OMA in
theorem OMA.b76 : ∀ n : ℕ, 7601 ≤ n → n ≤ 7700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 19; exact W 0; exact W 45; exact W 2; exact W 15; exact W 0; exact W 31
  exact W 60; exact W 33; exact W 28; exact W 9; exact W 30; exact W 7; exact W 24; exact W 27
  exact W 26; exact W 69; exact W 30; exact W 29; exact W 0; exact W 81; exact W 16; exact W 63
  exact W 18; exact W 23; exact W 54; exact W 21; exact W 40; exact W 9; exact W 42; exact W 11
  exact W 84; exact W 57; exact W 14; exact W 33; exact W 54; exact W 31; exact W 0; exact W 33
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 24; exact W 3; exact W 26; exact W 75
  exact W 0; exact W 67; exact W 30; exact W 75; exact W 46; exact W 15; exact W 48; exact W 13
  exact W 66; exact W 15; exact W 10; exact W 21; exact W 12; exact W 19; exact W 24; exact W 165
  exact W 16; exact W 75; exact W 24; exact W 19; exact W 0; exact W 21; exact W 2; exact W 51
  exact W 0; exact W 25; exact W 6; exact W 27; exact W 4; exact W 9; exact W 138; exact W 7
  exact W 0; exact W 9; exact W 34; exact W 3; exact W 42; exact W 5; exact W 0; exact W 15
  exact W 2; exact W 9; exact W 0; exact W 11; exact W 6; exact W 135; exact W 4; exact W 27
  exact W 6; exact W 25; exact W 0; exact W 27

open OMA in
theorem OMA.b77 : ∀ n : ℕ, 7701 ≤ n → n ≤ 7800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 15; exact W 0; exact W 13; exact W 18; exact W 117; exact W 16; exact W 9
  exact W 18; exact W 7; exact W 12; exact W 105; exact W 10; exact W 27; exact W 12; exact W 25
  exact W 0; exact W 75; exact W 38; exact W 3; exact W 72; exact W 5; exact W 0; exact W 33
  exact W 2; exact W 27; exact W 0; exact W 25; exact W 12; exact W 27; exact W 28; exact W 9
  exact W 60; exact W 7; exact W 18; exact W 87; exact W 20; exact W 15; exact W 90; exact W 13
  exact W 0; exact W 15; exact W 16; exact W 45; exact W 72; exact W 43; exact W 6; exact W 45
  exact W 8; exact W 9; exact W 78; exact W 65; exact W 0; exact W 63; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 33; exact W 62; exact W 171; exact W 60; exact W 65
  exact W 24; exact W 63; exact W 26; exact W 99; exact W 180; exact W 47; exact W 18; exact W 45
  exact W 16; exact W 15; exact W 18; exact W 17; exact W 90; exact W 51; exact W 38; exact W 93
  exact W 138; exact W 41; exact W 84; exact W 57; exact W 32; exact W 87; exact W 30; exact W 29
  exact W 0; exact W 33; exact W 2; exact W 75; exact W 0; exact W 35; exact W 72; exact W 105
  exact W 44; exact W 75; exact W 42; exact W 41

open OMA in
theorem OMA.b78 : ∀ n : ℕ, 7801 ≤ n → n ≤ 7900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 78; exact W 75; exact W 14; exact W 63; exact W 12; exact W 17; exact W 66; exact W 15
  exact W 20; exact W 57; exact W 18; exact W 55; exact W 54; exact W 87; exact W 26; exact W 57
  exact W 0; exact W 59; exact W 60; exact W 3; exact W 32; exact W 105; exact W 0; exact W 83
  exact W 102; exact W 3; exact W 74; exact W 39; exact W 0; exact W 37; exact W 42; exact W 9
  exact W 40; exact W 45; exact W 6; exact W 43; exact W 96; exact W 15; exact W 80; exact W 87
  exact W 0; exact W 25; exact W 84; exact W 195; exact W 22; exact W 87; exact W 6; exact W 19
  exact W 162; exact W 27; exact W 22; exact W 99; exact W 0; exact W 13; exact W 96; exact W 27
  exact W 16; exact W 69; exact W 18; exact W 7; exact W 72; exact W 21; exact W 10; exact W 147
  exact W 12; exact W 13; exact W 0; exact W 15; exact W 80; exact W 3; exact W 30; exact W 5
  exact W 0; exact W 33; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 129; exact W 0; exact W 17; exact W 126; exact W 33; exact W 14; exact W 129
  exact W 12; exact W 11; exact W 102; exact W 9; exact W 14; exact W 195; exact W 12; exact W 23
  exact W 30; exact W 21; exact W 20; exact W 27

open OMA in
theorem OMA.b79 : ∀ n : ℕ, 7901 ≤ n → n ≤ 8000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 25; exact W 24; exact W 3; exact W 22; exact W 27; exact W 0; exact W 25
  exact W 42; exact W 9; exact W 38; exact W 39; exact W 6; exact W 13; exact W 36; exact W 33
  exact W 10; exact W 45; exact W 0; exact W 13; exact W 42; exact W 15; exact W 4; exact W 135
  exact W 24; exact W 7; exact W 0; exact W 9; exact W 22; exact W 3; exact W 78; exact W 5
  exact W 0; exact W 15; exact W 2; exact W 57; exact W 0; exact W 11; exact W 12; exact W 99
  exact W 8; exact W 9; exact W 6; exact W 7; exact W 18; exact W 63; exact W 46; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 129; exact W 86; exact W 213; exact W 54; exact W 7
  exact W 6; exact W 51; exact W 52; exact W 33; exact W 78; exact W 55; exact W 0; exact W 45
  exact W 28; exact W 87; exact W 114; exact W 41; exact W 42; exact W 69; exact W 22; exact W 21
  exact W 36; exact W 37; exact W 42; exact W 93; exact W 40; exact W 15; exact W 30; exact W 29
  exact W 30; exact W 99; exact W 34; exact W 33; exact W 84; exact W 23; exact W 24; exact W 51
  exact W 70; exact W 27; exact W 90; exact W 109; exact W 0; exact W 45; exact W 44; exact W 63
  exact W 90; exact W 61; exact W 210; exact W 81

open OMA in
theorem OMA.b80 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 8; exact W 9; exact W 66; exact W 55; exact W 12; exact W 87; exact W 74; exact W 45
  exact W 0; exact W 1; exact W 0; exact W 75; exact W 4; exact W 3; exact W 66; exact W 23
  exact W 0; exact W 69; exact W 68; exact W 69; exact W 72; exact W 59; exact W 30; exact W 15
  exact W 14; exact W 33; exact W 90; exact W 11; exact W 150; exact W 81; exact W 22; exact W 21
  exact W 84; exact W 25; exact W 18; exact W 87; exact W 44; exact W 21; exact W 0; exact W 29
  exact W 48; exact W 105; exact W 26; exact W 117; exact W 36; exact W 7; exact W 54; exact W 39
  exact W 10; exact W 39; exact W 42; exact W 35; exact W 0; exact W 15; exact W 38; exact W 3
  exact W 174; exact W 65; exact W 0; exact W 21; exact W 8; exact W 99; exact W 24; exact W 5
  exact W 102; exact W 27; exact W 14; exact W 141; exact W 0; exact W 11; exact W 18; exact W 165
  exact W 14; exact W 15; exact W 6; exact W 17; exact W 24; exact W 9; exact W 10; exact W 21
  exact W 0; exact W 29; exact W 150; exact W 3; exact W 4; exact W 75; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 75; exact W 0; exact W 7; exact W 6; exact W 15
  exact W 4; exact W 81; exact W 12; exact W 11

open OMA in
theorem OMA.b81 : ∀ n : ℕ, 8101 ≤ n → n ≤ 8200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 9; exact W 14; exact W 87; exact W 12; exact W 5; exact W 54; exact W 15
  exact W 8; exact W 51; exact W 0; exact W 11; exact W 54; exact W 3; exact W 46; exact W 63
  exact W 0; exact W 29; exact W 60; exact W 3; exact W 40; exact W 69; exact W 0; exact W 23
  exact W 36; exact W 45; exact W 34; exact W 39; exact W 18; exact W 37; exact W 30; exact W 15
  exact W 46; exact W 33; exact W 12; exact W 25; exact W 84; exact W 99; exact W 22; exact W 39
  exact W 30; exact W 19; exact W 90; exact W 27; exact W 22; exact W 45; exact W 0; exact W 31
  exact W 60; exact W 69; exact W 28; exact W 135; exact W 66; exact W 7; exact W 54; exact W 63
  exact W 10; exact W 105; exact W 12; exact W 49; exact W 0; exact W 69; exact W 16; exact W 3
  exact W 54; exact W 5; exact W 0; exact W 51; exact W 2; exact W 9; exact W 0; exact W 49
  exact W 6; exact W 57; exact W 4; exact W 15; exact W 54; exact W 31; exact W 0; exact W 57
  exact W 10; exact W 81; exact W 36; exact W 37; exact W 6; exact W 105; exact W 76; exact W 21
  exact W 42; exact W 19; exact W 0; exact W 45; exact W 26; exact W 15; exact W 24; exact W 25
  exact W 36; exact W 75; exact W 20; exact W 9

open OMA in
theorem OMA.b82 : ∀ n : ℕ, 8201 ≤ n → n ≤ 8300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 31; exact W 114; exact W 33; exact W 14; exact W 15; exact W 36; exact W 29
  exact W 0; exact W 63; exact W 20; exact W 21; exact W 174; exact W 5; exact W 6; exact W 147
  exact W 26; exact W 51; exact W 0; exact W 1; exact W 0; exact W 51; exact W 14; exact W 45
  exact W 6; exact W 5; exact W 6; exact W 9; exact W 8; exact W 39; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 27; exact W 0; exact W 5; exact W 30; exact W 3
  exact W 22; exact W 21; exact W 0; exact W 25; exact W 24; exact W 27; exact W 16; exact W 15
  exact W 138; exact W 13; exact W 18; exact W 21; exact W 10; exact W 33; exact W 18; exact W 13
  exact W 36; exact W 15; exact W 28; exact W 27; exact W 30; exact W 25; exact W 0; exact W 27
  exact W 22; exact W 3; exact W 24; exact W 5; exact W 0; exact W 27; exact W 2; exact W 39
  exact W 0; exact W 37; exact W 12; exact W 153; exact W 14; exact W 9; exact W 108; exact W 7
  exact W 12; exact W 9; exact W 10; exact W 93; exact W 12; exact W 43; exact W 0; exact W 141
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 33
  exact W 0; exact W 55; exact W 12; exact W 63

open OMA in
theorem OMA.b83 : ∀ n : ℕ, 8301 ≤ n → n ≤ 8400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 9; exact W 60; exact W 7; exact W 12; exact W 63; exact W 10; exact W 21
  exact W 78; exact W 19; exact W 0; exact W 75; exact W 16; exact W 3; exact W 72; exact W 47
  exact W 0; exact W 45; exact W 50; exact W 9; exact W 48; exact W 31; exact W 6; exact W 105
  exact W 28; exact W 63; exact W 36; exact W 35; exact W 0; exact W 33; exact W 38; exact W 21
  exact W 36; exact W 43; exact W 18; exact W 93; exact W 26; exact W 51; exact W 48; exact W 23
  exact W 12; exact W 45; exact W 26; exact W 33; exact W 102; exact W 17; exact W 30; exact W 75
  exact W 20; exact W 39; exact W 78; exact W 35; exact W 0; exact W 183; exact W 64; exact W 63
  exact W 66; exact W 5; exact W 30; exact W 63; exact W 8; exact W 69; exact W 0; exact W 67
  exact W 12; exact W 3; exact W 56; exact W 51; exact W 0; exact W 7; exact W 18; exact W 75
  exact W 4; exact W 45; exact W 12; exact W 13; exact W 0; exact W 9; exact W 10; exact W 51
  exact W 162; exact W 5; exact W 6; exact W 153; exact W 116; exact W 33; exact W 0; exact W 1
  exact W 0; exact W 147; exact W 28; exact W 39; exact W 30; exact W 25; exact W 66; exact W 27
  exact W 34; exact W 21; exact W 30; exact W 23

open OMA in
theorem OMA.b84 : ∀ n : ℕ, 8401 ≤ n → n ≤ 8500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 138; exact W 111; exact W 16; exact W 15; exact W 18; exact W 17; exact W 54; exact W 21
  exact W 20; exact W 21; exact W 288; exact W 35; exact W 126; exact W 123; exact W 28; exact W 27
  exact W 30; exact W 29; exact W 0; exact W 123; exact W 2; exact W 45; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 69
  exact W 10; exact W 105; exact W 12; exact W 7; exact W 6; exact W 9; exact W 8; exact W 21
  exact W 72; exact W 19; exact W 0; exact W 57; exact W 2; exact W 15; exact W 0; exact W 19
  exact W 18; exact W 63; exact W 62; exact W 9; exact W 84; exact W 7; exact W 12; exact W 87
  exact W 10; exact W 69; exact W 168; exact W 41; exact W 0; exact W 39; exact W 74; exact W 3
  exact W 36; exact W 35; exact W 0; exact W 45; exact W 140; exact W 51; exact W 42; exact W 29
  exact W 54; exact W 27; exact W 46; exact W 45; exact W 186; exact W 35; exact W 48; exact W 33
  exact W 20; exact W 39; exact W 54; exact W 17; exact W 42; exact W 57; exact W 26; exact W 111
  exact W 120; exact W 23; exact W 30; exact W 45; exact W 46; exact W 27; exact W 48; exact W 67
  exact W 30; exact W 75; exact W 38; exact W 39

open OMA in
theorem OMA.b85 : ∀ n : ℕ, 8501 ≤ n → n ≤ 8600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 35; exact W 36; exact W 333; exact W 38; exact W 75; exact W 6; exact W 65
  exact W 90; exact W 63; exact W 10; exact W 51; exact W 0; exact W 13; exact W 48; exact W 93
  exact W 4; exact W 129; exact W 18; exact W 7; exact W 0; exact W 21; exact W 76; exact W 3
  exact W 12; exact W 13; exact W 0; exact W 15; exact W 8; exact W 9; exact W 162; exact W 5
  exact W 6; exact W 147; exact W 8; exact W 93; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 21; exact W 0; exact W 83; exact W 18; exact W 117; exact W 26; exact W 81
  exact W 48; exact W 13; exact W 12; exact W 129; exact W 10; exact W 27; exact W 18; exact W 17
  exact W 90; exact W 15; exact W 22; exact W 21; exact W 48; exact W 19; exact W 0; exact W 63
  exact W 44; exact W 123; exact W 30; exact W 5; exact W 30; exact W 27; exact W 28; exact W 9
  exact W 0; exact W 35; exact W 48; exact W 33; exact W 4; exact W 51; exact W 282; exact W 17
  exact W 0; exact W 45; exact W 40; exact W 45; exact W 12; exact W 13; exact W 60; exact W 75
  exact W 8; exact W 9; exact W 18; exact W 49; exact W 30; exact W 147; exact W 14; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 27

open OMA in
theorem OMA.b86 : ∀ n : ℕ, 8601 ≤ n → n ≤ 8700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 28; exact W 21; exact W 6; exact W 5; exact W 24; exact W 63; exact W 34; exact W 69
  exact W 0; exact W 13; exact W 12; exact W 15; exact W 14; exact W 15; exact W 78; exact W 7
  exact W 90; exact W 9; exact W 10; exact W 21; exact W 48; exact W 25; exact W 0; exact W 123
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 33; exact W 32; exact W 9
  exact W 36; exact W 7; exact W 6; exact W 27; exact W 10; exact W 9; exact W 30; exact W 41
  exact W 0; exact W 99; exact W 20; exact W 3; exact W 18; exact W 17; exact W 0; exact W 21
  exact W 20; exact W 27; exact W 42; exact W 11; exact W 24; exact W 27; exact W 8; exact W 33
  exact W 84; exact W 11; exact W 18; exact W 33; exact W 20; exact W 15; exact W 0; exact W 17
  exact W 24; exact W 3; exact W 26; exact W 21; exact W 0; exact W 7; exact W 42; exact W 9
  exact W 4; exact W 33; exact W 6; exact W 13; exact W 0; exact W 15; exact W 2; exact W 33
  exact W 0; exact W 55; exact W 6; exact W 15; exact W 4; exact W 45; exact W 6; exact W 11
  exact W 0; exact W 9; exact W 2; exact W 15; exact W 0; exact W 5; exact W 18; exact W 3
  exact W 16; exact W 9; exact W 0; exact W 7

open OMA in
theorem OMA.b87 : ∀ n : ℕ, 8701 ≤ n → n ≤ 8800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 39; exact W 4; exact W 15; exact W 36; exact W 7; exact W 0; exact W 39
  exact W 10; exact W 3; exact W 30; exact W 19; exact W 0; exact W 33; exact W 16; exact W 3
  exact W 24; exact W 19; exact W 0; exact W 21; exact W 32; exact W 9; exact W 24; exact W 17
  exact W 6; exact W 27; exact W 14; exact W 9; exact W 102; exact W 11; exact W 0; exact W 51
  exact W 14; exact W 3; exact W 72; exact W 5; exact W 0; exact W 45; exact W 2; exact W 21
  exact W 0; exact W 5; exact W 36; exact W 3; exact W 8; exact W 15; exact W 0; exact W 35
  exact W 12; exact W 3; exact W 10; exact W 111; exact W 0; exact W 7; exact W 24; exact W 63
  exact W 4; exact W 21; exact W 60; exact W 19; exact W 0; exact W 21; exact W 16; exact W 57
  exact W 18; exact W 13; exact W 36; exact W 15; exact W 38; exact W 9; exact W 78; exact W 11
  exact W 66; exact W 33; exact W 28; exact W 45; exact W 30; exact W 25; exact W 0; exact W 27
  exact W 2; exact W 21; exact W 0; exact W 23; exact W 54; exact W 33; exact W 34; exact W 51
  exact W 42; exact W 29; exact W 12; exact W 39; exact W 10; exact W 147; exact W 12; exact W 35
  exact W 66; exact W 51; exact W 20; exact W 21

open OMA in
theorem OMA.b88 : ∀ n : ℕ, 8801 ≤ n → n ≤ 8900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 19; exact W 0; exact W 57; exact W 2; exact W 87; exact W 0; exact W 29
  exact W 30; exact W 27; exact W 8; exact W 9; exact W 6; exact W 7; exact W 78; exact W 33
  exact W 14; exact W 105; exact W 0; exact W 1; exact W 0; exact W 15; exact W 16; exact W 63
  exact W 6; exact W 5; exact W 66; exact W 9; exact W 8; exact W 9; exact W 0; exact W 29
  exact W 30; exact W 3; exact W 4; exact W 57; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 20; exact W 21; exact W 6; exact W 5; exact W 42; exact W 15; exact W 16; exact W 45
  exact W 0; exact W 11; exact W 12; exact W 15; exact W 14; exact W 33; exact W 6; exact W 7
  exact W 36; exact W 9; exact W 28; exact W 81; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 27; exact W 0; exact W 19; exact W 132; exact W 63; exact W 22; exact W 51
  exact W 90; exact W 13; exact W 12; exact W 57; exact W 10; exact W 15; exact W 72; exact W 13
  exact W 42; exact W 51; exact W 46; exact W 45; exact W 48; exact W 37; exact W 0; exact W 81
  exact W 40; exact W 3; exact W 42; exact W 31; exact W 0; exact W 57; exact W 28; exact W 33
  exact W 36; exact W 31; exact W 168; exact W 33

open OMA in
theorem OMA.b89 : ∀ n : ℕ, 8901 ≤ n → n ≤ 9000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 40; exact W 39; exact W 66; exact W 37; exact W 18; exact W 45; exact W 44; exact W 15
  exact W 42; exact W 23; exact W 18; exact W 51; exact W 20; exact W 27; exact W 48; exact W 53
  exact W 24; exact W 51; exact W 32; exact W 81; exact W 90; exact W 29; exact W 0; exact W 75
  exact W 38; exact W 3; exact W 234; exact W 5; exact W 0; exact W 69; exact W 2; exact W 9
  exact W 0; exact W 67; exact W 6; exact W 75; exact W 4; exact W 75; exact W 72; exact W 11
  exact W 0; exact W 9; exact W 20; exact W 57; exact W 84; exact W 5; exact W 24; exact W 15
  exact W 20; exact W 21; exact W 0; exact W 11; exact W 60; exact W 87; exact W 14; exact W 15
  exact W 6; exact W 71; exact W 198; exact W 9; exact W 10; exact W 39; exact W 0; exact W 35
  exact W 36; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 39
  exact W 40; exact W 33; exact W 24; exact W 25; exact W 36; exact W 159; exact W 28; exact W 87
  exact W 18; exact W 19; exact W 60; exact W 15; exact W 14; exact W 15; exact W 24; exact W 19
  exact W 18; exact W 21; exact W 20; exact W 21; exact W 144; exact W 65; exact W 54; exact W 33
  exact W 46; exact W 69; exact W 0; exact W 1

open OMA in
theorem OMA.b90 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 39; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 201
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 15; exact W 14; exact W 75
  exact W 156; exact W 11; exact W 48; exact W 9; exact W 8; exact W 21; exact W 186; exact W 17
  exact W 18; exact W 15; exact W 14; exact W 15; exact W 0; exact W 19; exact W 18; exact W 171
  exact W 26; exact W 33; exact W 6; exact W 7; exact W 30; exact W 171; exact W 10; exact W 27
  exact W 0; exact W 1; exact W 0; exact W 15; exact W 4; exact W 3; exact W 114; exact W 19
  exact W 0; exact W 9; exact W 8; exact W 39; exact W 84; exact W 5; exact W 12; exact W 105
  exact W 46; exact W 9; exact W 0; exact W 31; exact W 48; exact W 99; exact W 4; exact W 63
  exact W 96; exact W 25; exact W 0; exact W 69; exact W 40; exact W 21; exact W 102; exact W 31
  exact W 30; exact W 63; exact W 16; exact W 27; exact W 126; exact W 49; exact W 12; exact W 81
  exact W 22; exact W 69; exact W 54; exact W 25; exact W 18; exact W 75; exact W 46; exact W 21
  exact W 48; exact W 47; exact W 0; exact W 81; exact W 34; exact W 87; exact W 66; exact W 37
  exact W 6; exact W 39; exact W 58; exact W 9

open OMA in
theorem OMA.b91 : ∀ n : ℕ, 9101 ≤ n → n ≤ 9200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 60; exact W 35; exact W 0; exact W 105; exact W 46; exact W 3; exact W 66; exact W 49
  exact W 0; exact W 51; exact W 62; exact W 21; exact W 114; exact W 23; exact W 12; exact W 57
  exact W 104; exact W 9; exact W 90; exact W 17; exact W 12; exact W 81; exact W 14; exact W 33
  exact W 84; exact W 35; exact W 0; exact W 99; exact W 70; exact W 3; exact W 72; exact W 5
  exact W 0; exact W 75; exact W 2; exact W 45; exact W 0; exact W 35; exact W 12; exact W 81
  exact W 32; exact W 9; exact W 84; exact W 7; exact W 12; exact W 135; exact W 10; exact W 39
  exact W 12; exact W 23; exact W 0; exact W 141; exact W 20; exact W 3; exact W 18; exact W 5
  exact W 0; exact W 99; exact W 2; exact W 27; exact W 0; exact W 11; exact W 36; exact W 213
  exact W 8; exact W 15; exact W 6; exact W 31; exact W 12; exact W 33; exact W 10; exact W 15
  exact W 0; exact W 13; exact W 24; exact W 117; exact W 4; exact W 21; exact W 42; exact W 7
  exact W 0; exact W 21; exact W 26; exact W 3; exact W 24; exact W 13; exact W 0; exact W 15
  exact W 32; exact W 9; exact W 18; exact W 11; exact W 6; exact W 33; exact W 8; exact W 45
  exact W 24; exact W 11; exact W 0; exact W 27

open OMA in
theorem OMA.b92 : ∀ n : ℕ, 9201 ≤ n → n ≤ 9300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 75; exact W 0; exact W 5; exact W 72; exact W 3; exact W 20; exact W 75
  exact W 0; exact W 11; exact W 30; exact W 9; exact W 14; exact W 27; exact W 6; exact W 65
  exact W 60; exact W 9; exact W 20; exact W 21; exact W 0; exact W 19; exact W 96; exact W 3
  exact W 16; exact W 93; exact W 0; exact W 29; exact W 48; exact W 9; exact W 10; exact W 45
  exact W 6; exact W 7; exact W 48; exact W 75; exact W 56; exact W 39; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 34; exact W 93; exact W 36; exact W 37; exact W 90; exact W 9
  exact W 8; exact W 69; exact W 30; exact W 25; exact W 66; exact W 27; exact W 28; exact W 147
  exact W 0; exact W 19; exact W 18; exact W 21; exact W 20; exact W 21; exact W 60; exact W 55
  exact W 78; exact W 27; exact W 10; exact W 69; exact W 12; exact W 13; exact W 72; exact W 51
  exact W 46; exact W 75; exact W 18; exact W 35; exact W 0; exact W 141; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 8; exact W 105; exact W 6; exact W 5
  exact W 48; exact W 33; exact W 50; exact W 51; exact W 0; exact W 17; exact W 54; exact W 15
  exact W 14; exact W 21; exact W 42; exact W 19

open OMA in
theorem OMA.b93 : ∀ n : ℕ, 9301 ≤ n → n ≤ 9400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 9; exact W 20; exact W 117; exact W 66; exact W 13; exact W 30; exact W 15
  exact W 28; exact W 27; exact W 0; exact W 29; exact W 30; exact W 57; exact W 4; exact W 33
  exact W 6; exact W 25; exact W 0; exact W 93; exact W 2; exact W 81; exact W 0; exact W 13
  exact W 138; exact W 15; exact W 16; exact W 9; exact W 48; exact W 7; exact W 12; exact W 9
  exact W 10; exact W 15; exact W 42; exact W 13; exact W 0; exact W 81; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 33; exact W 4; exact W 3; exact W 24; exact W 29
  exact W 0; exact W 27; exact W 40; exact W 69; exact W 60; exact W 17; exact W 36; exact W 15
  exact W 14; exact W 39; exact W 18; exact W 11; exact W 42; exact W 51; exact W 14; exact W 27
  exact W 54; exact W 25; exact W 24; exact W 45; exact W 28; exact W 21; exact W 0; exact W 31
  exact W 24; exact W 3; exact W 38; exact W 27; exact W 0; exact W 35; exact W 42; exact W 39
  exact W 10; exact W 39; exact W 90; exact W 7; exact W 36; exact W 45; exact W 10; exact W 45
  exact W 48; exact W 13; exact W 0; exact W 21; exact W 44; exact W 3; exact W 18; exact W 25
  exact W 0; exact W 21; exact W 22; exact W 3

open OMA in
theorem OMA.b94 : ∀ n : ℕ, 9401 ≤ n → n ≤ 9500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 11; exact W 0; exact W 27; exact W 8; exact W 15; exact W 30; exact W 5
  exact W 12; exact W 69; exact W 8; exact W 9; exact W 0; exact W 17; exact W 18; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 87
  exact W 6; exact W 5; exact W 6; exact W 9; exact W 8; exact W 9; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 21
  exact W 20; exact W 21; exact W 24; exact W 23; exact W 102; exact W 15; exact W 14; exact W 15
  exact W 12; exact W 11; exact W 12; exact W 15; exact W 14; exact W 57; exact W 18; exact W 17
  exact W 54; exact W 21; exact W 20; exact W 141; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 45; exact W 0; exact W 5; exact W 78; exact W 3; exact W 8; exact W 39
  exact W 0; exact W 37; exact W 36; exact W 3; exact W 14; exact W 135; exact W 0; exact W 17
  exact W 132; exact W 9; exact W 50; exact W 63; exact W 6; exact W 25; exact W 24; exact W 9
  exact W 22; exact W 57; exact W 0; exact W 19; exact W 54; exact W 3; exact W 16; exact W 105
  exact W 0; exact W 35; exact W 102; exact W 21

open OMA in
theorem OMA.b95 : ∀ n : ℕ, 9501 ≤ n → n ≤ 9600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 99; exact W 30; exact W 7; exact W 42; exact W 15; exact W 40; exact W 105
  exact W 12; exact W 37; exact W 0; exact W 21; exact W 34; exact W 117; exact W 18; exact W 5
  exact W 84; exact W 21; exact W 28; exact W 81; exact W 0; exact W 11; exact W 90; exact W 27
  exact W 14; exact W 87; exact W 6; exact W 91; exact W 18; exact W 9; exact W 20; exact W 69
  exact W 0; exact W 13; exact W 96; exact W 3; exact W 64; exact W 75; exact W 0; exact W 7
  exact W 78; exact W 9; exact W 4; exact W 105; exact W 6; exact W 55; exact W 0; exact W 75
  exact W 2; exact W 111; exact W 0; exact W 61; exact W 90; exact W 33; exact W 58; exact W 45
  exact W 66; exact W 61; exact W 120; exact W 27; exact W 40; exact W 51; exact W 24; exact W 67
  exact W 54; exact W 153; exact W 20; exact W 129; exact W 18; exact W 31; exact W 60; exact W 51
  exact W 40; exact W 27; exact W 54; exact W 25; exact W 66; exact W 45; exact W 40; exact W 33
  exact W 42; exact W 31; exact W 36; exact W 45; exact W 34; exact W 75; exact W 0; exact W 41
  exact W 42; exact W 39; exact W 40; exact W 129; exact W 96; exact W 7; exact W 48; exact W 123
  exact W 46; exact W 51; exact W 78; exact W 13

open OMA in
theorem OMA.b96 : ∀ n : ℕ, 9601 ≤ n → n ≤ 9700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 141; exact W 16; exact W 57; exact W 18; exact W 55; exact W 6; exact W 21
  exact W 22; exact W 9; exact W 78; exact W 11; exact W 0; exact W 63; exact W 14; exact W 3
  exact W 126; exact W 5; exact W 0; exact W 69; exact W 2; exact W 9; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 45
  exact W 10; exact W 15; exact W 84; exact W 7; exact W 6; exact W 51; exact W 10; exact W 9
  exact W 102; exact W 19; exact W 0; exact W 105; exact W 16; exact W 3; exact W 96; exact W 29
  exact W 0; exact W 27; exact W 28; exact W 9; exact W 24; exact W 23; exact W 6; exact W 33
  exact W 110; exact W 39; exact W 30; exact W 17; exact W 0; exact W 129; exact W 14; exact W 15
  exact W 78; exact W 23; exact W 54; exact W 81; exact W 8; exact W 9; exact W 48; exact W 49
  exact W 24; exact W 45; exact W 14; exact W 45; exact W 0; exact W 1; exact W 0; exact W 159
  exact W 38; exact W 39; exact W 6; exact W 5; exact W 36; exact W 57; exact W 10; exact W 9
  exact W 0; exact W 29; exact W 30; exact W 141; exact W 4; exact W 45; exact W 72; exact W 47
  exact W 0; exact W 21; exact W 20; exact W 21

open OMA in
theorem OMA.b97 : ∀ n : ℕ, 9701 ≤ n → n ≤ 9800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 150; exact W 41; exact W 84; exact W 15; exact W 16; exact W 27; exact W 84; exact W 11
  exact W 12; exact W 33; exact W 22; exact W 69; exact W 36; exact W 25; exact W 18; exact W 27
  exact W 74; exact W 21; exact W 0; exact W 1; exact W 0; exact W 45; exact W 26; exact W 45
  exact W 204; exact W 7; exact W 6; exact W 39; exact W 10; exact W 9; exact W 12; exact W 11
  exact W 0; exact W 15; exact W 14; exact W 3; exact W 114; exact W 5; exact W 0; exact W 51
  exact W 2; exact W 45; exact W 0; exact W 5; exact W 24; exact W 3; exact W 70; exact W 69
  exact W 0; exact W 17; exact W 18; exact W 255; exact W 14; exact W 15; exact W 12; exact W 13
  exact W 24; exact W 9; exact W 10; exact W 21; exact W 42; exact W 19; exact W 24; exact W 75
  exact W 16; exact W 45; exact W 0; exact W 1; exact W 0; exact W 21; exact W 32; exact W 39
  exact W 30; exact W 7; exact W 6; exact W 27; exact W 10; exact W 9; exact W 12; exact W 11
  exact W 0; exact W 105; exact W 34; exact W 3; exact W 18; exact W 5; exact W 0; exact W 45
  exact W 2; exact W 21; exact W 0; exact W 11; exact W 24; exact W 45; exact W 8; exact W 15
  exact W 6; exact W 31; exact W 12; exact W 33

open OMA in
theorem OMA.b98 : ∀ n : ℕ, 9801 ≤ n → n ≤ 9900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 15; exact W 0; exact W 13; exact W 24; exact W 117; exact W 4; exact W 21
  exact W 42; exact W 7; exact W 0; exact W 21; exact W 26; exact W 3; exact W 24; exact W 13
  exact W 0; exact W 15; exact W 32; exact W 9; exact W 18; exact W 11; exact W 6; exact W 33
  exact W 8; exact W 45; exact W 24; exact W 11; exact W 0; exact W 27; exact W 2; exact W 51
  exact W 0; exact W 5; exact W 24; exact W 3; exact W 20; exact W 21; exact W 0; exact W 11
  exact W 30; exact W 9; exact W 14; exact W 15; exact W 6; exact W 13; exact W 36; exact W 9
  exact W 10; exact W 21; exact W 0; exact W 19; exact W 114; exact W 3; exact W 4; exact W 27
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 10; exact W 45; exact W 24; exact W 7
  exact W 6; exact W 63; exact W 16; exact W 39; exact W 18; exact W 13; exact W 0; exact W 15
  exact W 14; exact W 57; exact W 132; exact W 25; exact W 6; exact W 45; exact W 8; exact W 21
  exact W 42; exact W 25; exact W 0; exact W 45; exact W 2; exact W 15; exact W 0; exact W 85
  exact W 18; exact W 33; exact W 32; exact W 9; exact W 36; exact W 7; exact W 12; exact W 45
  exact W 10; exact W 69; exact W 42; exact W 29

open OMA in
theorem OMA.b99 : ∀ n : ℕ, 9901 ≤ n → n ≤ 10000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 135; exact W 20; exact W 3; exact W 18; exact W 23; exact W 0; exact W 21
  exact W 22; exact W 39; exact W 168; exact W 11; exact W 54; exact W 27; exact W 8; exact W 15
  exact W 150; exact W 11; exact W 12; exact W 87; exact W 20; exact W 51; exact W 0; exact W 17
  exact W 24; exact W 3; exact W 4; exact W 21; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 74; exact W 33; exact W 6; exact W 5; exact W 30; exact W 99; exact W 10; exact W 9
  exact W 0; exact W 125; exact W 126; exact W 93; exact W 4; exact W 63; exact W 60; exact W 19
  exact W 0; exact W 111; exact W 22; exact W 21; exact W 114; exact W 13; exact W 54; exact W 105
  exact W 16; exact W 9; exact W 102; exact W 77; exact W 12; exact W 75; exact W 76; exact W 105
  exact W 42; exact W 43; exact W 0; exact W 39; exact W 38; exact W 3; exact W 120; exact W 65
  exact W 0; exact W 33; exact W 34; exact W 93; exact W 90; exact W 29; exact W 30; exact W 57
  exact W 58; exact W 111; exact W 54; exact W 53; exact W 54; exact W 147; exact W 20; exact W 21
  exact W 48; exact W 17; exact W 18; exact W 69; exact W 44; exact W 45; exact W 66; exact W 65
  exact W 96; exact W 69; exact W 68; exact W 69

open OMA in
theorem OMA.b100 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 60; exact W 35; exact W 36; exact W 63; exact W 32; exact W 33; exact W 0; exact W 1
  exact W 0; exact W 69; exact W 80; exact W 81; exact W 90; exact W 47; exact W 84; exact W 75
  exact W 44; exact W 51; exact W 132; exact W 47; exact W 48; exact W 15; exact W 14; exact W 15
  exact W 138; exact W 53; exact W 216; exact W 105; exact W 62; exact W 63; exact W 102; exact W 59
  exact W 60; exact W 27; exact W 26; exact W 63; exact W 0; exact W 1; exact W 0; exact W 99
  exact W 92; exact W 69; exact W 36; exact W 35; exact W 96; exact W 105; exact W 116; exact W 219
  exact W 12; exact W 11; exact W 42; exact W 15; exact W 14; exact W 15; exact W 48; exact W 47
  exact W 84; exact W 21; exact W 20; exact W 51; exact W 0; exact W 89; exact W 96; exact W 3
  exact W 4; exact W 27; exact W 0; exact W 1; exact W 0; exact W 9; exact W 32; exact W 105
  exact W 6; exact W 5; exact W 36; exact W 15; exact W 16; exact W 195; exact W 0; exact W 11
  exact W 12; exact W 21; exact W 16; exact W 15; exact W 6; exact W 7; exact W 156; exact W 51
  exact W 10; exact W 21; exact W 0; exact W 1; exact W 0; exact W 57; exact W 4; exact W 3
  exact W 6; exact W 5; exact W 0; exact W 33

open OMA in
theorem OMA.b101 : ∀ n : ℕ, 10101 ≤ n → n ≤ 10200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 9; exact W 0; exact W 35; exact W 6; exact W 27; exact W 4; exact W 69
  exact W 30; exact W 31; exact W 0; exact W 21; exact W 20; exact W 45; exact W 24; exact W 17
  exact W 24; exact W 15; exact W 20; exact W 21; exact W 18; exact W 11; exact W 54; exact W 45
  exact W 14; exact W 15; exact W 24; exact W 35; exact W 30; exact W 39; exact W 20; exact W 201
  exact W 0; exact W 35; exact W 24; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 50; exact W 33; exact W 6; exact W 5; exact W 174; exact W 15
  exact W 10; exact W 9; exact W 0; exact W 11; exact W 114; exact W 15; exact W 4; exact W 87
  exact W 6; exact W 19; exact W 0; exact W 9; exact W 2; exact W 195; exact W 0; exact W 5
  exact W 156; exact W 3; exact W 26; exact W 9; exact W 0; exact W 7; exact W 72; exact W 9
  exact W 4; exact W 225; exact W 6; exact W 17; exact W 0; exact W 15; exact W 2; exact W 87
  exact W 0; exact W 41; exact W 84; exact W 105; exact W 8; exact W 87; exact W 6; exact W 55
  exact W 78; exact W 21; exact W 32; exact W 51; exact W 0; exact W 17; exact W 126; exact W 15
  exact W 46; exact W 105; exact W 48; exact W 23

open OMA in
theorem OMA.b102 : ∀ n : ℕ, 10201 ≤ n → n ≤ 10300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 9; exact W 40; exact W 63; exact W 42; exact W 37; exact W 66; exact W 15
  exact W 50; exact W 33; exact W 0; exact W 31; exact W 54; exact W 33; exact W 38; exact W 57
  exact W 6; exact W 25; exact W 150; exact W 27; exact W 52; exact W 45; exact W 0; exact W 43
  exact W 48; exact W 33; exact W 16; exact W 129; exact W 18; exact W 37; exact W 72; exact W 21
  exact W 10; exact W 123; exact W 12; exact W 67; exact W 96; exact W 15; exact W 28; exact W 63
  exact W 18; exact W 31; exact W 0; exact W 93; exact W 2; exact W 87; exact W 0; exact W 5
  exact W 72; exact W 3; exact W 8; exact W 279; exact W 0; exact W 77; exact W 12; exact W 3
  exact W 10; exact W 15; exact W 0; exact W 7; exact W 168; exact W 9; exact W 4; exact W 105
  exact W 6; exact W 7; exact W 0; exact W 21; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 28; exact W 177; exact W 24; exact W 11; exact W 120; exact W 9
  exact W 8; exact W 39; exact W 30; exact W 17; exact W 18; exact W 15; exact W 14; exact W 15
  exact W 0; exact W 23; exact W 222; exact W 21; exact W 20; exact W 27; exact W 6; exact W 7
  exact W 24; exact W 39; exact W 32; exact W 33

open OMA in
theorem OMA.b103 : ∀ n : ℕ, 10301 ≤ n → n ≤ 10400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 33; exact W 16; exact W 63; exact W 6; exact W 5
  exact W 150; exact W 21; exact W 10; exact W 9; exact W 0; exact W 43; exact W 42; exact W 15
  exact W 4; exact W 15; exact W 18; exact W 17; exact W 0; exact W 9; exact W 10; exact W 315
  exact W 12; exact W 5; exact W 6; exact W 15; exact W 8; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 33; exact W 0; exact W 5; exact W 18; exact W 3
  exact W 28; exact W 369; exact W 0; exact W 13; exact W 12; exact W 45; exact W 10; exact W 81
  exact W 78; exact W 7; exact W 18; exact W 39; exact W 16; exact W 177; exact W 102; exact W 13
  exact W 0; exact W 69; exact W 70; exact W 39; exact W 30; exact W 29; exact W 6; exact W 27
  exact W 34; exact W 33; exact W 24; exact W 31; exact W 0; exact W 57; exact W 28; exact W 105
  exact W 60; exact W 17; exact W 54; exact W 87; exact W 56; exact W 21; exact W 48; exact W 11
  exact W 48; exact W 45; exact W 46; exact W 15; exact W 42; exact W 43; exact W 66; exact W 45
  exact W 68; exact W 69; exact W 0; exact W 35; exact W 36; exact W 63; exact W 4; exact W 63
  exact W 60; exact W 29; exact W 0; exact W 57

open OMA in
theorem OMA.b104 : ∀ n : ℕ, 10401 ≤ n → n ≤ 10500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 32; exact W 99; exact W 60; exact W 73; exact W 48; exact W 93; exact W 50; exact W 51
  exact W 18; exact W 19; exact W 42; exact W 21; exact W 14; exact W 15; exact W 72; exact W 17
  exact W 60; exact W 81; exact W 82; exact W 147; exact W 78; exact W 31; exact W 54; exact W 33
  exact W 34; exact W 27; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 99
  exact W 0; exact W 43; exact W 66; exact W 93; exact W 94; exact W 39; exact W 48; exact W 13
  exact W 12; exact W 15; exact W 10; exact W 15; exact W 12; exact W 13; exact W 180; exact W 15
  exact W 50; exact W 51; exact W 108; exact W 25; exact W 0; exact W 153; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 105; exact W 0; exact W 35
  exact W 12; exact W 33; exact W 10; exact W 9; exact W 132; exact W 7; exact W 42; exact W 15
  exact W 14; exact W 153; exact W 12; exact W 23; exact W 0; exact W 21; exact W 20; exact W 21
  exact W 18; exact W 5; exact W 30; exact W 147; exact W 28; exact W 27; exact W 0; exact W 11
  exact W 12; exact W 99; exact W 38; exact W 39; exact W 6; exact W 7; exact W 18; exact W 33
  exact W 34; exact W 69; exact W 0; exact W 1

open OMA in
theorem OMA.b105 : ∀ n : ℕ, 10501 ≤ n → n ≤ 10600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 111; exact W 26; exact W 27; exact W 162; exact W 7; exact W 6; exact W 21
  exact W 22; exact W 57; exact W 48; exact W 55; exact W 0; exact W 15; exact W 14; exact W 15
  exact W 84; exact W 41; exact W 120; exact W 87; exact W 8; exact W 9; exact W 36; exact W 65
  exact W 72; exact W 63; exact W 40; exact W 69; exact W 0; exact W 1; exact W 0; exact W 69
  exact W 34; exact W 33; exact W 72; exact W 23; exact W 60; exact W 51; exact W 62; exact W 27
  exact W 150; exact W 55; exact W 84; exact W 15; exact W 14; exact W 93; exact W 60; exact W 19
  exact W 18; exact W 51; exact W 38; exact W 75; exact W 54; exact W 53; exact W 42; exact W 57
  exact W 44; exact W 81; exact W 0; exact W 29; exact W 102; exact W 105; exact W 4; exact W 33
  exact W 36; exact W 35; exact W 0; exact W 39; exact W 38; exact W 57; exact W 42; exact W 41
  exact W 114; exact W 15; exact W 76; exact W 63; exact W 90; exact W 11; exact W 48; exact W 21
  exact W 50; exact W 15; exact W 24; exact W 17; exact W 54; exact W 27; exact W 20; exact W 75
  exact W 0; exact W 23; exact W 60; exact W 255; exact W 4; exact W 63; exact W 6; exact W 67
  exact W 0; exact W 9; exact W 2; exact W 87

open OMA in
theorem OMA.b106 : ∀ n : ℕ, 10601 ≤ n → n ≤ 10700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 5; exact W 36; exact W 3; exact W 8; exact W 105; exact W 0; exact W 19
  exact W 42; exact W 3; exact W 52; exact W 15; exact W 0; exact W 13; exact W 48; exact W 15
  exact W 10; exact W 21; exact W 12; exact W 7; exact W 90; exact W 9; exact W 16; exact W 27
  exact W 66; exact W 13; exact W 0; exact W 39; exact W 2; exact W 33; exact W 0; exact W 19
  exact W 6; exact W 33; exact W 4; exact W 135; exact W 30; exact W 25; exact W 0; exact W 27
  exact W 10; exact W 15; exact W 156; exact W 13; exact W 6; exact W 45; exact W 16; exact W 9
  exact W 18; exact W 37; exact W 0; exact W 39; exact W 14; exact W 3; exact W 54; exact W 55
  exact W 0; exact W 51; exact W 8; exact W 3; exact W 30; exact W 5; exact W 0; exact W 75
  exact W 2; exact W 165; exact W 0; exact W 41; exact W 18; exact W 39; exact W 20; exact W 15
  exact W 60; exact W 17; exact W 12; exact W 63; exact W 10; exact W 51; exact W 12; exact W 29
  exact W 30; exact W 51; exact W 26; exact W 27; exact W 54; exact W 23; exact W 0; exact W 21
  exact W 2; exact W 33; exact W 0; exact W 41; exact W 30; exact W 87; exact W 28; exact W 33
  exact W 84; exact W 11; exact W 12; exact W 9

open OMA in
theorem OMA.b107 : ∀ n : ℕ, 10701 ≤ n → n ≤ 10800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 51; exact W 36; exact W 77; exact W 18; exact W 75; exact W 16; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 26; exact W 57; exact W 24; exact W 7
  exact W 6; exact W 129; exact W 10; exact W 9; exact W 12; exact W 11; exact W 0; exact W 15
  exact W 14; exact W 3; exact W 120; exact W 5; exact W 0; exact W 117; exact W 2; exact W 21
  exact W 0; exact W 5; exact W 96; exact W 3; exact W 110; exact W 15; exact W 0; exact W 31
  exact W 12; exact W 111; exact W 10; exact W 87; exact W 36; exact W 7; exact W 24; exact W 135
  exact W 40; exact W 21; exact W 138; exact W 19; exact W 0; exact W 45; exact W 16; exact W 33
  exact W 24; exact W 95; exact W 30; exact W 21; exact W 28; exact W 9; exact W 96; exact W 25
  exact W 102; exact W 33; exact W 14; exact W 141; exact W 30; exact W 61; exact W 0; exact W 81
  exact W 64; exact W 63; exact W 84; exact W 5; exact W 54; exact W 69; exact W 68; exact W 9
  exact W 0; exact W 49; exact W 54; exact W 75; exact W 4; exact W 75; exact W 96; exact W 49
  exact W 0; exact W 9; exact W 62; exact W 39; exact W 54; exact W 5; exact W 42; exact W 57
  exact W 64; exact W 69; exact W 0; exact W 47

open OMA in
theorem OMA.b108 : ∀ n : ℕ, 10801 ≤ n → n ≤ 10900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 135; exact W 50; exact W 33; exact W 174; exact W 25; exact W 54; exact W 75
  exact W 28; exact W 21; exact W 72; exact W 41; exact W 24; exact W 33; exact W 16; exact W 45
  exact W 36; exact W 19; exact W 48; exact W 39; exact W 32; exact W 69; exact W 24; exact W 35
  exact W 36; exact W 27; exact W 56; exact W 39; exact W 30; exact W 31; exact W 0; exact W 51
  exact W 34; exact W 3; exact W 54; exact W 47; exact W 0; exact W 99; exact W 8; exact W 51
  exact W 42; exact W 5; exact W 114; exact W 45; exact W 8; exact W 15; exact W 0; exact W 11
  exact W 12; exact W 3; exact W 52; exact W 15; exact W 0; exact W 7; exact W 84; exact W 3
  exact W 4; exact W 129; exact W 0; exact W 1; exact W 0; exact W 195; exact W 4; exact W 3
  exact W 18; exact W 113; exact W 0; exact W 15; exact W 22; exact W 33; exact W 12; exact W 11
  exact W 36; exact W 15; exact W 8; exact W 15; exact W 96; exact W 11; exact W 12; exact W 99
  exact W 22; exact W 21; exact W 0; exact W 25; exact W 18; exact W 3; exact W 4; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 45; exact W 10; exact W 63; exact W 42; exact W 7
  exact W 6; exact W 39; exact W 10; exact W 9

open OMA in
theorem OMA.b109 : ∀ n : ℕ, 10901 ≤ n → n ≤ 11000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 48; exact W 35; exact W 0; exact W 45; exact W 44; exact W 3; exact W 306; exact W 41
  exact W 0; exact W 27; exact W 28; exact W 45; exact W 24; exact W 23; exact W 24; exact W 33
  exact W 56; exact W 129; exact W 30; exact W 17; exact W 18; exact W 255; exact W 14; exact W 15
  exact W 78; exact W 23; exact W 60; exact W 45; exact W 20; exact W 27; exact W 42; exact W 41
  exact W 24; exact W 45; exact W 44; exact W 147; exact W 0; exact W 1; exact W 0; exact W 87
  exact W 32; exact W 51; exact W 6; exact W 5; exact W 42; exact W 57; exact W 10; exact W 9
  exact W 0; exact W 97; exact W 42; exact W 105; exact W 4; exact W 93; exact W 18; exact W 17
  exact W 0; exact W 21; exact W 20; exact W 99; exact W 12; exact W 25; exact W 24; exact W 15
  exact W 8; exact W 27; exact W 120; exact W 11; exact W 78; exact W 33; exact W 22; exact W 15
  exact W 0; exact W 83; exact W 18; exact W 3; exact W 94; exact W 69; exact W 0; exact W 7
  exact W 78; exact W 45; exact W 4; exact W 75; exact W 102; exact W 7; exact W 0; exact W 15
  exact W 80; exact W 3; exact W 12; exact W 35; exact W 0; exact W 285; exact W 8; exact W 87
  exact W 60; exact W 5; exact W 60; exact W 27

open OMA in
theorem OMA.b110 : ∀ n : ℕ, 11001 ≤ n → n ≤ 11100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 92; exact W 45; exact W 0; exact W 55; exact W 66; exact W 153; exact W 20; exact W 51
  exact W 60; exact W 17; exact W 72; exact W 75; exact W 34; exact W 57; exact W 12; exact W 43
  exact W 30; exact W 39; exact W 40; exact W 27; exact W 48; exact W 35; exact W 36; exact W 45
  exact W 22; exact W 33; exact W 0; exact W 41; exact W 42; exact W 27; exact W 28; exact W 39
  exact W 54; exact W 85; exact W 48; exact W 33; exact W 10; exact W 45; exact W 240; exact W 47
  exact W 132; exact W 15; exact W 16; exact W 87; exact W 42; exact W 67; exact W 0; exact W 21
  exact W 22; exact W 63; exact W 162; exact W 5; exact W 6; exact W 105; exact W 28; exact W 63
  exact W 0; exact W 1; exact W 0; exact W 33; exact W 58; exact W 69; exact W 6; exact W 5
  exact W 6; exact W 93; exact W 20; exact W 81; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 14; exact W 87; exact W 18; exact W 7; exact W 6; exact W 9; exact W 8; exact W 33
  exact W 12; exact W 11; exact W 0; exact W 195; exact W 2; exact W 27; exact W 0; exact W 5
  exact W 30; exact W 3; exact W 22; exact W 21; exact W 0; exact W 23; exact W 24; exact W 117
  exact W 160; exact W 15; exact W 72; exact W 13

open OMA in
theorem OMA.b111 : ∀ n : ℕ, 11101 ≤ n → n ≤ 11200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 15; exact W 10; exact W 45; exact W 12; exact W 13; exact W 24; exact W 51
  exact W 22; exact W 39; exact W 132; exact W 19; exact W 0; exact W 45; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 51; exact W 28; exact W 9; exact W 36; exact W 7
  exact W 6; exact W 33; exact W 34; exact W 45; exact W 42; exact W 43; exact W 0; exact W 39
  exact W 16; exact W 15; exact W 42; exact W 23; exact W 24; exact W 21; exact W 20; exact W 9
  exact W 72; exact W 29; exact W 30; exact W 27; exact W 14; exact W 15; exact W 30; exact W 29
  exact W 0; exact W 63; exact W 20; exact W 21; exact W 60; exact W 5; exact W 6; exact W 87
  exact W 40; exact W 39; exact W 0; exact W 1; exact W 0; exact W 159; exact W 14; exact W 33
  exact W 6; exact W 5; exact W 6; exact W 9; exact W 8; exact W 87; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 63; exact W 0; exact W 19; exact W 18; exact W 63
  exact W 32; exact W 69; exact W 90; exact W 13; exact W 12; exact W 27; exact W 10; exact W 69
  exact W 72; exact W 71; exact W 60; exact W 21; exact W 20; exact W 45; exact W 18; exact W 47
  exact W 0; exact W 81; exact W 40; exact W 39

open OMA in
theorem OMA.b112 : ∀ n : ℕ, 11201 ≤ n → n ≤ 11300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 41; exact W 54; exact W 117; exact W 8; exact W 33; exact W 36; exact W 31
  exact W 48; exact W 33; exact W 40; exact W 39; exact W 0; exact W 37; exact W 42; exact W 45
  exact W 40; exact W 21; exact W 42; exact W 23; exact W 90; exact W 51; exact W 50; exact W 27
  exact W 48; exact W 13; exact W 30; exact W 15; exact W 32; exact W 57; exact W 138; exact W 19
  exact W 84; exact W 117; exact W 22; exact W 63; exact W 24; exact W 41; exact W 0; exact W 81
  exact W 2; exact W 45; exact W 0; exact W 67; exact W 6; exact W 33; exact W 4; exact W 9
  exact W 72; exact W 7; exact W 0; exact W 9; exact W 76; exact W 3; exact W 96; exact W 5
  exact W 0; exact W 15; exact W 2; exact W 177; exact W 0; exact W 11; exact W 24; exact W 87
  exact W 8; exact W 117; exact W 6; exact W 11; exact W 18; exact W 9; exact W 28; exact W 15
  exact W 0; exact W 13; exact W 24; exact W 3; exact W 34; exact W 21; exact W 0; exact W 7
  exact W 30; exact W 39; exact W 4; exact W 27; exact W 108; exact W 13; exact W 0; exact W 111
  exact W 10; exact W 39; exact W 30; exact W 19; exact W 6; exact W 117; exact W 16; exact W 57
  exact W 24; exact W 19; exact W 0; exact W 21

open OMA in
theorem OMA.b113 : ∀ n : ℕ, 11301 ≤ n → n ≤ 11400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 28; exact W 15; exact W 90; exact W 17; exact W 6; exact W 45; exact W 46; exact W 9
  exact W 138; exact W 11; exact W 0; exact W 39; exact W 40; exact W 3; exact W 36; exact W 5
  exact W 0; exact W 75; exact W 2; exact W 9; exact W 0; exact W 61; exact W 6; exact W 45
  exact W 4; exact W 27; exact W 66; exact W 41; exact W 0; exact W 69; exact W 20; exact W 21
  exact W 60; exact W 17; exact W 18; exact W 15; exact W 16; exact W 99; exact W 60; exact W 11
  exact W 12; exact W 69; exact W 26; exact W 93; exact W 24; exact W 47; exact W 36; exact W 75
  exact W 20; exact W 33; exact W 0; exact W 1; exact W 0; exact W 93; exact W 38; exact W 27
  exact W 36; exact W 41; exact W 108; exact W 9; exact W 8; exact W 75; exact W 84; exact W 35
  exact W 78; exact W 45; exact W 16; exact W 15; exact W 0; exact W 41; exact W 72; exact W 21
  exact W 20; exact W 63; exact W 24; exact W 7; exact W 60; exact W 105; exact W 58; exact W 63
  exact W 12; exact W 29; exact W 0; exact W 15; exact W 86; exact W 57; exact W 36; exact W 5
  exact W 78; exact W 21; exact W 8; exact W 75; exact W 0; exact W 43; exact W 42; exact W 3
  exact W 14; exact W 45; exact W 0; exact W 47

open OMA in
theorem OMA.b114 : ∀ n : ℕ, 11401 ≤ n → n ≤ 11500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 90; exact W 9; exact W 20; exact W 87; exact W 6; exact W 37; exact W 90; exact W 15
  exact W 58; exact W 27; exact W 0; exact W 59; exact W 30; exact W 135; exact W 22; exact W 87
  exact W 6; exact W 19; exact W 108; exact W 27; exact W 22; exact W 69; exact W 0; exact W 13
  exact W 42; exact W 57; exact W 16; exact W 75; exact W 18; exact W 7; exact W 120; exact W 39
  exact W 10; exact W 117; exact W 12; exact W 53; exact W 0; exact W 45; exact W 28; exact W 3
  exact W 30; exact W 5; exact W 0; exact W 45; exact W 2; exact W 147; exact W 0; exact W 49
  exact W 138; exact W 39; exact W 40; exact W 15; exact W 30; exact W 17; exact W 12; exact W 33
  exact W 10; exact W 129; exact W 12; exact W 23; exact W 132; exact W 219; exact W 20; exact W 27
  exact W 18; exact W 23; exact W 0; exact W 21; exact W 2; exact W 27; exact W 0; exact W 25
  exact W 30; exact W 75; exact W 8; exact W 225; exact W 6; exact W 11; exact W 12; exact W 9
  exact W 10; exact W 15; exact W 0; exact W 13; exact W 18; exact W 3; exact W 4; exact W 105
  exact W 0; exact W 1; exact W 0; exact W 141; exact W 4; exact W 3; exact W 24; exact W 7
  exact W 0; exact W 51; exact W 28; exact W 3

open OMA in
theorem OMA.b115 : ∀ n : ℕ, 11501 ≤ n → n ≤ 11600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 91; exact W 0; exact W 15; exact W 14; exact W 195; exact W 114; exact W 11
  exact W 18; exact W 39; exact W 8; exact W 15; exact W 66; exact W 103; exact W 12; exact W 33
  exact W 34; exact W 75; exact W 0; exact W 29; exact W 30; exact W 75; exact W 4; exact W 27
  exact W 54; exact W 23; exact W 0; exact W 105; exact W 58; exact W 63; exact W 48; exact W 61
  exact W 246; exact W 15; exact W 16; exact W 153; exact W 144; exact W 11; exact W 12; exact W 57
  exact W 38; exact W 45; exact W 54; exact W 53; exact W 42; exact W 75; exact W 50; exact W 45
  exact W 0; exact W 1; exact W 0; exact W 69; exact W 26; exact W 63; exact W 66; exact W 37
  exact W 30; exact W 39; exact W 62; exact W 33; exact W 72; exact W 35; exact W 126; exact W 15
  exact W 14; exact W 123; exact W 216; exact W 19; exact W 18; exact W 51; exact W 22; exact W 21
  exact W 24; exact W 23; exact W 246; exact W 57; exact W 80; exact W 111; exact W 0; exact W 53
  exact W 138; exact W 99; exact W 4; exact W 33; exact W 36; exact W 7; exact W 0; exact W 9
  exact W 92; exact W 3; exact W 42; exact W 5; exact W 0; exact W 105; exact W 2; exact W 93
  exact W 0; exact W 19; exact W 102; exact W 21

open OMA in
theorem OMA.b116 : ∀ n : ℕ, 11601 ≤ n → n ≤ 11700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 98; exact W 15; exact W 54; exact W 17; exact W 12; exact W 27; exact W 10; exact W 81
  exact W 12; exact W 23; exact W 108; exact W 165; exact W 20; exact W 63; exact W 18; exact W 65
  exact W 0; exact W 39; exact W 2; exact W 69; exact W 0; exact W 35; exact W 96; exact W 75
  exact W 8; exact W 75; exact W 6; exact W 49; exact W 102; exact W 51; exact W 112; exact W 45
  exact W 0; exact W 47; exact W 42; exact W 147; exact W 20; exact W 51; exact W 18; exact W 61
  exact W 48; exact W 159; exact W 46; exact W 57; exact W 12; exact W 53; exact W 30; exact W 51
  exact W 28; exact W 183; exact W 30; exact W 65; exact W 36; exact W 135; exact W 22; exact W 63
  exact W 0; exact W 41; exact W 42; exact W 39; exact W 28; exact W 69; exact W 114; exact W 67
  exact W 78; exact W 33; exact W 10; exact W 51; exact W 12; exact W 49; exact W 168; exact W 225
  exact W 16; exact W 57; exact W 42; exact W 43; exact W 0; exact W 21; exact W 2; exact W 63
  exact W 0; exact W 49; exact W 6; exact W 105; exact W 4; exact W 93; exact W 30; exact W 11
  exact W 0; exact W 9; exact W 10; exact W 141; exact W 96; exact W 5; exact W 6; exact W 117
  exact W 20; exact W 21; exact W 0; exact W 1

open OMA in
theorem OMA.b117 : ∀ n : ℕ, 11701 ≤ n → n ≤ 11800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 81; exact W 14; exact W 15; exact W 72; exact W 25; exact W 114; exact W 9
  exact W 8; exact W 9; exact W 78; exact W 31; exact W 120; exact W 93; exact W 16; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 63; exact W 22; exact W 21; exact W 66; exact W 7
  exact W 6; exact W 105; exact W 50; exact W 51; exact W 48; exact W 13; exact W 0; exact W 51
  exact W 44; exact W 45; exact W 54; exact W 47; exact W 6; exact W 39; exact W 38; exact W 39
  exact W 42; exact W 41; exact W 0; exact W 45; exact W 44; exact W 195; exact W 30; exact W 29
  exact W 30; exact W 33; exact W 32; exact W 75; exact W 36; exact W 23; exact W 24; exact W 57
  exact W 26; exact W 69; exact W 42; exact W 17; exact W 18; exact W 45; exact W 20; exact W 63
  exact W 48; exact W 23; exact W 66; exact W 135; exact W 38; exact W 51; exact W 138; exact W 29
  exact W 54; exact W 57; exact W 32; exact W 45; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 42; exact W 3; exact W 44; exact W 45
  exact W 0; exact W 11; exact W 48; exact W 9; exact W 14; exact W 93; exact W 6; exact W 17
  exact W 66; exact W 9; exact W 22; exact W 21

open OMA in
theorem OMA.b118 : ∀ n : ℕ, 11801 ≤ n → n ≤ 11900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 19; exact W 24; exact W 3; exact W 16; exact W 27; exact W 0; exact W 19
  exact W 30; exact W 3; exact W 10; exact W 111; exact W 0; exact W 7; exact W 72; exact W 15
  exact W 4; exact W 141; exact W 12; exact W 7; exact W 0; exact W 9; exact W 10; exact W 3
  exact W 42; exact W 5; exact W 0; exact W 39; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 33; exact W 4; exact W 3; exact W 30; exact W 25; exact W 0; exact W 27
  exact W 62; exact W 21; exact W 54; exact W 23; exact W 18; exact W 57; exact W 16; exact W 15
  exact W 18; exact W 17; exact W 12; exact W 45; exact W 14; exact W 33; exact W 42; exact W 67
  exact W 30; exact W 45; exact W 28; exact W 27; exact W 48; exact W 35; exact W 0; exact W 33
  exact W 2; exact W 87; exact W 0; exact W 29; exact W 90; exact W 39; exact W 32; exact W 51
  exact W 60; exact W 35; exact W 12; exact W 63; exact W 10; exact W 45; exact W 48; exact W 17
  exact W 42; exact W 15; exact W 20; exact W 57; exact W 18; exact W 23; exact W 0; exact W 21
  exact W 50; exact W 51; exact W 78; exact W 5; exact W 30; exact W 87; exact W 8; exact W 57
  exact W 0; exact W 11; exact W 60; exact W 3

open OMA in
theorem OMA.b119 : ∀ n : ℕ, 11901 ≤ n → n ≤ 12000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 38; exact W 39; exact W 0; exact W 37; exact W 18; exact W 3; exact W 20; exact W 45
  exact W 0; exact W 13; exact W 48; exact W 15; exact W 10; exact W 27; exact W 12; exact W 7
  exact W 54; exact W 9; exact W 22; exact W 33; exact W 12; exact W 19; exact W 0; exact W 15
  exact W 2; exact W 147; exact W 0; exact W 5; exact W 42; exact W 3; exact W 8; exact W 9
  exact W 0; exact W 7; exact W 72; exact W 3; exact W 4; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 39; exact W 10; exact W 105; exact W 36; exact W 7; exact W 6; exact W 21
  exact W 10; exact W 9; exact W 18; exact W 19; exact W 0; exact W 15; exact W 14; exact W 3
  exact W 24; exact W 49; exact W 0; exact W 21; exact W 8; exact W 9; exact W 24; exact W 5
  exact W 6; exact W 135; exact W 14; exact W 81; exact W 0; exact W 1; exact W 0; exact W 39
  exact W 14; exact W 33; exact W 6; exact W 5; exact W 234; exact W 9; exact W 8; exact W 27
  exact W 0; exact W 29; exact W 24; exact W 3; exact W 26; exact W 63; exact W 0; exact W 19
  exact W 18; exact W 21; exact W 20; exact W 51; exact W 126; exact W 13; exact W 42; exact W 15
  exact W 10; exact W 39; exact W 12; exact W 41

open OMA in
theorem OMA.b120 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 69; exact W 34; exact W 33; exact W 36; exact W 35; exact W 0; exact W 99
  exact W 2; exact W 39; exact W 0; exact W 25; exact W 60; exact W 27; exact W 28; exact W 57
  exact W 84; exact W 31; exact W 78; exact W 51; exact W 50; exact W 15; exact W 84; exact W 13
  exact W 18; exact W 15; exact W 16; exact W 21; exact W 42; exact W 19; exact W 78; exact W 129
  exact W 64; exact W 63; exact W 66; exact W 65; exact W 0; exact W 69; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 57; exact W 4; exact W 3; exact W 60; exact W 61
  exact W 0; exact W 63; exact W 92; exact W 45; exact W 66; exact W 17; exact W 18; exact W 15
  exact W 14; exact W 15; exact W 48; exact W 11; exact W 12; exact W 51; exact W 56; exact W 93
  exact W 54; exact W 95; exact W 30; exact W 81; exact W 28; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 33; exact W 26; exact W 33; exact W 36; exact W 29; exact W 30; exact W 39
  exact W 32; exact W 75; exact W 114; exact W 13; exact W 12; exact W 15; exact W 14; exact W 165
  exact W 18; exact W 17; exact W 18; exact W 21; exact W 20; exact W 207; exact W 24; exact W 23
  exact W 0; exact W 129; exact W 2; exact W 57

open OMA in
theorem OMA.b121 : ∀ n : ℕ, 12101 ≤ n → n ≤ 12200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 57; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 141; exact W 0; exact W 5; exact W 42; exact W 3
  exact W 44; exact W 45; exact W 0; exact W 23; exact W 168; exact W 21; exact W 26; exact W 87
  exact W 18; exact W 17; exact W 30; exact W 15; exact W 20; exact W 33; exact W 12; exact W 25
  exact W 24; exact W 15; exact W 22; exact W 27; exact W 24; exact W 19; exact W 102; exact W 21
  exact W 22; exact W 69; exact W 0; exact W 95; exact W 96; exact W 3; exact W 50; exact W 105
  exact W 0; exact W 7; exact W 102; exact W 9; exact W 4; exact W 57; exact W 6; exact W 7
  exact W 0; exact W 39; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 63
  exact W 46; exact W 123; exact W 60; exact W 59; exact W 72; exact W 27; exact W 70; exact W 129
  exact W 24; exact W 65; exact W 66; exact W 27; exact W 20; exact W 255; exact W 18; exact W 17
  exact W 72; exact W 21; exact W 20; exact W 27; exact W 42; exact W 25; exact W 24; exact W 39
  exact W 80; exact W 153; exact W 48; exact W 35; exact W 84; exact W 33; exact W 32; exact W 147
  exact W 0; exact W 41; exact W 42; exact W 3

open OMA in
theorem OMA.b122 : ∀ n : ℕ, 12201 ≤ n → n ≤ 12300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 38; exact W 39; exact W 0; exact W 7; exact W 48; exact W 45; exact W 4; exact W 45
  exact W 60; exact W 53; exact W 0; exact W 15; exact W 50; exact W 165; exact W 12; exact W 53
  exact W 60; exact W 21; exact W 8; exact W 57; exact W 18; exact W 19; exact W 66; exact W 27
  exact W 14; exact W 15; exact W 0; exact W 25; exact W 72; exact W 33; exact W 20; exact W 21
  exact W 6; exact W 7; exact W 138; exact W 33; exact W 26; exact W 141; exact W 0; exact W 1
  exact W 0; exact W 39; exact W 46; exact W 33; exact W 6; exact W 5; exact W 6; exact W 21
  exact W 52; exact W 39; exact W 0; exact W 1; exact W 0; exact W 15; exact W 14; exact W 45
  exact W 6; exact W 5; exact W 18; exact W 9; exact W 8; exact W 189; exact W 0; exact W 13
  exact W 12; exact W 3; exact W 14; exact W 105; exact W 0; exact W 7; exact W 18; exact W 9
  exact W 4; exact W 117; exact W 6; exact W 13; exact W 0; exact W 51; exact W 2; exact W 171
  exact W 0; exact W 19; exact W 6; exact W 45; exact W 4; exact W 123; exact W 36; exact W 35
  exact W 0; exact W 39; exact W 10; exact W 51; exact W 30; exact W 53; exact W 6; exact W 27
  exact W 46; exact W 45; exact W 30; exact W 23

open OMA in
theorem OMA.b123 : ∀ n : ℕ, 12301 ≤ n → n ≤ 12400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 21; exact W 26; exact W 147; exact W 24; exact W 17; exact W 66; exact W 39
  exact W 20; exact W 33; exact W 162; exact W 11; exact W 60; exact W 33; exact W 14; exact W 27
  exact W 120; exact W 29; exact W 222; exact W 57; exact W 52; exact W 21; exact W 0; exact W 23
  exact W 48; exact W 3; exact W 46; exact W 51; exact W 0; exact W 49; exact W 42; exact W 69
  exact W 10; exact W 45; exact W 12; exact W 7; exact W 36; exact W 9; exact W 38; exact W 39
  exact W 60; exact W 79; exact W 0; exact W 93; exact W 2; exact W 45; exact W 0; exact W 25
  exact W 60; exact W 27; exact W 22; exact W 99; exact W 24; exact W 25; exact W 54; exact W 117
  exact W 34; exact W 15; exact W 78; exact W 13; exact W 18; exact W 15; exact W 16; exact W 87
  exact W 36; exact W 43; exact W 24; exact W 45; exact W 22; exact W 81; exact W 42; exact W 29
  exact W 0; exact W 27; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 33
  exact W 52; exact W 9; exact W 54; exact W 7; exact W 6; exact W 105; exact W 14; exact W 45
  exact W 12; exact W 11; exact W 0; exact W 45; exact W 16; exact W 15; exact W 18; exact W 5
  exact W 24; exact W 75; exact W 22; exact W 9

open OMA in
theorem OMA.b124 : ∀ n : ℕ, 12401 ≤ n → n ≤ 12500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 11; exact W 30; exact W 75; exact W 4; exact W 15; exact W 6; exact W 29
  exact W 0; exact W 63; exact W 2; exact W 21; exact W 0; exact W 23; exact W 6; exact W 87
  exact W 4; exact W 39; exact W 18; exact W 77; exact W 0; exact W 75; exact W 10; exact W 33
  exact W 12; exact W 25; exact W 6; exact W 51; exact W 8; exact W 21; exact W 108; exact W 19
  exact W 0; exact W 57; exact W 2; exact W 15; exact W 0; exact W 59; exact W 18; exact W 39
  exact W 32; exact W 9; exact W 30; exact W 7; exact W 12; exact W 33; exact W 10; exact W 39
  exact W 48; exact W 29; exact W 0; exact W 39; exact W 20; exact W 3; exact W 18; exact W 23
  exact W 0; exact W 21; exact W 38; exact W 27; exact W 180; exact W 11; exact W 54; exact W 27
  exact W 8; exact W 45; exact W 30; exact W 11; exact W 18; exact W 33; exact W 20; exact W 15
  exact W 0; exact W 17; exact W 42; exact W 3; exact W 20; exact W 69; exact W 0; exact W 7
  exact W 30; exact W 9; exact W 4; exact W 27; exact W 6; exact W 53; exact W 0; exact W 9
  exact W 2; exact W 57; exact W 0; exact W 5; exact W 60; exact W 3; exact W 8; exact W 45
  exact W 0; exact W 19; exact W 12; exact W 3

open OMA in
theorem OMA.b125 : ∀ n : ℕ, 12501 ≤ n → n ≤ 12600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 15; exact W 0; exact W 7; exact W 48; exact W 33; exact W 4; exact W 75
  exact W 18; exact W 7; exact W 0; exact W 15; exact W 26; exact W 3; exact W 12; exact W 25
  exact W 0; exact W 21; exact W 8; exact W 33; exact W 18; exact W 5; exact W 66; exact W 45
  exact W 14; exact W 15; exact W 0; exact W 11; exact W 12; exact W 39; exact W 52; exact W 15
  exact W 6; exact W 7; exact W 18; exact W 33; exact W 10; exact W 51; exact W 0; exact W 1
  exact W 0; exact W 69; exact W 4; exact W 3; exact W 66; exact W 7; exact W 0; exact W 21
  exact W 52; exact W 3; exact W 60; exact W 25; exact W 0; exact W 15; exact W 14; exact W 45
  exact W 54; exact W 11; exact W 18; exact W 81; exact W 8; exact W 15; exact W 84; exact W 25
  exact W 12; exact W 75; exact W 70; exact W 15; exact W 0; exact W 31; exact W 18; exact W 69
  exact W 4; exact W 27; exact W 36; exact W 7; exact W 0; exact W 75; exact W 10; exact W 3
  exact W 78; exact W 29; exact W 0; exact W 57; exact W 16; exact W 3; exact W 60; exact W 49
  exact W 0; exact W 21; exact W 22; exact W 9; exact W 54; exact W 17; exact W 6; exact W 57
  exact W 14; exact W 15; exact W 60; exact W 11

open OMA in
theorem OMA.b126 : ∀ n : ℕ, 12601 ≤ n → n ≤ 12700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 111; exact W 34; exact W 15; exact W 36; exact W 5; exact W 6; exact W 39
  exact W 32; exact W 9; exact W 0; exact W 1; exact W 0; exact W 45; exact W 4; exact W 3
  exact W 126; exact W 29; exact W 0; exact W 51; exact W 20; exact W 75; exact W 120; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 9; exact W 18; exact W 11; exact W 90; exact W 21
  exact W 14; exact W 87; exact W 24; exact W 17; exact W 0; exact W 261; exact W 2; exact W 57
  exact W 0; exact W 5; exact W 54; exact W 3; exact W 8; exact W 57; exact W 0; exact W 11
  exact W 48; exact W 3; exact W 38; exact W 51; exact W 0; exact W 17; exact W 42; exact W 3
  exact W 46; exact W 39; exact W 0; exact W 83; exact W 42; exact W 9; exact W 26; exact W 75
  exact W 6; exact W 47; exact W 30; exact W 21; exact W 28; exact W 33; exact W 0; exact W 25
  exact W 84; exact W 15; exact W 22; exact W 63; exact W 36; exact W 19; exact W 42; exact W 9
  exact W 22; exact W 81; exact W 30; exact W 13; exact W 72; exact W 27; exact W 16; exact W 51
  exact W 0; exact W 31; exact W 72; exact W 21; exact W 4; exact W 105; exact W 48; exact W 7
  exact W 0; exact W 45; exact W 40; exact W 3

open OMA in
theorem OMA.b127 : ∀ n : ℕ, 12701 ≤ n → n ≤ 12800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 55; exact W 0; exact W 207; exact W 8; exact W 93; exact W 36; exact W 5
  exact W 12; exact W 99; exact W 52; exact W 9; exact W 0; exact W 25; exact W 114; exact W 27
  exact W 4; exact W 21; exact W 72; exact W 23; exact W 0; exact W 69; exact W 20; exact W 105
  exact W 66; exact W 13; exact W 30; exact W 15; exact W 70; exact W 9; exact W 60; exact W 11
  exact W 30; exact W 75; exact W 22; exact W 117; exact W 84; exact W 25; exact W 0; exact W 51
  exact W 2; exact W 21; exact W 0; exact W 47; exact W 108; exact W 75; exact W 34; exact W 9
  exact W 60; exact W 7; exact W 12; exact W 39; exact W 10; exact W 135; exact W 66; exact W 35
  exact W 0; exact W 279; exact W 62; exact W 3; exact W 48; exact W 19; exact W 0; exact W 153
  exact W 26; exact W 63; exact W 24; exact W 55; exact W 12; exact W 123; exact W 28; exact W 9
  exact W 120; exact W 17; exact W 54; exact W 33; exact W 14; exact W 21; exact W 120; exact W 41
  exact W 0; exact W 39; exact W 26; exact W 45; exact W 114; exact W 5; exact W 66; exact W 129
  exact W 32; exact W 9; exact W 0; exact W 29; exact W 30; exact W 105; exact W 4; exact W 33
  exact W 126; exact W 55; exact W 0; exact W 9

open OMA in
theorem OMA.b128 : ∀ n : ℕ, 12801 ≤ n → n ≤ 12900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 21; exact W 90; exact W 5; exact W 24; exact W 15; exact W 16; exact W 45
  exact W 0; exact W 11; exact W 12; exact W 99; exact W 110; exact W 15; exact W 6; exact W 7
  exact W 36; exact W 75; exact W 10; exact W 21; exact W 0; exact W 1; exact W 0; exact W 135
  exact W 4; exact W 3; exact W 84; exact W 65; exact W 0; exact W 87; exact W 10; exact W 9
  exact W 90; exact W 77; exact W 6; exact W 123; exact W 16; exact W 15; exact W 168; exact W 49
  exact W 0; exact W 51; exact W 80; exact W 45; exact W 54; exact W 47; exact W 6; exact W 105
  exact W 40; exact W 69; exact W 42; exact W 71; exact W 0; exact W 45; exact W 34; exact W 33
  exact W 36; exact W 35; exact W 30; exact W 39; exact W 32; exact W 105; exact W 54; exact W 35
  exact W 24; exact W 45; exact W 26; exact W 39; exact W 48; exact W 29; exact W 18; exact W 51
  exact W 20; exact W 33; exact W 66; exact W 23; exact W 96; exact W 165; exact W 38; exact W 27
  exact W 60; exact W 29; exact W 84; exact W 75; exact W 32; exact W 33; exact W 66; exact W 35
  exact W 0; exact W 69; exact W 2; exact W 111; exact W 0; exact W 5; exact W 72; exact W 3
  exact W 44; exact W 9; exact W 0; exact W 7

open OMA in
theorem OMA.b129 : ∀ n : ℕ, 12901 ≤ n → n ≤ 13000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 72; exact W 9; exact W 4; exact W 15; exact W 6; exact W 13; exact W 0; exact W 9
  exact W 2; exact W 57; exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 63
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 81; exact W 0; exact W 17
  exact W 84; exact W 15; exact W 74; exact W 39; exact W 12; exact W 11; exact W 42; exact W 9
  exact W 26; exact W 45; exact W 18; exact W 17; exact W 30; exact W 15; exact W 20; exact W 33
  exact W 0; exact W 25; exact W 24; exact W 273; exact W 22; exact W 27; exact W 6; exact W 25
  exact W 30; exact W 9; exact W 28; exact W 111; exact W 0; exact W 13; exact W 48; exact W 3
  exact W 16; exact W 51; exact W 0; exact W 7; exact W 42; exact W 21; exact W 4; exact W 45
  exact W 42; exact W 7; exact W 0; exact W 15; exact W 10; exact W 3; exact W 12; exact W 31
  exact W 0; exact W 33; exact W 8; exact W 3; exact W 24; exact W 5; exact W 0; exact W 21
  exact W 2; exact W 201; exact W 0; exact W 17; exact W 18; exact W 63; exact W 14; exact W 15
  exact W 48; exact W 11; exact W 12; exact W 9; exact W 10; exact W 15; exact W 12; exact W 13
  exact W 174; exact W 39; exact W 100; exact W 33

open OMA in
theorem OMA.b130 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 27; exact W 32; exact W 159; exact W 30; exact W 35; exact W 48; exact W 33
  exact W 16; exact W 15; exact W 18; exact W 13; exact W 12; exact W 15; exact W 14; exact W 135
  exact W 18; exact W 17; exact W 120; exact W 21; exact W 20; exact W 63; exact W 72; exact W 31
  exact W 0; exact W 75; exact W 2; exact W 27; exact W 0; exact W 5; exact W 60; exact W 3
  exact W 8; exact W 135; exact W 0; exact W 65; exact W 126; exact W 3; exact W 46; exact W 15
  exact W 0; exact W 13; exact W 42; exact W 51; exact W 10; exact W 45; exact W 48; exact W 7
  exact W 90; exact W 51; exact W 50; exact W 87; exact W 60; exact W 59; exact W 0; exact W 57
  exact W 28; exact W 33; exact W 60; exact W 25; exact W 90; exact W 33; exact W 22; exact W 99
  exact W 30; exact W 25; exact W 72; exact W 27; exact W 44; exact W 15; exact W 30; exact W 47
  exact W 18; exact W 39; exact W 20; exact W 75; exact W 36; exact W 23; exact W 84; exact W 39
  exact W 82; exact W 57; exact W 138; exact W 29; exact W 0; exact W 57; exact W 32; exact W 3
  exact W 54; exact W 5; exact W 0; exact W 51

open OMA in
theorem OMA.b131 : ∀ n : ℕ, 13101 ≤ n → n ≤ 13200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 69; exact W 0; exact W 5; exact W 42; exact W 3; exact W 14; exact W 75
  exact W 0; exact W 11; exact W 48; exact W 9; exact W 14; exact W 105; exact W 6; exact W 67
  exact W 54; exact W 9; exact W 110; exact W 27; exact W 0; exact W 29; exact W 24; exact W 3
  exact W 22; exact W 33; exact W 0; exact W 19; exact W 30; exact W 21; exact W 28; exact W 39
  exact W 30; exact W 13; exact W 36; exact W 15; exact W 10; exact W 39; exact W 12; exact W 19
  exact W 42; exact W 21; exact W 16; exact W 165; exact W 18; exact W 25; exact W 0; exact W 39
  exact W 2; exact W 117; exact W 0; exact W 25; exact W 6; exact W 33; exact W 4; exact W 63
  exact W 6; exact W 59; exact W 0; exact W 57; exact W 2; exact W 15; exact W 0; exact W 13
  exact W 6; exact W 63; exact W 4; exact W 9; exact W 18; exact W 7; exact W 0; exact W 45
  exact W 10; exact W 3; exact W 12; exact W 73; exact W 0; exact W 51; exact W 8; exact W 3
  exact W 60; exact W 5; exact W 0; exact W 33; exact W 2; exact W 123; exact W 0; exact W 29
  exact W 30; exact W 27; exact W 28; exact W 99; exact W 66; exact W 23; exact W 24; exact W 33
  exact W 20; exact W 21; exact W 198; exact W 17

open OMA in
theorem OMA.b132 : ∀ n : ℕ, 13201 ≤ n → n ≤ 13300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 15; exact W 16; exact W 45; exact W 54; exact W 23; exact W 60; exact W 21
  exact W 32; exact W 39; exact W 48; exact W 29; exact W 36; exact W 27; exact W 44; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 93; exact W 38; exact W 45; exact W 6; exact W 5
  exact W 42; exact W 105; exact W 40; exact W 69; exact W 0; exact W 11; exact W 60; exact W 81
  exact W 16; exact W 15; exact W 6; exact W 73; exact W 54; exact W 21; exact W 10; exact W 57
  exact W 0; exact W 25; exact W 24; exact W 15; exact W 4; exact W 63; exact W 84; exact W 19
  exact W 0; exact W 9; exact W 80; exact W 75; exact W 144; exact W 5; exact W 36; exact W 207
  exact W 40; exact W 9; exact W 0; exact W 31; exact W 78; exact W 75; exact W 4; exact W 45
  exact W 48; exact W 25; exact W 0; exact W 219; exact W 28; exact W 21; exact W 42; exact W 55
  exact W 24; exact W 57; exact W 16; exact W 105; exact W 36; exact W 19; exact W 12; exact W 51
  exact W 32; exact W 15; exact W 54; exact W 25; exact W 114; exact W 27; exact W 110; exact W 21
  exact W 48; exact W 23; exact W 0; exact W 75; exact W 34; exact W 3; exact W 36; exact W 125
  exact W 0; exact W 39; exact W 32; exact W 9

open OMA in
theorem OMA.b133 : ∀ n : ℕ, 13301 ≤ n → n ≤ 13400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 150; exact W 11; exact W 6; exact W 63; exact W 8; exact W 135; exact W 90; exact W 59
  exact W 0; exact W 147; exact W 2; exact W 15; exact W 0; exact W 17; exact W 24; exact W 153
  exact W 20; exact W 9; exact W 78; exact W 7; exact W 312; exact W 9; exact W 14; exact W 15
  exact W 12; exact W 13; exact W 0; exact W 69; exact W 2; exact W 81; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 45; exact W 0; exact W 1; exact W 0; exact W 27
  exact W 100; exact W 75; exact W 114; exact W 53; exact W 36; exact W 105; exact W 20; exact W 51
  exact W 18; exact W 91; exact W 60; exact W 15; exact W 14; exact W 27; exact W 42; exact W 25
  exact W 60; exact W 99; exact W 22; exact W 21; exact W 102; exact W 35; exact W 36; exact W 33
  exact W 34; exact W 75; exact W 0; exact W 29; exact W 30; exact W 129; exact W 40; exact W 45
  exact W 114; exact W 7; exact W 36; exact W 45; exact W 40; exact W 39; exact W 42; exact W 41
  exact W 0; exact W 15; exact W 16; exact W 57; exact W 72; exact W 55; exact W 90; exact W 75
  exact W 8; exact W 9; exact W 60; exact W 25; exact W 84; exact W 27; exact W 56; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 63

open OMA in
theorem OMA.b134 : ∀ n : ℕ, 13401 ≤ n → n ≤ 13500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 75; exact W 66; exact W 7; exact W 6; exact W 93; exact W 10; exact W 9
  exact W 12; exact W 11; exact W 0; exact W 45; exact W 74; exact W 3; exact W 48; exact W 5
  exact W 0; exact W 51; exact W 2; exact W 21; exact W 0; exact W 41; exact W 114; exact W 27
  exact W 26; exact W 15; exact W 30; exact W 29; exact W 12; exact W 33; exact W 10; exact W 105
  exact W 36; exact W 17; exact W 252; exact W 15; exact W 20; exact W 39; exact W 18; exact W 23
  exact W 0; exact W 21; exact W 26; exact W 33; exact W 24; exact W 5; exact W 30; exact W 51
  exact W 8; exact W 141; exact W 0; exact W 11; exact W 114; exact W 3; exact W 14; exact W 57
  exact W 0; exact W 41; exact W 18; exact W 3; exact W 62; exact W 51; exact W 0; exact W 13
  exact W 48; exact W 3; exact W 10; exact W 69; exact W 0; exact W 7; exact W 162; exact W 15
  exact W 4; exact W 63; exact W 12; exact W 77; exact W 0; exact W 9; exact W 58; exact W 153
  exact W 18; exact W 5; exact W 84; exact W 15; exact W 28; exact W 105; exact W 0; exact W 11
  exact W 48; exact W 33; exact W 22; exact W 75; exact W 6; exact W 43; exact W 18; exact W 27
  exact W 40; exact W 99; exact W 0; exact W 13

open OMA in
theorem OMA.b135 : ∀ n : ℕ, 13501 ≤ n → n ≤ 13600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 90; exact W 51; exact W 34; exact W 63; exact W 18; exact W 7; exact W 30; exact W 45
  exact W 58; exact W 171; exact W 12; exact W 25; exact W 0; exact W 63; exact W 38; exact W 75
  exact W 60; exact W 5; exact W 78; exact W 33; exact W 70; exact W 45; exact W 0; exact W 67
  exact W 12; exact W 27; exact W 40; exact W 201; exact W 162; exact W 7; exact W 150; exact W 45
  exact W 20; exact W 57; exact W 78; exact W 155; exact W 0; exact W 15; exact W 52; exact W 27
  exact W 72; exact W 55; exact W 126; exact W 75; exact W 8; exact W 135; exact W 150; exact W 49
  exact W 132; exact W 27; exact W 82; exact W 15; exact W 0; exact W 133; exact W 42; exact W 57
  exact W 20; exact W 231; exact W 60; exact W 7; exact W 120; exact W 195; exact W 50; exact W 27
  exact W 12; exact W 53; exact W 0; exact W 45; exact W 100; exact W 57; exact W 48; exact W 5
  exact W 60; exact W 75; exact W 22; exact W 135; exact W 0; exact W 41; exact W 12; exact W 111
  exact W 68; exact W 15; exact W 30; exact W 7; exact W 48; exact W 33; exact W 10; exact W 171
  exact W 90; exact W 23; exact W 0; exact W 105; exact W 26; exact W 3; exact W 18; exact W 73
  exact W 0; exact W 21; exact W 112; exact W 33

open OMA in
theorem OMA.b136 : ∀ n : ℕ, 13601 ≤ n → n ≤ 13700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 48; exact W 11; exact W 66; exact W 105; exact W 8; exact W 225; exact W 84; exact W 11
  exact W 18; exact W 87; exact W 58; exact W 15; exact W 0; exact W 77; exact W 18; exact W 3
  exact W 64; exact W 51; exact W 0; exact W 7; exact W 108; exact W 69; exact W 4; exact W 57
  exact W 72; exact W 7; exact W 0; exact W 51; exact W 52; exact W 3; exact W 18; exact W 55
  exact W 0; exact W 15; exact W 44; exact W 45; exact W 60; exact W 11; exact W 42; exact W 117
  exact W 8; exact W 45; exact W 66; exact W 25; exact W 48; exact W 33; exact W 34; exact W 21
  exact W 0; exact W 31; exact W 18; exact W 39; exact W 26; exact W 27; exact W 36; exact W 23
  exact W 24; exact W 39; exact W 10; exact W 27; exact W 48; exact W 29; exact W 30; exact W 15
  exact W 16; exact W 255; exact W 54; exact W 19; exact W 0; exact W 21; exact W 22; exact W 39
  exact W 24; exact W 5; exact W 6; exact W 123; exact W 44; exact W 9; exact W 0; exact W 1
  exact W 0; exact W 69; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 9
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15
  exact W 0; exact W 11; exact W 12; exact W 9

open OMA in
theorem OMA.b137 : ∀ n : ℕ, 13701 ≤ n → n ≤ 13800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 8; exact W 9; exact W 6; exact W 7; exact W 18; exact W 15; exact W 14; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 189; exact W 16; exact W 45; exact W 6; exact W 5
  exact W 6; exact W 39; exact W 10; exact W 9; exact W 0; exact W 1; exact W 0; exact W 27
  exact W 4; exact W 3; exact W 30; exact W 31; exact W 0; exact W 21; exact W 20; exact W 99
  exact W 24; exact W 23; exact W 24; exact W 15; exact W 14; exact W 51; exact W 18; exact W 11
  exact W 18; exact W 21; exact W 14; exact W 15; exact W 36; exact W 17; exact W 60; exact W 51
  exact W 40; exact W 39; exact W 0; exact W 29; exact W 120; exact W 3; exact W 4; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 69; exact W 0; exact W 35
  exact W 42; exact W 15; exact W 74; exact W 39; exact W 12; exact W 11; exact W 60; exact W 9
  exact W 16; exact W 15; exact W 24; exact W 13; exact W 54; exact W 21; exact W 20; exact W 51
  exact W 0; exact W 25; exact W 24; exact W 75; exact W 4; exact W 93; exact W 90; exact W 91
  exact W 0; exact W 9; exact W 40; exact W 81; exact W 36; exact W 5; exact W 36; exact W 33
  exact W 34; exact W 9; exact W 0; exact W 41

open OMA in
theorem OMA.b138 : ∀ n : ℕ, 13801 ≤ n → n ≤ 13900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 72; exact W 39; exact W 4; exact W 75; exact W 24; exact W 25; exact W 0; exact W 51
  exact W 20; exact W 21; exact W 30; exact W 61; exact W 90; exact W 15; exact W 16; exact W 57
  exact W 60; exact W 11; exact W 12; exact W 21; exact W 58; exact W 99; exact W 60; exact W 17
  exact W 96; exact W 75; exact W 46; exact W 105; exact W 0; exact W 1; exact W 0; exact W 51
  exact W 26; exact W 45; exact W 6; exact W 5; exact W 126; exact W 39; exact W 40; exact W 33
  exact W 0; exact W 35; exact W 36; exact W 15; exact W 14; exact W 57; exact W 66; exact W 59
  exact W 162; exact W 9; exact W 22; exact W 21; exact W 24; exact W 23; exact W 24; exact W 27
  exact W 16; exact W 171; exact W 0; exact W 19; exact W 72; exact W 21; exact W 100; exact W 57
  exact W 36; exact W 7; exact W 36; exact W 9; exact W 10; exact W 63; exact W 12; exact W 31
  exact W 0; exact W 33; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 51; exact W 0; exact W 125; exact W 78; exact W 27; exact W 14; exact W 15
  exact W 12; exact W 11; exact W 12; exact W 9; exact W 10; exact W 105; exact W 12; exact W 17
  exact W 24; exact W 15; exact W 22; exact W 21

open OMA in
theorem OMA.b139 : ∀ n : ℕ, 13901 ≤ n → n ≤ 14000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 27; exact W 0; exact W 5
  exact W 102; exact W 3; exact W 10; exact W 9; exact W 0; exact W 7; exact W 84; exact W 15
  exact W 4; exact W 15; exact W 12; exact W 13; exact W 0; exact W 9; exact W 10; exact W 297
  exact W 42; exact W 5; exact W 6; exact W 69; exact W 70; exact W 99; exact W 0; exact W 1
  exact W 0; exact W 33; exact W 28; exact W 63; exact W 30; exact W 25; exact W 60; exact W 27
  exact W 58; exact W 21; exact W 66; exact W 23; exact W 66; exact W 63; exact W 16; exact W 15
  exact W 18; exact W 17; exact W 48; exact W 45; exact W 46; exact W 75; exact W 42; exact W 43
  exact W 54; exact W 51; exact W 38; exact W 39; exact W 48; exact W 49; exact W 0; exact W 33
  exact W 2; exact W 33; exact W 0; exact W 61; exact W 138; exact W 39; exact W 38; exact W 39
  exact W 60; exact W 97; exact W 54; exact W 75; exact W 56; exact W 105; exact W 72; exact W 17
  exact W 18; exact W 15; exact W 16; exact W 297; exact W 72; exact W 23; exact W 24; exact W 21
  exact W 22; exact W 117; exact W 60; exact W 59; exact W 90; exact W 63; exact W 62; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 33

open OMA in
theorem OMA.b140 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 70; exact W 69; exact W 6; exact W 5; exact W 6; exact W 75; exact W 44; exact W 75
  exact W 0; exact W 1; exact W 0; exact W 45; exact W 16; exact W 15; exact W 18; exact W 17
  exact W 54; exact W 135; exact W 10; exact W 9; exact W 12; exact W 11; exact W 60; exact W 27
  exact W 26; exact W 123; exact W 30; exact W 29; exact W 0; exact W 21; exact W 2; exact W 111
  exact W 0; exact W 23; exact W 36; exact W 123; exact W 70; exact W 105; exact W 42; exact W 11
  exact W 30; exact W 9; exact W 14; exact W 237; exact W 12; exact W 35; exact W 36; exact W 39
  exact W 38; exact W 21; exact W 0; exact W 19; exact W 54; exact W 3; exact W 26; exact W 27
  exact W 0; exact W 25; exact W 48; exact W 27; exact W 10; exact W 159; exact W 96; exact W 7
  exact W 132; exact W 15; exact W 16; exact W 39; exact W 12; exact W 13; exact W 0; exact W 15
  exact W 76; exact W 75; exact W 78; exact W 5; exact W 6; exact W 81; exact W 8; exact W 69
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 57; exact W 0; exact W 55
  exact W 18; exact W 159; exact W 58; exact W 81; exact W 60; exact W 13; exact W 12; exact W 63
  exact W 10; exact W 99; exact W 222; exact W 43

open OMA in
theorem OMA.b141 : ∀ n : ℕ, 14101 ≤ n → n ≤ 14200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 72; exact W 51; exact W 46; exact W 93; exact W 48; exact W 143; exact W 0; exact W 51
  exact W 98; exact W 39; exact W 210; exact W 31; exact W 30; exact W 63; exact W 28; exact W 33
  exact W 36; exact W 31; exact W 288; exact W 33; exact W 38; exact W 51; exact W 36; exact W 53
  exact W 18; exact W 117; exact W 46; exact W 21; exact W 48; exact W 23; exact W 120; exact W 45
  exact W 26; exact W 63; exact W 168; exact W 85; exact W 204; exact W 105; exact W 58; exact W 33
  exact W 108; exact W 35; exact W 0; exact W 63; exact W 62; exact W 3; exact W 60; exact W 5
  exact W 0; exact W 93; exact W 2; exact W 45; exact W 0; exact W 5; exact W 126; exact W 3
  exact W 50; exact W 15; exact W 0; exact W 17; exact W 12; exact W 81; exact W 10; exact W 57
  exact W 12; exact W 7; exact W 84; exact W 9; exact W 82; exact W 27; exact W 240; exact W 121
  exact W 0; exact W 273; exact W 2; exact W 105; exact W 0; exact W 19; exact W 72; exact W 27
  exact W 100; exact W 39; exact W 24; exact W 97; exact W 12; exact W 135; exact W 10; exact W 105
  exact W 132; exact W 17; exact W 228; exact W 15; exact W 50; exact W 87; exact W 108; exact W 47
  exact W 0; exact W 45; exact W 22; exact W 51

open OMA in
theorem OMA.b142 : ∀ n : ℕ, 14201 ≤ n → n ≤ 14300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 5; exact W 120; exact W 45; exact W 46; exact W 135; exact W 0; exact W 35
  exact W 12; exact W 33; exact W 38; exact W 39; exact W 36; exact W 7; exact W 66; exact W 207
  exact W 64; exact W 75; exact W 168; exact W 23; exact W 0; exact W 165; exact W 26; exact W 27
  exact W 18; exact W 67; exact W 54; exact W 21; exact W 22; exact W 159; exact W 72; exact W 11
  exact W 60; exact W 153; exact W 14; exact W 15; exact W 84; exact W 65; exact W 42; exact W 63
  exact W 82; exact W 99; exact W 0; exact W 37; exact W 48; exact W 3; exact W 4; exact W 75
  exact W 0; exact W 1; exact W 0; exact W 75; exact W 94; exact W 147; exact W 48; exact W 113
  exact W 36; exact W 261; exact W 62; exact W 63; exact W 108; exact W 19; exact W 156; exact W 57
  exact W 16; exact W 15; exact W 60; exact W 25; exact W 72; exact W 117; exact W 22; exact W 21
  exact W 30; exact W 53; exact W 126; exact W 27; exact W 26; exact W 129; exact W 270; exact W 107
  exact W 0; exact W 39; exact W 40; exact W 63; exact W 36; exact W 35; exact W 6; exact W 39
  exact W 38; exact W 117; exact W 132; exact W 11; exact W 0; exact W 117; exact W 46; exact W 45
  exact W 90; exact W 5; exact W 48; exact W 123

open OMA in
theorem OMA.b143 : ∀ n : ℕ, 14301 ≤ n → n ≤ 14400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 21; exact W 0; exact W 23; exact W 84; exact W 63; exact W 14; exact W 15
  exact W 60; exact W 17; exact W 30; exact W 9; exact W 10; exact W 33; exact W 12; exact W 73
  exact W 24; exact W 69; exact W 68; exact W 27; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 75; exact W 0; exact W 79; exact W 78; exact W 81; exact W 10; exact W 9
  exact W 90; exact W 7; exact W 12; exact W 33; exact W 10; exact W 141; exact W 180; exact W 47
  exact W 0; exact W 285; exact W 94; exact W 3; exact W 24; exact W 23; exact W 0; exact W 21
  exact W 98; exact W 57; exact W 192; exact W 49; exact W 180; exact W 33; exact W 14; exact W 33
  exact W 30; exact W 11; exact W 78; exact W 183; exact W 40; exact W 39; exact W 60; exact W 23
  exact W 24; exact W 45; exact W 20; exact W 21; exact W 0; exact W 49; exact W 30; exact W 51
  exact W 46; exact W 27; exact W 48; exact W 35; exact W 30; exact W 9; exact W 10; exact W 39
  exact W 138; exact W 41; exact W 36; exact W 63; exact W 16; exact W 45; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 70; exact W 45; exact W 144; exact W 7; exact W 6; exact W 27
  exact W 10; exact W 9; exact W 12; exact W 11

open OMA in
theorem OMA.b144 : ∀ n : ℕ, 14401 ≤ n → n ≤ 14500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 159; exact W 16; exact W 3; exact W 18; exact W 5; exact W 0; exact W 39
  exact W 2; exact W 9; exact W 0; exact W 11; exact W 6; exact W 207; exact W 4; exact W 15
  exact W 6; exact W 29; exact W 0; exact W 99; exact W 2; exact W 15; exact W 0; exact W 13
  exact W 6; exact W 123; exact W 4; exact W 9; exact W 18; exact W 7; exact W 0; exact W 105
  exact W 14; exact W 3; exact W 12; exact W 13; exact W 0; exact W 51; exact W 8; exact W 9
  exact W 120; exact W 5; exact W 6; exact W 75; exact W 34; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 39; exact W 28; exact W 51; exact W 66; exact W 7; exact W 6; exact W 33
  exact W 46; exact W 21; exact W 90; exact W 29; exact W 0; exact W 75; exact W 16; exact W 15
  exact W 54; exact W 77; exact W 36; exact W 21; exact W 20; exact W 9; exact W 48; exact W 61
  exact W 84; exact W 63; exact W 14; exact W 27; exact W 66; exact W 41; exact W 0; exact W 57
  exact W 62; exact W 21; exact W 36; exact W 5; exact W 48; exact W 63; exact W 50; exact W 69
  exact W 0; exact W 29; exact W 12; exact W 45; exact W 44; exact W 57; exact W 48; exact W 7
  exact W 36; exact W 51; exact W 20; exact W 51

open OMA in
theorem OMA.b145 : ∀ n : ℕ, 14501 ≤ n → n ≤ 14600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 90; exact W 41; exact W 0; exact W 15; exact W 44; exact W 27; exact W 84; exact W 29
  exact W 48; exact W 123; exact W 8; exact W 51; exact W 24; exact W 35; exact W 36; exact W 27
  exact W 110; exact W 15; exact W 0; exact W 17; exact W 42; exact W 99; exact W 20; exact W 105
  exact W 36; exact W 7; exact W 24; exact W 9; exact W 92; exact W 27; exact W 12; exact W 29
  exact W 0; exact W 15; exact W 2; exact W 57; exact W 0; exact W 5; exact W 90; exact W 3
  exact W 8; exact W 9; exact W 0; exact W 7; exact W 12; exact W 3; exact W 4; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 4; exact W 3; exact W 6; exact W 5
  exact W 0; exact W 69; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 27
  exact W 28; exact W 63; exact W 24; exact W 25; exact W 162; exact W 21; exact W 20; exact W 21
  exact W 54; exact W 17; exact W 18; exact W 15; exact W 14; exact W 15; exact W 42; exact W 47
  exact W 48; exact W 39; exact W 46; exact W 147; exact W 36; exact W 35; exact W 126; exact W 39
  exact W 32; exact W 39; exact W 0; exact W 1; exact W 0; exact W 33; exact W 32; exact W 33
  exact W 36; exact W 35; exact W 138; exact W 39

open OMA in
theorem OMA.b146 : ∀ n : ℕ, 14601 ≤ n → n ≤ 14700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 38; exact W 51; exact W 54; exact W 53; exact W 48; exact W 15; exact W 14; exact W 45
  exact W 18; exact W 17; exact W 18; exact W 21; exact W 20; exact W 153; exact W 24; exact W 23
  exact W 66; exact W 81; exact W 140; exact W 63; exact W 0; exact W 31; exact W 30; exact W 3
  exact W 4; exact W 195; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 81
  exact W 0; exact W 5; exact W 78; exact W 3; exact W 16; exact W 45; exact W 0; exact W 13
  exact W 12; exact W 15; exact W 10; exact W 87; exact W 12; exact W 7; exact W 84; exact W 9
  exact W 20; exact W 87; exact W 18; exact W 31; exact W 0; exact W 15; exact W 2; exact W 27
  exact W 0; exact W 25; exact W 108; exact W 39; exact W 8; exact W 69; exact W 6; exact W 35
  exact W 72; exact W 33; exact W 46; exact W 15; exact W 0; exact W 13; exact W 42; exact W 45
  exact W 40; exact W 123; exact W 42; exact W 7; exact W 120; exact W 21; exact W 52; exact W 51
  exact W 42; exact W 49; exact W 0; exact W 15; exact W 28; exact W 93; exact W 30; exact W 35
  exact W 132; exact W 33; exact W 8; exact W 39; exact W 24; exact W 37; exact W 42; exact W 27
  exact W 40; exact W 15; exact W 0; exact W 17

open OMA in
theorem OMA.b147 : ∀ n : ℕ, 14701 ≤ n → n ≤ 14800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 150; exact W 45; exact W 20; exact W 75; exact W 36; exact W 7; exact W 24; exact W 9
  exact W 70; exact W 27; exact W 12; exact W 29; exact W 0; exact W 45; exact W 2; exact W 63
  exact W 0; exact W 5; exact W 168; exact W 3; exact W 38; exact W 9; exact W 0; exact W 7
  exact W 12; exact W 27; exact W 4; exact W 99; exact W 12; exact W 7; exact W 0; exact W 9
  exact W 20; exact W 3; exact W 12; exact W 5; exact W 0; exact W 15; exact W 2; exact W 27
  exact W 0; exact W 5; exact W 180; exact W 3; exact W 8; exact W 33; exact W 0; exact W 11
  exact W 18; exact W 3; exact W 20; exact W 15; exact W 0; exact W 13; exact W 24; exact W 3
  exact W 10; exact W 21; exact W 0; exact W 7; exact W 108; exact W 9; exact W 4; exact W 33
  exact W 6; exact W 13; exact W 0; exact W 15; exact W 2; exact W 57; exact W 0; exact W 25
  exact W 6; exact W 57; exact W 4; exact W 45; exact W 6; exact W 19; exact W 0; exact W 33
  exact W 2; exact W 15; exact W 0; exact W 13; exact W 102; exact W 27; exact W 34; exact W 9
  exact W 42; exact W 7; exact W 60; exact W 21; exact W 34; exact W 27; exact W 36; exact W 17
  exact W 0; exact W 15; exact W 28; exact W 21

open OMA in
theorem OMA.b148 : ∀ n : ℕ, 14801 ≤ n → n ≤ 14900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 19; exact W 24; exact W 63; exact W 8; exact W 123; exact W 24; exact W 61
  exact W 12; exact W 57; exact W 32; exact W 15; exact W 0; exact W 17; exact W 36; exact W 63
  exact W 4; exact W 51; exact W 48; exact W 7; exact W 0; exact W 9; exact W 44; exact W 3
  exact W 42; exact W 5; exact W 0; exact W 15; exact W 2; exact W 93; exact W 0; exact W 11
  exact W 36; exact W 63; exact W 8; exact W 15; exact W 6; exact W 41; exact W 12; exact W 27
  exact W 10; exact W 45; exact W 0; exact W 23; exact W 24; exact W 33; exact W 4; exact W 21
  exact W 18; exact W 19; exact W 0; exact W 39; exact W 26; exact W 33; exact W 12; exact W 13
  exact W 30; exact W 99; exact W 8; exact W 9; exact W 18; exact W 35; exact W 66; exact W 33
  exact W 14; exact W 273; exact W 0; exact W 1; exact W 0; exact W 27; exact W 20; exact W 51
  exact W 6; exact W 5; exact W 48; exact W 63; exact W 10; exact W 9; exact W 0; exact W 11
  exact W 102; exact W 15; exact W 4; exact W 63; exact W 6; exact W 43; exact W 0; exact W 9
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 180; exact W 3; exact W 28; exact W 27
  exact W 0; exact W 31; exact W 30; exact W 57

open OMA in
theorem OMA.b149 : ∀ n : ℕ, 14901 ≤ n → n ≤ 15000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 81; exact W 36; exact W 25; exact W 18; exact W 63; exact W 16; exact W 21
  exact W 30; exact W 13; exact W 180; exact W 45; exact W 16; exact W 117; exact W 24; exact W 137
  exact W 30; exact W 21; exact W 28; exact W 93; exact W 30; exact W 25; exact W 0; exact W 27
  exact W 58; exact W 3; exact W 30; exact W 41; exact W 0; exact W 39; exact W 8; exact W 81
  exact W 36; exact W 5; exact W 12; exact W 165; exact W 14; exact W 9; exact W 0; exact W 11
  exact W 72; exact W 75; exact W 4; exact W 117; exact W 6; exact W 23; exact W 0; exact W 9
  exact W 2; exact W 63; exact W 0; exact W 5; exact W 30; exact W 3; exact W 58; exact W 27
  exact W 0; exact W 11; exact W 72; exact W 9; exact W 22; exact W 111; exact W 6; exact W 67
  exact W 18; exact W 87; exact W 16; exact W 45; exact W 0; exact W 13; exact W 42; exact W 81
  exact W 44; exact W 87; exact W 78; exact W 7; exact W 54; exact W 39; exact W 82; exact W 33
  exact W 102; exact W 31; exact W 0; exact W 33; exact W 28; exact W 135; exact W 30; exact W 65
  exact W 42; exact W 93; exact W 22; exact W 69; exact W 24; exact W 37; exact W 66; exact W 57
  exact W 110; exact W 15; exact W 102; exact W 17

open OMA in
theorem OMA.b150 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 72; exact W 51; exact W 74; exact W 57; exact W 48; exact W 55; exact W 24; exact W 69
  exact W 52; exact W 63; exact W 42; exact W 61; exact W 0; exact W 63; exact W 2; exact W 303
  exact W 0; exact W 35; exact W 72; exact W 63; exact W 52; exact W 9; exact W 54; exact W 7
  exact W 96; exact W 57; exact W 80; exact W 45; exact W 72; exact W 47; exact W 0; exact W 75
  exact W 20; exact W 87; exact W 18; exact W 85; exact W 24; exact W 69; exact W 22; exact W 153
  exact W 90; exact W 11; exact W 30; exact W 87; exact W 28; exact W 15; exact W 30; exact W 35
  exact W 222; exact W 33; exact W 122; exact W 21; exact W 0; exact W 23; exact W 132; exact W 105
  exact W 4; exact W 129; exact W 42; exact W 47; exact W 0; exact W 45; exact W 10; exact W 135
  exact W 12; exact W 35; exact W 6; exact W 15; exact W 8; exact W 123; exact W 102; exact W 11
  exact W 0; exact W 57; exact W 2; exact W 15; exact W 0; exact W 5; exact W 192; exact W 3
  exact W 20; exact W 9; exact W 0; exact W 7; exact W 54; exact W 147; exact W 4; exact W 105
  exact W 12; exact W 17; exact W 0; exact W 9; exact W 80; exact W 147; exact W 12; exact W 5
  exact W 24; exact W 129; exact W 8; exact W 39

open OMA in
theorem OMA.b151 : ∀ n : ℕ, 15101 ≤ n → n ≤ 15200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 19; exact W 90; exact W 3; exact W 32; exact W 15; exact W 0; exact W 31
  exact W 78; exact W 27; exact W 10; exact W 81; exact W 36; exact W 7; exact W 24; exact W 15
  exact W 44; exact W 171; exact W 12; exact W 19; exact W 0; exact W 15; exact W 16; exact W 63
  exact W 24; exact W 5; exact W 66; exact W 21; exact W 8; exact W 9; exact W 0; exact W 41
  exact W 60; exact W 3; exact W 4; exact W 63; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 20; exact W 51; exact W 6; exact W 5; exact W 54; exact W 15; exact W 26; exact W 165
  exact W 0; exact W 11; exact W 90; exact W 21; exact W 46; exact W 33; exact W 6; exact W 17
  exact W 36; exact W 75; exact W 28; exact W 39; exact W 0; exact W 25; exact W 24; exact W 63
  exact W 28; exact W 27; exact W 6; exact W 19; exact W 30; exact W 63; exact W 22; exact W 99
  exact W 0; exact W 13; exact W 84; exact W 93; exact W 16; exact W 39; exact W 48; exact W 7
  exact W 60; exact W 45; exact W 10; exact W 93; exact W 48; exact W 13; exact W 0; exact W 39
  exact W 28; exact W 3; exact W 42; exact W 71; exact W 0; exact W 33; exact W 22; exact W 3
  exact W 36; exact W 61; exact W 0; exact W 27

open OMA in
theorem OMA.b152 : ∀ n : ℕ, 15201 ≤ n → n ≤ 15300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 40; exact W 15; exact W 30; exact W 55; exact W 12; exact W 57; exact W 20; exact W 9
  exact W 60; exact W 17; exact W 120; exact W 51; exact W 14; exact W 27; exact W 54; exact W 17
  exact W 0; exact W 45; exact W 58; exact W 21; exact W 48; exact W 5; exact W 36; exact W 63
  exact W 8; exact W 33; exact W 0; exact W 35; exact W 12; exact W 3; exact W 32; exact W 39
  exact W 0; exact W 7; exact W 36; exact W 63; exact W 4; exact W 21; exact W 90; exact W 23
  exact W 0; exact W 135; exact W 16; exact W 27; exact W 18; exact W 13; exact W 30; exact W 15
  exact W 22; exact W 9; exact W 18; exact W 11; exact W 36; exact W 105; exact W 14; exact W 15
  exact W 30; exact W 31; exact W 0; exact W 27; exact W 2; exact W 45; exact W 0; exact W 5
  exact W 6; exact W 3; exact W 4; exact W 9; exact W 0; exact W 1; exact W 0; exact W 111
  exact W 4; exact W 3; exact W 12; exact W 13; exact W 0; exact W 9; exact W 8; exact W 9
  exact W 18; exact W 5; exact W 6; exact W 15; exact W 14; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 153; exact W 22; exact W 15; exact W 6; exact W 5; exact W 18; exact W 33
  exact W 10; exact W 9; exact W 0; exact W 13

open OMA in
theorem OMA.b153 : ∀ n : ℕ, 15301 ≤ n → n ≤ 15400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 75; exact W 4; exact W 15; exact W 72; exact W 7; exact W 0; exact W 21
  exact W 10; exact W 3; exact W 48; exact W 49; exact W 0; exact W 15; exact W 16; exact W 3
  exact W 84; exact W 11; exact W 0; exact W 57; exact W 8; exact W 9; exact W 36; exact W 5
  exact W 6; exact W 57; exact W 50; exact W 21; exact W 0; exact W 1; exact W 0; exact W 45
  exact W 26; exact W 15; exact W 48; exact W 23; exact W 24; exact W 39; exact W 10; exact W 9
  exact W 42; exact W 35; exact W 30; exact W 15; exact W 14; exact W 15; exact W 114; exact W 29
  exact W 0; exact W 51; exact W 22; exact W 21; exact W 24; exact W 5; exact W 6; exact W 27
  exact W 26; exact W 69; exact W 0; exact W 1; exact W 0; exact W 99; exact W 14; exact W 75
  exact W 36; exact W 7; exact W 6; exact W 9; exact W 8; exact W 21; exact W 12; exact W 11
  exact W 0; exact W 87; exact W 2; exact W 15; exact W 0; exact W 5; exact W 48; exact W 3
  exact W 20; exact W 9; exact W 0; exact W 7; exact W 54; exact W 27; exact W 4; exact W 39
  exact W 12; exact W 61; exact W 0; exact W 9; exact W 20; exact W 33; exact W 18; exact W 5
  exact W 204; exact W 15; exact W 40; exact W 27

open OMA in
theorem OMA.b154 : ∀ n : ℕ, 15401 ≤ n → n ≤ 15500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 11; exact W 90; exact W 177; exact W 22; exact W 33; exact W 6; exact W 31
  exact W 18; exact W 33; exact W 28; exact W 39; exact W 0; exact W 13; exact W 24; exact W 57
  exact W 26; exact W 141; exact W 42; exact W 7; exact W 30; exact W 21; exact W 50; exact W 117
  exact W 42; exact W 13; exact W 0; exact W 15; exact W 38; exact W 81; exact W 30; exact W 19
  exact W 6; exact W 33; exact W 8; exact W 75; exact W 24; exact W 55; exact W 0; exact W 27
  exact W 2; exact W 51; exact W 0; exact W 17; exact W 6; exact W 183; exact W 4; exact W 135
  exact W 48; exact W 11; exact W 0; exact W 9; exact W 14; exact W 105; exact W 12; exact W 5
  exact W 84; exact W 15; exact W 8; exact W 33; exact W 0; exact W 11; exact W 144; exact W 3
  exact W 104; exact W 27; exact W 0; exact W 25; exact W 42; exact W 3; exact W 70; exact W 21
  exact W 0; exact W 23; exact W 36; exact W 75; exact W 16; exact W 105; exact W 18; exact W 13
  exact W 30; exact W 15; exact W 10; exact W 57; exact W 12; exact W 25; exact W 96; exact W 159
  exact W 22; exact W 51; exact W 78; exact W 19; exact W 0; exact W 33; exact W 2; exact W 45
  exact W 0; exact W 71; exact W 60; exact W 27

open OMA in
theorem OMA.b155 : ∀ n : ℕ, 15501 ≤ n → n ≤ 15600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 40; exact W 9; exact W 126; exact W 7; exact W 54; exact W 45; exact W 34; exact W 135
  exact W 42; exact W 17; exact W 0; exact W 15; exact W 46; exact W 87; exact W 54; exact W 43
  exact W 24; exact W 51; exact W 8; exact W 81; exact W 48; exact W 29; exact W 84; exact W 27
  exact W 58; exact W 15; exact W 0; exact W 31; exact W 78; exact W 117; exact W 20; exact W 201
  exact W 36; exact W 7; exact W 24; exact W 93; exact W 44; exact W 45; exact W 12; exact W 29
  exact W 0; exact W 99; exact W 16; exact W 105; exact W 84; exact W 5; exact W 36; exact W 21
  exact W 52; exact W 9; exact W 0; exact W 55; exact W 114; exact W 27; exact W 4; exact W 45
  exact W 84; exact W 61; exact W 0; exact W 9; exact W 20; exact W 21; exact W 66; exact W 5
  exact W 54; exact W 15; exact W 16; exact W 75; exact W 0; exact W 11; exact W 12; exact W 75
  exact W 46; exact W 33; exact W 6; exact W 7; exact W 66; exact W 51; exact W 28; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 57; exact W 16; exact W 75; exact W 60; exact W 19
  exact W 30; exact W 39; exact W 10; exact W 9; exact W 180; exact W 13; exact W 12; exact W 45
  exact W 46; exact W 225; exact W 30; exact W 19

open OMA in
theorem OMA.b156 : ∀ n : ℕ, 15601 ≤ n → n ≤ 15700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 129; exact W 44; exact W 3; exact W 24; exact W 23; exact W 0; exact W 39
  exact W 40; exact W 9; exact W 30; exact W 29; exact W 6; exact W 33; exact W 14; exact W 33
  exact W 66; exact W 11; exact W 0; exact W 51; exact W 20; exact W 21; exact W 126; exact W 5
  exact W 18; exact W 45; exact W 20; exact W 21; exact W 0; exact W 11; exact W 12; exact W 51
  exact W 14; exact W 15; exact W 6; exact W 7; exact W 30; exact W 9; exact W 10; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 10; exact W 9; exact W 84; exact W 7; exact W 6; exact W 15
  exact W 10; exact W 9; exact W 12; exact W 11; exact W 0; exact W 21; exact W 16; exact W 3
  exact W 18; exact W 5; exact W 0; exact W 99; exact W 2; exact W 9; exact W 0; exact W 11
  exact W 6; exact W 93; exact W 4; exact W 57; exact W 6; exact W 49; exact W 0; exact W 51
  exact W 2; exact W 141; exact W 0; exact W 43; exact W 42; exact W 45; exact W 40; exact W 39
  exact W 42; exact W 41; exact W 42; exact W 45; exact W 44; exact W 33; exact W 54; exact W 35
  exact W 30; exact W 51; exact W 28; exact W 33

open OMA in
theorem OMA.b157 : ∀ n : ℕ, 15701 ≤ n → n ≤ 15800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 30; exact W 31; exact W 24; exact W 33; exact W 22; exact W 27; exact W 24; exact W 25
  exact W 30; exact W 27; exact W 28; exact W 105; exact W 84; exact W 35; exact W 72; exact W 33
  exact W 50; exact W 69; exact W 48; exact W 41; exact W 102; exact W 39; exact W 44; exact W 63
  exact W 42; exact W 47; exact W 0; exact W 45; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 9
  exact W 8; exact W 75; exact W 6; exact W 5; exact W 78; exact W 15; exact W 14; exact W 69
  exact W 0; exact W 11; exact W 72; exact W 15; exact W 14; exact W 105; exact W 6; exact W 17
  exact W 30; exact W 9; exact W 28; exact W 27; exact W 0; exact W 25; exact W 24; exact W 3
  exact W 26; exact W 123; exact W 0; exact W 19; exact W 90; exact W 3; exact W 32; exact W 45
  exact W 0; exact W 13; exact W 42; exact W 15; exact W 10; exact W 39; exact W 12; exact W 7
  exact W 42; exact W 9; exact W 34; exact W 105; exact W 12; exact W 37; exact W 0; exact W 15
  exact W 2; exact W 111; exact W 0; exact W 5; exact W 66; exact W 3; exact W 8; exact W 63
  exact W 0; exact W 11; exact W 60; exact W 3

open OMA in
theorem OMA.b158 : ∀ n : ℕ, 15801 ≤ n → n ≤ 15900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 118; exact W 15; exact W 0; exact W 13; exact W 18; exact W 3; exact W 10; exact W 69
  exact W 0; exact W 7; exact W 78; exact W 75; exact W 4; exact W 75; exact W 66; exact W 7
  exact W 0; exact W 69; exact W 58; exact W 3; exact W 60; exact W 55; exact W 0; exact W 57
  exact W 34; exact W 87; exact W 54; exact W 31; exact W 90; exact W 57; exact W 28; exact W 45
  exact W 264; exact W 25; exact W 102; exact W 45; exact W 40; exact W 21; exact W 42; exact W 37
  exact W 18; exact W 39; exact W 34; exact W 57; exact W 36; exact W 43; exact W 30; exact W 39
  exact W 32; exact W 27; exact W 120; exact W 29; exact W 36; exact W 105; exact W 32; exact W 33
  exact W 66; exact W 49; exact W 0; exact W 63; exact W 52; exact W 39; exact W 60; exact W 55
  exact W 42; exact W 57; exact W 70; exact W 9; exact W 102; exact W 11; exact W 48; exact W 99
  exact W 14; exact W 15; exact W 84; exact W 115; exact W 0; exact W 81; exact W 2; exact W 21
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 81; exact W 10; exact W 15; exact W 210; exact W 7; exact W 6; exact W 105
  exact W 10; exact W 9; exact W 102; exact W 13

open OMA in
theorem OMA.b159 : ∀ n : ℕ, 15901 ≤ n → n ≤ 16000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 21; exact W 16; exact W 3; exact W 18; exact W 17; exact W 0; exact W 99
  exact W 28; exact W 3; exact W 150; exact W 11; exact W 0; exact W 147; exact W 8; exact W 3
  exact W 144; exact W 5; exact W 0; exact W 39; exact W 2; exact W 15; exact W 0; exact W 35
  exact W 12; exact W 45; exact W 46; exact W 9; exact W 42; exact W 7; exact W 42; exact W 129
  exact W 26; exact W 57; exact W 126; exact W 23; exact W 0; exact W 129; exact W 20; exact W 33
  exact W 18; exact W 29; exact W 30; exact W 57; exact W 26; exact W 27; exact W 24; exact W 11
  exact W 42; exact W 141; exact W 50; exact W 39; exact W 144; exact W 17; exact W 18; exact W 147
  exact W 34; exact W 99; exact W 0; exact W 41; exact W 72; exact W 39; exact W 44; exact W 27
  exact W 6; exact W 7; exact W 66; exact W 159; exact W 32; exact W 63; exact W 0; exact W 1
  exact W 0; exact W 87; exact W 16; exact W 57; exact W 90; exact W 55; exact W 78; exact W 21
  exact W 10; exact W 9; exact W 24; exact W 77; exact W 48; exact W 15; exact W 14; exact W 69
  exact W 18; exact W 17; exact W 0; exact W 69; exact W 70; exact W 75; exact W 72; exact W 5
  exact W 60; exact W 75; exact W 8; exact W 63

open OMA in
theorem OMA.b160 : ∀ n : ℕ, 16001 ≤ n → n ≤ 16100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 31; exact W 30; exact W 3; exact W 68; exact W 105; exact W 0; exact W 49
  exact W 102; exact W 51; exact W 52; exact W 21; exact W 54; exact W 43; exact W 42; exact W 45
  exact W 16; exact W 45; exact W 48; exact W 13; exact W 48; exact W 51; exact W 50; exact W 33
  exact W 66; exact W 35; exact W 36; exact W 69; exact W 28; exact W 39; exact W 30; exact W 25
  exact W 0; exact W 27; exact W 28; exact W 147; exact W 30; exact W 31; exact W 48; exact W 33
  exact W 50; exact W 69; exact W 84; exact W 43; exact W 12; exact W 45; exact W 14; exact W 15
  exact W 42; exact W 17; exact W 18; exact W 45; exact W 20; exact W 135; exact W 48; exact W 55
  exact W 0; exact W 135; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 15
  exact W 0; exact W 13; exact W 12; exact W 15; exact W 10; exact W 9; exact W 12; exact W 7
  exact W 108; exact W 9; exact W 14; exact W 27; exact W 12; exact W 17; exact W 0; exact W 15
  exact W 2; exact W 21; exact W 0; exact W 5; exact W 156; exact W 3; exact W 8; exact W 177
  exact W 0; exact W 29; exact W 12; exact W 3

open OMA in
theorem OMA.b161 : ∀ n : ℕ, 16101 ≤ n → n ≤ 16200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 39; exact W 0; exact W 7; exact W 36; exact W 33; exact W 4; exact W 75
  exact W 18; exact W 77; exact W 0; exact W 15; exact W 26; exact W 27; exact W 12; exact W 25
  exact W 216; exact W 21; exact W 8; exact W 63; exact W 18; exact W 19; exact W 60; exact W 63
  exact W 14; exact W 15; exact W 0; exact W 55; exact W 60; exact W 57; exact W 58; exact W 99
  exact W 6; exact W 7; exact W 48; exact W 165; exact W 46; exact W 51; exact W 0; exact W 1
  exact W 0; exact W 45; exact W 40; exact W 87; exact W 42; exact W 43; exact W 36; exact W 45
  exact W 38; exact W 39; exact W 78; exact W 41; exact W 96; exact W 63; exact W 28; exact W 93
  exact W 30; exact W 31; exact W 72; exact W 33; exact W 22; exact W 21; exact W 24; exact W 23
  exact W 24; exact W 27; exact W 26; exact W 81; exact W 282; exact W 59; exact W 60; exact W 45
  exact W 76; exact W 237; exact W 48; exact W 73; exact W 90; exact W 39; exact W 38; exact W 69
  exact W 42; exact W 41; exact W 0; exact W 45; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 81; exact W 0; exact W 55; exact W 54; exact W 57
  exact W 56; exact W 135; exact W 102; exact W 17

open OMA in
theorem OMA.b162 : ∀ n : ℕ, 16201 ≤ n → n ≤ 16300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 132; exact W 15; exact W 14; exact W 63; exact W 12; exact W 17; exact W 24; exact W 15
  exact W 20; exact W 21; exact W 18; exact W 19; exact W 126; exact W 87; exact W 104; exact W 33
  exact W 0; exact W 31; exact W 30; exact W 3; exact W 28; exact W 111; exact W 0; exact W 7
  exact W 42; exact W 3; exact W 4; exact W 39; exact W 0; exact W 1; exact W 0; exact W 129
  exact W 16; exact W 147; exact W 18; exact W 13; exact W 96; exact W 15; exact W 10; exact W 9
  exact W 12; exact W 11; exact W 174; exact W 57; exact W 22; exact W 135; exact W 54; exact W 19
  exact W 0; exact W 111; exact W 2; exact W 21; exact W 0; exact W 65; exact W 114; exact W 63
  exact W 154; exact W 9; exact W 42; exact W 7; exact W 12; exact W 39; exact W 10; exact W 75
  exact W 36; exact W 35; exact W 0; exact W 51; exact W 80; exact W 3; exact W 48; exact W 89
  exact W 0; exact W 45; exact W 26; exact W 87; exact W 24; exact W 55; exact W 90; exact W 141
  exact W 52; exact W 51; exact W 66; exact W 17; exact W 54; exact W 33; exact W 14; exact W 231
  exact W 60; exact W 59; exact W 42; exact W 69; exact W 26; exact W 45; exact W 66; exact W 23
  exact W 66; exact W 195; exact W 50; exact W 33

open OMA in
theorem OMA.b163 : ∀ n : ℕ, 16301 ≤ n → n ≤ 16400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 79; exact W 30; exact W 117; exact W 56; exact W 33; exact W 54; exact W 41
  exact W 60; exact W 9; exact W 38; exact W 249; exact W 120; exact W 47; exact W 48; exact W 177
  exact W 16; exact W 45; exact W 0; exact W 19; exact W 48; exact W 99; exact W 94; exact W 57
  exact W 24; exact W 7; exact W 54; exact W 99; exact W 10; exact W 81; exact W 30; exact W 31
  exact W 0; exact W 15; exact W 34; exact W 3; exact W 84; exact W 89; exact W 0; exact W 21
  exact W 8; exact W 69; exact W 90; exact W 5; exact W 72; exact W 207; exact W 14; exact W 15
  exact W 0; exact W 11; exact W 12; exact W 99; exact W 80; exact W 15; exact W 6; exact W 7
  exact W 24; exact W 129; exact W 10; exact W 21; exact W 0; exact W 1; exact W 0; exact W 63
  exact W 4; exact W 3; exact W 66; exact W 49; exact W 0; exact W 51; exact W 10; exact W 9
  exact W 54; exact W 73; exact W 6; exact W 57; exact W 44; exact W 39; exact W 150; exact W 31
  exact W 0; exact W 165; exact W 34; exact W 135; exact W 36; exact W 25; exact W 24; exact W 39
  exact W 28; exact W 21; exact W 30; exact W 29; exact W 24; exact W 33; exact W 26; exact W 15
  exact W 36; exact W 29; exact W 18; exact W 51

open OMA in
theorem OMA.b164 : ∀ n : ℕ, 16401 ≤ n → n ≤ 16500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 171; exact W 84; exact W 23; exact W 42; exact W 45; exact W 26; exact W 39
  exact W 222; exact W 41; exact W 0; exact W 195; exact W 64; exact W 3; exact W 66; exact W 5
  exact W 0; exact W 69; exact W 2; exact W 57; exact W 0; exact W 5; exact W 54; exact W 3
  exact W 8; exact W 93; exact W 0; exact W 59; exact W 18; exact W 3; exact W 20; exact W 15
  exact W 0; exact W 13; exact W 18; exact W 15; exact W 10; exact W 165; exact W 12; exact W 7
  exact W 78; exact W 9; exact W 10; exact W 33; exact W 84; exact W 35; exact W 0; exact W 99
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 27; exact W 22; exact W 117
  exact W 24; exact W 89; exact W 192; exact W 27; exact W 92; exact W 15; exact W 30; exact W 13
  exact W 12; exact W 15; exact W 14; exact W 51; exact W 18; exact W 17; exact W 90; exact W 21
  exact W 20; exact W 93; exact W 54; exact W 43; exact W 0; exact W 51; exact W 2; exact W 213
  exact W 0; exact W 5; exact W 36; exact W 3; exact W 8; exact W 33; exact W 0; exact W 41
  exact W 72; exact W 3; exact W 38; exact W 75; exact W 0; exact W 67; exact W 78; exact W 135
  exact W 50; exact W 21; exact W 48; exact W 19

open OMA in
theorem OMA.b165 : ∀ n : ℕ, 16501 ≤ n → n ≤ 16600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 132; exact W 51; exact W 16; exact W 57; exact W 24; exact W 13; exact W 54; exact W 21
  exact W 58; exact W 57; exact W 18; exact W 35; exact W 60; exact W 33; exact W 38; exact W 135
  exact W 30; exact W 85; exact W 0; exact W 27; exact W 40; exact W 45; exact W 30; exact W 5
  exact W 48; exact W 93; exact W 34; exact W 75; exact W 0; exact W 37; exact W 120; exact W 99
  exact W 14; exact W 117; exact W 84; exact W 17; exact W 120; exact W 9; exact W 92; exact W 21
  exact W 12; exact W 61; exact W 24; exact W 63; exact W 16; exact W 27; exact W 0; exact W 19
  exact W 102; exact W 3; exact W 22; exact W 99; exact W 0; exact W 7; exact W 78; exact W 63
  exact W 4; exact W 141; exact W 72; exact W 7; exact W 0; exact W 69; exact W 10; exact W 3
  exact W 84; exact W 37; exact W 0; exact W 39; exact W 50; exact W 3; exact W 78; exact W 79
  exact W 0; exact W 45; exact W 28; exact W 57; exact W 30; exact W 25; exact W 162; exact W 27
  exact W 52; exact W 21; exact W 36; exact W 23; exact W 18; exact W 33; exact W 20; exact W 15
  exact W 42; exact W 17; exact W 138; exact W 39; exact W 26; exact W 147; exact W 66; exact W 23
  exact W 36; exact W 51; exact W 32; exact W 33

open OMA in
theorem OMA.b166 : ∀ n : ℕ, 16601 ≤ n → n ≤ 16700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 48; exact W 29; exact W 0; exact W 57; exact W 2; exact W 45; exact W 0; exact W 41
  exact W 42; exact W 63; exact W 8; exact W 39; exact W 6; exact W 47; exact W 42; exact W 87
  exact W 14; exact W 15; exact W 0; exact W 13; exact W 210; exact W 69; exact W 50; exact W 105
  exact W 6; exact W 7; exact W 24; exact W 21; exact W 22; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 16; exact W 63; exact W 150; exact W 19; exact W 120; exact W 9
  exact W 8; exact W 9; exact W 294; exact W 13; exact W 12; exact W 15; exact W 14; exact W 45
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 4; exact W 3; exact W 6; exact W 5
  exact W 0; exact W 105; exact W 2; exact W 87; exact W 0; exact W 11; exact W 30; exact W 237
  exact W 8; exact W 33; exact W 6; exact W 35; exact W 252; exact W 21; exact W 20; exact W 21
  exact W 0; exact W 17; exact W 18; exact W 15; exact W 16; exact W 21; exact W 132; exact W 19
  exact W 48; exact W 9; exact W 10; exact W 237; exact W 78; exact W 13; exact W 54; exact W 15
  exact W 40; exact W 39; exact W 0; exact W 1; exact W 0; exact W 207; exact W 4; exact W 3
  exact W 6; exact W 5; exact W 0; exact W 171

open OMA in
theorem OMA.b167 : ∀ n : ℕ, 16701 ≤ n → n ≤ 16800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 2; exact W 45; exact W 0; exact W 43; exact W 54; exact W 57; exact W 34; exact W 51
  exact W 78; exact W 19; exact W 18; exact W 51; exact W 110; exact W 15; exact W 96; exact W 13
  exact W 24; exact W 45; exact W 28; exact W 21; exact W 90; exact W 19; exact W 24; exact W 63
  exact W 22; exact W 33; exact W 36; exact W 35; exact W 0; exact W 57; exact W 28; exact W 99
  exact W 30; exact W 77; exact W 6; exact W 75; exact W 86; exact W 9; exact W 48; exact W 47
  exact W 0; exact W 69; exact W 44; exact W 3; exact W 42; exact W 17; exact W 0; exact W 75
  exact W 130; exact W 9; exact W 60; exact W 11; exact W 6; exact W 135; exact W 8; exact W 123
  exact W 54; exact W 29; exact W 0; exact W 69; exact W 2; exact W 69; exact W 0; exact W 23
  exact W 66; exact W 63; exact W 20; exact W 75; exact W 120; exact W 41; exact W 72; exact W 99
  exact W 14; exact W 207; exact W 12; exact W 35; exact W 126; exact W 105; exact W 32; exact W 51
  exact W 90; exact W 41; exact W 180; exact W 153; exact W 26; exact W 45; exact W 0; exact W 41
  exact W 42; exact W 99; exact W 32; exact W 51; exact W 30; exact W 35; exact W 36; exact W 33
  exact W 34; exact W 105; exact W 12; exact W 71

open OMA in
theorem OMA.b168 : ∀ n : ℕ, 16801 ≤ n → n ≤ 16900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 99; exact W 40; exact W 75; exact W 18; exact W 65; exact W 114; exact W 21
  exact W 22; exact W 69; exact W 0; exact W 71; exact W 66; exact W 123; exact W 28; exact W 87
  exact W 6; exact W 71; exact W 60; exact W 9; exact W 10; exact W 81; exact W 0; exact W 65
  exact W 78; exact W 3; exact W 4; exact W 99; exact W 0; exact W 1; exact W 0; exact W 69
  exact W 10; exact W 87; exact W 48; exact W 7; exact W 6; exact W 51; exact W 92; exact W 81
  exact W 30; exact W 79; exact W 0; exact W 57; exact W 34; exact W 117; exact W 24; exact W 89
  exact W 192; exact W 21; exact W 20; exact W 111; exact W 30; exact W 25; exact W 24; exact W 27
  exact W 14; exact W 129; exact W 30; exact W 29; exact W 18; exact W 39; exact W 20; exact W 117
  exact W 36; exact W 23; exact W 36; exact W 165; exact W 58; exact W 111; exact W 0; exact W 29
  exact W 30; exact W 63; exact W 4; exact W 45; exact W 6; exact W 49; exact W 0; exact W 9
  exact W 2; exact W 39; exact W 0; exact W 5; exact W 42; exact W 3; exact W 16; exact W 141
  exact W 0; exact W 11; exact W 12; exact W 9; exact W 10; exact W 135; exact W 6; exact W 7
  exact W 66; exact W 135; exact W 28; exact W 21

open OMA in
theorem OMA.b169 : ∀ n : ℕ, 16901 ≤ n → n ≤ 17000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 1; exact W 0; exact W 33; exact W 16; exact W 75; exact W 24; exact W 19
  exact W 78; exact W 21; exact W 10; exact W 9; exact W 24; exact W 13; exact W 12; exact W 15
  exact W 14; exact W 75; exact W 18; exact W 17; exact W 0; exact W 21; exact W 20; exact W 3
  exact W 54; exact W 5; exact W 0; exact W 99; exact W 2; exact W 51; exact W 0; exact W 5
  exact W 30; exact W 3; exact W 8; exact W 57; exact W 0; exact W 49; exact W 108; exact W 3
  exact W 38; exact W 21; exact W 0; exact W 43; exact W 18; exact W 75; exact W 16; exact W 45
  exact W 78; exact W 13; exact W 30; exact W 69; exact W 10; exact W 27; exact W 24; exact W 25
  exact W 30; exact W 21; exact W 22; exact W 33; exact W 18; exact W 19; exact W 0; exact W 63
  exact W 22; exact W 45; exact W 66; exact W 25; exact W 42; exact W 147; exact W 8; exact W 9
  exact W 144; exact W 37; exact W 12; exact W 45; exact W 34; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 39; exact W 4; exact W 3; exact W 42; exact W 7; exact W 0; exact W 45
  exact W 52; exact W 3; exact W 102; exact W 29; exact W 0; exact W 105; exact W 16; exact W 15
  exact W 96; exact W 35; exact W 12; exact W 21

open OMA in
theorem OMA.b170 : ∀ n : ℕ, 17001 ≤ n → n ≤ 17100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 9; exact W 24; exact W 17; exact W 24; exact W 27; exact W 14; exact W 21
  exact W 108; exact W 17; exact W 0; exact W 81; exact W 20; exact W 27; exact W 78; exact W 5
  exact W 24; exact W 75; exact W 8; exact W 9; exact W 0; exact W 11; exact W 30; exact W 3
  exact W 4; exact W 15; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 21
  exact W 0; exact W 7; exact W 6; exact W 57; exact W 4; exact W 9; exact W 60; exact W 7
  exact W 0; exact W 141; exact W 10; exact W 3; exact W 114; exact W 53; exact W 0; exact W 69
  exact W 28; exact W 3; exact W 72; exact W 25; exact W 0; exact W 153; exact W 22; exact W 135
  exact W 36; exact W 65; exact W 18; exact W 33; exact W 32; exact W 15; exact W 30; exact W 35
  exact W 12; exact W 33; exact W 26; exact W 39; exact W 48; exact W 23; exact W 168; exact W 45
  exact W 20; exact W 33; exact W 42; exact W 23; exact W 0; exact W 45; exact W 38; exact W 27
  exact W 102; exact W 35; exact W 54; exact W 105; exact W 8; exact W 105; exact W 144; exact W 11
  exact W 48; exact W 69; exact W 98; exact W 15; exact W 0; exact W 65; exact W 42; exact W 3
  exact W 20; exact W 69; exact W 0; exact W 7

open OMA in
theorem OMA.b171 : ∀ n : ℕ, 17101 ≤ n → n ≤ 17200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 90; exact W 81; exact W 4; exact W 63; exact W 12; exact W 53; exact W 0; exact W 9
  exact W 80; exact W 57; exact W 12; exact W 5; exact W 126; exact W 93; exact W 8; exact W 75
  exact W 0; exact W 19; exact W 72; exact W 3; exact W 68; exact W 15; exact W 0; exact W 83
  exact W 78; exact W 33; exact W 10; exact W 75; exact W 30; exact W 7; exact W 78; exact W 99
  exact W 26; exact W 57; exact W 156; exact W 95; exact W 0; exact W 21; exact W 92; exact W 63
  exact W 18; exact W 25; exact W 66; exact W 45; exact W 22; exact W 93; exact W 204; exact W 11
  exact W 42; exact W 33; exact W 52; exact W 15; exact W 30; exact W 37; exact W 48; exact W 33
  exact W 34; exact W 51; exact W 0; exact W 23; exact W 132; exact W 45; exact W 4; exact W 27
  exact W 42; exact W 43; exact W 0; exact W 225; exact W 62; exact W 33; exact W 12; exact W 35
  exact W 36; exact W 15; exact W 8; exact W 123; exact W 54; exact W 11; exact W 12; exact W 147
  exact W 22; exact W 75; exact W 0; exact W 25; exact W 18; exact W 3; exact W 4; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 99; exact W 10; exact W 147; exact W 12; exact W 7
  exact W 6; exact W 9; exact W 8; exact W 9

open OMA in
theorem OMA.b172 : ∀ n : ℕ, 17201 ≤ n → n ≤ 17300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 270; exact W 125; exact W 0; exact W 87; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 20; exact W 45; exact W 114; exact W 25; exact W 24; exact W 117
  exact W 14; exact W 81; exact W 12; exact W 11; exact W 18; exact W 99; exact W 16; exact W 15
  exact W 66; exact W 67; exact W 90; exact W 105; exact W 62; exact W 27; exact W 0; exact W 25
  exact W 24; exact W 117; exact W 4; exact W 183; exact W 54; exact W 55; exact W 0; exact W 51
  exact W 50; exact W 51; exact W 84; exact W 13; exact W 54; exact W 87; exact W 44; exact W 9
  exact W 42; exact W 41; exact W 42; exact W 69; exact W 46; exact W 45; exact W 66; exact W 65
  exact W 0; exact W 69; exact W 68; exact W 57; exact W 30; exact W 31; exact W 54; exact W 57
  exact W 26; exact W 27; exact W 60; exact W 59; exact W 30; exact W 63; exact W 62; exact W 69
  exact W 114; exact W 17; exact W 18; exact W 45; exact W 74; exact W 21; exact W 48; exact W 41
  exact W 78; exact W 51; exact W 44; exact W 75; exact W 102; exact W 47; exact W 30; exact W 99
  exact W 32; exact W 51; exact W 0; exact W 1; exact W 0; exact W 177; exact W 4; exact W 3
  exact W 90; exact W 89; exact W 0; exact W 93

open OMA in
theorem OMA.b173 : ∀ n : ℕ, 17301 ≤ n → n ≤ 17400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 92; exact W 99; exact W 114; exact W 13; exact W 12; exact W 15; exact W 14; exact W 9
  exact W 18; exact W 11; exact W 72; exact W 21; exact W 14; exact W 75; exact W 156; exact W 17
  exact W 0; exact W 159; exact W 2; exact W 21; exact W 0; exact W 5; exact W 66; exact W 3
  exact W 8; exact W 33; exact W 0; exact W 89; exact W 12; exact W 3; exact W 10; exact W 165
  exact W 0; exact W 7; exact W 42; exact W 15; exact W 4; exact W 21; exact W 12; exact W 19
  exact W 0; exact W 9; exact W 16; exact W 45; exact W 138; exact W 5; exact W 30; exact W 141
  exact W 28; exact W 9; exact W 0; exact W 25; exact W 36; exact W 33; exact W 4; exact W 63
  exact W 30; exact W 25; exact W 0; exact W 27; exact W 28; exact W 21; exact W 30; exact W 13
  exact W 24; exact W 207; exact W 16; exact W 9; exact W 18; exact W 19; exact W 12; exact W 21
  exact W 14; exact W 15; exact W 42; exact W 17; exact W 0; exact W 195; exact W 38; exact W 3
  exact W 90; exact W 5; exact W 0; exact W 33; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 3; exact W 2; exact W 9; exact W 0; exact W 7; exact W 6; exact W 75
  exact W 4; exact W 21; exact W 72; exact W 17

open OMA in
theorem OMA.b174 : ∀ n : ℕ, 17401 ≤ n → n ≤ 17500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 15; exact W 14; exact W 15; exact W 12; exact W 13; exact W 24; exact W 75
  exact W 8; exact W 9; exact W 60; exact W 19; exact W 30; exact W 63; exact W 28; exact W 15
  exact W 0; exact W 1; exact W 0; exact W 69; exact W 28; exact W 21; exact W 96; exact W 7
  exact W 6; exact W 93; exact W 40; exact W 39; exact W 42; exact W 13; exact W 0; exact W 39
  exact W 16; exact W 15; exact W 42; exact W 35; exact W 6; exact W 45; exact W 38; exact W 9
  exact W 48; exact W 25; exact W 0; exact W 27; exact W 26; exact W 3; exact W 30; exact W 29
  exact W 0; exact W 33; exact W 20; exact W 261; exact W 36; exact W 23; exact W 12; exact W 63
  exact W 14; exact W 9; exact W 138; exact W 11; exact W 30; exact W 111; exact W 14; exact W 33
  exact W 114; exact W 17; exact W 0; exact W 51; exact W 2; exact W 21; exact W 0; exact W 5
  exact W 24; exact W 3; exact W 8; exact W 33; exact W 0; exact W 11; exact W 12; exact W 3
  exact W 10; exact W 15; exact W 0; exact W 7; exact W 54; exact W 3; exact W 4; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 105; exact W 4; exact W 3; exact W 24; exact W 13
  exact W 0; exact W 21; exact W 10; exact W 9

open OMA in
theorem OMA.b175 : ∀ n : ℕ, 17501 ≤ n → n ≤ 17600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 71; exact W 6; exact W 15; exact W 14; exact W 63; exact W 90; exact W 11
  exact W 0; exact W 117; exact W 28; exact W 69; exact W 96; exact W 5; exact W 24; exact W 165
  exact W 34; exact W 21; exact W 0; exact W 31; exact W 30; exact W 51; exact W 46; exact W 15
  exact W 48; exact W 43; exact W 96; exact W 45; exact W 10; exact W 21; exact W 42; exact W 41
  exact W 36; exact W 45; exact W 16; exact W 45; exact W 60; exact W 41; exact W 0; exact W 57
  exact W 32; exact W 141; exact W 54; exact W 25; exact W 6; exact W 27; exact W 50; exact W 51
  exact W 30; exact W 31; exact W 0; exact W 75; exact W 44; exact W 15; exact W 72; exact W 17
  exact W 66; exact W 39; exact W 20; exact W 9; exact W 168; exact W 11; exact W 96; exact W 45
  exact W 14; exact W 15; exact W 90; exact W 29; exact W 0; exact W 87; exact W 2; exact W 141
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 81; exact W 0; exact W 1
  exact W 0; exact W 99; exact W 14; exact W 15; exact W 12; exact W 13; exact W 36; exact W 9
  exact W 8; exact W 9; exact W 18; exact W 115; exact W 144; exact W 15; exact W 14; exact W 27
  exact W 0; exact W 1; exact W 0; exact W 27

open OMA in
theorem OMA.b176 : ∀ n : ℕ, 17601 ≤ n → n ≤ 17700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 22; exact W 21; exact W 6; exact W 5; exact W 54; exact W 123; exact W 130; exact W 99
  exact W 0; exact W 13; exact W 12; exact W 15; exact W 14; exact W 45; exact W 42; exact W 7
  exact W 66; exact W 9; exact W 38; exact W 39; exact W 48; exact W 125; exact W 0; exact W 45
  exact W 2; exact W 57; exact W 0; exact W 29; exact W 30; exact W 51; exact W 50; exact W 51
  exact W 24; exact W 25; exact W 126; exact W 147; exact W 146; exact W 69; exact W 30; exact W 17
  exact W 18; exact W 15; exact W 16; exact W 63; exact W 36; exact W 23; exact W 66; exact W 21
  exact W 80; exact W 99; exact W 78; exact W 29; exact W 30; exact W 27; exact W 28; exact W 57
  exact W 0; exact W 1; exact W 0; exact W 87; exact W 52; exact W 165; exact W 6; exact W 5
  exact W 42; exact W 273; exact W 40; exact W 45; exact W 0; exact W 11; exact W 12; exact W 75
  exact W 64; exact W 75; exact W 6; exact W 7; exact W 186; exact W 51; exact W 70; exact W 57
  exact W 0; exact W 1; exact W 0; exact W 105; exact W 28; exact W 27; exact W 60; exact W 19
  exact W 138; exact W 93; exact W 22; exact W 69; exact W 36; exact W 13; exact W 12; exact W 87
  exact W 16; exact W 15; exact W 30; exact W 91

open OMA in
theorem OMA.b177 : ∀ n : ℕ, 17701 ≤ n → n ≤ 17800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 150; exact W 45; exact W 34; exact W 45; exact W 24; exact W 23; exact W 0; exact W 39
  exact W 28; exact W 3; exact W 192; exact W 115; exact W 0; exact W 33; exact W 32; exact W 33
  exact W 90; exact W 11; exact W 120; exact W 63; exact W 8; exact W 15; exact W 66; exact W 65
  exact W 12; exact W 57; exact W 20; exact W 21; exact W 0; exact W 17; exact W 18; exact W 51
  exact W 4; exact W 27; exact W 54; exact W 53; exact W 0; exact W 9; exact W 10; exact W 141
  exact W 162; exact W 5; exact W 6; exact W 63; exact W 16; exact W 165; exact W 0; exact W 1
  exact W 0; exact W 141; exact W 38; exact W 39; exact W 84; exact W 7; exact W 6; exact W 27
  exact W 50; exact W 219; exact W 30; exact W 23; exact W 0; exact W 279; exact W 26; exact W 27
  exact W 18; exact W 17; exact W 60; exact W 21; exact W 20; exact W 21; exact W 288; exact W 11
  exact W 66; exact W 117; exact W 14; exact W 15; exact W 30; exact W 29; exact W 72; exact W 111
  exact W 100; exact W 45; exact W 0; exact W 23; exact W 78; exact W 3; exact W 4; exact W 39
  exact W 0; exact W 1; exact W 0; exact W 45; exact W 44; exact W 33; exact W 12; exact W 67
  exact W 84; exact W 9; exact W 8; exact W 39

open OMA in
theorem OMA.b178 : ∀ n : ℕ, 17801 ≤ n → n ≤ 17900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 120; exact W 89; exact W 120; exact W 135; exact W 22; exact W 45; exact W 0; exact W 19
  exact W 18; exact W 27; exact W 28; exact W 51; exact W 24; exact W 23; exact W 24; exact W 87
  exact W 10; exact W 105; exact W 72; exact W 31; exact W 30; exact W 15; exact W 16; exact W 87
  exact W 78; exact W 37; exact W 0; exact W 81; exact W 22; exact W 81; exact W 150; exact W 5
  exact W 6; exact W 87; exact W 28; exact W 45; exact W 0; exact W 1; exact W 0; exact W 51
  exact W 50; exact W 81; exact W 60; exact W 7; exact W 6; exact W 57; exact W 56; exact W 111
  exact W 42; exact W 13; exact W 0; exact W 69; exact W 70; exact W 27; exact W 48; exact W 65
  exact W 6; exact W 51; exact W 22; exact W 21; exact W 78; exact W 115; exact W 0; exact W 27
  exact W 26; exact W 15; exact W 120; exact W 41; exact W 42; exact W 33; exact W 20; exact W 9
  exact W 36; exact W 35; exact W 36; exact W 267; exact W 14; exact W 51; exact W 42; exact W 29
  exact W 0; exact W 75; exact W 20; exact W 45; exact W 96; exact W 5; exact W 24; exact W 51
  exact W 50; exact W 39; exact W 0; exact W 11; exact W 30; exact W 87; exact W 14; exact W 15
  exact W 6; exact W 59; exact W 60; exact W 9

open OMA in
theorem OMA.b179 : ∀ n : ℕ, 17901 ≤ n → n ≤ 18000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 21; exact W 0; exact W 53; exact W 24; exact W 3; exact W 4; exact W 69
  exact W 0; exact W 1; exact W 0; exact W 9; exact W 10; exact W 63; exact W 6; exact W 5
  exact W 6; exact W 129; exact W 10; exact W 9; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 4; exact W 3; exact W 120; exact W 121; exact W 0; exact W 9; exact W 8; exact W 81
  exact W 24; exact W 5; exact W 24; exact W 45; exact W 34; exact W 75; exact W 0; exact W 17
  exact W 18; exact W 39; exact W 14; exact W 15; exact W 36; exact W 25; exact W 24; exact W 9
  exact W 10; exact W 21; exact W 30; exact W 29; exact W 24; exact W 33; exact W 16; exact W 33
  exact W 0; exact W 1; exact W 0; exact W 21; exact W 52; exact W 51; exact W 24; exact W 7
  exact W 6; exact W 75; exact W 10; exact W 9; exact W 12; exact W 11; exact W 0; exact W 15
  exact W 14; exact W 3; exact W 66; exact W 5; exact W 0; exact W 69; exact W 2; exact W 9
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 27; exact W 0; exact W 1
  exact W 0; exact W 51; exact W 52; exact W 21; exact W 54; exact W 55; exact W 18; exact W 93
  exact W 16; exact W 135; exact W 42; exact W 13

open OMA in
theorem OMA.b180 : ∀ n : ℕ, 18001 ≤ n → n ≤ 18100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 45; exact W 44; exact W 45; exact W 84; exact W 35; exact W 36; exact W 51
  exact W 32; exact W 33; exact W 30; exact W 31; exact W 0; exact W 27; exact W 26; exact W 27
  exact W 30; exact W 29; exact W 30; exact W 39; exact W 40; exact W 99; exact W 36; exact W 35
  exact W 36; exact W 105; exact W 14; exact W 15; exact W 48; exact W 17; exact W 18; exact W 45
  exact W 44; exact W 63; exact W 54; exact W 23; exact W 24; exact W 51; exact W 50; exact W 81
  exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 8; exact W 9; exact W 6; exact W 5; exact W 6; exact W 75
  exact W 70; exact W 69; exact W 0; exact W 1; exact W 0; exact W 15; exact W 14; exact W 105
  exact W 24; exact W 23; exact W 54; exact W 9; exact W 8; exact W 27; exact W 162; exact W 25
  exact W 24; exact W 15; exact W 14; exact W 105; exact W 0; exact W 19; exact W 18; exact W 39
  exact W 38; exact W 39; exact W 6; exact W 35; exact W 36; exact W 45; exact W 10; exact W 39
  exact W 0; exact W 29; exact W 30; exact W 51; exact W 4; exact W 33; exact W 36; exact W 35
  exact W 0; exact W 21; exact W 22; exact W 111

open OMA in
theorem OMA.b181 : ∀ n : ℕ, 18101 ≤ n → n ≤ 18200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 42; exact W 25; exact W 114; exact W 15; exact W 16; exact W 63; exact W 126; exact W 11
  exact W 12; exact W 21; exact W 22; exact W 15; exact W 36; exact W 17; exact W 18; exact W 27
  exact W 74; exact W 105; exact W 0; exact W 1; exact W 0; exact W 135; exact W 4; exact W 3
  exact W 6; exact W 5; exact W 0; exact W 141; exact W 2; exact W 3; exact W 0; exact W 1
  exact W 0; exact W 15; exact W 8; exact W 75; exact W 6; exact W 5; exact W 42; exact W 9
  exact W 8; exact W 81; exact W 0; exact W 25; exact W 24; exact W 3; exact W 70; exact W 21
  exact W 0; exact W 19; exact W 18; exact W 105; exact W 64; exact W 27; exact W 36; exact W 13
  exact W 24; exact W 99; exact W 10; exact W 39; exact W 30; exact W 19; exact W 36; exact W 87
  exact W 16; exact W 33; exact W 24; exact W 49; exact W 0; exact W 21; exact W 28; exact W 39
  exact W 84; exact W 25; exact W 6; exact W 57; exact W 34; exact W 45; exact W 90; exact W 11
  exact W 0; exact W 51; exact W 34; exact W 15; exact W 66; exact W 5; exact W 66; exact W 45
  exact W 40; exact W 9; exact W 0; exact W 59; exact W 24; exact W 63; exact W 4; exact W 15
  exact W 54; exact W 55; exact W 0; exact W 51

open OMA in
theorem OMA.b182 : ∀ n : ℕ, 18201 ≤ n → n ≤ 18300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 10; exact W 21; exact W 54; exact W 13; exact W 6; exact W 63; exact W 16; exact W 9
  exact W 60; exact W 19; exact W 0; exact W 21; exact W 44; exact W 3; exact W 72; exact W 17
  exact W 0; exact W 69; exact W 38; exact W 3; exact W 30; exact W 11; exact W 0; exact W 33
  exact W 8; exact W 3; exact W 84; exact W 5; exact W 0; exact W 39; exact W 2; exact W 21
  exact W 0; exact W 17; exact W 18; exact W 93; exact W 14; exact W 15; exact W 48; exact W 11
  exact W 12; exact W 9; exact W 10; exact W 45; exact W 12; exact W 23; exact W 66; exact W 105
  exact W 20; exact W 39; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 33
  exact W 0; exact W 29; exact W 30; exact W 9; exact W 8; exact W 39; exact W 6; exact W 47
  exact W 36; exact W 75; exact W 34; exact W 39; exact W 0; exact W 17; exact W 18; exact W 15
  exact W 16; exact W 93; exact W 126; exact W 25; exact W 24; exact W 9; exact W 10; exact W 27
  exact W 30; exact W 25; exact W 30; exact W 27; exact W 16; exact W 153; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 22; exact W 75; exact W 36; exact W 7; exact W 6; exact W 45
  exact W 10; exact W 9; exact W 12; exact W 11

open OMA in
theorem OMA.b183 : ∀ n : ℕ, 18301 ≤ n → n ≤ 18400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 51; exact W 50; exact W 3; exact W 36; exact W 5; exact W 0; exact W 21
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 27; exact W 14; exact W 63
  exact W 84; exact W 11; exact W 108; exact W 9; exact W 8; exact W 105; exact W 90; exact W 17
  exact W 72; exact W 15; exact W 14; exact W 39; exact W 0; exact W 23; exact W 102; exact W 21
  exact W 20; exact W 33; exact W 6; exact W 35; exact W 30; exact W 105; exact W 28; exact W 27
  exact W 0; exact W 29; exact W 36; exact W 57; exact W 34; exact W 33; exact W 6; exact W 19
  exact W 48; exact W 21; exact W 50; exact W 45; exact W 0; exact W 13; exact W 42; exact W 15
  exact W 44; exact W 69; exact W 102; exact W 7; exact W 72; exact W 9; exact W 34; exact W 63
  exact W 36; exact W 13; exact W 0; exact W 135; exact W 2; exact W 57; exact W 0; exact W 61
  exact W 6; exact W 87; exact W 4; exact W 63; exact W 24; exact W 49; exact W 0; exact W 123
  exact W 52; exact W 15; exact W 30; exact W 13; exact W 72; exact W 15; exact W 46; exact W 9
  exact W 132; exact W 11; exact W 90; exact W 21; exact W 40; exact W 87; exact W 66; exact W 17
  exact W 0; exact W 45; exact W 2; exact W 33

open OMA in
theorem OMA.b184 : ∀ n : ℕ, 18401 ≤ n → n ≤ 18500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 31; exact W 24; exact W 117; exact W 8; exact W 27; exact W 6; exact W 95
  exact W 30; exact W 177; exact W 32; exact W 15; exact W 0; exact W 13; exact W 18; exact W 45
  exact W 16; exact W 21; exact W 168; exact W 7; exact W 120; exact W 21; exact W 10; exact W 27
  exact W 96; exact W 13; exact W 0; exact W 15; exact W 28; exact W 3; exact W 30; exact W 19
  exact W 0; exact W 105; exact W 8; exact W 3; exact W 24; exact W 5; exact W 0; exact W 99
  exact W 2; exact W 9; exact W 0; exact W 17; exact W 6; exact W 75; exact W 4; exact W 9
  exact W 138; exact W 7; exact W 0; exact W 9; exact W 40; exact W 3; exact W 84; exact W 5
  exact W 0; exact W 45; exact W 2; exact W 21; exact W 0; exact W 19; exact W 30; exact W 123
  exact W 38; exact W 15; exact W 54; exact W 25; exact W 12; exact W 69; exact W 10; exact W 21
  exact W 30; exact W 47; exact W 18; exact W 63; exact W 16; exact W 39; exact W 108; exact W 23
  exact W 0; exact W 21; exact W 40; exact W 33; exact W 132; exact W 35; exact W 6; exact W 231
  exact W 28; exact W 33; exact W 30; exact W 11; exact W 0; exact W 93; exact W 44; exact W 45
  exact W 96; exact W 5; exact W 18; exact W 39

open OMA in
theorem OMA.b185 : ∀ n : ℕ, 18501 ≤ n → n ≤ 18600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 21; exact W 0; exact W 133; exact W 12; exact W 165; exact W 14; exact W 15
  exact W 108; exact W 7; exact W 30; exact W 9; exact W 10; exact W 147; exact W 72; exact W 23
  exact W 0; exact W 75; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 63
  exact W 68; exact W 393; exact W 66; exact W 11; exact W 12; exact W 9; exact W 8; exact W 9
  exact W 180; exact W 53; exact W 18; exact W 135; exact W 16; exact W 15; exact W 0; exact W 1
  exact W 0; exact W 129; exact W 40; exact W 93; exact W 42; exact W 7; exact W 6; exact W 45
  exact W 68; exact W 33; exact W 150; exact W 31; exact W 0; exact W 33; exact W 32; exact W 105
  exact W 36; exact W 35; exact W 78; exact W 57; exact W 22; exact W 21; exact W 24; exact W 23
  exact W 72; exact W 27; exact W 26; exact W 15; exact W 48; exact W 17; exact W 90; exact W 129
  exact W 20; exact W 117; exact W 174; exact W 95; exact W 60; exact W 39; exact W 38; exact W 57
  exact W 120; exact W 79; exact W 0; exact W 213; exact W 2; exact W 93; exact W 0; exact W 5
  exact W 48; exact W 3; exact W 70; exact W 69; exact W 0; exact W 77; exact W 42; exact W 75
  exact W 74; exact W 81; exact W 198; exact W 17

open OMA in
theorem OMA.b186 : ∀ n : ℕ, 18601 ≤ n → n ≤ 18700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 60; exact W 15; exact W 110; exact W 87; exact W 12; exact W 65; exact W 54; exact W 105
  exact W 70; exact W 27; exact W 90; exact W 25; exact W 174; exact W 285; exact W 22; exact W 63
  exact W 0; exact W 95; exact W 138; exact W 81; exact W 80; exact W 39; exact W 120; exact W 37
  exact W 132; exact W 87; exact W 10; exact W 231; exact W 42; exact W 89; exact W 48; exact W 39
  exact W 46; exact W 153; exact W 96; exact W 43; exact W 0; exact W 135; exact W 22; exact W 117
  exact W 102; exact W 49; exact W 150; exact W 27; exact W 104; exact W 213; exact W 54; exact W 31
  exact W 12; exact W 63; exact W 68; exact W 135; exact W 60; exact W 17; exact W 102; exact W 63
  exact W 74; exact W 21; exact W 42; exact W 137; exact W 0; exact W 69; exact W 80; exact W 27
  exact W 48; exact W 5; exact W 126; exact W 51; exact W 32; exact W 9; exact W 0; exact W 85
  exact W 120; exact W 57; exact W 4; exact W 15; exact W 234; exact W 41; exact W 0; exact W 63
  exact W 10; exact W 231; exact W 66; exact W 47; exact W 6; exact W 15; exact W 26; exact W 105
  exact W 150; exact W 11; exact W 0; exact W 21; exact W 56; exact W 315; exact W 24; exact W 5
  exact W 60; exact W 105; exact W 20; exact W 159

open OMA in
theorem OMA.b187 : ∀ n : ℕ, 18701 ≤ n → n ≤ 18800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 11; exact W 210; exact W 165; exact W 14; exact W 153; exact W 6; exact W 191
  exact W 48; exact W 9; exact W 20; exact W 75; exact W 0; exact W 35; exact W 78; exact W 3
  exact W 26; exact W 39; exact W 0; exact W 29; exact W 138; exact W 9; exact W 136; exact W 33
  exact W 6; exact W 47; exact W 66; exact W 15; exact W 28; exact W 189; exact W 0; exact W 41
  exact W 54; exact W 15; exact W 22; exact W 57; exact W 6; exact W 19; exact W 48; exact W 9
  exact W 62; exact W 51; exact W 0; exact W 13; exact W 228; exact W 3; exact W 46; exact W 111
  exact W 0; exact W 7; exact W 168; exact W 21; exact W 4; exact W 297; exact W 42; exact W 37
  exact W 0; exact W 15; exact W 28; exact W 99; exact W 12; exact W 31; exact W 210; exact W 33
  exact W 8; exact W 213; exact W 36; exact W 19; exact W 90; exact W 27; exact W 22; exact W 15
  exact W 0; exact W 95; exact W 18; exact W 27; exact W 20; exact W 141; exact W 60; exact W 7
  exact W 198; exact W 165; exact W 10; exact W 267; exact W 12; exact W 73; exact W 0; exact W 15
  exact W 70; exact W 3; exact W 48; exact W 5; exact W 0; exact W 45; exact W 2; exact W 117
  exact W 0; exact W 5; exact W 120; exact W 3

open OMA in
theorem OMA.b188 : ∀ n : ℕ, 18801 ≤ n → n ≤ 18900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 58; exact W 111; exact W 0; exact W 55; exact W 114; exact W 33; exact W 106; exact W 51
  exact W 60; exact W 109; exact W 258; exact W 99; exact W 26; exact W 273; exact W 84; exact W 23
  exact W 156; exact W 21; exact W 100; exact W 159; exact W 18; exact W 91; exact W 36; exact W 75
  exact W 94; exact W 33; exact W 84; exact W 31; exact W 150; exact W 81; exact W 28; exact W 141
  exact W 36; exact W 77; exact W 78; exact W 33; exact W 80; exact W 81; exact W 0; exact W 139
  exact W 300; exact W 69; exact W 56; exact W 165; exact W 72; exact W 53; exact W 294; exact W 51
  exact W 10; exact W 63; exact W 48; exact W 59; exact W 60; exact W 15; exact W 58; exact W 63
  exact W 54; exact W 55; exact W 0; exact W 57; exact W 58; exact W 225; exact W 150; exact W 5
  exact W 108; exact W 93; exact W 80; exact W 111; exact W 0; exact W 77; exact W 180; exact W 75
  exact W 86; exact W 195; exact W 36; exact W 37; exact W 336; exact W 39; exact W 20; exact W 93
  exact W 78; exact W 169; exact W 90; exact W 15; exact W 26; exact W 27; exact W 114; exact W 29
  exact W 30; exact W 21; exact W 22; exact W 339; exact W 24; exact W 25; exact W 312; exact W 177
  exact W 104; exact W 111; exact W 0; exact W 113

open OMA in
theorem OMA.b189 : ∀ n : ℕ, 18901 ≤ n → n ≤ 19000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 108; exact W 99; exact W 44; exact W 147; exact W 6; exact W 7; exact W 324; exact W 9
  exact W 10; exact W 231; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 3
  exact W 0; exact W 1; exact W 0; exact W 81; exact W 52; exact W 129; exact W 24; exact W 55
  exact W 288; exact W 87; exact W 124; exact W 141; exact W 18; exact W 17; exact W 138; exact W 15
  exact W 14; exact W 75; exact W 24; exact W 23; exact W 144; exact W 21; exact W 20; exact W 147
  exact W 72; exact W 31; exact W 30; exact W 195; exact W 28; exact W 27; exact W 0; exact W 31
  exact W 30; exact W 51; exact W 232; exact W 261; exact W 6; exact W 55; exact W 96; exact W 45
  exact W 44; exact W 279; exact W 0; exact W 13; exact W 48; exact W 51; exact W 16; exact W 45
  exact W 48; exact W 7; exact W 174; exact W 69; exact W 10; exact W 111; exact W 60; exact W 59
  exact W 0; exact W 27; exact W 56; exact W 3; exact W 60; exact W 31; exact W 0; exact W 21
  exact W 70; exact W 69; exact W 180; exact W 25; exact W 66; exact W 27; exact W 14; exact W 195
  exact W 42; exact W 11; exact W 18; exact W 45; exact W 20; exact W 15; exact W 36; exact W 17
  exact W 84; exact W 39; exact W 52; exact W 81

open OMA in
theorem OMA.b190 : ∀ n : ℕ, 19001 ≤ n → n ≤ 19100 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 29; exact W 84; exact W 135; exact W 4; exact W 213; exact W 6; exact W 29
  exact W 0; exact W 63; exact W 2; exact W 39; exact W 0; exact W 55; exact W 36; exact W 15
  exact W 70; exact W 231; exact W 18; exact W 11; exact W 48; exact W 9; exact W 14; exact W 45
  exact W 12; exact W 25; exact W 54; exact W 111; exact W 50; exact W 21; exact W 0; exact W 19
  exact W 54; exact W 3; exact W 34; exact W 177; exact W 0; exact W 119; exact W 30; exact W 39
  exact W 10; exact W 381; exact W 30; exact W 7; exact W 36; exact W 33; exact W 34; exact W 39
  exact W 90; exact W 19; exact W 0; exact W 21; exact W 16; exact W 195; exact W 18; exact W 25
  exact W 84; exact W 21; exact W 22; exact W 9; exact W 60; exact W 11; exact W 144; exact W 117
  exact W 14; exact W 15; exact W 54; exact W 89; exact W 0; exact W 69; exact W 2; exact W 159
  exact W 0; exact W 5; exact W 6; exact W 3; exact W 4; exact W 9; exact W 0; exact W 1
  exact W 0; exact W 81; exact W 4; exact W 3; exact W 54; exact W 35; exact W 0; exact W 51
  exact W 52; exact W 117; exact W 90; exact W 91; exact W 114; exact W 63; exact W 26; exact W 45
  exact W 24; exact W 85; exact W 120; exact W 21

open OMA in
theorem OMA.b191 : ∀ n : ℕ, 19101 ≤ n → n ≤ 19200 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 129; exact W 156; exact W 17; exact W 36; exact W 33; exact W 34; exact W 99
  exact W 30; exact W 29; exact W 30; exact W 99; exact W 26; exact W 27; exact W 42; exact W 47
  exact W 66; exact W 39; exact W 38; exact W 111; exact W 0; exact W 35; exact W 114; exact W 87
  exact W 38; exact W 57; exact W 54; exact W 55; exact W 78; exact W 9; exact W 10; exact W 51
  exact W 186; exact W 47; exact W 48; exact W 123; exact W 100; exact W 69; exact W 0; exact W 1
  exact W 0; exact W 21; exact W 64; exact W 63; exact W 66; exact W 65; exact W 60; exact W 9
  exact W 8; exact W 63; exact W 12; exact W 11; exact W 66; exact W 237; exact W 76; exact W 75
  exact W 0; exact W 79; exact W 72; exact W 3; exact W 20; exact W 21; exact W 0; exact W 43
  exact W 84; exact W 45; exact W 46; exact W 81; exact W 12; exact W 13; exact W 102; exact W 9
  exact W 10; exact W 33; exact W 36; exact W 35; exact W 36; exact W 141; exact W 40; exact W 39
  exact W 0; exact W 1; exact W 0; exact W 27; exact W 22; exact W 45; exact W 24; exact W 25
  exact W 48; exact W 69; exact W 28; exact W 141; exact W 180; exact W 13; exact W 12; exact W 15
  exact W 14; exact W 15; exact W 60; exact W 19

open OMA in
theorem OMA.b192 : ∀ n : ℕ, 19201 ≤ n → n ≤ 19300 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 18; exact W 171; exact W 46; exact W 63; exact W 84; exact W 25; exact W 0; exact W 51
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 75; exact W 4; exact W 3
  exact W 186; exact W 55; exact W 0; exact W 39; exact W 10; exact W 9; exact W 66; exact W 13
  exact W 6; exact W 63; exact W 46; exact W 9; exact W 72; exact W 19; exact W 0; exact W 69
  exact W 26; exact W 3; exact W 24; exact W 23; exact W 0; exact W 81; exact W 20; exact W 9
  exact W 60; exact W 31; exact W 6; exact W 213; exact W 14; exact W 27; exact W 126; exact W 11
  exact W 0; exact W 39; exact W 38; exact W 15; exact W 174; exact W 5; exact W 18; exact W 45
  exact W 44; exact W 9; exact W 0; exact W 29; exact W 12; exact W 141; exact W 4; exact W 45
  exact W 54; exact W 7; exact W 0; exact W 105; exact W 20; exact W 3; exact W 108; exact W 61
  exact W 0; exact W 15; exact W 26; exact W 57; exact W 96; exact W 11; exact W 30; exact W 21
  exact W 8; exact W 51; exact W 120; exact W 17; exact W 48; exact W 105; exact W 14; exact W 21
  exact W 0; exact W 83; exact W 18; exact W 81; exact W 26; exact W 87; exact W 6; exact W 23
  exact W 84; exact W 135; exact W 10; exact W 33

open OMA in
theorem OMA.b193 : ∀ n : ℕ, 19301 ≤ n → n ≤ 19400 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 71; exact W 30; exact W 15; exact W 4; exact W 75; exact W 96; exact W 71
  exact W 0; exact W 9; exact W 22; exact W 75; exact W 150; exact W 5; exact W 66; exact W 57
  exact W 16; exact W 69; exact W 0; exact W 53; exact W 12; exact W 111; exact W 50; exact W 57
  exact W 66; exact W 7; exact W 54; exact W 249; exact W 62; exact W 57; exact W 42; exact W 59
  exact W 0; exact W 45; exact W 46; exact W 87; exact W 36; exact W 49; exact W 90; exact W 39
  exact W 32; exact W 75; exact W 84; exact W 35; exact W 36; exact W 27; exact W 74; exact W 39
  exact W 30; exact W 31; exact W 78; exact W 51; exact W 20; exact W 87; exact W 36; exact W 23
  exact W 24; exact W 69; exact W 58; exact W 27; exact W 42; exact W 29; exact W 54; exact W 63
  exact W 56; exact W 57; exact W 66; exact W 35; exact W 60; exact W 51; exact W 52; exact W 99
  exact W 0; exact W 55; exact W 42; exact W 3; exact W 4; exact W 45; exact W 0; exact W 1
  exact W 0; exact W 9; exact W 4; exact W 3; exact W 6; exact W 5; exact W 0; exact W 15
  exact W 2; exact W 57; exact W 0; exact W 11; exact W 84; exact W 75; exact W 8; exact W 87
  exact W 6; exact W 19; exact W 18; exact W 21

open OMA in
theorem OMA.b194 : ∀ n : ℕ, 19401 ≤ n → n ≤ 19500 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 20; exact W 15; exact W 0; exact W 13; exact W 18; exact W 15; exact W 16; exact W 21
  exact W 18; exact W 7; exact W 30; exact W 9; exact W 10; exact W 27; exact W 12; exact W 13
  exact W 0; exact W 15; exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3
  exact W 2; exact W 3; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 9
  exact W 0; exact W 7; exact W 6; exact W 33; exact W 4; exact W 9; exact W 18; exact W 7
  exact W 0; exact W 15; exact W 14; exact W 3; exact W 12; exact W 17; exact W 0; exact W 15
  exact W 8; exact W 21; exact W 18; exact W 5; exact W 24; exact W 243; exact W 8; exact W 15
  exact W 0; exact W 11; exact W 12; exact W 3; exact W 28; exact W 15; exact W 0; exact W 7
  exact W 18; exact W 3; exact W 4; exact W 21; exact W 0; exact W 1; exact W 0; exact W 69
  exact W 4; exact W 3; exact W 84; exact W 7; exact W 0; exact W 75; exact W 10; exact W 3
  exact W 60; exact W 19; exact W 0; exact W 57; exact W 16; exact W 3; exact W 54; exact W 19
  exact W 0; exact W 63; exact W 50; exact W 9; exact W 60; exact W 37; exact W 6; exact W 63
  exact W 34; exact W 9; exact W 42; exact W 31

open OMA in
theorem OMA.b195 : ∀ n : ℕ, 19501 ≤ n → n ≤ 19600 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 39; exact W 40; exact W 3; exact W 36; exact W 35; exact W 0; exact W 45
  exact W 32; exact W 21; exact W 42; exact W 29; exact W 30; exact W 45; exact W 26; exact W 15
  exact W 54; exact W 35; exact W 12; exact W 51; exact W 20; exact W 21; exact W 54; exact W 17
  exact W 18; exact W 57; exact W 26; exact W 81; exact W 210; exact W 23; exact W 0; exact W 129
  exact W 26; exact W 63; exact W 162; exact W 5; exact W 6; exact W 159; exact W 32; exact W 57
  exact W 0; exact W 1; exact W 0; exact W 117; exact W 14; exact W 57; exact W 6; exact W 5
  exact W 48; exact W 9; exact W 8; exact W 45; exact W 0; exact W 23; exact W 48; exact W 3
  exact W 14; exact W 51; exact W 0; exact W 17; exact W 120; exact W 9; exact W 20; exact W 33
  exact W 6; exact W 95; exact W 36; exact W 9; exact W 28; exact W 27; exact W 0; exact W 31
  exact W 30; exact W 3; exact W 22; exact W 33; exact W 0; exact W 19; exact W 102; exact W 3
  exact W 22; exact W 99; exact W 0; exact W 13; exact W 96; exact W 123; exact W 10; exact W 99
  exact W 120; exact W 7; exact W 90; exact W 135; exact W 10; exact W 87; exact W 132; exact W 13
  exact W 0; exact W 129; exact W 98; exact W 3

open OMA in
theorem OMA.b196 : ∀ n : ℕ, 19601 ≤ n → n ≤ 19700 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 60; exact W 59; exact W 0; exact W 135; exact W 104; exact W 3; exact W 54; exact W 101
  exact W 0; exact W 51; exact W 70; exact W 69; exact W 150; exact W 73; exact W 72; exact W 45
  exact W 64; exact W 135; exact W 42; exact W 61; exact W 78; exact W 39; exact W 64; exact W 93
  exact W 72; exact W 55; exact W 126; exact W 69; exact W 32; exact W 87; exact W 78; exact W 29
  exact W 126; exact W 63; exact W 26; exact W 165; exact W 60; exact W 61; exact W 42; exact W 57
  exact W 58; exact W 39; exact W 66; exact W 73; exact W 36; exact W 63; exact W 50; exact W 39
  exact W 78; exact W 47; exact W 48; exact W 75; exact W 44; exact W 45; exact W 72; exact W 53
  exact W 60; exact W 81; exact W 50; exact W 57; exact W 0; exact W 65; exact W 54; exact W 87
  exact W 62; exact W 135; exact W 84; exact W 59; exact W 192; exact W 93; exact W 10; exact W 129
  exact W 90; exact W 13; exact W 78; exact W 117; exact W 74; exact W 75; exact W 18; exact W 19
  exact W 0; exact W 111; exact W 80; exact W 3; exact W 24; exact W 77; exact W 0; exact W 105
  exact W 8; exact W 9; exact W 150; exact W 5; exact W 6; exact W 33; exact W 14; exact W 165
  exact W 0; exact W 1; exact W 0; exact W 39

open OMA in
theorem OMA.b197 : ∀ n : ℕ, 19701 ≤ n → n ≤ 19800 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 92; exact W 15; exact W 6; exact W 5; exact W 96; exact W 45; exact W 10; exact W 9
  exact W 0; exact W 29; exact W 102; exact W 15; exact W 4; exact W 105; exact W 138; exact W 35
  exact W 0; exact W 9; exact W 20; exact W 33; exact W 168; exact W 5; exact W 36; exact W 15
  exact W 26; exact W 27; exact W 0; exact W 11; exact W 30; exact W 21; exact W 22; exact W 45
  exact W 6; exact W 17; exact W 18; exact W 27; exact W 40; exact W 21; exact W 0; exact W 13
  exact W 60; exact W 171; exact W 16; exact W 57; exact W 6; exact W 7; exact W 30; exact W 165
  exact W 10; exact W 51; exact W 0; exact W 1; exact W 0; exact W 183; exact W 4; exact W 3
  exact W 6; exact W 5; exact W 0; exact W 33; exact W 2; exact W 81; exact W 0; exact W 13
  exact W 12; exact W 27; exact W 86; exact W 9; exact W 72; exact W 7; exact W 72; exact W 21
  exact W 20; exact W 87; exact W 66; exact W 17; exact W 0; exact W 15; exact W 40; exact W 21
  exact W 72; exact W 19; exact W 30; exact W 57; exact W 8; exact W 27; exact W 126; exact W 25
  exact W 12; exact W 51; exact W 28; exact W 75; exact W 0; exact W 67; exact W 18; exact W 45
  exact W 4; exact W 21; exact W 90; exact W 41

open OMA in
theorem OMA.b198 : ∀ n : ℕ, 19801 ≤ n → n ≤ 19900 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 0; exact W 39; exact W 10; exact W 87; exact W 108; exact W 13; exact W 6; exact W 45
  exact W 32; exact W 9; exact W 102; exact W 49; exact W 0; exact W 75; exact W 38; exact W 3
  exact W 24; exact W 25; exact W 0; exact W 69; exact W 20; exact W 21; exact W 30; exact W 65
  exact W 66; exact W 63; exact W 14; exact W 15; exact W 90; exact W 11; exact W 12; exact W 81
  exact W 20; exact W 33; exact W 84; exact W 17; exact W 24; exact W 75; exact W 80; exact W 21
  exact W 0; exact W 1; exact W 0; exact W 93; exact W 44; exact W 45; exact W 6; exact W 5
  exact W 162; exact W 87; exact W 10; exact W 9; exact W 0; exact W 13; exact W 12; exact W 63
  exact W 4; exact W 105; exact W 120; exact W 7; exact W 0; exact W 99; exact W 50; exact W 3
  exact W 24; exact W 23; exact W 0; exact W 105; exact W 50; exact W 57; exact W 18; exact W 19
  exact W 54; exact W 123; exact W 14; exact W 15; exact W 36; exact W 11; exact W 12; exact W 39
  exact W 38; exact W 81; exact W 30; exact W 43; exact W 42; exact W 33; exact W 26; exact W 75
  exact W 0; exact W 1; exact W 0; exact W 99; exact W 26; exact W 33; exact W 42; exact W 53
  exact W 30; exact W 321; exact W 38; exact W 123

open OMA in
theorem OMA.b199 : ∀ n : ℕ, 19901 ≤ n → n ≤ 20000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  interval_cases n
  exact W 12; exact W 11; exact W 60; exact W 15; exact W 14; exact W 87; exact W 54; exact W 19
  exact W 18; exact W 69; exact W 50; exact W 51; exact W 0; exact W 23; exact W 48; exact W 3
  exact W 56; exact W 75; exact W 0; exact W 7; exact W 102; exact W 69; exact W 4; exact W 105
  exact W 12; exact W 35; exact W 0; exact W 9; exact W 62; exact W 63; exact W 18; exact W 5
  exact W 90; exact W 15; exact W 44; exact W 75; exact W 0; exact W 11; exact W 72; exact W 21
  exact W 22; exact W 51; exact W 6; exact W 17; exact W 18; exact W 27; exact W 104; exact W 81
  exact W 0; exact W 13; exact W 60; exact W 39; exact W 26; exact W 93; exact W 6; exact W 7
  exact W 66; exact W 21; exact W 32; exact W 33; exact W 0; exact W 1; exact W 0; exact W 15
  exact W 28; exact W 105; exact W 6; exact W 5; exact W 42; exact W 9; exact W 8; exact W 129
  exact W 0; exact W 37; exact W 48; exact W 3; exact W 14; exact W 15; exact W 0; exact W 17
  exact W 90; exact W 9; exact W 10; exact W 117; exact W 6; exact W 7; exact W 24; exact W 9
  exact W 40; exact W 99; exact W 0; exact W 1; exact W 0; exact W 3; exact W 2; exact W 33
  exact W 0; exact W 25; exact W 72; exact W 21

theorem OMA.s0 : ∀ n : ℕ, 2 ≤ n → n ≤ 2000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g0 : n ≤ 100
  · exact OMA.b0 n (by omega) g0
  by_cases g1 : n ≤ 200
  · exact OMA.b1 n (by omega) g1
  by_cases g2 : n ≤ 300
  · exact OMA.b2 n (by omega) g2
  by_cases g3 : n ≤ 400
  · exact OMA.b3 n (by omega) g3
  by_cases g4 : n ≤ 500
  · exact OMA.b4 n (by omega) g4
  by_cases g5 : n ≤ 600
  · exact OMA.b5 n (by omega) g5
  by_cases g6 : n ≤ 700
  · exact OMA.b6 n (by omega) g6
  by_cases g7 : n ≤ 800
  · exact OMA.b7 n (by omega) g7
  by_cases g8 : n ≤ 900
  · exact OMA.b8 n (by omega) g8
  by_cases g9 : n ≤ 1000
  · exact OMA.b9 n (by omega) g9
  by_cases g10 : n ≤ 1100
  · exact OMA.b10 n (by omega) g10
  by_cases g11 : n ≤ 1200
  · exact OMA.b11 n (by omega) g11
  by_cases g12 : n ≤ 1300
  · exact OMA.b12 n (by omega) g12
  by_cases g13 : n ≤ 1400
  · exact OMA.b13 n (by omega) g13
  by_cases g14 : n ≤ 1500
  · exact OMA.b14 n (by omega) g14
  by_cases g15 : n ≤ 1600
  · exact OMA.b15 n (by omega) g15
  by_cases g16 : n ≤ 1700
  · exact OMA.b16 n (by omega) g16
  by_cases g17 : n ≤ 1800
  · exact OMA.b17 n (by omega) g17
  by_cases g18 : n ≤ 1900
  · exact OMA.b18 n (by omega) g18
  exact OMA.b19 n (by omega) h2

theorem OMA.s1 : ∀ n : ℕ, 2001 ≤ n → n ≤ 4000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g20 : n ≤ 2100
  · exact OMA.b20 n (by omega) g20
  by_cases g21 : n ≤ 2200
  · exact OMA.b21 n (by omega) g21
  by_cases g22 : n ≤ 2300
  · exact OMA.b22 n (by omega) g22
  by_cases g23 : n ≤ 2400
  · exact OMA.b23 n (by omega) g23
  by_cases g24 : n ≤ 2500
  · exact OMA.b24 n (by omega) g24
  by_cases g25 : n ≤ 2600
  · exact OMA.b25 n (by omega) g25
  by_cases g26 : n ≤ 2700
  · exact OMA.b26 n (by omega) g26
  by_cases g27 : n ≤ 2800
  · exact OMA.b27 n (by omega) g27
  by_cases g28 : n ≤ 2900
  · exact OMA.b28 n (by omega) g28
  by_cases g29 : n ≤ 3000
  · exact OMA.b29 n (by omega) g29
  by_cases g30 : n ≤ 3100
  · exact OMA.b30 n (by omega) g30
  by_cases g31 : n ≤ 3200
  · exact OMA.b31 n (by omega) g31
  by_cases g32 : n ≤ 3300
  · exact OMA.b32 n (by omega) g32
  by_cases g33 : n ≤ 3400
  · exact OMA.b33 n (by omega) g33
  by_cases g34 : n ≤ 3500
  · exact OMA.b34 n (by omega) g34
  by_cases g35 : n ≤ 3600
  · exact OMA.b35 n (by omega) g35
  by_cases g36 : n ≤ 3700
  · exact OMA.b36 n (by omega) g36
  by_cases g37 : n ≤ 3800
  · exact OMA.b37 n (by omega) g37
  by_cases g38 : n ≤ 3900
  · exact OMA.b38 n (by omega) g38
  exact OMA.b39 n (by omega) h2

theorem OMA.s2 : ∀ n : ℕ, 4001 ≤ n → n ≤ 6000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g40 : n ≤ 4100
  · exact OMA.b40 n (by omega) g40
  by_cases g41 : n ≤ 4200
  · exact OMA.b41 n (by omega) g41
  by_cases g42 : n ≤ 4300
  · exact OMA.b42 n (by omega) g42
  by_cases g43 : n ≤ 4400
  · exact OMA.b43 n (by omega) g43
  by_cases g44 : n ≤ 4500
  · exact OMA.b44 n (by omega) g44
  by_cases g45 : n ≤ 4600
  · exact OMA.b45 n (by omega) g45
  by_cases g46 : n ≤ 4700
  · exact OMA.b46 n (by omega) g46
  by_cases g47 : n ≤ 4800
  · exact OMA.b47 n (by omega) g47
  by_cases g48 : n ≤ 4900
  · exact OMA.b48 n (by omega) g48
  by_cases g49 : n ≤ 5000
  · exact OMA.b49 n (by omega) g49
  by_cases g50 : n ≤ 5100
  · exact OMA.b50 n (by omega) g50
  by_cases g51 : n ≤ 5200
  · exact OMA.b51 n (by omega) g51
  by_cases g52 : n ≤ 5300
  · exact OMA.b52 n (by omega) g52
  by_cases g53 : n ≤ 5400
  · exact OMA.b53 n (by omega) g53
  by_cases g54 : n ≤ 5500
  · exact OMA.b54 n (by omega) g54
  by_cases g55 : n ≤ 5600
  · exact OMA.b55 n (by omega) g55
  by_cases g56 : n ≤ 5700
  · exact OMA.b56 n (by omega) g56
  by_cases g57 : n ≤ 5800
  · exact OMA.b57 n (by omega) g57
  by_cases g58 : n ≤ 5900
  · exact OMA.b58 n (by omega) g58
  exact OMA.b59 n (by omega) h2

theorem OMA.s3 : ∀ n : ℕ, 6001 ≤ n → n ≤ 8000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g60 : n ≤ 6100
  · exact OMA.b60 n (by omega) g60
  by_cases g61 : n ≤ 6200
  · exact OMA.b61 n (by omega) g61
  by_cases g62 : n ≤ 6300
  · exact OMA.b62 n (by omega) g62
  by_cases g63 : n ≤ 6400
  · exact OMA.b63 n (by omega) g63
  by_cases g64 : n ≤ 6500
  · exact OMA.b64 n (by omega) g64
  by_cases g65 : n ≤ 6600
  · exact OMA.b65 n (by omega) g65
  by_cases g66 : n ≤ 6700
  · exact OMA.b66 n (by omega) g66
  by_cases g67 : n ≤ 6800
  · exact OMA.b67 n (by omega) g67
  by_cases g68 : n ≤ 6900
  · exact OMA.b68 n (by omega) g68
  by_cases g69 : n ≤ 7000
  · exact OMA.b69 n (by omega) g69
  by_cases g70 : n ≤ 7100
  · exact OMA.b70 n (by omega) g70
  by_cases g71 : n ≤ 7200
  · exact OMA.b71 n (by omega) g71
  by_cases g72 : n ≤ 7300
  · exact OMA.b72 n (by omega) g72
  by_cases g73 : n ≤ 7400
  · exact OMA.b73 n (by omega) g73
  by_cases g74 : n ≤ 7500
  · exact OMA.b74 n (by omega) g74
  by_cases g75 : n ≤ 7600
  · exact OMA.b75 n (by omega) g75
  by_cases g76 : n ≤ 7700
  · exact OMA.b76 n (by omega) g76
  by_cases g77 : n ≤ 7800
  · exact OMA.b77 n (by omega) g77
  by_cases g78 : n ≤ 7900
  · exact OMA.b78 n (by omega) g78
  exact OMA.b79 n (by omega) h2

theorem OMA.s4 : ∀ n : ℕ, 8001 ≤ n → n ≤ 10000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g80 : n ≤ 8100
  · exact OMA.b80 n (by omega) g80
  by_cases g81 : n ≤ 8200
  · exact OMA.b81 n (by omega) g81
  by_cases g82 : n ≤ 8300
  · exact OMA.b82 n (by omega) g82
  by_cases g83 : n ≤ 8400
  · exact OMA.b83 n (by omega) g83
  by_cases g84 : n ≤ 8500
  · exact OMA.b84 n (by omega) g84
  by_cases g85 : n ≤ 8600
  · exact OMA.b85 n (by omega) g85
  by_cases g86 : n ≤ 8700
  · exact OMA.b86 n (by omega) g86
  by_cases g87 : n ≤ 8800
  · exact OMA.b87 n (by omega) g87
  by_cases g88 : n ≤ 8900
  · exact OMA.b88 n (by omega) g88
  by_cases g89 : n ≤ 9000
  · exact OMA.b89 n (by omega) g89
  by_cases g90 : n ≤ 9100
  · exact OMA.b90 n (by omega) g90
  by_cases g91 : n ≤ 9200
  · exact OMA.b91 n (by omega) g91
  by_cases g92 : n ≤ 9300
  · exact OMA.b92 n (by omega) g92
  by_cases g93 : n ≤ 9400
  · exact OMA.b93 n (by omega) g93
  by_cases g94 : n ≤ 9500
  · exact OMA.b94 n (by omega) g94
  by_cases g95 : n ≤ 9600
  · exact OMA.b95 n (by omega) g95
  by_cases g96 : n ≤ 9700
  · exact OMA.b96 n (by omega) g96
  by_cases g97 : n ≤ 9800
  · exact OMA.b97 n (by omega) g97
  by_cases g98 : n ≤ 9900
  · exact OMA.b98 n (by omega) g98
  exact OMA.b99 n (by omega) h2

theorem OMA.s5 : ∀ n : ℕ, 10001 ≤ n → n ≤ 12000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g100 : n ≤ 10100
  · exact OMA.b100 n (by omega) g100
  by_cases g101 : n ≤ 10200
  · exact OMA.b101 n (by omega) g101
  by_cases g102 : n ≤ 10300
  · exact OMA.b102 n (by omega) g102
  by_cases g103 : n ≤ 10400
  · exact OMA.b103 n (by omega) g103
  by_cases g104 : n ≤ 10500
  · exact OMA.b104 n (by omega) g104
  by_cases g105 : n ≤ 10600
  · exact OMA.b105 n (by omega) g105
  by_cases g106 : n ≤ 10700
  · exact OMA.b106 n (by omega) g106
  by_cases g107 : n ≤ 10800
  · exact OMA.b107 n (by omega) g107
  by_cases g108 : n ≤ 10900
  · exact OMA.b108 n (by omega) g108
  by_cases g109 : n ≤ 11000
  · exact OMA.b109 n (by omega) g109
  by_cases g110 : n ≤ 11100
  · exact OMA.b110 n (by omega) g110
  by_cases g111 : n ≤ 11200
  · exact OMA.b111 n (by omega) g111
  by_cases g112 : n ≤ 11300
  · exact OMA.b112 n (by omega) g112
  by_cases g113 : n ≤ 11400
  · exact OMA.b113 n (by omega) g113
  by_cases g114 : n ≤ 11500
  · exact OMA.b114 n (by omega) g114
  by_cases g115 : n ≤ 11600
  · exact OMA.b115 n (by omega) g115
  by_cases g116 : n ≤ 11700
  · exact OMA.b116 n (by omega) g116
  by_cases g117 : n ≤ 11800
  · exact OMA.b117 n (by omega) g117
  by_cases g118 : n ≤ 11900
  · exact OMA.b118 n (by omega) g118
  exact OMA.b119 n (by omega) h2

theorem OMA.s6 : ∀ n : ℕ, 12001 ≤ n → n ≤ 14000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g120 : n ≤ 12100
  · exact OMA.b120 n (by omega) g120
  by_cases g121 : n ≤ 12200
  · exact OMA.b121 n (by omega) g121
  by_cases g122 : n ≤ 12300
  · exact OMA.b122 n (by omega) g122
  by_cases g123 : n ≤ 12400
  · exact OMA.b123 n (by omega) g123
  by_cases g124 : n ≤ 12500
  · exact OMA.b124 n (by omega) g124
  by_cases g125 : n ≤ 12600
  · exact OMA.b125 n (by omega) g125
  by_cases g126 : n ≤ 12700
  · exact OMA.b126 n (by omega) g126
  by_cases g127 : n ≤ 12800
  · exact OMA.b127 n (by omega) g127
  by_cases g128 : n ≤ 12900
  · exact OMA.b128 n (by omega) g128
  by_cases g129 : n ≤ 13000
  · exact OMA.b129 n (by omega) g129
  by_cases g130 : n ≤ 13100
  · exact OMA.b130 n (by omega) g130
  by_cases g131 : n ≤ 13200
  · exact OMA.b131 n (by omega) g131
  by_cases g132 : n ≤ 13300
  · exact OMA.b132 n (by omega) g132
  by_cases g133 : n ≤ 13400
  · exact OMA.b133 n (by omega) g133
  by_cases g134 : n ≤ 13500
  · exact OMA.b134 n (by omega) g134
  by_cases g135 : n ≤ 13600
  · exact OMA.b135 n (by omega) g135
  by_cases g136 : n ≤ 13700
  · exact OMA.b136 n (by omega) g136
  by_cases g137 : n ≤ 13800
  · exact OMA.b137 n (by omega) g137
  by_cases g138 : n ≤ 13900
  · exact OMA.b138 n (by omega) g138
  exact OMA.b139 n (by omega) h2

theorem OMA.s7 : ∀ n : ℕ, 14001 ≤ n → n ≤ 16000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g140 : n ≤ 14100
  · exact OMA.b140 n (by omega) g140
  by_cases g141 : n ≤ 14200
  · exact OMA.b141 n (by omega) g141
  by_cases g142 : n ≤ 14300
  · exact OMA.b142 n (by omega) g142
  by_cases g143 : n ≤ 14400
  · exact OMA.b143 n (by omega) g143
  by_cases g144 : n ≤ 14500
  · exact OMA.b144 n (by omega) g144
  by_cases g145 : n ≤ 14600
  · exact OMA.b145 n (by omega) g145
  by_cases g146 : n ≤ 14700
  · exact OMA.b146 n (by omega) g146
  by_cases g147 : n ≤ 14800
  · exact OMA.b147 n (by omega) g147
  by_cases g148 : n ≤ 14900
  · exact OMA.b148 n (by omega) g148
  by_cases g149 : n ≤ 15000
  · exact OMA.b149 n (by omega) g149
  by_cases g150 : n ≤ 15100
  · exact OMA.b150 n (by omega) g150
  by_cases g151 : n ≤ 15200
  · exact OMA.b151 n (by omega) g151
  by_cases g152 : n ≤ 15300
  · exact OMA.b152 n (by omega) g152
  by_cases g153 : n ≤ 15400
  · exact OMA.b153 n (by omega) g153
  by_cases g154 : n ≤ 15500
  · exact OMA.b154 n (by omega) g154
  by_cases g155 : n ≤ 15600
  · exact OMA.b155 n (by omega) g155
  by_cases g156 : n ≤ 15700
  · exact OMA.b156 n (by omega) g156
  by_cases g157 : n ≤ 15800
  · exact OMA.b157 n (by omega) g157
  by_cases g158 : n ≤ 15900
  · exact OMA.b158 n (by omega) g158
  exact OMA.b159 n (by omega) h2

theorem OMA.s8 : ∀ n : ℕ, 16001 ≤ n → n ≤ 18000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g160 : n ≤ 16100
  · exact OMA.b160 n (by omega) g160
  by_cases g161 : n ≤ 16200
  · exact OMA.b161 n (by omega) g161
  by_cases g162 : n ≤ 16300
  · exact OMA.b162 n (by omega) g162
  by_cases g163 : n ≤ 16400
  · exact OMA.b163 n (by omega) g163
  by_cases g164 : n ≤ 16500
  · exact OMA.b164 n (by omega) g164
  by_cases g165 : n ≤ 16600
  · exact OMA.b165 n (by omega) g165
  by_cases g166 : n ≤ 16700
  · exact OMA.b166 n (by omega) g166
  by_cases g167 : n ≤ 16800
  · exact OMA.b167 n (by omega) g167
  by_cases g168 : n ≤ 16900
  · exact OMA.b168 n (by omega) g168
  by_cases g169 : n ≤ 17000
  · exact OMA.b169 n (by omega) g169
  by_cases g170 : n ≤ 17100
  · exact OMA.b170 n (by omega) g170
  by_cases g171 : n ≤ 17200
  · exact OMA.b171 n (by omega) g171
  by_cases g172 : n ≤ 17300
  · exact OMA.b172 n (by omega) g172
  by_cases g173 : n ≤ 17400
  · exact OMA.b173 n (by omega) g173
  by_cases g174 : n ≤ 17500
  · exact OMA.b174 n (by omega) g174
  by_cases g175 : n ≤ 17600
  · exact OMA.b175 n (by omega) g175
  by_cases g176 : n ≤ 17700
  · exact OMA.b176 n (by omega) g176
  by_cases g177 : n ≤ 17800
  · exact OMA.b177 n (by omega) g177
  by_cases g178 : n ≤ 17900
  · exact OMA.b178 n (by omega) g178
  exact OMA.b179 n (by omega) h2

theorem OMA.s9 : ∀ n : ℕ, 18001 ≤ n → n ≤ 20000 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2
  by_cases g180 : n ≤ 18100
  · exact OMA.b180 n (by omega) g180
  by_cases g181 : n ≤ 18200
  · exact OMA.b181 n (by omega) g181
  by_cases g182 : n ≤ 18300
  · exact OMA.b182 n (by omega) g182
  by_cases g183 : n ≤ 18400
  · exact OMA.b183 n (by omega) g183
  by_cases g184 : n ≤ 18500
  · exact OMA.b184 n (by omega) g184
  by_cases g185 : n ≤ 18600
  · exact OMA.b185 n (by omega) g185
  by_cases g186 : n ≤ 18700
  · exact OMA.b186 n (by omega) g186
  by_cases g187 : n ≤ 18800
  · exact OMA.b187 n (by omega) g187
  by_cases g188 : n ≤ 18900
  · exact OMA.b188 n (by omega) g188
  by_cases g189 : n ≤ 19000
  · exact OMA.b189 n (by omega) g189
  by_cases g190 : n ≤ 19100
  · exact OMA.b190 n (by omega) g190
  by_cases g191 : n ≤ 19200
  · exact OMA.b191 n (by omega) g191
  by_cases g192 : n ≤ 19300
  · exact OMA.b192 n (by omega) g192
  by_cases g193 : n ≤ 19400
  · exact OMA.b193 n (by omega) g193
  by_cases g194 : n ≤ 19500
  · exact OMA.b194 n (by omega) g194
  by_cases g195 : n ≤ 19600
  · exact OMA.b195 n (by omega) g195
  by_cases g196 : n ≤ 19700
  · exact OMA.b196 n (by omega) g196
  by_cases g197 : n ≤ 19800
  · exact OMA.b197 n (by omega) g197
  by_cases g198 : n ≤ 19900
  · exact OMA.b198 n (by omega) g198
  exact OMA.b199 n (by omega) h2

theorem OMA.solution : OMA.R_oeis_a047949_R2.H1 := by
  intro n h1 h2
  by_cases g0 : n ≤ 2000
  · exact OMA.s0 n (by omega) g0
  by_cases g1 : n ≤ 4000
  · exact OMA.s1 n (by omega) g1
  by_cases g2 : n ≤ 6000
  · exact OMA.s2 n (by omega) g2
  by_cases g3 : n ≤ 8000
  · exact OMA.s3 n (by omega) g3
  by_cases g4 : n ≤ 10000
  · exact OMA.s4 n (by omega) g4
  by_cases g5 : n ≤ 12000
  · exact OMA.s5 n (by omega) g5
  by_cases g6 : n ≤ 14000
  · exact OMA.s6 n (by omega) g6
  by_cases g7 : n ≤ 16000
  · exact OMA.s7 n (by omega) g7
  by_cases g8 : n ≤ 18000
  · exact OMA.s8 n (by omega) g8
  exact OMA.s9 n (by omega) h2
