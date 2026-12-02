import OMAReductions.R_oeis_a219157_R1

-- Step oeis-a219157.R1.H1: hypothesis H1 of reduction oeis-a219157.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 30000 < n → n ≤ 40000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q
-- For each n an explicit pair (p, q) is given and `OMA.W` checks it by norm_num; excluded n are refuted by decide. Blocks of 100, grouped by 20.

open OMA.S_oeis_a219157 in
/-- A witness pair `(p, q)`, checked by norm_num. -/
theorem OMA.W {n : ℕ} (p q : ℕ) (h : Counted n p q := by norm_num [OMA.S_oeis_a219157.Counted]) :
    ∃ p q : ℕ, Counted n p q := ⟨p, q, h⟩

open OMA OMA.S_oeis_a219157 in
theorem OMA.b0 : ∀ n : ℕ, 30001 ≤ n → n ≤ 30100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 27919 347; exact W 30013 11; exact W 28279 431; exact W 29881 41; exact W 28351 827; exact W 29389 617; exact W 29761 41; exact W 30013 5
  exact W 28621 347; exact W 28753 419; exact W 29389 311; exact W 29131 881; exact W 22639 1229; exact W 30841 827; exact W 27739 569; exact W 29569 149
  exact W 27919 1049; exact W 30013 5; exact W 26893 521; exact W 30091 71; exact W 26713 827; exact W 30013 3; exact W 30013 5; exact W 30013 11
  exact W 29671 59; exact W 30853 827; exact W 28351 419; exact W 30013 5; exact W 29671 179; exact W 30013 17; exact W 30013 3; exact W 30091 59
  exact W 30013 5; exact W 28183 617; exact W 30013 11; exact W 29209 827; exact W 28351 281; exact W 30139 101; exact W 29131 227; exact W 26893 1049
  exact W 28279 881; exact W 30013 29; exact W 30013 5; exact W 30271 227; exact W 29881 41; exact W 30013 11; exact W 30013 17; exact W 29389 659
  exact W 28183 311; exact W 30091 41; exact W 28663 347; exact W 29209 281; exact W 29671 191; exact W 30013 41; exact W 29881 29; exact W 31543 1487
  exact W 30013 11; exact W 29881 59; exact W 29761 149; exact W 29881 179; exact W 24919 857; exact W 30091 29; exact W 21739 2081; exact W 30013 17
  exact W 29671 197; exact W 29209 857; exact W 27481 431; exact W 30139 71; exact W 27793 569; exact W 29389 227; exact W 30013 29; exact W 30013 59
  exact W 22699 1229; exact W 30091 17; exact W 29671 101; exact W 28279 599; exact W 26863 1607; exact W 29881 197; exact W 30013 11; exact W 30091 11
  exact W 30013 17; exact W 29761 107; exact W 29881 101; exact W 30013 71; exact W 23539 1091; exact W 30091 5; exact W 29131 239; exact W 28111 659
  exact W 25471 2309; exact W 29671 419; exact W 7489 3767; exact W 30271 179; exact W 27529 641; exact W 29881 71; exact W 30013 41; exact W 30091 5
  exact W 29671 71; exact W 30139 41; exact W 29671 107; exact W 30091 3

open OMA OMA.S_oeis_a219157 in
theorem OMA.b1 : ∀ n : ℕ, 30101 ≤ n → n ≤ 30200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30091 5; exact W 30091 11; exact W 29209 149; exact W 31123 1019; exact W 29389 179; exact W 30091 5; exact W 29569 269; exact W 30091 17
  exact W 30091 3; exact W 30139 29; exact W 30091 5; exact W 28549 521; exact W 30091 11; exact W 30013 101; exact W 30013 17; exact W 31393 1277
  exact W 29881 59; exact W 29671 149; exact W 29761 179; exact W 30091 29; exact W 30091 5; exact W 30139 17; exact W 28279 461; exact W 30091 11
  exact W 30091 17; exact W 28099 2027; exact W 29881 41; exact W 30139 11; exact W 30013 29; exact W 28279 617; exact W 30013 59; exact W 30091 41
  exact W 25171 827; exact W 30139 5; exact W 30091 11; exact W 30013 41; exact W 28099 1019; exact W 29569 569; exact W 18913 1871; exact W 30559 419
  exact W 28753 347; exact W 30091 17; exact W 29761 191; exact W 30139 5; exact W 28279 311; exact W 30493 347; exact W 29023 281; exact W 30139 3
  exact W 30139 5; exact W 30139 11; exact W 21589 1427; exact W 30391 239; exact W 29389 191; exact W 30139 5; exact W 30013 71; exact W 30139 17
  exact W 30139 3; exact W 30469 311; exact W 30139 5; exact W 29569 197; exact W 30139 11; exact W 30091 71; exact W 28549 269; exact W 30271 107
  exact W 29881 71; exact W 27739 809; exact W 28549 809; exact W 30139 29; exact W 30139 5; exact W 30271 101; exact W 26863 827; exact W 30139 11
  exact W 30139 17; exact W 29023 1151; exact W 29569 101; exact W 32413 2237; exact W 30013 41; exact W 30091 29; exact W 29881 149; exact W 30139 41
  exact W 28099 347; exact W 30493 311; exact W 30139 11; exact W 29881 101; exact W 27583 1301; exact W 29569 617; exact W 30013 29; exact W 30469 281
  exact W 29761 107; exact W 30139 17; exact W 29569 311; exact W 30091 101; exact W 30091 17; exact W 30391 197; exact W 28351 461; exact W 29389 269
  exact W 30139 29; exact W 30139 59; exact W 23833 1061; exact W 30271 71

open OMA OMA.S_oeis_a219157 in
theorem OMA.b2 : ∀ n : ℕ, 30201 ≤ n → n ≤ 30300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 26893 827; exact W 29881 107; exact W 28549 827; exact W 30013 191; exact W 30139 11; exact W 32443 2237; exact W 30139 17; exact W 29761 149
  exact W 30091 59; exact W 30139 71; exact W 29569 107; exact W 30271 59; exact W 25849 1091; exact W 30091 41; exact W 30013 101; exact W 29389 827
  exact W 28351 311; exact W 31249 1031; exact W 29671 137; exact W 27793 809; exact W 30139 41; exact W 29761 461; exact W 29401 137; exact W 30493 269
  exact W 28549 419; exact W 30139 29; exact W 30013 107; exact W 30091 137; exact W 25303 821; exact W 30271 41; exact W 23563 1667; exact W 29389 281
  exact W 30091 71; exact W 28753 1481; exact W 29881 59; exact W 30853 617; exact W 26953 821; exact W 13681 5519; exact W 29881 179; exact W 30139 101
  exact W 30139 17; exact W 30271 29; exact W 25999 1061; exact W 29671 191; exact W 28183 1031; exact W 30139 107; exact W 27481 461; exact W 30559 311
  exact W 30013 59; exact W 29569 227; exact W 29389 431; exact W 30013 239; exact W 27739 419; exact W 30271 17; exact W 30139 29; exact W 28549 569
  exact W 30139 59; exact W 29401 857; exact W 30013 41; exact W 30271 11; exact W 27793 617; exact W 30139 41; exact W 29881 191; exact W 28183 2081
  exact W 30091 29; exact W 30271 5; exact W 29671 149; exact W 30091 59; exact W 29131 569; exact W 30091 179; exact W 25309 827; exact W 30469 197
  exact W 28549 431; exact W 28351 641; exact W 29881 197; exact W 30271 5; exact W 29671 101; exact W 30469 191; exact W 25171 1277; exact W 30271 3
  exact W 30271 5; exact W 30271 11; exact W 29389 149; exact W 30391 107; exact W 29881 101; exact W 30271 5; exact W 30013 137; exact W 30271 17
  exact W 30271 3; exact W 30391 101; exact W 30271 5; exact W 29881 137; exact W 30271 11; exact W 30013 281; exact W 29401 149; exact W 30493 197
  exact W 30013 71; exact W 29761 179; exact W 29761 269; exact W 30271 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b3 : ∀ n : ℕ, 30301 ≤ n → n ≤ 30400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30271 5; exact W 30493 191; exact W 30139 41; exact W 30271 11; exact W 30271 17; exact W 28309 1997; exact W 29881 71; exact W 32029 1721
  exact W 29881 107; exact W 27739 857; exact W 30013 149; exact W 30271 41; exact W 30139 29; exact W 30493 179; exact W 30271 11; exact W 30139 59
  exact W 28663 827; exact W 30139 179; exact W 25033 881; exact W 30391 71; exact W 26893 857; exact W 30271 17; exact W 29761 281; exact W 30013 311
  exact W 27739 431; exact W 31153 827; exact W 30091 59; exact W 29881 149; exact W 30271 29; exact W 30271 59; exact W 20149 1697; exact W 30391 59
  exact W 29569 191; exact W 30013 107; exact W 29881 227; exact W 30139 197; exact W 30271 11; exact W 32059 1721; exact W 30271 17; exact W 27283 1019
  exact W 30139 101; exact W 30271 71; exact W 19081 1877; exact W 30493 149; exact W 29389 239; exact W 28549 599; exact W 29209 569; exact W 28351 1997
  exact W 28663 281; exact W 30391 41; exact W 23563 1697; exact W 30139 71; exact W 30271 41; exact W 26893 3461; exact W 29209 191; exact W 30493 137
  exact W 29761 149; exact W 30271 29; exact W 29881 239; exact W 30091 269; exact W 28279 347; exact W 30391 29; exact W 28279 521; exact W 27793 857
  exact W 30091 137; exact W 30139 227; exact W 30013 59; exact W 30469 101; exact W 27061 827; exact W 28663 569; exact W 30013 179; exact W 30271 101
  exact W 30271 17; exact W 30391 17; exact W 30139 59; exact W 29569 269; exact W 28663 857; exact W 30271 107; exact W 27793 431; exact W 30391 11
  exact W 26953 857; exact W 27919 821; exact W 29761 311; exact W 28663 1721; exact W 30139 41; exact W 30391 5; exact W 30271 29; exact W 29671 239
  exact W 30271 59; exact W 29569 821; exact W 29569 137; exact W 30493 101; exact W 28549 461; exact W 30271 41; exact W 30013 191; exact W 30391 5
  exact W 25471 821; exact W 30469 71; exact W 18523 2969; exact W 30391 3

open OMA OMA.S_oeis_a219157 in
theorem OMA.b4 : ∀ n : ℕ, 30401 ≤ n → n ≤ 30500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30391 5; exact W 30391 11; exact W 29761 107; exact W 31723 1319; exact W 26881 881; exact W 30391 5; exact W 30013 197; exact W 30391 17
  exact W 30391 3; exact W 30469 59; exact W 30391 5; exact W 30091 107; exact W 30391 11; exact W 26953 3461; exact W 28549 311; exact W 32413 1997
  exact W 30013 101; exact W 29881 179; exact W 29881 269; exact W 30391 29; exact W 30391 5; exact W 30493 71; exact W 30139 71; exact W 30391 11
  exact W 30391 17; exact W 29569 857; exact W 22621 1301; exact W 30469 41; exact W 29881 137; exact W 29389 347; exact W 29569 431; exact W 30391 41
  exact W 28351 347; exact W 30493 59; exact W 30391 11; exact W 27793 881; exact W 30139 149; exact W 30091 347; exact W 30013 71; exact W 30469 29
  exact W 30013 107; exact W 30391 17; exact W 29881 281; exact W 30013 431; exact W 30271 29; exact W 31723 1277; exact W 26251 1049; exact W 30271 59
  exact W 30391 29; exact W 30391 59; exact W 25309 857; exact W 30469 17; exact W 29209 311; exact W 29881 191; exact W 29761 347; exact W 24979 5477
  exact W 30391 11; exact W 30469 11; exact W 30391 17; exact W 30139 107; exact W 28279 1091; exact W 30391 71; exact W 29569 149; exact W 30469 5
  exact W 29389 269; exact W 29209 419; exact W 30013 227; exact W 30271 197; exact W 23563 1151; exact W 31771 1301; exact W 22963 1877; exact W 29881 197
  exact W 30391 41; exact W 30469 5; exact W 29401 179; exact W 30493 17; exact W 29881 149; exact W 30469 3; exact W 30469 5; exact W 30469 11
  exact W 21559 1487; exact W 30493 11; exact W 27919 641; exact W 30469 5; exact W 30271 107; exact W 30469 17; exact W 30469 3; exact W 30493 5
  exact W 30469 5; exact W 27919 857; exact W 30469 11; exact W 30391 101; exact W 30391 17; exact W 30841 347; exact W 30091 101; exact W 28573 641
  exact W 30139 179; exact W 30493 5; exact W 30469 5; exact W 30559 59

open OMA OMA.S_oeis_a219157 in
theorem OMA.b5 : ∀ n : ℕ, 30501 ≤ n → n ≤ 30600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 23833 1667; exact W 30493 3; exact W 30493 5; exact W 30493 11; exact W 27919 431; exact W 30853 347; exact W 30391 29; exact W 30493 5
  exact W 30391 59; exact W 30493 17; exact W 30493 3; exact W 31081 569; exact W 30493 5; exact W 30391 41; exact W 30493 11; exact W 28279 2237
  exact W 30271 41; exact W 30559 41; exact W 30091 107; exact W 30469 17; exact W 30139 191; exact W 30493 29; exact W 30493 5; exact W 30871 347
  exact W 29761 191; exact W 30493 11; exact W 30493 17; exact W 30469 59; exact W 28663 311; exact W 30559 29; exact W 23743 1697; exact W 26701 1277
  exact W 30391 71; exact W 30493 41; exact W 30469 11; exact W 31153 617; exact W 30493 11; exact W 30091 149; exact W 29401 569; exact W 30469 71
  exact W 25579 827; exact W 30559 17; exact W 30139 101; exact W 30493 17; exact W 30271 137; exact W 28549 1997; exact W 29401 191; exact W 30559 11
  exact W 29761 197; exact W 30139 137; exact W 30493 29; exact W 30493 59; exact W 25411 857; exact W 30559 5; exact W 30391 41; exact W 30469 29
  exact W 28099 1229; exact W 30139 419; exact W 30493 11; exact W 30841 281; exact W 30493 17; exact W 29881 227; exact W 26701 1931; exact W 30559 5
  exact W 30391 29; exact W 31183 617; exact W 30139 107; exact W 30559 3; exact W 30559 5; exact W 30559 11; exact W 30469 17; exact W 30841 269
  exact W 23689 1721; exact W 30559 5; exact W 30493 41; exact W 30559 17; exact W 30559 3; exact W 31729 1151; exact W 30559 5; exact W 30493 29
  exact W 30559 11; exact W 30391 191; exact W 29761 137; exact W 30853 269; exact W 30469 29; exact W 30139 149; exact W 30469 59; exact W 30559 29
  exact W 30559 5; exact W 30871 281; exact W 27283 827; exact W 30559 11; exact W 30559 17; exact W 30493 101; exact W 30493 17; exact W 32833 2237
  exact W 29881 179; exact W 29881 239; exact W 29761 419; exact W 30559 41

open OMA OMA.S_oeis_a219157 in
theorem OMA.b6 : ∀ n : ℕ, 30601 ≤ n → n ≤ 30700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 22039 1427; exact W 30841 239; exact W 30559 11; exact W 30391 71; exact W 30391 107; exact W 30469 137; exact W 27481 521; exact W 31249 641
  exact W 30493 29; exact W 30559 17; exact W 30493 59; exact W 30091 521; exact W 28099 419; exact W 30841 227; exact W 26251 1091; exact W 30493 41
  exact W 30559 29; exact W 30559 59; exact W 30013 101; exact W 31081 461; exact W 23833 1697; exact W 27529 1031; exact W 29761 431; exact W 28753 1871
  exact W 30559 11; exact W 30853 227; exact W 30559 17; exact W 30091 179; exact W 30271 179; exact W 30559 71; exact W 28549 347; exact W 30871 239
  exact W 30469 41; exact W 27541 1031; exact W 30493 71; exact W 29209 1427; exact W 30391 41; exact W 31729 1091; exact W 30091 137; exact W 28663 659
  exact W 30559 41; exact W 30493 149; exact W 30469 29; exact W 30841 197; exact W 29881 191; exact W 30559 29; exact W 28549 1049; exact W 30469 179
  exact W 23743 1151; exact W 30841 191; exact W 28183 617; exact W 20899 3251; exact W 30271 191; exact W 30013 641; exact W 30013 107; exact W 30853 197
  exact W 30493 41; exact W 29401 419; exact W 28621 1019; exact W 30559 101; exact W 30559 17; exact W 30841 179; exact W 28099 641; exact W 30091 191
  exact W 30391 137; exact W 30559 107; exact W 30493 29; exact W 31729 1061; exact W 29881 197; exact W 30493 59; exact W 30469 101; exact W 30493 179
  exact W 22111 1427; exact W 30853 179; exact W 30559 29; exact W 30139 179; exact W 30559 59; exact W 29401 1277; exact W 11173 3251; exact W 30871 191
  exact W 22573 2027; exact W 30559 41; exact W 30469 107; exact W 30493 191; exact W 28099 431; exact W 31513 827; exact W 30139 137; exact W 29881 269
  exact W 30391 149; exact W 30493 197; exact W 23029 1277; exact W 30841 149; exact W 29569 281; exact W 30391 101; exact W 30493 101; exact W 30559 137
  exact W 30271 71; exact W 31729 1031; exact W 30271 107; exact W 22639 2687

open OMA OMA.S_oeis_a219157 in
theorem OMA.b7 : ∀ n : ℕ, 30701 ≤ n → n ≤ 30800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30559 71; exact W 30391 311; exact W 29881 137; exact W 30841 137; exact W 30469 59; exact W 30493 71; exact W 30493 107; exact W 30559 149
  exact W 29023 281; exact W 31729 1019; exact W 27283 857; exact W 30391 107; exact W 30091 311; exact W 28573 2141; exact W 30469 41; exact W 30853 137
  exact W 29761 239; exact W 30271 149; exact W 29881 419; exact W 30493 227; exact W 25579 857; exact W 30871 149; exact W 30559 41; exact W 29881 281
  exact W 30271 227; exact W 25309 5417; exact W 26881 641; exact W 31249 521; exact W 30493 59; exact W 30139 197; exact W 28549 1091; exact W 30493 239
  exact W 30559 29; exact W 30841 107; exact W 30139 149; exact W 30559 59; exact W 29023 857; exact W 30559 179; exact W 30493 41; exact W 30841 101
  exact W 25033 1427; exact W 28279 821; exact W 30469 137; exact W 29023 1721; exact W 30391 59; exact W 30853 107; exact W 29671 269; exact W 27691 1019
  exact W 30391 179; exact W 30559 191; exact W 29569 197; exact W 30853 101; exact W 30469 71; exact W 28183 857; exact W 28573 1091; exact W 30559 197
  exact W 25471 881; exact W 31849 1091; exact W 26683 1019; exact W 28279 827; exact W 30559 101; exact W 30493 269; exact W 29401 227; exact W 30871 107
  exact W 27529 809; exact W 27583 1061; exact W 30493 137; exact W 28111 2657; exact W 28183 431; exact W 30841 71; exact W 20023 2687; exact W 30559 71
  exact W 30559 107; exact W 30493 281; exact W 29881 149; exact W 31123 347; exact W 30493 71; exact W 28351 809; exact W 27541 1619; exact W 30469 311
  exact W 30139 107; exact W 30841 59; exact W 25579 1301; exact W 29401 461; exact W 30391 197; exact W 30559 227; exact W 25933 809; exact W 31249 461
  exact W 29881 227; exact W 30469 107; exact W 30493 149; exact W 30271 521; exact W 28279 419; exact W 30853 59; exact W 30559 59; exact W 30493 101
  exact W 27943 1427; exact W 30559 239; exact W 26953 641; exact W 30841 41

open OMA OMA.S_oeis_a219157 in
theorem OMA.b8 : ∀ n : ℕ, 30801 ≤ n → n ≤ 30900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30013 197; exact W 30391 137; exact W 29881 461; exact W 30493 311; exact W 30559 41; exact W 31153 347; exact W 30091 179; exact W 30271 179
  exact W 30271 269; exact W 30391 419; exact W 27109 617; exact W 30841 29; exact W 29569 311; exact W 30493 107; exact W 28753 1031; exact W 30469 347
  exact W 30391 71; exact W 31249 431; exact W 30391 107; exact W 30139 227; exact W 28183 1319; exact W 30391 431; exact W 30469 59; exact W 30841 17
  exact W 28549 569; exact W 29569 419; exact W 30469 179; exact W 30559 269; exact W 14563 2711; exact W 30841 11; exact W 22483 2087; exact W 28351 827
  exact W 30559 137; exact W 30013 821; exact W 30013 137; exact W 30841 5; exact W 29881 239; exact W 30391 149; exact W 24181 3329; exact W 30559 281
  exact W 22279 1427; exact W 30853 11; exact W 30559 71; exact W 30271 191; exact W 30391 227; exact W 30841 5; exact W 30493 59; exact W 30853 5
  exact W 28573 569; exact W 30841 3; exact W 30841 5; exact W 30841 11; exact W 29671 197; exact W 30871 17; exact W 30139 179; exact W 30841 5
  exact W 30559 149; exact W 30853 5; exact W 30841 3; exact W 30871 11; exact W 30841 5; exact W 30853 3; exact W 30853 5; exact W 30853 11
  exact W 28351 419; exact W 30871 5; exact W 30271 149; exact W 30853 5; exact W 30391 239; exact W 30853 17; exact W 30853 3; exact W 31153 281
  exact W 30853 5; exact W 30841 11; exact W 30853 11; exact W 30871 5; exact W 30271 101; exact W 32029 1151; exact W 30091 197; exact W 30871 3
  exact W 30871 5; exact W 30871 11; exact W 30853 5; exact W 31081 197; exact W 30841 11; exact W 30871 5; exact W 30853 17; exact W 30871 17
  exact W 30871 3; exact W 31081 191; exact W 30871 5; exact W 30841 17; exact W 30871 11; exact W 30853 41; exact W 30469 71; exact W 31123 227
  exact W 30853 11; exact W 30091 269; exact W 30841 29; exact W 30871 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b9 : ∀ n : ℕ, 30901 ≤ n → n ≤ 31000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30871 5; exact W 31081 179; exact W 30139 191; exact W 30871 11; exact W 30871 17; exact W 30559 347; exact W 30841 11; exact W 31729 821
  exact W 30841 17; exact W 26953 1319; exact W 30853 29; exact W 30871 41; exact W 30559 59; exact W 31153 239; exact W 30871 11; exact W 30469 149
  exact W 30559 179; exact W 30091 827; exact W 30853 11; exact W 31729 809; exact W 30853 17; exact W 30871 17; exact W 30841 41; exact W 30853 71
  exact W 28411 419; exact W 31123 197; exact W 30139 197; exact W 30841 29; exact W 30871 29; exact W 30871 59; exact W 29569 227; exact W 31081 149
  exact W 29209 431; exact W 30091 281; exact W 30853 41; exact W 28279 2657; exact W 30871 11; exact W 31249 311; exact W 30871 17; exact W 30853 29
  exact W 30559 191; exact W 30871 71; exact W 30841 17; exact W 31081 137; exact W 28549 599; exact W 30139 269; exact W 30493 227; exact W 30841 107
  exact W 28183 461; exact W 31771 821; exact W 22963 1997; exact W 30271 227; exact W 30871 41; exact W 30853 101; exact W 30853 17; exact W 31153 197
  exact W 30841 29; exact W 30871 29; exact W 30841 59; exact W 30853 107; exact W 30139 137; exact W 31153 191; exact W 30559 101; exact W 30841 41
  exact W 30271 347; exact W 30139 827; exact W 26113 809; exact W 31249 281; exact W 30853 29; exact W 30559 137; exact W 30853 59; exact W 30871 101
  exact W 30871 17; exact W 31081 107; exact W 29131 461; exact W 30853 41; exact W 30139 419; exact W 30871 107; exact W 22273 1451; exact W 31081 101
  exact W 25033 1487; exact W 30391 197; exact W 30841 71; exact W 28183 2801; exact W 30559 71; exact W 31123 137; exact W 30871 29; exact W 30271 239
  exact W 30871 59; exact W 30853 137; exact W 25849 857; exact W 31183 191; exact W 24109 1721; exact W 30871 41; exact W 30853 71; exact W 30139 857
  exact W 30391 101; exact W 32029 1031; exact W 30091 227; exact W 29023 659

open OMA OMA.S_oeis_a219157 in
theorem OMA.b10 : ∀ n : ℕ, 31001 ≤ n → n ≤ 31100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30139 431; exact W 30853 149; exact W 29569 239; exact W 31153 149; exact W 30841 41; exact W 30559 149; exact W 30469 269; exact W 30871 137
  exact W 23203 1301; exact W 31081 71; exact W 27583 857; exact W 28549 821; exact W 30871 71; exact W 30493 521; exact W 30841 29; exact W 31123 107
  exact W 30853 41; exact W 30841 59; exact W 29881 569; exact W 30871 149; exact W 21379 1607; exact W 31081 59; exact W 27739 821; exact W 30091 311
  exact W 27691 1667; exact W 27109 3917; exact W 30853 29; exact W 31849 821; exact W 28753 569; exact W 30853 59; exact W 30493 269; exact W 30853 179
  exact W 30391 107; exact W 31183 149; exact W 30871 41; exact W 28573 821; exact W 30559 239; exact W 30841 197; exact W 26113 821; exact W 31081 41
  exact W 30493 137; exact W 30469 191; exact W 30841 101; exact W 30853 191; exact W 30871 29; exact W 31153 107; exact W 30139 227; exact W 30871 59
  exact W 28411 1319; exact W 30871 179; exact W 7549 3917; exact W 31081 29; exact W 29209 461; exact W 30841 71; exact W 30853 101; exact W 29569 1487
  exact W 19471 1931; exact W 31249 191; exact W 30271 197; exact W 30469 197; exact W 30139 461; exact W 30871 191; exact W 29881 197; exact W 31081 17
  exact W 30469 149; exact W 30853 71; exact W 30853 107; exact W 30871 197; exact W 27943 521; exact W 31081 11; exact W 23563 1877; exact W 30391 227
  exact W 30871 101; exact W 30013 1061; exact W 30469 101; exact W 31081 5; exact W 30841 59; exact W 30271 269; exact W 29881 599; exact W 30853 227
  exact W 22159 1487; exact W 31123 41; exact W 22639 2111; exact W 30871 71; exact W 30871 107; exact W 31081 5; exact W 30841 41; exact W 31729 641
  exact W 30853 59; exact W 31081 3; exact W 31081 5; exact W 31081 11; exact W 30271 137; exact W 31123 29; exact W 30139 239; exact W 31081 5
  exact W 30559 269; exact W 31081 17; exact W 31081 3; exact W 31249 149

open OMA OMA.S_oeis_a219157 in
theorem OMA.b11 : ∀ n : ℕ, 31101 ≤ n → n ≤ 31200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31081 5; exact W 28621 827; exact W 31081 11; exact W 30013 1091; exact W 29671 239; exact W 31123 17; exact W 30871 59; exact W 30391 239
  exact W 30271 419; exact W 31081 29; exact W 31081 5; exact W 31123 11; exact W 29389 431; exact W 31081 11; exact W 31081 17; exact W 24919 6197
  exact W 30871 41; exact W 31123 5; exact W 27691 857; exact W 28549 857; exact W 30559 281; exact W 31081 41; exact W 29761 227; exact W 31153 29
  exact W 31081 11; exact W 28663 821; exact W 30853 137; exact W 31123 5; exact W 27283 641; exact W 31321 191; exact W 28663 617; exact W 31123 3
  exact W 31123 5; exact W 31123 11; exact W 30493 107; exact W 31153 17; exact W 30853 71; exact W 31123 5; exact W 31081 29; exact W 31123 17
  exact W 31123 3; exact W 31153 11; exact W 31123 5; exact W 30841 101; exact W 31123 11; exact W 23689 7457; exact W 31081 11; exact W 31153 5
  exact W 31081 17; exact W 30559 197; exact W 30853 149; exact W 31123 29; exact W 31123 5; exact W 31183 29; exact W 30871 71; exact W 31123 11
  exact W 31123 17; exact W 31153 5; exact W 30013 191; exact W 31729 569; exact W 24373 1697; exact W 31153 3; exact W 31153 5; exact W 31153 11
  exact W 30559 101; exact W 31183 17; exact W 31123 11; exact W 31153 5; exact W 30871 149; exact W 31153 17; exact W 31153 3; exact W 31183 11
  exact W 31153 5; exact W 31123 17; exact W 31153 11; exact W 30559 617; exact W 28663 419; exact W 31183 5; exact W 30391 197; exact W 30139 347
  exact W 31123 29; exact W 31153 29; exact W 31153 5; exact W 31321 137; exact W 30469 179; exact W 31153 11; exact W 31153 17; exact W 31183 5
  exact W 31123 11; exact W 31249 59; exact W 31123 17; exact W 31183 3; exact W 31183 5; exact W 31183 11; exact W 30841 59; exact W 31393 197
  exact W 31153 11; exact W 31183 5; exact W 31081 59; exact W 31183 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b12 : ∀ n : ℕ, 31201 ≤ n → n ≤ 31300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31183 3; exact W 31393 191; exact W 31183 5; exact W 31153 17; exact W 31183 11; exact W 29209 1997; exact W 30853 59; exact W 31249 41
  exact W 30493 179; exact W 31123 29; exact W 31153 29; exact W 31183 29; exact W 31183 5; exact W 31321 107; exact W 30139 269; exact W 31183 11
  exact W 31183 17; exact W 31081 137; exact W 31153 11; exact W 31249 29; exact W 31153 17; exact W 24979 2081; exact W 31081 71; exact W 31183 41
  exact W 31123 17; exact W 32833 1607; exact W 31183 11; exact W 27541 1229; exact W 30871 179; exact W 31123 107; exact W 27529 617; exact W 31249 17
  exact W 30469 191; exact W 31183 17; exact W 31153 41; exact W 29569 1667; exact W 30091 191; exact W 31249 11; exact W 31123 29; exact W 31153 29
  exact W 31183 29; exact W 31183 59; exact W 29881 227; exact W 31249 5; exact W 31081 41; exact W 31123 41; exact W 30853 197; exact W 30391 857
  exact W 31183 11; exact W 31321 71; exact W 31183 17; exact W 30841 137; exact W 30871 191; exact W 31249 5; exact W 31153 17; exact W 31393 137
  exact W 30853 101; exact W 31249 3; exact W 31249 5; exact W 31249 11; exact W 22699 1427; exact W 31321 59; exact W 30139 281; exact W 31249 5
  exact W 31183 41; exact W 31249 17; exact W 31249 3; exact W 31729 461; exact W 31249 5; exact W 31183 29; exact W 31249 11; exact W 31123 149
  exact W 30091 197; exact W 31513 239; exact W 30871 101; exact W 31153 41; exact W 30139 569; exact W 31249 29; exact W 31249 5; exact W 31321 41
  exact W 30853 107; exact W 31249 11; exact W 31249 17; exact W 31183 101; exact W 31183 17; exact W 31393 107; exact W 31123 41; exact W 30841 149
  exact W 30091 599; exact W 31249 41; exact W 30469 137; exact W 31321 29; exact W 31249 11; exact W 31081 71; exact W 31153 71; exact W 30469 827
  exact W 31123 29; exact W 31729 431; exact W 31183 29; exact W 31249 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b13 : ∀ n : ℕ, 31301 ≤ n → n ≤ 31400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31183 59; exact W 31153 149; exact W 22741 1427; exact W 31321 17; exact W 27109 1049; exact W 31183 41; exact W 31249 29; exact W 31249 59
  exact W 28183 521; exact W 31321 11; exact W 25603 1427; exact W 30469 281; exact W 30391 461; exact W 31123 191; exact W 31249 11; exact W 31321 5
  exact W 31249 17; exact W 30871 149; exact W 30841 239; exact W 31249 71; exact W 30139 197; exact W 31393 71; exact W 30559 191; exact W 30391 311
  exact W 31183 71; exact W 31321 5; exact W 31153 29; exact W 31849 521; exact W 24181 1787; exact W 31321 3; exact W 31321 5; exact W 31321 11
  exact W 27919 569; exact W 31393 59; exact W 30091 311; exact W 31321 5; exact W 31123 107; exact W 31321 17; exact W 31321 3; exact W 31771 431
  exact W 31321 5; exact W 27061 1427; exact W 31321 11; exact W 31153 191; exact W 30271 179; exact W 31543 197; exact W 31183 41; exact W 30091 419
  exact W 30871 239; exact W 31321 29; exact W 31321 5; exact W 31393 41; exact W 27109 1061; exact W 31321 11; exact W 31321 17; exact W 31249 107
  exact W 31183 29; exact W 33289 1931; exact W 31123 59; exact W 31183 59; exact W 27919 1721; exact W 31321 41; exact W 30469 149; exact W 31393 29
  exact W 31321 11; exact W 31153 71; exact W 31249 59; exact W 30559 809; exact W 31123 41; exact W 32029 659; exact W 27943 857; exact W 31321 17
  exact W 30139 617; exact W 31183 191; exact W 30013 227; exact W 31393 17; exact W 30469 227; exact W 30841 179; exact W 31321 29; exact W 31321 59
  exact W 30559 137; exact W 31393 11; exact W 30139 311; exact W 31081 101; exact W 31183 101; exact W 31249 137; exact W 31321 11; exact W 31393 5
  exact W 31321 17; exact W 30853 179; exact W 31249 71; exact W 31321 71; exact W 27691 617; exact W 31543 149; exact W 30271 281; exact W 31183 71
  exact W 31183 107; exact W 31393 5; exact W 31153 41; exact W 32059 659

open OMA OMA.S_oeis_a219157 in
theorem OMA.b14 : ∀ n : ℕ, 31401 ≤ n → n ≤ 31500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30853 137; exact W 31393 3; exact W 31393 5; exact W 31393 11; exact W 28279 521; exact W 31513 107; exact W 31123 71; exact W 31393 5
  exact W 30871 269; exact W 31393 17; exact W 31393 3; exact W 31513 101; exact W 31393 5; exact W 30841 191; exact W 31393 11; exact W 30559 857
  exact W 30271 191; exact W 31729 311; exact W 31183 59; exact W 29569 617; exact W 31123 149; exact W 31393 29; exact W 31393 5; exact W 31771 347
  exact W 30469 239; exact W 31393 11; exact W 31393 17; exact W 31321 107; exact W 31183 41; exact W 31849 419; exact W 22483 2237; exact W 30841 197
  exact W 30871 281; exact W 31393 41; exact W 31081 59; exact W 31543 107; exact W 31393 11; exact W 27751 1229; exact W 31321 59; exact W 31249 191
  exact W 27739 617; exact W 31513 71; exact W 27919 881; exact W 31393 17; exact W 28111 1667; exact W 31249 197; exact W 30841 101; exact W 31729 281
  exact W 30853 149; exact W 29023 809; exact W 31393 29; exact W 31393 59; exact W 30559 149; exact W 31513 59; exact W 26251 1301; exact W 31153 101
  exact W 31183 137; exact W 31321 137; exact W 31393 11; exact W 31729 269; exact W 31393 17; exact W 31249 71; exact W 31321 71; exact W 31393 71
  exact W 30391 179; exact W 32323 857; exact W 31183 71; exact W 29761 569; exact W 30271 599; exact W 31321 149; exact W 29389 347; exact W 31513 41
  exact W 29389 521; exact W 31153 107; exact W 31393 41; exact W 31249 227; exact W 31123 59; exact W 32119 641; exact W 30091 347; exact W 31393 29
  exact W 31183 149; exact W 30841 641; exact W 30841 107; exact W 31513 29; exact W 31321 41; exact W 31183 101; exact W 29389 1049; exact W 31249 239
  exact W 25303 1031; exact W 31729 239; exact W 29023 617; exact W 31081 137; exact W 30871 311; exact W 31393 101; exact W 31393 17; exact W 31513 17
  exact W 26893 1151; exact W 31321 59; exact W 29881 809; exact W 31393 107

open OMA OMA.S_oeis_a219157 in
theorem OMA.b15 : ∀ n : ℕ, 31501 ≤ n → n ≤ 31600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30139 227; exact W 31513 11; exact W 25579 1481; exact W 31183 107; exact W 31123 191; exact W 27739 3767; exact W 31153 59; exact W 31513 5
  exact W 31393 29; exact W 30469 347; exact W 31393 59; exact W 31321 191; exact W 30871 107; exact W 31543 29; exact W 30559 239; exact W 31393 41
  exact W 31123 197; exact W 31513 5; exact W 28753 461; exact W 32119 599; exact W 24373 1787; exact W 31513 3; exact W 31513 5; exact W 31513 11
  exact W 30091 239; exact W 31543 17; exact W 31123 101; exact W 31513 5; exact W 30391 569; exact W 31513 17; exact W 31513 3; exact W 31543 11
  exact W 31513 5; exact W 31321 71; exact W 31513 11; exact W 28279 3257; exact W 31183 59; exact W 31543 5; exact W 28111 857; exact W 27583 1319
  exact W 31183 179; exact W 31513 29; exact W 31513 5; exact W 31723 179; exact W 30469 269; exact W 31513 11; exact W 31513 17; exact W 31543 5
  exact W 31123 71; exact W 31729 179; exact W 31123 107; exact W 31543 3; exact W 31543 5; exact W 31543 11; exact W 26701 809; exact W 32413 857
  exact W 31513 11; exact W 31543 5; exact W 31081 239; exact W 31543 17; exact W 31543 3; exact W 32371 809; exact W 31543 5; exact W 31513 17
  exact W 31543 11; exact W 30139 1427; exact W 31393 29; exact W 31849 281; exact W 30853 179; exact W 31393 59; exact W 31513 29; exact W 31543 29
  exact W 31543 5; exact W 31723 149; exact W 23059 2129; exact W 31543 11; exact W 31543 17; exact W 30559 1019; exact W 31513 11; exact W 31729 149
  exact W 31513 17; exact W 28309 1091; exact W 29401 1091; exact W 31543 41; exact W 27739 641; exact W 31723 137; exact W 31543 11; exact W 30871 239
  exact W 30391 599; exact W 31393 197; exact W 23029 1427; exact W 31729 137; exact W 30469 281; exact W 31543 17; exact W 31513 41; exact W 31249 347
  exact W 28183 569; exact W 32029 431; exact W 29131 617; exact W 31513 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b16 : ∀ n : ℕ, 31601 ≤ n → n ≤ 31700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31543 29; exact W 31543 59; exact W 31249 59; exact W 32413 809; exact W 31321 71; exact W 31393 71; exact W 31393 107; exact W 30559 1049
  exact W 31543 11; exact W 31849 239; exact W 31543 17; exact W 29761 617; exact W 28279 1667; exact W 31543 71; exact W 31513 17; exact W 31723 107
  exact W 30853 191; exact W 31081 179; exact W 31321 149; exact W 31513 107; exact W 27919 617; exact W 31723 101; exact W 28099 881; exact W 31321 101
  exact W 31543 41; exact W 30139 1487; exact W 30013 269; exact W 31729 101; exact W 31513 29; exact W 31543 29; exact W 31513 59; exact W 31393 239
  exact W 30559 179; exact W 31771 137; exact W 30871 191; exact W 31513 41; exact W 31183 227; exact W 29761 1877; exact W 31393 41; exact W 32059 419
  exact W 30853 197; exact W 31321 107; exact W 31249 197; exact W 31543 101; exact W 31543 17; exact W 33073 1427; exact W 28411 809; exact W 30841 269
  exact W 28411 1619; exact W 31543 107; exact W 30469 197; exact W 31723 71; exact W 31249 101; exact W 31081 191; exact W 31513 71; exact W 29569 2087
  exact W 26731 821; exact W 31729 71; exact W 31543 29; exact W 31249 137; exact W 31543 59; exact W 31513 149; exact W 30841 137; exact W 31723 59
  exact W 29389 569; exact W 31543 41; exact W 31393 137; exact W 31321 347; exact W 25303 1061; exact W 31729 59; exact W 31123 137; exact W 31081 197
  exact W 30391 641; exact W 31393 281; exact W 31321 59; exact W 32533 857; exact W 31513 41; exact W 30871 269; exact W 31321 179; exact W 31543 137
  exact W 22039 1607; exact W 31723 41; exact W 30559 281; exact W 30841 281; exact W 31543 71; exact W 27919 3767; exact W 31513 29; exact W 31729 41
  exact W 30013 419; exact W 31513 59; exact W 31393 149; exact W 31543 149; exact W 30871 137; exact W 31723 29; exact W 29131 641; exact W 31393 101
  exact W 30559 569; exact W 31081 617; exact W 30013 281; exact W 31729 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b17 : ∀ n : ℕ, 31701 ≤ n → n ≤ 31800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31153 137; exact W 30139 521; exact W 31321 191; exact W 31513 191; exact W 30559 191; exact W 31723 17; exact W 31543 41; exact W 27751 1319
  exact W 30871 419; exact W 31513 197; exact W 18289 2237; exact W 31723 11; exact W 30469 311; exact W 31393 107; exact W 31513 101; exact W 28549 3167
  exact W 31543 29; exact W 31723 5; exact W 31123 149; exact W 31543 59; exact W 31183 269; exact W 31543 179; exact W 31081 107; exact W 31729 5
  exact W 31321 101; exact W 31513 71; exact W 31513 107; exact W 31723 5; exact W 31123 101; exact W 31771 41; exact W 31183 137; exact W 31723 3
  exact W 31723 5; exact W 31729 5; exact W 30841 149; exact W 32563 827; exact W 30493 311; exact W 31729 3; exact W 31729 5; exact W 31729 11
  exact W 31723 3; exact W 31771 29; exact W 31723 5; exact W 31729 5; exact W 31723 11; exact W 31729 17; exact W 31729 3; exact W 31849 101
  exact W 31729 5; exact W 30493 419; exact W 31729 11; exact W 31723 29; exact W 31723 5; exact W 31771 17; exact W 29671 521; exact W 31723 11
  exact W 31723 17; exact W 31729 29; exact W 31729 5; exact W 31771 11; exact W 30853 227; exact W 31729 11; exact W 31729 17; exact W 31723 41
  exact W 31123 107; exact W 31771 5; exact W 31723 11; exact W 31321 149; exact W 29671 1049; exact W 31729 41; exact W 24109 1277; exact W 32119 347
  exact W 31729 11; exact W 31723 17; exact W 31393 191; exact W 31771 5; exact W 30091 281; exact W 31849 71; exact W 31543 59; exact W 31771 3
  exact W 31771 5; exact W 31771 11; exact W 22861 1487; exact W 32443 659; exact W 29389 599; exact W 31771 5; exact W 31729 29; exact W 31771 17
  exact W 31771 3; exact W 31849 59; exact W 31771 5; exact W 26701 1697; exact W 31771 11; exact W 31723 71; exact W 31729 11; exact W 32143 347
  exact W 31729 17; exact W 31081 239; exact W 31321 239; exact W 31771 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b18 : ∀ n : ℕ, 31801 ≤ n → n ≤ 31900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31771 5; exact W 32029 227; exact W 30559 311; exact W 31771 11; exact W 31771 17; exact W 30139 1667; exact W 26953 809; exact W 31849 41
  exact W 30853 239; exact W 31723 29; exact W 31729 41; exact W 31771 41; exact W 28111 617; exact W 32413 599; exact W 31771 11; exact W 31729 29
  exact W 31543 137; exact W 31249 569; exact W 31393 71; exact W 31849 29; exact W 31393 107; exact W 31771 17; exact W 29761 1031; exact W 31723 101
  exact W 31723 17; exact W 32443 617; exact W 31543 71; exact W 29401 809; exact W 31771 29; exact W 31771 59; exact W 31729 17; exact W 31849 17
  exact W 28549 821; exact W 31513 107; exact W 28621 1607; exact W 31729 107; exact W 31771 11; exact W 31849 11; exact W 31771 17; exact W 31393 149
  exact W 31723 59; exact W 31771 71; exact W 29761 347; exact W 31849 5; exact W 31729 29; exact W 31723 41; exact W 31729 59; exact W 31249 599
  exact W 25303 1091; exact W 32029 179; exact W 23743 2027; exact W 31729 41; exact W 31771 41; exact W 31849 5; exact W 31249 101; exact W 34513 2657
  exact W 30469 347; exact W 31849 3; exact W 31849 5; exact W 31849 11; exact W 19699 2027; exact W 32059 197; exact W 30139 431; exact W 31849 5
  exact W 31723 71; exact W 31849 17; exact W 31849 3; exact W 32059 191; exact W 31849 5; exact W 31153 239; exact W 31849 11; exact W 31771 101
  exact W 31771 17; exact W 32143 269; exact W 28351 881; exact W 30493 461; exact W 31183 347; exact W 31849 29; exact W 31849 5; exact W 32029 149
  exact W 30493 347; exact W 31849 11; exact W 31849 17; exact W 30853 1031; exact W 30271 269; exact W 35053 3167; exact W 31771 29; exact W 31081 269
  exact W 31771 59; exact W 31849 41; exact W 31249 107; exact W 32029 137; exact W 31849 11; exact W 31771 41; exact W 31513 191; exact W 30469 1427
  exact W 31723 29; exact W 32719 821; exact W 31183 179; exact W 31849 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b19 : ∀ n : ℕ, 31901 ≤ n → n ≤ 32000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31543 179; exact W 31723 179; exact W 31729 29; exact W 32143 239; exact W 28621 821; exact W 31729 59; exact W 31849 29; exact W 31849 59
  exact W 23203 1451; exact W 32059 149; exact W 31123 197; exact W 31321 197; exact W 31771 71; exact W 31723 191; exact W 31849 11; exact W 32143 227
  exact W 31849 17; exact W 27061 1619; exact W 31081 419; exact W 31849 71; exact W 30559 227; exact W 32029 107; exact W 25999 1481; exact W 31513 137
  exact W 31723 101; exact W 31729 197; exact W 31321 101; exact W 32029 101; exact W 30853 269; exact W 31393 179; exact W 31849 41; exact W 31513 419
  exact W 23371 1427; exact W 32533 599; exact W 31771 41; exact W 31849 29; exact W 31723 107; exact W 31321 617; exact W 31513 71; exact W 32119 179
  exact W 31513 107; exact W 31729 71; exact W 31729 107; exact W 31513 431; exact W 31771 29; exact W 32143 197; exact W 31543 101; exact W 31771 59
  exact W 27691 2129; exact W 31849 101; exact W 31849 17; exact W 32059 107; exact W 29389 641; exact W 31543 137; exact W 31393 281; exact W 31849 107
  exact W 30271 281; exact W 32029 71; exact W 31723 59; exact W 31513 149; exact W 31123 419; exact W 31771 191; exact W 31321 107; exact W 32143 179
  exact W 31849 29; exact W 31393 191; exact W 31849 59; exact W 31771 197; exact W 31723 41; exact W 32029 59; exact W 31543 107; exact W 31849 41
  exact W 31771 101; exact W 31543 431; exact W 31729 41; exact W 32323 347; exact W 30853 281; exact W 30271 569; exact W 30841 569; exact W 31321 659
  exact W 28279 617; exact W 32119 137; exact W 30139 461; exact W 31771 71; exact W 31771 107; exact W 31849 137; exact W 30841 191; exact W 32029 41
  exact W 31393 149; exact W 31543 149; exact W 31849 71; exact W 31723 269; exact W 30559 239; exact W 32143 149; exact W 30871 281; exact W 31153 281
  exact W 31723 137; exact W 31849 149; exact W 31393 101; exact W 32029 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b20 : ∀ n : ℕ, 32001 ≤ n → n ≤ 32100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 28573 857; exact W 31321 227; exact W 31729 137; exact W 31723 281; exact W 31183 137; exact W 32143 137; exact W 31771 59; exact W 22111 3299
  exact W 30871 569; exact W 31771 239; exact W 28309 617; exact W 32029 17; exact W 31849 41; exact W 31081 311; exact W 31393 311; exact W 30139 1877
  exact W 31771 41; exact W 32029 11; exact W 27943 1019; exact W 27739 1427; exact W 31723 149; exact W 30871 1151; exact W 31849 29; exact W 32029 5
  exact W 29389 659; exact W 31849 59; exact W 31729 149; exact W 31849 179; exact W 28183 641; exact W 32059 29; exact W 31123 227; exact W 31729 101
  exact W 30391 821; exact W 32029 5; exact W 31393 107; exact W 32143 107; exact W 31321 179; exact W 32029 3; exact W 32029 5; exact W 32029 11
  exact W 22039 1667; exact W 32059 17; exact W 27919 1031; exact W 32029 5; exact W 31771 137; exact W 32029 17; exact W 32029 3; exact W 32059 11
  exact W 32029 5; exact W 31729 107; exact W 32029 11; exact W 31771 281; exact W 30871 197; exact W 32059 5; exact W 31771 71; exact W 31249 269
  exact W 28663 1697; exact W 32029 29; exact W 32029 5; exact W 32119 59; exact W 31513 137; exact W 32029 11; exact W 32029 17; exact W 32059 5
  exact W 28111 659; exact W 32413 347; exact W 30391 419; exact W 32059 3; exact W 32059 5; exact W 32059 11; exact W 31249 137; exact W 32143 71
  exact W 32029 11; exact W 32059 5; exact W 31513 281; exact W 32059 17; exact W 32059 3; exact W 32119 41; exact W 32059 5; exact W 32029 17
  exact W 32059 11; exact W 31771 311; exact W 31729 59; exact W 32143 59; exact W 31849 59; exact W 31513 191; exact W 32029 29; exact W 32059 29
  exact W 32059 5; exact W 32119 29; exact W 31543 137; exact W 32059 11; exact W 32059 17; exact W 30013 2081; exact W 32029 11; exact W 32323 227
  exact W 32029 17; exact W 30841 419; exact W 27481 2309; exact W 32059 41

open OMA OMA.S_oeis_a219157 in
theorem OMA.b21 : ∀ n : ℕ, 32101 ≤ n → n ≤ 32200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 23539 1427; exact W 32119 17; exact W 32059 11; exact W 31513 197; exact W 31723 191; exact W 31249 857; exact W 30493 269; exact W 32119 11
  exact W 31513 149; exact W 32059 17; exact W 32029 41; exact W 31543 569; exact W 28411 617; exact W 32119 5; exact W 30871 311; exact W 32029 29
  exact W 32059 29; exact W 32059 59; exact W 31513 101; exact W 32191 71; exact W 21493 2657; exact W 31081 347; exact W 31849 137; exact W 32119 5
  exact W 32059 11; exact W 32143 17; exact W 32059 17; exact W 32119 3; exact W 32119 5; exact W 32119 11; exact W 32029 17; exact W 32143 11
  exact W 31849 71; exact W 32119 5; exact W 31513 311; exact W 32119 17; exact W 32119 3; exact W 32143 5; exact W 32119 5; exact W 31729 137
  exact W 32119 11; exact W 31723 419; exact W 31321 137; exact W 32323 179; exact W 32029 29; exact W 32059 29; exact W 32029 59; exact W 32143 5
  exact W 32119 5; exact W 32191 41; exact W 31723 107; exact W 32143 3; exact W 32143 5; exact W 32143 11; exact W 31729 71; exact W 34033 1877
  exact W 31729 107; exact W 32143 5; exact W 31321 419; exact W 32143 17; exact W 32143 3; exact W 32191 29; exact W 32143 5; exact W 31321 281
  exact W 32143 11; exact W 32059 107; exact W 29401 461; exact W 33619 1451; exact W 30493 419; exact W 32119 17; exact W 32029 71; exact W 32143 29
  exact W 32143 5; exact W 32191 17; exact W 32059 29; exact W 32143 11; exact W 32143 17; exact W 32119 59; exact W 30493 281; exact W 32191 11
  exact W 31393 197; exact W 32059 41; exact W 31729 227; exact W 32143 41; exact W 32119 11; exact W 32191 5; exact W 32143 11; exact W 30391 599
  exact W 30871 659; exact W 32119 71; exact W 23629 1427; exact W 32299 107; exact W 32029 41; exact W 32143 17; exact W 31153 521; exact W 32191 5
  exact W 31771 71; exact W 32299 101; exact W 31771 107; exact W 32191 3

open OMA OMA.S_oeis_a219157 in
theorem OMA.b22 : ∀ n : ℕ, 32201 ≤ n → n ≤ 32300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32191 5; exact W 32191 11; exact W 32029 29; exact W 32443 239; exact W 31249 239; exact W 32191 5; exact W 31849 179; exact W 32191 17
  exact W 32191 3; exact W 33829 1619; exact W 32191 5; exact W 29569 881; exact W 32191 11; exact W 32143 71; exact W 31393 137; exact W 32323 107
  exact W 30493 431; exact W 31771 149; exact W 31081 569; exact W 32191 29; exact W 32191 5; exact W 32323 101; exact W 32059 41; exact W 32191 11
  exact W 32191 17; exact W 32119 107; exact W 31153 179; exact W 32299 71; exact W 31513 179; exact W 32143 29; exact W 32029 101; exact W 32191 41
  exact W 32059 29; exact W 32371 137; exact W 32191 11; exact W 32059 59; exact W 32119 59; exact W 32059 179; exact W 26953 881; exact W 32299 59
  exact W 30853 347; exact W 32191 17; exact W 32029 107; exact W 32143 101; exact W 32143 17; exact W 32443 197; exact W 31123 281; exact W 30271 659
  exact W 32191 29; exact W 32191 59; exact W 28549 617; exact W 32323 71; exact W 31849 101; exact W 31321 311; exact W 31393 431; exact W 32119 137
  exact W 32191 11; exact W 32299 41; exact W 32191 17; exact W 31849 137; exact W 32143 59; exact W 32191 71; exact W 31081 197; exact W 32323 59
  exact W 32029 59; exact W 32143 41; exact W 31729 269; exact W 32119 149; exact W 31123 191; exact W 32299 29; exact W 31723 137; exact W 32059 71
  exact W 32191 41; exact W 31393 881; exact W 32029 41; exact W 32413 137; exact W 31849 107; exact W 32191 29; exact W 31081 599; exact W 32143 137
  exact W 22639 1607; exact W 32299 17; exact W 32119 41; exact W 27283 1667; exact W 32143 71; exact W 32059 227; exact W 31393 149; exact W 32299 11
  exact W 30013 569; exact W 31249 347; exact W 31729 281; exact W 32191 101; exact W 32191 17; exact W 32299 5; exact W 32059 59; exact W 32119 59
  exact W 25579 3359; exact W 32191 107; exact W 31153 191; exact W 32371 71

open OMA OMA.S_oeis_a219157 in
theorem OMA.b23 : ∀ n : ℕ, 32301 ≤ n → n ≤ 32400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31513 197; exact W 31729 191; exact W 32029 137; exact W 32299 5; exact W 32059 41; exact W 32323 17; exact W 32191 29; exact W 32299 3
  exact W 32299 5; exact W 32299 11; exact W 21589 1787; exact W 32323 11; exact W 32029 71; exact W 32299 5; exact W 31393 461; exact W 32299 17
  exact W 32299 3; exact W 32323 5; exact W 32299 5; exact W 32143 59; exact W 32299 11; exact W 32143 179; exact W 31249 179; exact W 32563 239
  exact W 31729 149; exact W 31393 311; exact W 32029 149; exact W 32323 5; exact W 32299 5; exact W 32371 41; exact W 31543 197; exact W 32323 3
  exact W 32323 5; exact W 32323 11; exact W 31729 101; exact W 32443 107; exact W 30493 461; exact W 32323 5; exact W 29881 1229; exact W 32323 17
  exact W 32323 3; exact W 32371 29; exact W 32323 5; exact W 31771 191; exact W 32323 11; exact W 32119 227; exact W 29761 431; exact W 33829 1481
  exact W 31393 239; exact W 32299 17; exact W 31729 311; exact W 32323 29; exact W 32323 5; exact W 32371 17; exact W 32191 41; exact W 32323 11
  exact W 32323 17; exact W 32299 59; exact W 30493 311; exact W 32371 11; exact W 25933 1607; exact W 32059 101; exact W 31321 521; exact W 32323 41
  exact W 32299 11; exact W 32371 5; exact W 32323 11; exact W 32191 59; exact W 30271 1049; exact W 32299 71; exact W 31729 107; exact W 32413 41
  exact W 31249 281; exact W 32323 17; exact W 31513 431; exact W 32371 5; exact W 31771 101; exact W 33829 1451; exact W 32143 59; exact W 32371 3
  exact W 32371 5; exact W 32371 11; exact W 32029 59; exact W 32413 29; exact W 28309 1019; exact W 32371 5; exact W 32029 179; exact W 32371 17
  exact W 32371 3; exact W 32911 521; exact W 32371 5; exact W 30469 641; exact W 32371 11; exact W 32323 71; exact W 31321 179; exact W 32413 17
  exact W 31849 137; exact W 27541 1619; exact W 31081 659; exact W 32371 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b24 : ∀ n : ℕ, 32401 ≤ n → n ≤ 32500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32371 5; exact W 32413 11; exact W 32119 71; exact W 32371 11; exact W 32371 17; exact W 32299 107; exact W 31513 149; exact W 32413 5
  exact W 30013 599; exact W 32323 29; exact W 32029 191; exact W 32371 41; exact W 32059 59; exact W 32443 29; exact W 32371 11; exact W 31123 431
  exact W 32299 59; exact W 32413 5; exact W 28573 641; exact W 32611 191; exact W 31513 227; exact W 32413 3; exact W 32413 5; exact W 32413 11
  exact W 32323 17; exact W 32443 17; exact W 32191 59; exact W 32413 5; exact W 32371 29; exact W 32413 17; exact W 32413 3; exact W 32443 11
  exact W 32413 5; exact W 31393 347; exact W 32413 11; exact W 32299 137; exact W 32371 11; exact W 32443 5; exact W 32371 17; exact W 32119 107
  exact W 32323 59; exact W 32413 29; exact W 32413 5; exact W 34471 2027; exact W 31849 149; exact W 32413 11; exact W 32413 17; exact W 32443 5
  exact W 26263 1031; exact W 32719 269; exact W 31543 227; exact W 32443 3; exact W 32443 5; exact W 32443 11; exact W 32029 71; exact W 32563 107
  exact W 32413 11; exact W 32443 5; exact W 31321 569; exact W 32443 17; exact W 32443 3; exact W 32533 71; exact W 32443 5; exact W 32413 17
  exact W 32443 11; exact W 32119 347; exact W 31393 179; exact W 33289 821; exact W 31513 239; exact W 32059 137; exact W 32413 29; exact W 32443 29
  exact W 32443 5; exact W 32533 59; exact W 32191 71; exact W 32443 11; exact W 32443 17; exact W 32371 107; exact W 32413 11; exact W 32719 239
  exact W 32413 17; exact W 30559 641; exact W 32029 227; exact W 32443 41; exact W 32059 71; exact W 32833 347; exact W 32443 11; exact W 31771 239
  exact W 32371 59; exact W 32299 191; exact W 31849 107; exact W 32533 41; exact W 31729 191; exact W 32443 17; exact W 32413 41; exact W 32299 197
  exact W 32323 29; exact W 33589 1091; exact W 31543 239; exact W 32413 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b25 : ∀ n : ℕ, 32501 ≤ n → n ≤ 32600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32443 29; exact W 32443 59; exact W 31321 197; exact W 32533 29; exact W 28309 1049; exact W 32059 149; exact W 32029 239; exact W 32371 137
  exact W 32443 11; exact W 32611 101; exact W 32443 17; exact W 32299 71; exact W 32371 71; exact W 32443 71; exact W 32413 17; exact W 32533 17
  exact W 31729 197; exact W 30091 809; exact W 31321 599; exact W 32413 107; exact W 20359 2027; exact W 32533 11; exact W 32119 101; exact W 29881 881
  exact W 32443 41; exact W 32299 227; exact W 30841 281; exact W 32533 5; exact W 32413 29; exact W 32443 29; exact W 32413 59; exact W 31723 809
  exact W 20551 1997; exact W 32563 29; exact W 32371 41; exact W 32413 41; exact W 32323 107; exact W 32533 5; exact W 31393 191; exact W 32611 71
  exact W 31153 347; exact W 32533 3; exact W 32533 5; exact W 32533 11; exact W 32443 17; exact W 32563 17; exact W 32143 101; exact W 32533 5
  exact W 32191 179; exact W 32533 17; exact W 32533 3; exact W 32563 11; exact W 32533 5; exact W 32143 137; exact W 32533 11; exact W 31729 827
  exact W 31123 239; exact W 32563 5; exact W 32443 29; exact W 30853 569; exact W 32443 59; exact W 32533 29; exact W 32533 5; exact W 32803 239
  exact W 31849 179; exact W 32533 11; exact W 32533 17; exact W 32563 5; exact W 32323 41; exact W 32611 41; exact W 32143 107; exact W 32563 3
  exact W 32563 5; exact W 32563 11; exact W 31393 197; exact W 32803 227; exact W 32533 11; exact W 32563 5; exact W 27481 2549; exact W 32563 17
  exact W 32563 3; exact W 32611 29; exact W 32563 5; exact W 32533 17; exact W 32563 11; exact W 31729 857; exact W 32413 29; exact W 33619 1031
  exact W 31513 269; exact W 32413 59; exact W 32533 29; exact W 32563 29; exact W 32563 5; exact W 32611 17; exact W 32191 101; exact W 32563 11
  exact W 32563 17; exact W 32371 227; exact W 32533 11; exact W 32611 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b26 : ∀ n : ℕ, 32601 ≤ n → n ≤ 32700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32533 17; exact W 32299 101; exact W 31321 641; exact W 32563 41; exact W 30091 419; exact W 32611 5; exact W 32563 11; exact W 27751 1619
  exact W 31771 419; exact W 32413 197; exact W 31249 227; exact W 32719 107; exact W 31849 191; exact W 32563 17; exact W 32533 41; exact W 32611 5
  exact W 32443 29; exact W 32719 101; exact W 32191 107; exact W 32611 3; exact W 32611 5; exact W 32611 11; exact W 31729 149; exact W 32803 179
  exact W 32029 149; exact W 32611 5; exact W 32413 107; exact W 32611 17; exact W 32611 3; exact W 32911 281; exact W 32611 5; exact W 32059 191
  exact W 32611 11; exact W 32563 71; exact W 32533 17; exact W 32833 197; exact W 31849 197; exact W 32191 149; exact W 31321 659; exact W 32611 29
  exact W 32611 5; exact W 32833 191; exact W 30559 521; exact W 32611 11; exact W 32611 17; exact W 32299 347; exact W 29881 461; exact W 32719 71
  exact W 32533 29; exact W 32563 29; exact W 32533 59; exact W 32611 41; exact W 32299 59; exact W 32803 149; exact W 32611 11; exact W 32533 41
  exact W 32443 107; exact W 32059 599; exact W 32413 41; exact W 32719 59; exact W 26953 1427; exact W 32611 17; exact W 29761 1451; exact W 32563 101
  exact W 32563 17; exact W 32803 137; exact W 32119 137; exact W 30871 599; exact W 32611 29; exact W 32611 59; exact W 32029 107; exact W 32911 239
  exact W 29389 821; exact W 32371 101; exact W 32533 71; exact W 32059 617; exact W 32611 11; exact W 32719 41; exact W 32611 17; exact W 32143 179
  exact W 32563 59; exact W 32611 71; exact W 31321 227; exact W 32833 149; exact W 31729 239; exact W 32563 41; exact W 32413 137; exact W 32119 569
  exact W 32443 41; exact W 32719 29; exact W 32143 137; exact W 32371 107; exact W 32611 41; exact W 32413 281; exact W 31513 197; exact W 32803 107
  exact W 32533 41; exact W 32611 29; exact W 31081 809; exact W 32563 137

open OMA OMA.S_oeis_a219157 in
theorem OMA.b27 : ∀ n : ℕ, 32701 ≤ n → n ≤ 32800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32059 107; exact W 32719 17; exact W 32299 101; exact W 31771 311; exact W 32563 71; exact W 31849 857; exact W 32533 29; exact W 32719 11
  exact W 31321 347; exact W 32533 59; exact W 32413 149; exact W 32611 101; exact W 32611 17; exact W 32719 5; exact W 32119 149; exact W 32413 101
  exact W 32443 137; exact W 32611 107; exact W 30853 311; exact W 32911 191; exact W 25933 1697; exact W 30871 617; exact W 32029 347; exact W 32719 5
  exact W 32371 59; exact W 32833 107; exact W 32611 29; exact W 32719 3; exact W 32719 5; exact W 32719 11; exact W 20749 1997; exact W 32803 71
  exact W 29209 881; exact W 32719 5; exact W 32533 101; exact W 32719 17; exact W 32719 3; exact W 33619 881; exact W 32719 5; exact W 32563 59
  exact W 32719 11; exact W 32563 179; exact W 31849 149; exact W 32803 59; exact W 32029 179; exact W 32533 71; exact W 32533 107; exact W 32719 29
  exact W 32719 5; exact W 32941 191; exact W 32323 107; exact W 32719 11; exact W 32719 17; exact W 32563 191; exact W 31393 227; exact W 34033 1277
  exact W 31849 227; exact W 22861 3299; exact W 22741 5009; exact W 32719 41; exact W 32119 107; exact W 32803 41; exact W 32719 11; exact W 32443 107
  exact W 32563 101; exact W 29209 3557; exact W 32413 59; exact W 33289 521; exact W 32533 59; exact W 32719 17; exact W 32413 179; exact W 32533 239
  exact W 27919 809; exact W 32803 29; exact W 32611 41; exact W 32563 71; exact W 32719 29; exact W 32719 59; exact W 32533 41; exact W 32971 191
  exact W 31393 347; exact W 32371 137; exact W 29881 1451; exact W 32323 461; exact W 32719 11; exact W 32803 17; exact W 32719 17; exact W 32611 59
  exact W 28111 2339; exact W 32719 71; exact W 20809 1997; exact W 32803 11; exact W 32029 191; exact W 30871 641; exact W 32413 191; exact W 30559 2237
  exact W 32443 59; exact W 32803 5; exact W 32563 59; exact W 32119 227

open OMA OMA.S_oeis_a219157 in
theorem OMA.b28 : ∀ n : ℕ, 32801 ≤ n → n ≤ 32900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32719 41; exact W 32611 191; exact W 31729 179; exact W 32833 29; exact W 31849 239; exact W 32719 29; exact W 32533 137; exact W 32803 5
  exact W 32563 41; exact W 32911 101; exact W 26863 1487; exact W 32803 3; exact W 32803 5; exact W 32803 11; exact W 29401 569; exact W 32833 17
  exact W 32533 71; exact W 32803 5; exact W 27241 2789; exact W 32803 17; exact W 32803 3; exact W 32833 11; exact W 32803 5; exact W 32611 71
  exact W 32803 11; exact W 32719 107; exact W 31393 239; exact W 32833 5; exact W 31153 419; exact W 31123 569; exact W 32533 149; exact W 32803 29
  exact W 32803 5; exact W 32941 107; exact W 32719 29; exact W 32803 11; exact W 32803 17; exact W 32833 5; exact W 32413 71; exact W 32911 71
  exact W 32413 107; exact W 32833 3; exact W 32833 5; exact W 32833 11; exact W 31771 179; exact W 33073 227; exact W 32803 11; exact W 32833 5
  exact W 32371 239; exact W 32833 17; exact W 32833 3; exact W 32911 59; exact W 32833 5; exact W 32803 17; exact W 32833 11; exact W 32719 137
  exact W 32611 41; exact W 33289 431; exact W 32143 179; exact W 32413 149; exact W 32803 29; exact W 32833 29; exact W 32833 5; exact W 32971 107
  exact W 30469 599; exact W 32833 11; exact W 32833 17; exact W 32719 149; exact W 32803 11; exact W 32911 41; exact W 32803 17; exact W 32299 191
  exact W 30271 1301; exact W 32833 41; exact W 31729 191; exact W 33073 197; exact W 32833 11; exact W 31081 599; exact W 30841 1019; exact W 32611 269
  exact W 32059 137; exact W 32911 29; exact W 32719 41; exact W 32833 17; exact W 32803 41; exact W 32059 827; exact W 32533 59; exact W 33349 461
  exact W 30493 599; exact W 32803 29; exact W 32833 29; exact W 32833 59; exact W 32719 29; exact W 32911 17; exact W 32611 71; exact W 32719 59
  exact W 32443 227; exact W 32719 179; exact W 32833 11; exact W 32911 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b29 : ∀ n : ℕ, 32901 ≤ n → n ≤ 33000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32833 17; exact W 32059 281; exact W 31249 827; exact W 32833 71; exact W 32803 17; exact W 32911 5; exact W 32191 179; exact W 32371 179
  exact W 32611 149; exact W 32803 107; exact W 31729 197; exact W 32941 29; exact W 29389 881; exact W 32611 101; exact W 32833 41; exact W 32911 5
  exact W 32563 59; exact W 33349 431; exact W 32803 29; exact W 32911 3; exact W 32911 5; exact W 32911 11; exact W 32029 149; exact W 32941 17
  exact W 31849 269; exact W 32911 5; exact W 32533 197; exact W 32911 17; exact W 32911 3; exact W 32941 11; exact W 32911 5; exact W 32719 71
  exact W 32911 11; exact W 32833 101; exact W 32833 17; exact W 32941 5; exact W 32533 101; exact W 29881 1019; exact W 31321 809; exact W 32911 29
  exact W 32911 5; exact W 32971 29; exact W 27739 1301; exact W 32911 11; exact W 32911 17; exact W 32941 5; exact W 31513 239; exact W 33589 641
  exact W 32833 29; exact W 32941 3; exact W 32941 5; exact W 32941 11; exact W 32059 149; exact W 32971 17; exact W 32911 11; exact W 32941 5
  exact W 32563 197; exact W 32941 17; exact W 32941 3; exact W 32971 11; exact W 32941 5; exact W 32911 17; exact W 32941 11; exact W 32533 431
  exact W 32719 41; exact W 32971 5; exact W 32803 41; exact W 28111 1619; exact W 32911 29; exact W 32941 29; exact W 32941 5; exact W 33073 101
  exact W 31849 281; exact W 32941 11; exact W 32941 17; exact W 32971 5; exact W 32911 11; exact W 33289 311; exact W 32911 17; exact W 32971 3
  exact W 32971 5; exact W 32971 11; exact W 30469 419; exact W 33181 197; exact W 32941 11; exact W 32971 5; exact W 32533 227; exact W 32971 17
  exact W 32971 3; exact W 33181 191; exact W 32971 5; exact W 32941 17; exact W 32971 11; exact W 32803 191; exact W 31849 191; exact W 35083 2087
  exact W 32833 41; exact W 32911 29; exact W 32941 29; exact W 32971 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b30 : ∀ n : ℕ, 33001 ≤ n → n ≤ 33100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32971 5; exact W 33073 71; exact W 32719 71; exact W 32971 11; exact W 32971 17; exact W 31729 1277; exact W 32941 11; exact W 33289 281
  exact W 32941 17; exact W 32833 59; exact W 32533 239; exact W 32971 41; exact W 32911 17; exact W 33073 59; exact W 32971 11; exact W 32803 71
  exact W 32803 107; exact W 32911 107; exact W 32413 101; exact W 33289 269; exact W 25033 1997; exact W 32971 17; exact W 32941 41; exact W 32833 191
  exact W 28099 821; exact W 34303 1277; exact W 32911 29; exact W 32941 29; exact W 32971 29; exact W 32971 59; exact W 31849 197; exact W 33073 41
  exact W 30469 641; exact W 32911 41; exact W 32833 101; exact W 31249 1787; exact W 32971 11; exact W 33349 311; exact W 32971 17; exact W 32719 107
  exact W 32563 239; exact W 32971 71; exact W 32941 17; exact W 33073 29; exact W 31321 431; exact W 32833 71; exact W 32833 107; exact W 32941 107
  exact W 32803 41; exact W 33151 101; exact W 32143 227; exact W 32371 227; exact W 32971 41; exact W 32533 521; exact W 32413 107; exact W 33073 17
  exact W 32941 29; exact W 32971 29; exact W 32941 59; exact W 32911 149; exact W 28099 827; exact W 33073 11; exact W 32299 191; exact W 32941 41
  exact W 32611 227; exact W 32719 347; exact W 26953 1019; exact W 33073 5; exact W 32833 59; exact W 32533 179; exact W 32533 269; exact W 32971 101
  exact W 32971 17; exact W 33181 107; exact W 32911 41; exact W 32143 311; exact W 32803 137; exact W 33073 5; exact W 32833 41; exact W 33151 71
  exact W 32533 137; exact W 33073 3; exact W 33073 5; exact W 33073 11; exact W 32911 29; exact W 34513 1427; exact W 32971 29; exact W 33073 5
  exact W 32971 59; exact W 33073 17; exact W 33073 3; exact W 33151 59; exact W 33073 5; exact W 32971 41; exact W 33073 11; exact W 29569 3527
  exact W 26731 1061; exact W 33289 191; exact W 32191 227; exact W 32563 179

open OMA OMA.S_oeis_a219157 in
theorem OMA.b31 : ∀ n : ℕ, 33101 ≤ n → n ≤ 33200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32803 149; exact W 33073 29; exact W 33073 5; exact W 33331 227; exact W 32941 41; exact W 33073 11; exact W 33073 17; exact W 32971 137
  exact W 28183 821; exact W 33151 41; exact W 32563 137; exact W 31729 461; exact W 32971 71; exact W 33073 41; exact W 32941 29; exact W 35803 2687
  exact W 33073 11; exact W 32941 59; exact W 31081 1019; exact W 32971 149; exact W 32299 137; exact W 33151 29; exact W 32719 101; exact W 33073 17
  exact W 32911 107; exact W 32299 827; exact W 31513 269; exact W 33589 461; exact W 32533 149; exact W 32719 137; exact W 33073 29; exact W 33073 59
  exact W 32059 179; exact W 33151 17; exact W 32971 41; exact W 32833 101; exact W 32443 347; exact W 32941 197; exact W 33073 11; exact W 33151 11
  exact W 33073 17; exact W 32299 281; exact W 32941 101; exact W 33073 71; exact W 32971 29; exact W 33151 5; exact W 32911 59; exact W 32971 59
  exact W 32611 269; exact W 32971 179; exact W 17209 2657; exact W 33181 29; exact W 32029 281; exact W 32941 71; exact W 33073 41; exact W 33151 5
  exact W 32911 41; exact W 33349 191; exact W 32611 137; exact W 33151 3; exact W 33151 5; exact W 33151 11; exact W 31729 239; exact W 33181 17
  exact W 31321 461; exact W 33151 5; exact W 32029 569; exact W 33151 17; exact W 33151 3; exact W 33181 11; exact W 33151 5; exact W 31321 617
  exact W 33151 11; exact W 33073 101; exact W 33073 17; exact W 33181 5; exact W 32941 59; exact W 32371 269; exact W 31081 1049; exact W 33151 29
  exact W 33151 5; exact W 33289 107; exact W 32059 281; exact W 33151 11; exact W 33151 17; exact W 33181 5; exact W 32941 41; exact W 33289 101
  exact W 33073 29; exact W 33181 3; exact W 33181 5; exact W 33181 11; exact W 32371 137; exact W 33331 137; exact W 33151 11; exact W 33181 5
  exact W 32803 197; exact W 33181 17; exact W 33181 3; exact W 33349 149

open OMA OMA.S_oeis_a219157 in
theorem OMA.b32 : ∀ n : ℕ, 33201 ≤ n → n ≤ 33300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 33181 5; exact W 33151 17; exact W 33181 11; exact W 32563 641; exact W 32563 107; exact W 34033 827; exact W 32971 59; exact W 28351 1619
  exact W 33151 29; exact W 33181 29; exact W 33181 5; exact W 33349 137; exact W 27409 1451; exact W 33181 11; exact W 33181 17; exact W 31729 1487
  exact W 33151 11; exact W 33289 71; exact W 33151 17; exact W 32413 269; exact W 32299 461; exact W 33181 41; exact W 27109 1019; exact W 33331 107
  exact W 33181 11; exact W 31249 659; exact W 32833 197; exact W 32611 617; exact W 32803 71; exact W 33289 59; exact W 32803 107; exact W 33181 17
  exact W 33151 41; exact W 32803 431; exact W 32413 137; exact W 34513 1277; exact W 33073 41; exact W 33151 29; exact W 33181 29; exact W 33181 59
  exact W 32059 197; exact W 33349 107; exact W 32119 281; exact W 32941 101; exact W 32971 137; exact W 31249 1997; exact W 33181 11; exact W 33289 41
  exact W 33181 17; exact W 33073 59; exact W 32413 419; exact W 33181 71; exact W 33151 17; exact W 33601 347; exact W 32971 71; exact W 32719 179
  exact W 32803 227; exact W 33151 107; exact W 32833 71; exact W 33289 29; exact W 32833 107; exact W 32941 107; exact W 33181 41; exact W 33073 191
  exact W 32911 59; exact W 34963 1697; exact W 33151 29; exact W 33181 29; exact W 33151 59; exact W 33073 197; exact W 29569 617; exact W 33289 17
  exact W 32029 311; exact W 33151 41; exact W 33073 101; exact W 31849 1427; exact W 28351 821; exact W 33289 11; exact W 32563 179; exact W 32833 149
  exact W 32803 239; exact W 33181 101; exact W 33181 17; exact W 33289 5; exact W 29761 881; exact W 33073 71; exact W 33073 107; exact W 33181 107
  exact W 32143 191; exact W 33331 41; exact W 28183 1277; exact W 32971 107; exact W 33151 71; exact W 33289 5; exact W 32941 59; exact W 34963 1667
  exact W 33181 29; exact W 33289 3; exact W 33289 5; exact W 33289 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b33 : ∀ n : ℕ, 33301 ≤ n → n ≤ 33400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32119 197; exact W 33331 29; exact W 32059 311; exact W 33289 5; exact W 32911 197; exact W 33289 17; exact W 33289 3; exact W 33349 41
  exact W 33289 5; exact W 32719 197; exact W 33289 11; exact W 33073 239; exact W 28351 827; exact W 33331 17; exact W 33151 41; exact W 32059 419
  exact W 32119 599; exact W 33289 29; exact W 33289 5; exact W 33331 11; exact W 32533 197; exact W 33289 11; exact W 33289 17; exact W 32803 521
  exact W 33151 29; exact W 33331 5; exact W 32611 179; exact W 33151 59; exact W 32971 179; exact W 33289 41; exact W 31249 347; exact W 33349 17
  exact W 33289 11; exact W 31771 521; exact W 32941 197; exact W 33331 5; exact W 32911 71; exact W 33349 11; exact W 32911 107; exact W 33331 3
  exact W 33331 5; exact W 33331 11; exact W 31729 269; exact W 33349 5; exact W 33181 41; exact W 33331 5; exact W 33289 29; exact W 33331 17
  exact W 33331 3; exact W 33589 239; exact W 33331 5; exact W 32941 137; exact W 33331 11; exact W 33349 5; exact W 33289 11; exact W 34213 857
  exact W 33289 17; exact W 33349 3; exact W 33349 5; exact W 33349 11; exact W 33331 5; exact W 33589 227; exact W 32119 311; exact W 33349 5
  exact W 33331 17; exact W 33349 17; exact W 33349 3; exact W 33829 461; exact W 33349 5; exact W 32833 179; exact W 33349 11; exact W 33331 41
  exact W 32299 179; exact W 33601 227; exact W 33331 11; exact W 33289 29; exact W 32143 617; exact W 33349 29; exact W 33349 5; exact W 33619 239
  exact W 32833 137; exact W 33349 11; exact W 33349 17; exact W 33073 311; exact W 32563 137; exact W 34213 827; exact W 33151 59; exact W 32941 149
  exact W 33331 29; exact W 33349 41; exact W 33289 17; exact W 33589 197; exact W 33349 11; exact W 33181 71; exact W 33181 107; exact W 33289 107
  exact W 33331 11; exact W 33589 191; exact W 33331 17; exact W 33349 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b34 : ∀ n : ℕ, 33401 ≤ n → n ≤ 33500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32563 419; exact W 33331 71; exact W 31321 347; exact W 33601 197; exact W 33289 29; exact W 32833 191; exact W 33349 29; exact W 33349 59
  exact W 32803 101; exact W 33589 179; exact W 26263 1787; exact W 33289 41; exact W 33331 41; exact W 32533 881; exact W 33349 11; exact W 34033 617
  exact W 33349 17; exact W 33331 29; exact W 32941 239; exact W 33349 71; exact W 32059 227; exact W 33601 179; exact W 32299 281; exact W 32833 197
  exact W 33151 137; exact W 33289 137; exact W 33181 41; exact W 33619 191; exact W 32833 149; exact W 31723 569; exact W 33349 41; exact W 33331 101
  exact W 33331 17; exact W 34033 599; exact W 33151 71; exact W 33349 29; exact W 32299 569; exact W 33331 107; exact W 32833 101; exact W 33589 149
  exact W 32533 227; exact W 32059 461; exact W 31729 857; exact W 32803 641; exact W 32803 107; exact W 34303 857; exact W 33331 29; exact W 32911 179
  exact W 33331 59; exact W 33349 101; exact W 33349 17; exact W 33589 137; exact W 33289 41; exact W 33331 41; exact W 33181 137; exact W 33349 107
  exact W 32563 149; exact W 33769 311; exact W 32911 137; exact W 28099 1787; exact W 32323 569; exact W 33181 281; exact W 33289 29; exact W 33601 137
  exact W 33349 29; exact W 33289 59; exact W 33349 59; exact W 33331 137; exact W 32323 191; exact W 33619 149; exact W 32563 227; exact W 33349 41
  exact W 33331 71; exact W 32833 641; exact W 32833 107; exact W 34303 827; exact W 33073 101; exact W 32941 179; exact W 33181 149; exact W 33331 149
  exact W 32299 197; exact W 33589 107; exact W 32719 191; exact W 33181 101; exact W 32563 461; exact W 33349 137; exact W 32413 179; exact W 33589 101
  exact W 32941 137; exact W 31513 659; exact W 33349 71; exact W 33181 311; exact W 32059 239; exact W 33601 107; exact W 33331 41; exact W 32563 311
  exact W 32803 347; exact W 33349 149; exact W 33073 71; exact W 33601 101

open OMA OMA.S_oeis_a219157 in
theorem OMA.b35 : ∀ n : ℕ, 33501 ≤ n → n ≤ 33600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 33073 107; exact W 33289 71; exact W 33289 107; exact W 33073 431; exact W 33331 29; exact W 35533 2027; exact W 32911 149; exact W 33331 59
  exact W 33151 179; exact W 33331 179; exact W 28549 827; exact W 33619 107; exact W 33349 41; exact W 32941 191; exact W 31393 1061; exact W 33289 227
  exact W 32911 101; exact W 33589 71; exact W 32971 137; exact W 33073 149; exact W 32323 599; exact W 33331 191; exact W 33349 29; exact W 33751 227
  exact W 33289 59; exact W 33349 59; exact W 33073 227; exact W 33349 179; exact W 23203 1721; exact W 33589 59; exact W 32143 347; exact W 32941 197
  exact W 33331 101; exact W 33073 461; exact W 33289 41; exact W 34963 1427; exact W 32941 149; exact W 30391 1049; exact W 33181 179; exact W 33349 191
  exact W 32719 137; exact W 33601 59; exact W 32299 311; exact W 33331 71; exact W 33331 107; exact W 33349 197; exact W 32941 101; exact W 33589 41
  exact W 32833 179; exact W 32833 239; exact W 33349 101; exact W 32911 641; exact W 32911 107; exact W 33751 197; exact W 33151 101; exact W 32299 419
  exact W 32719 419; exact W 33331 227; exact W 32413 191; exact W 33589 29; exact W 26893 1667; exact W 33349 71; exact W 33349 107; exact W 32533 1031
  exact W 28279 881; exact W 34843 1277; exact W 33331 59; exact W 31771 599; exact W 32371 599; exact W 33331 239; exact W 21589 1997; exact W 33589 17
  exact W 33289 71; exact W 32533 347; exact W 33181 197; exact W 33349 227; exact W 33331 41; exact W 33589 11; exact W 33151 107; exact W 32323 419
  exact W 32719 431; exact W 33151 431; exact W 32941 107; exact W 33589 5; exact W 33349 59; exact W 31123 821; exact W 33289 149; exact W 33349 239
  exact W 32443 191; exact W 33601 11; exact W 32803 197; exact W 33289 101; exact W 32971 311; exact W 33589 5; exact W 33349 41; exact W 33601 5
  exact W 32833 191; exact W 33589 3; exact W 33589 5; exact W 33589 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b36 : ∀ n : ℕ, 33601 ≤ n → n ≤ 33700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 17659 2657; exact W 33619 17; exact W 18919 3671; exact W 33589 5; exact W 33331 137; exact W 33601 5; exact W 33589 3; exact W 33619 11
  exact W 33589 5; exact W 33601 3; exact W 33601 5; exact W 33601 11; exact W 32971 107; exact W 33619 5; exact W 33331 71; exact W 33601 5
  exact W 32299 659; exact W 33601 17; exact W 33601 3; exact W 33769 149; exact W 33601 5; exact W 33589 11; exact W 33601 11; exact W 33619 5
  exact W 32803 137; exact W 35053 1427; exact W 32911 179; exact W 33619 3; exact W 33619 5; exact W 33619 11; exact W 33601 5; exact W 33769 137
  exact W 33589 11; exact W 33619 5; exact W 33601 17; exact W 33619 17; exact W 33619 3; exact W 33829 191; exact W 33619 5; exact W 33589 17
  exact W 33619 11; exact W 33601 41; exact W 33289 59; exact W 33751 107; exact W 33601 11; exact W 33073 191; exact W 33589 29; exact W 33619 29
  exact W 33619 5; exact W 33751 101; exact W 31183 617; exact W 33619 11; exact W 33619 17; exact W 32833 821; exact W 33589 11; exact W 34513 857
  exact W 33589 17; exact W 32941 239; exact W 33601 29; exact W 33619 41; exact W 32299 227; exact W 33769 107; exact W 33619 11; exact W 33073 197
  exact W 32971 347; exact W 32059 1607; exact W 33601 11; exact W 33769 101; exact W 33601 17; exact W 33619 17; exact W 33589 41; exact W 33601 71
  exact W 32059 269; exact W 33811 137; exact W 32911 191; exact W 33589 29; exact W 33619 29; exact W 33619 59; exact W 33073 101; exact W 33751 71
  exact W 28573 1277; exact W 32299 461; exact W 33601 41; exact W 32803 881; exact W 33619 11; exact W 34033 347; exact W 33619 17; exact W 33601 29
  exact W 33331 179; exact W 33619 71; exact W 33589 17; exact W 33751 59; exact W 33289 101; exact W 31771 641; exact W 33073 311; exact W 33589 107
  exact W 32803 149; exact W 33769 71; exact W 33151 137; exact W 33289 137

open OMA OMA.S_oeis_a219157 in
theorem OMA.b37 : ∀ n : ℕ, 33701 ≤ n → n ≤ 33800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 33619 41; exact W 33601 101; exact W 33601 17; exact W 33811 107; exact W 33589 29; exact W 33619 29; exact W 33589 59; exact W 33601 107
  exact W 32563 191; exact W 33751 41; exact W 32803 227; exact W 33589 41; exact W 33331 191; exact W 33073 641; exact W 33289 71; exact W 35593 1877
  exact W 33601 29; exact W 33181 179; exact W 33601 59; exact W 33619 101; exact W 33619 17; exact W 33751 29; exact W 27919 1451; exact W 33601 41
  exact W 33331 197; exact W 33619 107; exact W 32833 149; exact W 33769 41; exact W 33181 137; exact W 31249 827; exact W 33589 71; exact W 33073 659
  exact W 32911 137; exact W 33751 17; exact W 33619 29; exact W 33289 149; exact W 33619 59; exact W 33601 137; exact W 31153 431; exact W 33751 11
  exact W 32833 227; exact W 33619 41; exact W 33601 71; exact W 32443 1301; exact W 32563 197; exact W 33751 5; exact W 33151 149; exact W 32941 269
  exact W 32911 419; exact W 33601 149; exact W 24109 1607; exact W 33769 17; exact W 33589 41; exact W 33181 191; exact W 32833 461; exact W 33751 5
  exact W 33331 71; exact W 33769 11; exact W 33331 107; exact W 33751 3; exact W 33751 5; exact W 33751 11; exact W 33589 29; exact W 33769 5
  exact W 33601 41; exact W 33751 5; exact W 33289 239; exact W 33751 17; exact W 33751 3; exact W 33811 41; exact W 33751 5; exact W 33181 197
  exact W 33751 11; exact W 33769 5; exact W 33601 29; exact W 35053 1277; exact W 33349 107; exact W 33769 3; exact W 33769 5; exact W 33769 11
  exact W 33751 5; exact W 33811 29; exact W 33619 41; exact W 33769 5; exact W 33751 17; exact W 33769 17; exact W 33769 3; exact W 33829 41
  exact W 33769 5; exact W 33073 239; exact W 33769 11; exact W 33751 41; exact W 33619 29; exact W 33811 17; exact W 33751 11; exact W 33619 59
  exact W 32563 617; exact W 33769 29; exact W 33769 5; exact W 33811 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b38 : ∀ n : ℕ, 33801 ≤ n → n ≤ 33900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32413 347; exact W 33769 11; exact W 33769 17; exact W 32323 1481; exact W 32911 149; exact W 33811 5; exact W 32563 311; exact W 26881 2309
  exact W 33751 29; exact W 33769 41; exact W 31729 347; exact W 33829 17; exact W 33769 11; exact W 33601 71; exact W 33601 107; exact W 33811 5
  exact W 33751 11; exact W 33829 11; exact W 33751 17; exact W 33811 3; exact W 33811 5; exact W 33811 11; exact W 33181 107; exact W 33829 5
  exact W 33589 59; exact W 33811 5; exact W 33769 29; exact W 33811 17; exact W 33811 3; exact W 34261 431; exact W 33811 5; exact W 33619 71
  exact W 33811 11; exact W 33829 5; exact W 33769 11; exact W 34033 197; exact W 33769 17; exact W 33829 3; exact W 33829 5; exact W 33829 11
  exact W 33811 5; exact W 34033 191; exact W 32719 281; exact W 33829 5; exact W 33811 17; exact W 33829 17; exact W 33829 3; exact W 34129 281
  exact W 33829 5; exact W 32143 569; exact W 33829 11; exact W 33811 41; exact W 33751 17; exact W 34033 179; exact W 33811 11; exact W 33769 29
  exact W 32719 569; exact W 33829 29; exact W 33829 5; exact W 34129 269; exact W 33073 197; exact W 33829 11; exact W 33829 17; exact W 32833 1031
  exact W 33619 41; exact W 34213 347; exact W 33751 29; exact W 33331 179; exact W 33811 29; exact W 33829 41; exact W 33769 17; exact W 34303 431
  exact W 33829 11; exact W 33751 41; exact W 33601 137; exact W 33769 107; exact W 33811 11; exact W 34159 281; exact W 33811 17; exact W 33829 17
  exact W 32563 659; exact W 33811 71; exact W 30469 569; exact W 34033 149; exact W 33769 29; exact W 33349 179; exact W 33829 29; exact W 33829 59
  exact W 31123 461; exact W 34129 239; exact W 28183 1427; exact W 33769 41; exact W 33811 41; exact W 33073 821; exact W 33829 11; exact W 34033 137
  exact W 33829 17; exact W 33811 29; exact W 33601 149; exact W 33829 71

open OMA OMA.S_oeis_a219157 in
theorem OMA.b39 : ∀ n : ℕ, 33901 ≤ n → n ≤ 34000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32719 197; exact W 34129 227; exact W 33619 71; exact W 33601 101; exact W 32191 857; exact W 33769 137; exact W 32833 179; exact W 34369 461
  exact W 32833 269; exact W 33589 107; exact W 33829 41; exact W 33811 101; exact W 33811 17; exact W 34261 347; exact W 33751 41; exact W 33829 29
  exact W 33619 149; exact W 33811 107; exact W 31153 461; exact W 34159 239; exact W 32533 347; exact W 33619 101; exact W 31321 1301; exact W 32833 1091
  exact W 33751 29; exact W 34033 107; exact W 33811 29; exact W 33751 59; exact W 33811 59; exact W 33829 101; exact W 33829 17; exact W 34033 101
  exact W 33769 41; exact W 33811 41; exact W 33073 431; exact W 33829 107; exact W 33331 101; exact W 34129 191; exact W 33151 197; exact W 33619 107
  exact W 32803 569; exact W 33751 191; exact W 33769 29; exact W 34213 269; exact W 33829 29; exact W 33769 59; exact W 33829 59; exact W 33811 137
  exact W 32803 191; exact W 34129 179; exact W 32563 347; exact W 33829 41; exact W 33811 71; exact W 33073 881; exact W 33601 59; exact W 34303 347
  exact W 32833 281; exact W 33151 269; exact W 33601 179; exact W 33811 149; exact W 22699 1877; exact W 34033 71; exact W 32719 311; exact W 33751 71
  exact W 33751 107; exact W 33829 137; exact W 33073 149; exact W 34159 191; exact W 33181 197; exact W 33289 227; exact W 33829 71; exact W 33331 641
  exact W 33619 59; exact W 34033 59; exact W 33811 41; exact W 32719 419; exact W 33619 179; exact W 33829 149; exact W 32833 191; exact W 34129 149
  exact W 33073 227; exact W 33769 71; exact W 33769 107; exact W 32833 1151; exact W 33811 29; exact W 34213 227; exact W 33751 59; exact W 33811 59
  exact W 33151 419; exact W 33811 179; exact W 33349 107; exact W 34033 41; exact W 33829 41; exact W 33151 281; exact W 33601 197; exact W 33769 227
  exact W 33751 41; exact W 35449 1451; exact W 32611 347; exact W 33589 137

open OMA OMA.S_oeis_a219157 in
theorem OMA.b40 : ∀ n : ℕ, 34001 ≤ n → n ≤ 34100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 33619 191; exact W 33811 191; exact W 33829 29; exact W 34033 29; exact W 33769 59; exact W 33829 59; exact W 31153 1427; exact W 33829 179
  exact W 32323 281; exact W 34159 149; exact W 31543 617; exact W 33601 137; exact W 33811 101; exact W 32563 1451; exact W 33769 41; exact W 34033 17
  exact W 33589 107; exact W 30871 1049; exact W 33181 419; exact W 33829 191; exact W 22039 1997; exact W 34033 11; exact W 33619 101; exact W 33811 71
  exact W 33811 107; exact W 33829 197; exact W 33601 71; exact W 34033 5; exact W 33601 107; exact W 33619 137; exact W 33829 101; exact W 33751 281
  exact W 27919 1019; exact W 34213 179; exact W 33751 71; exact W 33589 149; exact W 32803 617; exact W 34033 5; exact W 28753 881; exact W 34471 431
  exact W 26893 1787; exact W 34033 3; exact W 34033 5; exact W 34033 11; exact W 33619 71; exact W 35533 1487; exact W 33811 59; exact W 34033 5
  exact W 33751 149; exact W 34033 17; exact W 34033 3; exact W 34159 107; exact W 34033 5; exact W 33751 101; exact W 34033 11; exact W 33829 227
  exact W 33811 41; exact W 34129 71; exact W 33151 227; exact W 32803 419; exact W 32443 809; exact W 34033 29; exact W 34033 5; exact W 34213 149
  exact W 33829 59; exact W 34033 11; exact W 34033 17; exact W 33829 239; exact W 26263 1301; exact W 34129 59; exact W 27283 1697; exact W 33769 101
  exact W 33619 227; exact W 34033 41; exact W 33829 41; exact W 34213 137; exact W 34033 11; exact W 32371 569; exact W 33601 239; exact W 33811 269
  exact W 32719 227; exact W 34261 179; exact W 30559 881; exact W 34033 17; exact W 33811 137; exact W 32299 1787; exact W 32941 191; exact W 34129 41
  exact W 33181 227; exact W 33769 107; exact W 34033 29; exact W 34033 59; exact W 32911 197; exact W 34513 419; exact W 33811 71; exact W 33289 269
  exact W 33619 239; exact W 33829 269; exact W 34033 11; exact W 34129 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b41 : ∀ n : ℕ, 34101 ≤ n → n ≤ 34200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34033 17; exact W 32719 461; exact W 33829 137; exact W 34033 71; exact W 33751 59; exact W 34213 107; exact W 33151 239; exact W 19081 5009
  exact W 33811 149; exact W 33829 281; exact W 33289 137; exact W 34129 17; exact W 33829 71; exact W 33811 101; exact W 34033 41; exact W 33769 347
  exact W 32971 191; exact W 34129 11; exact W 33331 197; exact W 34033 29; exact W 32803 659; exact W 33811 311; exact W 33769 59; exact W 34129 5
  exact W 31849 569; exact W 33589 179; exact W 33829 149; exact W 30871 3257; exact W 32443 281; exact W 34159 29; exact W 29023 1277; exact W 33829 101
  exact W 33751 191; exact W 34129 5; exact W 34033 17; exact W 34963 827; exact W 33589 137; exact W 34129 3; exact W 34129 5; exact W 34129 11
  exact W 32059 347; exact W 34159 17; exact W 32299 461; exact W 34129 5; exact W 33751 197; exact W 34129 17; exact W 34129 3; exact W 34159 11
  exact W 34129 5; exact W 33829 107; exact W 34129 11; exact W 33331 821; exact W 33331 137; exact W 34159 5; exact W 33751 101; exact W 34033 41
  exact W 33619 269; exact W 34129 29; exact W 34129 5; exact W 34261 101; exact W 30853 827; exact W 34129 11; exact W 34129 17; exact W 34159 5
  exact W 33811 59; exact W 34303 137; exact W 33619 137; exact W 34159 3; exact W 34159 5; exact W 34159 11; exact W 33349 137; exact W 34213 41
  exact W 34129 11; exact W 34159 5; exact W 34033 71; exact W 34159 17; exact W 34159 3; exact W 34369 191; exact W 34159 5; exact W 34129 17
  exact W 34159 11; exact W 34033 149; exact W 33829 59; exact W 34213 29; exact W 33589 149; exact W 32803 461; exact W 34129 29; exact W 34159 29
  exact W 34159 5; exact W 34261 71; exact W 32803 347; exact W 34159 11; exact W 34159 17; exact W 32323 1871; exact W 34129 11; exact W 34213 17
  exact W 34129 17; exact W 33751 149; exact W 28621 2789; exact W 34159 41

open OMA OMA.S_oeis_a219157 in
theorem OMA.b42 : ∀ n : ℕ, 34201 ≤ n → n ≤ 34300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 32119 347; exact W 34213 11; exact W 34159 11; exact W 32911 431; exact W 33811 197; exact W 33589 617; exact W 34033 29; exact W 34213 5
  exact W 32533 419; exact W 34159 17; exact W 34129 41; exact W 34033 179; exact W 28099 1019; exact W 35533 1319; exact W 33811 101; exact W 34129 29
  exact W 34159 29; exact W 34213 5; exact W 33073 191; exact W 34261 41; exact W 32833 347; exact W 34213 3; exact W 34213 5; exact W 34213 11
  exact W 34159 11; exact W 34843 617; exact W 34159 17; exact W 34213 5; exact W 33751 239; exact W 34213 17; exact W 34213 3; exact W 34261 29
  exact W 34213 5; exact W 32941 431; exact W 34213 11; exact W 34129 107; exact W 33811 71; exact W 34759 521; exact W 33811 107; exact W 33829 137
  exact W 34159 41; exact W 34213 29; exact W 34213 5; exact W 34261 17; exact W 34129 29; exact W 34213 11; exact W 34213 17; exact W 33829 419
  exact W 32563 281; exact W 34261 11; exact W 27583 1667; exact W 34129 41; exact W 33331 461; exact W 34213 41; exact W 33829 71; exact W 34261 5
  exact W 34213 11; exact W 33811 149; exact W 32941 659; exact W 34159 101; exact W 34159 17; exact W 34303 41; exact W 30139 1031; exact W 34213 17
  exact W 33811 227; exact W 34261 5; exact W 32833 239; exact W 34369 101; exact W 34033 59; exact W 34261 3; exact W 34261 5; exact W 34261 11
  exact W 32911 227; exact W 34303 29; exact W 34159 29; exact W 34261 5; exact W 34159 59; exact W 34261 17; exact W 34261 3; exact W 34471 191
  exact W 34261 5; exact W 34159 41; exact W 34261 11; exact W 34213 71; exact W 31771 419; exact W 34303 17; exact W 33331 239; exact W 33751 179
  exact W 33811 239; exact W 34261 29; exact W 34261 5; exact W 34303 11; exact W 34129 41; exact W 34261 11; exact W 34261 17; exact W 34159 137
  exact W 33151 191; exact W 34303 5; exact W 33751 137; exact W 34213 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b43 : ∀ n : ℕ, 34301 ≤ n → n ≤ 34400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34159 71; exact W 34261 41; exact W 34129 29; exact W 34501 197; exact W 34261 11; exact W 34129 59; exact W 34033 137; exact W 34303 5
  exact W 32443 311; exact W 34369 59; exact W 23563 2687; exact W 34303 3; exact W 34303 5; exact W 34303 11; exact W 34213 17; exact W 34513 197
  exact W 34033 71; exact W 34303 5; exact W 34261 29; exact W 34303 17; exact W 34303 3; exact W 34471 149; exact W 34303 5; exact W 33751 191
  exact W 34303 11; exact W 34129 197; exact W 34261 11; exact W 34369 41; exact W 34261 17; exact W 33289 347; exact W 34213 59; exact W 34303 29
  exact W 34303 5; exact W 34471 137; exact W 33619 179; exact W 34303 11; exact W 34303 17; exact W 34159 179; exact W 30493 641; exact W 34369 29
  exact W 20233 3527; exact W 34129 71; exact W 34261 41; exact W 34303 41; exact W 32911 239; exact W 34963 617; exact W 34303 11; exact W 34261 29
  exact W 33811 269; exact W 34213 137; exact W 29389 827; exact W 34369 17; exact W 33589 191; exact W 34303 17; exact W 34213 71; exact W 34159 197
  exact W 33751 101; exact W 34369 11; exact W 33811 137; exact W 33769 197; exact W 34303 29; exact W 34303 59; exact W 34261 17; exact W 34369 5
  exact W 34129 59; exact W 33829 179; exact W 33829 269; exact W 34261 107; exact W 34303 11; exact W 34471 101; exact W 34303 17; exact W 34159 71
  exact W 34159 107; exact W 34369 5; exact W 34129 41; exact W 34513 137; exact W 34261 29; exact W 34369 3; exact W 34369 5; exact W 34369 11
  exact W 32299 347; exact W 34651 269; exact W 33619 191; exact W 34369 5; exact W 34303 41; exact W 34369 17; exact W 34369 3; exact W 34849 461
  exact W 34369 5; exact W 34303 29; exact W 34369 11; exact W 34213 179; exact W 33751 107; exact W 34501 107; exact W 34159 59; exact W 33589 269
  exact W 32299 1049; exact W 34369 29; exact W 34369 5; exact W 34471 71

open OMA OMA.S_oeis_a219157 in
theorem OMA.b44 : ∀ n : ℕ, 34401 ≤ n → n ≤ 34500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 26893 1877; exact W 34369 11; exact W 34369 17; exact W 34303 101; exact W 34303 17; exact W 34513 107; exact W 33811 149; exact W 33601 269
  exact W 32371 1019; exact W 34369 41; exact W 33769 107; exact W 34471 59; exact W 34369 11; exact W 32563 617; exact W 34213 101; exact W 33589 827
  exact W 33811 101; exact W 34849 431; exact W 34303 29; exact W 34369 17; exact W 34303 59; exact W 33601 821; exact W 33601 137; exact W 34651 227
  exact W 34261 41; exact W 34303 41; exact W 34369 29; exact W 34369 59; exact W 32563 311; exact W 34471 41; exact W 31123 827; exact W 34129 101
  exact W 34159 137; exact W 32563 1871; exact W 34369 11; exact W 35053 617; exact W 34369 17; exact W 34261 59; exact W 33601 419; exact W 34369 71
  exact W 33619 137; exact W 34471 29; exact W 34159 71; exact W 34033 137; exact W 34303 71; exact W 33829 617; exact W 32833 269; exact W 34759 311
  exact W 34213 59; exact W 34129 107; exact W 34369 41; exact W 34303 149; exact W 33811 107; exact W 34471 17; exact W 33331 281; exact W 34369 29
  exact W 34159 149; exact W 34261 197; exact W 34213 41; exact W 34471 11; exact W 34033 107; exact W 34159 101; exact W 34261 101; exact W 34033 431
  exact W 30871 599; exact W 34471 5; exact W 34303 41; exact W 33751 239; exact W 33331 569; exact W 34369 101; exact W 34369 17; exact W 34501 29
  exact W 33349 281; exact W 34261 71; exact W 34261 107; exact W 34471 5; exact W 34303 29; exact W 34759 281; exact W 32803 419; exact W 34471 3
  exact W 34471 5; exact W 34471 11; exact W 34129 59; exact W 34501 17; exact W 34369 29; exact W 34471 5; exact W 34369 59; exact W 34471 17
  exact W 34471 3; exact W 34501 11; exact W 34471 5; exact W 34369 41; exact W 34471 11; exact W 34303 191; exact W 33601 149; exact W 34501 5
  exact W 34261 59; exact W 28111 2129; exact W 33181 659; exact W 34471 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b45 : ∀ n : ℕ, 34501 ≤ n → n ≤ 34600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34471 5; exact W 34513 11; exact W 30139 1091; exact W 34471 11; exact W 34471 17; exact W 34501 5; exact W 34261 41; exact W 34513 5
  exact W 33601 227; exact W 34501 3; exact W 34501 5; exact W 34501 11; exact W 34159 59; exact W 34651 137; exact W 34471 11; exact W 34501 5
  exact W 34303 107; exact W 34513 5; exact W 34501 3; exact W 34591 71; exact W 34501 5; exact W 34513 3; exact W 34513 5; exact W 34513 11
  exact W 32911 269; exact W 35803 1277; exact W 33811 179; exact W 34513 5; exact W 34471 29; exact W 34513 17; exact W 34513 3; exact W 34591 59
  exact W 34513 5; exact W 34501 11; exact W 34513 11; exact W 32299 2237; exact W 34471 11; exact W 34849 311; exact W 34471 17; exact W 34129 137
  exact W 34159 191; exact W 34513 29; exact W 34513 5; exact W 34651 107; exact W 34501 11; exact W 34513 11; exact W 34513 17; exact W 34369 179
  exact W 34303 41; exact W 34591 41; exact W 31123 857; exact W 34501 17; exact W 34471 41; exact W 34513 41; exact W 34129 71; exact W 36343 1787
  exact W 34513 11; exact W 34471 29; exact W 34501 29; exact W 34501 59; exact W 25999 1427; exact W 34591 29; exact W 34159 101; exact W 34513 17
  exact W 33331 617; exact W 34369 197; exact W 34501 11; exact W 34759 191; exact W 34501 17; exact W 34159 137; exact W 34513 29; exact W 34513 59
  exact W 34471 17; exact W 34591 17; exact W 33811 191; exact W 34129 149; exact W 34303 137; exact W 34471 107; exact W 34513 11; exact W 34591 11
  exact W 34513 17; exact W 34369 71; exact W 34501 41; exact W 34513 71; exact W 34159 71; exact W 34591 5; exact W 34471 29; exact W 34501 29
  exact W 34471 59; exact W 34159 431; exact W 33769 137; exact W 34651 59; exact W 33829 191; exact W 34471 41; exact W 34513 41; exact W 34591 5
  exact W 32911 281; exact W 35899 1301; exact W 33811 197; exact W 34591 3

open OMA OMA.S_oeis_a219157 in
theorem OMA.b46 : ∀ n : ℕ, 34601 ≤ n → n ≤ 34700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34591 5; exact W 34591 11; exact W 34501 17; exact W 34843 239; exact W 34369 59; exact W 34591 5; exact W 34213 197; exact W 34591 17
  exact W 34591 3; exact W 34651 41; exact W 34591 5; exact W 33769 281; exact W 34591 11; exact W 34513 101; exact W 34513 17; exact W 34843 227
  exact W 34501 29; exact W 33811 269; exact W 34501 59; exact W 34591 29; exact W 34591 5; exact W 34651 29; exact W 32059 641; exact W 34591 11
  exact W 34591 17; exact W 33769 857; exact W 32941 281; exact W 35449 821; exact W 34513 29; exact W 33589 347; exact W 34513 59; exact W 34591 41
  exact W 33811 137; exact W 34651 17; exact W 34591 11; exact W 34513 41; exact W 34159 239; exact W 34501 137; exact W 34213 71; exact W 34651 11
  exact W 34213 107; exact W 34591 17; exact W 34501 71; exact W 34213 431; exact W 34471 29; exact W 34651 5; exact W 32971 419; exact W 34471 59
  exact W 34591 29; exact W 34591 59; exact W 33829 137; exact W 34759 107; exact W 34369 71; exact W 33811 281; exact W 34513 71; exact W 34651 5
  exact W 34591 11; exact W 34759 101; exact W 34591 17; exact W 34651 3; exact W 34651 5; exact W 34651 11; exact W 33769 149; exact W 34843 179
  exact W 34501 41; exact W 34651 5; exact W 34369 149; exact W 34651 17; exact W 34651 3; exact W 34849 179; exact W 34651 5; exact W 34369 101
  exact W 34651 11; exact W 34213 461; exact W 34501 29; exact W 35533 857; exact W 34513 41; exact W 34591 29; exact W 13681 10499; exact W 34651 29
  exact W 34651 5; exact W 34963 281; exact W 32119 641; exact W 34651 11; exact W 34651 17; exact W 33829 857; exact W 34513 29; exact W 34759 71
  exact W 34261 107; exact W 34513 59; exact W 34213 239; exact W 34651 41; exact W 34591 17; exact W 34843 149; exact W 34651 11; exact W 34159 179
  exact W 34303 197; exact W 34591 107; exact W 32833 311; exact W 34759 59

open OMA OMA.S_oeis_a219157 in
theorem OMA.b47 : ∀ n : ℕ, 34701 ≤ n → n ≤ 34800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31393 827; exact W 34651 17; exact W 34501 101; exact W 34513 191; exact W 33811 149; exact W 34843 137; exact W 34591 29; exact W 34261 149
  exact W 34651 29; exact W 34651 59; exact W 33349 227; exact W 34849 137; exact W 33589 281; exact W 34591 41; exact W 34513 101; exact W 34369 347
  exact W 34651 11; exact W 34759 41; exact W 34651 17; exact W 34129 197; exact W 34159 281; exact W 34651 71; exact W 34369 59; exact W 34963 239
  exact W 34129 149; exact W 34513 71; exact W 34513 107; exact W 34591 137; exact W 34303 71; exact W 34759 29; exact W 34303 107; exact W 34159 191
  exact W 34651 41; exact W 34303 431; exact W 34129 101; exact W 34843 107; exact W 34501 59; exact W 34651 29; exact W 34261 239; exact W 34591 149
  exact W 21319 2237; exact W 34759 17; exact W 33619 281; exact W 33811 311; exact W 34471 137; exact W 34129 617; exact W 34501 41; exact W 34759 11
  exact W 34513 59; exact W 34303 149; exact W 34369 191; exact W 34651 101; exact W 34651 17; exact W 34759 5; exact W 34591 41; exact W 32833 641
  exact W 34303 227; exact W 34651 107; exact W 34513 41; exact W 35281 521; exact W 34213 137; exact W 33829 311; exact W 34369 197; exact W 34759 5
  exact W 34591 29; exact W 34963 197; exact W 34651 29; exact W 34759 3; exact W 34759 5; exact W 34759 11; exact W 34129 107; exact W 34843 71
  exact W 34369 101; exact W 34759 5; exact W 34501 137; exact W 34759 17; exact W 34759 3; exact W 34849 71; exact W 34759 5; exact W 34369 137
  exact W 34759 11; exact W 34591 191; exact W 33601 197; exact W 34843 59; exact W 34501 71; exact W 34213 191; exact W 34513 137; exact W 34759 29
  exact W 34759 5; exact W 34849 59; exact W 32323 617; exact W 34759 11; exact W 34759 17; exact W 34513 281; exact W 34369 71; exact W 36793 1997
  exact W 34513 71; exact W 34261 179; exact W 34501 149; exact W 34759 41

open OMA OMA.S_oeis_a219157 in
theorem OMA.b48 : ∀ n : ℕ, 34801 ≤ n → n ≤ 34900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34159 107; exact W 34843 41; exact W 34759 11; exact W 34591 71; exact W 34591 107; exact W 32719 2087; exact W 32941 311; exact W 34849 41
  exact W 34261 137; exact W 34759 17; exact W 34513 149; exact W 34501 311; exact W 32299 419; exact W 34843 29; exact W 34651 41; exact W 34513 101
  exact W 34759 29; exact W 34759 59; exact W 34213 101; exact W 34849 29; exact W 34033 197; exact W 34501 107; exact W 34369 227; exact W 34513 311
  exact W 34759 11; exact W 34843 17; exact W 34759 17; exact W 34651 59; exact W 34471 179; exact W 34759 71; exact W 24109 1787; exact W 34843 11
  exact W 33589 311; exact W 34513 107; exact W 34213 311; exact W 33349 1487; exact W 34591 41; exact W 34843 5; exact W 32563 569; exact W 34303 179
  exact W 34759 41; exact W 34651 191; exact W 33769 179; exact W 34849 5; exact W 34129 179; exact W 34759 29; exact W 34369 239; exact W 34843 5
  exact W 31723 521; exact W 35281 431; exact W 34303 137; exact W 34843 3; exact W 34843 5; exact W 34849 5; exact W 34501 59; exact W 34963 107
  exact W 34261 149; exact W 34849 3; exact W 34849 5; exact W 34849 11; exact W 34843 3; exact W 34963 101; exact W 34843 5; exact W 34849 5
  exact W 34843 11; exact W 34849 17; exact W 34849 3; exact W 35509 641; exact W 34849 5; exact W 33829 347; exact W 34849 11; exact W 34843 29
  exact W 34843 5; exact W 35053 179; exact W 34759 29; exact W 34843 11; exact W 34843 17; exact W 34849 29; exact W 34849 5; exact W 35449 569
  exact W 32413 617; exact W 34849 11; exact W 34849 17; exact W 34843 41; exact W 33811 179; exact W 35083 197; exact W 34843 11; exact W 33181 569
  exact W 34591 149; exact W 34849 41; exact W 23629 1877; exact W 34963 71; exact W 34849 11; exact W 34843 17; exact W 34513 191; exact W 34759 137
  exact W 34651 41; exact W 38569 3671; exact W 34471 107; exact W 34849 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b49 : ∀ n : ℕ, 34901 ≤ n → n ≤ 35000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34843 29; exact W 34843 59; exact W 34261 107; exact W 34963 59; exact W 34501 101; exact W 34369 179; exact W 34849 29; exact W 34849 59
  exact W 34843 11; exact W 35509 599; exact W 34843 17; exact W 34591 107; exact W 33151 881; exact W 34843 71; exact W 34849 11; exact W 35053 137
  exact W 34849 17; exact W 34471 149; exact W 33601 659; exact W 34849 71; exact W 25999 1487; exact W 34963 41; exact W 34759 41; exact W 34513 137
  exact W 34843 41; exact W 30139 4787; exact W 34501 71; exact W 35449 521; exact W 34501 107; exact W 34843 29; exact W 34849 41; exact W 34651 281
  exact W 34759 29; exact W 34963 29; exact W 34651 71; exact W 34849 29; exact W 33619 659; exact W 34759 179; exact W 34513 71; exact W 35509 569
  exact W 34513 107; exact W 34369 191; exact W 33289 827; exact W 34843 101; exact W 34843 17; exact W 34963 17; exact W 34159 197; exact W 34501 149
  exact W 34651 149; exact W 34849 101; exact W 34849 17; exact W 34963 11; exact W 33829 281; exact W 34651 101; exact W 34501 227; exact W 34849 107
  exact W 33811 191; exact W 34963 5; exact W 34843 29; exact W 34513 149; exact W 34843 59; exact W 34651 311; exact W 33601 227; exact W 35533 569
  exact W 34849 29; exact W 34843 41; exact W 34849 59; exact W 34963 5; exact W 31123 641; exact W 35281 311; exact W 31543 857; exact W 34963 3
  exact W 34963 5; exact W 34963 11; exact W 34369 101; exact W 35083 107; exact W 34261 179; exact W 34963 5; exact W 34501 239; exact W 34963 17
  exact W 34963 3; exact W 35053 71; exact W 34963 5; exact W 34303 227; exact W 34963 11; exact W 34849 137; exact W 31393 599; exact W 35449 461
  exact W 34033 239; exact W 32563 809; exact W 34849 71; exact W 34963 29; exact W 34963 5; exact W 35053 59; exact W 34759 59; exact W 34963 11
  exact W 34963 17; exact W 34849 149; exact W 32413 431; exact W 35281 281

open OMA OMA.S_oeis_a219157 in
theorem OMA.b50 : ∀ n : ℕ, 35001 ≤ n → n ≤ 35100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34213 197; exact W 34591 137; exact W 33769 617; exact W 34963 41; exact W 34759 41; exact W 36793 1787; exact W 34963 11; exact W 34471 179
  exact W 34651 179; exact W 34591 419; exact W 34369 107; exact W 35053 41; exact W 34849 41; exact W 34963 17; exact W 32833 1091; exact W 34159 857
  exact W 34843 29; exact W 35449 431; exact W 34591 107; exact W 34843 59; exact W 34963 29; exact W 34963 59; exact W 34849 29; exact W 35053 29
  exact W 34261 191; exact W 34849 59; exact W 33829 599; exact W 34849 179; exact W 34963 11; exact W 35449 419; exact W 34963 17; exact W 33181 617
  exact W 34759 137; exact W 34963 71; exact W 34213 137; exact W 35053 17; exact W 34129 227; exact W 34591 149; exact W 34501 269; exact W 34849 191
  exact W 23059 1997; exact W 35053 11; exact W 34759 71; exact W 34471 191; exact W 34963 41; exact W 34849 197; exact W 33181 311; exact W 35053 5
  exact W 34501 137; exact W 34963 29; exact W 34849 101; exact W 34591 461; exact W 34159 149; exact W 35083 29; exact W 34651 101; exact W 34843 71
  exact W 34843 107; exact W 35053 5; exact W 23833 1871; exact W 36109 1049; exact W 34513 137; exact W 35053 3; exact W 35053 5; exact W 35053 11
  exact W 34963 17; exact W 35083 17; exact W 34471 149; exact W 35053 5; exact W 34591 239; exact W 35053 17; exact W 35053 3; exact W 35083 11
  exact W 35053 5; exact W 34501 191; exact W 35053 11; exact W 34849 227; exact W 34651 71; exact W 35083 5; exact W 34963 29; exact W 34759 107
  exact W 34963 59; exact W 35053 29; exact W 35053 5; exact W 35281 197; exact W 34849 59; exact W 35053 11; exact W 35053 17; exact W 35083 5
  exact W 34843 41; exact W 35281 191; exact W 34303 197; exact W 35083 3; exact W 35083 5; exact W 35083 11; exact W 34849 41; exact W 36793 1697
  exact W 35053 11; exact W 35083 5; exact W 34261 419; exact W 35083 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b51 : ∀ n : ℕ, 35101 ≤ n → n ≤ 35200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35083 3; exact W 35281 179; exact W 35083 5; exact W 35053 17; exact W 35083 11; exact W 34759 347; exact W 34501 101; exact W 38569 3461
  exact W 34513 149; exact W 34303 269; exact W 35053 29; exact W 35083 29; exact W 35083 5; exact W 35533 419; exact W 34159 239; exact W 35083 11
  exact W 35083 17; exact W 34849 269; exact W 35053 11; exact W 37201 2081; exact W 35053 17; exact W 33829 431; exact W 34849 137; exact W 35083 41
  exact W 34303 137; exact W 36793 1667; exact W 35083 11; exact W 34591 179; exact W 34651 239; exact W 34849 281; exact W 33769 227; exact W 35281 149
  exact W 34849 71; exact W 35083 17; exact W 35053 41; exact W 33349 1787; exact W 34963 29; exact W 35449 311; exact W 34591 137; exact W 35053 29
  exact W 35083 29; exact W 35083 59; exact W 34501 107; exact W 35281 137; exact W 26701 2111; exact W 34843 101; exact W 34849 149; exact W 34129 1019
  exact W 35083 11; exact W 36469 1319; exact W 35083 17; exact W 34849 101; exact W 34759 197; exact W 35083 71; exact W 35053 17; exact W 36013 857
  exact W 34369 197; exact W 33181 659; exact W 27061 4049; exact W 35053 107; exact W 24979 1697; exact W 35509 347; exact W 34759 101; exact W 34843 107
  exact W 35083 41; exact W 33289 1877; exact W 31321 641; exact W 35449 281; exact W 35053 29; exact W 35083 29; exact W 35053 59; exact W 34651 521
  exact W 33811 227; exact W 35281 107; exact W 33331 461; exact W 35053 41; exact W 34963 107; exact W 34759 419; exact W 34033 191; exact W 35281 101
  exact W 28753 1607; exact W 34591 197; exact W 34261 461; exact W 35083 101; exact W 35083 17; exact W 35533 347; exact W 34759 107; exact W 34651 179
  exact W 34651 269; exact W 35083 107; exact W 34369 137; exact W 36013 821; exact W 33349 461; exact W 34513 227; exact W 35053 71; exact W 34849 347
  exact W 34843 59; exact W 35509 311; exact W 35083 29; exact W 34159 347

open OMA OMA.S_oeis_a219157 in
theorem OMA.b52 : ∀ n : ℕ, 35201 ≤ n → n ≤ 35300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35083 59; exact W 35053 149; exact W 34849 59; exact W 35803 599; exact W 34129 269; exact W 35083 41; exact W 34849 179; exact W 34591 617
  exact W 34963 41; exact W 35281 71; exact W 34303 227; exact W 34369 281; exact W 34759 227; exact W 33073 2141; exact W 34033 197; exact W 39343 4127
  exact W 35053 41; exact W 34501 239; exact W 33601 809; exact W 35083 137; exact W 25579 1607; exact W 35281 59; exact W 27739 1871; exact W 34651 191
  exact W 35083 71; exact W 34369 857; exact W 35053 29; exact W 35509 281; exact W 34513 179; exact W 35053 59; exact W 34849 191; exact W 35083 149
  exact W 34591 107; exact W 35803 569; exact W 34471 191; exact W 34303 311; exact W 34963 137; exact W 33811 1427; exact W 31393 641; exact W 35281 41
  exact W 28573 1667; exact W 34651 197; exact W 34849 197; exact W 35053 191; exact W 33811 239; exact W 35593 347; exact W 35083 41; exact W 32191 1019
  exact W 33151 1049; exact W 35053 197; exact W 21649 2267; exact W 35281 29; exact W 34849 101; exact W 34843 137; exact W 35053 101; exact W 33829 1427
  exact W 35083 29; exact W 35449 191; exact W 34471 197; exact W 35083 59; exact W 34963 149; exact W 35083 179; exact W 34369 149; exact W 35281 17
  exact W 34501 191; exact W 35053 71; exact W 35053 107; exact W 34849 419; exact W 34843 71; exact W 35281 11; exact W 34843 107; exact W 34591 227
  exact W 34651 311; exact W 35083 191; exact W 34849 71; exact W 35281 5; exact W 34849 107; exact W 34471 269; exact W 33181 1049; exact W 35083 197
  exact W 30139 857; exact W 35509 227; exact W 34159 281; exact W 34963 107; exact W 35083 101; exact W 35281 5; exact W 34213 179; exact W 36109 821
  exact W 35053 59; exact W 35281 3; exact W 35281 5; exact W 35281 11; exact W 34651 107; exact W 35533 239; exact W 33619 419; exact W 35281 5
  exact W 35083 107; exact W 35281 17; exact W 35281 3; exact W 35449 149

open OMA OMA.S_oeis_a219157 in
theorem OMA.b53 : ∀ n : ℕ, 35301 ≤ n → n ≤ 35400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35281 5; exact W 34369 311; exact W 35281 11; exact W 34843 461; exact W 34159 191; exact W 35533 227; exact W 34759 137; exact W 34591 239
  exact W 34471 419; exact W 35281 29; exact W 35281 5; exact W 35449 137; exact W 33589 431; exact W 35281 11; exact W 35281 17; exact W 33829 1487
  exact W 34963 59; exact W 35509 191; exact W 35083 59; exact W 34513 269; exact W 34963 179; exact W 35281 41; exact W 34501 137; exact W 35593 269
  exact W 35281 11; exact W 34033 431; exact W 35053 137; exact W 34759 569; exact W 35083 41; exact W 35509 179; exact W 28663 1667; exact W 35281 17
  exact W 34471 431; exact W 35053 281; exact W 34513 137; exact W 35533 197; exact W 35053 71; exact W 32911 809; exact W 35281 29; exact W 35281 59
  exact W 34159 197; exact W 35449 107; exact W 33619 431; exact W 34501 281; exact W 34963 191; exact W 33349 1997; exact W 35281 11; exact W 35449 101
  exact W 35281 17; exact W 34759 197; exact W 35053 149; exact W 35281 71; exact W 30391 827; exact W 35533 179; exact W 34759 149; exact W 35053 101
  exact W 35083 137; exact W 34759 599; exact W 34213 191; exact W 35509 149; exact W 28573 1697; exact W 32719 881; exact W 35281 41; exact W 35083 281
  exact W 34759 101; exact W 35593 227; exact W 35083 71; exact W 35281 29; exact W 33751 809; exact W 34849 521; exact W 33289 347; exact W 35509 137
  exact W 34129 311; exact W 35053 107; exact W 34513 431; exact W 34759 617; exact W 34303 179; exact W 35449 71; exact W 34591 197; exact W 34843 179
  exact W 35083 149; exact W 35281 101; exact W 35281 17; exact W 35533 149; exact W 34261 281; exact W 35083 101; exact W 34849 269; exact W 35281 107
  exact W 34963 71; exact W 35449 59; exact W 34963 107; exact W 33829 521; exact W 34471 461; exact W 35083 311; exact W 34501 149; exact W 35533 137
  exact W 35281 29; exact W 34591 269; exact W 35281 59; exact W 35053 347

open OMA OMA.S_oeis_a219157 in
theorem OMA.b54 : ∀ n : ℕ, 35401 ≤ n → n ≤ 35500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34759 107; exact W 35509 107; exact W 34159 311; exact W 35281 41; exact W 34843 281; exact W 34129 1277; exact W 35053 59; exact W 35449 41
  exact W 34501 227; exact W 34963 149; exact W 35053 179; exact W 34843 569; exact W 34591 137; exact W 35593 179; exact W 34651 191; exact W 34843 191
  exact W 34963 227; exact W 35281 137; exact W 32833 431; exact W 35449 29; exact W 34513 227; exact W 34849 191; exact W 35281 71; exact W 34963 461
  exact W 33811 269; exact W 35533 107; exact W 34471 239; exact W 32371 1019; exact W 34591 419; exact W 35281 149; exact W 33349 347; exact W 35449 17
  exact W 33589 461; exact W 34843 197; exact W 35053 191; exact W 34159 1277; exact W 35083 59; exact W 35449 11; exact W 34843 149; exact W 34849 197
  exact W 35083 179; exact W 34843 599; exact W 34369 179; exact W 35449 5; exact W 35281 41; exact W 34513 311; exact W 35053 197; exact W 34849 599
  exact W 34843 101; exact W 35509 59; exact W 32143 827; exact W 34159 431; exact W 34759 347; exact W 35449 5; exact W 35281 29; exact W 35593 137
  exact W 35053 101; exact W 35449 3; exact W 35449 5; exact W 35449 11; exact W 22039 2237; exact W 35533 71; exact W 33619 461; exact W 35449 5
  exact W 35083 191; exact W 35449 17; exact W 35449 3; exact W 35509 41; exact W 35449 5; exact W 34213 419; exact W 35449 11; exact W 35281 191
  exact W 34651 137; exact W 35533 59; exact W 34759 179; exact W 34759 239; exact W 35083 197; exact W 35449 29; exact W 35449 5; exact W 35509 29
  exact W 35053 107; exact W 35449 11; exact W 35449 17; exact W 35053 431; exact W 34843 107; exact W 35593 107; exact W 35083 101; exact W 25411 3359
  exact W 34651 419; exact W 35449 41; exact W 34849 107; exact W 35509 17; exact W 35449 11; exact W 35281 71; exact W 35281 107; exact W 33829 1667
  exact W 33811 281; exact W 35509 11; exact W 34591 227; exact W 35449 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b55 : ∀ n : ℕ, 35501 ≤ n → n ≤ 35600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34963 269; exact W 35083 419; exact W 29389 1019; exact W 35509 5; exact W 34261 311; exact W 34213 431; exact W 35449 29; exact W 35449 59
  exact W 35083 71; exact W 36109 599; exact W 35083 107; exact W 34471 347; exact W 34651 431; exact W 35509 5; exact W 35449 11; exact W 35533 17
  exact W 35449 17; exact W 35509 3; exact W 35509 5; exact W 35509 11; exact W 34159 227; exact W 35533 11; exact W 34759 191; exact W 35509 5
  exact W 34963 281; exact W 35509 17; exact W 35509 3; exact W 35533 5; exact W 35509 5; exact W 35083 149; exact W 35509 11; exact W 34963 569
  exact W 32119 569; exact W 35593 59; exact W 33811 431; exact W 35449 29; exact W 35083 227; exact W 35533 5; exact W 35509 5; exact W 35731 191
  exact W 33073 617; exact W 35533 3; exact W 35533 5; exact W 35533 11; exact W 34651 149; exact W 37573 2027; exact W 34759 197; exact W 35533 5
  exact W 32971 1289; exact W 35533 17; exact W 35533 3; exact W 35593 41; exact W 35533 5; exact W 34963 197; exact W 35533 11; exact W 35449 107
  exact W 32971 431; exact W 35839 281; exact W 34963 149; exact W 35509 17; exact W 35083 239; exact W 35533 29; exact W 35533 5; exact W 35593 29
  exact W 35449 29; exact W 35533 11; exact W 35533 17; exact W 35509 59; exact W 34963 101; exact W 35839 269; exact W 32143 857; exact W 35449 41
  exact W 34651 461; exact W 35533 41; exact W 35509 11; exact W 35593 17; exact W 35533 11; exact W 33601 659; exact W 35281 149; exact W 35509 71
  exact W 34759 137; exact W 35593 11; exact W 32299 821; exact W 35533 17; exact W 34963 311; exact W 35449 137; exact W 34513 179; exact W 35593 5
  exact W 34513 269; exact W 35053 179; exact W 35533 29; exact W 35533 59; exact W 34159 239; exact W 35731 137; exact W 34471 281; exact W 35509 29
  exact W 34759 419; exact W 35593 5; exact W 35533 11; exact W 35839 239

open OMA OMA.S_oeis_a219157 in
theorem OMA.b56 : ∀ n : ℕ, 35601 ≤ n → n ≤ 35700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35533 17; exact W 35593 3; exact W 35593 5; exact W 35593 11; exact W 34963 107; exact W 35803 197; exact W 34843 191; exact W 35593 5
  exact W 34471 569; exact W 35593 17; exact W 35593 3; exact W 35803 191; exact W 35593 5; exact W 33151 821; exact W 35593 11; exact W 35509 107
  exact W 34471 191; exact W 35899 281; exact W 33151 617; exact W 35533 29; exact W 35083 269; exact W 35593 29; exact W 35593 5; exact W 35731 107
  exact W 35509 29; exact W 35593 11; exact W 35593 17; exact W 35449 179; exact W 25303 1721; exact W 35731 101; exact W 35083 137; exact W 35509 41
  exact W 34591 521; exact W 35593 41; exact W 35533 17; exact W 39163 3527; exact W 35593 11; exact W 31771 1289; exact W 35281 179; exact W 35533 107
  exact W 25999 1607; exact W 35839 197; exact W 32119 881; exact W 35593 17; exact W 35083 281; exact W 35509 137; exact W 34501 191; exact W 35839 191
  exact W 35533 29; exact W 34843 269; exact W 35593 29; exact W 35593 59; exact W 34759 149; exact W 35803 149; exact W 33811 461; exact W 35533 41
  exact W 34963 347; exact W 35509 149; exact W 35593 11; exact W 35731 71; exact W 35593 17; exact W 35449 71; exact W 35449 107; exact W 35593 71
  exact W 34843 137; exact W 35803 137; exact W 34759 227; exact W 32611 1019; exact W 34471 599; exact W 35533 137; exact W 34849 137; exact W 35731 59
  exact W 35509 41; exact W 35083 197; exact W 35593 41; exact W 35449 227; exact W 33811 311; exact W 36109 431; exact W 35083 149; exact W 35593 29
  exact W 34843 419; exact W 35533 149; exact W 35509 29; exact W 36343 659; exact W 35449 59; exact W 35509 59; exact W 34849 419; exact W 35509 179
  exact W 35083 101; exact W 35731 41; exact W 34303 347; exact W 35281 137; exact W 34651 521; exact W 35593 101; exact W 35593 17; exact W 35803 107
  exact W 35533 41; exact W 30841 1619; exact W 34501 599; exact W 35593 107

open OMA OMA.S_oeis_a219157 in
theorem OMA.b57 : ∀ n : ℕ, 35701 ≤ n → n ≤ 35800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 33619 347; exact W 35731 29; exact W 33619 521; exact W 32611 1031; exact W 35083 311; exact W 35509 197; exact W 35533 29; exact W 35899 191
  exact W 35593 29; exact W 35533 59; exact W 35593 59; exact W 35533 179; exact W 32299 569; exact W 35731 17; exact W 34759 239; exact W 35593 41
  exact W 33619 1049; exact W 35449 269; exact W 34033 281; exact W 35731 11; exact W 32413 827; exact W 35509 71; exact W 35509 107; exact W 35533 191
  exact W 35083 107; exact W 35731 5; exact W 34963 191; exact W 35281 149; exact W 34591 569; exact W 35593 137; exact W 34369 227; exact W 35803 71
  exact W 35449 71; exact W 35053 227; exact W 35593 71; exact W 35731 5; exact W 34843 149; exact W 35839 101; exact W 31543 1049; exact W 35731 3
  exact W 35731 5; exact W 35731 11; exact W 34849 149; exact W 35803 59; exact W 35509 59; exact W 35731 5; exact W 35533 107; exact W 35731 17
  exact W 35731 3; exact W 35899 149; exact W 35731 5; exact W 35449 101; exact W 35731 11; exact W 34303 1451; exact W 35509 41; exact W 37363 1607
  exact W 35593 41; exact W 34501 419; exact W 35281 239; exact W 35731 29; exact W 35731 5; exact W 35803 41; exact W 30559 1301; exact W 35731 11
  exact W 35731 17; exact W 34159 1607; exact W 35593 29; exact W 35839 71; exact W 35533 59; exact W 35593 59; exact W 34849 461; exact W 35731 41
  exact W 34591 197; exact W 35803 29; exact W 35731 11; exact W 34843 311; exact W 35083 347; exact W 35509 269; exact W 35533 41; exact W 35839 59
  exact W 27793 1997; exact W 35731 17; exact W 35509 137; exact W 35593 191; exact W 34963 137; exact W 35803 17; exact W 33151 659; exact W 33811 659
  exact W 35731 29; exact W 35731 59; exact W 23629 2027; exact W 35803 11; exact W 35509 71; exact W 34501 431; exact W 35593 101; exact W 35449 347
  exact W 35731 11; exact W 35803 5; exact W 35731 17; exact W 35083 239

open OMA OMA.S_oeis_a219157 in
theorem OMA.b58 : ∀ n : ℕ, 35801 ≤ n → n ≤ 35900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34963 419; exact W 35731 71; exact W 35449 59; exact W 37591 1787; exact W 34849 239; exact W 35593 71; exact W 35593 107; exact W 35803 5
  exact W 22963 2141; exact W 35839 29; exact W 29023 1697; exact W 35803 3; exact W 35803 5; exact W 35803 11; exact W 34129 281; exact W 36013 197
  exact W 35533 71; exact W 35803 5; exact W 35281 269; exact W 35803 17; exact W 35803 3; exact W 35839 17; exact W 35803 5; exact W 34261 521
  exact W 35803 11; exact W 34159 1667; exact W 34213 269; exact W 35839 11; exact W 35593 59; exact W 35509 107; exact W 35533 149; exact W 35803 29
  exact W 35803 5; exact W 35839 5; exact W 34759 269; exact W 35803 11; exact W 35803 17; exact W 35731 107; exact W 35593 41; exact W 35899 59
  exact W 35053 197; exact W 30841 1667; exact W 35449 197; exact W 35839 5; exact W 34159 281; exact W 39373 3527; exact W 35803 11; exact W 35839 3
  exact W 35839 5; exact W 35839 11; exact W 33769 347; exact W 36469 617; exact W 35449 101; exact W 35839 5; exact W 34213 821; exact W 35839 17
  exact W 35839 3; exact W 35899 41; exact W 35839 5; exact W 35449 137; exact W 35839 11; exact W 35803 59; exact W 35509 59; exact W 36013 149
  exact W 33589 569; exact W 34303 521; exact W 35593 137; exact W 35839 29; exact W 35839 5; exact W 35899 29; exact W 35803 17; exact W 35839 11
  exact W 35839 17; exact W 35803 71; exact W 35449 71; exact W 36013 137; exact W 35593 71; exact W 32191 1229; exact W 34261 809; exact W 35839 41
  exact W 22279 2267; exact W 35899 17; exact W 35839 11; exact W 34843 347; exact W 35803 41; exact W 33619 2267; exact W 35533 59; exact W 35899 11
  exact W 34501 347; exact W 35839 17; exact W 35593 149; exact W 35083 809; exact W 33811 347; exact W 35899 5; exact W 35731 41; exact W 35593 101
  exact W 35839 29; exact W 35839 59; exact W 34213 281; exact W 36469 569

open OMA OMA.S_oeis_a219157 in
theorem OMA.b59 : ∀ n : ℕ, 35901 ≤ n → n ≤ 36000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34513 347; exact W 33331 857; exact W 35509 197; exact W 35899 5; exact W 35839 11; exact W 36013 107; exact W 35839 17; exact W 35899 3
  exact W 35899 5; exact W 35899 11; exact W 33829 347; exact W 36013 101; exact W 35509 101; exact W 35899 5; exact W 35533 191; exact W 35899 17
  exact W 35899 3; exact W 36109 191; exact W 35899 5; exact W 35509 137; exact W 35899 11; exact W 35731 191; exact W 35281 107; exact W 36343 419
  exact W 34849 269; exact W 35839 29; exact W 35533 197; exact W 35899 29; exact W 35899 5; exact W 36109 179; exact W 27943 1997; exact W 35899 11
  exact W 35899 17; exact W 35053 881; exact W 35509 71; exact W 36793 857; exact W 35533 101; exact W 31081 1619; exact W 31321 2309; exact W 35899 41
  exact W 35839 17; exact W 36013 71; exact W 35899 11; exact W 35731 71; exact W 35803 71; exact W 35839 107; exact W 35593 59; exact W 36469 521
  exact W 30841 1277; exact W 35899 17; exact W 35593 179; exact W 35803 149; exact W 34591 227; exact W 36013 59; exact W 35839 29; exact W 35509 149
  exact W 35899 29; exact W 35899 59; exact W 35533 71; exact W 36109 149; exact W 35533 107; exact W 35839 41; exact W 35509 227; exact W 35533 431
  exact W 35899 11; exact W 36793 827; exact W 35899 17; exact W 34261 569; exact W 34651 659; exact W 35899 71; exact W 28309 1277; exact W 36013 41
  exact W 34849 281; exact W 34591 461; exact W 35593 191; exact W 35839 137; exact W 35803 29; exact W 38569 2591; exact W 34591 347; exact W 35803 59
  exact W 35899 41; exact W 35803 179; exact W 34369 269; exact W 36013 29; exact W 34261 431; exact W 35899 29; exact W 35593 197; exact W 35839 149
  exact W 34843 191; exact W 37021 1031; exact W 35083 227; exact W 33349 881; exact W 34759 617; exact W 35803 191; exact W 34849 191; exact W 36013 17
  exact W 35593 101; exact W 35281 239; exact W 31321 2339; exact W 35899 101

open OMA OMA.S_oeis_a219157 in
theorem OMA.b60 : ∀ n : ℕ, 36001 ≤ n → n ≤ 36100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35899 17; exact W 36013 11; exact W 35839 41; exact W 35593 137; exact W 35803 101; exact W 35899 107; exact W 32413 599; exact W 36013 5
  exact W 35053 239; exact W 34303 569; exact W 35533 239; exact W 35731 281; exact W 35839 29; exact W 38671 2657; exact W 35899 29; exact W 35839 59
  exact W 35899 59; exact W 36013 5; exact W 35593 71; exact W 36901 881; exact W 35593 107; exact W 36013 3; exact W 36013 5; exact W 36013 11
  exact W 34843 197; exact W 37693 1667; exact W 34303 431; exact W 36013 5; exact W 35731 149; exact W 36013 17; exact W 36013 3; exact W 36343 311
  exact W 36013 5; exact W 35731 101; exact W 36013 11; exact W 35899 137; exact W 34963 179; exact W 36109 71; exact W 35803 59; exact W 35593 149
  exact W 35899 71; exact W 36013 29; exact W 36013 5; exact W 36901 857; exact W 35449 149; exact W 36013 11; exact W 36013 17; exact W 35899 149
  exact W 35803 41; exact W 36109 59; exact W 27943 2027; exact W 35839 71; exact W 35839 107; exact W 36013 41; exact W 35449 101; exact W 38713 2657
  exact W 36013 11; exact W 34261 599; exact W 33601 1229; exact W 34759 1301; exact W 23539 2087; exact W 36343 281; exact W 35899 41; exact W 36013 17
  exact W 34303 881; exact W 35839 227; exact W 32941 521; exact W 36109 41; exact W 35281 197; exact W 35533 179; exact W 36013 29; exact W 36013 59
  exact W 35899 29; exact W 36343 269; exact W 35839 59; exact W 35899 59; exact W 35803 137; exact W 35899 179; exact W 36013 11; exact W 36109 29
  exact W 36013 17; exact W 35509 191; exact W 34849 617; exact W 36013 71; exact W 35839 41; exact W 37363 1277; exact W 35803 71; exact W 35281 269
  exact W 35731 179; exact W 35899 191; exact W 35449 107; exact W 36109 17; exact W 34849 311; exact W 35053 347; exact W 36013 41; exact W 35899 197
  exact W 33331 461; exact W 36109 11; exact W 31183 1229; exact W 36013 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b61 : ∀ n : ℕ, 36101 ≤ n → n ≤ 36200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35899 101; exact W 35533 569; exact W 35281 137; exact W 36109 5; exact W 35509 149; exact W 35803 101; exact W 32533 1787; exact W 35839 269
  exact W 34963 191; exact W 36529 419; exact W 32803 827; exact W 35899 71; exact W 35899 107; exact W 36109 5; exact W 36013 17; exact W 36343 227
  exact W 34033 521; exact W 36109 3; exact W 36109 5; exact W 36109 11; exact W 34759 227; exact W 36469 347; exact W 35839 71; exact W 36109 5
  exact W 35731 197; exact W 36109 17; exact W 36109 3; exact W 38239 2111; exact W 36109 5; exact W 35593 179; exact W 36109 11; exact W 35533 599
  exact W 33619 419; exact W 36793 659; exact W 35899 59; exact W 36013 41; exact W 35839 149; exact W 36109 29; exact W 36109 5; exact W 36781 641
  exact W 35593 137; exact W 36109 11; exact W 36109 17; exact W 35083 1061; exact W 35899 41; exact W 36343 197; exact W 34759 347; exact W 32191 1319
  exact W 32911 1619; exact W 36109 41; exact W 35509 107; exact W 36343 191; exact W 36109 11; exact W 34591 521; exact W 36013 71; exact W 34369 1787
  exact W 35803 59; exact W 36469 311; exact W 35731 107; exact W 36109 17; exact W 35803 179; exact W 36013 149; exact W 27241 1487; exact W 36343 179
  exact W 35449 179; exact W 35593 191; exact W 36109 29; exact W 36109 59; exact W 34303 311; exact W 37201 1031; exact W 29023 1787; exact W 33601 857
  exact W 35899 137; exact W 35533 641; exact W 36109 11; exact W 36793 617; exact W 36109 17; exact W 35731 149; exact W 33601 1289; exact W 36109 71
  exact W 25999 1697; exact W 36529 347; exact W 35899 71; exact W 35593 197; exact W 35803 191; exact W 35839 347; exact W 36013 29; exact W 36469 281
  exact W 35593 149; exact W 36013 59; exact W 36109 41; exact W 36013 179; exact W 35839 59; exact W 36343 149; exact W 34471 431; exact W 36109 29
  exact W 35899 149; exact W 34591 1607; exact W 35593 101; exact W 36469 269

open OMA OMA.S_oeis_a219157 in
theorem OMA.b62 : ∀ n : ℕ, 36201 ≤ n → n ≤ 36300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 30493 1427; exact W 35899 101; exact W 35509 347; exact W 36013 191; exact W 34843 227; exact W 36343 137; exact W 35803 101; exact W 34501 569
  exact W 35731 239; exact W 36109 101; exact W 36109 17; exact W 36781 569; exact W 35449 191; exact W 35803 137; exact W 36013 101; exact W 36109 107
  exact W 32803 569; exact W 36529 311; exact W 33751 617; exact W 35899 107; exact W 35839 191; exact W 35803 419; exact W 31081 857; exact W 36793 569
  exact W 36109 29; exact W 36013 71; exact W 36109 59; exact W 32971 3257; exact W 35803 71; exact W 36469 239; exact W 35803 107; exact W 36109 41
  exact W 35839 197; exact W 35803 431; exact W 35593 107; exact W 36343 107; exact W 35449 197; exact W 34261 659; exact W 33601 1319; exact W 36013 227
  exact W 34159 347; exact W 36343 101; exact W 35839 101; exact W 33601 881; exact W 34963 641; exact W 36109 137; exact W 32833 569; exact W 36529 281
  exact W 36013 59; exact W 35839 137; exact W 36109 71; exact W 36013 239; exact W 35899 59; exact W 37573 1319; exact W 33619 659; exact W 35449 269
  exact W 35899 179; exact W 36109 149; exact W 36013 41; exact W 36529 269; exact W 32833 857; exact W 33619 881; exact W 34501 881; exact W 35803 461
  exact W 35839 71; exact W 37693 1427; exact W 35839 107; exact W 35731 179; exact W 35731 269; exact W 35839 431; exact W 35449 137; exact W 36343 71
  exact W 36109 41; exact W 35593 227; exact W 34513 881; exact W 35449 827; exact W 34843 239; exact W 36469 191; exact W 35731 137; exact W 34303 659
  exact W 35899 191; exact W 36013 269; exact W 36109 29; exact W 36343 59; exact W 31081 1301; exact W 36109 59; exact W 36013 137; exact W 36109 179
  exact W 32443 641; exact W 36469 179; exact W 31183 1277; exact W 35449 281; exact W 35899 197; exact W 36013 281; exact W 34213 347; exact W 37573 1277
  exact W 36013 71; exact W 34591 569; exact W 34261 1019; exact W 36109 191

open OMA OMA.S_oeis_a219157 in
theorem OMA.b63 : ∀ n : ℕ, 36301 ≤ n → n ≤ 36400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 27739 1427; exact W 36343 41; exact W 35899 101; exact W 35731 191; exact W 34651 827; exact W 36109 197; exact W 33181 521; exact W 37339 1031
  exact W 35593 179; exact W 35899 137; exact W 36109 101; exact W 35281 1031; exact W 32719 599; exact W 36343 29; exact W 34591 431; exact W 36013 101
  exact W 35839 239; exact W 35899 419; exact W 31393 821; exact W 36469 149; exact W 35533 197; exact W 36109 71; exact W 36109 107; exact W 36013 311
  exact W 35899 71; exact W 36343 17; exact W 35899 107; exact W 33181 1049; exact W 33751 1289; exact W 35899 431; exact W 35509 137; exact W 36343 11
  exact W 33769 641; exact W 36013 107; exact W 35053 641; exact W 36109 227; exact W 35731 101; exact W 36343 5; exact W 32911 857; exact W 35803 179
  exact W 35803 269; exact W 35533 809; exact W 35449 149; exact W 37201 857; exact W 36109 59; exact W 35899 149; exact W 35509 419; exact W 36343 5
  exact W 19543 2801; exact W 36529 179; exact W 35803 137; exact W 36343 3; exact W 36343 5; exact W 36343 11; exact W 36109 41; exact W 37783 1427
  exact W 35593 191; exact W 36343 5; exact W 34261 1049; exact W 36343 17; exact W 36343 3; exact W 36469 107; exact W 36343 5; exact W 34513 617
  exact W 36343 11; exact W 35509 857; exact W 36013 59; exact W 36469 101; exact W 32941 857; exact W 32413 1319; exact W 36013 179; exact W 36343 29
  exact W 36343 5; exact W 36793 419; exact W 34651 431; exact W 36343 11; exact W 36343 17; exact W 36109 269; exact W 34513 311; exact W 36529 149
  exact W 35593 197; exact W 35449 311; exact W 36109 137; exact W 36343 41; exact W 34303 347; exact W 37813 1427; exact W 36343 11; exact W 34591 599
  exact W 33811 1289; exact W 36109 281; exact W 31249 857; exact W 36529 137; exact W 36109 71; exact W 36343 17; exact W 36013 191; exact W 34369 2027
  exact W 34963 239; exact W 36469 71; exact W 35803 149; exact W 35593 269

open OMA OMA.S_oeis_a219157 in
theorem OMA.b64 : ∀ n : ℕ, 36401 ≤ n → n ≤ 36500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 36343 29; exact W 36343 59; exact W 35509 149; exact W 37021 617; exact W 35449 239; exact W 34843 521; exact W 36109 149; exact W 35839 569
  exact W 36343 11; exact W 36469 59; exact W 36343 17; exact W 36109 101; exact W 34759 827; exact W 36343 71; exact W 35593 137; exact W 37693 1277
  exact W 36013 101; exact W 29401 2339; exact W 35281 569; exact W 36109 311; exact W 32719 617; exact W 36529 107; exact W 32299 1031; exact W 36013 137
  exact W 36343 41; exact W 34759 1667; exact W 35533 149; exact W 36469 41; exact W 34033 599; exact W 36343 29; exact W 35593 419; exact W 36013 419
  exact W 30139 1049; exact W 36781 347; exact W 35839 149; exact W 35899 179; exact W 35899 269; exact W 35839 599; exact W 36013 71; exact W 36469 29
  exact W 36013 107; exact W 35509 311; exact W 34261 1091; exact W 36343 101; exact W 36343 17; exact W 36793 347; exact W 35899 137; exact W 35731 239
  exact W 33811 1319; exact W 36343 107; exact W 34369 347; exact W 36469 17; exact W 34369 521; exact W 33811 881; exact W 35593 431; exact W 36109 347
  exact W 34843 269; exact W 36469 11; exact W 36343 29; exact W 36013 149; exact W 36343 59; exact W 35803 659; exact W 36109 59; exact W 36469 5
  exact W 35509 239; exact W 36343 41; exact W 36109 179; exact W 35899 569; exact W 31543 821; exact W 36529 59; exact W 35083 347; exact W 35899 191
  exact W 34759 857; exact W 36469 5; exact W 33349 521; exact W 38713 2237; exact W 31321 1289; exact W 36469 3; exact W 36469 5; exact W 36469 11
  exact W 35839 107; exact W 36793 311; exact W 34759 431; exact W 36469 5; exact W 36343 71; exact W 36469 17; exact W 36469 3; exact W 36529 41
  exact W 36469 5; exact W 35899 197; exact W 36469 11; exact W 36343 149; exact W 22639 2309; exact W 37783 1289; exact W 35899 149; exact W 34033 821
  exact W 35803 347; exact W 36469 29; exact W 36469 5; exact W 36529 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b65 : ∀ n : ℕ, 36501 ≤ n → n ≤ 36600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35593 227; exact W 36469 11; exact W 36469 17; exact W 35053 1451; exact W 35899 101; exact W 37363 857; exact W 36343 41; exact W 22111 4799
  exact W 34471 1019; exact W 36469 41; exact W 13009 3917; exact W 36529 17; exact W 36469 11; exact W 34591 641; exact W 35593 461; exact W 35899 617
  exact W 36343 29; exact W 36529 11; exact W 35803 179; exact W 36469 17; exact W 35899 311; exact W 36343 179; exact W 35449 179; exact W 36529 5
  exact W 35449 269; exact W 35593 311; exact W 36469 29; exact W 36469 59; exact W 34843 281; exact W 37339 809; exact W 29023 1877; exact W 33349 1061
  exact W 35839 347; exact W 36529 5; exact W 36469 11; exact W 37363 827; exact W 36469 17; exact W 36529 3; exact W 36529 5; exact W 36529 11
  exact W 35899 107; exact W 36781 239; exact W 32299 1061; exact W 36529 5; exact W 36343 101; exact W 36529 17; exact W 36529 3; exact W 40129 3581
  exact W 36529 5; exact W 36013 179; exact W 36529 11; exact W 35731 821; exact W 35731 137; exact W 36781 227; exact W 35839 179; exact W 36469 29
  exact W 36343 107; exact W 36529 29; exact W 36529 5; exact W 37021 461; exact W 36013 137; exact W 36529 11; exact W 36529 17; exact W 35533 1031
  exact W 33151 569; exact W 36793 227; exact W 35803 191; exact W 34591 659; exact W 35731 419; exact W 36529 41; exact W 36469 17; exact W 37591 1019
  exact W 36529 11; exact W 35731 281; exact W 36013 281; exact W 36469 107; exact W 34963 269; exact W 38449 1871; exact W 36343 59; exact W 36529 17
  exact W 34963 809; exact W 36343 239; exact W 35509 179; exact W 36781 197; exact W 36469 29; exact W 36013 191; exact W 36529 29; exact W 36529 59
  exact W 36343 41; exact W 36781 191; exact W 35803 197; exact W 36469 41; exact W 35899 347; exact W 35533 1061; exact W 36529 11; exact W 36793 197
  exact W 36529 17; exact W 32911 1229; exact W 35281 659; exact W 36529 71

open OMA OMA.S_oeis_a219157 in
theorem OMA.b66 : ∀ n : ℕ, 36601 ≤ n → n ≤ 36700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 20479 2687; exact W 36781 179; exact W 35839 191; exact W 36013 197; exact W 34963 821; exact W 36469 137; exact W 35533 179; exact W 38329 1721
  exact W 36013 149; exact W 35803 269; exact W 36529 41; exact W 36343 269; exact W 32911 617; exact W 36793 179; exact W 35899 179; exact W 36529 29
  exact W 36343 137; exact W 36469 149; exact W 36013 101; exact W 36901 281; exact W 31513 1277; exact W 34159 821; exact W 34501 1061; exact W 36343 281
  exact W 35803 137; exact W 38653 2027; exact W 36343 71; exact W 34651 659; exact W 34591 1019; exact W 36529 101; exact W 36529 17; exact W 36781 149
  exact W 36469 41; exact W 35593 347; exact W 36013 311; exact W 36529 107; exact W 30271 1061; exact W 38569 1931; exact W 35731 227; exact W 34843 599
  exact W 36343 149; exact W 35593 1049; exact W 36469 29; exact W 36781 137; exact W 36529 29; exact W 36469 59; exact W 36529 59; exact W 36469 179
  exact W 34963 281; exact W 36931 281; exact W 31543 1277; exact W 36529 41; exact W 35731 461; exact W 36343 311; exact W 36013 107; exact W 36793 137
  exact W 36109 137; exact W 33601 1019; exact W 31081 2789; exact W 36469 191; exact W 35839 137; exact W 36901 239; exact W 35899 191; exact W 36343 107
  exact W 35803 431; exact W 36529 137; exact W 35593 179; exact W 37309 641; exact W 35593 269; exact W 34963 569; exact W 36529 71; exact W 36013 659
  exact W 34591 347; exact W 36781 107; exact W 34591 521; exact W 34213 821; exact W 35839 419; exact W 36529 149; exact W 35533 191; exact W 36781 101
  exact W 34213 617; exact W 36469 71; exact W 36469 107; exact W 35803 881; exact W 31723 827; exact W 36793 107; exact W 35899 197; exact W 34261 809
  exact W 34651 1019; exact W 36343 347; exact W 35509 197; exact W 36793 101; exact W 36529 41; exact W 36013 227; exact W 35053 821; exact W 36469 227
  exact W 36343 59; exact W 37339 641; exact W 34303 599; exact W 36109 197

open OMA OMA.S_oeis_a219157 in
theorem OMA.b67 : ∀ n : ℕ, 36701 ≤ n → n ≤ 36800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 36343 179; exact W 35083 1619; exact W 36529 29; exact W 36901 197; exact W 36469 59; exact W 36529 59; exact W 36013 347; exact W 36529 179
  exact W 34843 311; exact W 36781 71; exact W 35803 227; exact W 33619 1031; exact W 34651 1031; exact W 34843 1871; exact W 36469 41; exact W 37573 857
  exact W 35593 281; exact W 30871 1949; exact W 34261 1229; exact W 36529 191; exact W 35899 137; exact W 36781 59; exact W 34159 641; exact W 34261 821
  exact W 36343 191; exact W 36529 197; exact W 34213 419; exact W 37549 821; exact W 36013 179; exact W 36013 239; exact W 36529 101; exact W 35281 1451
  exact W 35839 149; exact W 36793 59; exact W 34651 521; exact W 35803 311; exact W 36343 197; exact W 36469 269; exact W 35593 191; exact W 36781 41
  exact W 28753 1997; exact W 36529 71; exact W 36529 107; exact W 35593 1151; exact W 34159 431; exact W 37363 617; exact W 36343 101; exact W 33601 1049
  exact W 34651 1049; exact W 36469 281; exact W 36109 107; exact W 36781 29; exact W 36469 71; exact W 36343 137; exact W 33181 1787; exact W 36529 227
  exact W 32911 641; exact W 38239 1481; exact W 35803 239; exact W 35053 569; exact W 35899 431; exact W 36343 419; exact W 33349 569; exact W 36781 17
  exact W 36529 59; exact W 35509 419; exact W 36469 149; exact W 36529 239; exact W 36343 71; exact W 36781 11; exact W 36343 107; exact W 36469 101
  exact W 35731 521; exact W 36343 431; exact W 36529 41; exact W 36781 5; exact W 36013 191; exact W 32911 1289; exact W 31321 2729; exact W 36469 311
  exact W 9679 4517; exact W 36793 11; exact W 25579 2801; exact W 34303 827; exact W 33811 1487; exact W 36781 5; exact W 32941 641; exact W 36793 5
  exact W 34513 569; exact W 36781 3; exact W 36781 5; exact W 36781 11; exact W 35899 149; exact W 36901 107; exact W 35839 239; exact W 36781 5
  exact W 36343 227; exact W 36793 5; exact W 36781 3; exact W 36901 101

open OMA OMA.S_oeis_a219157 in
theorem OMA.b68 : ∀ n : ℕ, 36801 ≤ n → n ≤ 36900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 36781 5; exact W 36793 3; exact W 36793 5; exact W 36793 11; exact W 35731 179; exact W 39043 2237; exact W 35899 227; exact W 36793 5
  exact W 32911 1949; exact W 36793 17; exact W 36793 3; exact W 37693 881; exact W 36793 5; exact W 36781 11; exact W 36793 11; exact W 36469 347
  exact W 34303 419; exact W 37339 521; exact W 31543 1319; exact W 36013 269; exact W 36343 239; exact W 36793 29; exact W 36793 5; exact W 36931 107
  exact W 36781 11; exact W 36793 11; exact W 36793 17; exact W 35509 1319; exact W 34963 311; exact W 36901 71; exact W 31723 1277; exact W 36781 17
  exact W 34651 1091; exact W 36793 41; exact W 36013 137; exact W 37693 857; exact W 36793 11; exact W 33151 1229; exact W 36781 29; exact W 36781 59
  exact W 34759 347; exact W 36901 59; exact W 34759 521; exact W 36793 17; exact W 35803 521; exact W 34849 1997; exact W 36781 11; exact W 37309 461
  exact W 36781 17; exact W 36529 107; exact W 36793 29; exact W 36793 59; exact W 33151 617; exact W 37201 347; exact W 35899 239; exact W 36013 281
  exact W 34759 1049; exact W 35839 1019; exact W 36793 11; exact W 36901 41; exact W 36793 17; exact W 33769 1031; exact W 36781 41; exact W 36793 71
  exact W 32911 659; exact W 37693 827; exact W 34591 569; exact W 36781 29; exact W 35731 569; exact W 36013 857; exact W 35509 227; exact W 36901 29
  exact W 36469 101; exact W 34303 857; exact W 36793 41; exact W 36529 347; exact W 35803 179; exact W 37309 431; exact W 35803 269; exact W 36793 29
  exact W 36343 269; exact W 36781 101; exact W 36781 17; exact W 36901 17; exact W 33601 821; exact W 35593 431; exact W 36529 179; exact W 36781 107
  exact W 34303 431; exact W 36901 11; exact W 36343 137; exact W 35509 461; exact W 34591 1151; exact W 36793 101; exact W 36793 17; exact W 36901 5
  exact W 36781 29; exact W 34471 809; exact W 36781 59; exact W 36793 107

open OMA OMA.S_oeis_a219157 in
theorem OMA.b69 : ∀ n : ℕ, 36901 ≤ n → n ≤ 37000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 24919 1997; exact W 36931 29; exact W 33619 821; exact W 36781 41; exact W 36343 281; exact W 36901 5; exact W 36013 149; exact W 37339 431
  exact W 36793 29; exact W 36901 3; exact W 36901 5; exact W 36901 11; exact W 35839 179; exact W 36931 17; exact W 35839 269; exact W 36901 5
  exact W 32443 2237; exact W 36901 17; exact W 36901 3; exact W 36931 11; exact W 36901 5; exact W 33829 1031; exact W 36901 11; exact W 35053 1871
  exact W 34843 347; exact W 36931 5; exact W 35803 281; exact W 34501 809; exact W 35731 599; exact W 36901 29; exact W 36901 5; exact W 37201 269
  exact W 36529 101; exact W 36901 11; exact W 36901 17; exact W 36931 5; exact W 33811 521; exact W 38239 1301; exact W 36343 149; exact W 36931 3
  exact W 36931 5; exact W 36931 11; exact W 35509 239; exact W 37363 419; exact W 36901 11; exact W 36931 5; exact W 36469 239; exact W 36931 17
  exact W 36931 3; exact W 37021 71; exact W 36931 5; exact W 36901 17; exact W 36931 11; exact W 35803 1151; exact W 36781 29; exact W 37573 617
  exact W 36793 41; exact W 36781 59; exact W 36901 29; exact W 36931 29; exact W 36931 5; exact W 37021 59; exact W 35839 281; exact W 36931 11
  exact W 36931 17; exact W 36109 857; exact W 36901 11; exact W 38449 1481; exact W 36901 17; exact W 36793 59; exact W 36109 431; exact W 36931 41
  exact W 35899 179; exact W 37201 227; exact W 36931 11; exact W 36529 149; exact W 35839 569; exact W 36781 197; exact W 34213 461; exact W 37021 41
  exact W 35593 347; exact W 36931 17; exact W 36901 41; exact W 36793 191; exact W 36343 107; exact W 37813 827; exact W 34591 599; exact W 36901 29
  exact W 36931 29; exact W 36931 59; exact W 33289 617; exact W 37021 29; exact W 28549 2111; exact W 36781 71; exact W 36793 101; exact W 35509 1487
  exact W 36931 11; exact W 37309 311; exact W 36931 17; exact W 32719 1427

open OMA OMA.S_oeis_a219157 in
theorem OMA.b70 : ∀ n : ℕ, 37001 ≤ n → n ≤ 37100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35803 599; exact W 36931 71; exact W 36901 17; exact W 37021 17; exact W 35281 431; exact W 36793 71; exact W 36793 107; exact W 36901 107
  exact W 31723 881; exact W 37021 11; exact W 29023 1997; exact W 35449 521; exact W 36931 41; exact W 35533 1481; exact W 34501 419; exact W 37021 5
  exact W 36901 29; exact W 36931 29; exact W 36901 59; exact W 36793 227; exact W 35839 197; exact W 37201 179; exact W 35899 281; exact W 36901 41
  exact W 34963 1031; exact W 37021 5; exact W 36781 41; exact W 37309 281; exact W 36793 59; exact W 37021 3; exact W 37021 5; exact W 37021 11
  exact W 36931 17; exact W 37693 659; exact W 34759 569; exact W 37021 5; exact W 36343 347; exact W 37021 17; exact W 37021 3; exact W 37309 269
  exact W 37021 5; exact W 36469 191; exact W 37021 11; exact W 36013 1031; exact W 35899 191; exact W 38653 1607; exact W 36931 29; exact W 33181 1289
  exact W 36931 59; exact W 37021 29; exact W 37021 5; exact W 37201 149; exact W 33769 821; exact W 37021 11; exact W 37021 17; exact W 35449 1607
  exact W 34471 431; exact W 37339 281; exact W 36343 179; exact W 36469 197; exact W 34963 1049; exact W 37021 41; exact W 35449 269; exact W 37201 137
  exact W 37021 11; exact W 36529 179; exact W 36793 137; exact W 36931 137; exact W 34303 461; exact W 37309 239; exact W 31123 1487; exact W 37021 17
  exact W 36931 71; exact W 36793 281; exact W 36901 29; exact W 37693 617; exact W 36793 71; exact W 36901 59; exact W 37021 29; exact W 37021 59
  exact W 35899 197; exact W 37309 227; exact W 35839 311; exact W 36781 101; exact W 35803 641; exact W 36469 617; exact W 37021 11; exact W 37549 461
  exact W 37021 17; exact W 34033 1019; exact W 36793 149; exact W 37021 71; exact W 35731 227; exact W 37201 107; exact W 36931 41; exact W 36793 101
  exact W 35899 599; exact W 36901 197; exact W 34513 431; exact W 37201 101

open OMA OMA.S_oeis_a219157 in
theorem OMA.b71 : ∀ n : ℕ, 37101 ≤ n → n ≤ 37200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31393 1427; exact W 36781 107; exact W 37021 41; exact W 36793 311; exact W 36931 29; exact W 38713 1607; exact W 36343 191; exact W 37021 29
  exact W 34651 1229; exact W 36931 179; exact W 36469 107; exact W 37309 197; exact W 33829 821; exact W 36901 71; exact W 36901 107; exact W 35839 1277
  exact W 32191 821; exact W 37309 191; exact W 35731 347; exact W 36529 197; exact W 35839 641; exact W 37021 101; exact W 37021 17; exact W 37363 239
  exact W 36529 149; exact W 34033 1031; exact W 35509 809; exact W 37021 107; exact W 16903 3371; exact W 37201 71; exact W 36343 197; exact W 35839 431
  exact W 36931 101; exact W 35053 2081; exact W 36781 59; exact W 37363 227; exact W 37021 29; exact W 33181 1319; exact W 37021 59; exact W 36901 239
  exact W 24979 2027; exact W 37201 59; exact W 35899 311; exact W 37021 41; exact W 36931 107; exact W 36529 617; exact W 36901 41; exact W 37339 191
  exact W 34513 659; exact W 36469 227; exact W 36793 179; exact W 36343 809; exact W 32299 809; exact W 37573 419; exact W 34759 599; exact W 35899 419
  exact W 35839 659; exact W 37021 137; exact W 36013 191; exact W 37201 41; exact W 30493 1667; exact W 34591 857; exact W 37021 71; exact W 36343 821
  exact W 36343 137; exact W 37363 197; exact W 36931 59; exact W 31321 1949; exact W 34591 1289; exact W 37021 149; exact W 36529 107; exact W 37201 29
  exact W 35449 431; exact W 31543 1877; exact W 36901 137; exact W 35899 1277; exact W 36931 41; exact W 38239 1061; exact W 33751 857; exact W 34033 1049
  exact W 36343 419; exact W 36901 281; exact W 36109 179; exact W 37201 17; exact W 37021 41; exact W 36469 239; exact W 36793 197; exact W 36529 659
  exact W 26863 1721; exact W 37201 11; exact W 35803 347; exact W 36781 137; exact W 34591 1301; exact W 35083 2111; exact W 37021 29; exact W 37201 5
  exact W 36793 101; exact W 37021 59; exact W 36901 149; exact W 37021 179

open OMA OMA.S_oeis_a219157 in
theorem OMA.b72 : ∀ n : ℕ, 37201 ≤ n → n ≤ 37300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 35839 227; exact W 37309 107; exact W 25999 2801; exact W 36901 101; exact W 36931 137; exact W 37201 5; exact W 36781 71; exact W 37309 101
  exact W 36781 107; exact W 37201 3; exact W 37201 5; exact W 37201 11; exact W 33619 599; exact W 37363 149; exact W 36931 71; exact W 37201 5
  exact W 35899 659; exact W 37201 17; exact W 37201 3; exact W 38239 1019; exact W 37201 5; exact W 36901 107; exact W 37201 11; exact W 36793 431
  exact W 33811 569; exact W 37363 137; exact W 35839 347; exact W 36781 149; exact W 36931 149; exact W 37201 29; exact W 37201 5; exact W 37339 107
  exact W 36469 191; exact W 37201 11; exact W 37201 17; exact W 35449 1787; exact W 36343 149; exact W 37309 71; exact W 34963 569; exact W 36793 149
  exact W 32563 2339; exact W 37201 41; exact W 33829 569; exact W 37591 347; exact W 37201 11; exact W 36529 239; exact W 36793 227; exact W 37021 227
  exact W 32323 821; exact W 37309 59; exact W 36343 227; exact W 37201 17; exact W 34651 1301; exact W 36793 461; exact W 36901 59; exact W 37363 107
  exact W 37021 59; exact W 35281 659; exact W 37201 29; exact W 37201 59; exact W 35899 227; exact W 37363 101; exact W 32059 1301; exact W 33811 1151
  exact W 36343 461; exact W 35839 1427; exact W 37201 11; exact W 37309 41; exact W 37201 17; exact W 36013 419; exact W 36793 239; exact W 37201 71
  exact W 35839 239; exact W 37693 419; exact W 33751 881; exact W 36469 269; exact W 34303 1487; exact W 36931 347; exact W 35593 281; exact W 37309 29
  exact W 30853 1607; exact W 35899 461; exact W 37201 41; exact W 35803 1481; exact W 36931 59; exact W 38713 1427; exact W 35899 347; exact W 37201 29
  exact W 36931 179; exact W 37021 269; exact W 36469 137; exact W 37309 17; exact W 36529 191; exact W 35731 521; exact W 37021 137; exact W 36469 827
  exact W 32443 809; exact W 37309 11; exact W 36343 239; exact W 35593 569

open OMA OMA.S_oeis_a219157 in
theorem OMA.b73 : ∀ n : ℕ, 37301 ≤ n → n ≤ 37400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34843 1229; exact W 37201 101; exact W 37201 17; exact W 37309 5; exact W 37021 71; exact W 36013 431; exact W 36469 419; exact W 37201 107
  exact W 31123 1031; exact W 37339 29; exact W 34843 617; exact W 36901 137; exact W 36931 191; exact W 37309 5; exact W 35449 311; exact W 38923 1607
  exact W 37201 29; exact W 37309 3; exact W 37309 5; exact W 37309 11; exact W 33619 617; exact W 37339 17; exact W 34759 641; exact W 37309 5
  exact W 36931 197; exact W 37309 17; exact W 37309 3; exact W 37339 11; exact W 37309 5; exact W 36793 179; exact W 37309 11; exact W 37021 311
  exact W 35899 239; exact W 37339 5; exact W 36931 101; exact W 36529 269; exact W 34759 1289; exact W 37309 29; exact W 37309 5; exact W 38569 1229
  exact W 36793 137; exact W 37309 11; exact W 37309 17; exact W 37339 5; exact W 35731 269; exact W 37363 17; exact W 33151 1049; exact W 37339 3
  exact W 37339 5; exact W 37339 11; exact W 36529 137; exact W 37363 11; exact W 37309 11; exact W 37339 5; exact W 36901 227; exact W 37339 17
  exact W 37339 3; exact W 37363 5; exact W 37339 5; exact W 37309 17; exact W 37339 11; exact W 36931 431; exact W 36469 149; exact W 37591 227
  exact W 37201 41; exact W 36793 191; exact W 37309 29; exact W 37363 5; exact W 37339 5; exact W 37549 179; exact W 29023 2087; exact W 37363 3
  exact W 37363 5; exact W 37363 11; exact W 37309 11; exact W 37573 197; exact W 37309 17; exact W 37363 5; exact W 37021 179; exact W 37363 17
  exact W 37363 3; exact W 37573 191; exact W 37363 5; exact W 36793 197; exact W 37363 11; exact W 36529 857; exact W 36781 101; exact W 38449 1061
  exact W 36793 149; exact W 37339 17; exact W 37309 41; exact W 37363 29; exact W 37363 5; exact W 37573 179; exact W 34759 659; exact W 37363 11
  exact W 37363 17; exact W 37339 59; exact W 36793 101; exact W 37549 149

open OMA OMA.S_oeis_a219157 in
theorem OMA.b74 : ∀ n : ℕ, 37401 ≤ n → n ≤ 37500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 36013 347; exact W 36469 311; exact W 37201 101; exact W 37363 41; exact W 37339 11; exact W 44533 7127; exact W 37363 11; exact W 34261 1049
  exact W 36931 239; exact W 37339 71; exact W 37309 17; exact W 37549 137; exact W 34849 641; exact W 37363 17; exact W 37201 107; exact W 37309 107
  exact W 36343 179; exact W 38239 821; exact W 36343 269; exact W 34849 857; exact W 37363 29; exact W 37363 59; exact W 36781 107; exact W 37573 149
  exact W 37309 29; exact W 37339 29; exact W 37309 59; exact W 37201 227; exact W 37363 11; exact W 38239 809; exact W 37363 17; exact W 37309 41
  exact W 34471 1481; exact W 37363 71; exact W 36793 107; exact W 37573 137; exact W 37201 59; exact W 36901 179; exact W 36901 269; exact W 37339 101
  exact W 37339 17; exact W 37549 107; exact W 34159 821; exact W 35593 617; exact W 37363 41; exact W 37339 107; exact W 37201 41; exact W 37549 101
  exact W 37021 107; exact W 37363 29; exact W 37309 71; exact W 37021 431; exact W 35839 269; exact W 37591 137; exact W 37339 29; exact W 35533 641
  exact W 37339 59; exact W 37309 149; exact W 35593 311; exact W 38611 1151; exact W 34033 857; exact W 37339 41; exact W 36901 281; exact W 37363 101
  exact W 37363 17; exact W 37573 107; exact W 36343 281; exact W 37021 149; exact W 36931 269; exact W 37363 107; exact W 36109 227; exact W 37573 101
  exact W 37309 41; exact W 36901 191; exact W 37201 137; exact W 37339 137; exact W 34963 419; exact W 37549 71; exact W 37363 29; exact W 35053 809
  exact W 37363 59; exact W 37201 281; exact W 37309 29; exact W 37591 107; exact W 37201 71; exact W 37363 41; exact W 36793 347; exact W 37339 149
  exact W 36343 191; exact W 37549 59; exact W 31543 1487; exact W 36901 197; exact W 36931 281; exact W 36343 1151; exact W 34369 521; exact W 37693 197
  exact W 36901 149; exact W 36781 239; exact W 37201 149; exact W 37363 137

open OMA OMA.S_oeis_a219157 in
theorem OMA.b75 : ∀ n : ℕ, 37501 ≤ n → n ≤ 37600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 24979 2087; exact W 37573 71; exact W 37339 41; exact W 37201 101; exact W 37363 71; exact W 37309 197; exact W 36901 101; exact W 37549 41
  exact W 36793 179; exact W 36793 239; exact W 37309 101; exact W 37363 149; exact W 37339 29; exact W 37573 59; exact W 35839 419; exact W 37339 59
  exact W 35899 809; exact W 37339 179; exact W 31153 1061; exact W 37549 29; exact W 35053 617; exact W 37309 71; exact W 37309 107; exact W 35803 1721
  exact W 36343 197; exact W 42073 4547; exact W 37363 41; exact W 35731 599; exact W 32911 2309; exact W 37339 191; exact W 35449 347; exact W 37549 17
  exact W 35449 521; exact W 35053 827; exact W 28573 4481; exact W 37339 197; exact W 37363 29; exact W 37549 11; exact W 34303 809; exact W 37363 59
  exact W 37339 101; exact W 37363 179; exact W 36901 107; exact W 37549 5; exact W 37309 59; exact W 35839 569; exact W 35509 1019; exact W 37309 239
  exact W 34963 431; exact W 37591 41; exact W 35083 617; exact W 37339 71; exact W 37339 107; exact W 37549 5; exact W 37309 41; exact W 37573 17
  exact W 36793 191; exact W 37549 3; exact W 37549 5; exact W 37549 11; exact W 27919 1607; exact W 37573 11; exact W 35839 431; exact W 37549 5
  exact W 37363 101; exact W 37549 17; exact W 37549 3; exact W 37573 5; exact W 37549 5; exact W 36529 347; exact W 37549 11; exact W 36931 641
  exact W 36931 107; exact W 37591 17; exact W 37339 59; exact W 37363 71; exact W 37363 107; exact W 37573 5; exact W 37549 5; exact W 37591 11
  exact W 36793 197; exact W 37573 3; exact W 37573 5; exact W 37573 11; exact W 37339 41; exact W 37591 5; exact W 36343 311; exact W 37573 5
  exact W 33331 2129; exact W 37573 17; exact W 37573 3; exact W 37693 101; exact W 37573 5; exact W 37021 191; exact W 37573 11; exact W 37591 5
  exact W 35731 311; exact W 38239 641; exact W 37363 59; exact W 37591 3

open OMA OMA.S_oeis_a219157 in
theorem OMA.b76 : ∀ n : ℕ, 37601 ≤ n → n ≤ 37700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37591 5; exact W 37591 11; exact W 37573 5; exact W 37783 179; exact W 37201 101; exact W 37591 5; exact W 37573 17; exact W 37591 17
  exact W 37591 3; exact W 38671 1061; exact W 37591 5; exact W 37309 101; exact W 37591 11; exact W 37573 41; exact W 37549 11; exact W 37813 197
  exact W 37573 11; exact W 36901 239; exact W 36781 419; exact W 37591 29; exact W 37591 5; exact W 37693 71; exact W 37339 71; exact W 37591 11
  exact W 37591 17; exact W 35839 1787; exact W 37201 71; exact W 38449 821; exact W 37201 107; exact W 37309 107; exact W 37573 29; exact W 37591 41
  exact W 27919 1619; exact W 37693 59; exact W 37591 11; exact W 37549 29; exact W 37363 137; exact W 37021 617; exact W 37573 11; exact W 38239 599
  exact W 37573 17; exact W 37591 17; exact W 37021 311; exact W 37573 71; exact W 32719 821; exact W 37783 137; exact W 37363 71; exact W 37201 149
  exact W 37591 29; exact W 37591 59; exact W 37549 17; exact W 37693 41; exact W 36529 281; exact W 35803 617; exact W 37573 41; exact W 37549 107
  exact W 37591 11; exact W 38749 1091; exact W 37591 17; exact W 37573 29; exact W 37363 149; exact W 37591 71; exact W 37309 59; exact W 37693 29
  exact W 37549 29; exact W 37363 101; exact W 37549 59; exact W 34501 3167; exact W 35803 311; exact W 38239 569; exact W 32563 1277; exact W 37549 41
  exact W 37591 41; exact W 37573 101; exact W 37573 17; exact W 37693 17; exact W 35593 521; exact W 37591 29; exact W 37201 239; exact W 37573 107
  exact W 32719 827; exact W 37693 11; exact W 35839 461; exact W 37363 107; exact W 35083 1301; exact W 37549 137; exact W 36793 149; exact W 37693 5
  exact W 37573 29; exact W 35839 617; exact W 37573 59; exact W 37591 101; exact W 37591 17; exact W 38713 1019; exact W 36931 191; exact W 37573 41
  exact W 37339 179; exact W 37693 5; exact W 36013 281; exact W 38749 1049

open OMA OMA.S_oeis_a219157 in
theorem OMA.b77 : ∀ n : ℕ, 37701 ≤ n → n ≤ 37800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 36793 227; exact W 37693 3; exact W 37693 5; exact W 37693 11; exact W 36343 227; exact W 37813 107; exact W 37591 29; exact W 37693 5
  exact W 37591 59; exact W 37693 17; exact W 37693 3; exact W 37783 71; exact W 37693 5; exact W 37591 41; exact W 37693 11; exact W 36109 1607
  exact W 37363 59; exact W 38239 521; exact W 36931 197; exact W 37309 137; exact W 37363 179; exact W 37693 29; exact W 37693 5; exact W 37783 59
  exact W 35449 569; exact W 37693 11; exact W 37693 17; exact W 37591 137; exact W 34963 461; exact W 38329 599; exact W 36343 347; exact W 33829 1301
  exact W 37591 71; exact W 37693 41; exact W 37309 71; exact W 39163 1427; exact W 37693 11; exact W 37201 179; exact W 37201 269; exact W 37591 149
  exact W 28099 1607; exact W 37783 41; exact W 37339 101; exact W 37693 17; exact W 37363 191; exact W 37549 197; exact W 37573 29; exact W 38569 821
  exact W 37201 137; exact W 37573 59; exact W 37693 29; exact W 37693 59; exact W 36931 137; exact W 37783 29; exact W 37591 41; exact W 37309 149
  exact W 37363 197; exact W 37339 419; exact W 37693 11; exact W 38329 569; exact W 37693 17; exact W 37549 71; exact W 37549 107; exact W 37693 71
  exact W 37591 29; exact W 37783 17; exact W 37363 101; exact W 37591 59; exact W 36931 419; exact W 37591 179; exact W 29209 1427; exact W 37783 11
  exact W 36529 311; exact W 37363 137; exact W 37693 41; exact W 37549 227; exact W 36343 239; exact W 37783 5; exact W 34471 827; exact W 37693 29
  exact W 33619 2081; exact W 37591 191; exact W 34369 569; exact W 37813 29; exact W 37549 59; exact W 37573 71; exact W 37573 107; exact W 37783 5
  exact W 37363 71; exact W 38449 659; exact W 37363 107; exact W 37783 3; exact W 37783 5; exact W 37783 11; exact W 37693 17; exact W 37813 17
  exact W 37201 149; exact W 37783 5; exact W 33181 2309; exact W 37783 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b78 : ∀ n : ℕ, 37801 ≤ n → n ≤ 37900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37783 3; exact W 37813 11; exact W 37783 5; exact W 37591 71; exact W 37783 11; exact W 36529 1277; exact W 37201 101; exact W 37813 5
  exact W 37693 29; exact W 37363 149; exact W 37693 59; exact W 37783 29; exact W 37783 5; exact W 37993 179; exact W 35731 521; exact W 37783 11
  exact W 37783 17; exact W 37813 5; exact W 37573 41; exact W 38239 419; exact W 34513 827; exact W 37813 3; exact W 37813 5; exact W 37813 11
  exact W 36931 149; exact W 38653 827; exact W 37783 11; exact W 37813 5; exact W 35731 1049; exact W 37813 17; exact W 37813 3; exact W 38449 617
  exact W 37813 5; exact W 37783 17; exact W 37813 11; exact W 35839 1997; exact W 37591 41; exact W 40429 2591; exact W 36931 227; exact W 31849 1997
  exact W 37783 29; exact W 37813 29; exact W 37813 5; exact W 37993 149; exact W 35449 599; exact W 37813 11; exact W 37813 17; exact W 37021 827
  exact W 37783 11; exact W 38449 599; exact W 37783 17; exact W 37549 101; exact W 36931 461; exact W 37813 41; exact W 36781 179; exact W 37993 137
  exact W 37813 11; exact W 30841 2339; exact W 37021 419; exact W 37591 269; exact W 34159 617; exact W 38461 599; exact W 33619 1061; exact W 37813 17
  exact W 37783 41; exact W 35839 2027; exact W 37693 29; exact W 38329 461; exact W 36793 269; exact W 37783 29; exact W 37813 29; exact W 37813 59
  exact W 32911 827; exact W 38923 1049; exact W 37591 71; exact W 37573 101; exact W 37339 269; exact W 37309 569; exact W 37813 11; exact W 38449 569
  exact W 37813 17; exact W 37309 191; exact W 37021 431; exact W 37813 71; exact W 37783 17; exact W 37993 107; exact W 37339 137; exact W 30871 2339
  exact W 37591 149; exact W 37783 107; exact W 36529 227; exact W 37993 101; exact W 34369 881; exact W 37591 101; exact W 37813 41; exact W 37549 347
  exact W 34303 599; exact W 38329 431; exact W 37783 29; exact W 37813 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b79 : ∀ n : ℕ, 37901 ≤ n → n ≤ 38000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37783 59; exact W 37591 311; exact W 37549 59; exact W 38713 809; exact W 37309 149; exact W 37783 41; exact W 37693 107; exact W 37339 569
  exact W 31723 1031; exact W 38329 419; exact W 37363 137; exact W 37591 107; exact W 35731 1091; exact W 37813 101; exact W 37813 17; exact W 39343 1427
  exact W 37201 179; exact W 37201 239; exact W 36781 569; exact W 37813 107; exact W 35839 347; exact W 37993 71; exact W 35839 521; exact W 35281 881
  exact W 37783 71; exact W 37309 617; exact W 37573 59; exact W 38239 311; exact W 37813 29; exact W 37339 197; exact W 37813 59; exact W 37783 149
  exact W 32971 827; exact W 37993 59; exact W 37339 149; exact W 37813 41; exact W 35899 1019; exact W 37591 347; exact W 37693 41; exact W 38461 521
  exact W 34513 857; exact W 36901 347; exact W 37549 197; exact W 36793 1151; exact W 37591 59; exact W 39373 1427; exact W 37783 41; exact W 34261 1229
  exact W 37591 179; exact W 37813 137; exact W 37309 107; exact W 37993 41; exact W 37549 101; exact W 37363 197; exact W 37813 71; exact W 37339 617
  exact W 37783 29; exact W 38239 281; exact W 37363 149; exact W 37783 59; exact W 37339 311; exact W 37813 149; exact W 36781 197; exact W 37993 29
  exact W 37201 191; exact W 34513 1151; exact W 37693 137; exact W 37549 419; exact W 37363 101; exact W 38239 269; exact W 31543 1607; exact W 36931 347
  exact W 37591 191; exact W 37783 191; exact W 37549 71; exact W 37993 17; exact W 37813 41; exact W 28621 3119; exact W 36781 599; exact W 37783 197
  exact W 37339 107; exact W 37993 11; exact W 35899 521; exact W 37573 137; exact W 37783 101; exact W 36109 1877; exact W 37813 29; exact W 37993 5
  exact W 37201 197; exact W 37813 59; exact W 37693 149; exact W 37813 179; exact W 28351 1607; exact W 38611 617; exact W 37591 101; exact W 37783 71
  exact W 37783 107; exact W 37993 5; exact W 37573 71; exact W 38239 239

open OMA OMA.S_oeis_a219157 in
theorem OMA.b80 : ∀ n : ℕ, 38001 ≤ n → n ≤ 38100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37573 107; exact W 37993 3; exact W 37993 5; exact W 37993 11; exact W 37363 107; exact W 42223 4217; exact W 36931 269; exact W 37993 5
  exact W 33751 2129; exact W 37993 17; exact W 37993 3; exact W 38239 227; exact W 37993 5; exact W 37693 107; exact W 37993 11; exact W 36529 1487
  exact W 37591 71; exact W 38329 311; exact W 37783 59; exact W 37573 149; exact W 35899 1061; exact W 37993 29; exact W 37993 5; exact W 39043 1019
  exact W 37309 179; exact W 37993 11; exact W 37993 17; exact W 37201 827; exact W 37783 41; exact W 38449 419; exact W 32323 1427; exact W 36469 521
  exact W 37339 347; exact W 37993 41; exact W 35449 431; exact W 38653 617; exact W 37993 11; exact W 37591 149; exact W 37201 419; exact W 37813 227
  exact W 10939 4517; exact W 38239 197; exact W 34759 821; exact W 37993 17; exact W 37591 227; exact W 34129 3917; exact W 37693 59; exact W 38239 191
  exact W 37813 59; exact W 36793 419; exact W 37993 29; exact W 37993 59; exact W 32911 857; exact W 38653 599; exact W 37339 179; exact W 37339 239
  exact W 37783 137; exact W 37201 857; exact W 37993 11; exact W 38239 179; exact W 37993 17; exact W 37021 347; exact W 37201 431; exact W 37993 71
  exact W 34651 569; exact W 38923 857; exact W 37783 71; exact W 29881 2729; exact W 37591 239; exact W 37549 521; exact W 34369 617; exact W 38671 599
  exact W 37309 191; exact W 36781 431; exact W 37993 41; exact W 36469 1607; exact W 36931 191; exact W 39229 1151; exact W 37363 179; exact W 37993 29
  exact W 37783 149; exact W 37813 269; exact W 36901 197; exact W 38653 569; exact W 35449 659; exact W 37783 101; exact W 37813 137; exact W 36469 1619
  exact W 34963 521; exact W 38239 149; exact W 32143 1487; exact W 36529 521; exact W 34759 1667; exact W 37993 101; exact W 37993 17; exact W 38713 617
  exact W 37813 71; exact W 31081 2339; exact W 36901 599; exact W 37993 107

open OMA OMA.S_oeis_a219157 in
theorem OMA.b81 : ∀ n : ℕ, 38101 ≤ n → n ≤ 38200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 28099 1667; exact W 38239 137; exact W 37339 191; exact W 37783 107; exact W 36343 881; exact W 36109 1997; exact W 35593 419; exact W 38569 461
  exact W 37993 29; exact W 37573 179; exact W 37993 59; exact W 37693 419; exact W 36931 197; exact W 38461 347; exact W 35839 569; exact W 37993 41
  exact W 32803 2657; exact W 37549 569; exact W 37693 71; exact W 39841 1721; exact W 37693 107; exact W 37549 191; exact W 37201 461; exact W 37813 311
  exact W 30391 1289; exact W 40153 2027; exact W 37363 191; exact W 37591 179; exact W 37591 269; exact W 37993 137; exact W 37309 137; exact W 38239 107
  exact W 34849 821; exact W 37813 107; exact W 37993 71; exact W 37309 827; exact W 37783 59; exact W 38239 101; exact W 37591 137; exact W 37693 149
  exact W 37783 179; exact W 37993 149; exact W 36781 227; exact W 38713 569; exact W 37549 149; exact W 37573 191; exact W 37693 227; exact W 37549 599
  exact W 34303 641; exact W 38329 179; exact W 37363 197; exact W 37309 281; exact W 37591 281; exact W 37693 461; exact W 37549 101; exact W 40153 1997
  exact W 37993 41; exact W 36901 419; exact W 37021 569; exact W 37813 347; exact W 37339 137; exact W 39043 881; exact W 22159 4001; exact W 37591 191
  exact W 37783 191; exact W 37549 617; exact W 37993 29; exact W 38239 71; exact W 37573 149; exact W 37993 59; exact W 37813 179; exact W 37993 179
  exact W 34759 569; exact W 39841 1667; exact W 36931 311; exact W 36793 461; exact W 37783 197; exact W 36901 1277; exact W 37573 101; exact W 38239 59
  exact W 36793 347; exact W 37591 197; exact W 36901 641; exact W 37993 191; exact W 37363 137; exact W 39043 857; exact W 37783 101; exact W 36931 419
  exact W 35731 1229; exact W 37993 197; exact W 37549 107; exact W 38329 137; exact W 36469 431; exact W 37783 137; exact W 37993 101; exact W 37339 857
  exact W 37591 101; exact W 38239 41; exact W 35803 599; exact W 35053 1049

open OMA OMA.S_oeis_a219157 in
theorem OMA.b82 : ∀ n : ℕ, 38201 ≤ n → n ≤ 38300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37363 419; exact W 37783 419; exact W 37309 149; exact W 40153 1949; exact W 36529 419; exact W 37993 71; exact W 37993 107; exact W 37591 617
  exact W 37783 71; exact W 38239 29; exact W 37783 107; exact W 35731 827; exact W 37591 311; exact W 37783 431; exact W 37573 107; exact W 39043 827
  exact W 37813 101; exact W 34261 1319; exact W 37021 599; exact W 37993 227; exact W 30559 1277; exact W 38239 17; exact W 33619 1151; exact W 37813 137
  exact W 37363 431; exact W 36529 1697; exact W 36793 239; exact W 38239 11; exact W 37993 59; exact W 37783 149; exact W 37693 269; exact W 37993 239
  exact W 37591 107; exact W 38239 5; exact W 35839 599; exact W 36529 569; exact W 37783 227; exact W 36109 2129; exact W 37993 41; exact W 38671 431
  exact W 37813 107; exact W 37309 311; exact W 37549 347; exact W 38239 5; exact W 35731 419; exact W 41413 3167; exact W 37339 227; exact W 38239 3
  exact W 38239 5; exact W 38239 11; exact W 33289 827; exact W 38449 197; exact W 36529 431; exact W 38239 5; exact W 37693 281; exact W 38239 17
  exact W 38239 3; exact W 38329 71; exact W 38239 5; exact W 37813 149; exact W 38239 11; exact W 37993 269; exact W 36901 227; exact W 38461 197
  exact W 37549 179; exact W 37693 191; exact W 37993 137; exact W 38239 29; exact W 38239 5; exact W 38329 59; exact W 37363 227; exact W 38239 11
  exact W 38239 17; exact W 37993 281; exact W 37201 179; exact W 40153 1877; exact W 37993 71; exact W 37021 419; exact W 33601 2339; exact W 38239 41
  exact W 28279 1667; exact W 38461 179; exact W 38239 11; exact W 37693 197; exact W 37591 347; exact W 34759 3527; exact W 29401 1481; exact W 38329 41
  exact W 37693 149; exact W 38239 17; exact W 37993 149; exact W 37693 599; exact W 36931 227; exact W 38713 419; exact W 37339 239; exact W 37993 101
  exact W 38239 29; exact W 38239 59; exact W 37693 101; exact W 38329 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b83 : ∀ n : ℕ, 38301 ≤ n → n ≤ 38400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 31513 1697; exact W 35839 821; exact W 37021 641; exact W 37993 311; exact W 38239 11; exact W 38653 347; exact W 38239 17; exact W 37591 239
  exact W 35731 1289; exact W 38239 71; exact W 33349 827; exact W 38329 17; exact W 37549 191; exact W 37993 107; exact W 37693 311; exact W 36529 1787
  exact W 35803 419; exact W 38329 11; exact W 37363 239; exact W 37783 179; exact W 38239 41; exact W 37021 1301; exact W 34369 659; exact W 38329 5
  exact W 37201 281; exact W 38239 29; exact W 31729 3299; exact W 37309 1019; exact W 32143 1031; exact W 38569 239; exact W 37783 137; exact W 34501 1277
  exact W 35731 1301; exact W 38329 5; exact W 37693 107; exact W 39163 827; exact W 37573 191; exact W 38329 3; exact W 38329 5; exact W 38329 11
  exact W 38239 17; exact W 38449 107; exact W 23059 3821; exact W 38329 5; exact W 37783 281; exact W 38329 17; exact W 38329 3; exact W 38449 101
  exact W 38329 5; exact W 37813 179; exact W 38329 11; exact W 37783 569; exact W 35839 419; exact W 38461 107; exact W 38239 29; exact W 37783 191
  exact W 38239 59; exact W 38329 29; exact W 38329 5; exact W 38461 101; exact W 37813 137; exact W 38329 11; exact W 38329 17; exact W 34513 3851
  exact W 36931 239; exact W 38713 347; exact W 35899 617; exact W 34501 1289; exact W 35731 1319; exact W 38329 41; exact W 37549 137; exact W 38569 197
  exact W 38329 11; exact W 37783 197; exact W 37993 191; exact W 38239 137; exact W 34963 569; exact W 38449 71; exact W 37783 149; exact W 38329 17
  exact W 38239 71; exact W 37813 569; exact W 37309 179; exact W 38611 227; exact W 37309 269; exact W 37813 191; exact W 38329 29; exact W 38329 59
  exact W 37783 101; exact W 38449 59; exact W 35083 827; exact W 37549 281; exact W 35839 1277; exact W 37573 821; exact W 38329 11; exact W 45343 6947
  exact W 38329 17; exact W 37591 269; exact W 37201 599; exact W 38329 71

open OMA OMA.S_oeis_a219157 in
theorem OMA.b84 : ∀ n : ℕ, 38401 ≤ n → n ≤ 38500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 24979 2237; exact W 38461 59; exact W 38239 41; exact W 37993 137; exact W 37783 311; exact W 37549 857; exact W 36793 269; exact W 38449 41
  exact W 37813 149; exact W 37693 239; exact W 38329 41; exact W 37993 419; exact W 38239 29; exact W 38611 197; exact W 37339 269; exact W 38329 29
  exact W 35839 1289; exact W 38239 179; exact W 37993 71; exact W 38449 29; exact W 37993 107; exact W 34591 1277; exact W 36781 821; exact W 37993 431
  exact W 37783 107; exact W 38653 227; exact W 36343 521; exact W 35281 1049; exact W 37591 419; exact W 38329 101; exact W 38329 17; exact W 38449 17
  exact W 37309 281; exact W 37591 281; exact W 37813 311; exact W 38329 107; exact W 37363 179; exact W 38449 11; exact W 37363 269; exact W 37993 149
  exact W 38239 101; exact W 37783 659; exact W 37549 149; exact W 38449 5; exact W 38329 29; exact W 36469 659; exact W 38329 59; exact W 37591 857
  exact W 31543 1151; exact W 38461 11; exact absurd (by decide) hn; exact W 38329 41; exact W 38239 107; exact W 38449 5; exact W 37813 107; exact W 38461 5
  exact W 37693 191; exact W 38449 3; exact W 38449 5; exact W 38449 11; exact W 34759 617; exact W 38569 107; exact W 37339 281; exact W 38449 5
  exact W 36343 1061; exact W 38461 5; exact W 38449 3; exact W 38569 101; exact W 38449 5; exact W 38461 3; exact W 38461 5; exact W 38461 11
  exact W 33619 809; exact W 38611 137; exact W 38239 59; exact W 38461 5; exact W 37783 347; exact W 38461 17; exact W 38461 3; exact W 38671 191
  exact W 38461 5; exact W 38449 11; exact W 38461 11; exact W 36343 2141; exact W 38239 41; exact W 38713 227; exact W 37363 281; exact W 36781 569
  exact W 34591 1949; exact W 38461 29; exact W 38461 5; exact W 38671 179; exact W 38449 11; exact W 38461 11; exact W 38461 17; exact W 36469 2027
  exact W 35731 461; exact W 38569 71; exact W 37783 179; exact W 38449 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b85 : ∀ n : ℕ, 38501 ≤ n → n ≤ 38600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37363 569; exact W 38461 41; exact W 38329 29; exact W 38611 107; exact W 38461 11; exact W 38329 59; exact W 38449 29; exact W 38449 59
  exact W 37363 191; exact W 38569 59; exact W 35083 857; exact W 38461 17; exact W 38239 137; exact W 37993 521; exact W 38449 11; exact W 38653 137
  exact W 38449 17; exact W 34651 1289; exact W 38461 29; exact W 38461 59; exact W 37339 197; exact W 38671 149; exact W 38239 71; exact W 37591 311
  exact W 36343 1091; exact W 38329 197; exact W 38461 11; exact W 38569 41; exact W 38461 17; exact W 37993 179; exact W 38449 41; exact W 38461 71
  exact W 30871 1277; exact W 38671 137; exact W 35899 659; exact W 38449 29; exact W 38239 149; exact W 37309 1229; exact W 26953 1931; exact W 38569 29
  exact W 37993 137; exact W 38329 71; exact W 38461 41; exact W 35083 3461; exact W 37363 197; exact W 38653 107; exact W 37783 191; exact W 38461 29
  exact W 36931 809; exact W 38449 101; exact W 38449 17; exact W 38569 17; exact W 37309 311; exact W 35281 1091; exact W 37993 281; exact W 38449 107
  exact W 34963 599; exact W 38569 11; exact W 32611 1487; exact W 38239 107; exact W 37363 599; exact W 38461 101; exact W 38461 17; exact W 38569 5
  exact W 38449 29; exact W 37993 191; exact W 38449 59; exact W 38461 107; exact W 35803 461; exact W 38611 41; exact W 37783 197; exact W 38449 41
  exact W 37339 617; exact W 38569 5; exact W 38329 41; exact W 38713 137; exact W 38461 29; exact W 38569 3; exact W 38569 5; exact W 38569 11
  exact W 33619 827; exact W 38611 29; exact W 37339 311; exact W 38569 5; exact W 36931 827; exact W 38569 17; exact W 38569 3; exact W 39229 641
  exact W 38569 5; exact W 37783 269; exact W 38569 11; exact W 37993 599; exact W 38239 59; exact W 38611 17; exact W 34471 1031; exact W 37339 419
  exact W 38239 179; exact W 38569 29; exact W 38569 5; exact W 38611 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b86 : ∀ n : ℕ, 38601 ≤ n → n ≤ 38700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37813 197; exact W 38569 11; exact W 38569 17; exact W 37783 821; exact W 37783 137; exact W 38611 5; exact W 37363 311; exact W 36901 569
  exact W 33151 2729; exact W 38569 41; exact W 36529 347; exact W 38653 41; exact W 38569 11; exact W 37573 347; exact W 37993 311; exact W 38611 5
  exact W 36931 281; exact W 40699 2081; exact W 36343 569; exact W 38611 3; exact W 38611 5; exact W 38611 11; exact W 38449 29; exact W 38653 29
  exact W 38461 41; exact W 38611 5; exact W 38569 29; exact W 38611 17; exact W 38611 3; exact W 38671 41; exact W 38611 5; exact W 38329 101
  exact W 38611 11; exact W 37993 641; exact W 38569 11; exact W 38653 17; exact W 38569 17; exact W 38461 59; exact W 37021 809; exact W 38611 29
  exact W 38611 5; exact W 38653 11; exact W 38239 101; exact W 38611 11; exact W 38611 17; exact W 38449 197; exact W 37573 179; exact W 38653 5
  exact W 37693 239; exact W 38329 107; exact W 38569 41; exact W 38611 41; exact W 30091 1427; exact W 38671 17; exact W 38611 11; exact W 38569 29
  exact W 37339 659; exact W 38653 5; exact W 36793 311; exact W 38671 11; exact W 31513 1787; exact W 38653 3; exact W 38653 5; exact W 38653 11
  exact W 38239 71; exact W 38671 5; exact W 38239 107; exact W 38653 5; exact W 38611 29; exact W 38653 17; exact W 38653 3; exact W 38713 41
  exact W 38653 5; exact W 38461 71; exact W 38653 11; exact W 38671 5; exact W 38611 11; exact W 38749 71; exact W 38611 17; exact W 38671 3
  exact W 38671 5; exact W 38671 11; exact W 38653 5; exact W 38713 29; exact W 38569 29; exact W 38671 5; exact W 38653 17; exact W 38671 17
  exact W 38671 3; exact W 38749 59; exact W 38671 5; exact W 38569 41; exact W 38671 11; exact W 38653 41; exact W 38449 41; exact W 38713 17
  exact W 38653 11; exact W 38611 29; exact W 33601 2549; exact W 38671 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b87 : ∀ n : ℕ, 38701 ≤ n → n ≤ 38800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 38671 5; exact W 38713 11; exact W 30139 2141; exact W 38671 11; exact W 38671 17; exact W 38569 137; exact W 38461 41; exact W 38713 5
  exact W 37993 179; exact W 37993 239; exact W 38653 29; exact W 38671 41; exact W 38611 17; exact W 39373 659; exact W 38671 11; exact W 37783 311
  exact W 38239 239; exact W 38713 5; exact W 38653 11; exact W 38749 29; exact W 38653 17; exact W 38713 3; exact W 38713 5; exact W 38713 11
  exact W 37363 227; exact W 38923 197; exact W 38611 29; exact W 38713 5; exact W 38671 29; exact W 38713 17; exact W 38713 3; exact W 38749 17
  exact W 38713 5; exact W 38611 41; exact W 38713 11; exact W 37309 1427; exact W 38671 11; exact W 38749 11; exact W 38671 17; exact W 38653 29
  exact W 35839 1451; exact W 38713 29; exact W 38713 5; exact W 38749 5; exact W 38461 71; exact W 38713 11; exact W 38713 17; exact W 38611 137
  exact W 32563 1031; exact W 39841 1091; exact W 37363 347; exact W 38449 101; exact W 38671 41; exact W 38749 5; exact W 38653 17; exact W 39373 617
  exact W 38713 11; exact W 38749 3; exact W 38749 5; exact W 38749 11; exact W 33619 857; exact W 39043 281; exact W 34159 1151; exact W 38749 5
  exact W 35803 1481; exact W 38749 17; exact W 38749 3; exact W 39229 461; exact W 38749 5; exact W 38449 107; exact W 38749 11; exact W 38713 59
  exact W 38671 17; exact W 38923 149; exact W 38611 41; exact W 38653 41; exact W 38239 269; exact W 38749 29; exact W 38749 5; exact W 39241 461
  exact W 38713 17; exact W 38749 11; exact W 38749 17; exact W 38713 71; exact W 38611 29; exact W 38923 137; exact W 38671 29; exact W 38611 59
  exact W 38671 59; exact W 38749 41; exact W 33829 827; exact W 39841 1049; exact W 38749 11; exact W 38671 41; exact W 38713 41; exact W 38569 227
  exact W 37363 239; exact W 39229 431; exact W 32371 1607; exact W 38749 17

open OMA OMA.S_oeis_a219157 in
theorem OMA.b88 : ∀ n : ℕ, 38801 ≤ n → n ≤ 38900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 38239 281; exact W 38653 149; exact W 38449 59; exact W 39043 239; exact W 38569 59; exact W 37549 419; exact W 38749 29; exact W 38749 59
  exact W 34963 641; exact W 39229 419; exact W 36343 617; exact W 38239 191; exact W 38671 71; exact W 38713 101; exact W 38749 11; exact W 38923 107
  exact W 38749 17; exact W 37021 599; exact W 38461 179; exact W 38749 71; exact W 28099 1787; exact W 38923 101; exact W 33619 1301; exact W 38611 71
  exact W 38611 107; exact W 37549 1277; exact W 38653 29; exact W 40129 1301; exact W 38713 29; exact W 38653 59; exact W 38749 41; exact W 38653 179
  exact W 32719 1019; exact W 40153 1319; exact W 38671 41; exact W 38749 29; exact W 35083 1877; exact W 38611 227; exact W 37693 191; exact W 40129 1289
  exact W 35533 827; exact W 37549 431; exact W 38569 137; exact W 38653 191; exact W 38671 29; exact W 39043 197; exact W 38611 59; exact W 38671 59
  exact W 34591 2129; exact W 38749 101; exact W 38749 17; exact W 38923 71; exact W 38569 71; exact W 37813 347; exact W 38713 71; exact W 38749 107
  exact W 38611 41; exact W 43579 4721; exact W 37783 269; exact W 38449 137; exact W 38239 311; exact W 38713 149; exact W 36781 347; exact W 38923 59
  exact W 38749 29; exact W 38653 71; exact W 38749 59; exact W 38671 197; exact W 32323 1091; exact W 39511 641; exact W 32443 1607; exact W 38749 41
  exact W 38671 101; exact W 37993 881; exact W 38449 71; exact W 40153 1277; exact W 38713 41; exact W 36901 659; exact W 36781 1049; exact W 38653 227
  exact W 38239 107; exact W 38923 41; exact W 34759 1031; exact W 38671 71; exact W 38671 107; exact W 38749 137; exact W 38713 29; exact W 40039 1151
  exact W 38653 59; exact W 38713 59; exact W 38749 71; exact W 38713 179; exact W 33751 857; exact W 38923 29; exact W 38611 71; exact W 38449 149
  exact W 36343 1277; exact W 38749 149; exact W 38653 41; exact W 40129 1229

open OMA OMA.S_oeis_a219157 in
theorem OMA.b89 : ∀ n : ℕ, 38901 ≤ n → n ≤ 39000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 37993 227; exact W 38329 191; exact W 38449 227; exact W 38713 191; exact W 33619 881; exact W 38923 17; exact W 38671 59; exact W 38461 149
  exact W 38611 149; exact W 38713 197; exact W 37549 227; exact W 38923 11; exact W 38749 41; exact W 38611 101; exact W 38713 101; exact W 38569 347
  exact W 38671 41; exact W 38923 5; exact W 34843 1019; exact W 38329 197; exact W 37783 569; exact W 38653 269; exact W 38749 29; exact W 39163 239
  exact W 38329 149; exact W 38749 59; exact W 38713 107; exact W 38923 5; exact W 37783 191; exact W 39241 311; exact W 32143 1697; exact W 38923 3
  exact W 38923 5; exact W 38923 11; exact W 38329 101; exact W 39043 107; exact W 38653 71; exact W 38923 5; exact W 38461 239; exact W 38923 17
  exact W 38923 3; exact W 39043 101; exact W 38923 5; exact W 37021 641; exact W 38923 11; exact W 38749 197; exact W 35533 569; exact W 39229 281
  exact W 38713 59; exact W 37693 419; exact W 38749 101; exact W 38923 29; exact W 38923 5; exact W 39373 419; exact W 38671 71; exact W 38923 11
  exact W 38923 17; exact W 38611 347; exact W 38713 41; exact W 39229 269; exact W 37573 347; exact W 38749 71; exact W 38749 107; exact W 38923 41
  exact W 38611 59; exact W 39163 197; exact W 38923 11; exact W 35281 1229; exact W 38671 149; exact W 38449 521; exact W 38329 107; exact W 39043 71
  exact W 38569 101; exact W 38923 17; exact W 37693 641; exact W 38749 227; exact W 37363 269; exact W 40039 1061; exact W 37591 347; exact W 38569 137
  exact W 38923 29; exact W 38923 59; exact W 37549 239; exact W 39043 59; exact W 38749 59; exact W 38449 179; exact W 38713 137; exact W 38749 239
  exact W 38923 11; exact W 39229 239; exact W 38923 17; exact W 38671 107; exact W 38611 191; exact W 38923 71; exact W 38749 41; exact W 39343 347
  exact W 38713 71; exact W 38461 179; exact W 38461 269; exact W 38653 347

open OMA OMA.S_oeis_a219157 in
theorem OMA.b90 : ∀ n : ℕ, 39001 ≤ n → n ≤ 39100 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 28279 1787; exact W 39043 41; exact W 38239 191; exact W 35731 1091; exact W 38923 41; exact W 37339 1667; exact W 38653 59; exact W 39829 821
  exact W 38461 137; exact W 38923 29; exact W 38713 149; exact W 37993 1019; exact W 36931 347; exact W 39043 29; exact W 38611 101; exact W 38713 101
  exact W 37783 617; exact W 38749 269; exact W 32833 1031; exact W 39829 809; exact W 35593 857; exact W 38611 137; exact W 38749 137; exact W 38923 101
  exact W 38923 17; exact W 39043 17; exact W 38239 197; exact W 33181 1949; exact W 38671 179; exact W 38923 107; exact W 30469 1427; exact W 39043 11
  exact W 38749 71; exact W 38713 107; exact W 38653 191; exact W 37549 1487; exact W 38611 71; exact W 39043 5; exact W 38923 29; exact W 38449 197
  exact W 38923 59; exact W 38611 431; exact W 36529 419; exact W 39241 197; exact W 38449 149; exact W 38923 41; exact W 38749 149; exact W 39043 5
  exact W 37363 281; exact W 39229 179; exact W 31543 1877; exact W 39043 3; exact W 39043 5; exact W 39043 11; exact W 38449 101; exact W 39163 107
  exact W 38653 101; exact W 39043 5; exact W 37021 1019; exact W 39043 17; exact W 39043 3; exact W 39163 101; exact W 39043 5; exact W 38653 137
  exact W 39043 11; exact W 38449 617; exact W 38713 59; exact W 40129 1061; exact W 37993 269; exact W 38749 107; exact W 38713 179; exact W 39043 29
  exact W 39043 5; exact W 39343 269; exact W 38671 101; exact W 39043 11; exact W 39043 17; exact W 38461 617; exact W 38653 71; exact W 39229 149
  exact W 38653 107; exact W 38671 137; exact W 38461 311; exact W 39043 41; exact W 34159 821; exact W 42643 3557; exact W 39043 11; exact W 30091 2999
  exact W 38611 239; exact W 38671 419; exact W 38449 107; exact W 39163 71; exact W 38329 191; exact W 39043 17; exact W 38713 191; exact W 38749 347
  exact W 38923 29; exact W 40129 1031; exact W 38671 107; exact W 38923 59

open OMA OMA.S_oeis_a219157 in
theorem OMA.b91 : ∀ n : ℕ, 39101 ≤ n → n ≤ 39200 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 39043 29; exact W 39043 59; exact W 38749 59; exact W 39163 59; exact W 37021 521; exact W 38569 179; exact W 38749 179; exact W 38449 659
  exact W 39043 11; exact W 40129 1019; exact W 39043 17; exact W 37549 521; exact W 36931 1091; exact W 39043 71; exact W 36529 431; exact W 39343 227
  exact W 38713 101; exact W 38671 149; exact W 37021 1049; exact W 38923 197; exact W 34159 827; exact W 39163 41; exact W 35839 821; exact W 38713 137
  exact W 39043 41; exact W 37339 1787; exact W 37693 239; exact W 39229 101; exact W 35053 1019; exact W 39043 29; exact W 38749 191; exact W 38713 419
  exact W 38239 149; exact W 39163 29; exact W 35899 809; exact W 38923 71; exact W 38923 107; exact W 38569 569; exact W 38713 71; exact W 39241 101
  exact W 38713 107; exact W 38569 191; exact W 38749 197; exact W 39043 101; exact W 39043 17; exact W 39163 17; exact W 38239 227; exact W 38611 179
  exact W 38671 239; exact W 39043 107; exact W 38329 137; exact W 39163 11; exact W 38749 101; exact W 37591 521; exact W 38461 347; exact W 38329 827
  exact W 34303 809; exact W 39163 5; exact W 39043 29; exact W 38749 137; exact W 39043 59; exact W 38923 239; exact W 37549 269; exact W 39343 179
  exact W 38569 149; exact W 39043 41; exact W 38713 227; exact W 39163 5; exact W 38923 41; exact W 39229 59; exact W 37783 347; exact W 39163 3
  exact W 39163 5; exact W 39163 11; exact W 38749 71; exact W 39373 197; exact W 38749 107; exact W 39163 5; exact W 35281 1949; exact W 39163 17
  exact W 39163 3; exact W 39241 59; exact W 39163 5; exact W 38611 191; exact W 39163 11; exact W 38569 617; exact W 37573 269; exact W 39229 41
  exact W 36793 599; exact W 38653 179; exact W 38713 239; exact W 39163 29; exact W 39163 5; exact W 39343 149; exact W 38239 239; exact W 39163 11
  exact W 39163 17; exact W 37591 1607; exact W 32833 1061; exact W 39229 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b92 : ∀ n : ℕ, 39201 ≤ n → n ≤ 39300 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 38653 137; exact W 38611 197; exact W 38749 227; exact W 39163 41; exact W 37591 269; exact W 39343 137; exact W 39163 11; exact W 38671 179
  exact W 38671 269; exact W 38749 461; exact W 38569 107; exact W 39229 17; exact W 38449 191; exact W 39163 17; exact W 38653 281; exact W 37549 1667
  exact W 39043 29; exact W 39229 11; exact W 38671 137; exact W 39043 59; exact W 39163 29; exact W 39163 59; exact W 38329 149; exact W 39229 5
  exact W 38461 191; exact W 38923 101; exact W 38749 239; exact W 38611 617; exact W 39163 11; exact W 39241 11; exact W 39163 17; exact W 37309 641
  exact W 38671 281; exact W 39229 5; exact W 37549 281; exact W 39241 5; exact W 38449 197; exact W 39229 3; exact W 39229 5; exact W 39229 11
  exact W 19699 3257; exact W 39343 101; exact W 24919 3581; exact W 39229 5; exact W 39163 41; exact W 39241 5; exact W 39229 3; exact W 40129 881
  exact W 39229 5; exact W 39241 3; exact W 39241 5; exact W 39241 11; exact W 38611 107; exact W 40531 1277; exact W 35731 881; exact W 39241 5
  exact W 39043 107; exact W 39241 17; exact W 39241 3; exact W 39829 569; exact W 39241 5; exact W 39229 11; exact W 39241 11; exact W 39163 101
  exact W 39163 17; exact W 39373 107; exact W 38671 149; exact W 38461 269; exact W 34651 2309; exact W 39241 29; exact W 39241 5; exact W 39343 71
  exact W 39229 11; exact W 39241 11; exact W 39241 17; exact W 38449 827; exact W 38923 59; exact W 40429 1151; exact W 39163 29; exact W 39229 17
  exact W 39163 59; exact W 39241 41; exact W 38461 137; exact W 39343 59; exact W 39241 11; exact W 39163 41; exact W 39229 29; exact W 39229 59
  exact W 39043 41; exact W 42019 2729; exact W 32143 1787; exact W 39241 17; exact W 38671 311; exact W 38653 641; exact W 39229 11; exact W 40153 857
  exact W 39229 17; exact W 37591 569; exact W 39241 29; exact W 39241 59

open OMA OMA.S_oeis_a219157 in
theorem OMA.b93 : ∀ n : ℕ, 39301 ≤ n → n ≤ 39400 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34159 857; exact W 39343 41; exact W 28099 2801; exact W 38713 197; exact W 39163 71; exact W 38449 857; exact W 39241 11; exact W 39829 521
  exact W 39241 17; exact W 34849 1487; exact W 39229 41; exact W 39241 71; exact W 38671 107; exact W 39343 29; exact W 38239 269; exact W 39229 29
  exact W 39043 137; exact W 38749 569; exact W 38713 101; exact W 39511 191; exact W 36013 827; exact W 38749 191; exact W 39241 41; exact W 39043 281
  exact W 35731 599; exact W 39343 17; exact W 39163 41; exact W 39241 29; exact W 34651 2339; exact W 39229 101; exact W 39229 17; exact W 39343 11
  exact W 38569 191; exact W 38923 137; exact W 38713 311; exact W 39229 107; exact W 39163 29; exact W 39343 5; exact W 32911 1607; exact W 39163 59
  exact W 39043 149; exact W 39241 101; exact W 39241 17; exact W 39373 29; exact W 39229 29; exact W 39043 101; exact W 39229 59; exact W 39343 5
  exact W 38923 71; exact W 40639 1289; exact W 38923 107; exact W 39343 3; exact W 39343 5; exact W 39343 11; exact W 38749 101; exact W 39373 17
  exact W 39241 29; exact W 39343 5; exact W 39241 59; exact W 39343 17; exact W 39343 3; exact W 39373 11; exact W 39343 5; exact W 39241 41
  exact W 39343 11; exact W 39229 137; exact W 36781 431; exact W 39373 5; exact W 38653 179; exact W 38923 149; exact W 39229 71; exact W 39343 29
  exact W 39343 5; exact W 39511 137; exact W 38611 191; exact W 39343 11; exact W 39343 17; exact W 39373 5; exact W 37693 281; exact W 39841 461
  exact W 37993 347; exact W 39373 3; exact W 39373 5; exact W 39373 11; exact W 38239 191; exact W 41413 2027; exact W 39343 11; exact W 39373 5
  exact W 36931 1229; exact W 39373 17; exact W 39373 3; exact W 41179 1787; exact W 39373 5; exact W 39343 17; exact W 39373 11; exact W 38569 827
  exact W 39043 59; exact W 39829 431; exact W 39163 59; exact W 37693 569

open OMA OMA.S_oeis_a219157 in
theorem OMA.b94 : ∀ n : ℕ, 39401 ≤ n → n ≤ 39500 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 39343 29; exact W 39373 29; exact W 39373 5; exact W 39511 107; exact W 39241 41; exact W 39373 11; exact W 39373 17; exact W 39229 179
  exact W 39343 11; exact W 39511 101; exact W 39343 17; exact W 38569 281; exact W 35839 1787; exact W 39373 41; exact W 39241 29; exact W 41203 1787
  exact W 39373 11; exact W 39241 59; exact W 36781 1319; exact W 39241 179; exact W 38239 197; exact W 39841 419; exact W 37339 521; exact W 39373 17
  exact W 39343 41; exact W 39229 197; exact W 37993 239; exact W 42019 2591; exact W 38713 179; exact W 39343 29; exact W 39373 29; exact W 39373 59
  exact W 38611 137; exact W 41521 2087; exact W 38671 191; exact W 36793 881; exact W 39163 137; exact W 39241 197; exact W 39373 11; exact W 39511 71
  exact W 39373 17; exact W 39229 71; exact W 39241 101; exact W 39373 71; exact W 39343 17; exact W 41143 1697; exact W 39163 71; exact W 37021 809
  exact W 38611 419; exact W 39343 107; exact W 25849 2267; exact W 39511 59; exact W 38329 281; exact W 39241 71; exact W 39373 41; exact W 39229 227
  exact W 37591 311; exact W 41179 1721; exact W 39343 29; exact W 39373 29; exact W 39343 59; exact W 39043 419; exact W 38569 149; exact W 41413 1949
  exact W 39229 59; exact W 39343 41; exact W 38329 569; exact W 39241 227; exact W 39043 71; exact W 39511 41; exact W 39043 107; exact W 37549 641
  exact W 38611 431; exact W 39373 101; exact W 39373 17; exact W 41143 1667; exact W 39241 59; exact W 38671 269; exact W 37021 1229; exact W 39373 107
  exact W 30559 1487; exact W 39511 29; exact W 38239 311; exact W 39163 107; exact W 39343 71; exact W 34849 4637; exact W 39241 41; exact W 40129 641
  exact W 39373 29; exact W 39043 149; exact W 39373 59; exact W 39343 149; exact W 38671 137; exact W 39511 17; exact W 36931 641; exact W 39373 41
  exact W 39043 227; exact W 39229 269; exact W 37813 281; exact W 39511 11

open OMA OMA.S_oeis_a219157 in
theorem OMA.b95 : ∀ n : ℕ, 39501 ≤ n → n ≤ 39600 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 38713 197; exact W 38569 311; exact W 39229 137; exact W 39043 461; exact W 38611 149; exact W 39511 5; exact W 39343 41; exact W 34651 1619
  exact W 38671 419; exact W 39373 137; exact W 38329 197; exact W 40129 617; exact W 39229 71; exact W 38923 197; exact W 39373 71; exact W 39511 5
  exact W 39343 29; exact W 39829 311; exact W 38923 149; exact W 39511 3; exact W 39511 5; exact W 39511 11; exact W 38449 179; exact W 41143 1619
  exact W 39241 71; exact W 39511 5; exact W 39229 149; exact W 39511 17; exact W 39511 3; exact W 39841 311; exact W 39511 5; exact W 39229 101
  exact W 39511 11; exact W 39343 191; exact W 38713 137; exact W 40153 617; exact W 39373 41; exact W 33151 2129; exact W 39241 149; exact W 39511 29
  exact W 39511 5; exact W 41413 1871; exact W 33619 1481; exact W 39511 11; exact W 39511 17; exact W 37549 1997; exact W 39373 29; exact W 39829 281
  exact W 33601 1487; exact W 39373 59; exact W 38713 419; exact W 39511 41; exact W 34591 827; exact W 40153 599; exact W 39511 11; exact W 39343 71
  exact W 39343 107; exact W 38749 809; exact W 37693 311; exact W 39829 269; exact W 38653 227; exact W 39511 17; exact W 38329 617; exact W 39373 191
  exact W 38923 107; exact W 41233 1667; exact W 39163 101; exact W 37591 659; exact W 39511 29; exact W 39511 59; exact W 38749 137; exact W 39841 269
  exact W 38449 281; exact W 39163 137; exact W 39373 101; exact W 39229 347; exact W 39511 11; exact W 40039 461; exact W 39511 17; exact W 39043 179
  exact W 39043 269; exact W 39511 71; exact W 39229 59; exact W 40153 569; exact W 38461 281; exact W 39373 71; exact W 39373 107; exact W 39241 347
  exact W 39343 41; exact W 39829 239; exact W 39163 107; exact W 38749 281; exact W 39511 41; exact W 39163 431; exact W 39241 59; exact W 41203 1607
  exact W 37201 599; exact W 39511 29; exact W 39241 179; exact W 39373 227

open OMA OMA.S_oeis_a219157 in
theorem OMA.b96 : ∀ n : ℕ, 39601 ≤ n → n ≤ 39700 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 38239 227; exact W 39829 227; exact W 32719 1721; exact W 38923 227; exact W 39043 281; exact W 38749 857; exact W 38713 149; exact W 40039 431
  exact W 39373 59; exact W 39163 149; exact W 39229 191; exact W 39511 101; exact W 39511 17; exact W 39841 227; exact W 37339 569; exact W 39043 191
  exact W 39343 137; exact W 39511 107; exact W 39373 41; exact W 40039 419; exact W 38713 227; exact W 38329 431; exact W 39241 191; exact W 39343 281
  exact W 33331 1049; exact W 41233 1607; exact W 39511 29; exact W 37201 809; exact W 39511 59; exact W 38749 881; exact W 38449 197; exact W 39829 197
  exact W 39229 101; exact W 39511 41; exact W 39241 197; exact W 37549 2087; exact W 31723 1319; exact W 39829 191; exact W 39043 149; exact W 39229 137
  exact W 39343 149; exact W 39373 269; exact W 38749 149; exact W 39841 197; exact W 39241 101; exact W 39343 101; exact W 39373 137; exact W 39511 137
  exact W 39043 101; exact W 39829 179; exact W 36343 827; exact W 39241 137; exact W 39511 71; exact W 39373 281; exact W 39229 71; exact W 41143 1487
  exact W 39373 71; exact W 33811 1949; exact W 38461 599; exact W 39511 149; exact W 23539 2687; exact W 39841 179; exact W 30139 2381; exact W 39343 107
  exact W 39043 311; exact W 38239 1427; exact W 39241 71; exact W 40129 461; exact W 39241 107; exact W 37693 659; exact W 39373 149; exact W 39241 431
  exact W 38239 239; exact W 40531 857; exact W 39511 41; exact W 39373 101; exact W 36343 1667; exact W 38449 1229; exact W 37993 281; exact W 39829 149
  exact W 32533 1787; exact W 38749 311; exact W 39229 227; exact W 39373 311; exact W 39511 29; exact W 44203 4517; exact W 38923 191; exact W 39511 59
  exact W 37591 1049; exact W 39511 179; exact W 38329 227; exact W 39829 137; exact W 38569 281; exact W 39373 107; exact W 39241 227; exact W 36529 3167
  exact W 39343 59; exact W 40129 431; exact W 34591 1277; exact W 39163 179

open OMA OMA.S_oeis_a219157 in
theorem OMA.b97 : ∀ n : ℕ, 39701 ≤ n → n ≤ 39800 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 39343 179; exact W 39511 191; exact W 36109 599; exact W 39841 137; exact W 38749 239; exact W 38449 419; exact W 39229 239; exact W 39511 197
  exact W 32803 1151; exact W 40129 419; exact W 39163 137; exact W 38671 347; exact W 39511 101; exact W 38653 1061; exact W 38569 191; exact W 41143 1427
  exact W 38329 347; exact W 38461 419; exact W 39241 239; exact W 39373 347; exact W 34759 827; exact W 39829 107; exact W 22639 4271; exact W 39511 71
  exact W 39511 107; exact W 38449 1277; exact W 39373 59; exact W 39829 101; exact W 38653 269; exact W 38923 269; exact W 39373 179; exact W 39163 569
  exact W 34591 857; exact W 39841 107; exact W 38611 281; exact W 39163 191; exact W 39343 197; exact W 39511 227; exact W 32833 1151; exact W 39841 101
  exact W 34033 1427; exact W 38449 431; exact W 38461 641; exact W 38923 821; exact W 38923 137; exact W 41233 1487; exact W 39511 59; exact W 30841 2969
  exact W 38611 569; exact W 39511 239; exact W 38569 197; exact W 41179 1427; exact W 36469 821; exact W 39343 137; exact W 39373 191; exact W 38329 1427
  exact W 39511 41; exact W 39829 71; exact W 39163 149; exact W 39043 239; exact W 38923 419; exact W 39343 419; exact W 38329 239; exact W 41761 1997
  exact W 37201 641; exact W 39229 179; exact W 39373 197; exact W 38749 1019; exact W 39343 71; exact W 39829 59; exact W 39343 107; exact W 37309 821
  exact W 37591 1091; exact W 39343 431; exact W 37693 347; exact W 41203 1427; exact W 39373 101; exact W 39241 179; exact W 39241 269; exact W 39511 269
  exact W 32119 1277; exact W 39841 59; exact W 32299 1871; exact W 39373 137; exact W 39511 137; exact W 37549 2237; exact W 38713 179; exact W 39829 41
  exact W 39241 137; exact W 39343 149; exact W 39229 281; exact W 39511 281; exact W 38611 197; exact W 41413 1619; exact W 39511 71; exact W 36343 1151
  exact W 39343 227; exact W 39229 569; exact W 39373 71; exact W 39829 29

open OMA OMA.S_oeis_a219157 in
theorem OMA.b98 : ∀ n : ℕ, 39801 ≤ n → n ≤ 39900 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 39373 107; exact W 39229 191; exact W 39241 281; exact W 39373 431; exact W 39163 107; exact W 40153 347; exact W 39043 191; exact W 27751 4019
  exact W 39511 149; exact W 39241 569; exact W 38449 227; exact W 39829 17; exact W 38569 311; exact W 39511 101; exact W 37693 1061; exact W 38329 1487
  exact W 38923 149; exact W 39829 11; exact W 33151 1667; exact W 39373 149; exact W 39343 239; exact W 39511 311; exact W 38749 179; exact W 39829 5
  exact W 39229 149; exact W 38569 419; exact W 39373 227; exact W 39229 599; exact W 31123 1451; exact W 39841 11; exact W 39043 197; exact W 39511 107
  exact W 36931 1451; exact W 39829 5; exact W 39229 101; exact W 39841 5; exact W 39241 149; exact W 39829 3; exact W 39829 5; exact W 39829 11
  exact W 11119 4787; exact W 40039 197; exact W 32119 1931; exact W 39829 5; exact W 38923 461; exact W 39841 5; exact W 39829 3; exact W 40039 191
  exact W 39829 5; exact W 39841 3; exact W 39841 5; exact W 39841 11; exact W 38671 197; exact W 41143 1289; exact W 38611 311; exact W 39841 5
  exact W 39163 347; exact W 39841 17; exact W 39841 3; exact W 40039 179; exact W 39841 5; exact W 39829 11; exact W 39841 11; exact W 39343 521
  exact W 39511 59; exact W 41143 1277; exact W 37783 521; exact W 38611 419; exact W 39511 179; exact W 39841 29; exact W 39841 5; exact W 40153 281
  exact W 39829 11; exact W 39841 11; exact W 39841 17; exact W 38449 1427; exact W 37363 419; exact W 40699 821; exact W 39163 179; exact W 39829 17
  exact W 39343 269; exact W 39841 41; exact W 39241 107; exact W 40153 269; exact W 39841 11; exact W 39043 281; exact W 39829 29; exact W 39829 59
  exact W 34963 821; exact W 40039 149; exact W 39343 137; exact W 39841 17; exact W 39511 191; exact W 39373 521; exact W 39829 11; exact W 41983 2087
  exact W 39829 17; exact W 32971 2309; exact W 39841 29; exact W 39841 59

open OMA OMA.S_oeis_a219157 in
theorem OMA.b99 : ∀ n : ℕ, 39901 ≤ n → n ≤ 40000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  exact W 34759 857; exact W 40039 137; exact W 37339 641; exact W 38611 431; exact W 39511 197; exact W 38239 1667; exact W 39841 11; exact W 40429 521
  exact W 39841 17; exact W 39373 179; exact W 39829 41; exact W 39841 71; exact W 33619 1049; exact W 40153 239; exact W 39511 101; exact W 39829 29
  exact W 37363 1277; exact W 36529 3389; exact W 36793 521; exact W 41851 1931; exact W 39373 137; exact W 39511 137; exact W 39841 41; exact W 39043 881
  exact W 38239 281; exact W 40153 227; exact W 39163 191; exact W 39841 29; exact W 38611 659; exact W 39829 101; exact W 39829 17; exact W 40039 107
  exact W 34129 1451; exact W 39343 197; exact W 39373 281; exact W 39829 107; exact W 39511 71; exact W 40039 101; exact W 39511 107; exact W 36793 1049
  exact W 37363 1289; exact W 39841 101; exact W 39841 17; exact W 41233 1289; exact W 39829 29; exact W 39373 191; exact W 39829 59; exact W 39841 107
  exact W 39343 101; exact W 40129 179; exact W 39163 197; exact W 39829 41; exact W 38671 641; exact W 38923 1031; exact W 36109 641; exact W 40153 197
  exact W 39841 29; exact W 39511 149; exact W 39841 59; exact W 39343 617; exact W 32299 1277; exact W 40153 191; exact W 38239 431; exact W 39841 41
  exact W 39511 227; exact W 39829 137; exact W 37201 461; exact W 40039 71; exact W 39373 149; exact W 39163 269; exact W 39829 71; exact W 39511 461
  exact W 38611 227; exact W 40153 179; exact W 37339 659; exact W 39043 311; exact W 37339 1319; exact W 39841 137; exact W 39373 101; exact W 40039 59
  exact W 34033 1487; exact W 37339 881; exact W 39841 71; exact W 39343 641; exact W 39343 107; exact W 41413 1427; exact W 37591 599; exact W 36931 1019
  exact W 39511 239; exact W 39841 149; exact W 34849 857; exact W 40129 137; exact W 39829 41; exact W 38611 461; exact W 39373 311; exact W 38569 1427
  exact W 38923 179; exact W 40039 41; exact W 39043 239; exact W 37573 809

open OMA.S_oeis_a219157 in
theorem OMA.s0 : ∀ n : ℕ, 30001 ≤ n → n ≤ 32000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  by_cases g0 : n ≤ 30100
  · exact OMA.b0 n (by omega) g0 hn
  by_cases g1 : n ≤ 30200
  · exact OMA.b1 n (by omega) g1 hn
  by_cases g2 : n ≤ 30300
  · exact OMA.b2 n (by omega) g2 hn
  by_cases g3 : n ≤ 30400
  · exact OMA.b3 n (by omega) g3 hn
  by_cases g4 : n ≤ 30500
  · exact OMA.b4 n (by omega) g4 hn
  by_cases g5 : n ≤ 30600
  · exact OMA.b5 n (by omega) g5 hn
  by_cases g6 : n ≤ 30700
  · exact OMA.b6 n (by omega) g6 hn
  by_cases g7 : n ≤ 30800
  · exact OMA.b7 n (by omega) g7 hn
  by_cases g8 : n ≤ 30900
  · exact OMA.b8 n (by omega) g8 hn
  by_cases g9 : n ≤ 31000
  · exact OMA.b9 n (by omega) g9 hn
  by_cases g10 : n ≤ 31100
  · exact OMA.b10 n (by omega) g10 hn
  by_cases g11 : n ≤ 31200
  · exact OMA.b11 n (by omega) g11 hn
  by_cases g12 : n ≤ 31300
  · exact OMA.b12 n (by omega) g12 hn
  by_cases g13 : n ≤ 31400
  · exact OMA.b13 n (by omega) g13 hn
  by_cases g14 : n ≤ 31500
  · exact OMA.b14 n (by omega) g14 hn
  by_cases g15 : n ≤ 31600
  · exact OMA.b15 n (by omega) g15 hn
  by_cases g16 : n ≤ 31700
  · exact OMA.b16 n (by omega) g16 hn
  by_cases g17 : n ≤ 31800
  · exact OMA.b17 n (by omega) g17 hn
  by_cases g18 : n ≤ 31900
  · exact OMA.b18 n (by omega) g18 hn
  exact OMA.b19 n (by omega) h2 hn

open OMA.S_oeis_a219157 in
theorem OMA.s1 : ∀ n : ℕ, 32001 ≤ n → n ≤ 34000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  by_cases g20 : n ≤ 32100
  · exact OMA.b20 n (by omega) g20 hn
  by_cases g21 : n ≤ 32200
  · exact OMA.b21 n (by omega) g21 hn
  by_cases g22 : n ≤ 32300
  · exact OMA.b22 n (by omega) g22 hn
  by_cases g23 : n ≤ 32400
  · exact OMA.b23 n (by omega) g23 hn
  by_cases g24 : n ≤ 32500
  · exact OMA.b24 n (by omega) g24 hn
  by_cases g25 : n ≤ 32600
  · exact OMA.b25 n (by omega) g25 hn
  by_cases g26 : n ≤ 32700
  · exact OMA.b26 n (by omega) g26 hn
  by_cases g27 : n ≤ 32800
  · exact OMA.b27 n (by omega) g27 hn
  by_cases g28 : n ≤ 32900
  · exact OMA.b28 n (by omega) g28 hn
  by_cases g29 : n ≤ 33000
  · exact OMA.b29 n (by omega) g29 hn
  by_cases g30 : n ≤ 33100
  · exact OMA.b30 n (by omega) g30 hn
  by_cases g31 : n ≤ 33200
  · exact OMA.b31 n (by omega) g31 hn
  by_cases g32 : n ≤ 33300
  · exact OMA.b32 n (by omega) g32 hn
  by_cases g33 : n ≤ 33400
  · exact OMA.b33 n (by omega) g33 hn
  by_cases g34 : n ≤ 33500
  · exact OMA.b34 n (by omega) g34 hn
  by_cases g35 : n ≤ 33600
  · exact OMA.b35 n (by omega) g35 hn
  by_cases g36 : n ≤ 33700
  · exact OMA.b36 n (by omega) g36 hn
  by_cases g37 : n ≤ 33800
  · exact OMA.b37 n (by omega) g37 hn
  by_cases g38 : n ≤ 33900
  · exact OMA.b38 n (by omega) g38 hn
  exact OMA.b39 n (by omega) h2 hn

open OMA.S_oeis_a219157 in
theorem OMA.s2 : ∀ n : ℕ, 34001 ≤ n → n ≤ 36000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  by_cases g40 : n ≤ 34100
  · exact OMA.b40 n (by omega) g40 hn
  by_cases g41 : n ≤ 34200
  · exact OMA.b41 n (by omega) g41 hn
  by_cases g42 : n ≤ 34300
  · exact OMA.b42 n (by omega) g42 hn
  by_cases g43 : n ≤ 34400
  · exact OMA.b43 n (by omega) g43 hn
  by_cases g44 : n ≤ 34500
  · exact OMA.b44 n (by omega) g44 hn
  by_cases g45 : n ≤ 34600
  · exact OMA.b45 n (by omega) g45 hn
  by_cases g46 : n ≤ 34700
  · exact OMA.b46 n (by omega) g46 hn
  by_cases g47 : n ≤ 34800
  · exact OMA.b47 n (by omega) g47 hn
  by_cases g48 : n ≤ 34900
  · exact OMA.b48 n (by omega) g48 hn
  by_cases g49 : n ≤ 35000
  · exact OMA.b49 n (by omega) g49 hn
  by_cases g50 : n ≤ 35100
  · exact OMA.b50 n (by omega) g50 hn
  by_cases g51 : n ≤ 35200
  · exact OMA.b51 n (by omega) g51 hn
  by_cases g52 : n ≤ 35300
  · exact OMA.b52 n (by omega) g52 hn
  by_cases g53 : n ≤ 35400
  · exact OMA.b53 n (by omega) g53 hn
  by_cases g54 : n ≤ 35500
  · exact OMA.b54 n (by omega) g54 hn
  by_cases g55 : n ≤ 35600
  · exact OMA.b55 n (by omega) g55 hn
  by_cases g56 : n ≤ 35700
  · exact OMA.b56 n (by omega) g56 hn
  by_cases g57 : n ≤ 35800
  · exact OMA.b57 n (by omega) g57 hn
  by_cases g58 : n ≤ 35900
  · exact OMA.b58 n (by omega) g58 hn
  exact OMA.b59 n (by omega) h2 hn

open OMA.S_oeis_a219157 in
theorem OMA.s3 : ∀ n : ℕ, 36001 ≤ n → n ≤ 38000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  by_cases g60 : n ≤ 36100
  · exact OMA.b60 n (by omega) g60 hn
  by_cases g61 : n ≤ 36200
  · exact OMA.b61 n (by omega) g61 hn
  by_cases g62 : n ≤ 36300
  · exact OMA.b62 n (by omega) g62 hn
  by_cases g63 : n ≤ 36400
  · exact OMA.b63 n (by omega) g63 hn
  by_cases g64 : n ≤ 36500
  · exact OMA.b64 n (by omega) g64 hn
  by_cases g65 : n ≤ 36600
  · exact OMA.b65 n (by omega) g65 hn
  by_cases g66 : n ≤ 36700
  · exact OMA.b66 n (by omega) g66 hn
  by_cases g67 : n ≤ 36800
  · exact OMA.b67 n (by omega) g67 hn
  by_cases g68 : n ≤ 36900
  · exact OMA.b68 n (by omega) g68 hn
  by_cases g69 : n ≤ 37000
  · exact OMA.b69 n (by omega) g69 hn
  by_cases g70 : n ≤ 37100
  · exact OMA.b70 n (by omega) g70 hn
  by_cases g71 : n ≤ 37200
  · exact OMA.b71 n (by omega) g71 hn
  by_cases g72 : n ≤ 37300
  · exact OMA.b72 n (by omega) g72 hn
  by_cases g73 : n ≤ 37400
  · exact OMA.b73 n (by omega) g73 hn
  by_cases g74 : n ≤ 37500
  · exact OMA.b74 n (by omega) g74 hn
  by_cases g75 : n ≤ 37600
  · exact OMA.b75 n (by omega) g75 hn
  by_cases g76 : n ≤ 37700
  · exact OMA.b76 n (by omega) g76 hn
  by_cases g77 : n ≤ 37800
  · exact OMA.b77 n (by omega) g77 hn
  by_cases g78 : n ≤ 37900
  · exact OMA.b78 n (by omega) g78 hn
  exact OMA.b79 n (by omega) h2 hn

open OMA.S_oeis_a219157 in
theorem OMA.s4 : ∀ n : ℕ, 38001 ≤ n → n ≤ 40000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  by_cases g80 : n ≤ 38100
  · exact OMA.b80 n (by omega) g80 hn
  by_cases g81 : n ≤ 38200
  · exact OMA.b81 n (by omega) g81 hn
  by_cases g82 : n ≤ 38300
  · exact OMA.b82 n (by omega) g82 hn
  by_cases g83 : n ≤ 38400
  · exact OMA.b83 n (by omega) g83 hn
  by_cases g84 : n ≤ 38500
  · exact OMA.b84 n (by omega) g84 hn
  by_cases g85 : n ≤ 38600
  · exact OMA.b85 n (by omega) g85 hn
  by_cases g86 : n ≤ 38700
  · exact OMA.b86 n (by omega) g86 hn
  by_cases g87 : n ≤ 38800
  · exact OMA.b87 n (by omega) g87 hn
  by_cases g88 : n ≤ 38900
  · exact OMA.b88 n (by omega) g88 hn
  by_cases g89 : n ≤ 39000
  · exact OMA.b89 n (by omega) g89 hn
  by_cases g90 : n ≤ 39100
  · exact OMA.b90 n (by omega) g90 hn
  by_cases g91 : n ≤ 39200
  · exact OMA.b91 n (by omega) g91 hn
  by_cases g92 : n ≤ 39300
  · exact OMA.b92 n (by omega) g92 hn
  by_cases g93 : n ≤ 39400
  · exact OMA.b93 n (by omega) g93 hn
  by_cases g94 : n ≤ 39500
  · exact OMA.b94 n (by omega) g94 hn
  by_cases g95 : n ≤ 39600
  · exact OMA.b95 n (by omega) g95 hn
  by_cases g96 : n ≤ 39700
  · exact OMA.b96 n (by omega) g96 hn
  by_cases g97 : n ≤ 39800
  · exact OMA.b97 n (by omega) g97 hn
  by_cases g98 : n ≤ 39900
  · exact OMA.b98 n (by omega) g98 hn
  exact OMA.b99 n (by omega) h2 hn

theorem OMA.solution : OMA.R_oeis_a219157_R1.H1 := by
  intro n h1 h2 hn
  by_cases g0 : n ≤ 32000
  · exact OMA.s0 n (by omega) g0 hn
  by_cases g1 : n ≤ 34000
  · exact OMA.s1 n (by omega) g1 hn
  by_cases g2 : n ≤ 36000
  · exact OMA.s2 n (by omega) g2 hn
  by_cases g3 : n ≤ 38000
  · exact OMA.s3 n (by omega) g3 hn
  exact OMA.s4 n (by omega) h2 hn
