import OMAReductions.R_oeis_a230224_R1

-- Step oeis-a230224.R1.H1: hypothesis H1 of reduction oeis-a230224.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 17 < n → n ≤ 3000 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n
-- For each n explicit p ≤ q ≤ r ≤ s in A230223 are given and `OMA.W` checks them by norm_num. Blocks of 100.

open OMA.S_oeis_a230224 in
/-- A witness quadruple, checked by norm_num. -/
theorem OMA.W {n : ℕ} (p q r s : ℕ)
    (h : p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧
      p + q + r + s = 2 * n := by norm_num [OMA.S_oeis_a230224.InA230223]) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := ⟨p, q, r, s, h⟩

open OMA OMA.S_oeis_a230224 in
theorem OMA.b0 : ∀ n : ℕ, 18 ≤ n → n ≤ 100 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 11 11; exact W 7 7 7 17; exact W 7 7 7 19; exact W 7 7 11 17; exact W 7 7 11 19
  exact W 7 11 11 17; exact W 7 7 17 17; exact W 7 7 17 19; exact W 7 7 7 31; exact W 7 11 17 19
  exact W 7 7 11 31; exact W 7 7 7 37; exact W 7 11 11 31; exact W 7 7 11 37; exact W 7 7 19 31
  exact W 7 11 11 37; exact W 7 7 7 47; exact W 7 7 19 37; exact W 7 7 11 47; exact W 7 11 19 37
  exact W 7 7 31 31; exact W 7 7 17 47; exact W 7 7 7 59; exact W 7 7 31 37; exact W 7 7 11 59
  exact W 7 11 31 37; exact W 7 7 37 37; exact W 7 7 17 59; exact W 7 7 19 59; exact W 7 11 17 59
  exact W 7 11 19 59; exact W 7 7 37 47; exact W 7 7 7 79; exact W 7 11 37 47; exact W 7 7 11 79
  exact W 11 11 37 47; exact W 7 7 47 47; exact W 7 7 17 79; exact W 7 7 19 79; exact W 7 11 17 79
  exact W 7 11 19 79; exact W 11 11 17 79; exact W 7 7 47 59; exact W 7 17 19 79; exact W 7 7 31 79
  exact W 11 17 19 79; exact W 7 7 7 107; exact W 7 7 37 79; exact W 7 7 11 107; exact W 7 11 37 79
  exact W 7 11 11 107; exact W 7 7 17 107; exact W 7 7 19 107; exact W 7 11 17 107; exact W 7 11 19 107
  exact W 11 11 17 107; exact W 11 11 19 107; exact W 7 17 19 107; exact W 7 7 7 131; exact W 11 17 19 107
  exact W 7 7 11 131; exact W 7 7 37 107; exact W 7 11 11 131; exact W 7 7 17 131; exact W 7 7 19 131
  exact W 7 11 17 131; exact W 7 7 47 107; exact W 11 11 17 131; exact W 7 7 7 151; exact W 7 17 19 131
  exact W 7 7 11 151; exact W 7 7 7 157; exact W 7 7 59 107; exact W 7 7 11 157; exact W 7 7 19 151
  exact W 7 11 11 157; exact W 7 7 17 157; exact W 7 7 19 157; exact W 7 7 47 131; exact W 7 11 19 157
  exact W 7 7 31 151; exact W 11 11 19 157; exact W 7 7 79 107

open OMA OMA.S_oeis_a230224 in
theorem OMA.b1 : ∀ n : ℕ, 101 ≤ n → n ≤ 200 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 31 157; exact W 7 7 59 131; exact W 7 11 31 157; exact W 7 7 37 157; exact W 11 11 31 157
  exact W 7 7 47 151; exact W 7 17 59 131; exact W 7 11 47 151; exact W 7 7 47 157; exact W 11 11 47 151
  exact W 7 11 47 157; exact W 7 7 59 151; exact W 11 11 47 157; exact W 7 7 107 107; exact W 7 7 59 157
  exact W 7 11 107 107; exact W 7 11 59 157; exact W 11 11 107 107; exact W 11 11 59 157; exact W 7 17 59 157
  exact W 7 19 59 157; exact W 7 7 79 151; exact W 11 19 59 157; exact W 7 11 79 151; exact W 7 7 7 229
  exact W 7 7 107 131; exact W 7 7 11 229; exact W 7 11 107 131; exact W 7 11 11 229; exact W 7 7 17 229
  exact W 7 7 19 229; exact W 7 11 17 229; exact W 7 11 19 229; exact W 11 11 17 229; exact W 11 11 19 229
  exact W 7 7 107 151; exact W 7 7 31 229; exact W 7 7 131 131; exact W 7 7 107 157; exact W 7 7 37 229
  exact W 7 11 107 157; exact W 7 11 37 229; exact W 11 11 107 157; exact W 11 11 37 229; exact W 7 7 47 229
  exact W 7 19 37 229; exact W 7 11 47 229; exact W 7 7 131 151; exact W 11 11 47 229; exact W 7 11 131 151
  exact W 7 7 59 229; exact W 11 11 131 151; exact W 7 11 59 229; exact W 7 19 131 151; exact W 11 11 59 229
  exact W 7 17 59 229; exact W 7 19 59 229; exact W 7 7 151 151; exact W 11 19 59 229; exact W 7 11 151 151
  exact W 7 7 79 229; exact W 11 11 151 151; exact W 7 11 79 229; exact W 7 7 157 157; exact W 11 11 79 229
  exact W 7 11 157 157; exact W 7 19 79 229; exact W 11 11 157 157; exact W 7 7 7 317; exact W 7 19 157 157
  exact W 7 7 11 317; exact W 11 19 157 157; exact W 7 11 11 317; exact W 7 7 17 317; exact W 7 7 19 317
  exact W 7 11 17 317; exact W 7 11 19 317; exact W 11 11 17 317; exact W 11 11 19 317; exact W 7 17 19 317
  exact W 7 7 31 317; exact W 11 17 19 317; exact W 7 11 31 317; exact W 7 7 37 317; exact W 11 11 31 317
  exact W 7 11 37 317; exact W 7 7 131 229; exact W 11 11 37 317; exact W 7 7 47 317; exact W 7 19 37 317
  exact W 7 11 47 317; exact W 7 17 131 229; exact W 11 11 47 317; exact W 7 7 7 367; exact W 7 7 59 317
  exact W 7 7 11 367; exact W 7 7 151 229; exact W 7 11 11 367; exact W 7 7 17 367; exact W 7 7 19 367

open OMA OMA.S_oeis_a230224 in
theorem OMA.b2 : ∀ n : ℕ, 201 ≤ n → n ≤ 300 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 11 17 367; exact W 7 11 19 367; exact W 11 11 17 367; exact W 11 11 19 367; exact W 7 7 79 317
  exact W 7 7 31 367; exact W 7 11 79 317; exact W 7 11 31 367; exact W 7 7 37 367; exact W 11 11 31 367
  exact W 7 11 37 367; exact W 7 19 31 367; exact W 11 11 37 367; exact W 7 7 47 367; exact W 7 7 7 409
  exact W 7 11 47 367; exact W 7 7 11 409; exact W 11 11 47 367; exact W 7 7 107 317; exact W 7 7 17 409
  exact W 7 7 19 409; exact W 7 11 17 409; exact W 7 11 19 409; exact W 11 11 17 409; exact W 11 11 19 409
  exact W 7 7 7 431; exact W 7 7 31 409; exact W 7 7 11 431; exact W 7 11 31 409; exact W 7 7 37 409
  exact W 7 7 17 431; exact W 7 7 19 431; exact W 7 11 17 431; exact W 7 11 19 431; exact W 7 7 47 409
  exact W 7 7 229 229; exact W 7 11 47 409; exact W 7 7 31 431; exact W 11 11 47 409; exact W 7 11 31 431
  exact W 7 7 37 431; exact W 11 11 31 431; exact W 7 11 37 431; exact W 7 7 107 367; exact W 11 11 37 431
  exact W 7 7 47 431; exact W 7 19 37 431; exact W 7 11 47 431; exact W 7 17 107 367; exact W 7 7 7 479
  exact W 7 7 79 409; exact W 7 7 11 479; exact W 7 11 79 409; exact W 7 11 11 479; exact W 7 7 17 479
  exact W 7 7 19 479; exact W 7 11 17 479; exact W 7 11 19 479; exact W 11 11 17 479; exact W 7 7 7 499
  exact W 7 17 19 479; exact W 7 7 11 499; exact W 11 17 19 479; exact W 7 11 11 499; exact W 7 7 17 499
  exact W 7 7 19 499; exact W 7 11 17 499; exact W 7 11 19 499; exact W 7 7 157 367; exact W 7 7 47 479
  exact W 7 7 7 521; exact W 7 7 31 499; exact W 7 7 11 521; exact W 7 11 31 499; exact W 7 7 37 499
  exact W 7 7 17 521; exact W 7 7 19 521; exact W 7 11 17 521; exact W 7 11 19 521; exact W 7 7 47 499
  exact W 7 7 7 541; exact W 7 11 47 499; exact W 7 7 11 541; exact W 11 11 47 499; exact W 7 11 11 541
  exact W 7 7 17 541; exact W 7 7 19 541; exact W 7 7 131 431; exact W 7 11 19 541; exact W 7 7 157 409
  exact W 7 7 47 521; exact W 7 11 157 409; exact W 7 7 31 541; exact W 11 11 157 409; exact W 7 11 31 541
  exact W 7 7 37 541; exact W 7 7 59 521; exact W 7 7 151 431; exact W 7 11 59 521; exact W 7 7 107 479

open OMA OMA.S_oeis_a230224 in
theorem OMA.b3 : ∀ n : ℕ, 301 ≤ n → n ≤ 400 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 47 541; exact W 7 11 107 479; exact W 7 11 47 541; exact W 11 11 107 479; exact W 7 7 229 367
  exact W 7 17 47 541; exact W 7 7 59 541; exact W 11 17 47 541; exact W 7 11 59 541; exact W 7 7 107 499
  exact W 11 11 59 541; exact W 7 7 131 479; exact W 7 19 59 541; exact W 7 11 131 479; exact W 7 17 107 499
  exact W 11 11 131 479; exact W 7 7 79 541; exact W 7 19 131 479; exact W 7 11 79 541; exact W 11 19 131 479
  exact W 7 7 107 521; exact W 7 7 131 499; exact W 7 11 107 521; exact W 7 7 317 317; exact W 7 7 157 479
  exact W 7 7 229 409; exact W 7 11 157 479; exact W 7 11 229 409; exact W 11 11 157 479; exact W 11 11 229 409
  exact W 7 7 107 541; exact W 7 7 151 499; exact W 7 7 131 521; exact W 7 11 151 499; exact W 7 7 157 499
  exact W 11 11 151 499; exact W 7 7 229 431; exact W 7 17 131 521; exact W 7 11 229 431; exact W 7 17 157 499
  exact W 11 11 229 431; exact W 7 17 229 431; exact W 7 7 131 541; exact W 11 17 229 431; exact W 7 11 131 541
  exact W 7 7 157 521; exact W 11 11 131 541; exact W 7 11 157 521; exact W 7 7 317 367; exact W 11 11 157 521
  exact W 7 11 317 367; exact W 7 19 157 521; exact W 7 7 151 541; exact W 7 17 317 367; exact W 7 11 151 541
  exact W 7 7 157 541; exact W 11 11 151 541; exact W 7 11 157 541; exact W 7 19 151 541; exact W 11 11 157 541
  exact W 7 7 229 479; exact W 7 19 157 541; exact W 7 11 229 479; exact W 11 19 157 541; exact W 11 11 229 479
  exact W 7 17 229 479; exact W 7 19 229 479; exact W 11 17 229 479; exact W 11 19 229 479; exact W 7 7 317 409
  exact W 7 7 229 499; exact W 7 11 317 409; exact W 7 11 229 499; exact W 7 7 367 367; exact W 11 11 229 499
  exact W 7 11 367 367; exact W 7 19 229 499; exact W 11 11 367 367; exact W 7 17 367 367; exact W 7 7 7 739
  exact W 7 7 317 431; exact W 7 7 11 739; exact W 7 11 317 431; exact W 7 11 11 739; exact W 7 7 17 739
  exact W 7 7 19 739; exact W 7 11 17 739; exact W 7 11 19 739; exact W 11 11 17 739; exact W 11 11 19 739
  exact W 7 17 19 739; exact W 7 7 31 739; exact W 11 17 19 739; exact W 7 11 31 739; exact W 7 7 37 739
  exact W 11 11 31 739; exact W 7 11 37 739; exact W 7 19 31 739; exact W 11 11 37 739; exact W 7 7 47 739

open OMA OMA.S_oeis_a230224 in
theorem OMA.b4 : ∀ n : ℕ, 401 ≤ n → n ≤ 500 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 19 37 739; exact W 7 11 47 739; exact W 11 19 37 739; exact W 7 7 7 787; exact W 7 7 317 479
  exact W 7 7 11 787; exact W 7 11 317 479; exact W 7 11 11 787; exact W 7 7 17 787; exact W 7 7 19 787
  exact W 7 11 17 787; exact W 7 11 19 787; exact W 11 11 17 787; exact W 11 11 19 787; exact W 7 7 317 499
  exact W 7 7 31 787; exact W 7 11 317 499; exact W 7 11 31 787; exact W 7 7 37 787; exact W 11 11 31 787
  exact W 7 11 37 787; exact W 7 19 31 787; exact W 11 11 37 787; exact W 7 7 47 787; exact W 7 19 37 787
  exact W 7 7 317 521; exact W 7 7 409 431; exact W 7 11 317 521; exact W 7 11 409 431; exact W 7 7 59 787
  exact W 11 11 409 431; exact W 7 11 59 787; exact W 7 19 409 431; exact W 11 11 59 787; exact W 7 17 59 787
  exact W 7 7 317 541; exact W 11 17 59 787; exact W 7 7 431 431; exact W 7 31 409 431; exact W 7 7 79 787
  exact W 7 17 317 541; exact W 7 7 131 739; exact W 7 17 431 431; exact W 7 11 131 739; exact W 7 17 79 787
  exact W 11 11 131 739; exact W 7 17 131 739; exact W 7 19 131 739; exact W 11 17 131 739; exact W 11 19 131 739
  exact W 7 7 367 521; exact W 7 7 151 739; exact W 7 11 367 521; exact W 7 7 107 787; exact W 7 7 157 739
  exact W 7 11 107 787; exact W 7 11 157 739; exact W 11 11 107 787; exact W 11 11 157 739; exact W 7 17 157 739
  exact W 7 7 367 541; exact W 7 7 431 479; exact W 7 11 367 541; exact W 7 11 431 479; exact W 11 11 367 541
  exact W 7 7 131 787; exact W 7 17 431 479; exact W 7 11 131 787; exact W 11 17 431 479; exact W 11 11 131 787
  exact W 7 17 131 787; exact W 7 7 409 521; exact W 11 17 131 787; exact W 7 11 409 521; exact W 11 31 367 541
  exact W 7 7 151 787; exact W 7 17 409 521; exact W 7 11 151 787; exact W 7 7 157 787; exact W 11 11 151 787
  exact W 7 11 157 787; exact W 7 7 409 541; exact W 7 7 431 521; exact W 7 11 409 541; exact W 7 11 431 521
  exact W 7 7 479 479; exact W 11 11 431 521; exact W 7 11 479 479; exact W 7 19 431 521; exact W 11 11 479 479
  exact W 7 7 229 739; exact W 7 19 479 479; exact W 7 7 431 541; exact W 11 19 479 479; exact W 7 11 431 541
  exact W 7 7 479 499; exact W 11 11 431 541; exact W 7 11 479 499; exact W 7 19 431 541; exact W 11 11 479 499

open OMA OMA.S_oeis_a230224 in
theorem OMA.b5 : ∀ n : ℕ, 501 ≤ n → n ≤ 600 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 17 479 499; exact W 7 19 479 499; exact W 11 17 479 499; exact W 11 19 479 499; exact W 7 31 431 541
  exact W 7 7 499 499; exact W 7 7 479 521; exact W 7 11 499 499; exact W 7 11 479 521; exact W 11 11 499 499
  exact W 11 11 479 521; exact W 7 17 479 521; exact W 7 19 479 521; exact W 11 17 479 521; exact W 7 7 229 787
  exact W 17 17 499 499; exact W 7 7 479 541; exact W 17 19 479 521; exact W 7 11 479 541; exact W 7 17 229 787
  exact W 11 11 479 541; exact W 7 17 479 541; exact W 7 19 479 541; exact W 11 17 479 541; exact W 11 19 479 541
  exact W 7 7 7 1031; exact W 7 7 499 541; exact W 7 7 11 1031; exact W 7 11 499 541; exact W 7 11 11 1031
  exact W 7 7 17 1031; exact W 7 7 19 1031; exact W 7 11 17 1031; exact W 7 11 19 1031; exact W 7 7 317 739
  exact W 11 11 19 1031; exact W 7 11 317 739; exact W 7 7 31 1031; exact W 11 11 317 739; exact W 7 11 31 1031
  exact W 7 7 37 1031; exact W 11 11 31 1031; exact W 7 11 37 1031; exact W 7 19 31 1031; exact W 11 11 37 1031
  exact W 7 7 47 1031; exact W 7 19 37 1031; exact W 7 7 541 541; exact W 11 19 37 1031; exact W 7 11 541 541
  exact W 7 17 47 1031; exact W 7 7 59 1031; exact W 7 17 541 541; exact W 7 11 59 1031; exact W 11 17 541 541
  exact W 11 11 59 1031; exact W 7 17 59 1031; exact W 7 19 59 1031; exact W 7 7 317 787; exact W 7 7 367 739
  exact W 7 11 317 787; exact W 7 7 79 1031; exact W 11 11 317 787; exact W 7 11 79 1031; exact W 7 17 367 739
  exact W 11 11 79 1031; exact W 7 17 79 1031; exact W 7 19 79 1031; exact W 11 17 79 1031; exact W 11 19 79 1031
  exact W 17 19 367 739; exact W 17 17 79 1031; exact W 17 19 79 1031; exact W 7 31 79 1031; exact W 7 37 367 739
  exact W 7 7 107 1031; exact W 7 37 79 1031; exact W 7 11 107 1031; exact W 11 37 79 1031; exact W 11 11 107 1031
  exact W 7 7 409 739; exact W 7 19 107 1031; exact W 7 11 409 739; exact W 7 7 367 787; exact W 11 11 409 739
  exact W 7 11 367 787; exact W 7 19 409 739; exact W 7 7 131 1031; exact W 7 17 367 787; exact W 7 11 131 1031
  exact W 11 17 367 787; exact W 7 7 431 739; exact W 7 17 131 1031; exact W 7 11 431 739; exact W 11 17 131 1031
  exact W 11 11 431 739; exact W 7 17 431 739; exact W 7 7 151 1031; exact W 11 17 431 739; exact W 7 11 151 1031

open OMA OMA.S_oeis_a230224 in
theorem OMA.b6 : ∀ n : ℕ, 601 ≤ n → n ≤ 700 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 7 1181; exact W 11 11 151 1031; exact W 7 7 11 1181; exact W 7 19 151 1031; exact W 7 7 409 787
  exact W 7 7 17 1181; exact W 7 7 19 1181; exact W 7 11 17 1181; exact W 7 11 19 1181; exact W 11 11 17 1181
  exact W 11 11 19 1181; exact W 7 17 19 1181; exact W 7 7 31 1181; exact W 11 17 19 1181; exact W 7 11 31 1181
  exact W 7 7 37 1181; exact W 11 11 31 1181; exact W 7 11 37 1181; exact W 7 19 31 1181; exact W 11 11 37 1181
  exact W 7 7 47 1181; exact W 7 19 37 1181; exact W 7 11 47 1181; exact W 11 19 37 1181; exact W 11 11 47 1181
  exact W 7 7 499 739; exact W 7 7 59 1181; exact W 7 11 499 739; exact W 7 11 59 1181; exact W 11 11 499 739
  exact W 11 11 59 1181; exact W 7 17 59 1181; exact W 7 19 59 1181; exact W 11 17 59 1181; exact W 11 19 59 1181
  exact W 17 17 499 739; exact W 7 7 79 1181; exact W 17 19 59 1181; exact W 7 11 79 1181; exact W 7 7 479 787
  exact W 11 11 79 1181; exact W 7 11 479 787; exact W 7 19 79 1181; exact W 11 11 479 787; exact W 7 17 479 787
  exact W 7 19 479 787; exact W 7 7 541 739; exact W 11 19 479 787; exact W 7 11 541 739; exact W 7 7 499 787
  exact W 7 7 107 1181; exact W 7 11 499 787; exact W 7 11 107 1181; exact W 11 11 499 787; exact W 11 11 107 1181
  exact W 7 17 107 1181; exact W 7 19 107 1181; exact W 11 17 107 1181; exact W 11 19 107 1181; exact W 17 17 499 787
  exact W 7 7 521 787; exact W 17 19 107 1181; exact W 7 7 131 1181; exact W 7 7 7 1307; exact W 7 11 131 1181
  exact W 7 7 11 1307; exact W 11 11 131 1181; exact W 7 11 11 1307; exact W 7 7 17 1307; exact W 7 7 19 1307
  exact W 7 7 541 787; exact W 7 11 19 1307; exact W 7 7 151 1181; exact W 11 11 19 1307; exact W 7 11 151 1181
  exact W 7 7 31 1307; exact W 11 11 151 1181; exact W 7 11 31 1307; exact W 7 7 37 1307; exact W 11 11 31 1307
  exact W 7 7 317 1031; exact W 7 19 31 1307; exact W 7 11 317 1031; exact W 7 7 47 1307; exact W 11 11 317 1031
  exact W 7 11 47 1307; exact W 7 19 317 1031; exact W 11 11 47 1307; exact W 7 17 47 1307; exact W 7 7 59 1307
  exact W 11 17 47 1307; exact W 7 11 59 1307; exact W 7 31 317 1031; exact W 11 11 59 1307; exact W 7 17 59 1307
  exact W 7 19 59 1307; exact W 11 17 59 1307; exact W 11 19 59 1307; exact W 7 37 47 1307; exact W 7 7 79 1307

open OMA OMA.S_oeis_a230224 in
theorem OMA.b7 : ∀ n : ℕ, 701 ≤ n → n ≤ 800 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 7 1381; exact W 7 11 79 1307; exact W 7 7 11 1381; exact W 11 11 79 1307; exact W 7 11 11 1381
  exact W 7 7 17 1381; exact W 7 7 19 1381; exact W 7 11 17 1381; exact W 7 11 19 1381; exact W 11 11 17 1381
  exact W 11 11 19 1381; exact W 7 7 229 1181; exact W 7 7 31 1381; exact W 7 7 107 1307; exact W 7 11 31 1381
  exact W 7 7 37 1381; exact W 11 11 31 1381; exact W 7 11 37 1381; exact W 7 17 107 1307; exact W 11 11 37 1381
  exact W 7 7 47 1381; exact W 7 19 37 1381; exact W 7 11 47 1381; exact W 11 19 37 1381; exact W 11 11 47 1381
  exact W 7 7 131 1307; exact W 7 7 59 1381; exact W 7 11 131 1307; exact W 7 11 59 1381; exact W 11 11 131 1307
  exact W 11 11 59 1381; exact W 7 17 59 1381; exact W 7 19 59 1381; exact W 11 17 59 1381; exact W 11 19 59 1381
  exact W 7 7 151 1307; exact W 7 7 79 1381; exact W 7 7 431 1031; exact W 7 7 157 1307; exact W 7 11 431 1031
  exact W 7 11 157 1307; exact W 11 11 431 1031; exact W 11 11 157 1307; exact W 7 17 157 1307; exact W 7 19 157 1307
  exact W 7 7 739 739; exact W 11 19 157 1307; exact W 7 11 739 739; exact W 17 17 157 1307; exact W 11 11 739 739
  exact W 7 7 107 1381; exact W 7 19 739 739; exact W 7 11 107 1381; exact W 7 7 7 1487; exact W 11 11 107 1381
  exact W 7 7 11 1487; exact W 7 19 107 1381; exact W 7 11 11 1487; exact W 7 7 17 1487; exact W 7 7 19 1487
  exact W 7 11 17 1487; exact W 7 7 479 1031; exact W 7 7 131 1381; exact W 7 11 479 1031; exact W 7 11 131 1381
  exact W 7 7 31 1487; exact W 11 11 131 1381; exact W 7 11 31 1487; exact W 7 7 37 1487; exact W 7 7 739 787
  exact W 7 11 37 1487; exact W 7 7 499 1031; exact W 7 7 151 1381; exact W 7 7 47 1487; exact W 7 7 229 1307
  exact W 7 7 157 1381; exact W 7 11 229 1307; exact W 7 11 157 1381; exact W 11 11 229 1307; exact W 7 7 59 1487
  exact W 7 7 367 1181; exact W 7 11 59 1487; exact W 7 7 521 1031; exact W 11 11 59 1487; exact W 7 11 521 1031
  exact W 7 17 367 1181; exact W 11 11 521 1031; exact W 7 17 521 1031; exact W 7 19 521 1031; exact W 7 7 79 1487
  exact W 11 19 521 1031; exact W 7 11 79 1487; exact W 7 7 541 1031; exact W 7 7 787 787; exact W 7 11 541 1031
  exact W 7 11 787 787; exact W 11 11 541 1031; exact W 11 11 787 787; exact W 7 17 787 787; exact W 7 19 787 787

open OMA OMA.S_oeis_a230224 in
theorem OMA.b8 : ∀ n : ℕ, 801 ≤ n → n ≤ 900 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 11 17 787 787; exact W 7 7 409 1181; exact W 17 17 541 1031; exact W 7 7 107 1487; exact W 17 19 787 787
  exact W 7 11 107 1487; exact W 7 17 409 1181; exact W 11 11 107 1487; exact W 7 17 107 1487; exact W 7 19 107 1487
  exact W 7 7 7 1601; exact W 7 7 229 1381; exact W 7 7 11 1601; exact W 7 11 229 1381; exact W 7 11 11 1601
  exact W 7 7 17 1601; exact W 7 7 19 1601; exact W 7 11 17 1601; exact W 7 7 317 1307; exact W 11 11 17 1601
  exact W 7 11 317 1307; exact W 7 17 19 1601; exact W 7 7 31 1601; exact W 7 17 317 1307; exact W 7 11 31 1601
  exact W 7 7 37 1601; exact W 11 11 31 1601; exact W 7 11 37 1601; exact W 7 7 157 1487; exact W 11 11 37 1601
  exact W 7 7 47 1601; exact W 7 19 37 1601; exact W 7 11 47 1601; exact W 7 17 157 1487; exact W 11 11 47 1601
  exact W 7 17 47 1601; exact W 7 7 59 1601; exact W 11 17 47 1601; exact W 7 11 59 1601; exact W 17 19 157 1487
  exact W 11 11 59 1601; exact W 7 17 59 1601; exact W 7 19 59 1601; exact W 7 7 367 1307; exact W 11 19 59 1601
  exact W 7 11 367 1307; exact W 7 7 79 1601; exact W 11 11 367 1307; exact W 7 11 79 1601; exact W 7 19 367 1307
  exact W 11 11 79 1601; exact W 7 17 79 1601; exact W 7 19 79 1601; exact W 11 17 79 1601; exact W 11 19 79 1601
  exact W 7 7 317 1381; exact W 17 17 79 1601; exact W 7 7 521 1181; exact W 7 7 7 1697; exact W 7 11 521 1181
  exact W 7 7 11 1697; exact W 11 11 521 1181; exact W 7 11 11 1697; exact W 7 7 17 1697; exact W 7 7 19 1697
  exact W 7 11 17 1697; exact W 7 11 19 1697; exact W 7 7 541 1181; exact W 11 11 19 1697; exact W 7 11 541 1181
  exact W 7 7 31 1697; exact W 11 11 541 1181; exact W 7 7 131 1601; exact W 7 7 37 1697; exact W 7 11 131 1601
  exact W 7 7 431 1307; exact W 11 11 131 1601; exact W 7 11 431 1307; exact W 7 7 47 1697; exact W 11 11 431 1307
  exact W 7 7 367 1381; exact W 7 19 431 1307; exact W 7 7 151 1601; exact W 7 7 7 1747; exact W 7 7 59 1697
  exact W 7 7 11 1747; exact W 7 11 59 1697; exact W 7 11 11 1747; exact W 7 7 17 1747; exact W 7 7 19 1747
  exact W 7 11 17 1747; exact W 7 7 739 1031; exact W 11 11 17 1747; exact W 7 11 739 1031; exact W 7 7 79 1697
  exact W 7 7 31 1747; exact W 7 11 79 1697; exact W 7 11 31 1747; exact W 7 7 37 1747; exact W 7 7 479 1307

open OMA OMA.S_oeis_a230224 in
theorem OMA.b9 : ∀ n : ℕ, 901 ≤ n → n ≤ 1000 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 11 37 1747; exact W 7 7 409 1381; exact W 11 11 37 1747; exact W 7 7 47 1747; exact W 7 17 479 1307
  exact W 7 11 47 1747; exact W 7 17 409 1381; exact W 11 11 47 1747; exact W 7 7 107 1697; exact W 7 7 59 1747
  exact W 7 11 107 1697; exact W 7 11 59 1747; exact W 7 7 431 1381; exact W 11 11 59 1747; exact W 7 11 431 1381
  exact W 7 7 787 1031; exact W 11 11 431 1381; exact W 7 11 787 1031; exact W 7 19 431 1381; exact W 7 7 79 1747
  exact W 7 7 131 1697; exact W 7 7 229 1601; exact W 7 11 131 1697; exact W 7 11 229 1601; exact W 11 11 131 1697
  exact W 11 11 229 1601; exact W 7 17 229 1601; exact W 7 19 229 1601; exact W 11 17 229 1601; exact W 11 19 229 1601
  exact W 7 7 151 1697; exact W 17 17 229 1601; exact W 7 11 151 1697; exact W 7 7 107 1747; exact W 11 11 151 1697
  exact W 7 11 107 1747; exact W 7 7 479 1381; exact W 11 11 107 1747; exact W 7 11 479 1381; exact W 7 19 107 1747
  exact W 11 11 479 1381; exact W 7 17 479 1381; exact W 7 19 479 1381; exact W 11 17 479 1381; exact W 11 19 479 1381
  exact W 7 7 131 1747; exact W 7 7 499 1381; exact W 7 11 131 1747; exact W 7 11 499 1381; exact W 11 11 131 1747
  exact W 11 11 499 1381; exact W 7 17 499 1381; exact W 7 19 499 1381; exact W 11 17 499 1381; exact W 7 7 409 1487
  exact W 7 7 151 1747; exact W 7 11 409 1487; exact W 7 7 521 1381; exact W 7 7 157 1747; exact W 7 11 521 1381
  exact W 7 11 157 1747; exact W 11 11 521 1381; exact W 11 11 157 1747; exact W 7 17 157 1747; exact W 7 19 157 1747
  exact W 7 7 317 1601; exact W 7 7 739 1181; exact W 7 7 541 1381; exact W 7 11 739 1181; exact W 7 7 229 1697
  exact W 11 11 739 1181; exact W 7 11 229 1697; exact W 7 17 541 1381; exact W 11 11 229 1697; exact W 7 17 229 1697
  exact W 7 19 229 1697; exact W 11 17 229 1697; exact W 11 19 229 1697; exact W 17 19 541 1381; exact W 17 17 229 1697
  exact W 17 19 229 1697; exact W 7 31 229 1697; exact W 7 37 541 1381; exact W 11 31 229 1697; exact W 7 37 229 1697
  exact W 7 7 7 1951; exact W 11 37 229 1697; exact W 7 7 11 1951; exact W 19 37 541 1381; exact W 7 7 479 1487
  exact W 7 7 17 1951; exact W 7 7 19 1951; exact W 7 11 17 1951; exact W 7 11 19 1951; exact W 7 7 229 1747
  exact W 11 11 19 1951; exact W 7 11 229 1747; exact W 7 7 31 1951; exact W 11 11 229 1747; exact W 7 7 499 1487

open OMA OMA.S_oeis_a230224 in
theorem OMA.b10 : ∀ n : ℕ, 1001 ≤ n → n ≤ 1100 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 37 1951; exact W 7 11 499 1487; exact W 7 11 37 1951; exact W 11 11 499 1487; exact W 11 11 37 1951
  exact W 7 7 47 1951; exact W 7 19 37 1951; exact W 7 11 47 1951; exact W 11 19 37 1951; exact W 11 11 47 1951
  exact W 7 7 521 1487; exact W 7 7 59 1951; exact W 7 11 521 1487; exact W 7 7 317 1697; exact W 11 11 521 1487
  exact W 7 11 317 1697; exact W 7 17 59 1951; exact W 11 11 317 1697; exact W 7 17 317 1697; exact W 7 19 317 1697
  exact W 7 7 541 1487; exact W 7 7 79 1951; exact W 7 7 431 1601; exact W 7 11 79 1951; exact W 7 11 431 1601
  exact W 11 11 79 1951; exact W 11 11 431 1601; exact W 7 17 431 1601; exact W 7 19 431 1601; exact W 7 7 739 1307
  exact W 11 19 431 1601; exact W 7 11 739 1307; exact W 17 17 431 1601; exact W 11 11 739 1307; exact W 7 17 739 1307
  exact W 7 7 107 1951; exact W 11 17 739 1307; exact W 7 7 1031 1031; exact W 7 7 317 1747; exact W 7 11 1031 1031
  exact W 7 11 317 1747; exact W 11 11 1031 1031; exact W 11 11 317 1747; exact W 7 17 317 1747; exact W 7 19 317 1747
  exact W 11 17 317 1747; exact W 7 7 479 1601; exact W 7 7 131 1951; exact W 7 11 479 1601; exact W 7 11 131 1951
  exact W 11 11 479 1601; exact W 11 11 131 1951; exact W 7 17 131 1951; exact W 7 7 787 1307; exact W 11 17 131 1951
  exact W 7 11 787 1307; exact W 7 7 499 1601; exact W 7 7 151 1951; exact W 7 11 499 1601; exact W 7 7 409 1697
  exact W 7 7 157 1951; exact W 7 11 409 1697; exact W 7 11 157 1951; exact W 7 7 367 1747; exact W 11 11 157 1951
  exact W 7 11 367 1747; exact W 7 7 739 1381; exact W 7 7 521 1601; exact W 7 11 739 1381; exact W 7 11 521 1601
  exact W 7 7 431 1697; exact W 11 11 521 1601; exact W 7 11 431 1697; exact W 7 19 521 1601; exact W 11 11 431 1697
  exact W 7 17 431 1697; exact W 7 19 431 1697; exact W 7 7 541 1601; exact W 11 19 431 1697; exact W 7 11 541 1601
  exact W 17 17 431 1697; exact W 11 11 541 1601; exact W 7 17 541 1601; exact W 7 19 541 1601; exact W 7 7 409 1747
  exact W 11 19 541 1601; exact W 7 11 409 1747; exact W 17 17 541 1601; exact W 11 11 409 1747; exact W 7 17 409 1747
  exact W 7 7 787 1381; exact W 11 17 409 1747; exact W 7 11 787 1381; exact W 7 59 521 1601; exact W 7 7 479 1697
  exact W 7 7 431 1747; exact W 7 7 229 1951; exact W 7 11 431 1747; exact W 7 11 229 1951; exact W 11 11 431 1747

open OMA OMA.S_oeis_a230224 in
theorem OMA.b11 : ∀ n : ℕ, 1101 ≤ n → n ≤ 1200 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 11 11 229 1951; exact W 7 17 229 1951; exact W 7 19 229 1951; exact W 11 17 229 1951; exact W 7 7 499 1697
  exact W 17 17 431 1747; exact W 7 11 499 1697; exact W 17 19 229 1951; exact W 11 11 499 1697; exact W 7 17 499 1697
  exact W 7 19 499 1697; exact W 11 17 499 1697; exact W 7 7 1031 1181; exact W 11 37 229 1951; exact W 7 11 1031 1181
  exact W 7 7 521 1697; exact W 11 11 1031 1181; exact W 7 11 521 1697; exact W 7 19 1031 1181; exact W 7 7 479 1747
  exact W 7 17 521 1697; exact W 7 11 479 1747; exact W 11 17 521 1697; exact W 11 11 479 1747; exact W 7 17 479 1747
  exact W 7 7 541 1697; exact W 11 17 479 1747; exact W 7 11 541 1697; exact W 31 31 499 1697; exact W 7 7 499 1747
  exact W 7 17 541 1697; exact W 7 11 499 1747; exact W 11 17 541 1697; exact W 11 11 499 1747; exact W 7 17 499 1747
  exact W 7 19 499 1747; exact W 11 17 499 1747; exact W 11 19 499 1747; exact W 7 59 1031 1181; exact W 17 17 499 1747
  exact W 7 7 317 1951; exact W 7 31 499 1747; exact W 7 11 317 1951; exact W 7 7 787 1487; exact W 11 11 317 1951
  exact W 7 11 787 1487; exact W 7 19 317 1951; exact W 11 11 787 1487; exact W 7 17 787 1487; exact W 7 19 787 1487
  exact W 7 7 541 1747; exact W 11 19 787 1487; exact W 7 11 541 1747; exact W 17 17 787 1487; exact W 11 11 541 1747
  exact W 7 17 541 1747; exact W 7 19 541 1747; exact W 11 17 541 1747; exact W 11 19 541 1747; exact W 37 37 499 1747
  exact W 17 17 541 1747; exact W 17 19 541 1747; exact W 7 31 541 1747; exact W 7 47 787 1487; exact W 11 31 541 1747
  exact W 7 7 367 1951; exact W 7 59 317 1951; exact W 7 11 367 1951; exact W 19 31 541 1747; exact W 11 11 367 1951
  exact W 7 17 367 1951; exact W 7 19 367 1951; exact W 11 17 367 1951; exact W 11 19 367 1951; exact W 31 31 541 1747
  exact W 7 7 1031 1307; exact W 7 7 739 1601; exact W 7 11 1031 1307; exact W 7 11 739 1601; exact W 11 11 1031 1307
  exact W 11 11 739 1601; exact W 7 17 739 1601; exact W 7 19 739 1601; exact W 11 17 739 1601; exact W 11 19 739 1601
  exact W 17 17 1031 1307; exact W 7 7 409 1951; exact W 7 7 1181 1181; exact W 7 11 409 1951; exact W 7 11 1181 1181
  exact W 11 11 409 1951; exact W 11 11 1181 1181; exact W 7 17 1181 1181; exact W 7 19 1181 1181; exact W 11 17 1181 1181
  exact W 11 19 1181 1181; exact W 17 17 409 1951; exact W 7 7 431 1951; exact W 17 19 1181 1181; exact W 7 11 431 1951

open OMA OMA.S_oeis_a230224 in
theorem OMA.b12 : ∀ n : ℕ, 1201 ≤ n → n ≤ 1300 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 787 1601; exact W 11 11 431 1951; exact W 7 11 787 1601; exact W 7 19 431 1951; exact W 11 11 787 1601
  exact W 7 17 787 1601; exact W 7 19 787 1601; exact W 11 17 787 1601; exact W 11 19 787 1601; exact W 7 31 431 1951
  exact W 17 17 787 1601; exact W 17 19 787 1601; exact W 7 7 1031 1381; exact W 7 59 1181 1181; exact W 7 11 1031 1381
  exact W 7 37 787 1601; exact W 11 11 1031 1381; exact W 7 17 1031 1381; exact W 7 19 1031 1381; exact W 11 17 1031 1381
  exact W 11 19 1031 1381; exact W 7 7 479 1951; exact W 17 17 1031 1381; exact W 7 11 479 1951; exact W 7 7 739 1697
  exact W 11 11 479 1951; exact W 7 11 739 1697; exact W 7 19 479 1951; exact W 11 11 739 1697; exact W 7 17 739 1697
  exact W 7 19 739 1697; exact W 7 7 499 1951; exact W 11 19 739 1697; exact W 7 11 499 1951; exact W 17 17 739 1697
  exact W 11 11 499 1951; exact W 7 17 499 1951; exact W 7 19 499 1951; exact W 11 17 499 1951; exact W 11 19 499 1951
  exact W 11 59 1031 1381; exact W 17 17 499 1951; exact W 7 7 521 1951; exact W 7 31 499 1951; exact W 7 11 521 1951
  exact W 11 31 499 1951; exact W 11 11 521 1951; exact W 7 17 521 1951; exact W 7 7 787 1697; exact W 7 7 739 1747
  exact W 7 7 1181 1307; exact W 7 11 739 1747; exact W 7 7 541 1951; exact W 11 11 739 1747; exact W 7 11 541 1951
  exact W 7 17 1181 1307; exact W 11 11 541 1951; exact W 7 17 541 1951; exact W 7 19 541 1951; exact W 11 17 541 1951
  exact W 11 19 541 1951; exact W 17 19 1181 1307; exact W 17 17 541 1951; exact W 17 19 541 1951; exact W 7 31 541 1951
  exact W 7 7 1031 1487; exact W 11 31 541 1951; exact W 7 11 1031 1487; exact W 19 31 1181 1307; exact W 11 11 1031 1487
  exact W 7 17 1031 1487; exact W 7 19 1031 1487; exact W 11 17 1031 1487; exact W 7 7 787 1747; exact W 11 47 541 1951
  exact W 7 11 787 1747; exact W 17 19 1031 1487; exact W 11 11 787 1747; exact W 7 17 787 1747; exact W 7 19 787 1747
  exact W 11 17 787 1747; exact W 11 19 787 1747; exact W 11 37 1031 1487; exact W 17 17 787 1747; exact W 17 19 787 1747
  exact W 7 7 7 2551; exact W 19 37 1031 1487; exact W 7 7 11 2551; exact W 7 37 787 1747; exact W 7 11 11 2551
  exact W 7 7 17 2551; exact W 7 7 19 2551; exact W 7 11 17 2551; exact W 7 11 19 2551; exact W 11 11 17 2551
  exact W 11 11 19 2551; exact W 7 17 19 2551; exact W 7 7 31 2551; exact W 11 17 19 2551; exact W 7 11 31 2551

open OMA OMA.S_oeis_a230224 in
theorem OMA.b13 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1400 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 37 2551; exact W 11 11 31 2551; exact W 7 11 37 2551; exact W 7 19 31 2551; exact W 11 11 37 2551
  exact W 7 7 47 2551; exact W 7 19 37 2551; exact W 7 11 47 2551; exact W 11 19 37 2551; exact W 11 11 47 2551
  exact W 7 17 47 2551; exact W 7 7 59 2551; exact W 11 17 47 2551; exact W 7 7 1307 1307; exact W 11 31 37 2551
  exact W 7 11 1307 1307; exact W 7 17 59 2551; exact W 11 11 1307 1307; exact W 7 17 1307 1307; exact W 7 19 1307 1307
  exact W 11 17 1307 1307; exact W 7 7 79 2551; exact W 7 7 1031 1601; exact W 7 11 79 2551; exact W 7 11 1031 1601
  exact W 11 11 79 2551; exact W 11 11 1031 1601; exact W 7 17 1031 1601; exact W 7 19 1031 1601; exact W 11 17 1031 1601
  exact W 11 19 1031 1601; exact W 17 17 79 2551; exact W 17 17 1031 1601; exact W 17 19 1031 1601; exact W 7 31 1031 1601
  exact W 7 7 107 2551; exact W 11 31 1031 1601; exact W 7 11 107 2551; exact W 11 37 79 2551; exact W 11 11 107 2551
  exact W 7 7 1181 1487; exact W 7 19 107 2551; exact W 7 11 1181 1487; exact W 11 19 107 2551; exact W 11 11 1181 1487
  exact W 7 17 1181 1487; exact W 7 19 1181 1487; exact W 7 7 131 2551; exact W 11 19 1181 1487; exact W 7 11 131 2551
  exact W 7 7 1307 1381; exact W 7 7 739 1951; exact W 7 11 1307 1381; exact W 7 11 739 1951; exact W 11 11 1307 1381
  exact W 11 11 739 1951; exact W 7 17 739 1951; exact W 7 7 151 2551; exact W 11 17 739 1951; exact W 7 11 151 2551
  exact W 7 7 157 2551; exact W 11 11 151 2551; exact W 7 11 157 2551; exact W 7 19 151 2551; exact W 11 11 157 2551
  exact W 7 17 157 2551; exact W 7 19 157 2551; exact W 11 17 157 2551; exact W 11 19 157 2551; exact W 7 31 151 2551
  exact W 7 7 1031 1697; exact W 17 19 157 2551; exact W 7 11 1031 1697; exact W 11 47 739 1951; exact W 11 11 1031 1697
  exact W 7 7 787 1951; exact W 7 19 1031 1697; exact W 7 11 787 1951; exact W 11 19 1031 1697; exact W 11 11 787 1951
  exact W 7 17 787 1951; exact W 7 19 787 1951; exact W 11 17 787 1951; exact W 11 19 787 1951; exact W 7 7 7 2749
  exact W 17 17 787 1951; exact W 7 7 11 2749; exact W 7 7 1381 1381; exact W 7 11 11 2749; exact W 7 7 17 2749
  exact W 7 7 19 2749; exact W 7 11 17 2749; exact W 7 11 19 2749; exact W 7 7 7 2767; exact W 11 11 19 2749
  exact W 7 7 11 2767; exact W 7 7 31 2749; exact W 7 7 1181 1601; exact W 7 7 17 2767; exact W 7 7 19 2767

open OMA OMA.S_oeis_a230224 in
theorem OMA.b14 : ∀ n : ℕ, 1401 ≤ n → n ≤ 1500 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 11 17 2767; exact W 7 11 19 2767; exact W 11 11 17 2767; exact W 7 7 1307 1487; exact W 7 7 47 2749
  exact W 7 7 31 2767; exact W 7 11 47 2749; exact W 7 11 31 2767; exact W 7 7 37 2767; exact W 11 11 31 2767
  exact W 7 7 59 2749; exact W 7 19 31 2767; exact W 7 11 59 2749; exact W 7 7 47 2767; exact W 11 11 59 2749
  exact W 7 11 47 2767; exact W 7 19 59 2749; exact W 11 11 47 2767; exact W 7 17 47 2767; exact W 7 7 59 2767
  exact W 7 7 79 2749; exact W 7 11 59 2767; exact W 7 11 79 2749; exact W 11 11 59 2767; exact W 11 11 79 2749
  exact W 7 17 79 2749; exact W 7 19 79 2749; exact W 11 17 79 2749; exact W 11 19 79 2749; exact W 7 7 79 2767
  exact W 17 17 79 2749; exact W 7 11 79 2767; exact W 7 31 79 2749; exact W 11 11 79 2767; exact W 7 7 107 2749
  exact W 7 19 79 2767; exact W 7 11 107 2749; exact W 11 19 79 2767; exact W 11 11 107 2749; exact W 7 17 107 2749
  exact W 7 7 317 2551; exact W 11 17 107 2749; exact W 7 11 317 2551; exact W 7 7 107 2767; exact W 11 11 317 2551
  exact W 7 7 1181 1697; exact W 7 7 131 2749; exact W 7 11 1181 1697; exact W 7 11 131 2749; exact W 11 11 1181 1697
  exact W 11 11 131 2749; exact W 7 17 131 2749; exact W 7 19 131 2749; exact W 11 17 131 2749; exact W 11 19 131 2749
  exact W 7 7 131 2767; exact W 7 7 151 2749; exact W 7 11 131 2767; exact W 7 11 151 2749; exact W 7 7 157 2749
  exact W 7 7 1307 1601; exact W 7 11 157 2749; exact W 7 11 1307 1601; exact W 11 11 157 2749; exact W 11 11 1307 1601
  exact W 7 7 151 2767; exact W 7 19 1307 1601; exact W 7 11 151 2767; exact W 7 7 7 2917; exact W 11 11 151 2767
  exact W 7 7 11 2917; exact W 7 19 151 2767; exact W 7 11 11 2917; exact W 7 7 17 2917; exact W 7 7 19 2917
  exact W 7 11 17 2917; exact W 7 11 19 2917; exact W 11 11 17 2917; exact W 11 11 19 2917; exact W 7 17 19 2917
  exact W 7 7 31 2917; exact W 11 17 19 2917; exact W 7 11 31 2917; exact W 7 7 37 2917; exact W 11 11 31 2917
  exact W 7 11 37 2917; exact W 7 7 409 2551; exact W 11 11 37 2917; exact W 7 7 47 2917; exact W 7 19 37 2917
  exact W 7 11 47 2917; exact W 7 17 409 2551; exact W 11 11 47 2917; exact W 7 7 1487 1487; exact W 7 7 59 2917
  exact W 7 7 229 2749; exact W 7 11 59 2917; exact W 7 7 431 2551; exact W 11 11 59 2917; exact W 7 11 431 2551

open OMA OMA.S_oeis_a230224 in
theorem OMA.b15 : ∀ n : ℕ, 1501 ≤ n → n ≤ 1600 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 17 229 2749; exact W 11 11 431 2551; exact W 7 17 431 2551; exact W 7 19 431 2551; exact W 7 7 79 2917
  exact W 11 19 431 2551; exact W 7 11 79 2917; exact W 17 17 431 2551; exact W 7 7 1307 1697; exact W 7 17 79 2917
  exact W 7 11 1307 1697; exact W 11 17 79 2917; exact W 11 11 1307 1697; exact W 7 17 1307 1697; exact W 7 19 1307 1697
  exact W 11 17 1307 1697; exact W 11 19 1307 1697; exact W 7 47 431 2551; exact W 7 7 107 2917; exact W 17 19 1307 1697
  exact W 7 11 107 2917; exact W 7 7 479 2551; exact W 11 11 107 2917; exact W 7 11 479 2551; exact W 7 19 107 2917
  exact W 11 11 479 2551; exact W 7 17 479 2551; exact W 7 19 479 2551; exact W 11 17 479 2551; exact W 11 19 479 2551
  exact W 7 7 131 2917; exact W 7 7 499 2551; exact W 7 11 131 2917; exact W 7 7 1307 1747; exact W 11 11 131 2917
  exact W 7 11 1307 1747; exact W 7 17 499 2551; exact W 11 11 1307 1747; exact W 7 17 1307 1747; exact W 7 7 317 2749
  exact W 7 7 151 2917; exact W 7 11 317 2749; exact W 7 7 521 2551; exact W 7 7 157 2917; exact W 7 11 521 2551
  exact W 7 7 1381 1697; exact W 11 11 521 2551; exact W 7 11 1381 1697; exact W 7 7 317 2767; exact W 11 11 1381 1697
  exact W 7 7 1487 1601; exact W 7 19 1381 1697; exact W 7 7 541 2551; exact W 7 17 317 2767; exact W 7 11 541 2551
  exact W 7 17 1487 1601; exact W 11 11 541 2551; exact W 7 17 541 2551; exact W 7 19 541 2551; exact W 11 17 541 2551
  exact W 11 19 541 2551; exact W 17 19 1487 1601; exact W 17 17 541 2551; exact W 17 19 541 2551; exact W 7 7 367 2749
  exact W 7 37 1487 1601; exact W 7 11 367 2749; exact W 7 37 541 2551; exact W 11 11 367 2749; exact W 7 17 367 2749
  exact W 7 7 1381 1747; exact W 11 17 367 2749; exact W 7 7 1181 1951; exact W 7 7 367 2767; exact W 7 11 1181 1951
  exact W 7 11 367 2767; exact W 11 11 1181 1951; exact W 11 11 367 2767; exact W 7 17 367 2767; exact W 7 7 229 2917
  exact W 11 17 367 2767; exact W 7 11 229 2917; exact W 17 17 1181 1951; exact W 11 11 229 2917; exact W 7 17 229 2917
  exact W 7 7 409 2749; exact W 11 17 229 2917; exact W 7 11 409 2749; exact W 7 37 367 2767; exact W 11 11 409 2749
  exact W 7 17 409 2749; exact W 7 19 409 2749; exact W 11 17 409 2749; exact W 11 19 409 2749; exact W 7 7 409 2767
  exact W 17 17 409 2749; exact W 7 7 431 2749; exact W 7 31 409 2749; exact W 7 7 1487 1697; exact W 7 17 409 2767

open OMA OMA.S_oeis_a230224 in
theorem OMA.b16 : ∀ n : ℕ, 1601 ≤ n → n ≤ 1700 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 11 1487 1697; exact W 7 17 431 2749; exact W 11 11 1487 1697; exact W 7 17 1487 1697; exact W 7 19 1487 1697
  exact W 7 7 431 2767; exact W 11 19 1487 1697; exact W 7 7 1601 1601; exact W 17 17 1487 1697; exact W 7 11 1601 1601
  exact W 7 17 431 2767; exact W 11 11 1601 1601; exact W 7 17 1601 1601; exact W 7 19 1601 1601; exact W 11 17 1601 1601
  exact W 11 19 1601 1601; exact W 17 19 431 2767; exact W 17 17 1601 1601; exact W 17 19 1601 1601; exact W 7 31 1601 1601
  exact W 7 7 479 2749; exact W 11 31 1601 1601; exact W 7 11 479 2749; exact W 7 7 317 2917; exact W 11 11 479 2749
  exact W 7 11 317 2917; exact W 7 19 479 2749; exact W 11 11 317 2917; exact W 7 17 317 2917; exact W 7 7 479 2767
  exact W 7 7 499 2749; exact W 7 11 479 2767; exact W 7 11 499 2749; exact W 11 11 479 2767; exact W 11 11 499 2749
  exact W 7 7 7 3251; exact W 7 19 499 2749; exact W 7 7 11 3251; exact W 11 19 499 2749; exact W 7 7 499 2767
  exact W 7 7 17 3251; exact W 7 7 19 3251; exact W 7 11 17 3251; exact W 7 11 19 3251; exact W 11 11 17 3251
  exact W 11 11 19 3251; exact W 7 17 19 3251; exact W 7 7 31 3251; exact W 7 7 367 2917; exact W 7 11 31 3251
  exact W 7 7 37 3251; exact W 7 7 541 2749; exact W 7 11 37 3251; exact W 7 11 541 2749; exact W 11 11 37 3251
  exact W 7 7 47 3251; exact W 7 17 541 2749; exact W 7 11 47 3251; exact W 11 17 541 2749; exact W 11 11 47 3251
  exact W 7 7 541 2767; exact W 7 7 59 3251; exact W 7 11 541 2767; exact W 7 11 59 3251; exact W 11 11 541 2767
  exact W 11 11 59 3251; exact W 7 17 59 3251; exact W 7 19 59 3251; exact W 11 17 59 3251; exact W 7 7 409 2917
  exact W 17 17 541 2767; exact W 7 7 79 3251; exact W 7 7 1381 1951; exact W 7 11 79 3251; exact W 7 11 1381 1951
  exact W 7 7 787 2551; exact W 11 11 1381 1951; exact W 7 11 787 2551; exact W 7 19 1381 1951; exact W 11 11 787 2551
  exact W 7 7 431 2917; exact W 7 19 787 2551; exact W 7 11 431 2917; exact W 11 19 787 2551; exact W 11 11 431 2917
  exact W 7 7 107 3251; exact W 7 19 431 2917; exact W 7 11 107 3251; exact W 11 19 431 2917; exact W 11 11 107 3251
  exact W 7 17 107 3251; exact W 7 19 107 3251; exact W 11 17 107 3251; exact W 11 19 107 3251; exact W 11 31 431 2917
  exact W 17 17 107 3251; exact W 17 19 107 3251; exact W 7 7 131 3251; exact W 19 31 431 2917; exact W 7 11 131 3251

open OMA OMA.S_oeis_a230224 in
theorem OMA.b17 : ∀ n : ℕ, 1701 ≤ n → n ≤ 1800 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 37 107 3251; exact W 11 11 131 3251; exact W 7 17 131 3251; exact W 7 7 1697 1697; exact W 7 7 479 2917
  exact W 7 7 7 3391; exact W 7 11 479 2917; exact W 7 7 11 3391; exact W 11 11 479 2917; exact W 7 11 11 3391
  exact W 7 7 17 3391; exact W 7 7 19 3391; exact W 7 11 17 3391; exact W 7 11 19 3391; exact W 7 7 499 2917
  exact W 11 11 19 3391; exact W 7 11 499 2917; exact W 7 7 31 3391; exact W 11 11 499 2917; exact W 7 11 31 3391
  exact W 7 7 37 3391; exact W 11 11 31 3391; exact W 7 11 37 3391; exact W 7 19 31 3391; exact W 11 11 37 3391
  exact W 7 7 47 3391; exact W 7 19 37 3391; exact W 7 11 47 3391; exact W 7 7 1697 1747; exact W 11 11 47 3391
  exact W 7 11 1697 1747; exact W 7 7 59 3391; exact W 11 11 1697 1747; exact W 7 11 59 3391; exact W 7 7 7 3449
  exact W 7 7 541 2917; exact W 7 7 11 3449; exact W 7 11 541 2917; exact W 7 11 11 3449; exact W 7 7 17 3449
  exact W 7 7 19 3449; exact W 7 7 79 3391; exact W 7 11 19 3449; exact W 7 11 79 3391; exact W 11 11 19 3449
  exact W 11 11 79 3391; exact W 7 7 31 3449; exact W 7 19 79 3391; exact W 7 11 31 3449; exact W 7 7 37 3449
  exact W 7 7 739 2749; exact W 7 11 37 3449; exact W 7 11 739 2749; exact W 7 7 1747 1747; exact W 7 7 47 3449
  exact W 7 7 107 3391; exact W 7 11 47 3449; exact W 7 11 107 3391; exact W 11 11 47 3449; exact W 7 7 739 2767
  exact W 7 7 59 3449; exact W 7 11 739 2767; exact W 7 11 59 3449; exact W 11 11 739 2767; exact W 11 11 59 3449
  exact W 7 17 59 3449; exact W 7 19 59 3449; exact W 7 7 131 3391; exact W 11 19 59 3449; exact W 7 11 131 3391
  exact W 7 7 79 3449; exact W 11 11 131 3391; exact W 7 11 79 3449; exact W 7 19 131 3391; exact W 7 7 787 2749
  exact W 7 17 79 3449; exact W 7 11 787 2749; exact W 7 7 151 3391; exact W 11 11 787 2749; exact W 7 11 151 3391
  exact W 7 7 157 3391; exact W 11 11 151 3391; exact W 7 7 1601 1951; exact W 7 7 787 2767; exact W 7 7 107 3449
  exact W 7 11 787 2767; exact W 7 11 107 3449; exact W 11 11 787 2767; exact W 11 11 107 3449; exact W 7 17 107 3449
  exact W 7 7 317 3251; exact W 11 17 107 3449; exact W 7 11 317 3251; exact W 17 17 787 2767; exact W 11 11 317 3251
  exact W 7 17 317 3251; exact W 7 7 131 3449; exact W 7 7 1031 2551; exact W 7 11 131 3449; exact W 7 11 1031 2551

open OMA OMA.S_oeis_a230224 in
theorem OMA.b18 : ∀ n : ℕ, 1801 ≤ n → n ≤ 1900 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 7 3581; exact W 11 11 1031 2551; exact W 7 7 11 3581; exact W 7 19 1031 2551; exact W 7 11 11 3581
  exact W 7 7 17 3581; exact W 7 7 19 3581; exact W 7 11 17 3581; exact W 7 11 19 3581; exact W 7 7 157 3449
  exact W 11 11 19 3581; exact W 7 11 157 3449; exact W 7 7 31 3581; exact W 11 11 157 3449; exact W 7 11 31 3581
  exact W 7 7 37 3581; exact W 7 7 229 3391; exact W 7 11 37 3581; exact W 7 11 229 3391; exact W 11 11 37 3581
  exact W 7 7 47 3581; exact W 7 17 229 3391; exact W 7 11 47 3581; exact W 11 17 229 3391; exact W 11 11 47 3581
  exact W 7 17 47 3581; exact W 7 7 59 3581; exact W 11 17 47 3581; exact W 7 11 59 3581; exact W 11 31 37 3581
  exact W 7 7 1697 1951; exact W 7 17 59 3581; exact W 7 11 1697 1951; exact W 11 17 59 3581; exact W 7 7 739 2917
  exact W 7 17 1697 1951; exact W 7 7 79 3581; exact W 11 17 1697 1951; exact W 7 11 79 3581; exact W 7 17 739 2917
  exact W 11 11 79 3581; exact W 7 17 79 3581; exact W 7 19 79 3581; exact W 11 17 79 3581; exact W 11 19 79 3581
  exact W 7 7 229 3449; exact W 17 17 79 3581; exact W 7 7 431 3251; exact W 7 31 79 3581; exact W 7 11 431 3251
  exact W 7 7 107 3581; exact W 11 11 431 3251; exact W 7 11 107 3581; exact W 7 19 431 3251; exact W 11 11 107 3581
  exact W 7 7 1747 1951; exact W 7 19 107 3581; exact W 7 11 1747 1951; exact W 7 7 787 2917; exact W 11 11 1747 1951
  exact W 7 7 317 3391; exact W 7 19 1747 1951; exact W 7 7 131 3581; exact W 7 17 787 2917; exact W 7 11 131 3581
  exact W 7 17 317 3391; exact W 11 11 131 3581; exact W 7 17 131 3581; exact W 7 19 131 3581; exact W 11 17 131 3581
  exact W 11 19 131 3581; exact W 7 7 479 3251; exact W 7 7 151 3581; exact W 7 11 479 3251; exact W 7 11 151 3581
  exact W 7 7 157 3581; exact W 11 11 151 3581; exact W 7 11 157 3581; exact W 7 19 151 3581; exact W 11 11 157 3581
  exact W 7 17 157 3581; exact W 7 7 499 3251; exact W 11 17 157 3581; exact W 7 11 499 3251; exact W 7 31 151 3581
  exact W 7 7 367 3391; exact W 7 17 499 3251; exact W 7 11 367 3391; exact W 11 17 499 3251; exact W 7 7 317 3449
  exact W 7 17 367 3391; exact W 7 11 317 3449; exact W 7 7 521 3251; exact W 11 11 317 3449; exact W 7 11 521 3251
  exact W 7 19 317 3449; exact W 7 7 1031 2749; exact W 7 17 521 3251; exact W 7 11 1031 2749; exact W 11 17 521 3251

open OMA OMA.S_oeis_a230224 in
theorem OMA.b19 : ∀ n : ℕ, 1901 ≤ n → n ≤ 2000 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 11 11 1031 2749; exact W 7 17 1031 2749; exact W 7 7 541 3251; exact W 11 17 1031 2749; exact W 7 11 541 3251
  exact W 7 7 1031 2767; exact W 7 7 409 3391; exact W 7 11 1031 2767; exact W 7 11 409 3391; exact W 11 11 1031 2767
  exact W 11 11 409 3391; exact W 7 7 229 3581; exact W 7 19 409 3391; exact W 7 11 229 3581; exact W 7 7 367 3449
  exact W 11 11 229 3581; exact W 7 11 367 3449; exact W 7 7 431 3391; exact W 11 11 367 3449; exact W 7 11 431 3391
  exact W 7 19 367 3449; exact W 11 11 431 3391; exact W 7 17 431 3391; exact W 7 19 431 3391; exact W 11 17 431 3391
  exact W 11 19 431 3391; exact W 7 31 367 3449; exact W 17 17 431 3391; exact W 17 19 431 3391; exact W 7 31 431 3391
  exact W 31 31 409 3391; exact W 11 31 431 3391; exact W 7 37 431 3391; exact W 11 47 229 3581; exact W 11 37 431 3391
  exact W 7 7 409 3449; exact W 11 47 367 3449; exact W 7 11 409 3449; exact W 19 37 431 3391; exact W 11 11 409 3449
  exact W 7 17 409 3449; exact W 7 7 479 3391; exact W 11 17 409 3449; exact W 7 11 479 3391; exact W 31 37 431 3391
  exact W 11 11 479 3391; exact W 7 7 431 3449; exact W 7 19 479 3391; exact W 7 11 431 3449; exact W 11 19 479 3391
  exact W 11 11 431 3449; exact W 7 7 499 3391; exact W 7 19 431 3449; exact W 7 11 499 3391; exact W 11 19 431 3449
  exact W 7 7 317 3581; exact W 7 17 499 3391; exact W 7 7 1951 1951; exact W 11 17 499 3391; exact W 7 11 1951 1951
  exact W 7 17 317 3581; exact W 11 11 1951 1951; exact W 7 7 521 3391; exact W 7 19 1951 1951; exact W 7 11 521 3391
  exact W 11 19 1951 1951; exact W 11 11 521 3391; exact W 7 17 521 3391; exact W 7 19 521 3391; exact W 11 17 521 3391
  exact W 7 7 479 3449; exact W 7 7 1181 2749; exact W 7 7 541 3391; exact W 7 11 1181 2749; exact W 7 11 541 3391
  exact W 7 7 7 3931; exact W 11 11 541 3391; exact W 7 7 11 3931; exact W 7 19 541 3391; exact W 7 11 11 3931
  exact W 7 7 17 3931; exact W 7 7 19 3931; exact W 7 11 17 3931; exact W 7 11 19 3931; exact W 11 11 17 3931
  exact W 11 11 19 3931; exact W 7 17 19 3931; exact W 7 7 31 3931; exact W 11 17 19 3931; exact W 7 11 31 3931
  exact W 7 7 37 3931; exact W 7 7 521 3449; exact W 7 11 37 3931; exact W 7 11 521 3449; exact W 11 11 37 3931
  exact W 7 7 47 3931; exact W 7 17 521 3449; exact W 7 11 47 3931; exact W 11 17 521 3449; exact W 11 11 47 3931

open OMA OMA.S_oeis_a230224 in
theorem OMA.b20 : ∀ n : ℕ, 2001 ≤ n → n ≤ 2100 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 17 47 3931; exact W 7 7 59 3931; exact W 11 17 47 3931; exact W 7 11 59 3931; exact W 11 31 37 3931
  exact W 11 11 59 3931; exact W 7 17 59 3931; exact W 7 19 59 3931; exact W 11 17 59 3931; exact W 11 19 59 3931
  exact W 7 37 47 3931; exact W 7 7 79 3931; exact W 7 7 431 3581; exact W 7 11 79 3931; exact W 7 11 431 3581
  exact W 11 11 79 3931; exact W 11 11 431 3581; exact W 7 17 431 3581; exact W 7 19 431 3581; exact W 11 17 431 3581
  exact W 11 19 431 3581; exact W 17 17 79 3931; exact W 17 17 431 3581; exact W 17 19 431 3581; exact W 7 31 431 3581
  exact W 7 7 107 3931; exact W 11 31 431 3581; exact W 7 11 107 3931; exact W 11 37 79 3931; exact W 11 11 107 3931
  exact W 7 17 107 3931; exact W 7 19 107 3931; exact W 11 17 107 3931; exact W 11 19 107 3931; exact W 7 7 1307 2749
  exact W 17 17 107 3931; exact W 7 7 479 3581; exact W 7 7 131 3931; exact W 7 11 479 3581; exact W 7 11 131 3931
  exact W 11 11 479 3581; exact W 11 11 131 3931; exact W 7 17 131 3931; exact W 7 7 1307 2767; exact W 11 17 131 3931
  exact W 7 11 1307 2767; exact W 7 7 499 3581; exact W 7 7 151 3931; exact W 7 11 499 3581; exact W 7 11 151 3931
  exact W 7 7 157 3931; exact W 11 11 151 3931; exact W 7 11 157 3931; exact W 7 19 151 3931; exact W 11 11 157 3931
  exact W 7 7 1181 2917; exact W 7 19 157 3931; exact W 7 7 521 3581; exact W 11 19 157 3931; exact W 7 11 521 3581
  exact W 7 17 1181 2917; exact W 11 11 521 3581; exact W 7 17 521 3581; exact W 7 19 521 3581; exact W 11 17 521 3581
  exact W 11 19 521 3581; exact W 17 19 1181 2917; exact W 7 7 541 3581; exact W 17 19 521 3581; exact W 7 11 541 3581
  exact W 7 37 1181 2917; exact W 7 7 739 3391; exact W 7 17 541 3581; exact W 7 11 739 3391; exact W 11 17 541 3581
  exact W 11 11 739 3391; exact W 7 17 739 3391; exact W 7 19 739 3391; exact W 11 17 739 3391; exact W 11 19 739 3391
  exact W 7 7 1381 2767; exact W 17 17 739 3391; exact W 7 7 1601 2551; exact W 7 31 739 3391; exact W 7 11 1601 2551
  exact W 7 17 1381 2767; exact W 7 7 229 3931; exact W 7 17 1601 2551; exact W 7 11 229 3931; exact W 11 17 1601 2551
  exact W 11 11 229 3931; exact W 7 17 229 3931; exact W 7 19 229 3931; exact W 11 17 229 3931; exact W 11 19 229 3931
  exact W 7 7 787 3391; exact W 17 17 229 3931; exact W 7 11 787 3391; exact W 7 31 229 3931; exact W 11 11 787 3391

open OMA OMA.S_oeis_a230224 in
theorem OMA.b21 : ∀ n : ℕ, 2101 ≤ n → n ≤ 2200 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 739 3449; exact W 7 19 787 3391; exact W 7 11 739 3449; exact W 11 19 787 3391; exact W 11 11 739 3449
  exact W 7 17 739 3449; exact W 7 19 739 3449; exact W 11 17 739 3449; exact W 11 19 739 3449; exact W 11 31 787 3391
  exact W 17 17 739 3449; exact W 17 19 739 3449; exact W 7 31 739 3449; exact W 19 31 787 3391; exact W 11 31 739 3449
  exact W 7 37 739 3449; exact W 19 37 787 3391; exact W 11 37 739 3449; exact W 7 7 7 4217; exact W 31 31 787 3391
  exact W 7 7 11 4217; exact W 19 37 739 3449; exact W 7 11 11 4217; exact W 7 7 17 4217; exact W 7 7 19 4217
  exact W 7 11 17 4217; exact W 7 11 19 4217; exact W 11 11 17 4217; exact W 11 11 19 4217; exact W 7 17 19 4217
  exact W 7 7 31 4217; exact W 11 17 19 4217; exact W 7 11 31 4217; exact W 7 7 37 4217; exact W 11 11 31 4217
  exact W 7 11 37 4217; exact W 7 19 31 4217; exact W 11 11 37 4217; exact W 7 7 47 4217; exact W 7 19 37 4217
  exact W 7 11 47 4217; exact W 11 19 37 4217; exact W 11 11 47 4217; exact W 7 17 47 4217; exact W 7 7 59 4217
  exact W 11 17 47 4217; exact W 7 11 59 4217; exact W 7 7 1031 3251; exact W 11 11 59 4217; exact W 7 11 1031 3251
  exact W 7 19 59 4217; exact W 11 11 1031 3251; exact W 7 17 1031 3251; exact W 7 19 1031 3251; exact W 7 7 79 4217
  exact W 7 7 367 3931; exact W 7 11 79 4217; exact W 7 11 367 3931; exact W 11 11 79 4217; exact W 11 11 367 3931
  exact W 7 17 367 3931; exact W 7 19 367 3931; exact W 11 17 367 3931; exact W 11 19 367 3931; exact W 17 17 79 4217
  exact W 17 17 367 3931; exact W 7 7 739 3581; exact W 7 31 367 3931; exact W 7 7 107 4217; exact W 11 31 367 3931
  exact W 7 11 107 4217; exact W 7 17 739 3581; exact W 11 11 107 4217; exact W 7 17 107 4217; exact W 7 19 107 4217
  exact W 11 17 107 4217; exact W 7 7 409 3931; exact W 17 19 739 3581; exact W 7 11 409 3931; exact W 17 19 107 4217
  exact W 7 7 131 4217; exact W 7 7 1601 2749; exact W 7 11 131 4217; exact W 7 11 1601 2749; exact W 7 7 7 4349
  exact W 11 11 1601 2749; exact W 7 7 11 4349; exact W 7 7 431 3931; exact W 7 11 11 4349; exact W 7 7 17 4349
  exact W 7 7 19 4349; exact W 7 11 17 4349; exact W 7 11 19 4349; exact W 7 7 157 4217; exact W 11 11 19 4349
  exact W 7 11 157 4217; exact W 7 7 31 4349; exact W 11 11 157 4217; exact W 7 11 31 4349; exact W 7 7 37 4349

open OMA OMA.S_oeis_a230224 in
theorem OMA.b22 : ∀ n : ℕ, 2201 ≤ n → n ≤ 2300 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 11 11 31 4349; exact W 7 11 37 4349; exact W 7 19 31 4349; exact W 11 11 37 4349; exact W 7 7 47 4349
  exact W 7 19 37 4349; exact W 7 11 47 4349; exact W 11 19 37 4349; exact W 7 7 1487 2917; exact W 7 17 47 4349
  exact W 7 7 59 4349; exact W 7 7 479 3931; exact W 7 11 59 4349; exact W 7 11 479 3931; exact W 11 11 59 4349
  exact W 11 11 479 3931; exact W 7 17 479 3931; exact W 7 7 1031 3391; exact W 11 17 479 3931; exact W 7 11 1031 3391
  exact W 7 7 79 4349; exact W 7 7 499 3931; exact W 7 7 1181 3251; exact W 7 11 499 3931; exact W 7 11 1181 3251
  exact W 11 11 499 3931; exact W 11 11 1181 3251; exact W 7 17 1181 3251; exact W 7 19 1181 3251; exact W 7 7 229 4217
  exact W 11 19 1181 3251; exact W 7 11 229 4217; exact W 7 7 521 3931; exact W 7 7 7 4447; exact W 7 7 107 4349
  exact W 7 7 11 4447; exact W 7 11 107 4349; exact W 7 11 11 4447; exact W 7 7 17 4447; exact W 7 7 19 4447
  exact W 7 11 17 4447; exact W 7 11 19 4447; exact W 7 7 541 3931; exact W 11 11 19 4447; exact W 7 11 541 3931
  exact W 7 7 31 4447; exact W 7 7 131 4349; exact W 7 11 31 4447; exact W 7 7 37 4447; exact W 11 11 31 4447
  exact W 7 11 37 4447; exact W 7 17 131 4349; exact W 11 11 37 4447; exact W 7 7 47 4447; exact W 7 7 1747 2749
  exact W 7 11 47 4447; exact W 7 7 151 4349; exact W 7 7 1951 2551; exact W 7 11 151 4349; exact W 7 7 59 4447
  exact W 11 11 151 4349; exact W 7 11 59 4447; exact W 7 17 1951 2551; exact W 7 7 1747 2767; exact W 7 17 59 4447
  exact W 7 7 1601 2917; exact W 11 17 59 4447; exact W 7 11 1601 2917; exact W 7 17 1747 2767; exact W 7 7 79 4447
  exact W 7 17 1601 2917; exact W 7 11 79 4447; exact W 11 17 1601 2917; exact W 7 7 317 4217; exact W 7 17 79 4447
  exact W 7 11 317 4217; exact W 11 17 79 4447; exact W 11 11 317 4217; exact W 7 17 317 4217; exact W 7 19 317 4217
  exact W 11 17 317 4217; exact W 11 19 317 4217; exact W 11 37 1601 2917; exact W 7 7 107 4447; exact W 17 19 317 4217
  exact W 7 7 1307 3251; exact W 11 37 79 4447; exact W 7 11 1307 3251; exact W 7 17 107 4447; exact W 11 11 1307 3251
  exact W 7 17 1307 3251; exact W 7 19 1307 3251; exact W 7 7 1181 3391; exact W 7 7 7 4567; exact W 7 11 1181 3391
  exact W 7 7 11 4567; exact W 11 11 1181 3391; exact W 7 11 11 4567; exact W 7 7 17 4567; exact W 7 7 19 4567

open OMA OMA.S_oeis_a230224 in
theorem OMA.b23 : ∀ n : ℕ, 2301 ≤ n → n ≤ 2400 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 11 17 4567; exact W 7 11 19 4567; exact W 11 11 17 4567; exact W 11 11 19 4567; exact W 7 17 19 4567
  exact W 7 7 31 4567; exact W 11 17 19 4567; exact W 7 11 31 4567; exact W 7 7 37 4567; exact W 11 11 31 4567
  exact W 7 11 37 4567; exact W 7 19 31 4567; exact W 7 7 1031 3581; exact W 7 7 47 4567; exact W 7 11 1031 3581
  exact W 7 11 47 4567; exact W 11 11 1031 3581; exact W 11 11 47 4567; exact W 7 17 47 4567; exact W 7 7 59 4567
  exact W 11 17 47 4567; exact W 7 7 1181 3449; exact W 7 7 1381 3251; exact W 7 11 1181 3449; exact W 7 11 1381 3251
  exact W 11 11 1181 3449; exact W 11 11 1381 3251; exact W 7 17 1381 3251; exact W 7 19 1381 3251; exact W 7 7 7 4639
  exact W 7 7 431 4217; exact W 7 7 11 4639; exact W 7 11 431 4217; exact W 7 11 11 4639; exact W 7 7 17 4639
  exact W 7 7 19 4639; exact W 7 11 17 4639; exact W 7 11 19 4639; exact W 7 7 1747 2917; exact W 7 7 317 4349
  exact W 7 11 1747 2917; exact W 7 7 31 4639; exact W 11 11 1747 2917; exact W 7 7 107 4567; exact W 7 7 37 4639
  exact W 7 11 107 4567; exact W 7 11 37 4639; exact W 11 11 107 4567; exact W 11 11 37 4639; exact W 7 7 47 4639
  exact W 7 19 37 4639; exact W 7 11 47 4639; exact W 11 19 37 4639; exact W 11 11 47 4639; exact W 7 7 479 4217
  exact W 7 7 59 4639; exact W 7 7 1951 2749; exact W 7 11 59 4639; exact W 7 11 1951 2749; exact W 11 11 59 4639
  exact W 11 11 1951 2749; exact W 7 17 1951 2749; exact W 7 19 1951 2749; exact W 11 17 1951 2749; exact W 7 7 367 4349
  exact W 7 7 79 4639; exact W 7 11 367 4349; exact W 7 11 79 4639; exact W 7 7 157 4567; exact W 11 11 79 4639
  exact W 7 7 7 4721; exact W 7 19 79 4639; exact W 7 7 11 4721; exact W 7 17 157 4567; exact W 7 11 11 4721
  exact W 7 7 17 4721; exact W 7 7 19 4721; exact W 7 11 17 4721; exact W 7 11 19 4721; exact W 7 7 107 4639
  exact W 11 11 19 4721; exact W 7 11 107 4639; exact W 7 7 31 4721; exact W 11 11 107 4639; exact W 7 7 1307 3449
  exact W 7 7 37 4721; exact W 7 11 1307 3449; exact W 7 7 1181 3581; exact W 7 7 317 4447; exact W 7 11 1181 3581
  exact W 7 7 47 4721; exact W 7 7 131 4639; exact W 7 7 1381 3391; exact W 7 11 131 4639; exact W 7 11 1381 3391
  exact W 11 11 131 4639; exact W 7 7 59 4721; exact W 7 17 1381 3391; exact W 7 11 59 4721; exact W 11 17 1381 3391

open OMA OMA.S_oeis_a230224 in
theorem OMA.b24 : ∀ n : ℕ, 2401 ≤ n → n ≤ 2500 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 11 11 59 4721; exact W 7 7 151 4639; exact W 7 19 59 4721; exact W 7 11 151 4639; exact W 7 7 157 4639
  exact W 11 11 151 4639; exact W 7 7 79 4721; exact W 7 19 151 4639; exact W 7 11 79 4721; exact W 7 17 157 4639
  exact W 11 11 79 4721; exact W 7 17 79 4721; exact W 7 19 79 4721; exact W 7 7 367 4447; exact W 11 19 79 4721
  exact W 7 11 367 4447; exact W 17 17 79 4721; exact W 11 11 367 4447; exact W 7 17 367 4447; exact W 7 19 367 4447
  exact W 7 7 107 4721; exact W 7 7 1381 3449; exact W 7 11 107 4721; exact W 7 11 1381 3449; exact W 11 11 107 4721
  exact W 11 11 1381 3449; exact W 7 17 1381 3449; exact W 7 19 1381 3449; exact W 11 17 1381 3449; exact W 11 19 1381 3449
  exact W 7 7 499 4349; exact W 17 17 1381 3449; exact W 7 7 131 4721; exact W 7 31 1381 3449; exact W 7 7 409 4447
  exact W 7 17 499 4349; exact W 7 11 409 4447; exact W 7 17 131 4721; exact W 11 11 409 4447; exact W 7 17 409 4447
  exact W 7 7 229 4639; exact W 7 7 521 4349; exact W 7 7 151 4721; exact W 7 11 521 4349; exact W 7 11 151 4721
  exact W 7 7 157 4721; exact W 11 11 151 4721; exact W 7 11 157 4721; exact W 7 7 317 4567; exact W 11 11 157 4721
  exact W 7 7 1307 3581; exact W 7 7 541 4349; exact W 7 11 1307 3581; exact W 7 11 541 4349; exact W 11 11 1307 3581
  exact W 11 11 541 4349; exact W 7 17 541 4349; exact W 7 19 541 4349; exact W 11 17 541 4349; exact W 11 19 541 4349
  exact W 17 17 1307 3581; exact W 17 17 541 4349; exact W 17 19 541 4349; exact W 7 31 541 4349; exact W 7 7 7 4909
  exact W 11 31 541 4349; exact W 7 7 11 4909; exact W 11 37 1307 3581; exact W 7 11 11 4909; exact W 7 7 17 4909
  exact W 7 7 19 4909; exact W 7 11 17 4909; exact W 7 11 19 4909; exact W 7 7 367 4567; exact W 7 7 1487 3449
  exact W 7 11 367 4567; exact W 7 7 31 4909; exact W 11 11 367 4567; exact W 7 11 31 4909; exact W 7 7 37 4909
  exact W 7 7 1697 3251; exact W 7 7 229 4721; exact W 7 11 1697 3251; exact W 7 11 229 4721; exact W 7 7 47 4909
  exact W 11 11 229 4721; exact W 7 11 47 4909; exact W 7 7 1031 3931; exact W 11 11 47 4909; exact W 7 11 1031 3931
  exact W 7 7 59 4909; exact W 11 11 1031 3931; exact W 7 11 59 4909; exact W 7 7 7 4967; exact W 7 7 409 4567
  exact W 7 7 11 4967; exact W 7 11 409 4567; exact W 7 11 11 4967; exact W 7 7 17 4967; exact W 7 7 19 4967

open OMA OMA.S_oeis_a230224 in
theorem OMA.b25 : ∀ n : ℕ, 2501 ≤ n → n ≤ 2600 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 79 4909; exact W 7 11 19 4967; exact W 7 7 1601 3391; exact W 7 7 7 4987; exact W 7 11 1601 3391
  exact W 7 7 11 4987; exact W 11 11 1601 3391; exact W 7 11 11 4987; exact W 7 7 17 4987; exact W 7 7 19 4987
  exact W 7 11 17 4987; exact W 7 11 19 4987; exact W 11 11 17 4987; exact W 7 7 47 4967; exact W 7 7 107 4909
  exact W 7 7 31 4987; exact W 7 11 107 4909; exact W 7 11 31 4987; exact W 7 7 37 4987; exact W 7 7 59 4967
  exact W 7 11 37 4987; exact W 7 11 59 4967; exact W 11 11 37 4987; exact W 7 7 47 4987; exact W 7 17 59 4967
  exact W 7 7 317 4721; exact W 7 7 131 4909; exact W 7 11 317 4721; exact W 7 11 131 4909; exact W 7 7 59 4987
  exact W 7 7 409 4639; exact W 7 7 1601 3449; exact W 7 11 409 4639; exact W 7 11 1601 3449; exact W 11 11 409 4639
  exact W 11 11 1601 3449; exact W 7 7 151 4909; exact W 7 19 1601 3449; exact W 7 11 151 4909; exact W 7 7 79 4987
  exact W 7 7 1487 3581; exact W 7 7 431 4639; exact W 7 11 1487 3581; exact W 7 7 107 4967; exact W 11 11 1487 3581
  exact W 7 11 107 4967; exact W 7 17 431 4639; exact W 11 11 107 4967; exact W 7 17 107 4967; exact W 7 19 107 4967
  exact W 7 7 367 4721; exact W 11 19 107 4967; exact W 7 11 367 4721; exact W 7 7 107 4987; exact W 11 11 367 4721
  exact W 7 7 131 4967; exact W 7 19 367 4721; exact W 7 7 2551 2551; exact W 7 17 107 4987; exact W 7 11 2551 2551
  exact W 7 7 541 4567; exact W 11 11 2551 2551; exact W 7 7 1181 3931; exact W 7 19 2551 2551; exact W 7 11 1181 3931
  exact W 7 7 131 4987; exact W 11 11 1181 3931; exact W 7 11 131 4987; exact W 7 7 157 4967; exact W 11 11 131 4987
  exact W 7 11 157 4967; exact W 7 7 409 4721; exact W 11 11 157 4967; exact W 7 11 409 4721; exact W 7 7 787 4349
  exact W 7 7 151 4987; exact W 7 11 787 4349; exact W 7 11 151 4987; exact W 7 7 157 4987; exact W 7 7 1697 3449
  exact W 7 11 157 4987; exact W 7 11 1697 3449; exact W 7 7 431 4721; exact W 11 11 1697 3449; exact W 7 11 431 4721
  exact W 7 19 1697 3449; exact W 7 7 521 4639; exact W 7 17 431 4721; exact W 7 11 521 4639; exact W 11 17 431 4721
  exact W 11 11 521 4639; exact W 7 17 521 4639; exact W 7 19 521 4639; exact W 11 17 521 4639; exact W 11 19 521 4639
  exact W 11 37 157 4987; exact W 7 7 541 4639; exact W 7 7 1601 3581; exact W 7 11 541 4639; exact W 7 7 739 4447

open OMA OMA.S_oeis_a230224 in
theorem OMA.b26 : ∀ n : ℕ, 2601 ≤ n → n ≤ 2700 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 11 11 541 4639; exact W 7 11 739 4447; exact W 7 17 1601 3581; exact W 11 11 739 4447; exact W 7 7 229 4967
  exact W 7 19 739 4447; exact W 7 7 479 4721; exact W 7 7 1951 3251; exact W 7 11 479 4721; exact W 7 11 1951 3251
  exact W 11 11 479 4721; exact W 11 11 1951 3251; exact W 7 17 1951 3251; exact W 7 19 1951 3251; exact W 7 7 229 4987
  exact W 11 19 1951 3251; exact W 7 7 499 4721; exact W 17 17 1951 3251; exact W 7 11 499 4721; exact W 7 7 317 4909
  exact W 11 11 499 4721; exact W 7 11 317 4909; exact W 7 19 499 4721; exact W 7 7 787 4447; exact W 7 17 317 4909
  exact W 7 7 1307 3931; exact W 11 17 317 4909; exact W 7 7 521 4721; exact W 7 17 787 4447; exact W 7 11 521 4721
  exact W 7 7 1031 4217; exact W 11 11 521 4721; exact W 7 11 1031 4217; exact W 7 19 521 4721; exact W 11 11 1031 4217
  exact W 7 17 1031 4217; exact W 7 19 1031 4217; exact W 7 7 541 4721; exact W 11 19 1031 4217; exact W 7 11 541 4721
  exact W 17 17 1031 4217; exact W 11 11 541 4721; exact W 7 17 541 4721; exact W 7 19 541 4721; exact W 7 7 367 4909
  exact W 7 7 1697 3581; exact W 7 11 367 4909; exact W 7 11 1697 3581; exact W 7 7 317 4967; exact W 11 11 1697 3581
  exact W 7 11 317 4967; exact W 7 19 1697 3581; exact W 11 11 317 4967; exact W 7 17 317 4967; exact W 7 19 317 4967
  exact W 11 17 317 4967; exact W 7 7 2551 2749; exact W 7 31 1697 3581; exact W 7 7 7 5297; exact W 7 7 739 4567
  exact W 7 7 11 5297; exact W 7 11 739 4567; exact W 7 7 1381 3931; exact W 7 7 17 5297; exact W 7 7 19 5297
  exact W 7 7 409 4909; exact W 7 11 19 5297; exact W 7 11 409 4909; exact W 11 11 19 5297; exact W 11 11 409 4909
  exact W 7 7 31 5297; exact W 7 19 409 4909; exact W 7 11 31 5297; exact W 7 7 37 5297; exact W 11 11 31 5297
  exact W 7 11 37 5297; exact W 7 7 431 4909; exact W 7 7 1951 3391; exact W 7 7 47 5297; exact W 7 11 1951 3391
  exact W 7 11 47 5297; exact W 11 11 1951 3391; exact W 11 11 47 5297; exact W 7 7 367 4987; exact W 7 7 59 5297
  exact W 7 11 367 4987; exact W 7 11 59 5297; exact W 11 11 367 4987; exact W 11 11 59 5297; exact W 7 17 59 5297
  exact W 7 19 59 5297; exact W 11 17 59 5297; exact W 11 19 59 5297; exact W 17 17 367 4987; exact W 7 7 79 5297
  exact W 7 7 739 4639; exact W 7 7 1031 4349; exact W 7 11 739 4639; exact W 7 11 1031 4349; exact W 11 11 739 4639

open OMA OMA.S_oeis_a230224 in
theorem OMA.b27 : ∀ n : ℕ, 2701 ≤ n → n ≤ 2800 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 7 479 4909; exact W 7 17 1031 4349; exact W 7 11 479 4909; exact W 11 17 1031 4349; exact W 7 7 409 4987
  exact W 7 7 431 4967; exact W 7 7 1951 3449; exact W 7 11 431 4967; exact W 7 7 107 5297; exact W 7 7 7 5399
  exact W 7 7 499 4909; exact W 7 7 11 5399; exact W 7 11 499 4909; exact W 7 11 11 5399; exact W 7 7 17 5399
  exact W 7 7 19 5399; exact W 7 11 17 5399; exact W 7 11 19 5399; exact W 11 11 17 5399; exact W 7 7 787 4639
  exact W 7 7 131 5297; exact W 7 7 31 5399; exact W 7 11 131 5297; exact W 7 11 31 5399; exact W 7 7 37 5399
  exact W 11 11 31 5399; exact W 7 11 37 5399; exact W 7 19 31 5399; exact W 11 11 37 5399; exact W 7 7 47 5399
  exact W 7 7 151 5297; exact W 7 7 541 4909; exact W 7 11 151 5297; exact W 7 7 157 5297; exact W 11 11 151 5297
  exact W 7 7 59 5399; exact W 7 7 739 4721; exact W 7 11 59 5399; exact W 7 11 739 4721; exact W 7 7 479 4987
  exact W 7 7 2551 2917; exact W 7 11 479 4987; exact W 7 11 2551 2917; exact W 11 11 479 4987; exact W 11 11 2551 2917
  exact W 7 7 79 5399; exact W 7 19 2551 2917; exact W 7 11 79 5399; exact W 7 7 7 5477; exact W 7 7 499 4987
  exact W 7 7 11 5477; exact W 7 11 499 4987; exact W 7 11 11 5477; exact W 7 7 17 5477; exact W 7 7 19 5477
  exact W 7 7 2749 2749; exact W 7 11 19 5477; exact W 7 11 2749 2749; exact W 11 11 19 5477; exact W 7 7 107 5399
  exact W 7 7 31 5477; exact W 7 11 107 5399; exact W 7 11 31 5477; exact W 7 7 37 5477; exact W 7 7 2749 2767
  exact W 7 11 37 5477; exact W 7 11 2749 2767; exact W 11 11 37 5477; exact W 7 7 47 5477; exact W 7 7 229 5297
  exact W 7 7 541 4987; exact W 7 7 131 5399; exact W 7 7 1601 3931; exact W 7 7 2767 2767; exact W 7 7 59 5477
  exact W 7 11 2767 2767; exact W 7 11 59 5477; exact W 11 11 2767 2767; exact W 11 11 59 5477; exact W 7 17 59 5477
  exact W 7 19 59 5477; exact W 7 7 151 5399; exact W 11 19 59 5477; exact W 7 11 151 5399; exact W 7 7 79 5477
  exact W 11 11 151 5399; exact W 7 11 79 5477; exact W 7 19 151 5399; exact W 11 11 79 5477; exact W 7 17 79 5477
  exact W 7 19 79 5477; exact W 11 17 79 5477; exact W 11 19 79 5477; exact W 7 31 151 5399; exact W 17 17 79 5477
  exact W 17 19 79 5477; exact W 7 31 79 5477; exact W 31 31 2767 2767; exact W 7 7 107 5477; exact W 7 37 79 5477

open OMA OMA.S_oeis_a230224 in
theorem OMA.b28 : ∀ n : ℕ, 2801 ≤ n → n ≤ 2900 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 11 107 5477; exact W 11 37 79 5477; exact W 11 11 107 5477; exact W 7 17 107 5477; exact W 7 19 107 5477
  exact W 7 7 1031 4567; exact W 11 19 107 5477; exact W 7 11 1031 4567; exact W 17 17 107 5477; exact W 11 11 1031 4567
  exact W 7 7 131 5477; exact W 7 19 1031 4567; exact W 7 11 131 5477; exact W 7 7 317 5297; exact W 11 11 131 5477
  exact W 7 11 317 5297; exact W 7 19 131 5477; exact W 11 11 317 5297; exact W 7 17 317 5297; exact W 7 19 317 5297
  exact W 7 7 151 5477; exact W 11 19 317 5297; exact W 7 11 151 5477; exact W 7 7 157 5477; exact W 11 11 151 5477
  exact W 7 11 157 5477; exact W 7 19 151 5477; exact W 11 11 157 5477; exact W 7 17 157 5477; exact W 7 19 157 5477
  exact W 7 7 739 4909; exact W 11 19 157 5477; exact W 7 11 739 4909; exact W 7 7 7 5647; exact W 7 7 1307 4349
  exact W 7 7 11 5647; exact W 7 11 1307 4349; exact W 7 11 11 5647; exact W 7 7 17 5647; exact W 7 7 19 5647
  exact W 7 11 17 5647; exact W 7 7 1031 4639; exact W 11 11 17 5647; exact W 7 11 1031 4639; exact W 7 17 19 5647
  exact W 7 7 31 5647; exact W 7 17 1031 4639; exact W 7 11 31 5647; exact W 7 7 37 5647; exact W 11 11 31 5647
  exact W 7 11 37 5647; exact W 7 19 31 5647; exact W 11 11 37 5647; exact W 7 7 47 5647; exact W 7 7 787 4909
  exact W 7 11 47 5647; exact W 7 11 787 4909; exact W 11 11 47 5647; exact W 7 7 1487 4217; exact W 7 7 59 5647
  exact W 7 11 1487 4217; exact W 7 11 59 5647; exact W 11 11 1487 4217; exact W 11 11 59 5647; exact W 7 7 317 5399
  exact W 7 19 59 5647; exact W 7 11 317 5399; exact W 11 19 59 5647; exact W 11 11 317 5399; exact W 7 7 79 5647
  exact W 7 7 431 5297; exact W 7 7 1381 4349; exact W 7 11 431 5297; exact W 7 11 1381 4349; exact W 11 11 431 5297
  exact W 11 11 1381 4349; exact W 7 17 1381 4349; exact W 7 19 1381 4349; exact W 11 17 1381 4349; exact W 11 19 1381 4349
  exact W 7 7 1181 4567; exact W 17 17 1381 4349; exact W 7 7 1031 4721; exact W 7 7 107 5647; exact W 7 11 1031 4721
  exact W 7 11 107 5647; exact W 11 11 1031 4721; exact W 11 11 107 5647; exact W 7 17 107 5647; exact W 7 7 367 5399
  exact W 11 17 107 5647; exact W 7 11 367 5399; exact W 17 17 1031 4721; exact W 7 7 787 4987; exact W 7 7 479 5297
  exact W 7 7 131 5647; exact W 7 11 479 5297; exact W 7 11 131 5647; exact W 11 11 479 5297; exact W 11 11 131 5647

open OMA OMA.S_oeis_a230224 in
theorem OMA.b29 : ∀ n : ℕ, 2901 ≤ n → n ≤ 3000 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  intro n h1 h2
  interval_cases n
  exact W 7 17 131 5647; exact W 7 19 131 5647; exact W 11 17 131 5647; exact W 7 7 317 5477; exact W 7 7 499 5297
  exact W 7 7 151 5647; exact W 7 11 499 5297; exact W 7 7 2551 3251; exact W 7 7 157 5647; exact W 7 11 2551 3251
  exact W 7 7 409 5399; exact W 11 11 2551 3251; exact W 7 11 409 5399; exact W 7 17 157 5647; exact W 11 11 409 5399
  exact W 7 7 521 5297; exact W 7 7 1181 4639; exact W 7 11 521 5297; exact W 7 11 1181 4639; exact W 11 11 521 5297
  exact W 7 7 1381 4447; exact W 7 7 431 5399; exact W 7 11 1381 4447; exact W 7 7 7 5827; exact W 7 7 1487 4349
  exact W 7 7 11 5827; exact W 7 11 1487 4349; exact W 7 11 11 5827; exact W 7 7 17 5827; exact W 7 7 19 5827
  exact W 7 11 17 5827; exact W 7 11 19 5827; exact W 11 11 17 5827; exact W 11 11 19 5827; exact W 7 17 19 5827
  exact W 7 7 31 5827; exact W 11 17 19 5827; exact W 7 11 31 5827; exact W 7 7 37 5827; exact W 11 11 31 5827
  exact W 7 7 7 5861; exact W 7 19 31 5827; exact W 7 7 11 5861; exact W 7 7 47 5827; exact W 7 7 229 5647
  exact W 7 7 17 5861; exact W 7 7 19 5861; exact W 7 7 1951 3931; exact W 7 11 19 5861; exact W 7 7 59 5827
  exact W 11 11 19 5861; exact W 7 11 59 5827; exact W 7 7 31 5861; exact W 11 11 59 5827; exact W 7 11 31 5861
  exact W 7 7 37 5861; exact W 11 11 31 5861; exact W 7 7 1181 4721; exact W 7 19 31 5861; exact W 7 7 79 5827
  exact W 7 7 47 5861; exact W 7 11 79 5827; exact W 7 11 47 5861; exact W 7 7 1697 4217; exact W 11 11 47 5861
  exact W 7 11 1697 4217; exact W 7 7 59 5861; exact W 11 11 1697 4217; exact W 7 11 59 5861; exact W 7 19 1697 4217
  exact W 11 11 59 5861; exact W 7 17 59 5861; exact W 7 19 59 5861; exact W 7 7 107 5827; exact W 11 19 59 5861
  exact W 7 11 107 5827; exact W 7 7 79 5861; exact W 7 7 2551 3391; exact W 7 11 79 5861; exact W 7 7 1307 4639
  exact W 7 7 1381 4567; exact W 7 7 1601 4349; exact W 7 11 1381 4567; exact W 7 11 1601 4349; exact W 7 7 479 5477
  exact W 7 7 131 5827; exact W 7 11 479 5477; exact W 7 11 131 5827; exact W 7 7 317 5647; exact W 11 11 131 5827
  exact W 7 7 107 5861; exact W 7 19 131 5827; exact W 7 11 107 5861; exact W 7 17 317 5647; exact W 7 7 499 5477
  exact W 7 7 151 5827; exact W 7 11 499 5477; exact W 7 11 151 5827; exact W 7 7 157 5827; exact W 11 11 151 5827

theorem OMA.solution : OMA.R_oeis_a230224_R1.H1 := by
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
  by_cases g19 : n ≤ 2000
  · exact OMA.b19 n (by omega) g19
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
  exact OMA.b29 n (by omega) h2
