import OMAReductions.R_oeis_a218867_R1

-- Step oeis-a218867.R1.H1: hypothesis H1 of reduction oeis-a218867.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, n ≤ 50150 → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → ∃ p q : ℕ, Counted n p q
-- For each n an explicit pair (p, q) is given and checked by norm_num; excluded n are refuted by decide.

open OMA.S_oeis_a218867 in
theorem OMA.boeisa218867_0 : ∀ n : ℕ, 50001 ≤ n → n ≤ 50100 → n ∉ ({50627, 61127, 66503} : Finset ℕ) →
    ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  · exact ⟨48413, 397, by norm_num [Counted]⟩
  · exact ⟨50231, 229, by norm_num [Counted]⟩
  · exact ⟨48341, 277, by norm_num [Counted]⟩
  · exact ⟨49811, 193, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨46727, 1093, by norm_num [Counted]⟩
  · exact ⟨48491, 379, by norm_num [Counted]⟩
  · exact ⟨50051, 43, by norm_num [Counted]⟩
  · exact ⟨49787, 37, by norm_num [Counted]⟩
  · exact ⟨49943, 67, by norm_num [Counted]⟩
  · exact ⟨49037, 487, by norm_num [Counted]⟩
  · exact ⟨49811, 67, by norm_num [Counted]⟩
  · exact ⟨49121, 223, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨49433, 97, by norm_num [Counted]⟩
  · exact ⟨49787, 229, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨47297, 907, by norm_num [Counted]⟩
  · exact ⟨49943, 19, by norm_num [Counted]⟩
  · exact ⟨50123, 103, by norm_num [Counted]⟩
  · exact ⟨49943, 13, by norm_num [Counted]⟩
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨48677, 673, by norm_num [Counted]⟩
  · exact ⟨49787, 79, by norm_num [Counted]⟩
  · exact ⟨48197, 457, by norm_num [Counted]⟩
  · exact ⟨50123, 97, by norm_num [Counted]⟩
  · exact ⟨43973, 1009, by norm_num [Counted]⟩
  · exact ⟨49121, 907, by norm_num [Counted]⟩
  · exact ⟨49943, 43, by norm_num [Counted]⟩
  · exact ⟨46751, 1093, by norm_num [Counted]⟩
  · exact ⟨44843, 1297, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨49811, 37, by norm_num [Counted]⟩
  · exact ⟨49811, 223, by norm_num [Counted]⟩
  · exact ⟨49481, 277, by norm_num [Counted]⟩
  · exact ⟨49367, 223, by norm_num [Counted]⟩
  · exact ⟨49121, 229, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨48197, 307, by norm_num [Counted]⟩
  · exact ⟨49943, 97, by norm_num [Counted]⟩
  · exact ⟨49787, 127, by norm_num [Counted]⟩
  · exact ⟨49463, 193, by norm_num [Counted]⟩
  · exact ⟨48527, 379, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨49787, 43, by norm_num [Counted]⟩
  · exact ⟨49943, 103, by norm_num [Counted]⟩
  · exact ⟨49433, 307, by norm_num [Counted]⟩
  · exact ⟨49811, 79, by norm_num [Counted]⟩
  · exact ⟨48821, 307, by norm_num [Counted]⟩
  · exact ⟨50363, 313, by norm_num [Counted]⟩
  · exact ⟨49433, 103, by norm_num [Counted]⟩
  · exact ⟨49943, 109, by norm_num [Counted]⟩
  · exact ⟨49667, 193, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨49787, 67, by norm_num [Counted]⟩
  · exact ⟨50123, 67, by norm_num [Counted]⟩
  · exact ⟨49943, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨49433, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 3, by norm_num [Counted]⟩
  · exact ⟨44273, 1447, by norm_num [Counted]⟩
  · exact ⟨50291, 229, by norm_num [Counted]⟩
  · exact ⟨49481, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨48677, 463, by norm_num [Counted]⟩
  · exact ⟨37991, 3019, by norm_num [Counted]⟩
  · exact ⟨50231, 163, by norm_num [Counted]⟩
  · exact ⟨50051, 3, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨48593, 739, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨48821, 313, by norm_num [Counted]⟩
  · exact ⟨50387, 313, by norm_num [Counted]⟩
  · exact ⟨48413, 277, by norm_num [Counted]⟩
  · exact ⟨49463, 613, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨49787, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨50123, 43, by norm_num [Counted]⟩
  · exact ⟨49463, 103, by norm_num [Counted]⟩
  · exact ⟨48593, 1489, by norm_num [Counted]⟩
  · exact ⟨47657, 1213, by norm_num [Counted]⟩
  · exact ⟨49037, 349, by norm_num [Counted]⟩
  · exact ⟨49433, 163, by norm_num [Counted]⟩
  · exact ⟨50123, 37, by norm_num [Counted]⟩
  · exact ⟨49433, 109, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨50591, 499, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨50051, 43, by norm_num [Counted]⟩
  · exact ⟨49481, 307, by norm_num [Counted]⟩
  · exact ⟨49787, 103, by norm_num [Counted]⟩
  · exact ⟨48341, 439, by norm_num [Counted]⟩
  · exact ⟨50291, 193, by norm_num [Counted]⟩
  · exact ⟨49481, 103, by norm_num [Counted]⟩
  · exact ⟨49787, 313, by norm_num [Counted]⟩

open OMA.S_oeis_a218867 in
theorem OMA.boeisa218867_1 : ∀ n : ℕ, 50101 ≤ n → n ≤ 50150 → n ∉ ({50627, 61127, 66503} : Finset ℕ) →
    ∃ p q : ℕ, Counted n p q := by
  intro n h1 h2 hn
  interval_cases n
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 19, by norm_num [Counted]⟩
  · exact ⟨44987, 853, by norm_num [Counted]⟩
  · exact ⟨49943, 163, by norm_num [Counted]⟩
  · exact ⟨49481, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨48593, 379, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨45677, 739, by norm_num [Counted]⟩
  · exact ⟨48623, 1489, by norm_num [Counted]⟩
  · exact ⟨49787, 163, by norm_num [Counted]⟩
  · exact ⟨49787, 109, by norm_num [Counted]⟩
  · exact ⟨49943, 43, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49463, 109, by norm_num [Counted]⟩
  · exact ⟨50051, 67, by norm_num [Counted]⟩
  · exact ⟨49121, 499, by norm_num [Counted]⟩
  · exact ⟨49811, 103, by norm_num [Counted]⟩
  · exact ⟨22133, 6997, by norm_num [Counted]⟩
  · exact ⟨50231, 109, by norm_num [Counted]⟩
  · exact ⟨47741, 397, by norm_num [Counted]⟩
  · exact ⟨49811, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨48197, 643, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨50231, 103, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49433, 349, by norm_num [Counted]⟩
  · exact ⟨50123, 3, by norm_num [Counted]⟩
  · exact ⟨49481, 163, by norm_num [Counted]⟩
  · exact ⟨50231, 97, by norm_num [Counted]⟩
  · exact ⟨49481, 109, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49811, 109, by norm_num [Counted]⟩
  · exact ⟨49367, 193, by norm_num [Counted]⟩
  · exact ⟨50333, 193, by norm_num [Counted]⟩
  · exact ⟨50123, 3, by norm_num [Counted]⟩
  · exact ⟨50123, 19, by norm_num [Counted]⟩
  · exact ⟨47717, 1213, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49037, 277, by norm_num [Counted]⟩
  · exact ⟨50543, 397, by norm_num [Counted]⟩
  · exact ⟨40853, 1549, by norm_num [Counted]⟩
  · exact ⟨50051, 97, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨49481, 223, by norm_num [Counted]⟩

theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n h1 h2 hn
  by_cases g0 : n ≤ 50100
  · exact OMA.boeisa218867_0 n (by omega) g0 hn
  exact OMA.boeisa218867_1 n (by omega) h1 hn
