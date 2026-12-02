import OMAReductions.R_oeis_a218754_R1

-- Step oeis-a218754.R1.H1: hypothesis H1 of reduction oeis-a218754.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 1188 ≤ n → n ≤ 3000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime
-- For each n an explicit pair (p, q) is given and `OMA.W` checks it by norm_num. Blocks of 100.

open OMA.S_oeis_a218754 in
/-- A witness pair, checked by norm_num. -/
theorem OMA.W {n : ℕ} (p q : ℕ)
    (h : p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
      by norm_num [OMA.S_oeis_a218754.c, Nat.even_iff]) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := ⟨p, q, h⟩

open OMA OMA.S_oeis_a218754 in
theorem OMA.b0 : ∀ n : ℕ, 1188 ≤ n → n ≤ 1200 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1181 7; exact W 887 151; exact W 1129 61; exact W 1153 19; exact W 1163 29; exact W 919 137
  exact W 1153 41; exact W 1181 7; exact W 1129 67; exact W 1163 17; exact W 1061 137; exact W 661 269
  exact W 1187 13

open OMA OMA.S_oeis_a218754 in
theorem OMA.b1 : ∀ n : ℕ, 1201 ≤ n → n ≤ 1300 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 839 181; exact W 853 349; exact W 1009 97; exact W 1193 11; exact W 1201 2; exact W 1187 19
  exact W 1061 73; exact W 1171 37; exact W 1031 89; exact W 1187 23; exact W 709 251; exact W 1123 89
  exact W 1187 13; exact W 1201 13; exact W 1193 11; exact W 947 269; exact W 1051 83; exact W 1213 5
  exact W 821 199; exact W 1153 67; exact W 1163 29; exact W 1217 5; exact W 1213 5; exact W 1171 53
  exact W 1187 19; exact W 1117 109; exact W 1217 5; exact W 1223 5; exact W 1171 29; exact W 1193 37
  exact W 353 439; exact W 1213 19; exact W 1229 2; exact W 1231 3; exact W 1201 17; exact W 1217 19
  exact W 1231 3; exact W 907 331; exact W 1217 11; exact W 1217 23; exact W 1063 89; exact W 1229 13
  exact W 1049 97; exact W 1231 13; exact W 1171 37; exact W 1217 29; exact W 1153 47; exact W 1201 47
  exact W 1091 79; exact W 1237 13; exact W 1213 19; exact W 1229 23; exact W 1249 2; exact W 1223 31
  exact W 1229 13; exact W 1117 139; exact W 1231 13; exact W 1151 107; exact W 757 251; exact W 1231 29
  exact W 719 271; exact W 1039 223; exact W 1259 2; exact W 1193 71; exact W 1123 71; exact W 1249 17
  exact W 1193 37; exact W 1237 31; exact W 1231 19; exact W 1259 11; exact W 1129 71; exact W 1229 43
  exact W 887 193; exact W 1063 211; exact W 1229 23; exact W 1097 179; exact W 1171 53; exact W 1231 47
  exact W 977 151; exact W 1277 3; exact W 1259 11; exact W 1279 3; exact W 1277 3; exact W 1279 5
  exact W 1279 3; exact W 1009 277; exact W 1283 2; exact W 1217 71; exact W 1279 5; exact W 1283 7
  exact W 1229 31; exact W 1289 3; exact W 1289 2; exact W 1289 5; exact W 1289 3; exact W 1291 5
  exact W 1283 7; exact W 1291 7; exact W 1289 5; exact W 1297 3

open OMA OMA.S_oeis_a218754 in
theorem OMA.b2 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1400 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1291 5; exact W 1289 13; exact W 1297 3; exact W 1231 73; exact W 1291 7; exact W 1301 5
  exact W 1213 47; exact W 1303 5; exact W 1091 109; exact W 1303 7; exact W 1301 5; exact W 1163 149
  exact W 1303 5; exact W 1213 101; exact W 1289 13; exact W 1297 19; exact W 1303 7; exact W 1277 41
  exact W 1117 101; exact W 1249 71; exact W 1163 79; exact W 1213 109; exact W 1297 13; exact W 1321 3
  exact W 1291 17; exact W 1321 5; exact W 1321 3; exact W 1171 157; exact W 971 179; exact W 1319 11
  exact W 1321 5; exact W 1319 13; exact W 1319 7; exact W 1171 163; exact W 1297 19; exact W 1187 149
  exact W 1063 137; exact W 1327 11; exact W 1217 61; exact W 1327 13; exact W 1319 11; exact W 1229 113
  exact W 1129 107; exact W 1301 43; exact W 1319 13; exact W 1327 19; exact W 1033 157; exact W 1151 197
  exact W 1327 11; exact W 1277 73; exact W 1193 79; exact W 1039 313; exact W 1327 13; exact W 1301 53
  exact W 1297 29; exact W 1319 37; exact W 1151 103; exact W 1297 61; exact W 1321 19; exact W 1301 59
  exact W 883 239; exact W 1303 59; exact W 1229 67; exact W 1093 271; exact W 1327 19; exact W 1307 59
  exact W 1201 83; exact W 1361 7; exact W 1091 139; exact W 1129 241; exact W 1289 41; exact W 1367 5
  exact W 787 293; exact W 1223 151; exact W 1361 7; exact W 1249 127; exact W 1373 2; exact W 1307 71
  exact W 1297 41; exact W 1361 19; exact W 719 331; exact W 1279 103; exact W 1297 43; exact W 1193 191
  exact W 1381 2; exact W 1381 5; exact W 1301 43; exact W 1327 61; exact W 967 211; exact W 1289 101
  exact W 1381 5; exact W 1373 19; exact W 1319 37; exact W 1291 103; exact W 1237 79; exact W 1289 107
  exact W 1291 53; exact W 1367 31; exact W 1361 19; exact W 1291 109

open OMA OMA.S_oeis_a218754 in
theorem OMA.b3 : ∀ n : ℕ, 1401 ≤ n → n ≤ 1500 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 919 241; exact W 1399 3; exact W 937 233; exact W 1373 31; exact W 1399 3; exact W 1399 7
  exact W 1301 53; exact W 1361 47; exact W 631 389; exact W 1367 43; exact W 1373 19; exact W 739 673
  exact W 1399 7; exact W 1409 5; exact W 1321 47; exact W 1409 7; exact W 1031 193; exact W 1321 97
  exact W 1409 5; exact W 1319 101; exact W 1303 59; exact W 1259 163; exact W 1409 7; exact W 1213 211
  exact W 1307 59; exact W 1319 107; exact W 1033 197; exact W 1423 5; exact W 1367 31; exact W 1423 7
  exact W 1229 101; exact W 773 659; exact W 1423 5; exact W 1381 53; exact W 1373 31; exact W 1297 139
  exact W 1433 2; exact W 1367 71; exact W 601 419; exact W 1399 41; exact W 1319 61; exact W 1439 3
  exact W 1249 97; exact W 1433 11; exact W 1439 3; exact W 1427 19; exact W 1193 127; exact W 1291 157
  exact W 1327 61; exact W 1319 131; exact W 1249 101; exact W 1447 5; exact W 1367 43; exact W 1381 73
  exact W 1433 11; exact W 1439 17; exact W 1447 5; exact W 1453 5; exact W 1181 139; exact W 1447 13
  exact W 1399 31; exact W 1229 233; exact W 1453 5; exact W 1301 163; exact W 1451 7; exact W 1429 37
  exact W 1193 137; exact W 1427 41; exact W 1447 11; exact W 1459 11; exact W 1013 229; exact W 1453 19
  exact W 1447 13; exact W 1433 41; exact W 1213 131; exact W 1447 29; exact W 1223 127; exact W 1321 157
  exact W 1117 181; exact W 1439 41; exact W 1459 11; exact W 1289 193; exact W 1289 97; exact W 1471 13
  exact W 1427 29; exact W 1019 467; exact W 1381 53; exact W 1451 37; exact W 491 499; exact W 1447 43
  exact W 1453 19; exact W 1489 3; exact W 1399 47; exact W 1483 11; exact W 1489 3; exact W 1489 7
  exact W 1493 2; exact W 1481 17; exact W 1381 59; exact W 1493 7

open OMA OMA.S_oeis_a218754 in
theorem OMA.b4 : ∀ n : ℕ, 1501 ≤ n → n ≤ 1600 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1019 241; exact W 1499 3; exact W 1499 2; exact W 1481 23; exact W 1499 3; exact W 1439 67
  exact W 1493 7; exact W 1447 61; exact W 1427 41; exact W 1493 17; exact W 1429 41; exact W 1489 23
  exact W 1487 13; exact W 1511 3; exact W 1481 17; exact W 1487 29; exact W 1511 3; exact W 1451 67
  exact W 1481 19; exact W 1483 37; exact W 1483 19; exact W 1439 83; exact W 1429 47; exact W 1493 31
  exact W 1451 37; exact W 919 607; exact W 1493 17; exact W 1523 5; exact W 1447 41; exact W 1483 47
  exact W 1229 151; exact W 1459 73; exact W 1523 5; exact W 1531 3; exact W 1489 23; exact W 1489 47
  exact W 1531 3; exact W 1531 7; exact W 1381 79; exact W 1523 17; exact W 1399 71; exact W 1439 103
  exact W 1229 157; exact W 1321 223; exact W 1531 7; exact W 1307 239; exact W 1543 2; exact W 1381 167
  exact W 887 331; exact W 1531 19; exact W 1249 151; exact W 1289 263; exact W 619 467; exact W 1549 5
  exact W 1493 31; exact W 1399 157; exact W 1523 17; exact W 1511 47; exact W 1549 5; exact W 1553 7
  exact W 1163 199; exact W 1543 19; exact W 1559 2; exact W 1451 113; exact W 1423 71; exact W 1559 7
  exact W 1553 7; exact W 1471 97; exact W 1531 19; exact W 1559 11; exact W 1453 59; exact W 1567 5
  exact W 1559 7; exact W 1531 43; exact W 1571 2; exact W 1559 17; exact W 1567 5; exact W 1471 107
  exact W 761 409; exact W 1567 13; exact W 1559 11; exact W 1553 29; exact W 1579 2; exact W 1553 31
  exact W 1451 67; exact W 1279 307; exact W 1373 107; exact W 1487 101; exact W 1327 131; exact W 1583 7
  exact W 1049 271; exact W 1579 13; exact W 1567 13; exact W 1583 11; exact W 1453 71; exact W 1579 17
  exact W 1583 7; exact W 1471 127; exact W 1381 109; exact W 1583 17

open OMA OMA.S_oeis_a218754 in
theorem OMA.b5 : ∀ n : ℕ, 1601 ≤ n → n ≤ 1700 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1303 149; exact W 1583 19; exact W 1277 163; exact W 1453 151; exact W 1601 2; exact W 1439 167
  exact W 1213 197; exact W 1601 7; exact W 1451 79; exact W 1531 79; exact W 1553 29; exact W 1609 3
  exact W 1579 17; exact W 1609 5; exact W 1609 3; exact W 1597 19; exact W 1607 5; exact W 1601 17
  exact W 1609 5; exact W 1613 7; exact W 1583 19; exact W 1429 193; exact W 1619 2; exact W 1621 3
  exact W 1123 251; exact W 1619 7; exact W 1621 3; exact W 1621 7; exact W 1511 59; exact W 1627 3
  exact W 1549 41; exact W 1619 13; exact W 1627 3; exact W 1303 331; exact W 1621 7; exact W 1619 17
  exact W 1303 167; exact W 1571 67; exact W 1361 139; exact W 1637 3; exact W 1583 29; exact W 1637 5
  exact W 1637 3; exact W 1601 43; exact W 1619 13; exact W 1489 157; exact W 1637 5; exact W 1511 137
  exact W 1471 89; exact W 1609 41; exact W 1493 79; exact W 1549 103; exact W 1619 17; exact W 1571 83
  exact W 1609 23; exact W 1637 19; exact W 1451 103; exact W 1381 277; exact W 1381 139; exact W 1619 41
  exact W 1459 101; exact W 1619 43; exact W 1109 277; exact W 1483 181; exact W 1471 97; exact W 1427 239
  exact W 1663 2; exact W 1657 11; exact W 1367 151; exact W 1663 7; exact W 1609 31; exact W 1619 53
  exact W 1279 197; exact W 1621 53; exact W 1637 19; exact W 1657 19; exact W 1663 7; exact W 1637 41
  exact W 1657 11; exact W 1669 11; exact W 1283 199; exact W 1663 19; exact W 1229 227; exact W 1571 113
  exact W 1579 53; exact W 1669 17; exact W 1601 43; exact W 1117 571; exact W 1571 59; exact W 1559 131
  exact W 1669 11; exact W 1663 29; exact W 1667 13; exact W 1663 31; exact W 1657 19; exact W 1307 389
  exact W 1693 2; exact W 1667 31; exact W 1301 199; exact W 1697 3

open OMA OMA.S_oeis_a218754 in
theorem OMA.b6 : ∀ n : ℕ, 1701 ≤ n → n ≤ 1800 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1663 19; exact W 1699 3; exact W 1699 2; exact W 1523 181; exact W 1699 3; exact W 1627 79
  exact W 1433 137; exact W 1667 41; exact W 1567 71; exact W 1693 17; exact W 1289 211; exact W 1709 3
  exact W 1607 53; exact W 1709 5; exact W 1709 3; exact W 1699 17; exact W 1523 97; exact W 1447 271
  exact W 1709 5; exact W 1607 113; exact W 1663 29; exact W 1699 23; exact W 797 463; exact W 1303 421
  exact W 1721 2; exact W 1667 59; exact W 1693 17; exact W 1721 7; exact W 1667 31; exact W 1723 7
  exact W 1453 139; exact W 1709 23; exact W 1699 17; exact W 1723 11; exact W 1721 7; exact W 1699 37
  exact W 1733 2; exact W 1733 5; exact W 601 569; exact W 1693 47; exact W 1319 211; exact W 1669 73
  exact W 1733 5; exact W 1721 23; exact W 1741 2; exact W 1667 79; exact W 1601 73; exact W 1621 127
  exact W 1667 41; exact W 1733 17; exact W 1609 71; exact W 1733 19; exact W 1667 43; exact W 1693 61
  exact W 1709 23; exact W 1499 257; exact W 1531 113; exact W 1747 11; exact W 1097 331; exact W 1747 13
  exact W 1499 131; exact W 1759 3; exact W 1429 167; exact W 1753 11; exact W 1759 3; exact W 1699 67
  exact W 1733 17; exact W 1721 47; exact W 1747 11; exact W 1759 11; exact W 1733 19; exact W 1699 73
  exact W 1747 13; exact W 1601 173; exact W 1753 11; exact W 1759 17; exact W 1571 103; exact W 1627 151
  exact W 1741 19; exact W 1709 71; exact W 1759 11; exact W 1777 5; exact W 557 613; exact W 1741 43
  exact W 1667 59; exact W 1607 179; exact W 1777 5; exact W 1783 5; exact W 1367 211; exact W 1783 7
  exact W 1669 61; exact W 1709 83; exact W 1783 5; exact W 1783 11; exact W 1721 37; exact W 1777 19
  exact W 1783 7; exact W 1697 101; exact W 937 431; exact W 1789 11

open OMA OMA.S_oeis_a218754 in
theorem OMA.b7 : ∀ n : ℕ, 1801 ≤ n → n ≤ 1900 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1523 139; exact W 1789 13; exact W 1777 13; exact W 1613 191; exact W 1783 11; exact W 1789 17
  exact W 941 433; exact W 1747 61; exact W 1451 179; exact W 1787 23; exact W 1789 11; exact W 1789 23
  exact W 1619 97; exact W 1801 13; exact W 1789 13; exact W 1811 5; exact W 1543 137; exact W 1777 41
  exact W 1361 229; exact W 1741 79; exact W 1811 5; exact W 1439 383; exact W 1789 17; exact W 1811 13
  exact W 1667 79; exact W 1789 37; exact W 1823 2; exact W 1811 17; exact W 1747 41; exact W 1823 7
  exact W 593 619; exact W 1723 109; exact W 1787 23; exact W 1733 101; exact W 1789 23; exact W 1777 59
  exact W 1823 7; exact W 1831 7; exact W 1637 101; exact W 1709 131; exact W 1723 59; exact W 1609 233
  exact W 1637 103; exact W 1663 181; exact W 1831 7; exact W 1787 59; exact W 1453 197; exact W 1831 17
  exact W 1427 211; exact W 1747 103; exact W 1709 71; exact W 1409 443; exact W 1747 53; exact W 1831 23
  exact W 1301 277; exact W 1657 199; exact W 1723 67; exact W 1721 137; exact W 1801 29; exact W 1847 13
  exact W 1583 139; exact W 1699 163; exact W 1789 37; exact W 1583 281; exact W 1831 17; exact W 1861 5
  exact W 1301 283; exact W 1657 211; exact W 1747 61; exact W 1721 149; exact W 1861 5; exact W 1789 83
  exact W 1847 13; exact W 1663 211; exact W 1741 67; exact W 1847 29; exact W 1831 23; exact W 1873 5
  exact W 1721 79; exact W 1867 13; exact W 1723 79; exact W 1499 383; exact W 1879 2; exact W 1733 151
  exact W 1823 31; exact W 1759 127; exact W 1361 263; exact W 1571 317; exact W 1867 11; exact W 1871 19
  exact W 1733 79; exact W 1889 3; exact W 1867 13; exact W 1871 23; exact W 1889 3; exact W 1889 7
  exact W 1811 43; exact W 1867 31; exact W 1861 19; exact W 1889 11

open OMA OMA.S_oeis_a218754 in
theorem OMA.b8 : ∀ n : ℕ, 1901 ≤ n → n ≤ 2000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1699 101; exact W 1669 233; exact W 1889 7; exact W 1873 31; exact W 1901 2; exact W 1901 5
  exact W 1801 53; exact W 1871 37; exact W 1871 19; exact W 1907 3; exact W 1901 5; exact W 1907 5
  exact W 1907 3; exact W 1873 41; exact W 1721 97; exact W 1879 37; exact W 1907 5; exact W 1907 11
  exact W 1777 71; exact W 1901 19; exact W 1499 211; exact W 1723 199; exact W 1877 23; exact W 1913 11
  exact W 1783 71; exact W 1747 179; exact W 1721 103; exact W 1777 151; exact W 1907 11; exact W 1823 107
  exact W 1789 71; exact W 1913 19; exact W 1787 73; exact W 1753 181; exact W 1913 11; exact W 1877 59
  exact W 1663 137; exact W 1931 7; exact W 1901 19; exact W 1933 7; exact W 1723 109; exact W 1889 53
  exact W 1777 83; exact W 1871 73; exact W 1931 7; exact W 1879 67; exact W 1933 7; exact W 1901 47
  exact W 1867 41; exact W 1933 17; exact W 1913 19; exact W 1669 283; exact W 1949 2; exact W 1901 53
  exact W 1873 41; exact W 1951 5; exact W 1823 67; exact W 1951 7; exact W 1201 379; exact W 1901 59
  exact W 1951 5; exact W 1933 29; exact W 1949 7; exact W 1801 163; exact W 1951 7; exact W 1787 179
  exact W 1933 17; exact W 1907 61; exact W 1907 31; exact W 1861 109; exact W 1709 131; exact W 1613 359
  exact W 1759 107; exact W 1913 61; exact W 1553 211; exact W 1627 349; exact W 1831 73; exact W 1973 5
  exact W 1801 89; exact W 1951 29; exact W 1559 211; exact W 1979 3; exact W 1979 2; exact W 1973 11
  exact W 1979 3; exact W 1787 199; exact W 1913 37; exact W 1861 127; exact W 1811 89; exact W 1979 11
  exact W 1933 29; exact W 1987 5; exact W 1847 73; exact W 1831 163; exact W 1973 11; exact W 1979 17
  exact W 1987 5; exact W 1951 47; exact W 1721 139; exact W 1993 7

open OMA OMA.S_oeis_a218754 in
theorem OMA.b9 : ∀ n : ℕ, 2001 ≤ n → n ≤ 2100 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 1979 11; exact W 1999 3; exact W 1999 2; exact W 1993 11; exact W 1999 3; exact W 1777 229
  exact W 1997 5; exact W 1997 11; exact W 1951 29; exact W 1999 11; exact W 1949 31; exact W 1993 19
  exact W 1979 17; exact W 1931 83; exact W 1993 11; exact W 1907 109; exact W 1871 73; exact W 1951 67
  exact W 1997 11; exact W 1979 41; exact W 1999 11; exact W 2017 5; exact W 1877 73; exact W 1951 73
  exact W 1699 163; exact W 1709 317; exact W 2017 5; exact W 2017 11; exact W 1907 61; exact W 1873 157
  exact W 1993 19; exact W 2027 5; exact W 1699 167; exact W 1993 41; exact W 1913 61; exact W 1627 409
  exact W 2027 5; exact W 1997 41; exact W 2017 11; exact W 2027 13; exact W 1823 109; exact W 2039 3
  exact W 1657 193; exact W 1871 173; exact W 2039 3; exact W 2029 17; exact W 1721 163; exact W 2017 31
  exact W 1747 151; exact W 1997 53; exact W 1873 89; exact W 2029 23; exact W 2027 13; exact W 1951 103
  exact W 1861 97; exact W 1997 59; exact W 1951 53; exact W 2011 47; exact W 1997 31; exact W 2017 43
  exact W 2003 29; exact W 1979 83; exact W 2029 17; exact W 1951 113; exact W 2027 19; exact W 2029 37
  exact W 1753 157; exact W 1877 191; exact W 1567 251; exact W 2039 31; exact W 1949 61; exact W 2069 3
  exact W 1847 113; exact W 2003 71; exact W 2069 3; exact W 2069 7; exact W 1823 127; exact W 1951 127
  exact W 2017 31; exact W 2063 17; exact W 1879 101; exact W 2039 43; exact W 2069 7; exact W 2081 3
  exact W 1951 67; exact W 2027 59; exact W 2081 3; exact W 2083 5; exact W 1667 211; exact W 2087 3
  exact W 2053 19; exact W 2089 3; exact W 2087 3; exact W 1823 271; exact W 2089 3; exact W 2089 7
  exact W 2063 17; exact W 2087 11; exact W 1237 431; exact W 2089 11

open OMA OMA.S_oeis_a218754 in
theorem OMA.b10 : ∀ n : ℕ, 2101 ≤ n → n ≤ 2200 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2039 31; exact W 2089 13; exact W 2089 7; exact W 2099 5; exact W 2011 47; exact W 2017 89
  exact W 1901 103; exact W 1621 487; exact W 2099 5; exact W 2099 11; exact W 2089 11; exact W 2069 43
  exact W 2087 13; exact W 2111 3; exact W 2089 13; exact W 1949 167; exact W 2111 3; exact W 1877 241
  exact W 2081 19; exact W 2113 7; exact W 2099 11; exact W 2039 83; exact W 1777 173; exact W 2113 11
  exact W 2039 43; exact W 2089 37; exact W 2113 7; exact W 2111 17; exact W 1747 191; exact W 2099 31
  exact W 1913 109; exact W 1993 139; exact W 1987 73; exact W 2129 5; exact W 2131 2; exact W 2099 37
  exact W 2003 67; exact W 1987 151; exact W 2129 5; exact W 2069 71; exact W 1579 281; exact W 2039 103
  exact W 1949 97; exact W 2131 13; exact W 2141 2; exact W 2129 17; exact W 2143 2; exact W 2141 7
  exact W 1667 241; exact W 2137 13; exact W 2069 41; exact W 2099 53; exact W 1987 83; exact W 2143 11
  exact W 2141 7; exact W 1789 367; exact W 2131 13; exact W 2111 47; exact W 2137 11; exact W 2141 19
  exact W 2099 31; exact W 2143 19; exact W 2137 13; exact W 2153 11; exact W 2143 11; exact W 2161 5
  exact W 1973 97; exact W 1861 307; exact W 2027 71; exact W 2063 107; exact W 2161 5; exact W 2113 59
  exact W 2099 37; exact W 2011 163; exact W 2153 11; exact W 2087 89; exact W 2083 47; exact W 2081 97
  exact W 2141 19; exact W 1873 307; exact W 2143 19; exact W 2179 3; exact W 2017 83; exact W 2179 5
  exact W 2179 3; exact W 1579 607; exact W 2141 23; exact W 2087 101; exact W 2179 5; exact W 2179 11
  exact W 2129 31; exact W 2089 103; exact W 2099 47; exact W 2153 41; exact W 2017 89; exact W 2089 107
  exact W 2003 97; exact W 2161 37; exact W 1741 229; exact W 2129 71

open OMA OMA.S_oeis_a218754 in
theorem OMA.b11 : ∀ n : ℕ, 2201 ≤ n → n ≤ 2300 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2179 11; exact W 2143 59; exact W 2129 37; exact W 2143 61; exact W 2111 47; exact W 2027 179
  exact W 2113 47; exact W 2081 127; exact W 1787 211; exact W 2179 31; exact W 2069 71; exact W 2207 5
  exact W 1867 173; exact W 2143 71; exact W 1997 109; exact W 1867 349; exact W 2213 2; exact W 2213 5
  exact W 1861 179; exact W 2207 13; exact W 2099 61; exact W 2203 19; exact W 2213 5; exact W 2213 11
  exact W 2143 41; exact W 2137 89; exact W 1901 163; exact W 2221 7; exact W 1951 139; exact W 1949 281
  exact W 2113 59; exact W 2213 19; exact W 2207 13; exact W 1861 373; exact W 2221 7; exact W 2207 29
  exact W 2143 47; exact W 2221 17; exact W 2081 79; exact W 2237 3; exact W 2203 19; exact W 2237 5
  exact W 2237 3; exact W 2221 23; exact W 2039 103; exact W 1747 499; exact W 2243 2; exact W 1997 251
  exact W 1951 149; exact W 2239 11; exact W 2213 19; exact W 2239 13; exact W 1787 233; exact W 2063 191
  exact W 2221 17; exact W 2251 5; exact W 2063 97; exact W 2251 7; exact W 2221 19; exact W 2111 149
  exact W 2251 5; exact W 2243 19; exact W 1949 157; exact W 2221 43; exact W 2251 7; exact W 2237 29
  exact W 2221 23; exact W 2251 17; exact W 2111 79; exact W 2267 3; exact W 2213 29; exact W 2269 3
  exact W 2267 3; exact W 2213 61; exact W 2269 3; exact W 2179 97; exact W 2273 2; exact W 2267 11
  exact W 2221 29; exact W 2251 29; exact W 2243 19; exact W 2203 79; exact W 1949 167; exact W 1973 311
  exact W 2251 17; exact W 2017 269; exact W 2141 73; exact W 2137 151; exact W 2267 11; exact W 2287 3
  exact W 1933 179; exact W 2273 19; exact W 2287 3; exact W 2221 73; exact W 2237 29; exact W 2267 29
  exact W 1531 383; exact W 2287 11; exact W 2237 31; exact W 2297 3

open OMA OMA.S_oeis_a218754 in
theorem OMA.b12 : ∀ n : ℕ, 2301 ≤ n → n ≤ 2400 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2239 31; exact W 2273 29; exact W 2297 3; exact W 2281 23; exact W 1439 433; exact W 2029 277
  exact W 2293 7; exact W 2297 11; exact W 2287 11; exact W 2269 41; exact W 2273 19; exact W 2309 3
  exact W 1979 167; exact W 2273 41; exact W 2309 3; exact W 2087 229; exact W 2111 103; exact W 1987 331
  exact W 2297 11; exact W 2297 23; exact W 2239 41; exact W 2293 29; exact W 2237 43; exact W 2293 31
  exact W 2267 29; exact W 2309 17; exact W 2281 23; exact W 2287 41; exact W 2207 61; exact W 2311 19
  exact W 2273 29; exact W 2273 59; exact W 1999 167; exact W 2203 131; exact W 2213 61; exact W 2137 199
  exact W 2243 47; exact W 2297 41; exact W 2137 101; exact W 2311 29; exact W 1103 619; exact W 1993 349
  exact W 2309 17; exact W 2341 3; exact W 2203 71; exact W 2341 5; exact W 2341 3; exact W 2311 37
  exact W 2311 19; exact W 2347 3; exact W 2341 5; exact W 2213 139; exact W 2347 3; exact W 2351 3
  exact W 2351 2; exact W 2309 47; exact W 2351 3; exact W 2341 17; exact W 2141 109; exact W 2341 19
  exact W 2239 61; exact W 2339 23; exact W 1657 353; exact W 2311 53; exact W 2243 61; exact W 2287 79
  exact W 2221 73; exact W 2297 71; exact W 2311 29; exact W 2333 37; exact W 2153 109; exact W 2269 103
  exact W 2287 43; exact W 2111 263; exact W 2371 2; exact W 2357 19; exact W 2243 67; exact W 2311 67
  exact W 2341 19; exact W 2333 47; exact W 2239 71; exact W 2377 5; exact W 2309 37; exact W 2381 3
  exact W 2339 23; exact W 2237 149; exact W 2381 3; exact W 2381 7; exact W 1571 409; exact W 2383 7
  exact W 2273 59; exact W 2333 59; exact W 2389 2; exact W 2383 11; exact W 2381 7; exact W 2389 7
  exact W 2383 7; exact W 2351 47; exact W 2377 11; exact W 2371 29

open OMA OMA.S_oeis_a218754 in
theorem OMA.b13 : ∀ n : ℕ, 2401 ≤ n → n ≤ 2500 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2099 151; exact W 2389 13; exact W 2389 7; exact W 2399 5; exact W 2383 11; exact W 2399 7
  exact W 2333 37; exact W 2377 31; exact W 2399 5; exact W 2393 17; exact W 1693 359; exact W 2393 19
  exact W 2399 7; exact W 2411 3; exact W 2389 13; exact W 2099 317; exact W 2411 3; exact W 2411 7
  exact W 2141 139; exact W 2417 3; exact W 1723 349; exact W 2393 29; exact W 2417 3; exact W 2371 53
  exact W 2411 7; exact W 2287 139; exact W 2393 17; exact W 2423 5; exact W 2371 29; exact W 2417 13
  exact W 2393 19; exact W 2269 163; exact W 2423 5; exact W 2153 281; exact W 2341 47; exact W 2287 149
  exact W 2351 43; exact W 2341 97; exact W 2381 29; exact W 2399 41; exact W 2383 29; exact W 2423 19
  exact W 2417 13; exact W 2383 61; exact W 2441 2; exact W 2297 149; exact W 2341 53; exact W 2441 7
  exact W 2411 19; exact W 2447 3; exact W 2393 29; exact W 2393 59; exact W 2447 3; exact W 2411 43
  exact W 2441 7; exact W 1999 457; exact W 2311 73; exact W 1871 587; exact W 2437 11; exact W 2447 13
  exact W 2423 19; exact W 2383 79; exact W 2459 2; exact W 2423 41; exact W 2203 131; exact W 2357 109
  exact W 2333 67; exact W 2437 31; exact W 2207 131; exact W 2459 11; exact W 2389 41; exact W 2399 73
  exact W 2447 13; exact W 2311 163; exact W 2381 47; exact W 2447 29; exact W 2371 53; exact W 2467 11
  exact W 1997 241; exact W 2377 103; exact W 2459 11; exact W 2477 5; exact W 1789 347; exact W 2473 11
  exact W 2399 43; exact W 2467 19; exact W 2477 5; exact W 2141 347; exact W 2467 11; exact W 2423 67
  exact W 2273 109; exact W 2383 109; exact W 2287 103; exact W 2213 281; exact W 2473 11; exact W 2459 37
  exact W 2411 43; exact W 2221 277; exact W 2437 31; exact W 2447 53

open OMA OMA.S_oeis_a218754 in
theorem OMA.b14 : ∀ n : ℕ, 2501 ≤ n → n ≤ 2600 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2383 59; exact W 2129 373; exact W 2417 43; exact W 2083 421; exact W 2467 19; exact W 2399 107
  exact W 2503 2; exact W 2447 61; exact W 2447 31; exact W 2473 37; exact W 2393 59; exact W 2459 53
  exact W 2347 83; exact W 2473 41; exact W 2393 61; exact W 2437 79; exact W 2131 193; exact W 2267 251
  exact W 2437 41; exact W 2503 17; exact W 2039 241; exact W 2239 283; exact W 2069 227; exact W 2521 3
  exact W 2521 2; exact W 2521 5; exact W 2521 3; exact W 2287 241; exact W 1987 271; exact W 2423 107
  exact W 2521 5; exact W 2503 29; exact W 2459 37; exact W 2521 13; exact W 2341 97; exact W 2357 179
  exact W 2503 17; exact W 2467 71; exact W 2417 61; exact W 2389 151; exact W 2423 59; exact W 2539 3
  exact W 2539 2; exact W 2503 41; exact W 2539 3; exact W 2389 157; exact W 2521 13; exact W 2477 71
  exact W 1627 461; exact W 2441 109; exact W 2393 79; exact W 2539 13; exact W 2549 2; exact W 2273 281
  exact W 2551 2; exact W 2389 167; exact W 2423 67; exact W 2011 547; exact W 2281 139; exact W 2531 29
  exact W 2503 29; exact W 2549 13; exact W 2417 73; exact W 2383 181; exact W 2539 13; exact W 2417 149
  exact W 2293 137; exact W 2441 127; exact W 2447 61; exact W 2557 13; exact W 2089 241; exact W 2153 419
  exact W 2347 113; exact W 2543 31; exact W 2549 13; exact W 2539 37; exact W 2131 223; exact W 2477 101
  exact W 2281 149; exact W 2539 41; exact W 2543 19; exact W 2579 3; exact W 2579 2; exact W 2543 41
  exact W 2579 3; exact W 2579 7; exact W 1433 577; exact W 2557 31; exact W 2531 29; exact W 2531 59
  exact W 2389 101; exact W 2579 13; exact W 2579 7; exact W 2551 43; exact W 2437 79; exact W 2459 137
  exact W 2203 197; exact W 2591 7; exact W 2297 151; exact W 2503 97

open OMA OMA.S_oeis_a218754 in
theorem OMA.b15 : ∀ n : ℕ, 2601 ≤ n → n ≤ 2700 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2539 31; exact W 2333 269; exact W 2437 83; exact W 2521 83; exact W 2591 7; exact W 2377 229
  exact W 2441 83; exact W 2441 167; exact W 2467 71; exact W 2593 17; exact W 2309 151; exact W 2503 109
  exact W 2539 37; exact W 2543 71; exact W 2473 71; exact W 2557 59; exact W 2531 43; exact W 2287 331
  exact W 2557 31; exact W 2617 3; exact W 2539 41; exact W 2609 13; exact W 2617 3; exact W 2621 3
  exact W 2621 2; exact W 2579 47; exact W 2621 3; exact W 2531 97; exact W 2591 19; exact W 2557 73
  exact W 2473 79; exact W 2579 53; exact W 2539 47; exact W 2621 13; exact W 2609 13; exact W 2557 79
  exact W 2551 43; exact W 2447 191; exact W 2341 149; exact W 2593 47; exact W 2423 109; exact W 1789 853
  exact W 2477 83; exact W 2621 23; exact W 2539 53; exact W 2579 67; exact W 2621 13; exact W 2437 211
  exact W 2531 59; exact W 2609 41; exact W 2593 29; exact W 2647 5; exact W 2099 277; exact W 2131 523
  exact W 2593 31; exact W 2459 197; exact W 2647 5; exact W 2417 241; exact W 2441 109; exact W 2593 67
  exact W 2503 79; exact W 2609 53; exact W 2659 2; exact W 2621 43; exact W 2531 67; exact W 2647 19
  exact W 2621 23; exact W 2657 11; exact W 2371 149; exact W 2663 7; exact W 2549 61; exact W 2293 379
  exact W 2579 47; exact W 2423 251; exact W 2557 59; exact W 2671 5; exact W 2663 7; exact W 2521 157
  exact W 2657 11; exact W 2633 47; exact W 2671 5; exact W 2677 5; exact W 809 937; exact W 2671 13
  exact W 2647 19; exact W 2459 227; exact W 2677 5; exact W 2671 17; exact W 2207 241; exact W 2687 3
  exact W 2609 41; exact W 2543 149; exact W 2687 3; exact W 2593 101; exact W 2609 43; exact W 2617 79
  exact W 2693 2; exact W 2693 5; exact W 2161 269; exact W 2687 13

open OMA OMA.S_oeis_a218754 in
theorem OMA.b16 : ∀ n : ℕ, 2701 ≤ n → n ≤ 2800 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2663 19; exact W 2539 163; exact W 2693 5; exact W 2531 173; exact W 2671 17; exact W 2689 17
  exact W 2633 37; exact W 2551 157; exact W 2671 19; exact W 2699 11; exact W 2089 311; exact W 2693 19
  exact W 2687 13; exact W 2521 193; exact W 2711 2; exact W 2699 17; exact W 2713 2; exact W 2687 31
  exact W 2357 181; exact W 2689 31; exact W 2699 11; exact W 2699 23; exact W 2689 17; exact W 2693 31
  exact W 2687 19; exact W 2689 37; exact W 2633 47; exact W 2621 107; exact W 2551 89; exact W 2707 23
  exact W 2693 19; exact W 2729 3; exact W 2699 17; exact W 2731 3; exact W 2729 3; exact W 2729 7
  exact W 2731 3; exact W 2707 31; exact W 2729 5; exact W 2711 29; exact W 2683 29; exact W 2689 53
  exact W 2729 7; exact W 2503 241; exact W 2719 13; exact W 2579 167; exact W 2293 227; exact W 2521 227
  exact W 2687 31; exact W 2719 31; exact W 2689 31; exact W 2693 59; exact W 2719 17; exact W 2713 41
  exact W 2693 31; exact W 2647 109; exact W 2711 23; exact W 2753 5; exact W 2377 191; exact W 2749 11
  exact W 2459 151; exact W 2719 43; exact W 2753 5; exact W 2753 11; exact W 2539 113; exact W 2719 47
  exact W 2693 37; exact W 2617 151; exact W 2711 29; exact W 2741 29; exact W 2749 11; exact W 2767 5
  exact W 1979 397; exact W 2251 523; exact W 2753 11; exact W 2687 89; exact W 2767 5; exact W 2731 47
  exact W 2657 61; exact W 2767 13; exact W 2719 31; exact W 2777 5; exact W 2689 47; exact W 2713 71
  exact W 2243 271; exact W 2749 37; exact W 2777 5; exact W 2777 11; exact W 2647 71; exact W 2753 37
  exact W 2729 31; exact W 2713 79; exact W 2767 13; exact W 2791 3; exact W 2791 2; exact W 2707 89
  exact W 2791 3; exact W 2767 31; exact W 2777 11; exact W 2797 3

open OMA OMA.S_oeis_a218754 in
theorem OMA.b17 : ∀ n : ℕ, 2801 ≤ n → n ≤ 2900 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2719 41; exact W 2713 89; exact W 2797 3; exact W 2131 673; exact W 2719 43; exact W 2609 197
  exact W 2803 2; exact W 2803 5; exact W 1931 439; exact W 2797 13; exact W 2789 11; exact W 2579 233
  exact W 2803 5; exact W 2801 13; exact W 2801 7; exact W 2797 19; exact W 2711 53; exact W 2801 17
  exact W 2797 11; exact W 2803 17; exact W 2063 379; exact W 2819 3; exact W 2797 13; exact W 2819 5
  exact W 2819 3; exact W 2729 97; exact W 2801 13; exact W 2731 97; exact W 2819 5; exact W 2777 53
  exact W 2749 41; exact W 2749 83; exact W 2579 127; exact W 2791 43; exact W 2801 17; exact W 2729 107
  exact W 2803 17; exact W 2797 41; exact W 2777 31; exact W 2837 3; exact W 2663 89; exact W 2819 23
  exact W 2837 3; exact W 2833 11; exact W 2711 67; exact W 2719 127; exact W 2753 47; exact W 2843 5
  exact W 2791 29; exact W 2843 7; exact W 2693 79; exact W 2749 103; exact W 2843 5; exact W 2621 233
  exact W 2833 11; exact W 2851 5; exact W 2843 7; exact W 2551 307; exact W 2837 11; exact W 2819 41
  exact W 2851 5; exact W 2803 59; exact W 2657 103; exact W 2833 31; exact W 2819 23; exact W 2819 47
  exact W 2521 173; exact W 2861 7; exact W 2711 79; exact W 2857 13; exact W 2749 61; exact W 2579 293
  exact W 2659 107; exact W 2833 41; exact W 2861 7; exact W 2749 127; exact W 2791 43; exact W 2711 167
  exact W 2797 41; exact W 2861 19; exact W 2663 109; exact W 2803 79; exact W 2857 13; exact W 2111 773
  exact W 2791 47; exact W 2857 29; exact W 2693 97; exact W 2647 241; exact W 2851 19; exact W 2843 47
  exact W 2713 89; exact W 2833 59; exact W 2687 103; exact W 2683 211; exact W 2833 31; exact W 2879 17
  exact W 2791 53; exact W 2857 41; exact W 2861 19; exact W 2689 211

open OMA OMA.S_oeis_a218754 in
theorem OMA.b18 : ∀ n : ℕ, 2901 ≤ n → n ≤ 3000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  intro n h1 h2
  interval_cases n
  exact W 2819 41; exact W 2879 23; exact W 2437 233; exact W 2833 71; exact W 2699 103; exact W 2767 139
  exact W 2903 2; exact W 2477 431; exact W 2647 131; exact W 2843 67; exact W 2789 61; exact W 2833 79
  exact W 2879 17; exact W 2909 5; exact W 2857 29; exact W 2837 79; exact W 2711 103; exact W 2887 31
  exact W 2909 5; exact W 2909 11; exact W 2803 59; exact W 2909 13; exact W 2837 43; exact W 2311 613
  exact W 2903 11; exact W 2879 47; exact W 1753 587; exact W 2897 31; exact W 2267 331; exact W 2857 73
  exact W 2909 11; exact W 2903 29; exact W 2767 83; exact W 2861 73; exact W 2909 13; exact W 2707 229
  exact W 2903 17; exact W 2801 137; exact W 2857 41; exact W 2897 43; exact W 2579 181; exact W 2939 3
  exact W 2729 107; exact W 2939 5; exact W 2939 3; exact W 2939 7; exact W 2753 97; exact W 2917 31
  exact W 2939 5; exact W 2927 23; exact W 2833 59; exact W 2939 13; exact W 2939 7; exact W 2683 271
  exact W 2749 103; exact W 2909 47; exact W 523 1217; exact W 2917 41; exact W 2897 31; exact W 2917 43
  exact W 2903 29; exact W 2879 83; exact W 2689 137; exact W 2953 11; exact W 2939 13; exact W 2857 109
  exact W 2713 127; exact W 2963 5; exact W 2767 101; exact W 2953 17; exact W 2753 109; exact W 2749 223
  exact W 2969 2; exact W 2971 3; exact W 2953 11; exact W 2879 97; exact W 2971 3; exact W 2767 211
  exact W 2917 31; exact W 2939 41; exact W 2719 131; exact W 2953 29; exact W 2897 43; exact W 2953 31
  exact W 2683 151; exact W 2969 17; exact W 2953 17; exact W 2857 131; exact W 2711 139; exact W 2971 19
  exact W 2833 79; exact W 2963 29; exact W 2887 53; exact W 2963 31; exact W 2837 79; exact W 2917 79
  exact W 2411 293; exact W 2927 71; exact W 2917 41; exact W 2917 83

open OMA.S_oeis_a218754 in
theorem OMA.solution : OMA.R_oeis_a218754_R1.H1 := by
  intro n h1 h2
  by_cases g0 : n ≤ 1200
  · exact OMA.b0 n (by omega) g0
  by_cases g1 : n ≤ 1300
  · exact OMA.b1 n (by omega) g1
  by_cases g2 : n ≤ 1400
  · exact OMA.b2 n (by omega) g2
  by_cases g3 : n ≤ 1500
  · exact OMA.b3 n (by omega) g3
  by_cases g4 : n ≤ 1600
  · exact OMA.b4 n (by omega) g4
  by_cases g5 : n ≤ 1700
  · exact OMA.b5 n (by omega) g5
  by_cases g6 : n ≤ 1800
  · exact OMA.b6 n (by omega) g6
  by_cases g7 : n ≤ 1900
  · exact OMA.b7 n (by omega) g7
  by_cases g8 : n ≤ 2000
  · exact OMA.b8 n (by omega) g8
  by_cases g9 : n ≤ 2100
  · exact OMA.b9 n (by omega) g9
  by_cases g10 : n ≤ 2200
  · exact OMA.b10 n (by omega) g10
  by_cases g11 : n ≤ 2300
  · exact OMA.b11 n (by omega) g11
  by_cases g12 : n ≤ 2400
  · exact OMA.b12 n (by omega) g12
  by_cases g13 : n ≤ 2500
  · exact OMA.b13 n (by omega) g13
  by_cases g14 : n ≤ 2600
  · exact OMA.b14 n (by omega) g14
  by_cases g15 : n ≤ 2700
  · exact OMA.b15 n (by omega) g15
  by_cases g16 : n ≤ 2800
  · exact OMA.b16 n (by omega) g16
  by_cases g17 : n ≤ 2900
  · exact OMA.b17 n (by omega) g17
  exact OMA.b18 n (by omega) h2
