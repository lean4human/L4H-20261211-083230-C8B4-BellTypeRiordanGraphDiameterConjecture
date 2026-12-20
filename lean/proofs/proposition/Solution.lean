import Mathlib
import Target

def coin (mask k : ℕ) : ZMod 2 := if mask.testBit k then 1 else 0

def riordanRow (rows : List ℕ) (j k : ℕ) : ZMod 2 := coin rows[j]! k

def validRows (a : ℕ → ZMod 2) (rows : List ℕ) : Prop :=
  (∀ n : Fin 24, riordanRow rows 0 n = if n.val = 0 then 1 else 0) ∧
  ∀ j n : Fin 24,
    riordanRow rows (j.val+1) n =
      ∑ i ∈ Finset.range (n.val+1), riordanRow rows j i * a (n.val-i)

theorem row_correct (a : ℕ → ZMod 2) (rows : List ℕ) (h : validRows a rows) :
    ∀ j n : ℕ, j ≤ 24 → n < 24 →
      PowerSeries.coeff n ((PowerSeries.mk a)^j) = riordanRow rows j n := by
  intro j
  induction j with
  | zero =>
      intro n _ hn
      rw [pow_zero, PowerSeries.coeff_one, h.1 ⟨n,hn⟩]
  | succ j ih =>
      intro n hj hn
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k => PowerSeries.coeff i ((PowerSeries.mk a)^j) * PowerSeries.coeff k (PowerSeries.mk a)),
        h.2 ⟨j, by omega⟩ ⟨n, hn⟩]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [ih i (by omega) (by omega), PowerSeries.coeff_mk]

def riordanAdj (g : PowerSeries ℤ) (i j : ℕ) : Prop :=
  i ≠ j ∧ PowerSeries.coeff (max i j-1)
    (g * (PowerSeries.X * g)^(min i j)) % 2 = 1

def tableAdj (rows : List ℕ) (i j : ℕ) : Prop :=
  i ≠ j ∧ riordanRow rows (min i j+1) (max i j-1-min i j) = 1

instance tableAdjDecidable (rows : List ℕ) (i j : ℕ) : Decidable (tableAdj rows i j) := by
  unfold tableAdj
  infer_instance

theorem riordanAdj_iff_table (a : ℕ → ℤ) (rows : List ℕ)
    (h : validRows (fun k => (a k : ZMod 2)) rows) (i j : ℕ) (hi : i < 24) (hj : j < 24) :
    riordanAdj (PowerSeries.mk a) i j ↔ tableAdj rows i j := by
  unfold riordanAdj tableAdj
  by_cases hij : i = j
  · simp [hij]
  simp [hij]
  let g : PowerSeries ℤ := PowerSeries.mk a
  let w : ℕ := min i j
  let z : ℕ := max i j-1
  have hwz : w ≤ z := by
    dsimp [w,z]
    omega
  have hz : z-w+w = z := Nat.sub_add_cancel hwz
  have hpoly : g * (PowerSeries.X*g)^w = PowerSeries.X^w * g^(w+1) := by
    rw [mul_pow, pow_succ]
    ring
  change PowerSeries.coeff z (g * (PowerSeries.X*g)^w) % 2 = 1 ↔
    riordanRow rows (w+1) (z-w) = 1
  have hcoeff : PowerSeries.coeff z (g * (PowerSeries.X * g)^w) =
      PowerSeries.coeff (z-w) (g^(w+1)) := by
    rw [hpoly]
    simpa only [hz] using PowerSeries.coeff_X_pow_mul (g^(w+1)) w (z-w)
  rw [hcoeff]
  have hmap : g.map (Int.castRingHom (ZMod 2)) =
      PowerSeries.mk (fun k => (a k : ZMod 2)) := by
    ext k
    simp [g]
  have he : ((PowerSeries.coeff (z-w) (g^(w+1)) : ℤ) : ZMod 2) =
    riordanRow rows (w+1) (z-w) := by
    change Int.castRingHom (ZMod 2) (PowerSeries.coeff (z-w) (g^(w+1))) = _
    rw [← PowerSeries.coeff_map, map_pow, hmap]
    exact row_correct _ rows h _ _ (by dsimp [w]; omega) (by dsimp [z]; omega)
  rw [← he]
  exact (ZMod.intCast_eq_intCast_iff' _ 1 2).symm

def candidateCoefficients (k : ℕ) : ℤ := if (229771 : ℕ).testBit k then 1 else 0

def catalanCoefficients (k : ℕ) : ℤ := ((Nat.choose (2*k) k / (k+1) : ℕ) : ℤ)

-- The tables record coefficients modulo two of successive powers.
def witnessRows : List ℕ := [1, 229771, 81989, 271719, 4113, 2304315, 1119253, 1049367, 257, 8522379, 4261189, 2179687, 1048849, 660027, 327957, 1250327, 65537, 8946059, 4472901, 6497639, 1118225, 1583419, 267285, 459543, 65793]
def catalanRows : List ℕ := [1, 32907, 16453, 24679, 4113, 14395, 5141, 5655, 257, 8391563, 4195653, 6293351, 1048849, 3670843, 1310997, 1442071, 65537, 9142411, 4538437, 6774887, 1118225, 3881019, 1381397, 1512983, 65793]

theorem witnessRows_valid : validRows (fun k => (candidateCoefficients k : ZMod 2)) witnessRows := by
  refine ⟨?_, ?_⟩
  · decide
  · intro j
    fin_cases j <;> decide

theorem catalanBits_eq (n : Fin 24) :
    (catalanCoefficients n : ZMod 2) = coin 32907 n := by
  fin_cases n <;> norm_num [catalanCoefficients, coin, Nat.choose_eq_factorial_div_factorial] <;> decide

theorem catalanRows_valid : validRows (fun k => (catalanCoefficients k : ZMod 2)) catalanRows := by
  refine ⟨?_, ?_⟩
  · decide
  · have h : ∀ j n : Fin 24,
        riordanRow catalanRows (j.val+1) n =
          ∑ i ∈ Finset.range (n.val+1), riordanRow catalanRows j i * coin 32907 (n.val-i) := by
      intro j
      fin_cases j <;> decide
    intro j n
    refine (h j n).trans ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    exact congrArg (riordanRow catalanRows j i * ·)
      (catalanBits_eq ⟨n.val-i, by omega⟩).symm
def witnessSeries : PowerSeries ℤ := PowerSeries.mk candidateCoefficients
def catalanSeries : PowerSeries ℤ := PowerSeries.mk catalanCoefficients

theorem witnessAdj_eq (i j : ℕ) (hi : i < 24) (hj : j < 24) :
    riordanAdj witnessSeries i j ↔ tableAdj witnessRows i j :=
  riordanAdj_iff_table _ _ witnessRows_valid i j hi hj

theorem catalanAdj_eq (i j : ℕ) (hi : i < 24) (hj : j < 24) :
    riordanAdj catalanSeries i j ↔ tableAdj catalanRows i j :=
  riordanAdj_iff_table _ _ catalanRows_valid i j hi hj

theorem witness_ioEven :
    ∀ i j : Fin 12, tableAdj witnessRows (2*i.val) (2*j.val) ↔ tableAdj witnessRows i j := by
  intro i
  fin_cases i <;> decide

theorem witness_ioOdd :
    ∀ i j : Fin 12, ¬ tableAdj witnessRows (2*i.val+1) (2*j.val+1) := by
  intro i
  fin_cases i <;> decide

def riordanWalkBound (n : ℕ) (g : PowerSeries ℤ) (d : ℕ) : Prop :=
  ∀ u v : Fin n, ∃ (len : ℕ) (p : ℕ → Fin n),
    len ≤ d ∧ p 0 = u ∧ p len = v ∧
      ∀ k : ℕ, k < len → riordanAdj g (p k).val (p (k+1)).val

def witnessHeight (i : Fin 24) : ℕ :=
  [2,2,2,2,2,2,1,0,1,2,2,2,2,2,2,2,1,2,2,3,2,3,3,4][i.val]!

theorem height_growth :
    ∀ i j : Fin 24, tableAdj witnessRows i j → witnessHeight j ≤ witnessHeight i + 1 := by
  intro i
  fin_cases i <;> decide

theorem witness_not_walkBound_three : ¬ riordanWalkBound 24 witnessSeries 3 := by
  intro h
  obtain ⟨len,p,hl,h0,hf,hs⟩ := h 7 23
  have hh : ∀ k ≤ len, witnessHeight (p k) ≤ k := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; decide
    | succ k ih =>
      intro hk
      have hadj := (witnessAdj_eq _ _ (p k).isLt (p (k+1)).isLt).mp (hs k (by omega))
      exact (height_growth _ _ hadj).trans (Nat.add_le_add_right (ih (by omega)) 1)
  have hend := hh len le_rfl
  rw [hf] at hend
  have h4 : witnessHeight (23 : Fin 24) = 4 := by decide
  omega

-- Each entry encodes the walk length and up to two intermediate vertices.
def catPaths : List (List ℕ) := [
  [0, 101, 201, 298, 401, 490, 594, 706, 801, 874, 978, 1122, 1186, 1314, 1410, 1506, 1601, 1642, 1746, 595, 1954, 979, 1187, 1411],
  [1, 100, 201, 298, 401, 490, 594, 706, 801, 874, 978, 1122, 1186, 1314, 1410, 1506, 1601, 1642, 1746, 595, 1954, 979, 1187, 1411],
  [1, 101, 200, 301, 401, 501, 594, 706, 801, 901, 978, 1122, 1186, 1314, 1410, 1506, 1601, 1701, 1746, 595, 1954, 979, 1187, 1411],
  [10, 106, 201, 300, 401, 490, 594, 706, 801, 874, 978, 1122, 1186, 1314, 1410, 1506, 1601, 1642, 1746, 595, 1954, 979, 1187, 1411],
  [1, 101, 201, 301, 400, 501, 601, 698, 801, 901, 1001, 1082, 1186, 1290, 1410, 1506, 1601, 1701, 1801, 1850, 1954, 2058, 1187, 1411],
  [10, 106, 201, 298, 401, 500, 601, 698, 801, 874, 1001, 1082, 1186, 1290, 1410, 1506, 1601, 1642, 1801, 1850, 1954, 2058, 1187, 1411],
  [18, 114, 210, 306, 401, 501, 600, 701, 801, 901, 978, 1101, 1186, 1314, 1410, 1506, 1601, 1701, 1746, 1901, 1954, 979, 1187, 1411],
  [34, 130, 226, 322, 410, 506, 601, 700, 801, 890, 994, 1082, 1186, 1314, 1410, 1506, 1601, 1658, 1762, 1850, 1954, 995, 1187, 1411],
  [1, 101, 201, 301, 401, 501, 601, 701, 800, 901, 1001, 1082, 1201, 1290, 1394, 1506, 1601, 1701, 1801, 1850, 2001, 2058, 2162, 1395],
  [10, 106, 201, 298, 401, 490, 601, 698, 801, 900, 1001, 1082, 1201, 1290, 1394, 1506, 1601, 1642, 1801, 1850, 2001, 2058, 2162, 1395],
  [18, 114, 210, 306, 401, 501, 594, 706, 801, 901, 1000, 1101, 1201, 1301, 1394, 1506, 1601, 1701, 1746, 1901, 2001, 2101, 2162, 1395],
  [66, 162, 258, 354, 410, 506, 601, 698, 794, 890, 1001, 1100, 1201, 1290, 1394, 1506, 1601, 1658, 1778, 1850, 2001, 2058, 2162, 1395],
  [34, 130, 226, 322, 418, 514, 610, 706, 801, 901, 1001, 1101, 1200, 1301, 1401, 1498, 1601, 1701, 1801, 1866, 1954, 2101, 2201, 2266],
  [66, 162, 258, 354, 426, 522, 642, 738, 810, 906, 1001, 1098, 1201, 1300, 1401, 1498, 1601, 1674, 1801, 1866, 1962, 2058, 2201, 2266],
  [66, 162, 258, 354, 450, 546, 642, 738, 818, 914, 1010, 1106, 1201, 1301, 1400, 1501, 1601, 1701, 1778, 1901, 1986, 2066, 2162, 2301],
  [66, 162, 258, 354, 450, 546, 642, 738, 834, 930, 1026, 1122, 1210, 1306, 1401, 1500, 1601, 1690, 1794, 1882, 1986, 1211, 1211, 2266],
  [1, 101, 201, 301, 401, 501, 601, 701, 801, 901, 1001, 1101, 1201, 1301, 1401, 1501, 1600, 1701, 1801, 1850, 2001, 2058, 2162, 2266],
  [10, 106, 201, 298, 401, 490, 601, 698, 801, 874, 1001, 1082, 1201, 1290, 1401, 1498, 1601, 1700, 1801, 1850, 2001, 2058, 2162, 2266],
  [18, 114, 210, 306, 401, 501, 594, 706, 801, 901, 978, 1106, 1201, 1301, 1394, 1506, 1601, 1701, 1800, 1901, 2001, 2101, 2162, 1395],
  [411, 411, 411, 411, 410, 506, 601, 698, 794, 890, 1001, 1082, 1194, 1290, 1401, 1498, 1562, 1658, 1801, 1900, 2001, 2058, 2194, 2266],
  [34, 130, 226, 322, 418, 514, 610, 706, 801, 901, 1001, 1101, 1186, 1290, 1410, 1506, 1601, 1701, 1801, 1901, 2000, 2101, 2201, 2298],
  [427, 427, 427, 427, 426, 522, 427, 811, 810, 906, 1001, 1098, 1201, 1290, 1394, 1579, 1578, 1674, 1801, 1866, 2001, 2100, 2201, 2298],
  [819, 819, 819, 819, 819, 819, 819, 819, 818, 914, 1010, 1106, 1201, 1301, 1394, 1395, 1586, 1682, 1778, 1906, 2001, 2101, 2200, 2301],
  [1595, 1595, 1595, 1595, 1595, 1595, 1595, 1595, 1211, 1211, 1211, 1211, 1210, 1306, 1401, 1498, 1594, 1690, 1211, 1882, 2010, 2106, 2201, 2300]
]
def catWalkCode (u v : Fin 24) : ℕ := (catPaths[u.val]!)[v.val]!

def catWalkLen (u v : Fin 24) : ℕ := catWalkCode u v % 4

def catWalkVertex (u v : Fin 24) : ℕ → Fin 24
  | 0 => u
  | 1 => ⟨(catWalkCode u v / 4) % 24, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(catWalkCode u v / 96) % 24, Nat.mod_lt _ (by decide)⟩
  | _ => v

theorem catalanWalkCertificate :
    ∀ u v : Fin 24, catWalkVertex u v (catWalkLen u v) = v ∧
      ∀ k : Fin 3, k.val < catWalkLen u v →
        tableAdj catalanRows (catWalkVertex u v k.val) (catWalkVertex u v (k.val+1)) := by
  intro u
  fin_cases u <;> decide

theorem catalan_walkBound_three : riordanWalkBound 24 catalanSeries 3 := by
  intro u v
  refine ⟨catWalkLen u v, catWalkVertex u v, ?_, rfl,
    (catalanWalkCertificate u v).1, ?_⟩
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  · intro k hk
    have hbound : k < 3 := lt_of_lt_of_le hk (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    apply (catalanAdj_eq _ _ (catWalkVertex u v k).isLt (catWalkVertex u v (k+1)).isLt).mpr
    exact (catalanWalkCertificate u v).2 ⟨k,hbound⟩ hk

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hio : PowerSeries.coeff 0 witnessSeries % 2 = 1 ∧
      (∀ i j : ℕ, 2*i < 24 → 2*j < 24 →
        (riordanAdj witnessSeries (2*i) (2*j) ↔ riordanAdj witnessSeries i j)) ∧
      (∀ i j : ℕ, 2*i+1 < 24 → 2*j+1 < 24 →
        ¬ riordanAdj witnessSeries (2*i+1) (2*j+1)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [witnessSeries, PowerSeries.coeff_mk]
      decide
    · intro i j hi hj
      rw [witnessAdj_eq _ _ hi hj, witnessAdj_eq _ _ (by omega) (by omega)]
      exact witness_ioEven ⟨i,by omega⟩ ⟨j,by omega⟩
    · intro i j hi hj
      rw [witnessAdj_eq _ _ hi hj]
      exact witness_ioOdd ⟨i,by omega⟩ ⟨j,by omega⟩
  obtain ⟨_,d,c,hW,hC,_,hdc⟩ := h.1 24 (by decide) witnessSeries hio
  have hc : c ≤ 3 := hC.2 3 catalan_walkBound_three
  apply witness_not_walkBound_three
  intro u v
  obtain ⟨len,p,hle,hbeg,hend,hsteps⟩ := hW.1 u v
  exact ⟨len,p,hle.trans (hdc.trans hc),hbeg,hend,hsteps⟩
