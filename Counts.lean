import Lift
namespace OMA.S_oeis_a005150
set_option maxHeartbeats 3000000
abbrev cv (l : List ℕ) := liftV (countVec l)
theorem cv_at (l : List ℕ) (i : ℕ) : cv l i = if i < 92 then (l.count i : ℤ) else 0 := by
  simp only [cv, liftV, countVec, List.getElem?_map, List.getElem?_range]
  by_cases h : i < 92
  · have hi : i < (List.range 92).length := by simpa using h
    simp [h, List.getElem?_eq_getElem hi]
  · have hi : (List.range 92).length ≤ i := by simpa using Nat.le_of_not_gt h
    simp [h, List.getElem?_eq_none hi]
theorem cv_app (a b : List ℕ) : cv (a++b) = cv a + cv b := by
  funext i; simp only [Pi.add_apply, cv_at]; split <;> simp [List.count_append]
theorem cv_nil : cv [] = 0 := by funext i; simp [cv_at]
def rowOK (i j : ℕ) := decide ((decay i).count j = (pars[j]?.getD []).count i)
theorem row0 : (List.range 92).all (rowOK 0) = true := by decide +kernel
theorem row1 : (List.range 92).all (rowOK 1) = true := by decide +kernel
theorem row2 : (List.range 92).all (rowOK 2) = true := by decide +kernel
theorem row3 : (List.range 92).all (rowOK 3) = true := by decide +kernel
theorem row4 : (List.range 92).all (rowOK 4) = true := by decide +kernel
theorem row5 : (List.range 92).all (rowOK 5) = true := by decide +kernel
theorem row6 : (List.range 92).all (rowOK 6) = true := by decide +kernel
theorem row7 : (List.range 92).all (rowOK 7) = true := by decide +kernel
theorem row8 : (List.range 92).all (rowOK 8) = true := by decide +kernel
theorem row9 : (List.range 92).all (rowOK 9) = true := by decide +kernel
theorem row10 : (List.range 92).all (rowOK 10) = true := by decide +kernel
theorem row11 : (List.range 92).all (rowOK 11) = true := by decide +kernel
theorem row12 : (List.range 92).all (rowOK 12) = true := by decide +kernel
theorem row13 : (List.range 92).all (rowOK 13) = true := by decide +kernel
theorem row14 : (List.range 92).all (rowOK 14) = true := by decide +kernel
theorem row15 : (List.range 92).all (rowOK 15) = true := by decide +kernel
theorem row16 : (List.range 92).all (rowOK 16) = true := by decide +kernel
theorem row17 : (List.range 92).all (rowOK 17) = true := by decide +kernel
theorem row18 : (List.range 92).all (rowOK 18) = true := by decide +kernel
theorem row19 : (List.range 92).all (rowOK 19) = true := by decide +kernel
theorem row20 : (List.range 92).all (rowOK 20) = true := by decide +kernel
theorem row21 : (List.range 92).all (rowOK 21) = true := by decide +kernel
theorem row22 : (List.range 92).all (rowOK 22) = true := by decide +kernel
theorem row23 : (List.range 92).all (rowOK 23) = true := by decide +kernel
theorem row24 : (List.range 92).all (rowOK 24) = true := by decide +kernel
theorem row25 : (List.range 92).all (rowOK 25) = true := by decide +kernel
theorem row26 : (List.range 92).all (rowOK 26) = true := by decide +kernel
theorem row27 : (List.range 92).all (rowOK 27) = true := by decide +kernel
theorem row28 : (List.range 92).all (rowOK 28) = true := by decide +kernel
theorem row29 : (List.range 92).all (rowOK 29) = true := by decide +kernel
theorem row30 : (List.range 92).all (rowOK 30) = true := by decide +kernel
theorem row31 : (List.range 92).all (rowOK 31) = true := by decide +kernel
theorem row32 : (List.range 92).all (rowOK 32) = true := by decide +kernel
theorem row33 : (List.range 92).all (rowOK 33) = true := by decide +kernel
theorem row34 : (List.range 92).all (rowOK 34) = true := by decide +kernel
theorem row35 : (List.range 92).all (rowOK 35) = true := by decide +kernel
theorem row36 : (List.range 92).all (rowOK 36) = true := by decide +kernel
theorem row37 : (List.range 92).all (rowOK 37) = true := by decide +kernel
theorem row38 : (List.range 92).all (rowOK 38) = true := by decide +kernel
theorem row39 : (List.range 92).all (rowOK 39) = true := by decide +kernel
theorem row40 : (List.range 92).all (rowOK 40) = true := by decide +kernel
theorem row41 : (List.range 92).all (rowOK 41) = true := by decide +kernel
theorem row42 : (List.range 92).all (rowOK 42) = true := by decide +kernel
theorem row43 : (List.range 92).all (rowOK 43) = true := by decide +kernel
theorem row44 : (List.range 92).all (rowOK 44) = true := by decide +kernel
theorem row45 : (List.range 92).all (rowOK 45) = true := by decide +kernel
theorem row46 : (List.range 92).all (rowOK 46) = true := by decide +kernel
theorem row47 : (List.range 92).all (rowOK 47) = true := by decide +kernel
theorem row48 : (List.range 92).all (rowOK 48) = true := by decide +kernel
theorem row49 : (List.range 92).all (rowOK 49) = true := by decide +kernel
theorem row50 : (List.range 92).all (rowOK 50) = true := by decide +kernel
theorem row51 : (List.range 92).all (rowOK 51) = true := by decide +kernel
theorem row52 : (List.range 92).all (rowOK 52) = true := by decide +kernel
theorem row53 : (List.range 92).all (rowOK 53) = true := by decide +kernel
theorem row54 : (List.range 92).all (rowOK 54) = true := by decide +kernel
theorem row55 : (List.range 92).all (rowOK 55) = true := by decide +kernel
theorem row56 : (List.range 92).all (rowOK 56) = true := by decide +kernel
theorem row57 : (List.range 92).all (rowOK 57) = true := by decide +kernel
theorem row58 : (List.range 92).all (rowOK 58) = true := by decide +kernel
theorem row59 : (List.range 92).all (rowOK 59) = true := by decide +kernel
theorem row60 : (List.range 92).all (rowOK 60) = true := by decide +kernel
theorem row61 : (List.range 92).all (rowOK 61) = true := by decide +kernel
theorem row62 : (List.range 92).all (rowOK 62) = true := by decide +kernel
theorem row63 : (List.range 92).all (rowOK 63) = true := by decide +kernel
theorem row64 : (List.range 92).all (rowOK 64) = true := by decide +kernel
theorem row65 : (List.range 92).all (rowOK 65) = true := by decide +kernel
theorem row66 : (List.range 92).all (rowOK 66) = true := by decide +kernel
theorem row67 : (List.range 92).all (rowOK 67) = true := by decide +kernel
theorem row68 : (List.range 92).all (rowOK 68) = true := by decide +kernel
theorem row69 : (List.range 92).all (rowOK 69) = true := by decide +kernel
theorem row70 : (List.range 92).all (rowOK 70) = true := by decide +kernel
theorem row71 : (List.range 92).all (rowOK 71) = true := by decide +kernel
theorem row72 : (List.range 92).all (rowOK 72) = true := by decide +kernel
theorem row73 : (List.range 92).all (rowOK 73) = true := by decide +kernel
theorem row74 : (List.range 92).all (rowOK 74) = true := by decide +kernel
theorem row75 : (List.range 92).all (rowOK 75) = true := by decide +kernel
theorem row76 : (List.range 92).all (rowOK 76) = true := by decide +kernel
theorem row77 : (List.range 92).all (rowOK 77) = true := by decide +kernel
theorem row78 : (List.range 92).all (rowOK 78) = true := by decide +kernel
theorem row79 : (List.range 92).all (rowOK 79) = true := by decide +kernel
theorem row80 : (List.range 92).all (rowOK 80) = true := by decide +kernel
theorem row81 : (List.range 92).all (rowOK 81) = true := by decide +kernel
theorem row82 : (List.range 92).all (rowOK 82) = true := by decide +kernel
theorem row83 : (List.range 92).all (rowOK 83) = true := by decide +kernel
theorem row84 : (List.range 92).all (rowOK 84) = true := by decide +kernel
theorem row85 : (List.range 92).all (rowOK 85) = true := by decide +kernel
theorem row86 : (List.range 92).all (rowOK 86) = true := by decide +kernel
theorem row87 : (List.range 92).all (rowOK 87) = true := by decide +kernel
theorem row88 : (List.range 92).all (rowOK 88) = true := by decide +kernel
theorem row89 : (List.range 92).all (rowOK 89) = true := by decide +kernel
theorem row90 : (List.range 92).all (rowOK 90) = true := by decide +kernel
theorem row91 : (List.range 92).all (rowOK 91) = true := by decide +kernel
theorem row_cert (i : ℕ) (hi : i<92) : (List.range 92).all (rowOK i) = true := by
  interval_cases i <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11 | exact row12 | exact row13 | exact row14 | exact row15 | exact row16 | exact row17 | exact row18 | exact row19 | exact row20 | exact row21 | exact row22 | exact row23 | exact row24 | exact row25 | exact row26 | exact row27 | exact row28 | exact row29 | exact row30 | exact row31 | exact row32 | exact row33 | exact row34 | exact row35 | exact row36 | exact row37 | exact row38 | exact row39 | exact row40 | exact row41 | exact row42 | exact row43 | exact row44 | exact row45 | exact row46 | exact row47 | exact row48 | exact row49 | exact row50 | exact row51 | exact row52 | exact row53 | exact row54 | exact row55 | exact row56 | exact row57 | exact row58 | exact row59 | exact row60 | exact row61 | exact row62 | exact row63 | exact row64 | exact row65 | exact row66 | exact row67 | exact row68 | exact row69 | exact row70 | exact row71 | exact row72 | exact row73 | exact row74 | exact row75 | exact row76 | exact row77 | exact row78 | exact row79 | exact row80 | exact row81 | exact row82 | exact row83 | exact row84 | exact row85 | exact row86 | exact row87 | exact row88 | exact row89 | exact row90 | exact row91
theorem tally (l : List ℕ) (i : ℕ) (hi : i < 92) : (l.map (cv [i])).sum = (l.count i : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, cv_at, List.count_cons]
    by_cases h : a=i
    · subst a; simp [hi, add_comm]
    · simp [h, Ne.symm h]
theorem cv_single (i : ℕ) (hi : i < 92) : cv (decay i) = trans (cv [i]) := by
  funext j
  change cv (decay i) j = ((pars[j]?.getD []).map (cv [i])).sum
  rw [tally _ i hi, cv_at]; split
  · rename_i hj; exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (row_cert i hi) j (List.mem_range.mpr hj))
  · rename_i hj; have hl : pars.length = 92 := by decide
    rw [List.getElem?_eq_none (by omega : pars.length ≤ j)]; rfl
theorem cv_decay (l : List ℕ) (h : ∀ i ∈ l, i<92) : cv (l.flatMap decay) = trans (cv l) := by
  induction l with
  | nil => simp [cv_nil]
  | cons i l ih =>
    have h₁ := cv_single i (h _ (by simp)); have h₂ := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons, cv_app, h₁, h₂, ← map_add, ← cv_app]; rfl

end OMA.S_oeis_a005150
