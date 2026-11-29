import Defs
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def atom : ℕ → List ℕ
  | 0 => [2, 2]
  | 1 => [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 2 => [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 3 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 4 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 5 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 6 => [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 7 => [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 8 => [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 9 => [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2]
  | 10 => [1, 2, 3, 2, 2, 2, 1, 1, 2]
  | 11 => [3, 1, 1, 3, 3, 2, 2, 1, 1, 2]
  | 12 => [1, 1, 1, 3, 2, 2, 2, 1, 1, 2]
  | 13 => [1, 3, 2, 2, 1, 1, 2]
  | 14 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]
  | 15 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 2]
  | 16 => [1, 3, 2, 1, 1, 2]
  | 17 => [3, 1, 1, 2]
  | 18 => [1, 1, 1, 2]
  | 19 => [1, 2]
  | 20 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | 21 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 1, 1, 2]
  | 22 => [1, 3, 2, 1, 1, 3, 1, 2]
  | 23 => [3, 1, 1, 3, 2]
  | 24 => [1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2]
  | 25 => [1, 3, 1, 2, 2, 1, 1, 2]
  | 26 => [3, 2, 1, 1, 2]
  | 27 => [1, 1, 1, 3, 3, 1, 1, 2]
  | 28 => [1, 3, 1, 1, 1, 2]
  | 29 => [3, 1, 2]
  | 30 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 3, 2]
  | 31 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2]
  | 32 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2]
  | 33 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2]
  | 34 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2]
  | 35 => [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2]
  | 36 => [1, 3, 2, 1, 1, 2, 2, 1, 1, 2]
  | 37 => [3, 1, 1, 2, 1, 1, 2]
  | 38 => [1, 1, 1, 2, 1, 3, 3]
  | 39 => [1, 2, 3, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | 40 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1]
  | 41 => [1, 3, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1]
  | 42 => [3, 1, 1, 3, 2, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1]
  | 43 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | 44 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1]
  | 45 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1]
  | 46 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1]
  | 47 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1]
  | 48 => [1, 1, 1, 3, 1, 2, 2, 1]
  | 49 => [1, 3, 2, 1, 1]
  | 50 => [3, 1, 1, 2, 2, 2, 1]
  | 51 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 1, 1]
  | 52 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1]
  | 53 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1]
  | 54 => [1, 3, 2, 1, 1, 3, 2, 1]
  | 55 => [3, 1, 1, 3, 1, 1]
  | 56 => [1, 1, 1, 3, 1]
  | 57 => [1, 3, 2, 1, 1, 3, 3, 1, 1, 2]
  | 58 => [3, 1, 1, 3, 1, 1, 1, 2]
  | 59 => [1, 1, 1, 3, 1, 2]
  | 60 => [1, 3, 2]
  | 61 => [3, 1, 1, 3, 3, 2]
  | 62 => [1, 1, 1, 3, 2, 2, 2]
  | 63 => [1, 3, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | 64 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2]
  | 65 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2]
  | 66 => [1, 3, 2, 1, 1, 3, 2]
  | 67 => [3, 1, 1, 3, 1, 1, 2, 2, 2]
  | 68 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2]
  | 69 => [1, 3, 2, 1, 1, 3, 1, 1, 1, 2]
  | 70 => [3, 1, 1, 3, 1, 2]
  | 71 => [1, 1, 1, 3, 2]
  | 72 => [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 73 => [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 74 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 75 => [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 76 => [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 77 => [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 78 => [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 79 => [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 80 => [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3]
  | 81 => [1, 2, 3, 2, 2, 2, 1, 1, 3]
  | 82 => [3, 1, 1, 3, 3, 2, 2, 1, 1, 3]
  | 83 => [1, 1, 1, 3, 2, 2, 2, 1, 1, 3]
  | 84 => [1, 3, 2, 2, 1, 1, 3]
  | 85 => [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3]
  | 86 => [1, 1, 1, 3, 1, 2, 2, 1, 1, 3]
  | 87 => [1, 3, 2, 1, 1, 3]
  | 88 => [3, 1, 1, 3]
  | 89 => [1, 1, 1, 3]
  | 90 => [1, 3]
  | 91 => [3]
  | _ => []
def decay : ℕ → List ℕ
  | 0 => [0]
  | 1 => [71, 90, 0, 19, 2]
  | 2 => [1]
  | 3 => [31, 19, 2]
  | 4 => [3]
  | 5 => [4]
  | 6 => [5]
  | 7 => [6]
  | 8 => [7]
  | 9 => [8]
  | 10 => [9]
  | 11 => [60, 10]
  | 12 => [11]
  | 13 => [12]
  | 14 => [66, 13]
  | 15 => [14]
  | 16 => [15]
  | 17 => [16]
  | 18 => [17]
  | 19 => [18]
  | 20 => [66, 90, 0, 19, 26]
  | 21 => [20]
  | 22 => [21]
  | 23 => [22]
  | 24 => [23, 13]
  | 25 => [24]
  | 26 => [25]
  | 27 => [29, 26]
  | 28 => [27]
  | 29 => [28]
  | 30 => [62, 19, 88, 0, 19, 29]
  | 31 => [66, 30]
  | 32 => [31, 10]
  | 33 => [32]
  | 34 => [33]
  | 35 => [34]
  | 36 => [35]
  | 37 => [36]
  | 38 => [37, 91]
  | 39 => [38, 0, 19, 42]
  | 40 => [67, 39]
  | 41 => [40]
  | 42 => [41]
  | 43 => [62, 19, 42]
  | 44 => [66, 43]
  | 45 => [44]
  | 46 => [45]
  | 47 => [46]
  | 48 => [47]
  | 49 => [48]
  | 50 => [60, 49]
  | 51 => [62, 19, 50]
  | 52 => [66, 51]
  | 53 => [52]
  | 54 => [53]
  | 55 => [54]
  | 56 => [55]
  | 57 => [56, 0, 19, 26]
  | 58 => [57]
  | 59 => [58]
  | 60 => [59]
  | 61 => [60, 19, 29]
  | 62 => [61]
  | 63 => [62, 19, 26]
  | 64 => [66, 63]
  | 65 => [64]
  | 66 => [65]
  | 67 => [66, 60]
  | 68 => [67, 19, 26]
  | 69 => [68]
  | 70 => [69]
  | 71 => [70]
  | 72 => [71, 90, 0, 19, 73]
  | 73 => [72]
  | 74 => [31, 19, 73]
  | 75 => [74]
  | 76 => [75]
  | 77 => [76]
  | 78 => [77]
  | 79 => [78]
  | 80 => [79]
  | 81 => [80]
  | 82 => [60, 81]
  | 83 => [82]
  | 84 => [83]
  | 85 => [66, 84]
  | 86 => [85]
  | 87 => [86]
  | 88 => [87]
  | 89 => [88]
  | 90 => [89]
  | 91 => [90]
  | _ => []
theorem seed8 : (Nat.digits 10 (a 8)).reverse = [71, 49].flatMap atom := by decide +kernel
theorem step0 : describe (atom 0) = (decay 0).flatMap atom := by decide +kernel
theorem step1 : describe (atom 1) = (decay 1).flatMap atom := by decide +kernel
theorem step2 : describe (atom 2) = (decay 2).flatMap atom := by decide +kernel
theorem step3 : describe (atom 3) = (decay 3).flatMap atom := by decide +kernel
theorem step4 : describe (atom 4) = (decay 4).flatMap atom := by decide +kernel
theorem step5 : describe (atom 5) = (decay 5).flatMap atom := by decide +kernel
theorem step6 : describe (atom 6) = (decay 6).flatMap atom := by decide +kernel
theorem step7 : describe (atom 7) = (decay 7).flatMap atom := by decide +kernel
theorem step8 : describe (atom 8) = (decay 8).flatMap atom := by decide +kernel
theorem step9 : describe (atom 9) = (decay 9).flatMap atom := by decide +kernel
theorem step10 : describe (atom 10) = (decay 10).flatMap atom := by decide +kernel
theorem step11 : describe (atom 11) = (decay 11).flatMap atom := by decide +kernel
theorem step12 : describe (atom 12) = (decay 12).flatMap atom := by decide +kernel
theorem step13 : describe (atom 13) = (decay 13).flatMap atom := by decide +kernel
theorem step14 : describe (atom 14) = (decay 14).flatMap atom := by decide +kernel
theorem step15 : describe (atom 15) = (decay 15).flatMap atom := by decide +kernel
theorem step16 : describe (atom 16) = (decay 16).flatMap atom := by decide +kernel
theorem step17 : describe (atom 17) = (decay 17).flatMap atom := by decide +kernel
theorem step18 : describe (atom 18) = (decay 18).flatMap atom := by decide +kernel
theorem step19 : describe (atom 19) = (decay 19).flatMap atom := by decide +kernel
theorem step20 : describe (atom 20) = (decay 20).flatMap atom := by decide +kernel
theorem step21 : describe (atom 21) = (decay 21).flatMap atom := by decide +kernel
theorem step22 : describe (atom 22) = (decay 22).flatMap atom := by decide +kernel
theorem step23 : describe (atom 23) = (decay 23).flatMap atom := by decide +kernel
theorem step24 : describe (atom 24) = (decay 24).flatMap atom := by decide +kernel
theorem step25 : describe (atom 25) = (decay 25).flatMap atom := by decide +kernel
theorem step26 : describe (atom 26) = (decay 26).flatMap atom := by decide +kernel
theorem step27 : describe (atom 27) = (decay 27).flatMap atom := by decide +kernel
theorem step28 : describe (atom 28) = (decay 28).flatMap atom := by decide +kernel
theorem step29 : describe (atom 29) = (decay 29).flatMap atom := by decide +kernel
theorem step30 : describe (atom 30) = (decay 30).flatMap atom := by decide +kernel
theorem step31 : describe (atom 31) = (decay 31).flatMap atom := by decide +kernel
theorem step32 : describe (atom 32) = (decay 32).flatMap atom := by decide +kernel
theorem step33 : describe (atom 33) = (decay 33).flatMap atom := by decide +kernel
theorem step34 : describe (atom 34) = (decay 34).flatMap atom := by decide +kernel
theorem step35 : describe (atom 35) = (decay 35).flatMap atom := by decide +kernel
theorem step36 : describe (atom 36) = (decay 36).flatMap atom := by decide +kernel
theorem step37 : describe (atom 37) = (decay 37).flatMap atom := by decide +kernel
theorem step38 : describe (atom 38) = (decay 38).flatMap atom := by decide +kernel
theorem step39 : describe (atom 39) = (decay 39).flatMap atom := by decide +kernel
theorem step40 : describe (atom 40) = (decay 40).flatMap atom := by decide +kernel
theorem step41 : describe (atom 41) = (decay 41).flatMap atom := by decide +kernel
theorem step42 : describe (atom 42) = (decay 42).flatMap atom := by decide +kernel
theorem step43 : describe (atom 43) = (decay 43).flatMap atom := by decide +kernel
theorem step44 : describe (atom 44) = (decay 44).flatMap atom := by decide +kernel
theorem step45 : describe (atom 45) = (decay 45).flatMap atom := by decide +kernel
theorem step46 : describe (atom 46) = (decay 46).flatMap atom := by decide +kernel
theorem step47 : describe (atom 47) = (decay 47).flatMap atom := by decide +kernel
theorem step48 : describe (atom 48) = (decay 48).flatMap atom := by decide +kernel
theorem step49 : describe (atom 49) = (decay 49).flatMap atom := by decide +kernel
theorem step50 : describe (atom 50) = (decay 50).flatMap atom := by decide +kernel
theorem step51 : describe (atom 51) = (decay 51).flatMap atom := by decide +kernel
theorem step52 : describe (atom 52) = (decay 52).flatMap atom := by decide +kernel
theorem step53 : describe (atom 53) = (decay 53).flatMap atom := by decide +kernel
theorem step54 : describe (atom 54) = (decay 54).flatMap atom := by decide +kernel
theorem step55 : describe (atom 55) = (decay 55).flatMap atom := by decide +kernel
theorem step56 : describe (atom 56) = (decay 56).flatMap atom := by decide +kernel
theorem step57 : describe (atom 57) = (decay 57).flatMap atom := by decide +kernel
theorem step58 : describe (atom 58) = (decay 58).flatMap atom := by decide +kernel
theorem step59 : describe (atom 59) = (decay 59).flatMap atom := by decide +kernel
theorem step60 : describe (atom 60) = (decay 60).flatMap atom := by decide +kernel
theorem step61 : describe (atom 61) = (decay 61).flatMap atom := by decide +kernel
theorem step62 : describe (atom 62) = (decay 62).flatMap atom := by decide +kernel
theorem step63 : describe (atom 63) = (decay 63).flatMap atom := by decide +kernel
theorem step64 : describe (atom 64) = (decay 64).flatMap atom := by decide +kernel
theorem step65 : describe (atom 65) = (decay 65).flatMap atom := by decide +kernel
theorem step66 : describe (atom 66) = (decay 66).flatMap atom := by decide +kernel
theorem step67 : describe (atom 67) = (decay 67).flatMap atom := by decide +kernel
theorem step68 : describe (atom 68) = (decay 68).flatMap atom := by decide +kernel
theorem step69 : describe (atom 69) = (decay 69).flatMap atom := by decide +kernel
theorem step70 : describe (atom 70) = (decay 70).flatMap atom := by decide +kernel
theorem step71 : describe (atom 71) = (decay 71).flatMap atom := by decide +kernel
theorem step72 : describe (atom 72) = (decay 72).flatMap atom := by decide +kernel
theorem step73 : describe (atom 73) = (decay 73).flatMap atom := by decide +kernel
theorem step74 : describe (atom 74) = (decay 74).flatMap atom := by decide +kernel
theorem step75 : describe (atom 75) = (decay 75).flatMap atom := by decide +kernel
theorem step76 : describe (atom 76) = (decay 76).flatMap atom := by decide +kernel
theorem step77 : describe (atom 77) = (decay 77).flatMap atom := by decide +kernel
theorem step78 : describe (atom 78) = (decay 78).flatMap atom := by decide +kernel
theorem step79 : describe (atom 79) = (decay 79).flatMap atom := by decide +kernel
theorem step80 : describe (atom 80) = (decay 80).flatMap atom := by decide +kernel
theorem step81 : describe (atom 81) = (decay 81).flatMap atom := by decide +kernel
theorem step82 : describe (atom 82) = (decay 82).flatMap atom := by decide +kernel
theorem step83 : describe (atom 83) = (decay 83).flatMap atom := by decide +kernel
theorem step84 : describe (atom 84) = (decay 84).flatMap atom := by decide +kernel
theorem step85 : describe (atom 85) = (decay 85).flatMap atom := by decide +kernel
theorem step86 : describe (atom 86) = (decay 86).flatMap atom := by decide +kernel
theorem step87 : describe (atom 87) = (decay 87).flatMap atom := by decide +kernel
theorem step88 : describe (atom 88) = (decay 88).flatMap atom := by decide +kernel
theorem step89 : describe (atom 89) = (decay 89).flatMap atom := by decide +kernel
theorem step90 : describe (atom 90) = (decay 90).flatMap atom := by decide +kernel
theorem step91 : describe (atom 91) = (decay 91).flatMap atom := by decide +kernel
theorem atom_step (i : ℕ) (h : i < 92) : describe (atom i) = (decay i).flatMap atom := by
  interval_cases i <;> first | exact step0 | exact step1 | exact step2 | exact step3 | exact step4 | exact step5 | exact step6 | exact step7 | exact step8 | exact step9 | exact step10 | exact step11 | exact step12 | exact step13 | exact step14 | exact step15 | exact step16 | exact step17 | exact step18 | exact step19 | exact step20 | exact step21 | exact step22 | exact step23 | exact step24 | exact step25 | exact step26 | exact step27 | exact step28 | exact step29 | exact step30 | exact step31 | exact step32 | exact step33 | exact step34 | exact step35 | exact step36 | exact step37 | exact step38 | exact step39 | exact step40 | exact step41 | exact step42 | exact step43 | exact step44 | exact step45 | exact step46 | exact step47 | exact step48 | exact step49 | exact step50 | exact step51 | exact step52 | exact step53 | exact step54 | exact step55 | exact step56 | exact step57 | exact step58 | exact step59 | exact step60 | exact step61 | exact step62 | exact step63 | exact step64 | exact step65 | exact step66 | exact step67 | exact step68 | exact step69 | exact step70 | exact step71 | exact step72 | exact step73 | exact step74 | exact step75 | exact step76 | exact step77 | exact step78 | exact step79 | exact step80 | exact step81 | exact step82 | exact step83 | exact step84 | exact step85 | exact step86 | exact step87 | exact step88 | exact step89 | exact step90 | exact step91
end OMA.S_oeis_a005150
