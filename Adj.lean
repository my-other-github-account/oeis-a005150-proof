import Atoms
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def allowed : ℕ → ℕ → Bool
 | 0 => fun j => [14, 15, 16, 17, 18, 19, 64, 65, 66].contains j
 | 1 => fun j => [27, 28, 29, 64, 65, 66].contains j
 | 2 => fun j => [27, 28, 29, 64, 65, 66].contains j
 | 3 => fun j => [28, 64, 66].contains j
 | 4 => fun j => [29, 64, 65].contains j
 | 5 => fun j => [27, 65, 66].contains j
 | 6 => fun j => [28, 64, 66].contains j
 | 7 => fun j => [29, 64, 65].contains j
 | 8 => fun j => [27, 65, 66].contains j
 | 9 => fun j => [28, 52, 64, 66].contains j
 | 10 => fun j => [29, 52, 53, 64, 65, 85].contains j
 | 11 => fun j => [27, 53, 54, 65, 66].contains j
 | 12 => fun j => [28, 31, 52, 54, 55, 64, 66].contains j
 | 13 => fun j => [3, 20, 29, 31, 53, 55, 56, 64, 65, 67, 74].contains j
 | 14 => fun j => [21, 27, 56, 65, 68].contains j
 | 15 => fun j => [22, 28, 57, 66, 69].contains j
 | 16 => fun j => [23, 29, 58, 67, 70, 85].contains j
 | 17 => fun j => [24, 27, 40, 59, 71, 86].contains j
 | 18 => fun j => [1, 25, 28, 41, 60, 72, 87].contains j
 | 19 => fun j => [2, 26, 29, 42, 50, 73, 88].contains j
 | 20 => fun j => [60].contains j
 | 21 => fun j => [11].contains j
 | 22 => fun j => [12].contains j
 | 23 => fun j => [13].contains j
 | 24 => fun j => [3, 4, 21, 32, 54, 57, 65, 66, 75].contains j
 | 25 => fun j => [4, 5, 14, 22, 33, 44, 55, 58, 66, 76, 85].contains j
 | 26 => fun j => [5, 6, 14, 15, 23, 34, 45, 56, 59, 77, 86].contains j
 | 27 => fun j => [6, 15, 24].contains j
 | 28 => fun j => [7, 16, 25].contains j
 | 29 => fun j => [8, 17, 26].contains j
 | 30 => fun j => [9, 18].contains j
 | 31 => fun j => [10, 19].contains j
 | 32 => fun j => [86].contains j
 | 33 => fun j => [87].contains j
 | 34 => fun j => [88].contains j
 | 35 => fun j => [89].contains j
 | 36 => fun j => [90].contains j
 | 37 => fun j => [91].contains j
 | 38 => fun j => [0].contains j
 | 39 => fun j => [0].contains j
 | 40 => fun j => [0].contains j
 | 41 => fun j => [0].contains j
 | 42 => fun j => [0].contains j
 | 43 => fun j => [0].contains j
 | 44 => fun j => [0].contains j
 | 45 => fun j => [0].contains j
 | 46 => fun j => [0].contains j
 | 47 => fun j => [0].contains j
 | 48 => fun j => [0].contains j
 | 49 => fun j => [0].contains j
 | 50 => fun j => [0].contains j
 | 51 => fun j => [0].contains j
 | 52 => fun j => [0].contains j
 | 53 => fun j => [0].contains j
 | 54 => fun j => [0].contains j
 | 55 => fun j => [0].contains j
 | 56 => fun j => [0].contains j
 | 57 => fun j => [7, 15, 16, 35, 46, 78].contains j
 | 58 => fun j => [8, 16, 17, 36, 47, 79].contains j
 | 59 => fun j => [9, 17, 18, 37, 48, 80].contains j
 | 60 => fun j => [10, 18, 19, 38, 49, 81].contains j
 | 61 => fun j => [18].contains j
 | 62 => fun j => [19].contains j
 | 63 => fun j => [57, 60, 87].contains j
 | 64 => fun j => [11, 58, 61, 82, 88].contains j
 | 65 => fun j => [12, 59, 62, 83, 89].contains j
 | 66 => fun j => [13, 30, 43, 51, 60, 63, 84, 90].contains j
 | 67 => fun j => [19, 39].contains j
 | 68 => fun j => [46, 87].contains j
 | 69 => fun j => [47, 88].contains j
 | 70 => fun j => [48, 89].contains j
 | 71 => fun j => [49, 90].contains j
 | 72 => fun j => [0].contains j
 | 73 => fun j => [0].contains j
 | 74 => fun j => [0].contains j
 | 75 => fun j => [0].contains j
 | 76 => fun j => [0].contains j
 | 77 => fun j => [0].contains j
 | 78 => fun j => [0].contains j
 | 79 => fun j => [0].contains j
 | 80 => fun j => [0].contains j
 | 81 => fun j => [0].contains j
 | 82 => fun j => [0].contains j
 | 83 => fun j => [0].contains j
 | 84 => fun j => [0].contains j
 | 85 => fun j => [0].contains j
 | 86 => fun j => [0].contains j
 | 87 => fun j => [0].contains j
 | 88 => fun j => [0].contains j
 | 89 => fun j => [0].contains j
 | 90 => fun j => [0].contains j
 | 91 => fun j => [0].contains j
 | _ => fun _ => false
def chain : List ℕ → Bool
 | i :: j :: l => allowed i j && chain (j::l)
 | _ => true
theorem seed_chain : chain [71, 49] = true := by decide +kernel
theorem decay_chain_check : (List.range 92).all (fun i => chain (decay i) && (decay i).all (· < 92) && !(decay i).isEmpty) = true := by decide +kernel
theorem boundary_check : (List.range 92).all (fun i => (List.range 92).all (fun j => !(allowed i j) || ((atom i).getLast? != (atom j).head? && allowed ((decay i).getLast! ) ((decay j).head!)))) = true := by decide +kernel
end OMA.S_oeis_a005150
