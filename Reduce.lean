import Synthetic
namespace OMA.S_oeis_a005150
def plusP : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::p, b::q => (a+b)::plusP p q
theorem plusP_eval (h : ℕ → ℝ) (p q : List ℤ) (n : ℕ) : evalS h (plusP p q) n = evalS h p n + evalS h q n := by
  induction p generalizing q n with
  | nil => simp [plusP, evalS]
  | cons a p ih => cases q with
    | nil => simp [plusP, evalS]
    | cons b q => simp [plusP, evalS, ih]; ring
theorem scaleP_eval (h : ℕ → ℝ) (a : ℤ) (p : List ℤ) (n : ℕ) : evalS h (p.map (a*·)) n = a * evalS h p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons c p ih => simp [evalS, ih]; ring
def timesP (p : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::q => plusP (p.map (a*·)) (0 :: timesP p q)
theorem timesP_zero (h : ℕ → ℝ) (p q : List ℤ) (hp : ∀ n, evalS h p n = 0) (n : ℕ) : evalS h (timesP p q) n = 0 := by
  induction q generalizing n with
  | nil => rfl
  | cons a q ih => simp [timesP, plusP_eval, scaleP_eval, evalS, hp, ih]
theorem powP_eval (h : ℕ → ℝ) (k n : ℕ) : evalS h (List.replicate k 0 ++ [1]) n = h (n+k) := by
  induction k generalizing n with
  | zero => simp [evalS]
  | succ k ih => rw [List.replicate_succ, List.cons_append,evalS,ih]; simp only [Int.cast_zero, zero_mul, zero_add]; congr 1 <;> omega
def remP : List ℤ := [-15618, -4083, -3252, 21030, 21166, 3300, -5242, -19664, 3230, 12730, 4617, -19879, -41158, -15938, 37176, 54316, 5316, -53065, -32764, 8553, 40363, 4808, -19530, -17595, 22947, 30436, 10416, 21008, -15260, -42612, -30196, -12756, -1947, 40165, 20057, -7589, 20008, -5658, -3968, -16348, -43654, 18801, 42579, 38012, -7234, -52373, -37377, -15768, 29514, 32910, 17497, 26455, -631, -23755, -39002, -27354, 12916, 27955, 18849, -1083, -8642, -6613, -5072, -3910, 2219, 9461, 9881, -258, -10553, -8068, -1022, 4429, 3372]
def quotP : List ℤ := [2603, 1982, 1533, 1166, 896, 689, 525, 401, 311, 236, 179, 142, 103, 83, 59, 49, 32, 28, 18, 15, 9, 9, 4, 4, 2, 2, 0, 1]
theorem reduce_check : plusP remP (timesP coeff73 quotP) = List.replicate 100 0 ++ [1] := by decide +kernel
theorem reduce_time (h : ℕ → ℝ) (hp : ∀ n, evalS h coeff73 n = 0) (n : ℕ) : h (n+100) = evalS h remP n := by rw [← powP_eval h 100 n, ← reduce_check, plusP_eval, timesP_zero _ _ _ hp, add_zero]

end OMA.S_oeis_a005150
