import Residual
namespace OMA.S_oeis_a005150
def qList (x : ℝ) : List ℤ → List ℝ
  | [] => []
  | _::p => heval x p :: qList x p
def dotS (h : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c::l, n => c*h n + dotS h l (n+1)
theorem dotQ (h : ℕ → ℝ) (x : ℝ) (p : List ℤ) (n : ℕ) : dotS h (qList x p) n = applyQ x h p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [qList, dotS, applyQ, ih]
theorem dotZ (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : dotS h (p.map (Int.cast : ℤ → ℝ)) n = evalS h p n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [dotS, evalS, ih]
def diffC (u v : List ℝ) := List.zipWith (fun a b => a-3372*b) u v
theorem diffC_eval (h : ℕ → ℝ) (u v : List ℝ) (he : u.length = v.length) (n : ℕ) : dotS h (diffC u v) n = dotS h u n - 3372*dotS h v n := by
  induction u generalizing v n with
  | nil =>
    obtain rfl : v=[] := by simpa using he.symm
    simp [diffC,dotS]
  | cons a u ih => cases v with
    | nil => simp at he
    | cons b v => change (a-3372*b)*h n + dotS h (diffC u v) (n+1) = _; rw [ih _ (by simpa using he)]; simp [dotS]; ring
def padded := remP ++ [0]
def ec (x : ℝ) := diffC (padded.map Int.cast) (qList x coeff73)
theorem q_len (x : ℝ) (p : List ℤ) : (qList x p).length = p.length := by induction p <;> simp_all [qList]
theorem pad_eval (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h (p++[0]) n = evalS h p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons a p ih => simp [evalS,ih]
theorem ec_rule (x : ℝ) (e : ℕ → ℝ) (hp : ∀ n, evalS e coeff73 n = 0) (hq : ∀ n, applyQ x e coeff73 n = 0) (n : ℕ) : e (n+100) = dotS e (ec x) n := by
  rw [ec, diffC_eval, dotQ, dotZ, hq, mul_zero, sub_zero, padded, pad_eval, reduce_time e hp]
  rw [List.length_map,q_len]; decide +kernel

end OMA.S_oeis_a005150
