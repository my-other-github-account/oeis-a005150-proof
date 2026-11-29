import RootCert
namespace OMA.S_oeis_a005150
def evalS (h : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | c::p,n => c*h n + evalS h p (n+1)
def applyQ (x : ℝ) (h : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | _::p,n => heval x p * h n + applyQ x h p (n+1)
theorem cast_evalS (h : ℕ → ℤ) (p : List ℤ) (n : ℕ) : evalS (fun j => (h j : ℝ)) p n = (scEval h p n : ℝ) := by
  induction p generalizing n with
  | nil => simp [evalS, scEval]
  | cons c p ih => simp [evalS, scEval, ih]
theorem div_id (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h p n - heval x p * h n = applyQ x h p (n+1) - x*applyQ x h p n := by
  induction p generalizing n with
  | nil => simp [applyQ, evalS, heval]
  | cons c p ih => simp only [evalS, heval, applyQ]; linarith only [ih (n+1)]
theorem projection_rule (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (hx : heval x p = 0) (hh : ∀ n, evalS h p n = 0) (n : ℕ) :
    applyQ x h p n = applyQ x h p 0 * x^n := by
  induction n with
  | zero => simp
  | succ n ih => have he := div_id x h p n; rw [hx, hh] at he; rw [pow_succ]; linear_combination x*ih - he

end OMA.S_oeis_a005150
