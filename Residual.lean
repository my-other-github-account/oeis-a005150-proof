import Interval
namespace OMA.S_oeis_a005150
def denomQ (x : ℝ) (p : List ℤ) := applyQ x (fun n => x^n) p 0
noncomputable def amplitude (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := applyQ x h p 0 / denomQ x p
theorem evalS_pow (x : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => x^n) p n = heval x p*x^n := by
  induction p generalizing n with
  | nil => simp [evalS,heval]
  | cons c p ih => simp only [evalS,heval,ih,pow_succ]; ring
theorem evalS_sub (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => h n - A*g n) p n = evalS h p n - A*evalS g p n := by
  induction p generalizing n with
  | nil => simp [evalS]
  | cons c p ih => simp only [evalS,ih]; ring
theorem applyQ_sub (x : ℝ) (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : applyQ x (fun n => h n - A*g n) p n = applyQ x h p n - A*applyQ x g p n := by
  induction p generalizing n with
  | nil => simp [applyQ]
  | cons c p ih => simp only [applyQ,ih]; ring
noncomputable def residual (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := fun n => h n - amplitude x p h * x^n
theorem residual_laws (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) (hx : heval x p = 0) (hd : denomQ x p ≠ 0) (hh : ∀ n, evalS h p n = 0) :
    (∀ n, evalS (residual x p h) p n = 0) ∧ (∀ n, applyQ x (residual x p h) p n = 0) := by
  have hz (n : ℕ) : evalS (residual x p h) p n = 0 := by
    unfold residual; rw [evalS_sub h (fun n => x^n), evalS_pow, hx, hh]; ring
  refine ⟨hz, fun n => ?_⟩; rw [projection_rule x _ p hx hz]; suffices H : applyQ x (residual x p h) p 0 = 0 by simp [H]
  unfold residual; rw [applyQ_sub x h (fun n => x^n)]
  change _ - (_ / denomQ x p) * denomQ x p = 0
  rw [div_mul_cancel₀ _ hd, sub_self]

end OMA.S_oeis_a005150
