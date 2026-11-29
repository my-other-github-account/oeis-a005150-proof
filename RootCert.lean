import RegisteredObs
import ErrorBound
namespace OMA.S_oeis_a005150
def heval {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a::l => (a:R)+x*heval x l
theorem heval_coe (x : ℚ) (l : List ℤ) : heval (x : ℝ) l = (heval x l : ℚ) := by induction l <;> simp_all [heval]
theorem heval_cts (l : List ℤ) : Continuous (fun x : ℝ => heval x l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
def lb : ℚ := 1303577269034296 / 10^15
def ub : ℚ := 1303577269034297 / 10^15
theorem ep_lo : heval lb coeff73 < 0 := by decide +kernel
theorem ep_hi : 0 < heval ub coeff73 := by decide +kernel
theorem root_exists : ∃ x ∈ Set.Icc (lb : ℝ) (ub : ℝ), heval x coeff73 = 0 := by
  have hab : (lb:ℝ) ≤ ub := by exact_mod_cast (by decide +kernel : lb ≤ ub)
  apply intermediate_value_Icc hab (heval_cts coeff73).continuousOn
  rw [heval_coe, heval_coe]; exact ⟨by exact_mod_cast le_of_lt ep_lo, by exact_mod_cast le_of_lt ep_hi⟩

end OMA.S_oeis_a005150
