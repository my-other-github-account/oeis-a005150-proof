import Mathlib
open scoped BigOperators
namespace OMA.S_oeis_a005150
/-- Finite weighted-remainder certificate implies a global geometric error bound. -/
theorem error_bound {b : ℕ} (E : Fin b → ℝ) (e : ℕ → ℝ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : ∑ i, |E i| * R ^ (i : ℕ) ≤ R ^ b)
    (hr : ∀ n, e (n+b) = ∑ i, E i * e (n+(i:ℕ)))
    (hi : ∀ i < b, |e i| ≤ C * R ^ i) : ∀ n, |e n| ≤ C * R ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < b
    · exact hi _ hn
    let t := n-b
    have ht : t+b=n := by dsimp [t]; omega
    rw [← ht, hr]
    calc
      _ ≤ ∑ i : Fin b, |E i * e (t+i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin b, (C*R^t) * (|E i| * R^(i:ℕ)) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        have hi' : t+(i:ℕ)<n := by have := i.isLt; omega
        calc
          _ ≤ |E i| * (C*R^(t+(i:ℕ))) := mul_le_mul_of_nonneg_left (ih _ hi') (abs_nonneg _)
          _ = _ := by rw [pow_add]; ring
      _ = (C*R^t) * ∑ i, |E i| * R^(i:ℕ) := (Finset.mul_sum ..).symm
      _ ≤ (C*R^t)*R^b := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [pow_add]; ring
end OMA.S_oeis_a005150
