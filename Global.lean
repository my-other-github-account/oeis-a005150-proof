import Coefficients
namespace OMA.S_oeis_a005150
def normC (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::p => |a|+r*normC r p
theorem dot_bound (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (e : ℕ → ℝ) (p : List ℝ) (n : ℕ) (hh : ∀ j < p.length, |e (n+j)| ≤ C*r^(n+j)) : |dotS e p n| ≤ C*r^n*normC r p := by
  induction p generalizing n with
  | nil => simp [dotS,normC]
  | cons a p ih =>
    have h := hh 0 (by simp); simp only [Nat.add_zero] at h
    have ht := ih (n+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh (j+1) (by simpa using hj))
    simp only [dotS,normC]
    calc
      _ ≤ |a*e n| + |dotS e p (n+1)| := abs_add_le ..
      _ ≤ |a| *(C*r^n)+C*r^(n+1)*normC r p := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ht
      _ = _ := by rw [pow_succ]; ring
theorem global_bound (r : ℝ) (hr : 0 < r) (e : ℕ → ℝ) (p : List ℝ) (hlen : p.length ≤ 100) (hn : normC r p ≤ r^100) (he : ∀ n, e (n+100) = dotS e p n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |e n| ≤ C*r^n := by
  let C := ∑ i ∈ Finset.range 100, |e i| / r^i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 100
    · apply (div_le_iff₀ (pow_pos hr n)).mp
      exact Finset.single_le_sum (f := fun i => |e i| / r^i) (fun i _ => by positivity) (Finset.mem_range.mpr h)
    · let t := n-100
      have ht : t+100=n := by dsimp [t]; omega
      rw [← ht, he]; apply (dot_bound r C hr.le hC e p t (fun j hj => ih _ (by omega))).trans
      rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by positivity)

end OMA.S_oeis_a005150
