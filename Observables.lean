import DigitWords
namespace OMA.S_oeis_a005150
def weight (w : ℕ → ℤ) : Vect →ₗ[ℤ] ℤ := ∑ i ∈ Finset.range 92, w i • LinearMap.proj i
theorem weight_at (w : ℕ → ℤ) (v : Vect) : weight w v = ∑ i ∈ Finset.range 92, w i * v i := by simp [weight, LinearMap.sum_apply]
theorem weight_cv (w : ℕ → ℤ) (l : List ℕ) (hg : GoodIDs l) : weight w (cv l) = (l.map w).sum := by
  induction l with
  | nil => simp [cv_nil]
  | cons a l ih =>
    have h := hg a (by simp); have h' := ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    rw [show a::l = [a]++l by rfl, cv_app, map_add, h']; change _ + _ = w a + _; congr 1
    rw [weight_at]; trans w a * cv [a] a
    · apply Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr h)
      intro b hb hba; simp [cv_at, hba, Ne.symm hba]
    · simp [cv_at, h]
def digitsL (i : ℕ) : ℤ := (atom i).length
def digitsC (d i : ℕ) : ℤ := (atom i).count d
theorem sum_len (l : List ℕ) : (l.map digitsL).sum = ((l.flatMap atom).length : ℤ) := by induction l <;> simp_all [digitsL]
theorem sum_c (d : ℕ) (l : List ℕ) : (l.map (digitsC d)).sum = ((l.flatMap atom).count d : ℤ) := by induction l <;> simp_all [digitsC,List.count_append]
theorem len_obs (n : ℕ) : obs (weight digitsL) startV n = (len (a (25+n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_len, ← ids_digits, List.length_reverse]; rw [show 8+(n+17)=25+n by omega]; rfl
theorem c_obs (d n : ℕ) : obs (weight (digitsC d)) startV n = (c d (a (25+n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_c, ← ids_digits, List.count_reverse]; rw [show 8+(n+17)=25+n by omega]; rfl

end OMA.S_oeis_a005150
