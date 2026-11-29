import Rec
import Counts
import Separated
namespace OMA.S_oeis_a005150
def ids : ℕ → List ℕ
  | 0 => seedList
  | n+1 => (ids n).flatMap decay
abbrev GoodIDs (l : List ℕ) := ∀ i ∈ l, i<92
theorem decay_info (i : ℕ) (hi : i<92) : chain (decay i) = true ∧ GoodIDs (decay i) ∧ decay i ≠ [] := by
  have h := List.all_eq_true.mp decay_chain_check i (List.mem_range.mpr hi)
  simpa [and_assoc, List.all_eq_true, GoodIDs] using h
theorem ids_good (n : ℕ) : GoodIDs (ids n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro i hi; obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi; exact (decay_info j (ih j hj)).2.1 i h
theorem ids_cv (n : ℕ) : cv (ids n) = (trans^n) (cv seedList) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ids, cv_decay _ (ids_good n), ih, pow_succ']; rfl
theorem lift_iter (v : List ℤ) (n : ℕ) : liftV (stepV^[n] v) = (trans^n) (liftV v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', lift_step, ih, pow_succ']; rfl
theorem ids_from25 (n : ℕ) : cv (ids (n+17)) = (trans^n) (liftV startV) := by
  rw [ids_cv, pow_add, Module.End.mul_apply, ← seed_advance, lift_iter]

end OMA.S_oeis_a005150
