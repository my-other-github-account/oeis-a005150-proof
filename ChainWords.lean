import Words
namespace OMA.S_oeis_a005150
abbrev Rel (i j : ℕ) := allowed i j = true
theorem chain_iff : ∀ l : List ℕ, chain l = true ↔ l.IsChain Rel
  | [] => by simp [chain]
  | [_] => by simp [chain]
  | i::j::l => by rw [chain, Bool.and_eq_true, chain_iff (j::l), List.isChain_cons_cons]
theorem bound_info {i j : ℕ} (hi : i<92) (hj : j<92) (h : Rel i j) :
    (atom i).getLast? ≠ (atom j).head? ∧ Rel (decay i).getLast! (decay j).head! := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp boundary_check i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simpa [Rel, h] using H
theorem keep_chain : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.flatMap decay).IsChain Rel
  | [], _, _ => by simp
  | [i], hg, _ => by simpa using (chain_iff _).1 (decay_info i (hg i (by simp))).1
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have hdi := (decay_info i hi).2.2; have hdj := (decay_info j hj).2.2
    rw [List.flatMap_cons]; apply List.IsChain.append ((chain_iff _).mp (decay_info i hi).1) (keep_chain (j::l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht)
    intro x hx y hy
    have hb := (bound_info hi hj hij).2
    simp [List.flatMap_cons, hdj] at hy
    cases ei : decay i with
    | nil => contradiction
    | cons u us =>
      cases ej : decay j with
      | nil => contradiction
      | cons v vs => simp_all [List.getLast?_eq_some_getLast, List.getLast!] <;> assumption
theorem ids_chain (n : ℕ) : (ids n).IsChain Rel := by
  induction n with
  | zero => exact (chain_iff _).mp seed_chain
  | succ n ih => exact keep_chain _ (ids_good n) ih

end OMA.S_oeis_a005150
