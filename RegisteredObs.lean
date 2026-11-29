import Changes
namespace OMA.S_oeis_a005150
theorem ids_ne_nil (n : ℕ) : ids n ≠ [] := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ih
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (decay_info a (ids_good n a ha)).2.2
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a,ha,hb⟩ : b ∈ (ids n).flatMap decay)
theorem dc_obs (n : ℕ) : obs (weight digitsD) startV n = (DC (a (25+n)) : ℤ) + 1 := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (ids_ne_nil (n+17))
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (alphabet a (ids_good _ a ha)).1
  have hn := List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a,ha,hd⟩ : d ∈ (ids (n+17)).flatMap atom)
  have hh := ids_digits (n+17); rw [show 8+(n+17)=25+n by omega] at hh
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_d _ (ids_good _) (ids_chain _)]
  rw [nr, if_neg (by simpa using hn), ← hh, List.reverse_reverse]; rfl

end OMA.S_oeis_a005150
