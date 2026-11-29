import ChainWords
namespace OMA.S_oeis_a005150
theorem alphabet_check : (List.range 92).all (fun i => !(atom i).isEmpty && (atom i).all (fun d => 0 < d && d < 4)) = true := by decide +kernel
theorem alphabet (i : ℕ) (hi : i<92) : atom i ≠ [] ∧ ∀ d ∈ atom i, 0 < d ∧ d < 4 := by
  simpa [List.all_eq_true] using List.all_eq_true.mp alphabet_check i (List.mem_range.mpr hi)
theorem describe_word : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → describe (l.flatMap atom) = (l.flatMap decay).flatMap atom
  | [], _, _ => rfl
  | [i], hg, _ => by simpa using atom_step i (hg i (by simp))
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have hn := (alphabet j hj).1
    have h : (atom i).getLast? ≠ ((j::l).flatMap atom).head? := by
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hn]; exact (bound_info hi hj hij).1
    rw [List.flatMap_cons, describe_sep _ _ h, atom_step i hi, describe_word (j::l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    simp [List.flatMap_cons]
theorem word_digit {l : List ℕ} (hg : GoodIDs l) {d : ℕ} (hd : d ∈ l.flatMap atom) : 0<d ∧ d<4 := by
  obtain ⟨i,hi,hd⟩ := List.mem_flatMap.mp hd; exact (alphabet i (hg i hi)).2 d hd
theorem ids_digits (n : ℕ) : (Nat.digits 10 (a (8+n))).reverse = (ids n).flatMap atom := by
  induction n with
  | zero => exact seed8
  | succ n ih =>
    have ha : a (8+(n+1)) = say (a (8+n)) := by
      unfold a; rw [show 8+(n+1)-1 = (8+n-1)+1 by omega, Function.iterate_succ_apply']
    rw [ha, say, ih, describe_word _ (ids_good n) (ids_chain n)]
    change (Nat.digits 10 (Nat.ofDigits 10 ((ids (n+1)).flatMap atom).reverse)).reverse = _
    rw [Nat.digits_ofDigits, List.reverse_reverse]
    · decide
    · intro d hd; have hh := word_digit (ids_good _) (List.mem_reverse.mp hd); omega
    · intro h hz
      have hm := List.getLast_mem h
      have hh := word_digit (ids_good _) (List.mem_reverse.mp hm); omega

end OMA.S_oeis_a005150
