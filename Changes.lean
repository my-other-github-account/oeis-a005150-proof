import Observables
namespace OMA.S_oeis_a005150
def diff (l : List ℕ) := (l.zip l.tail).countP (fun p => p.1 != p.2)
def nr (l : List ℕ) := diff l + (if l = [] then 0 else 1)
theorem nr_nil : nr [] = 0 := rfl
theorem nr_cons2 (a b : ℕ) (l : List ℕ) : nr (a::b::l) = nr (b::l) + (if a=b then 0 else 1) := by
  by_cases h : a=b <;> simp [nr, diff, List.zip_cons_cons, h, Nat.add_right_comm]
theorem nr_sep (a b : List ℕ) (h : a.getLast? ≠ b.head?) : nr (a++b) = nr a + nr b := by
  induction a with
  | nil => simp [nr_nil]
  | cons u a ih =>
    cases a with
    | nil => cases b with
      | nil => simp [nr_nil]
      | cons w b =>
        have hw : u ≠ w := by simpa using h
        change nr (u::w::b) = 1 + nr (w::b)
        simp [nr_cons2, hw, Nat.add_comm]
    | cons w a =>
      have ih' := ih (by simpa using h)
      change nr (u::w::(a++b)) = nr (u::w::a) + nr b
      rw [nr_cons2, nr_cons2]; change nr (w::(a++b)) = _ at ih'
      omega
def digitsD (i : ℕ) : ℤ := nr (atom i).reverse
theorem sum_d : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.map digitsD).sum = (nr (l.flatMap atom).reverse : ℤ)
  | [], _, _ => by simp [nr_nil]
  | [i], _, _ => by simp [digitsD]
  | i::j::l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp)
    have h : ((j::l).flatMap atom).reverse.getLast? ≠ (atom i).reverse.head? := by
      rw [List.getLast?_reverse, List.head?_reverse, List.flatMap_cons, List.head?_append_of_ne_nil _ (alphabet j hj).1]
      exact Ne.symm (bound_info hi hj hij).1
    rw [List.map_cons, List.sum_cons, sum_d _ (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    change _ = (nr ((atom i ++ (j::l).flatMap atom).reverse) : ℤ)
    rw [List.reverse_append, nr_sep _ _ h]; simp [digitsD, add_comm]

end OMA.S_oeis_a005150
