import Defs
namespace OMA.S_oeis_a005150
private def push (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1,d)]
  | (c,e)::r => if d=e then (c+1,e)::r else (1,d)::(c,e)::r
private theorem runs_cons' (d : ℕ) (l : List ℕ) : runs (d::l) = push d (runs l) := rfl
private theorem runs_first (d : ℕ) (l : List ℕ) : ∃ c r, runs (d::l)=(c,d)::r := by
  rw [runs_cons']; cases runs l with
  | nil => exact ⟨1,[],rfl⟩
  | cons p r => obtain ⟨c,e⟩ := p; by_cases h : d=e <;> simp [push,h]
private theorem push_append (d : ℕ) (p : ℕ × ℕ) (r s : List (ℕ × ℕ)) :
    push d ((p::r)++s) = push d (p::r) ++ s := by
  obtain ⟨c,e⟩ := p; by_cases h : d=e <;> simp [push,h]
theorem runs_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) : runs (l++r)=runs l++runs r := by
  induction l with
  | nil => simp [runs]
  | cons d l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons e r =>
        have hd : d ≠ e := by simpa using h
        obtain ⟨c,t,ht⟩ := runs_first e r
        change push d (runs (e::r)) = [(1,d)] ++ runs (e::r)
        rw [ht]; simp [push,hd]
    | cons e l =>
      have hh : (e::l).getLast? ≠ r.head? := by simpa using h
      obtain ⟨c,t,ht⟩ := runs_first e l
      change push d (runs ((e::l)++r)) = push d (runs (e::l)) ++ runs r
      rw [ih hh, ht, push_append]
theorem describe_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) :
    describe (l++r) = describe l ++ describe r := by simp [describe,runs_sep l r h]
end OMA.S_oeis_a005150
