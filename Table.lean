import Global
namespace OMA.S_oeis_a005150
def inside (a b : RI) := decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2)
theorem widen {a b : RI} {z : ℝ} (ha : encl a z) (hb : inside a b = true) : encl b z := by
  obtain ⟨hl,hr⟩ := of_decide_eq_true hb
  exact ⟨(by exact_mod_cast hl : (b.1:ℝ) ≤ a.1).trans ha.1, ha.2.trans (by exact_mod_cast hr)⟩
def checkTab (root : RI) : List ℤ → List RI → Bool
  | [], [a] => inside (pt 0) a
  | c::cs, a::b::bs => inside (iadd (pt c) (imul root b)) a && checkTab root cs (b::bs)
  | _, _ => false
theorem tab_sound {x : ℝ} {r : RI} (hx : encl r x) : ∀ (p : List ℤ) (b : List RI), checkTab r p b = true → List.Forall₂ encl b (heval x p :: qList x p)
  | [], [a], h => .cons (widen (by simpa [heval] using encl_pt 0) h) .nil
  | c::cs, a::b::bs, h => by
    obtain ⟨hh,ht⟩ := (by simpa only [checkTab, Bool.and_eq_true] using h : inside _ _ = true ∧ checkTab _ _ _ = true)
    have ht' := tab_sound hx cs (b::bs) ht
    apply List.Forall₂.cons _ ht'
    apply widen _ hh; simpa [heval] using encl_add (encl_pt (c:ℚ)) (encl_mul hx (by cases ht'; assumption))

end OMA.S_oeis_a005150
