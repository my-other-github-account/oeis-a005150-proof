import Trace
namespace OMA.S_oeis_a005150
def ig (r : RI) : List RI → RI
  | [] => pt 0
  | a::l => iadd a (imul r (ig r l))
def realG (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::l => a+x*realG x l
theorem ig_sound {r : RI} {x : ℝ} (hx : encl r x) {l : List RI} {v : List ℝ} (hv : List.Forall₂ encl l v) : encl (ig r l) (realG x v) := by
  induction hv with
  | nil => simpa [ig,realG] using encl_pt 0
  | cons ha _ ih => exact encl_add ha (encl_mul hx ih)
theorem dot_geom (x : ℝ) (v : List ℝ) (n : ℕ) : dotS (fun n => x^n) v n = realG x v * x^n := by
  induction v generalizing n with
  | nil => simp [dotS,realG]
  | cons a l ih => simp only [dotS,realG,ih,pow_succ]; ring
theorem den_box {x : ℝ} (hx : encl box x) : encl (ig box QT.tail) (denomQ x coeff73) := by
  unfold denomQ; rw [← dotQ, dot_geom]; simpa using ig_sound hx (q_encl hx)
def entry (r : List ℤ) (j : ℕ) : ℤ := r[j]?.getD 0
def isum (j : ℕ) : List RI → List (List ℤ) → RI
  | a::l,r::rs => iadd (imul a (pt (entry r j))) (isum j l rs)
  | _,_ => pt 0
def moving (w : ℕ → ℤ) (v : Vect) (n : ℕ) : ℝ := weight w ((trans^n) v)
theorem dot_shift (w : ℕ → ℤ) (v : Vect) (l : List ℝ) (n : ℕ) : dotS (moving w (trans v)) l n = dotS (moving w v) l (n+1) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => rw [dotS,dotS,ih]; simp [moving,pow_succ,Module.End.mul_apply]
theorem project_samples {j : ℕ} {w : ℕ → ℤ} (hw : ws[j]? = some w) {l : List RI} {p : List ℝ} (hl : List.Forall₂ encl l p) (rs : List (List ℤ)) (v : Vect) (ht : traceOK rs v) (hn : rs.length = l.length) : encl (isum j l rs) (dotS (moving w v) p 0) := by
  induction hl generalizing rs v with
  | nil => cases rs <;> simpa [isum,dotS] using encl_pt 0
  | @cons a b l p ha _ ih =>
    cases rs with
    | nil => simp at hn
    | cons r rs =>
      obtain ⟨he,hh⟩ := ht
      have hv : entry r j = weight w v := by rw [entry, ← he, List.getElem?_map, hw]; rfl
      have hs : dotS (moving w (trans v)) p 0 = dotS (moving w v) p 1 := by
        -- shifting is proved by induction on coefficient list below
        apply dot_shift
      rw [isum,dotS, ← hs]
      apply encl_add _ (ih rs _ hh (by simpa using hn))
      have he' := encl_mul ha (encl_pt (entry r j : ℚ)); simpa [moving,hv] using he'

end OMA.S_oeis_a005150
