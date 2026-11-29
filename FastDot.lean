import Converge
namespace OMA.S_oeis_a005150
def dotI : List ℤ → List ℤ → ℤ
  | a::p,b::q => a*b+dotI p q
  | _,_ => 0
theorem dotI_range (f : ℕ → ℤ) (v : List ℤ) (n : ℕ) (hf : n=v.length) : dotI ((List.range n).map f) v = ∑ i ∈ Finset.range n, f i * liftV v i := by
  induction v generalizing f n with
  | nil => subst n; simp [dotI]
  | cons b q ih => subst n; simp only [List.length_cons, List.range_succ_eq_map, List.map_cons,List.map_map,dotI,Finset.sum_range_succ']
                   rw [ih _ _ rfl]; simp [liftV,add_comm,Function.comp_def]
def wd (f : ℕ → ℤ) := (List.range 92).map f
theorem dotI_weight (w : ℕ → ℤ) (v : List ℤ) (hv : v.length=92) : dotI (wd w) v = weight w (liftV v) := by rw [weight_at, wd, dotI_range _ _ _ hv.symm]

end OMA.S_oeis_a005150
