import SeedVector
namespace OMA.S_oeis_a005150
abbrev Vect := ℕ → ℤ
def liftV (v : List ℤ) : Vect := fun i => v[i]?.getD 0
def trans : Vect →ₗ[ℤ] Vect where
  toFun f i := (((pars[i]?.getD []).map f)).sum
  map_add' f g := by
    funext i; change (((pars[i]?.getD []).map (fun j => f j + g j))).sum = ((pars[i]?.getD []).map f).sum + ((pars[i]?.getD []).map g).sum
    induction pars[i]?.getD [] with
    | nil => simp
    | cons j l ih => simp_all [add_add_add_comm]
  map_smul' a f := by
    funext i; change (((pars[i]?.getD []).map (fun j => a * f j))).sum = a * ((pars[i]?.getD []).map f).sum
    induction pars[i]?.getD [] with
    | nil => simp
    | cons j l ih => simp_all [mul_add]
theorem lift_step (v : List ℤ) : liftV (stepV v) = trans (liftV v) := by
  funext i; simp only [liftV, stepV, List.getElem?_map, trans, LinearMap.coe_mk, AddHom.coe_mk]
  cases pars[i]? with
  | none => simp
  | some l => simp [getElem!_def, Option.getD]; rfl
theorem lift_plus (c : ℤ) (v : List ℤ) : liftV (plusV c v) = trans (liftV v) + c • liftV startV := by
  rw [← lift_step]; funext i
  change ((List.zipWith _ (stepV v) startV)[i]?).getD 0 = ((stepV v)[i]?).getD 0 + c * (startV[i]?).getD 0
  have hl : (stepV v).length = startV.length := by simp only [stepV, List.length_map]; decide
  by_cases h : i < (stepV v).length
  · have h' : i < startV.length := hl ▸ h
    simp [List.getElem?_zipWith, List.getElem?_eq_getElem, h, h']
  · have h' : ¬ i < startV.length := hl ▸ h
    simp [List.getElem?_zipWith, List.getElem?_eq_none, Nat.le_of_not_gt h, Nat.le_of_not_gt h']

end OMA.S_oeis_a005150
