import Project
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def dbox : RI := (96337436,96337437)
theorem d_ok : inside (ig box QT.tail) dbox = true := by decide +kernel
theorem d_encl {x : ℝ} (hx : encl box x) : encl dbox (denomQ x coeff73) := widen (den_box hx) d_ok
def invD : RI := (1/dbox.2,1/dbox.1)
theorem inv_sound {x : ℝ} (hx : encl box x) : encl invD (denomQ x coeff73)⁻¹ := by
  obtain ⟨h1,h2⟩ := d_encl hx
  have hp : (0:ℝ) < (dbox.1:ℝ) := by norm_num [dbox]
  have hq := hp.trans_le h1
  simpa [encl,invD,one_div] using And.intro (inv_anti₀ hq h2) (inv_anti₀ hp h1)
abbrev signal (w : ℕ → ℤ) := moving w (liftV startV)
noncomputable abbrev A (x : ℝ) (w : ℕ → ℤ) := amplitude x coeff73 (signal w)
theorem A_box {x : ℝ} (hx : encl box x) {j : ℕ} {w : ℕ → ℤ} (hj : ws[j]? = some w) : encl (imul (isum j QT.tail rows0) invD) (A x w) := by
  have H := project_samples hj (q_encl hx) rows0 _ trace0 (by decide +kernel)
  rw [dotQ] at H
  simpa [A,amplitude,signal,div_eq_mul_inv,V0] using encl_mul H (inv_sound hx)
def ab0 : RI := (1184056/1000,1184057/1000)
theorem ac0 : inside (imul (isum 0 QT.tail rows0) invD) ab0 = true := by decide +kernel
theorem amplitude0 {x : ℝ} (hx : encl box x) : encl ab0 (A x (digitsL)) := widen (A_box hx (j:=0) rfl) ac0
def ab1 : RI := (771754/1000,771755/1000)
theorem ac1 : inside (imul (isum 1 QT.tail rows0) invD) ab1 = true := by decide +kernel
theorem amplitude1 {x : ℝ} (hx : encl box x) : encl ab1 (A x (digitsD)) := widen (A_box hx (j:=1) rfl) ac1
def ab2 : RI := (586191/1000,586192/1000)
theorem ac2 : inside (imul (isum 2 QT.tail rows0) invD) ab2 = true := by decide +kernel
theorem amplitude2 {x : ℝ} (hx : encl box x) : encl ab2 (A x (digitsC 1)) := widen (A_box hx (j:=2) rfl) ac2
def ab3 : RI := (379354/1000,379356/1000)
theorem ac3 : inside (imul (isum 3 QT.tail rows0) invD) ab3 = true := by decide +kernel
theorem amplitude3 {x : ℝ} (hx : encl box x) : encl ab3 (A x (digitsC 2)) := widen (A_box hx (j:=3) rfl) ac3
def ab4 : RI := (218509/1000,218510/1000)
theorem ac4 : inside (imul (isum 4 QT.tail rows0) invD) ab4 = true := by decide +kernel
theorem amplitude4 {x : ℝ} (hx : encl box x) : encl ab4 (A x (digitsC 3)) := widen (A_box hx (j:=4) rfl) ac4

end OMA.S_oeis_a005150
