import Amplitudes
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
noncomputable abbrev K (x : ℝ) := A x digitsD / x^25
noncomputable abbrev Lval (x : ℝ) := (A x (digitsC 2) + A x (digitsC 3) - A x (digitsC 1)) / (A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3))
theorem xpos {x : ℝ} (hx : encl box x) : 1 < x := lt_of_lt_of_le (by norm_num [box,lb] : (1:ℝ)<(box.1:ℝ)) hx.1
theorem sigconv {x : ℝ} (hx : encl box x) (hp : heval x coeff73=0) (w : ℕ → ℤ) : Tendsto (fun n => signal w n / x^n) atTop (𝓝 (A x w)) := by
  apply conv x hx hp
  · exact ne_of_gt (lt_of_lt_of_le (by norm_num [dbox] : (0:ℝ)<(dbox.1:ℝ)) (d_encl hx).1)
  · intro n; change evalS (fun i => (obs (weight w) startV i : ℝ)) coeff73 n = 0; rw [cast_evalS,scalar_recurrence]; norm_num
theorem bounds_final {x : ℝ} (hx : encl box x) : 1.021 ≤ K x ∧ K x < 1.022 ∧ 0.005 ≤ Lval x ∧ Lval x < 0.015 := by
  have hD := amplitude1 hx; have h1 := amplitude2 hx; have h2 := amplitude3 hx; have h3 := amplitude4 hx
  norm_num [encl, ab1, ab2, ab3, ab4] at hD h1 h2 h3
  have hxp : 0<x := (xpos hx).le.trans_lt' zero_lt_one
  have lo : (755821/1000:ℝ) ≤ x^25 := by
    apply le_trans _ (pow_le_pow_left₀ (a:=(box.1:ℝ)) (by norm_num [box,lb]) hx.1 25)
    change (755821/1000:ℝ) ≤ (box.1:ℝ)^25
    norm_num [box,lb,ub]
  have hi : x^25 ≤ (755823/1000:ℝ) := by
    apply le_trans (pow_le_pow_left₀ hxp.le hx.2 25) _
    change (box.2:ℝ)^25 ≤ (755823/1000:ℝ)
    norm_num [box,lb,ub]
  have hS : 0 < A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3) := by linarith
  unfold K Lval; rw [le_div_iff₀ (pow_pos hxp 25),div_lt_iff₀ (pow_pos hxp 25),le_div_iff₀ hS,div_lt_iff₀ hS]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end OMA.S_oeis_a005150
