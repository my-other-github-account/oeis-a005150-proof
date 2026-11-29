import Limits
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology
theorem solved :
    ∃ lam k L : ℝ,
      Filter.Tendsto (fun n : ℕ => (len (a (n + 1)) : ℝ) / (len (a n) : ℝ))
        Filter.atTop (nhds lam) ∧
      (1.021 : ℝ) ≤ k ∧ k < (1.022 : ℝ) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (DC (a n) : ℝ)) (fun n : ℕ => k * lam ^ n) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((c 2 (a n) : ℝ) + (c 3 (a n) : ℝ) - (c 1 (a n) : ℝ)) /
            ((c 1 (a n) : ℝ) + (c 2 (a n) : ℝ) + (c 3 (a n) : ℝ)))
        Filter.atTop (nhds L) ∧
      (0.005 : ℝ) ≤ L ∧ L < (0.015 : ℝ) := by
  obtain ⟨x,hx,hp⟩ := root_exists
  have hb : encl box x := hx
  have hx1 := xpos hb; have hx0 : 0 < x := by linarith
  obtain ⟨hk,hk',hL,hL'⟩ := bounds_final hb
  have hl0 : A x digitsL ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab0] : (0:ℝ)<(ab0.1:ℝ)) (amplitude0 hb).1)
  have hd0 : A x digitsD ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab1] : (0:ℝ)<(ab1.1:ℝ)) (amplitude1 hb).1)
  have hlen (n : ℕ) : signal digitsL n = (len (a (n+25)) : ℝ) := by
    change (obs (weight digitsL) startV n : ℝ) = _; rw [len_obs,Nat.add_comm 25 n]; norm_cast
  have hdc (n : ℕ) : signal digitsD n = (DC (a (n+25)) : ℝ)+1 := by
    change (obs (weight digitsD) startV n : ℝ) = _; rw [dc_obs,Nat.add_comm 25 n]; norm_cast
  have hc (d n : ℕ) : signal (digitsC d) n = (c d (a (n+25)) : ℝ) := by
    change (obs (weight (digitsC d)) startV n : ℝ) = _; rw [c_obs,Nat.add_comm 25 n]; norm_cast
  refine ⟨x,K x,Lval x,?_,hk,hk',?_,?_,hL,hL'⟩
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h := sigconv hb hp digitsL
    have H := (((tendsto_add_atTop_iff_nat 1).mpr h).div h hl0).mul_const x
    rw [div_self hl0,one_mul] at H
    apply H.congr; intro n
    simp only [Pi.div_apply,hlen,Nat.add_right_comm n 1 25,pow_succ]
    field_simp
  · apply Asymptotics.isEquivalent_of_tendsto_one; apply (tendsto_add_atTop_iff_nat 25).mp
    have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx1)
    have H := ((sigconv hb hp digitsD).sub hi).div_const (A x digitsD)
    rw [sub_zero,div_self hd0] at H
    apply H.congr; intro n
    simp only [Pi.sub_apply, Pi.div_apply, hdc, K, pow_add, inv_pow]; field_simp; ring
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h1 := sigconv hb hp (digitsC 1); have h2 := sigconv hb hp (digitsC 2); have h3 := sigconv hb hp (digitsC 3)
    have ha := (amplitude2 hb).1; have hbb := (amplitude3 hb).1; have hcc := (amplitude4 hb).1
    norm_num [ab2,ab3,ab4] at ha hbb hcc
    have H := ((h2.add h3).sub h1).div ((h1.add h2).add h3) (by linarith)
    apply H.congr; intro n
    simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,hc, ← add_div, ← sub_div]
    field_simp

end OMA.S_oeis_a005150
#print axioms OMA.S_oeis_a005150.solved
