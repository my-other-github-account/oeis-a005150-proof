import NormCert
namespace OMA.S_oeis_a005150
theorem conv (x : ℝ) (hx : encl box x) (hp : heval x coeff73 = 0) (hd : denomQ x coeff73 ≠ 0) (h : ℕ → ℝ) (hh : ∀ n, evalS h coeff73 n = 0) : Filter.Tendsto (fun n => h n / x^n) Filter.atTop (nhds (amplitude x coeff73 h)) := by
  have hr : (0:ℝ) < rate := by norm_num [rate]
  have hxr : (rate:ℝ) < x := lt_of_lt_of_le (by norm_num [box, lb,rate] : (rate:ℝ) < (box.1:ℝ)) hx.1
  have hxp := hr.trans hxr
  obtain ⟨h1,h2⟩ := residual_laws x coeff73 h hp hd hh
  have hl : (ec x).length ≤ 100 := by simp only [ec,diffC,List.length_zipWith,List.length_map,q_len]; decide +kernel
  obtain ⟨C,hC,hb⟩ := global_bound rate hr _ _ hl (rate_bound hx) (ec_rule x _ h1 h2)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hxp.le) ((div_lt_one hxp).mpr hxr)
  apply Metric.tendsto_atTop.mpr; intro ε hε
  have ht' : Filter.Tendsto (fun n : ℕ => C*((rate:ℝ)/x)^n) Filter.atTop (nhds 0) := by simpa using ht.const_mul C
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht'.eventually_lt_const hε)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  have he : h n / x^n - amplitude x coeff73 h = residual x coeff73 h n / x^n := by unfold residual; field_simp
  rw [he, abs_div, abs_of_pos (pow_pos hxp n)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hb n) (pow_pos hxp n).le)
  simpa [div_pow, mul_div_assoc] using hN n hn

end OMA.S_oeis_a005150
