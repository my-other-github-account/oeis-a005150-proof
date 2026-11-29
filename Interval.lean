import Reduce
namespace OMA.S_oeis_a005150
abbrev RI := ℚ × ℚ
def encl (a : RI) (x : ℝ) := (a.1:ℝ) ≤ x ∧ x ≤ (a.2:ℝ)
def pt (a : ℚ) : RI := (a,a)
def iadd (a b : RI) : RI := (a.1+b.1,a.2+b.2)
def imul (a b : RI) : RI :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
theorem encl_pt (a : ℚ) : encl (pt a) (a:ℝ) := ⟨le_rfl, le_rfl⟩
theorem encl_add {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (iadd a b) (x+y) := by
  obtain ⟨ha,hb⟩ := h; obtain ⟨hc,hd⟩ := k; simp only [encl,iadd,Rat.cast_add]; constructor <;> linarith
theorem encl_mul {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (imul a b) (x*y) := by
  obtain ⟨ha,hb⟩ := h; obtain ⟨hc,hd⟩ := k
  simp only [encl, imul, Rat.cast_min, Rat.cast_max, Rat.cast_mul, min_le_iff, le_max_iff]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · constructor
    · by_cases hc' : 0 ≤ (b.1:ℝ)
      · exact Or.inl (Or.inl (mul_le_mul ha hc hc' hx))
      · exact Or.inr (Or.inl (le_trans (mul_nonpos_of_nonneg_of_nonpos (hx.trans hb) (le_of_not_ge hc')) (mul_nonneg hx hy)))
    · exact Or.inr (Or.inr (mul_le_mul hb hd hy (hx.trans hb)))
  · constructor
    · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_right hb (hc.trans hy)) (mul_le_mul_of_nonneg_left hc hx)))
    · by_cases hd' : (b.2:ℝ) ≤ 0
      · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonneg_left hd hx) (mul_le_mul_of_nonpos_right ha hd')))
      · exact Or.inr (Or.inr (le_trans (mul_nonpos_of_nonneg_of_nonpos hx hy) (mul_nonneg (hx.trans hb) (le_of_not_ge hd'))))
  · constructor
    · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonpos_left hd (ha.trans hx)) (mul_le_mul_of_nonneg_right ha hy)))
    · by_cases hc' : 0 ≤ (b.1:ℝ)
      · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonneg_right hb hc')))
      · exact Or.inl (Or.inl (le_trans (mul_nonpos_of_nonpos_of_nonneg hx hy) (mul_nonneg_of_nonpos_of_nonpos (ha.trans hx) (le_of_not_ge hc'))))
  · constructor
    · by_cases hd' : (b.2:ℝ) ≤ 0
      · exact Or.inr (Or.inr (le_trans (mul_le_mul_of_nonpos_right hb hd') (mul_le_mul_of_nonpos_left hd hx)))
      · exact Or.inl (Or.inr (le_trans (mul_nonpos_of_nonpos_of_nonneg (ha.trans hx) (le_of_not_ge hd')) (mul_nonneg_of_nonpos_of_nonpos hx hy)))
    · exact Or.inl (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonpos_right ha (hc.trans hy))))

end OMA.S_oeis_a005150
