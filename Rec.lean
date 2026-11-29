import Lift
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def scEval (h : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c::cs, n => c*h n + scEval h cs (n+1)
def obs (g : Vect →ₗ[ℤ] ℤ) (v : List ℤ) (n : ℕ) := g ((trans^n) (liftV v))
theorem obs_plus (g : Vect →ₗ[ℤ] ℤ) (c : ℤ) (v : List ℤ) (n : ℕ) :
    obs g (plusV c v) n = c * obs g startV n + obs g v (n+1) := by
  simp only [obs, lift_plus, map_add, map_smul, pow_succ, Module.End.mul_apply, smul_eq_mul]; ring
def coeff0 : List ℤ := [1]
theorem obs0 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W0 n = scEval (obs g startV) coeff0 n := by simp [scEval, coeff0, W0]
def coeff1 : List ℤ := (0) :: coeff0
theorem obs1 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W1 n = scEval (obs g startV) coeff1 n := by rw [← hstep0, obs_plus, obs0]; rfl
def coeff2 : List ℤ := (-2) :: coeff1
theorem obs2 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W2 n = scEval (obs g startV) coeff2 n := by rw [← hstep1, obs_plus, obs1]; rfl
def coeff3 : List ℤ := (-2) :: coeff2
theorem obs3 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W3 n = scEval (obs g startV) coeff3 n := by rw [← hstep2, obs_plus, obs2]; rfl
def coeff4 : List ℤ := (0) :: coeff3
theorem obs4 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W4 n = scEval (obs g startV) coeff4 n := by rw [← hstep3, obs_plus, obs3]; rfl
def coeff5 : List ℤ := (4) :: coeff4
theorem obs5 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W5 n = scEval (obs g startV) coeff5 n := by rw [← hstep4, obs_plus, obs4]; rfl
def coeff6 : List ℤ := (3) :: coeff5
theorem obs6 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W6 n = scEval (obs g startV) coeff6 n := by rw [← hstep5, obs_plus, obs5]; rfl
def coeff7 : List ℤ := (-1) :: coeff6
theorem obs7 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W7 n = scEval (obs g startV) coeff7 n := by rw [← hstep6, obs_plus, obs6]; rfl
def coeff8 : List ℤ := (-3) :: coeff7
theorem obs8 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W8 n = scEval (obs g startV) coeff8 n := by rw [← hstep7, obs_plus, obs7]; rfl
def coeff9 : List ℤ := (-2) :: coeff8
theorem obs9 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W9 n = scEval (obs g startV) coeff9 n := by rw [← hstep8, obs_plus, obs8]; rfl
def coeff10 : List ℤ := (0) :: coeff9
theorem obs10 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W10 n = scEval (obs g startV) coeff10 n := by rw [← hstep9, obs_plus, obs9]; rfl
def coeff11 : List ℤ := (0) :: coeff10
theorem obs11 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W11 n = scEval (obs g startV) coeff11 n := by rw [← hstep10, obs_plus, obs10]; rfl
def coeff12 : List ℤ := (0) :: coeff11
theorem obs12 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W12 n = scEval (obs g startV) coeff12 n := by rw [← hstep11, obs_plus, obs11]; rfl
def coeff13 : List ℤ := (3) :: coeff12
theorem obs13 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W13 n = scEval (obs g startV) coeff13 n := by rw [← hstep12, obs_plus, obs12]; rfl
def coeff14 : List ℤ := (6) :: coeff13
theorem obs14 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W14 n = scEval (obs g startV) coeff14 n := by rw [← hstep13, obs_plus, obs13]; rfl
def coeff15 : List ℤ := (1) :: coeff14
theorem obs15 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W15 n = scEval (obs g startV) coeff15 n := by rw [← hstep14, obs_plus, obs14]; rfl
def coeff16 : List ℤ := (-7) :: coeff15
theorem obs16 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W16 n = scEval (obs g startV) coeff16 n := by rw [← hstep15, obs_plus, obs15]; rfl
def coeff17 : List ℤ := (-13) :: coeff16
theorem obs17 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W17 n = scEval (obs g startV) coeff17 n := by rw [← hstep16, obs_plus, obs16]; rfl
def coeff18 : List ℤ := (-1) :: coeff17
theorem obs18 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W18 n = scEval (obs g startV) coeff18 n := by rw [← hstep17, obs_plus, obs17]; rfl
def coeff19 : List ℤ := (8) :: coeff18
theorem obs19 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W19 n = scEval (obs g startV) coeff19 n := by rw [← hstep18, obs_plus, obs18]; rfl
def coeff20 : List ℤ := (9) :: coeff19
theorem obs20 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W20 n = scEval (obs g startV) coeff20 n := by rw [← hstep19, obs_plus, obs19]; rfl
def coeff21 : List ℤ := (8) :: coeff20
theorem obs21 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W21 n = scEval (obs g startV) coeff21 n := by rw [← hstep20, obs_plus, obs20]; rfl
def coeff22 : List ℤ := (-5) :: coeff21
theorem obs22 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W22 n = scEval (obs g startV) coeff22 n := by rw [← hstep21, obs_plus, obs21]; rfl
def coeff23 : List ℤ := (3) :: coeff22
theorem obs23 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W23 n = scEval (obs g startV) coeff23 n := by rw [← hstep22, obs_plus, obs22]; rfl
def coeff24 : List ℤ := (-4) :: coeff23
theorem obs24 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W24 n = scEval (obs g startV) coeff24 n := by rw [← hstep23, obs_plus, obs23]; rfl
def coeff25 : List ℤ := (-16) :: coeff24
theorem obs25 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W25 n = scEval (obs g startV) coeff25 n := by rw [← hstep24, obs_plus, obs24]; rfl
def coeff26 : List ℤ := (-5) :: coeff25
theorem obs26 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W26 n = scEval (obs g startV) coeff26 n := by rw [← hstep25, obs_plus, obs25]; rfl
def coeff27 : List ℤ := (-1) :: coeff26
theorem obs27 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W27 n = scEval (obs g startV) coeff27 n := by rw [← hstep26, obs_plus, obs26]; rfl
def coeff28 : List ℤ := (18) :: coeff27
theorem obs28 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W28 n = scEval (obs g startV) coeff28 n := by rw [← hstep27, obs_plus, obs27]; rfl
def coeff29 : List ℤ := (14) :: coeff28
theorem obs29 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W29 n = scEval (obs g startV) coeff29 n := by rw [← hstep28, obs_plus, obs28]; rfl
def coeff30 : List ℤ := (-2) :: coeff29
theorem obs30 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W30 n = scEval (obs g startV) coeff30 n := by rw [← hstep29, obs_plus, obs29]; rfl
def coeff31 : List ℤ := (-11) :: coeff30
theorem obs31 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W31 n = scEval (obs g startV) coeff31 n := by rw [← hstep30, obs_plus, obs30]; rfl
def coeff32 : List ℤ := (-20) :: coeff31
theorem obs32 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W32 n = scEval (obs g startV) coeff32 n := by rw [← hstep31, obs_plus, obs31]; rfl
def coeff33 : List ℤ := (12) :: coeff32
theorem obs33 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W33 n = scEval (obs g startV) coeff33 n := by rw [← hstep32, obs_plus, obs32]; rfl
def coeff34 : List ℤ := (5) :: coeff33
theorem obs34 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W34 n = scEval (obs g startV) coeff34 n := by rw [← hstep33, obs_plus, obs33]; rfl
def coeff35 : List ℤ := (0) :: coeff34
theorem obs35 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W35 n = scEval (obs g startV) coeff35 n := by rw [← hstep34, obs_plus, obs34]; rfl
def coeff36 : List ℤ := (8) :: coeff35
theorem obs36 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W36 n = scEval (obs g startV) coeff36 n := by rw [← hstep35, obs_plus, obs35]; rfl
def coeff37 : List ℤ := (-10) :: coeff36
theorem obs37 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W37 n = scEval (obs g startV) coeff37 n := by rw [← hstep36, obs_plus, obs36]; rfl
def coeff38 : List ℤ := (9) :: coeff37
theorem obs38 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W38 n = scEval (obs g startV) coeff38 n := by rw [← hstep37, obs_plus, obs37]; rfl
def coeff39 : List ℤ := (4) :: coeff38
theorem obs39 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W39 n = scEval (obs g startV) coeff39 n := by rw [← hstep38, obs_plus, obs38]; rfl
def coeff40 : List ℤ := (-16) :: coeff39
theorem obs40 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W40 n = scEval (obs g startV) coeff40 n := by rw [← hstep39, obs_plus, obs39]; rfl
def coeff41 : List ℤ := (-3) :: coeff40
theorem obs41 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W41 n = scEval (obs g startV) coeff41 n := by rw [← hstep40, obs_plus, obs40]; rfl
def coeff42 : List ℤ := (-4) :: coeff41
theorem obs42 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W42 n = scEval (obs g startV) coeff42 n := by rw [← hstep41, obs_plus, obs41]; rfl
def coeff43 : List ℤ := (-1) :: coeff42
theorem obs43 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W43 n = scEval (obs g startV) coeff43 n := by rw [← hstep42, obs_plus, obs42]; rfl
def coeff44 : List ℤ := (12) :: coeff43
theorem obs44 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W44 n = scEval (obs g startV) coeff44 n := by rw [← hstep43, obs_plus, obs43]; rfl
def coeff45 : List ℤ := (12) :: coeff44
theorem obs45 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W45 n = scEval (obs g startV) coeff45 n := by rw [← hstep44, obs_plus, obs44]; rfl
def coeff46 : List ℤ := (-5) :: coeff45
theorem obs46 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W46 n = scEval (obs g startV) coeff46 n := by rw [← hstep45, obs_plus, obs45]; rfl
def coeff47 : List ℤ := (5) :: coeff46
theorem obs47 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W47 n = scEval (obs g startV) coeff47 n := by rw [← hstep46, obs_plus, obs46]; rfl
def coeff48 : List ℤ := (-5) :: coeff47
theorem obs48 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W48 n = scEval (obs g startV) coeff48 n := by rw [← hstep47, obs_plus, obs47]; rfl
def coeff49 : List ℤ := (-14) :: coeff48
theorem obs49 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W49 n = scEval (obs g startV) coeff49 n := by rw [← hstep48, obs_plus, obs48]; rfl
def coeff50 : List ℤ := (1) :: coeff49
theorem obs50 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W50 n = scEval (obs g startV) coeff50 n := by rw [← hstep49, obs_plus, obs49]; rfl
def coeff51 : List ℤ := (9) :: coeff50
theorem obs51 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W51 n = scEval (obs g startV) coeff51 n := by rw [← hstep50, obs_plus, obs50]; rfl
def coeff52 : List ℤ := (10) :: coeff51
theorem obs52 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W52 n = scEval (obs g startV) coeff52 n := by rw [← hstep51, obs_plus, obs51]; rfl
def coeff53 : List ℤ := (-13) :: coeff52
theorem obs53 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W53 n = scEval (obs g startV) coeff53 n := by rw [← hstep52, obs_plus, obs52]; rfl
def coeff54 : List ℤ := (-13) :: coeff53
theorem obs54 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W54 n = scEval (obs g startV) coeff54 n := by rw [← hstep53, obs_plus, obs53]; rfl
def coeff55 : List ℤ := (-3) :: coeff54
theorem obs55 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W55 n = scEval (obs g startV) coeff55 n := by rw [← hstep54, obs_plus, obs54]; rfl
def coeff56 : List ℤ := (22) :: coeff55
theorem obs56 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W56 n = scEval (obs g startV) coeff56 n := by rw [← hstep55, obs_plus, obs55]; rfl
def coeff57 : List ℤ := (14) :: coeff56
theorem obs57 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W57 n = scEval (obs g startV) coeff57 n := by rw [← hstep56, obs_plus, obs56]; rfl
def coeff58 : List ℤ := (-10) :: coeff57
theorem obs58 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W58 n = scEval (obs g startV) coeff58 n := by rw [← hstep57, obs_plus, obs57]; rfl
def coeff59 : List ℤ := (-19) :: coeff58
theorem obs59 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W59 n = scEval (obs g startV) coeff59 n := by rw [← hstep58, obs_plus, obs58]; rfl
def coeff60 : List ℤ := (-6) :: coeff59
theorem obs60 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W60 n = scEval (obs g startV) coeff60 n := by rw [← hstep59, obs_plus, obs59]; rfl
def coeff61 : List ℤ := (10) :: coeff60
theorem obs61 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W61 n = scEval (obs g startV) coeff61 n := by rw [← hstep60, obs_plus, obs60]; rfl
def coeff62 : List ℤ := (9) :: coeff61
theorem obs62 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W62 n = scEval (obs g startV) coeff62 n := by rw [← hstep61, obs_plus, obs61]; rfl
def coeff63 : List ℤ := (2) :: coeff62
theorem obs63 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W63 n = scEval (obs g startV) coeff63 n := by rw [← hstep62, obs_plus, obs62]; rfl
def coeff64 : List ℤ := (-4) :: coeff63
theorem obs64 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W64 n = scEval (obs g startV) coeff64 n := by rw [← hstep63, obs_plus, obs63]; rfl
def coeff65 : List ℤ := (-7) :: coeff64
theorem obs65 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W65 n = scEval (obs g startV) coeff65 n := by rw [← hstep64, obs_plus, obs64]; rfl
def coeff66 : List ℤ := (6) :: coeff65
theorem obs66 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W66 n = scEval (obs g startV) coeff66 n := by rw [← hstep65, obs_plus, obs65]; rfl
def coeff67 : List ℤ := (3) :: coeff66
theorem obs67 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W67 n = scEval (obs g startV) coeff67 n := by rw [← hstep66, obs_plus, obs66]; rfl
def coeff68 : List ℤ := (5) :: coeff67
theorem obs68 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W68 n = scEval (obs g startV) coeff68 n := by rw [← hstep67, obs_plus, obs67]; rfl
def coeff69 : List ℤ := (-2) :: coeff68
theorem obs69 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W69 n = scEval (obs g startV) coeff69 n := by rw [← hstep68, obs_plus, obs68]; rfl
def coeff70 : List ℤ := (-9) :: coeff69
theorem obs70 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W70 n = scEval (obs g startV) coeff70 n := by rw [← hstep69, obs_plus, obs69]; rfl
def coeff71 : List ℤ := (0) :: coeff70
theorem obs71 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W71 n = scEval (obs g startV) coeff71 n := by rw [← hstep70, obs_plus, obs70]; rfl
def coeff72 : List ℤ := (-3) :: coeff71
theorem obs72 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W72 n = scEval (obs g startV) coeff72 n := by rw [← hstep71, obs_plus, obs71]; rfl
def coeff73 : List ℤ := (6) :: coeff72
theorem obs73 (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : obs g W73 n = scEval (obs g startV) coeff73 n := by rw [← hstep72, obs_plus, obs72]; rfl
theorem last_zero : W73 = List.replicate 92 (0:ℤ) := by decide +kernel
theorem scalar_recurrence (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : scEval (obs g startV) coeff73 n = 0 := by
  rw [← obs73, obs, last_zero]
  have hz : liftV (List.replicate 92 (0:ℤ)) = 0 := by
    funext i; change ((List.replicate 92 (0:ℤ))[i]?).getD 0 = 0
    rw [List.getElem?_replicate]; split <;> rfl
  rw [hz, map_zero, map_zero]
end OMA.S_oeis_a005150
