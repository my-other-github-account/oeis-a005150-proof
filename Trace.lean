import Samples
namespace OMA.S_oeis_a005150
set_option maxRecDepth 8192
def traceOK : List (List ℤ) → Vect → Prop
  | [], _ => True
  | r::rs, v => ws.map (fun w => weight w v) = r ∧ traceOK rs (trans v)

def rows74 : List (List ℤ) := []
theorem trace74 (v : Vect) : traceOK rows74 v := trivial
def rows73 := R73::rows74
theorem trace73 : traceOK rows73 (liftV V73) := by
  refine ⟨ok73, ?_⟩
  trivial
def rows72 := R72::rows73
theorem trace72 : traceOK rows72 (liftV V72) := by
  refine ⟨ok72, ?_⟩
  rw [← lift_step, st73]; exact trace73
def rows71 := R71::rows72
theorem trace71 : traceOK rows71 (liftV V71) := by
  refine ⟨ok71, ?_⟩
  rw [← lift_step, st72]; exact trace72
def rows70 := R70::rows71
theorem trace70 : traceOK rows70 (liftV V70) := by
  refine ⟨ok70, ?_⟩
  rw [← lift_step, st71]; exact trace71
def rows69 := R69::rows70
theorem trace69 : traceOK rows69 (liftV V69) := by
  refine ⟨ok69, ?_⟩
  rw [← lift_step, st70]; exact trace70
def rows68 := R68::rows69
theorem trace68 : traceOK rows68 (liftV V68) := by
  refine ⟨ok68, ?_⟩
  rw [← lift_step, st69]; exact trace69
def rows67 := R67::rows68
theorem trace67 : traceOK rows67 (liftV V67) := by
  refine ⟨ok67, ?_⟩
  rw [← lift_step, st68]; exact trace68
def rows66 := R66::rows67
theorem trace66 : traceOK rows66 (liftV V66) := by
  refine ⟨ok66, ?_⟩
  rw [← lift_step, st67]; exact trace67
def rows65 := R65::rows66
theorem trace65 : traceOK rows65 (liftV V65) := by
  refine ⟨ok65, ?_⟩
  rw [← lift_step, st66]; exact trace66
def rows64 := R64::rows65
theorem trace64 : traceOK rows64 (liftV V64) := by
  refine ⟨ok64, ?_⟩
  rw [← lift_step, st65]; exact trace65
def rows63 := R63::rows64
theorem trace63 : traceOK rows63 (liftV V63) := by
  refine ⟨ok63, ?_⟩
  rw [← lift_step, st64]; exact trace64
def rows62 := R62::rows63
theorem trace62 : traceOK rows62 (liftV V62) := by
  refine ⟨ok62, ?_⟩
  rw [← lift_step, st63]; exact trace63
def rows61 := R61::rows62
theorem trace61 : traceOK rows61 (liftV V61) := by
  refine ⟨ok61, ?_⟩
  rw [← lift_step, st62]; exact trace62
def rows60 := R60::rows61
theorem trace60 : traceOK rows60 (liftV V60) := by
  refine ⟨ok60, ?_⟩
  rw [← lift_step, st61]; exact trace61
def rows59 := R59::rows60
theorem trace59 : traceOK rows59 (liftV V59) := by
  refine ⟨ok59, ?_⟩
  rw [← lift_step, st60]; exact trace60
def rows58 := R58::rows59
theorem trace58 : traceOK rows58 (liftV V58) := by
  refine ⟨ok58, ?_⟩
  rw [← lift_step, st59]; exact trace59
def rows57 := R57::rows58
theorem trace57 : traceOK rows57 (liftV V57) := by
  refine ⟨ok57, ?_⟩
  rw [← lift_step, st58]; exact trace58
def rows56 := R56::rows57
theorem trace56 : traceOK rows56 (liftV V56) := by
  refine ⟨ok56, ?_⟩
  rw [← lift_step, st57]; exact trace57
def rows55 := R55::rows56
theorem trace55 : traceOK rows55 (liftV V55) := by
  refine ⟨ok55, ?_⟩
  rw [← lift_step, st56]; exact trace56
def rows54 := R54::rows55
theorem trace54 : traceOK rows54 (liftV V54) := by
  refine ⟨ok54, ?_⟩
  rw [← lift_step, st55]; exact trace55
def rows53 := R53::rows54
theorem trace53 : traceOK rows53 (liftV V53) := by
  refine ⟨ok53, ?_⟩
  rw [← lift_step, st54]; exact trace54
def rows52 := R52::rows53
theorem trace52 : traceOK rows52 (liftV V52) := by
  refine ⟨ok52, ?_⟩
  rw [← lift_step, st53]; exact trace53
def rows51 := R51::rows52
theorem trace51 : traceOK rows51 (liftV V51) := by
  refine ⟨ok51, ?_⟩
  rw [← lift_step, st52]; exact trace52
def rows50 := R50::rows51
theorem trace50 : traceOK rows50 (liftV V50) := by
  refine ⟨ok50, ?_⟩
  rw [← lift_step, st51]; exact trace51
def rows49 := R49::rows50
theorem trace49 : traceOK rows49 (liftV V49) := by
  refine ⟨ok49, ?_⟩
  rw [← lift_step, st50]; exact trace50
def rows48 := R48::rows49
theorem trace48 : traceOK rows48 (liftV V48) := by
  refine ⟨ok48, ?_⟩
  rw [← lift_step, st49]; exact trace49
def rows47 := R47::rows48
theorem trace47 : traceOK rows47 (liftV V47) := by
  refine ⟨ok47, ?_⟩
  rw [← lift_step, st48]; exact trace48
def rows46 := R46::rows47
theorem trace46 : traceOK rows46 (liftV V46) := by
  refine ⟨ok46, ?_⟩
  rw [← lift_step, st47]; exact trace47
def rows45 := R45::rows46
theorem trace45 : traceOK rows45 (liftV V45) := by
  refine ⟨ok45, ?_⟩
  rw [← lift_step, st46]; exact trace46
def rows44 := R44::rows45
theorem trace44 : traceOK rows44 (liftV V44) := by
  refine ⟨ok44, ?_⟩
  rw [← lift_step, st45]; exact trace45
def rows43 := R43::rows44
theorem trace43 : traceOK rows43 (liftV V43) := by
  refine ⟨ok43, ?_⟩
  rw [← lift_step, st44]; exact trace44
def rows42 := R42::rows43
theorem trace42 : traceOK rows42 (liftV V42) := by
  refine ⟨ok42, ?_⟩
  rw [← lift_step, st43]; exact trace43
def rows41 := R41::rows42
theorem trace41 : traceOK rows41 (liftV V41) := by
  refine ⟨ok41, ?_⟩
  rw [← lift_step, st42]; exact trace42
def rows40 := R40::rows41
theorem trace40 : traceOK rows40 (liftV V40) := by
  refine ⟨ok40, ?_⟩
  rw [← lift_step, st41]; exact trace41
def rows39 := R39::rows40
theorem trace39 : traceOK rows39 (liftV V39) := by
  refine ⟨ok39, ?_⟩
  rw [← lift_step, st40]; exact trace40
def rows38 := R38::rows39
theorem trace38 : traceOK rows38 (liftV V38) := by
  refine ⟨ok38, ?_⟩
  rw [← lift_step, st39]; exact trace39
def rows37 := R37::rows38
theorem trace37 : traceOK rows37 (liftV V37) := by
  refine ⟨ok37, ?_⟩
  rw [← lift_step, st38]; exact trace38
def rows36 := R36::rows37
theorem trace36 : traceOK rows36 (liftV V36) := by
  refine ⟨ok36, ?_⟩
  rw [← lift_step, st37]; exact trace37
def rows35 := R35::rows36
theorem trace35 : traceOK rows35 (liftV V35) := by
  refine ⟨ok35, ?_⟩
  rw [← lift_step, st36]; exact trace36
def rows34 := R34::rows35
theorem trace34 : traceOK rows34 (liftV V34) := by
  refine ⟨ok34, ?_⟩
  rw [← lift_step, st35]; exact trace35
def rows33 := R33::rows34
theorem trace33 : traceOK rows33 (liftV V33) := by
  refine ⟨ok33, ?_⟩
  rw [← lift_step, st34]; exact trace34
def rows32 := R32::rows33
theorem trace32 : traceOK rows32 (liftV V32) := by
  refine ⟨ok32, ?_⟩
  rw [← lift_step, st33]; exact trace33
def rows31 := R31::rows32
theorem trace31 : traceOK rows31 (liftV V31) := by
  refine ⟨ok31, ?_⟩
  rw [← lift_step, st32]; exact trace32
def rows30 := R30::rows31
theorem trace30 : traceOK rows30 (liftV V30) := by
  refine ⟨ok30, ?_⟩
  rw [← lift_step, st31]; exact trace31
def rows29 := R29::rows30
theorem trace29 : traceOK rows29 (liftV V29) := by
  refine ⟨ok29, ?_⟩
  rw [← lift_step, st30]; exact trace30
def rows28 := R28::rows29
theorem trace28 : traceOK rows28 (liftV V28) := by
  refine ⟨ok28, ?_⟩
  rw [← lift_step, st29]; exact trace29
def rows27 := R27::rows28
theorem trace27 : traceOK rows27 (liftV V27) := by
  refine ⟨ok27, ?_⟩
  rw [← lift_step, st28]; exact trace28
def rows26 := R26::rows27
theorem trace26 : traceOK rows26 (liftV V26) := by
  refine ⟨ok26, ?_⟩
  rw [← lift_step, st27]; exact trace27
def rows25 := R25::rows26
theorem trace25 : traceOK rows25 (liftV V25) := by
  refine ⟨ok25, ?_⟩
  rw [← lift_step, st26]; exact trace26
def rows24 := R24::rows25
theorem trace24 : traceOK rows24 (liftV V24) := by
  refine ⟨ok24, ?_⟩
  rw [← lift_step, st25]; exact trace25
def rows23 := R23::rows24
theorem trace23 : traceOK rows23 (liftV V23) := by
  refine ⟨ok23, ?_⟩
  rw [← lift_step, st24]; exact trace24
def rows22 := R22::rows23
theorem trace22 : traceOK rows22 (liftV V22) := by
  refine ⟨ok22, ?_⟩
  rw [← lift_step, st23]; exact trace23
def rows21 := R21::rows22
theorem trace21 : traceOK rows21 (liftV V21) := by
  refine ⟨ok21, ?_⟩
  rw [← lift_step, st22]; exact trace22
def rows20 := R20::rows21
theorem trace20 : traceOK rows20 (liftV V20) := by
  refine ⟨ok20, ?_⟩
  rw [← lift_step, st21]; exact trace21
def rows19 := R19::rows20
theorem trace19 : traceOK rows19 (liftV V19) := by
  refine ⟨ok19, ?_⟩
  rw [← lift_step, st20]; exact trace20
def rows18 := R18::rows19
theorem trace18 : traceOK rows18 (liftV V18) := by
  refine ⟨ok18, ?_⟩
  rw [← lift_step, st19]; exact trace19
def rows17 := R17::rows18
theorem trace17 : traceOK rows17 (liftV V17) := by
  refine ⟨ok17, ?_⟩
  rw [← lift_step, st18]; exact trace18
def rows16 := R16::rows17
theorem trace16 : traceOK rows16 (liftV V16) := by
  refine ⟨ok16, ?_⟩
  rw [← lift_step, st17]; exact trace17
def rows15 := R15::rows16
theorem trace15 : traceOK rows15 (liftV V15) := by
  refine ⟨ok15, ?_⟩
  rw [← lift_step, st16]; exact trace16
def rows14 := R14::rows15
theorem trace14 : traceOK rows14 (liftV V14) := by
  refine ⟨ok14, ?_⟩
  rw [← lift_step, st15]; exact trace15
def rows13 := R13::rows14
theorem trace13 : traceOK rows13 (liftV V13) := by
  refine ⟨ok13, ?_⟩
  rw [← lift_step, st14]; exact trace14
def rows12 := R12::rows13
theorem trace12 : traceOK rows12 (liftV V12) := by
  refine ⟨ok12, ?_⟩
  rw [← lift_step, st13]; exact trace13
def rows11 := R11::rows12
theorem trace11 : traceOK rows11 (liftV V11) := by
  refine ⟨ok11, ?_⟩
  rw [← lift_step, st12]; exact trace12
def rows10 := R10::rows11
theorem trace10 : traceOK rows10 (liftV V10) := by
  refine ⟨ok10, ?_⟩
  rw [← lift_step, st11]; exact trace11
def rows9 := R9::rows10
theorem trace9 : traceOK rows9 (liftV V9) := by
  refine ⟨ok9, ?_⟩
  rw [← lift_step, st10]; exact trace10
def rows8 := R8::rows9
theorem trace8 : traceOK rows8 (liftV V8) := by
  refine ⟨ok8, ?_⟩
  rw [← lift_step, st9]; exact trace9
def rows7 := R7::rows8
theorem trace7 : traceOK rows7 (liftV V7) := by
  refine ⟨ok7, ?_⟩
  rw [← lift_step, st8]; exact trace8
def rows6 := R6::rows7
theorem trace6 : traceOK rows6 (liftV V6) := by
  refine ⟨ok6, ?_⟩
  rw [← lift_step, st7]; exact trace7
def rows5 := R5::rows6
theorem trace5 : traceOK rows5 (liftV V5) := by
  refine ⟨ok5, ?_⟩
  rw [← lift_step, st6]; exact trace6
def rows4 := R4::rows5
theorem trace4 : traceOK rows4 (liftV V4) := by
  refine ⟨ok4, ?_⟩
  rw [← lift_step, st5]; exact trace5
def rows3 := R3::rows4
theorem trace3 : traceOK rows3 (liftV V3) := by
  refine ⟨ok3, ?_⟩
  rw [← lift_step, st4]; exact trace4
def rows2 := R2::rows3
theorem trace2 : traceOK rows2 (liftV V2) := by
  refine ⟨ok2, ?_⟩
  rw [← lift_step, st3]; exact trace3
def rows1 := R1::rows2
theorem trace1 : traceOK rows1 (liftV V1) := by
  refine ⟨ok1, ?_⟩
  rw [← lift_step, st2]; exact trace2
def rows0 := R0::rows1
theorem trace0 : traceOK rows0 (liftV V0) := by
  refine ⟨ok0, ?_⟩
  rw [← lift_step, st1]; exact trace1
end OMA.S_oeis_a005150
