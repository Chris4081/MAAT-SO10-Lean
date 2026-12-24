import Range91.Coupled

/-! Four rational support lines obtained by completing two squares
in the projected joint mass and the occupation of the last axis. -/
noncomputable section
namespace Range91
set_option maxHeartbeats 4200000

theorem cut0 (W m n p : ℝ) (hw : 497/400 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    18699/50000 < n+1*m := by
  by_contra! hbad
  have z : 0 ≤ 18699/50000-1*m-n := by linarith only [hbad]
  linarith only [h (437/250) (by norm_num),hw,sq_nonneg (p-(62500*m/1134907 + 1478407*n/2269814 - 117125/1134907)),
    sq_nonneg (m-4746556105007849/25366640967550000),z,sq_nonneg (18699/50000-1*m-n),mul_nonneg z hn]
#print axioms cut0

theorem cut1 (W m n p : ℝ) (hw : 497/400 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    42467/100000 < n+13/10*m := by
  by_contra! hbad
  have z : 0 ≤ 42467/100000-13/10*m-n := by linarith only [hbad]
  linarith only [h (243/200) (by norm_num),hw,sq_nonneg (p-(40000*m/451547 + 628747*n/903094 - 64300/451547)),
    sq_nonneg (m-13429399948978961/87524892628790000),z,sq_nonneg (42467/100000-13/10*m-n),mul_nonneg z hn]
#print axioms cut1

theorem cut2 (W m n p : ℝ) (hw : 497/400 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    25201/50000 < n+19/10*m := by
  by_contra! hbad
  have z : 0 ≤ 25201/50000-19/10*m-n := by linarith only [hbad]
  linarith only [h (721/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/6443523 + 9885523*n/12887046 - 453500/2147841)),
    sq_nonneg (m-1147218870899783749/9923008339850155000),z,sq_nonneg (25201/50000-19/10*m-n),mul_nonneg z hn]
#print axioms cut2

theorem cut3 (W m n p : ℝ) (hw : 497/400 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    52639/100000 < n+21/10*m := by
  by_contra! hbad
  have z : 0 ≤ 52639/100000-21/10*m-n := by linarith only [hbad]
  linarith only [h (63/100) (by norm_num),hw,sq_nonneg (p-(10000*m/57107 + 89707*n/114214 - 13150/57107)),
    sq_nonneg (m-174268830769469/1601727013910000),z,sq_nonneg (52639/100000-21/10*m-n),mul_nonneg z hn]
#print axioms cut3
end Range91
