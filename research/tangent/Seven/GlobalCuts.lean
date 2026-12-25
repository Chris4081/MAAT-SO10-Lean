import Spec90.CutsM
import Spec90.Triple

/- Recalculated and adapted from the earlier 90.7 certificate. -/
noncomputable section
namespace Seven
open Fock16 Purity16 Finset CPair SharedR DoubleStep Range91
set_option maxHeartbeats 9600000
set_option maxRecDepth 20000

theorem globalExtremes (W a j : ℝ) (hw : 1.21104 ≤ W) (h : SharedR.High W a) (l : SharedR.Low W j) :
    a ≤ 0.73360 ∧ 0.06180 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.73360)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem globalCut0 (W m n p : ℝ) (hw : 1.21104 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    0.36150 < n+1*m := by
  by_contra! hbad
  have z : 0 ≤ 0.36150-1*m-n := by linarith only [hbad]
  linarith only [h (1839/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/19501763 + 25179763*n/39003526 - 1919500/19501763)),
    sq_nonneg (m-45970425680815813/254169298295662000),z,sq_nonneg (0.36150-1*m-n),mul_nonneg z hn]

theorem globalCut1 (W m n p : ℝ) (hw : 1.21104 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    0.38551 < n+57/50*m := by
  by_contra! hbad
  have z : 0 ≤ 0.38551-57/50*m-n := by linarith only [hbad]
  linarith only [h (763/500) (by norm_num),hw,sq_nonneg (p-(250000*m/3772507 + 5035507*n/7545014 - 440750/3772507)),
    sq_nonneg (m-450308573696210673/2762875754838622000),z,sq_nonneg (0.38551-57/50*m-n),mul_nonneg z hn]

theorem globalCut2 (W m n p : ℝ) (hw : 1.21104 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    0.41022 < n+13/10*m := by
  by_contra! hbad
  have z : 0 ≤ 0.41022-13/10*m-n := by linarith only [hbad]
  linarith only [h (253/200) (by norm_num),hw,sq_nonneg (p-(40000*m/474427 + 655627*n/948854 - 65300/474427)),
    sq_nonneg (m-6033639217042853/41120428547995000),z,sq_nonneg (0.41022-13/10*m-n),mul_nonneg z hn]

theorem globalCut3 (W m n p : ℝ) (hw : 1.21104 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    0.45053 < n+8/5*m := by
  by_contra! hbad
  have z : 0 ≤ 0.45053-8/5*m-n := by linarith only [hbad]
  linarith only [h (943/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/8439747 + 12325747*n/16879494 - 490500/2813249)),
    sq_nonneg (m-215896838163233273/1736321713698560000),z,sq_nonneg (0.45053-8/5*m-n),mul_nonneg z hn]

theorem globalCut4 (W m n p : ℝ) (hw : 1.21104 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    0.48513 < n+19/10*m := by
  by_contra! hbad
  have z : 0 ≤ 0.48513-19/10*m-n := by linarith only [hbad]
  linarith only [h (93/125) (by norm_num),hw,sq_nonneg (p-(15625*m/103697 + 158197*n/207394 - 42875/207394)),
    sq_nonneg (m-468720731343677/4369227539510000),z,sq_nonneg (0.48513-19/10*m-n),mul_nonneg z hn]

theorem globalCut5 (W m n p : ℝ) (hw : 1.21104 ≤ W)
    (hn : 0 ≤ n) (h : Two 1 W m n p) :
    0.50593 < n+21/10*m := by
  by_contra! hbad
  have z : 0 ≤ 0.50593-21/10*m-n := by linarith only [hbad]
  linarith only [h (649/1000) (by norm_num),hw,sq_nonneg (p-(1000000*m/5859603 + 9157603*n/11719206 - 441500/1953201)),
    sq_nonneg (m-1437517413541709123/14339036071624310000),z,sq_nonneg (0.50593-21/10*m-n),mul_nonneg z hn]

theorem globalFloor (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 1.21104 ≤ wt (coeff x)) : 0.09364 ≤ occ x i := by
  have d : D x = 52/27 := by rw [D,n,s];norm_num
  have a := removal x hx n i
  have b := rescale x hx n i 4.1 (by norm_num)
  rw [d] at a b
  have hs := center_cs x hx tr s i (-10/143)
  have nn : 0 ≤ occ x i := sq_nonneg _
  by_contra! bad
  linarith only [hw,nn,bad,a,b,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),
    sq_nonneg (occ x i),sq_nonneg (occ x i - 0.09364)]

theorem globalSupport (a e p r s : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : p^2 ≤ 4*a*e*(r*s)) : p ≤ r*a+s*e := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,sq_nonneg (r*a-s*e)]

theorem globalSector (a b c e p q t C D k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (tot : a+b+c+e=1) (occ : 2.0379 ≤ 3*a+2*b+c)
    (pp : p^2 ≤ 4*a*e) (qq : 3*q^2 ≤ 16*b*c)
    (eq : t=11/10*b+2*c+30/11*e)
    (hD : 0 ≤ D) (A : 0 ≤ C-3*D) (B : 0 ≤ C-2*D-11/10*k)
    (H : 0 ≤ C-D-2*k) (E : 0 ≤ C-30/11*k)
    (ae : 1 ≤ (C-3*D)*(C-30/11*k))
    (bc : 4/3 ≤ (C-2*D-11/10*k)*(C-D-2*k)) :
    p + q ≤ C - D*2.0379 - k*t := by
  have x := globalSupport a e p _ _ ha he A E (by
    linarith only [pp,mul_nonneg (mul_nonneg ha he) (sub_nonneg.mpr ae)])
  have y := globalSupport b c q _ _ hb hc B H (by
    linarith only [qq,mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr bc)])
  rw [eq]
  linarith only [x,y,congrArg (C * ·) tot,mul_le_mul_of_nonneg_left occ hD]

theorem globalChord (p t u v C k : ℝ)
    (nn : 0 ≤ p) (b : p ≤ C - k*t)
    (lo : u ≤ t) (hi : t ≤ v) (uv : u < v)
    (left : (C-k*u)^2 + u^2/3 < 1.21104) (right : (C-k*v)^2 + v^2/3 < 1.21104) :
    p^2 + t^2/3 < 1.21104 := by
  have h := pow_le_pow_left₀ nn b 2
  have h₁ := mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr hi)
  have aux := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo))
    (show 0 ≤ (v-u)*(k^2+1/3) from mul_nonneg (sub_nonneg.mpr uv.le) (by positivity))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr uv.le)
  rcases lo.eq_or_lt with rfl | l
  · linarith only [mul_lt_mul_of_pos_left left (sub_pos.mpr uv),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr uv.le)]
  linarith only [h₁,mul_lt_mul_of_pos_left right (sub_pos.mpr l),aux,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr uv.le)]

theorem globalThreeScalar (a b c e p q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (tot : a+b+c+e=1) (occ : 2.0379 ≤ 3*a+2*b+c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pp : p^2 ≤ 4*a*e) (qq : 3*q^2 ≤ 16*b*c) :
    (p+q)^2+(11/10*b+2*c+30/11*e)^2/3 < 1.21104 := by
  let t := 11/10*b+2*c+30/11*e
  have bd := fun C D k => globalSector a b c e p q t C D k ha hb hc he tot occ pp qq rfl
  have nn := add_nonneg hp hq
  have low : 0 ≤ t := by unfold t; positivity
  have high : t ≤ 1.07 := by unfold t;linarith only [occ,tot,hc,he]
  rcases le_total t 0.95 with l|l
  · apply globalChord _ _ _ _ _ _ nn (bd 1.785 0.40824 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) low l <;> norm_num
  rcases le_total t 0.965 with m|m
  · apply globalChord _ _ _ _ _ _ nn (bd 2.61548 0.699441 0.25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) l m <;> norm_num
  rcases le_total t 0.97 with n|n
  · apply globalChord _ _ _ _ _ _ nn (bd 2.91256 0.802951 0.34 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) m n <;> norm_num
  apply globalChord _ _ _ _ _ _ nn (bd 3.04434 0.848773 0.38 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) n high <;> norm_num

open Fock16 Purity16 CPair

theorem globalTriple (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1)
    (w : 1.21104 ≤ wt (coeff x)) : occ x 0 + occ x 1 + occ x 2 < 2.0379 := by
  obtain ⟨a,b,c,e,p,q,ha,hb,hc,he,tot,eq,hp,hq,pp,qq,bnd⟩ :=
    New91.three x hx h (11/10) (by norm_num) (by norm_num)
  rw [eq]
  by_contra! o
  have t := globalThreeScalar _ _ _ _ _ _ ha hb hc he tot o hp hq pp qq
  linarith only [w,t,bnd]

end Seven
#check Seven.globalExtremes
#print axioms Seven.globalExtremes
#check Seven.globalCut0
#print axioms Seven.globalCut0
#check Seven.globalCut1
#print axioms Seven.globalCut1
#check Seven.globalCut2
#print axioms Seven.globalCut2
#check Seven.globalCut3
#print axioms Seven.globalCut3
#check Seven.globalCut4
#print axioms Seven.globalCut4
#check Seven.globalCut5
#print axioms Seven.globalCut5
#check Seven.globalFloor
#print axioms Seven.globalFloor
#check Seven.globalSupport
#print axioms Seven.globalSupport
#check Seven.globalSector
#print axioms Seven.globalSector
#check Seven.globalChord
#print axioms Seven.globalChord
#check Seven.globalThreeScalar
#print axioms Seven.globalThreeScalar
#check Seven.globalTriple
#print axioms Seven.globalTriple
