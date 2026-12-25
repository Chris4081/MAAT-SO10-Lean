import Spec91.Rows
import Range91.Threshold

/-! A longer dilation for the smallest occupation, and a third nested
quadratic cut adapted to the low-occupation edge. -/
noncomputable section
namespace Spec91
open Fock16 Purity16 Finset CPair SharedR Range91
set_option maxHeartbeats 9200000

theorem floor91 (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hw : 11/9 ≤ wt (coeff x)) : 0.09889 ≤ occ x i := by
  have d : D x = 52/27 := by rw [D,n,s];norm_num
  have a := removal x hx n i
  have b := rescale x hx n i 4.1 (by norm_num)
  rw [d] at a b
  have hs := center_cs x hx tr s i (-10/143)
  have nn : 0 ≤ occ x i := sq_nonneg _
  by_contra! bad
  linarith only [hw,nn,bad,a,b,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),
    sq_nonneg (occ x i),sq_nonneg (occ x i - 0.09889)]
#print axioms floor91

def bound2 (j t f : ℝ) : ℝ :=
  50408066*f^2/86949345 + 9324056*f*j/4140445 - 20796556*f*t/12421335 + 4156008*f/5796623 + 309413535*j^2/97714502 - 9945236*j*t/4140445 + 122996934*j/48857251 - 38365222*t^2/12421335 + 2844972*t/828089 + 20125650/342000757

theorem mono2 (j t f r u : ℝ) (hj : 0 ≤ j) (j0 : j ≤ 0.255)
    (t0 : t ≤ 0.347) (f0 : f ≤ 0.400)
    (rr : r ≤ t) (uf : 0 ≤ u) (uu : u ≤ f) :
    bound2 j r u ≤ bound2 j t f := by
  have a := sub_nonneg.mpr rr
  have b := sub_nonneg.mpr uu
  unfold bound2
  linarith only [a,b,mul_nonneg a (sub_nonneg.mpr j0),mul_nonneg a (sub_nonneg.mpr t0),
    mul_nonneg a (sub_nonneg.mpr f0),sq_nonneg (t-r),
    mul_nonneg b hj,mul_nonneg b uf,mul_nonneg b (sub_nonneg.mpr (rr.trans t0)),
    sq_nonneg (f-u)]

theorem nested2 (W j t f : ℝ) (hj : 0 ≤ j) (j0 : j ≤ 0.255)
    (t0 : t ≤ 0.347) (f0 : f ≤ 0.400) (hh : NestedTwo W j t f) :
    W ≤ bound2 j t f := by
  obtain ⟨x,R,hx,hr,all⟩ := hh
  obtain ⟨r,u,p,_,rr,uf,uu,cut⟩ := all (49/10) (by norm_num)
  refine le_trans ?_ (mono2 j t f r u hj j0 t0 f0 rr uf uu)
  unfold bound2
  linarith only [cut (2/5) (by norm_num),hx,hr,sq_nonneg (p-(-49*j/34 + 295*r/204 + 2537*u/510 - 1813*x/340 - 5/17)),
    sq_nonneg (x-(-243095*j/503683 + 23275*r/25611 + 1526*u/25611 + 9750/503683))]
#print axioms nested2

end Spec91
