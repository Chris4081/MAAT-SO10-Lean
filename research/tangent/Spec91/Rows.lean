import Range91.JointRows

/-! Two quadratic supports obtained from the two complementary rows,
applied after a common dilation and elimination of the deleted mass. -/
noncomputable section
namespace Spec91
open Range91
set_option maxHeartbeats 9200000

def bound0 (j t f : ℝ) : ℝ :=
  2664928632936124282563*f^2/8567487710648966883050 + 7409180542448909390463*f*j/8567487710648966883050 - 5066292603271270364763*f*t/4283743855324483441525 + 144879312641329188186*f/171349754212979337661 + 125403124793076020783*j^2/514049262638938012983 - 8264592445898332932663*j*t/8567487710648966883050 + 1000058870694916828937*j/514049262638938012983 - 94379997716352674905711*t^2/25702463131946900649150 + 1867475845978297055974*t/514049262638938012983 + 24540030391016800000/171349754212979337661

theorem mono0 (j t f r u : ℝ) (hj : 0 ≤ j) (j0 : j ≤ 0.255)
    (t0 : t ≤ 0.347) (f0 : f ≤ 0.400)
    (rr : r ≤ t) (uf : 0 ≤ u) (uu : u ≤ f) :
    bound0 j r u ≤ bound0 j t f := by
  have a := sub_nonneg.mpr rr
  have b := sub_nonneg.mpr uu
  unfold bound0
  linarith only [a,b,mul_nonneg a (sub_nonneg.mpr j0),mul_nonneg a (sub_nonneg.mpr t0),
    mul_nonneg a (sub_nonneg.mpr f0),sq_nonneg (t-r),
    mul_nonneg b hj,mul_nonneg b uf,mul_nonneg b (sub_nonneg.mpr (rr.trans t0)),
    sq_nonneg (f-u)]

theorem nested0 (W j t f : ℝ) (hj : 0 ≤ j) (j0 : j ≤ 0.255)
    (t0 : t ≤ 0.347) (f0 : f ≤ 0.400) (hh : NestedTwo W j t f) :
    W ≤ bound0 j t f := by
  obtain ⟨x,R,hx,hr,all⟩ := hh
  obtain ⟨r,u,p,_,rr,uf,uu,cut⟩ := all (153/100) (by norm_num)
  refine le_trans ?_ (mono0 j t f r u hj j0 t0 f0 rr uf uu)
  unfold bound0
  linarith only [cut (423/1000) (by norm_num),hx,hr,sq_nonneg (p-(-1853595*j/4228787 + 2530000*r/4228787 + 1789921111*u/845757400 - 1388442411*x/845757400 - 1211500/4228787)),
    sq_nonneg (x-(-1421567086812163000*j/2904233122253887079 + 2608939646370090000*r/2904233122253887079 + 171520659547451379*u/2904233122253887079 + 81853384844500000/2904233122253887079))]
#print axioms nested0

def bound1 (j t f : ℝ) : ℝ :=
  384951184*f^2/804544665 + 472180248*f*j/268181555 - 1191980888*f*t/804544665 + 40301520*f/53636311 + 115495433*j^2/53636311 - 510818868*j*t/268181555 + 126532700*j/53636311 - 2622842306*t^2/804544665 + 186210024*t/53636311 + 4090175/53636311

theorem mono1 (j t f r u : ℝ) (hj : 0 ≤ j) (j0 : j ≤ 0.255)
    (t0 : t ≤ 0.347) (f0 : f ≤ 0.400)
    (rr : r ≤ t) (uf : 0 ≤ u) (uu : u ≤ f) :
    bound1 j r u ≤ bound1 j t f := by
  have a := sub_nonneg.mpr rr
  have b := sub_nonneg.mpr uu
  unfold bound1
  linarith only [a,b,mul_nonneg a (sub_nonneg.mpr j0),mul_nonneg a (sub_nonneg.mpr t0),
    mul_nonneg a (sub_nonneg.mpr f0),sq_nonneg (t-r),
    mul_nonneg b hj,mul_nonneg b uf,mul_nonneg b (sub_nonneg.mpr (rr.trans t0)),
    sq_nonneg (f-u)]

theorem nested1 (W j t f : ℝ) (hj : 0 ≤ j) (j0 : j ≤ 0.255)
    (t0 : t ≤ 0.347) (f0 : f ≤ 0.400) (hh : NestedTwo W j t f) :
    W ≤ bound1 j t f := by
  obtain ⟨x,R,hx,hr,all⟩ := hh
  obtain ⟨r,u,p,_,rr,uf,uu,cut⟩ := all (18/5) (by norm_num)
  refine le_trans ?_ (mono1 j t f r u hj j0 t0 f0 rr uf uu)
  unfold bound1
  linarith only [cut (2/5) (by norm_num),hx,hr,sq_nonneg (p-(-18*j/17 + 115*r/102 + 989*u/255 - 333*x/85 - 5/17)),
    sq_nonneg (x-(-730655*j/1510882 + 688275*r/755441 + 45126*u/755441 + 28925/1510882))]
#print axioms nested1
end Spec91
