import Transfer
noncomputable section
namespace VPositive
open VZero
set_option maxHeartbeats 8500000
theorem mass_pos (W D b d c : ℝ) (data : Data W D b d c) (hw : 31/27 ≤ W+0.01275*(b+d))
    (lo : 0 ≤ D) (hi : D ≤ 0.02) :
    b+d ≤ 0.044 ∧ -0.095 ≤ c-base D b d ∧ c-base D b d ≤ 0.095 ∧
    loss D b d c ≤ 31/27+8/9*D+5/24*D^2-0.419*(b+d) := by
  have h := rough _ _ _ _ _ data
  obtain ⟨_,_,_,_,_,_,hb,hd,o,_⟩ := data
  let m := 0.22*b+0.66*d
  let n := b+0.17*d
  have mp : 0 ≤ m := by unfold m; linarith
  have np : 0 ≤ n := by unfold n; linarith
  have pre : b+d ≤ 0.06 := by
    have xx := mul_nonneg mp (show 0 ≤ 0.66-m by unfold m; linarith)
    have yy := mul_nonneg np (show 0 ≤ 1-n by unfold n; linarith)
    have zz := mul_nonneg lo (sub_nonneg.mpr hi)
    have xy := mul_nonneg lo mp
    have uv := mul_nonneg lo np
    unfold m n at *
    unfold loss top bot at h
    linarith only [xx,yy,zz,xy,uv,h,hw,hi,hb,hd,sq_nonneg (c-base D b d)]
  have cut : loss D b d c ≤ 31/27+8/9*D+5/24*D^2-0.419*(b+d)-2*(c-base D b d)^2 := by
    have xx := mul_nonneg mp (show 0 ≤ 0.04-m by unfold m; linarith)
    have yy := mul_nonneg np (show 0 ≤ 0.06-n by unfold n; linarith)
    have xy := mul_nonneg lo mp
    have uv := mul_nonneg lo np
    unfold m n at *
    unfold loss top bot
    linarith only [xx,yy,xy,uv,hb,hd]
  have z := mul_nonneg lo (sub_nonneg.mpr hi)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h,cut,hw,z,hi,sq_nonneg (c-base D b d)]
  · linarith only [h,cut,hw,z,hi,hb,hd,sq_nonneg (c-base D b d+0.095)]
  · linarith only [h,cut,hw,z,hi,hb,hd,sq_nonneg (c-base D b d-0.095)]
  · linarith only [cut,sq_nonneg (c-base D b d)]

theorem near_pos (W D b d c : ℝ) (data : Data W D b d c) (lo : 0 ≤ D) (hi : D ≤ 0.02) :
    W+0.01275*(b+d) ≤ 31/27 := by
  by_contra! big
  obtain ⟨o,cl,cu,cap⟩ := mass_pos _ _ _ _ _ data big.le lo hi
  obtain ⟨p,f,u,H,g,Z,hb,hd,_,hc,hp,hf,hu,pp,hh,mm,w,cost,vv⟩ := data
  have B : 0.3 ≤ base D b d := by unfold base; linarith
  have J : base D b d ≤ 0.339 := by unfold base; linarith
  have e1 : 0.25*c ≤ base D b d-c/2 := by linarith
  have e2 : base D b d-c/2 ≤ 0.97*c := by linarith
  have lower := sub_nonneg.mpr e1
  have upper := sub_nonneg.mpr e2
  have ch := pay _ _ _ _ _ 1.70 1.0155 cost (by linarith) (by linarith) (by linarith)
    (by linarith only [mul_nonneg lower upper,sq_nonneg (base D b d-c/2-0.25*c),
      sq_nonneg (0.97*c-(base D b d-c/2))])
  have cc : 0.70*c ≤ p+f := by
    have a1 : 0.4 ≤ 2/3-D/4-3*b/4-d/4-c/2 := by linarith
    have e3 : 0.102 ≤ base D b d-c/2 := by linarith
    have p0 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr e3)
    by_contra! bad
    linarith only [bad,hf,hp,cu,J,pp,p0,a1,e3,mul_nonneg hp (show 0 ≤ 0.31-p by linarith)]
  have drop0 := drop (p+f) u c H 1.70 (by linarith) hu hc (by linarith) hh
  have bound := pow_le_pow_left₀ (show 0 ≤ 4*(p+f+c) by linarith) mm 2
  unfold loss at cap
  linarith only [cap,w,bound,drop0,ch,vv hi,hb,hd,big,lo,mul_nonneg lo (sub_nonneg.mpr hi)]


theorem close_near (W D b d c e v : ℝ) (s : Split W D b d c)
    (lo : 0 ≤ D) (hi : D ≤ 1/50) (he : 0 ≤ e)
    (deg : b+2*c+3*d+4*e=4/3+D)
    (mix : v^2 ≤ (4*e+6*c)*(b+d)) :
    W+v^2/750 ≤ 31/27 ∧ W+v^2/320 ≤ 31/27 := by
  have data := toData _ _ _ _ _ s
  have cap := near_pos _ _ _ _ _ data lo (by linarith)
  obtain ⟨_,_,_,_,_,_,hb,hd,_⟩ := data
  have u := mul_le_mul_of_nonneg_right (show 4*e+6*c ≤ 4.06 by linarith)
    (add_nonneg hb hd)
  constructor <;> linarith only [cap,mix,u,hb,hd]

#print axioms mass_pos
#print axioms near_pos
#print axioms close_near
end VPositive
