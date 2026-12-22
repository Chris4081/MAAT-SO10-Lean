import Closure
noncomputable section
namespace VZero
set_option maxHeartbeats 8500000
theorem near_equal (W D b d c : ℝ) (data : Data W D b d c) (lo : 0 ≤ D) (hi : D ≤ 0.02) (big : W=31/27) :
    D=0 ∧ b=0 ∧ d=0 ∧ c=1/3 := by
  have big0 := big.ge
  have hw := rough _ _ _ _ _ data
  obtain ⟨o,cl,cu,cap⟩ := mass _ _ _ _ _ data big0 lo hi
  obtain ⟨p,f,u,H,g,Z,hb,hd,_,hc,hp,hf,hu,pp,hh,mm,w,cost,vv⟩ := data
  have B : 0.3 ≤ base D b d := by unfold base; linarith
  have J : base D b d ≤ 0.339 := by unfold base; linarith
  have e1 : 0.25*c ≤ base D b d-c/2 := by linarith
  have e2 : base D b d-c/2 ≤ 0.97*c := by linarith
  have lower := sub_nonneg.mpr e1
  have upper := sub_nonneg.mpr e2
  have ch := pay _ _ _ _ _ 1.70 1.02 cost (by linarith) (by linarith) (by linarith)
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
  have aux : 0.005*D+0.007*(b+d) ≤ 0 := by
    linarith only [cap,w,bound,drop0,ch,vv hi,hb,hd,big,lo,mul_nonneg lo (sub_nonneg.mpr hi)]
  have eqd : D=0 := by linarith only [aux,hb,hd,lo]
  have eqb : b=0 := by linarith only [aux,hb,hd,lo]
  have eqf : d=0 := by linarith only [aux,hb,hd,lo]
  refine ⟨eqd,eqb,eqf,?_⟩
  rw [eqd,eqb,eqf] at hw
  unfold loss base top bot at hw
  have sq : (c-1/3)^2 ≤ 0 := by linarith only [hw,big]
  nlinarith only [sq]

theorem equality (cover : Cover) (D b d c m y : ℝ)
    (s : Split (31/27) D b d c) (mix : Mixture m y D)
    (large : 2.36 < 8/3-D) (d0 : 0 ≤ D)
    (block : (31:ℝ)/27=m^2+y^2) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (del : 2*y^2 ≤ (4/3+D)^2/4) : D=0 ∧ b=0 ∧ d=0 ∧ c=1/3 := by
  by_cases sm : D ≤ 0.02
  · exact near_equal _ _ _ _ _ (toData _ _ _ _ _ s) d0 sm rfl
  have ub : D ≤ 23/75 := by linarith
  obtain ⟨h,i,j⟩ := slope m y (31/27) D hm hy block le_rfl d0 ub del
  exact False.elim (transfer_cover cover m y D mix (by linarith) ub h hy j block.le)
#print axioms near_equal
#print axioms equality
end VZero
