import BridgeCheck.Tail
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma hull1360 {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 1.36 ≤ W) (ll : 0.1754 ≤ j) (tail : 1.243 ≤ f+g+h+i+j+1.5*j) :
    let L := a+b+c+d
    let P := (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2
    2.522 ≤ L ∧ L ≤ 2.7868 ∧
    P ≤ 0.592 ∧ P ≤ 0.586+(L-2.522) := by
  dsimp only
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a ≤ 0.6967 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.6967)]
  let L := a+b+c+d
  have up : a^2+b^2+c^2+d^2 ≤ (0.6967+e)*L-4*0.6967*e := by
    unfold L
    have est (x : ℝ) (r : e ≤ x) (t : x ≤ 0.6967) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c (by linarith) (by linarith),est d o4 (by linarith)]
  have lo : e^2+f^2+g^2+h^2+i^2+j^2 ≤ (e+0.1754)*(4-L)-6*(0.1754)*e := by
    have s : 4-L=e+f+g+h+i+j := by unfold L;linarith only [sum]
    rw [s]
    have est (x : ℝ) (r : 0.1754 ≤ x) (t : x ≤ e) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est f (by linarith) o5,est g (by linarith) (by linarith),
      est h (by linarith) (by linarith),est i (by linarith) (by linarith),est j ll (by linarith)]
  have dl : 4*e ≤ L := by unfold L;linarith only [o1,o2,o3,o4]
  have low : 2.44 ≤ L := by linarith only [up,lo,pur,dl]
  have top : L ≤ 2.7868 := by unfold L;linarith only [o1,o2,o3,hh]
  have lowd : L-3*0.6967 ≤ d := by unfold L;linarith only [hh,o1,o2]
  have uu : a^2+b^2+c^2+d^2 ≤ (0.6967+d)*L-4*0.6967*d := by
    unfold L
    have est (x : ℝ) (r : d ≤ x) (t : x ≤ 0.6967) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c o3 (by linarith)]
  have ex : (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 =
       4-2*L+(a^2+b^2+c^2+d^2) := by unfold L;ring
  let P := (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2
  have B : a^2+b^2+c^2+d^2 ≤ 3*0.6967^2+(L-3*0.6967)^2 := by
    linarith only [uu,mul_nonneg (sub_nonneg.mpr lowd) (sub_nonneg.mpr top)]
  by_cases large : 2.528 ≤ L
  · have pm : P ≤ 0.592 := by
      unfold P; linarith only [ex,B,large,mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr top)]
    exact ⟨by linarith only [large],top,pm,show P ≤ 0.586+(L-2.522) by linarith only [large,pm]⟩
  let q := 4-L-e
  have Q : q=f+g+h+i+j := by unfold q L;linarith only [sum]
  have h0 : 0 ≤ L-2.44 := by linarith only [low]
  have h1 : 0 ≤ 2.528-L := by linarith only [large]
  have h4 : 0 ≤ j-0.1754 := by linarith only [ll]
  have h5 : 0 ≤ q-5*j := by linarith only [Q,o6,o7,o8,o9]
  have h6 : 0 ≤ q+1.5*j-1.243 := by linarith only [Q,tail]
  have h7 : 0 ≤ q-0.956 := by linarith only [h5,h6]
  have h8 : 0 ≤ 5*e-q := by linarith only [Q,o5,o6,o7,o8,o9]
  have h9 : 0 ≤ L-4*e := by linarith only [dl]
  have sq : f^2+g^2+h^2+i^2+j^2 ≤ (q-4*j)^2+4*j^2 := by
    rw [Q]
    have b0 : 0 ≤ i-j := by linarith only [o9]
    have c0 : 0 ≤ h-j := by linarith only [o8,o9]
    have d0 : 0 ≤ g-j := by linarith only [o7,o8,o9]
    have e0 : 0 ≤ f-j := by linarith only [o6,o7,o8,o9]
    linarith only [mul_nonneg e0 d0,mul_nonneg e0 c0,mul_nonneg e0 b0,mul_nonneg d0 c0,
      mul_nonneg d0 b0,mul_nonneg c0 b0]
  have left : 0.38 ≤ e := by
    by_contra! h
    have h3 : 0 ≤ 0.38-e := by linarith only [h]
    linarith only [h3,mul_nonneg h0 h1,mul_nonneg h1 h3,up,lo,B,pur,large]
  have mid : 0.435 ≤ e := by
    by_contra! h
    have h2 : 0 ≤ e-0.38 := by linarith only [left]
    have h3 : 0 ≤ 0.435-e := by linarith only [h]
    unfold q at sq h5 h7
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h2 h3,mul_nonneg h4 h5,
      mul_nonneg h4 h7,up,lo,B,sq,pur,large]
  have right : 0.46 ≤ e := by
    by_contra! h
    have h2 : 0 ≤ e-0.435 := by linarith only [mid]
    have h3 : 0 ≤ 0.46-e := by linarith only [h]
    unfold q at sq h5 h6 h7
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h0 h3,mul_nonneg h1 h2,mul_nonneg h2 h3,
      mul_nonneg h2 h6,mul_nonneg h4 h5,mul_nonneg h4 h7,mul_nonneg h4 h9,up,sq,pur,large]
  have bound (z : ℝ) (hz : z ≤ e) : P ≤ 4-2*L+(0.6967+z)*L-4*0.6967*z := by
    unfold P
    linarith only [up,ex,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr top)]
  by_cases k : e ≤ 0.48
  · have h2 : 0 ≤ e-0.46 := by linarith only [right]
    have h3 : 0 ≤ 0.48-e := by linarith only [k]
    have near : 2.526 ≤ L := by
      unfold q at sq h5 h6 h7
      linarith only [h4,mul_nonneg h0 h1,mul_nonneg h0 h3,mul_nonneg h1 h2,mul_nonneg h2 h3,
        mul_nonneg h2 h6,mul_nonneg h4 h5,mul_nonneg h4 h7,mul_nonneg h4 h9,up,sq,pur]
    have pm : P ≤ 0.588 := by linarith only [near,bound _ right]
    exact ⟨by linarith only [near],top,by linarith only [pm],
      show P ≤ 0.586+(L-2.522) by linarith only [near,pm]⟩
  have h2 : 0 ≤ e-0.48 := by linarith only [k]
  have last : 2.522 ≤ L := by
    unfold q at sq h5 h6 h8
    linarith only [mul_nonneg h0 h6,mul_nonneg h1 h5,mul_nonneg h2 h5,mul_nonneg h2 h6,
      mul_nonneg h4 h5,mul_nonneg h4 h6,mul_nonneg h4 h9,mul_nonneg h6 h8,up,sq,pur]
  have pm : P ≤ 0.586 := by linarith only [last,bound 0.48 (le_of_not_ge k)]
  exact ⟨last,top,by linarith only [pm],show P ≤ 0.586+(L-2.522) by linarith only [last,pm]⟩

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.hull1360
