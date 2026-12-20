import TailCheck.Global
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 21500000
set_option maxRecDepth 8192

lemma hull13592 {W p M a b c d e f g h i j : ℝ} (input : Constraints W p M a b c d e f g h i j)
    (claim : 1.3592 ≤ W) (ll : 0.17476 ≤ j) (tail : 1.24768 ≤ f+g+h+i+j+1.5*j)
    (qmin : 0.95975 ≤ f+g+h+i+j)
    (strong : 1.3592+(60/59)*(f^2+g^2+h^2+i^2-(f+g+h+i)^2/4) ≤
      MaatisTail.g (f+g+h+i+j+1.5*j) j) :
    let L := a+b+c+d
    let P := (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2
    L ≤ 2.78768 ∧ ((2.5271 ≤ L ∧ P ≤ 0.5933) ∨ (2.5248 ≤ L ∧ P ≤ 0.5888)) := by
  dsimp only
  obtain ⟨ord,sum,pur,_,_,_,ha,_⟩ := input
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh : a ≤ 0.69692 := by
    by_contra! h
    linarith only [h,claim,ha.2,sq_nonneg (a-0.69692)]
  let L := a+b+c+d
  have up : a^2+b^2+c^2+d^2 ≤ (0.69692+e)*L-4*0.69692*e := by
    unfold L
    have est (x : ℝ) (r : e ≤ x) (t : x ≤ 0.69692) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c (by linarith) (by linarith),est d o4 (by linarith)]
  have lo : e^2+f^2+g^2+h^2+i^2+j^2 ≤ (e+0.17476)*(4-L)-6*(0.17476)*e := by
    have s : 4-L=e+f+g+h+i+j := by unfold L;linarith only [sum]
    rw [s]
    have est (x : ℝ) (r : 0.17476 ≤ x) (t : x ≤ e) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est f (by linarith) o5,est g (by linarith) (by linarith),
      est h (by linarith) (by linarith),est i (by linarith) (by linarith),est j ll (by linarith)]
  have dl : 4*e ≤ L := by unfold L;linarith only [o1,o2,o3,o4]
  have low : 2.44 ≤ L := by linarith only [up,lo,pur,dl]
  have top : L ≤ 2.78768 := by unfold L;linarith only [o1,o2,o3,hh]
  have lowd : L-3*0.69692 ≤ d := by unfold L;linarith only [hh,o1,o2]
  have uu : a^2+b^2+c^2+d^2 ≤ (0.69692+d)*L-4*0.69692*d := by
    unfold L
    have est (x : ℝ) (r : d ≤ x) (t : x ≤ 0.69692) := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t)
    linarith only [est a (by linarith) hh,est b (by linarith) (by linarith),
      est c o3 (by linarith)]
  have ex : (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 =
       4-2*L+(a^2+b^2+c^2+d^2) := by unfold L;ring
  let P := (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2
  have B : a^2+b^2+c^2+d^2 ≤ 3*0.69692^2+(L-3*0.69692)^2 := by
    linarith only [uu,mul_nonneg (sub_nonneg.mpr lowd) (sub_nonneg.mpr top)]
  by_cases large : 2.5271 ≤ L
  · have pm : P ≤ 0.5933 := by
      unfold P; linarith only [ex,B,large,mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr top)]
    exact ⟨top,Or.inl ⟨large,pm⟩⟩
  let q := 4-L-e
  have Q : q=f+g+h+i+j := by unfold q L;linarith only [sum]
  have h0 : 0 ≤ L-2.44 := by linarith only [low]
  have h1 : 0 ≤ 2.5271-L := by linarith only [large]
  have h4 : 0 ≤ j-0.17476 := by linarith only [ll]
  have h5 : 0 ≤ q-5*j := by linarith only [Q,o6,o7,o8,o9]
  have h6 : 0 ≤ q+1.5*j-1.24768 := by linarith only [Q,tail]
  have h7 : 0 ≤ q-0.95975 := by linarith only [Q,qmin]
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
  unfold MaatisTail.g at strong
  rw [← Q,show f+g+h+i=q-j by linarith only [Q]] at strong
  unfold q at sq h5 h6 h7 h8 strong
  have cut0 : 0.17476 ≤ e := by linarith only [o5,o6,o7,o8,o9,ll]
  have cut1 : 0.38 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.17476 := sub_nonneg.mpr cut0
    have h3 : 0 ≤ 0.38-e := sub_nonneg.mpr miss.le
    linarith only [h3,mul_nonneg h0 h1,mul_nonneg h1 h8,mul_nonneg h1 h9,B,lo,pur]
  have cut2 : 0.42 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.38 := sub_nonneg.mpr cut1
    have h3 : 0 ≤ 0.42-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h0 h3,mul_nonneg h1 h2,mul_nonneg h2 h3,mul_nonneg h4 h5,mul_nonneg h4 h7,B,sq,lo,pur]
  have cut3 : 0.43 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.42 := sub_nonneg.mpr cut2
    have h3 : 0 ≤ 0.43-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h0 h3,mul_nonneg h1 h2,mul_nonneg h2 h3,mul_nonneg h3 h8,mul_nonneg h4 h5,mul_nonneg h4 h7,B,sq,pur]
  have cut4 : 0.434 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.43 := sub_nonneg.mpr cut3
    have h3 : 0 ≤ 0.434-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h3 h8,mul_nonneg h4 h5,mul_nonneg h4 h7,B,sq,pur]
  have cut5 : 0.436 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.434 := sub_nonneg.mpr cut4
    have h3 : 0 ≤ 0.436-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h3 h8,mul_nonneg h4 h5,mul_nonneg h4 h7,B,sq,pur]
  have cut6 : 0.437 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.436 := sub_nonneg.mpr cut5
    have h3 : 0 ≤ 0.437-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h4 h5,mul_nonneg h4 h7,up,B,sq,pur]
  have cut7 : 0.439 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.437 := sub_nonneg.mpr cut6
    have h3 : 0 ≤ 0.439-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h2 h5,mul_nonneg h2 h6,mul_nonneg h4 h5,mul_nonneg h4 h7,mul_nonneg h4 h9,up,sq,pur]
  have cut8 : 0.445 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.439 := sub_nonneg.mpr cut7
    have h3 : 0 ≤ 0.445-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h2 h5,mul_nonneg h2 h6,mul_nonneg h4 h5,mul_nonneg h4 h7,mul_nonneg h4 h9,up,sq,pur]
  have cut9 : 0.455 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.445 := sub_nonneg.mpr cut8
    have h3 : 0 ≤ 0.455-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h2 h6,mul_nonneg h4 h5,mul_nonneg h4 h7,mul_nonneg h4 h9,up,sq,pur]
  have cut10 : 0.47 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.455 := sub_nonneg.mpr cut9
    have h3 : 0 ≤ 0.47-e := sub_nonneg.mpr miss.le
    linarith only [h4,mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h4 h5,mul_nonneg h4 h7,up,sq,strong,pur]
  have cut11 : 0.49 ≤ e := by
    by_contra! miss
    have h2 : 0 ≤ e-0.47 := sub_nonneg.mpr cut10
    have h3 : 0 ≤ 0.49-e := sub_nonneg.mpr miss.le
    linarith only [mul_nonneg h0 h1,mul_nonneg h1 h2,mul_nonneg h1 h4,mul_nonneg h1 h8,mul_nonneg h2 h3,mul_nonneg h2 h5,mul_nonneg h3 h4,mul_nonneg h4 h5,up,sq,strong,pur]
  have h2 : 0 ≤ e-0.49 := sub_nonneg.mpr cut11
  have last : 2.5248 ≤ L := by
    linarith only [h2,mul_nonneg h0 h1,mul_nonneg h0 h5,mul_nonneg h1 h2,mul_nonneg h1 h4,mul_nonneg h2 h5,mul_nonneg h2 h7,mul_nonneg h4 h5,up,sq,strong,pur]
  have pm : P ≤ 0.5888 := by
    unfold P
    linarith only [up,ex,mul_nonneg h2 (sub_nonneg.mpr top),last]
  exact ⟨top,Or.inr ⟨last,pm⟩⟩
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.hull13592
