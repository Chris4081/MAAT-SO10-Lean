import OrbitCheck.Five
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- Two distinct tangent lines for the two groups of remaining axes. -/
lemma balance (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    let t := T X 5 5
    let B := fourTail X
    let U := fourTail (erased X 5)
    4*wedgeSq X + 6*en (portion X 5) ≤
      7.5*(52/27)-18*(1-t)^2+45*t^2 - 4.5*(
        2.5*t^2 - 5/3*(56/27-t^2) + 5*0.155*B + 5*0.495*(4-t-B)
        -3*0.155*U-3*0.495*(4*(1-t)-U)-1.5*(4*0.155^2+5*0.495^2)) := by
  let Y := erased X 5
  let v (i : Axis) := 2.5*(loss X 5 i)^2-(T Y i i)^2
  have est (i : Axis) (r : ℝ) :
      -5/3*(T X i i)^2 + 5*r*T X i i - 3*r*T Y i i - 1.5*r^2 ≤ v i := by
    unfold v loss
    change _ ≤ 2.5*(T X i i-T Y i i)^2 - (T Y i i)^2
    linarith only [sq_nonneg (T Y i i - 5/3*T X i i + r)]
  have zm : T Y 5 5 = 0 := erase_self X 5
  have fm : v 5 = 2.5*(T X 5 5)^2 := by simp [v,loss,Y,erase_self]
  have tx := axis_total X
  have ty := axis_total Y
  have sy : N Y = 1-T X 5 5 := by rw [← n];exact erase_norm X 5
  rw [n,tenSum] at tx
  rw [sy,tenSum,zm] at ty
  have xx : ∑ i, T X i i ^2 = 56/27 := by unfold diagD at hd;rw [n] at hd;linarith
  rw [tenSum] at xx
  have rv : ∑ i, v i = 2.5*(4*(T X 5 5)^2-quad X 5) -
       (4*(1-T X 5 5)^2-diagD Y) := by
    simp only [v,Finset.sum_sub_distrib,← Finset.mul_sum,quad,diagD,sy]
    ring
  have sc := scaled X 5 2.5 (by norm_num)
  rw [hd,erase_wedge] at sc
  have base : 4*wedgeSq X+6*en (portion X 5) ≤
      7.5*(52/27)-18*(1-T X 5 5)^2+45*(T X 5 5)^2 - 4.5*(∑ i, v i) := by
    rw [rv]; unfold Y; linarith only [sc]
  rw [tenSum,fm] at base
  dsimp only [fourTail]
  linarith only [tx,ty,xx,base,est 1 0.155,est 2 0.155,est 3 0.155,est 4 0.155,
      est 0 0.495,est 6 0.495,est 7 0.495,est 8 0.495,est 9 0.495]

lemma bottom_five (X : Four) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.368 ≤ wedgeSq X) (ord : 4*T X 5 5 ≤ fourTail X) :
    0.963 ≤ fourTail X+T X 5 5 := by
  have q := balance X n hd
  dsimp only at q
  have a := remaining_four X n
  have b := incident X 5
  rw [n] at b
  by_contra! h
  have k : T X 5 5 ≤ 0.1926 := by linarith only [ord,h]
  have p := floor1368 X 5 n hd hi
  have m := mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr k)
  linarith only [h,hi,k,m,q,a,b,p,sq_nonneg (fourTail (erased X 5)-2*(1-T X 5 5)+1.14)]

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.bottom_five
