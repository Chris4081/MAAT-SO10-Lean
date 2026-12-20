import OrbitCheck.Result
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma floor1360 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.36 ≤ wedgeSq X) : 0.1754 ≤ T X j j := by
  have a := scaled X j 2.2 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  have e := cov_bound X j n hd 0.133
  have ht : 0 ≤ T X j j := by rw [← tri_norm]; exact en_pos _
  by_contra! h
  linarith only [a,b,c,hi,e,h,ht,mul_nonneg ht (sub_nonneg.mpr h.le)]

lemma simultaneous_five (X : Four) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.36 ≤ wedgeSq X) (ord : 4*T X 5 5 ≤ fourTail X) :
    1.243 ≤ fourTail X+T X 5 5+1.5*T X 5 5 := by
  have q := balance X n hd
  dsimp only at q
  have a := remaining_four X n
  have b := incident X 5
  rw [n] at b
  by_contra! h
  have k : T X 5 5 ≤ 0.1913 := by linarith only [ord,h]
  have p := floor1360 X 5 n hd hi
  have m := mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr k)
  linarith only [h,hi,k,m,q,a,b,p,sq_nonneg (fourTail (erased X 5)-2*(1-T X 5 5)+1.14)]


end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.simultaneous_five
