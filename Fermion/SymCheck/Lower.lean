import TailCheck.Global
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 21500000
set_option maxRecDepth 8192

lemma floor13592 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.3592 ≤ wedgeSq X) : 0.17476 ≤ T X j j := by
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


lemma floor_pair (q j : ℝ) (low : 0 ≤ j) (ord : 5*j ≤ q)
    (a : 1.3592 ≤ MaatisTail.g (q+1.5*j) j) : 1.24768 ≤ q+1.5*j := by
  by_contra! h
  have up : j ≤ 1.24768/6.5 := by linarith
  have f : 0 ≤ 1032+1038*j-270*(1.24768+(q+1.5*j)) := by linarith
  have b : 0 ≤ 1038*1.24768-1124-17*(1.24768/6.5+j) := by linarith
  unfold MaatisTail.g at a
  linarith only [a,mul_nonneg (sub_nonneg.mpr h.le) f,mul_nonneg (sub_nonneg.mpr up) b]

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.floor13592
