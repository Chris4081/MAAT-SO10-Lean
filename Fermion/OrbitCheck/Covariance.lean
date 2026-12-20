import FourthCheck.Global4

noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Single-axis covariance bound, without a diagonalization hypothesis. -/
lemma cov_bound (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27) (c : ℝ) :
    (1+c)*quad X j - c*diagD (erased X j) ≤
    2*(T X j j)^2-c*52/27+16*c*T X j j/3-4*c*(T X j j)^2/3+
      c^2*(56/27-(T X j j)^2-(4-T X j j)^2/9) := by
  let t := T X j j
  let m := (3*t+c*(4-t))/9
  have z : loss X j j = t := by simp [loss,erase_self,t]
  have low := Finset.single_le_sum (f:=fun i => (loss X j i+c*T X i i-m)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have ex (i : Axis) : (loss X j i+c*T X i i-m)^2 =
       (1+c)*(loss X j i)^2 + c*(1+c)*(T X i i)^2 -
       c*(T (erased X j) i i)^2 - 2*m*loss X j i-2*m*c*T X i i+m^2 := by
    unfold loss; ring
  simp only [z] at low
  simp only [ex,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,loss_sum,axis_total,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 10 by rfl,nsmul_eq_mul,n] at low
  have val : ∑ i, T X i i ^2 = 56/27 := by unfold diagD at hd; rw [n] at hd; linarith
  rw [val] at low
  unfold quad diagD
  rw [erase_norm,n]
  dsimp only [m,t] at low
  linarith only [low]

lemma floor_new (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.376 ≤ wedgeSq X) : 0.1881 ≤ T X j j := by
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

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.cov_bound
#print axioms MAAT.Fock.Cap.AB.floor_new
