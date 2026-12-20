import SymCheck.Symmetric
import TailCheck.Parity
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def cross0 (X : Four) := ∑ j ∈ lowerFive,loss X j 0
lemma loss_mass (X : Four) (j i : Axis) :
    loss X j i = ∑ s,(hit j s:ℝ)*(hit i s:ℝ)*measure4 X s := by
  have e : erased X j = dilate X j 0 := by funext a;simp [erased,dilate]
  rw [loss,occ_mass,occ_mass,← Finset.sum_sub_distrib,e]
  apply Finset.sum_congr rfl
  intro s _
  by_cases a : j ∈ s <;> simp [measure4,hit,amp_dilate,a]
lemma cross0_moment (X : Four) :
    cross0 X = ∑ s,(n5 s:ℝ)*(hit 0 s:ℝ)*measure4 X s := by
  simp only [cross0,loss_mass,n5,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
lemma occ_joint (X : Four) (n : N X=1) (a b c d e k : ℝ)
    (test : ∀ i j : ℕ, j ≤ 1 → i+j ≤ 4 →
        a*i + b*j + c*((i+j)%2:ℕ) + d*(i:ℝ)^2 + e*(i:ℝ)*j ≤ k) :
    a*q5 X+b*T X 0 0+c*O X+d*moment5 X+e*cross0 X ≤ k := by
  have mu : ∑ s, measure4 X s = 1 := by
    simpa only [measure4,pow_two,en,br] using (amp_norm X).trans n
  conv_rhs => rw [← mul_one k,← mu]
  simp only [cross0_moment,occ_odd,occ_first,occ_mass,moment5,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : amp0 X s=0
  · simp [measure4,h]
  have z := occ_level X s h
  have lim : hit 0 s ≤ 1 := by unfold hit;split <;> decide
  have p : isOdd4 s = ((n5 s+hit 0 s)%2:ℕ) := by
    unfold isOdd4
    split
    · rw [show (n5 s+hit 0 s)%2=1 by omega]; norm_num
    · rw [show (n5 s+hit 0 s)%2=0 by omega]; norm_num
  rw [p]
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (test _ _ lim (by omega)) (sq_nonneg _)
theorem joint_parity (X : Four) (n : N X=1) :
    3*O X ≤ 4*q5 X+3*T X 0 0-moment5 X-2*cross0 X ∧
    4*q5 X+3*T X 0 0-moment5 X-2*cross0 X ≤ 4-O X ∧
    0 ≤ cross0 X ∧ cross0 X ≤ min (3*T X 0 0) (q5 X) := by
  have a := occ_joint X n (-4) (-3) 3 1 2 0 (by
    intro i j hj h; have hi : i ≤ 4 := by omega
    interval_cases j <;> interval_cases i <;> norm_num at *)
  have b := occ_joint X n 4 3 1 (-1) (-2) 4 (by
    intro i j hj h; have hi : i ≤ 4 := by omega
    interval_cases j <;> interval_cases i <;> norm_num at *)
  have c := occ_joint X n 0 0 0 0 (-1) 0 (by
    intro i j hj h; have hi : i ≤ 4 := by omega
    interval_cases j <;> interval_cases i <;> norm_num at *)
  have d := occ_joint X n 0 (-3) 0 0 1 0 (by
    intro i j hj h; have hi : i ≤ 4 := by omega
    interval_cases j <;> interval_cases i <;> norm_num at *)
  have e := occ_joint X n (-1) 0 0 0 1 0 (by
    intro i j hj h; have hi : i ≤ 4 := by omega
    interval_cases j <;> interval_cases i <;> norm_num at *)
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],
    le_min (by linarith only [d]) (by linarith only [e])⟩
lemma high_kept (X : Four) (n : N X=1) (j : Axis) :
    5/4*(highDev X j 0)^2 ≤ VU X j := by
  have a := two_groups (fun i => T X i i)
  have b := two_groups (fun i => T (erased X j) i i)
  rw [axis_total,n] at a
  rw [axis_total,erase_norm,n] at b
  have h : (∑i ∈ upperFive,highDev X j i)=0 := by
    simp only [highDev,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,cnt5,q5]
    linarith only [a,b]
  have z : (0:Axis) ∈ upperFive := by decide
  rw [← Finset.add_sum_erase _ _ z] at h
  have p := squares_group (upperFive.erase 0) (highDev X j) 4 (by norm_num)
     (by rw [show (upperFive.erase 0).card=4 by decide];norm_num)
  rw [show (∑i ∈ upperFive.erase 0,highDev X j i)= -highDev X j 0 by linarith only [h]] at p
  rw [VU,← Finset.add_sum_erase _ _ z]
  linarith only [p]
def jump (X : Four) := T X 0 0-Cut.H X/4+3/40*(5*cross0 X-4*q5 X+moment5 X)
theorem joint_rest (X : Four) (n : N X=1) :
    6/25*(jump X)^2 ≤ 3/50*∑ j ∈ lowerFive,VU X j := by
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have hi : (∑i ∈ upperFive,T X i i)=T X 0 0+Cut.H X := by
    unfold upperFive Cut.H
    rw [Finset.sum_insert (by decide : (0:Axis) ∉ ({6,7,8,9}:Finset Axis)),
        Finset.sum_insert (by decide : (6:Axis) ∉ ({7,8,9}:Finset Axis)),
        Finset.sum_insert (by decide : (7:Axis) ∉ ({8,9}:Finset Axis)),
        Finset.sum_insert (by decide : (8:Axis) ∉ ({9}:Finset Axis)),Finset.sum_singleton]
    ring
  have a := two_groups (fun i => T X i i)
  rw [axis_total,n,hi] at a
  have u : ∑ j ∈ lowerFive,T X j j = q5 X := rfl
  rw [u] at a
  have eq : (∑j ∈ lowerFive,highDev X j 0)=4*jump X := by
    simp only [highDev,jump,cross0,loss,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_div,Finset.sum_const,nsmul_eq_mul,num,deletion_moment,u]
    linarith only [a]
  have v := Finset.sum_le_sum (s:=lowerFive) (fun j _ => high_kept X n j)
  rw [← Finset.mul_sum] at v
  have w := squares_group lowerFive (fun j => highDev X j 0) 5 (by norm_num) num
  rw [eq] at w
  linarith only [v,w]
theorem joint_bound (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    wedgeSq X + 403/20000*(moment5 X-r0 (q5 X))^2 + 273/488*v5 X
       +671/3000*(∑ j ∈ lowerFive,(offset5 X j)^2)
       +59/200*hsq X+6/25*(jump X)^2 ≤ curve5 (q5 X) := by
  linarith only [symmetric5 X n hd,joint_rest X n]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.joint_bound
#print axioms MAAT.Fock.Cap.AB.joint_parity
