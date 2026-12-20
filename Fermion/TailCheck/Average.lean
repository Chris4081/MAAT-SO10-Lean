import TailCheck.Variance
import TailCheck.Parity
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion MaatisTail
set_option maxHeartbeats 4500000

lemma v4_sum (X : Four) : ∑ j ∈ lowerFive,v4 X j=15/4*v5 X := by
  let S := ∑ i ∈ lowerFive, (T X i i)^2
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have part (j : Axis) (hj : j ∈ lowerFive) : v4 X j=S-(T X j j)^2-(q5 X-T X j j)^2/4 := by
    unfold v4
    rw [show ∑ i ∈ lowerFive.erase j, (T X i i)^2 = S-(T X j j)^2 by
      rw [eq_sub_iff_add_eq,add_comm]
      exact Finset.add_sum_erase lowerFive (fun i => (T X i i)^2) hj]
  rw [Finset.sum_congr rfl part]
  have z : ∑ i ∈ lowerFive,T X i i = q5 X := rfl
  simp only [v5,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,num,z]
  unfold S;ring

theorem retained5 (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    wedgeSq X + 403/20000*(moment5 X-r0 (q5 X))^2 + 403/4000*spread X + 50533/95108*v5 X ≤
      curve5 (q5 X) := by
  let q := q5 X
  have num : (lowerFive.card:ℝ)=5 := by rw [show lowerFive.card=5 by decide];norm_num
  have zero : ∑ i ∈ lowerFive,(T X i i-q/5) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,num]
    change q-_=0
    ring
  have r : ∑ j ∈ lowerFive, rest5 X j = -(moment5 X-r0 q) := by
    have d := deletion_moment X
    have s : ∑ j ∈ lowerFive,T X j j = q := rfl
    simp only [rest5,MaatisTail.center,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.sum_div,Finset.sum_const,nsmul_eq_mul,num,d,s]
    unfold r0 q;ring
  have total : spread X = (∑ j ∈ lowerFive, (rest5 X j)^2) - (moment5 X-r0 q)^2/5 := by
    unfold spread
    simp only [add_sq,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,r,
      Finset.sum_const,nsmul_eq_mul,num]
    unfold q;ring
  have gap (j : Axis) (hj : j ∈ lowerFive) :
      wedgeSq X+403/800*(rest5 X j)^2+(60/59)*v4 X j ≤
        curve5 q+(1865/1612)*(T X j j-q/5)^2+
          (114*q/403+212/403+1865*q/4030)*(T X j j-q/5) := by
    have z := variance_tail X n hd j hj
    unfold MaatisTail.g rest5 at z
    unfold rest5 curve5 q
    linarith only [z]
  have z := Finset.sum_le_sum gap
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,num,zero] at z
  unfold v5
  unfold q at z total
  have v := v4_sum X
  unfold v5 at v
  linarith only [z,total,v]

theorem combined (X : Four) (n : N X=1) (hd : diagD X=52/27) :
    let q := q5 X
    let o := O X
    let e := T X 0 0
    let low := max (3*q-2) (2*q-min (e+o) (2-e-o))
    let hi := min (4*q-3*|o-e|) (8+2*q-4*(o+e)-|o-e|)
    let dist := max 0 (max (low-r0 q) (r0 q-hi))
    wedgeSq X + 403/20000*dist^2 + 403/4000*spread X + 50533/95108*v5 X ≤ curve5 q := by
  dsimp only
  obtain ⟨p,h,_,l,_,u,_⟩ := parity5 X n
  rw [add_comm (O X),sub_right_comm 2] at u
  have ab := le_abs_self (moment5 X-r0 (q5 X))
  have ba := neg_le_abs (moment5 X-r0 (q5 X))
  have low := max_le l u
  have hi := le_min p h
  have x := max_le_max (sub_le_sub_right low (r0 (q5 X))) (sub_le_sub_left hi (r0 (q5 X)))
  have a := max_le (abs_nonneg (moment5 X-r0 (q5 X)))
    (x.trans (max_le ab (by linarith only [ba])))
  have b := pow_le_pow_left₀ (le_max_left _ _) a 2
  rw [sq_abs] at b
  linarith only [retained5 X n hd,b]

theorem q_floor (X : Four) (n : N X=1) (hd : diagD X=52/27) (hi : 1.3595 ≤ wedgeSq X) :
    0.96007 ≤ q5 X := by
  have a := retained5 X n hd
  have b : 0 ≤ spread X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c : 0 ≤ v5 X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold curve5 at a
  by_contra! h
  linarith only [a,b,c,h,hi,sq_nonneg (moment5 X-r0 (q5 X)),sq_nonneg (q5 X-0.96007)]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.retained5
#print axioms MAAT.Fock.Cap.AB.combined
#print axioms MAAT.Fock.Cap.AB.q_floor
