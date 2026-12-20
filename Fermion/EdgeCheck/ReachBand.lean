import EdgeCheck.General
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
lemma reach_pair (X : Four) (hm : 0 < en (core X)) {D : ℝ} (hd : 0 ≤ D)
    (h : en (core X)*N (C X)*(4*N (C X)-2*D) ≤ 3*br (oct0 (C X)) (core X)^2)
    {w : Coeff} (hw : skew w) (iw : inside w) {v : Coeff} (hv : skew v) (cv : cross v) {x : Space} (a : freeO x=x) :
    br (kill v x) (kill w (eat (C X) full))^2 ≤ norm2 v*(norm2 w*(0.51*N (C X)+3.125*D))*en x := by
  let y := kill w (eat (C X) full)
  let p := fun i : Axis => if i.val<6 then rowTake v i y else 0
  let q := fun i : Axis => if i.val<6 then put i x else 0
  have s : ∑ i, br (p i) (q i)=br (kill v x) y := by
    have t := outer_pair hv cv y x
    rw [dual_pair] at t
    rw [t]
    apply Finset.sum_congr rfl
    intro i _
    unfold p q
    split <;> simp
  have d : ∑ i, en (q i)=en x := by
    rw [← show (∑ i : Axis, if i.val<6 then en (put i x) else 0)=en x by rw [free_energy,a];rfl]
    apply Finset.sum_congr rfl
    intro i _
    unfold q
    split <;> simp [en]
  have g : ∑ i, en (p i) ≤ norm2 v*(norm2 w*(0.51*N (C X)+3.125*D)) := by
    rw [← outer_norm hv cv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    unfold p
    split
    · rename_i hi
      have r : innerRow v i := fun j hj => cv i j (by simp [hi,hj])
      have j := (balance_general X hm (D:=0.51*N (C X)+3.125*D)
        (by linarith only [nn (C X),hd]) (by
          linarith only [h,mul_nonneg hm.le (sq_nonneg (0.01*N (C X)-3.125*D))]) r).1
      have b : kill w (kill w (rowTake v i (eat (C X) full)))=0 := by
        rw [← (commuteInner hw iw r _).2,← (commuteInner hw iw r _).2,kill2 X hw iw]
        simp [rowTake]
      rw [show y=kill w (eat (C X) full) from rfl,(commuteInner hw iw r _).2]
      unfold rn at j
      linarith only [kbound hw b,mul_le_mul_of_nonneg_left j (norm2_nn w)]
    · simp [en]
  have cs := sum_cs p q
  rw [s,d] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right g (en_pos _))

lemma reachCost {M c d Z w k j D : ℝ} (hm : 0 < M) (hc : 0 ≤ c) (bd : 0 < d*Z)
    (hd : 0 ≤ D) (mid : M*(c-2*D) ≤ k)
    (pair : j^2 ≤ Z*(M*(0.51*c+3.125*D))*(M*d))
    (h : ∀ t : ℝ, t*w*M ≤ M*c-k+2*t*j+1.5*t^2*M*(d*Z)) :
    w^2 ≤ (2.3182*c+114.21*D)*d*Z := by
  have b : 0 ≤ M*c := mul_nonneg hm.le hc
  have q (t : ℝ) : 2*t*j ≤ (0.046364*c+0.2842*D)*M+11*t^2*M*(d*Z) := by
    by_contra! h
    linarith only [mul_pos (sub_pos.mpr h) (show 0<2*t*j+((0.046364*c+0.2842*D)*M+11*t^2*M*(d*Z)) by
      linarith only [h,b,mul_nonneg hm.le hd,mul_nonneg (sq_nonneg t) (mul_nonneg hm.le bd.le)]),
      mul_le_mul_of_nonneg_left pair (sq_nonneg t), mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg M)) (mul_nonneg bd.le hc),mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg M)) (mul_nonneg bd.le hd),sq_nonneg ((0.046364*c+0.2842*D)*M-11*t^2*M*(d*Z))]
  have z (t : ℝ) : t*w ≤ (0.046364*c+2.2842*D)+12.5*t^2*(d*Z) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [mid,q t,h t]
  have j := z (w/(25*(d*Z)))
  generalize he : d*Z = B at j bd
  field_simp at j
  rw [mul_assoc ((2.3182*c+114.21*D)),he]
  linarith only [j,mul_nonneg hc bd.le]

theorem reach_cf (X : Four) (hm : 0 < en (core X)) {D : ℝ} (hd : 0 ≤ D)
    (h : en (core X)*N (C X)*(4*N (C X)-2*D) ≤ 3*br (oct0 (C X)) (core X)^2)
    (hc : 0<N (C X)) : cfv X ^ 2 ≤ (2.3182*N (C X)+114.21*D)*N (F X)*Z X := by
  rcases (mul_nonneg (nn (F X)) (en_pos (band X))).eq_or_lt with q|q
  · change 0=N (F X)*Z X at q
    have d := cf_test X X
    change (cfv X)^2 ≤ 6*N (C X)*N (F X)*Z X at d
    rw [mul_assoc,← q,mul_zero] at d ⊢
    exact d
  obtain ⟨v,hv,iv,ev,nv⟩ := core_dual X
  obtain ⟨u,hu,cu,eu,nu⟩ := band_dual X
  let x := eat (C X) full
  let g := kill u (amp0 (F X))
  have hw : cfv X=2*br x g := by
    rw [cfv,projection_pair,← eu,eat_make,dual_pair,br_flip]
  have hx : en x=N (C X) := dual4_norm _
  obtain ⟨kg,_⟩ := project_g hv iv hu cu X
  have g1 := riesz X hu cu
  rw [nu] at g1
  apply reachCost (k:=en (kill v x)) (j:=br (kill v x) (kill v g)) hm hc.le q hd
  · have c := br_cs (make v x) (amp0 (C X))
    rw [show make v x=eat (C X) (core X) by rw [← ev,eat_make],amp_norm] at c
    have d := commutator hv x
    have k := six_cost iv x
    rw [nv,hx,show make v x=eat (C X) (core X) by rw [← ev,eat_make]] at d
    rw [oct_br] at h
    apply le_of_mul_le_mul_left _ hc
    linarith only [c,h,mul_le_mul_of_nonneg_right k hc.le,
      congrArg (fun r : ℝ => r*N (C X)) d]
  · obtain ⟨ff,gg⟩ := afterF hv iv X
    have p := reach_pair X hm hd h hv iv hu cu ff
    have k := kbound hv gg
    rw [amp_norm,nv] at k
    rw [nv,nu] at p
    unfold g
    rw [br_flip,commuteK v u]
    have z : 0 ≤ Z X := en_pos (band X)
    have nn0 : 0 ≤ Z X*(en (core X)*(0.51*N (C X)+3.125*D)) := mul_nonneg z (mul_nonneg hm.le (by linarith only [hc,hd]))
    have rr := mul_le_mul_of_nonneg_left k nn0
    exact p.trans rr
  · intro t
    have e : kill v (kill v (x-t • g))=0 := by
      rw [kadd,kadd,kill2 X hv iv,kg,smul_zero,sub_zero]
    have p := kbound hv e
    rw [kadd,expand_en,expand_en,hx,nv] at p
    rw [hw]
    change 2*en g ≤ _ at g1
    unfold Z at g1
    linarith only [p,mul_nonneg (sq_nonneg t) (en_pos (kill v g)),mul_le_mul_of_nonneg_left g1 (show 0 ≤ en (core X)*t^2 from mul_nonneg hm.le (sq_nonneg t))]

end MAAT.Fock.Cap.AB
