import Global.Axis
import Global.Support

/- A closed ten-orbital bound. All three support inequalities concern
   M and Vout of the same state and the same cut. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 Finset
open DeletionFock16 (axis create_axis)
set_option maxHeartbeats 3200000

theorem base (x : Space) (hx : grade 4 x) (i : Orb) :
    DoubleStep.Base (‖x‖^2) (wt (coeff x)) (occ x i) := by
  refine ⟨remW x i,?_,?_⟩
  · have h : Alt (coeff (dil x i 0)) := fun j k => DeletionFock16.pair_neg10 _ _
    have a := star_energy h (absent (removed x i))
    rw [dil_W] at a
    have e : row (coeff (dil x i 0)) i = - DeletionFock16.sq x (axis i) := by
      ext k
      change coeff (dil x i 0) i k = -DeletionFock16.sq x (axis i) k
      rw [dil_coeff,if_pos (Or.inl rfl),DeletionFock16.sq_apply,create_axis]
      exact DeletionFock16.pair_neg10 _ _
    rw [e,norm_neg] at a
    have b := pow_le_pow_left₀ (norm_nonneg _)
      (DeletionFock16.square_estimate x (axis i) (by simp [axis])) 2
    rw [create_axis,putnorm] at b
    unfold remW
    linarith only [a,b]
  · unfold remW
    linarith only [incident x hx i]

theorem band (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (claim : 1.38 ≤ wt (coeff x)) : 46/243 ≤ occ x i ∧ occ x i ≤ 0.69 := by
  obtain ⟨R,c,P,nt,prod,de,scaled,cs⟩ := low x hx n tr s i
  constructor
  · by_contra! h
    linarith only [claim,nt,h,prod,de,scaled,cs,mul_nonneg nt (sub_nonneg.mpr h.le),
      sq_nonneg (occ x i)]
  · by_contra! h
    have b := DoubleStep.base _ _ _ (base x hx i)
    rw [n] at b
    linarith only [b,h,claim,sq_nonneg (occ x i-0.69)]

theorem ten (f : Orb → ℝ) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  rw [show (univ : Finset Orb)={0,1,2,3,4,5,6,7,8,9} by decide]
  simp (disch:=decide) only [sum_insert,sum_singleton]
  ring

theorem leading (t : Orb → ℝ) (tr : ∑ i, t i = 4) (s : ∑ i, t i^2 = 56/27)
    (o : Antitone t) (b : ∀ i, 46/243 ≤ t i ∧ t i ≤ 0.69) :
    2.5 ≤ t 0 + t 1 + t 2 + t 3 := by
  have left (i : Orb) (hi : i ≤ 3) := mul_nonneg (sub_nonneg.mpr (o hi)) (sub_nonneg.mpr (b i).2)
  have right (i : Orb) (hi : 3 ≤ i) := mul_nonneg (sub_nonneg.mpr (o hi)) (sub_nonneg.mpr (b i).1)
  rw [ten] at tr s
  linarith only [tr,s,congrArg (fun z : ℝ => t 3*z) tr,left 0 (by decide),left 1 (by decide),
    left 2 (by decide),right 4 (by decide),right 5 (by decide),right 6 (by decide),
    right 7 (by decide),right 8 (by decide),right 9 (by decide),o (show (0:Orb) ≤ 3 by decide),o (show (1:Orb) ≤ 3 by decide),o (show (2:Orb) ≤ 3 by decide)]

theorem envelope (W L m v y : ℝ) (lo : 2.5 ≤ L) (hi : L ≤ 4)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (e : W = m^2+v^2+y^2) (q : v^2+2*y^2 ≤ (4-L)^2/4)
    (c : 12*m^2 ≤ (6-L)^2)
    (f : m+0.18*v ≤ 2.0051825-0.3742464*L)
    (g : m+0.27*v ≤ 2.1915126-0.4292664*L)
    (h : m+0.38*v ≤ 2.4176569-0.493454*L) : W < 1.38 := by
  have P : v^2+2*y^2 ≤ 0.5625 := by
    linarith only [q,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),lo]
  have v3 : v ≤ 0.75 := by
    nlinarith only [P,hv,sq_nonneg y]
  rcases le_or_gt v 0.28 with b|b
  · linarith only [P,c,e,pow_le_pow_left₀ hv b 2,
      pow_le_pow_left₀ (show 0 ≤ 6-L by linarith) (show 6-L ≤ 3.5 by linarith) 2]
  rcases le_or_gt v 0.43 with d|d
  · have t := pow_le_pow_left₀ hm (show m ≤ 2.0051825-0.3742464*2.5-0.18*v by
      linarith only [f,lo]) 2
    linarith only [t,mul_nonneg (sub_nonneg.mpr b.le) (sub_nonneg.mpr d),P,e,b,d]
  rcases le_or_gt v 0.59 with a|a
  · have t := pow_le_pow_left₀ hm (show m ≤ 2.1915126-0.4292664*2.5-0.27*v by
      linarith only [g,lo]) 2
    linarith only [t,mul_nonneg (sub_nonneg.mpr d.le) (sub_nonneg.mpr a),P,e,d,a]
  have t := pow_le_pow_left₀ hm (show m ≤ 2.4176569-0.493454*2.5-0.38*v by
    linarith only [h,lo]) 2
  linarith only [t,mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr v3),P,e,a,v3]

open FourCut in
theorem cap (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (o : Antitone (occ x)) :
    wt (coeff x) < 1.38 := by
  by_contra! h
  have l := leading (occ x) tr s o fun i => band x hx n tr s i h
  have ll : 2.5 ≤ occupation x := by
    simp only [occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rw [←add_assoc,←add_assoc]
    exact l
  obtain ⟨hl,_,_,e,q,_,c⟩ := four x hx n
  apply (not_lt.mpr h)
  refine envelope _ _ _ _ _ ll hl (norm_nonneg _) (Real.sqrt_nonneg _) e q c ?_ ?_ ?_
  · apply line x hx n 2.0051825 0.3742464 0.18 <;> norm_num
  · apply line x hx n 2.1915126 0.4292664 0.27 <;> norm_num
  · apply line x hx n 2.4176569 0.493454 0.38 <;> norm_num

theorem global_cap (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972*P₂ x < 95.26 := by
  obtain ⟨U,_,hx,n,o,_,tr,s,w,_⟩ := data x unit
  have h := cap _ hx n tr (by rw [s,p];norm_num) o
  linarith only [h,w,p]

theorem paper_cap (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    P₂ x < 143/1458 := by
  linarith only [global_cap x unit p]

#print axioms base
#print axioms global_cap
#print axioms paper_cap
end CPair
