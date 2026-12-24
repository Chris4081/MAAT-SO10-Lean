import Range91.Threshold
import Range91.FreshProducts
import Range91.Nested

/-! Spectral component of the 91.5475 comparison. The scalar estimates
from FreshUpper and FreshGlobal take witnesses derived from one state. -/
noncomputable section
namespace Range91
open Fock16 Purity16 Finset CPair SharedR
set_option maxHeartbeats 6200000

theorem extremes (W a j : ℝ) (hw : 1.2425 ≤ W) (h : High W a) (l : Low W j) :
    a ≤ 0.7206 ∧ 0.08 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.7206)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem three (W a b c : ℝ) (hw : 1.2425 ≤ W)
    (hu : a ≤ 0.7206) (ab : b ≤ a) (bc : c ≤ b)
    (h : DoubleStep.Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.0200 := by
  by_contra! hL
  obtain ⟨A,B,C,E,p,q,ha,hb,hc,he,tot,deg,hp,hq,pp,qq,bnd⟩ := h
  have p1 : p ≤ (1.785-3*0.40824)*A+1.785*E := by
    by_contra! bad
    linarith only [pp,mul_nonneg ha he,sq_nonneg ((1.785-3*0.40824)*A-1.785*E),
      mul_pos (sub_pos.mpr bad) (show 0 < p+((1.785-3*0.40824)*A+1.785*E) by linarith)]
  have q1 : q ≤ (1.785-2*0.40824)*B+(1.785-0.40824)*C := by
    by_contra! bad
    linarith only [qq,mul_nonneg hb hc,sq_nonneg ((1.785-2*0.40824)*B-(1.785-0.40824)*C),
      mul_pos (sub_pos.mpr bad) (show 0 < q+((1.785-2*0.40824)*B+(1.785-0.40824)*C) by linarith)]
  have cut : p+q ≤ 1.785-0.40824*2.0200 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.0200 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]

theorem leading (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 497/400 ≤ wt (coeff x)) : 2.5578 ≤ FourCut.occupation x := by
  have h : 1.2425 ≤ wt (coeff x) := by linarith only [hw]
  obtain ⟨am,jm⟩ := extremes _ _ _ h (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  obtain ⟨f,k⟩ := same_tail91 x hx unit diag o
  have floor : wt (coeff x) - remW x 9 ≤ 6*occ x 9*(1-occ x 9) := by
    have q := incident x hx 9
    rw [unit] at q
    unfold remW
    linarith only [q]
  have th := FreshCap.first_cut _ _ _ _ h jm floor f
  have ti := FreshCap.second_cut _ _ _ _ h jm floor k
  have tf : 0.75719 < occ x 5+1.2*occ x 7+1.6*occ x 9 := by
    by_contra! bad
    exact (not_lt.mpr bad) (FreshCap.nested_cut _ _ _ _ _ h jm
      (o (show (7:Orb) ≤ 9 by decide)) (o (show (5:Orb) ≤ 7 by decide))
      floor (nested91 x hx unit diag o hw th bad))
  have tm := three _ _ _ _ h am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  rw [ten] at tr s
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [←add_assoc,←add_assoc]
  change 2.5578 ≤ occ x 0+occ x 1+occ x 2+occ x 3
  by_contra! bad
  have v := FreshProducts.spectrum _ _ _ _ _ _ _ _ _ _ tr
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (by linarith only [am]) (by linarith only [jm])
    (by linarith only [bad]) (by linarith only [tm]) (by linarith only [th])
    (by linarith only [ti]) (by linarith only [tf])
  linarith only [v,s]

#print axioms extremes
#print axioms three
#print axioms leading
end Range91
