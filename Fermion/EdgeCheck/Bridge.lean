import EdgeCheck.Original
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- The three estimates in the uploaded proof are recovered from the
    indicated estimates on the individual projections. The unconditional
    theorems use the independent contraction argument. -/
theorem original_route (X : Four) (n : N X=1) (occ : Cut.H X=8/3)
    (pos : 0 < O X) (tiny : O X ≤ 1/10000000000)
    (bf0 : bf X^2 ≤ 4*0.667*N (B X)*N (F X)*en (core X))
    (be0 : be X^2 ≤ 0.473^2*N (B X)*Z X)
    (cf0 : cfv X^2 ≤ 4*0.7074^2*N (C X)*N (F X)*Z X) : wedgeSq X < 31/27 := by
  by_contra! h
  obtain ⟨cl,cu,_⟩ := cloud_coarse X n occ tiny h
  let u := Real.sqrt (N (B X))
  let v := Real.sqrt (N (F X))
  have a : 0 ≤ u := Real.sqrt_nonneg _
  have b : 0 ≤ v := Real.sqrt_nonneg _
  have eb : u^2=N (B X) := Real.sq_sqrt (nn _)
  have ed : v^2=N (F X) := Real.sq_sqrt (nn _)
  have hz : 0 ≤ Z X := en_pos (band X)
  have hm := en_pos (core X)
  have hg : 0 ≤ energy2 X := (low_energy X) ▸ en_pos (low X)
  obtain ⟨nm,nu,_,nl⟩ := totals X
  have sm : N (A X)+N (B X)+N (C X)+N (F X)+N (E X)=1 := by
    unfold A B C F E
    unfold massAt at nm nu
    linarith only [nm,nu,n]
  have oc : 4*N (A X)+3*N (B X)+2*N (C X)+N (F X)=8/3 := by
    unfold A B C F
    unfold massAt at nl
    linarith only [nl,occ]
  have az : ax X^2 ≤ 4*N (A X)*N (E X)*en (core X) := by
    have d : en (mix (E X) (A X)) ≤ 4*N (E X)*N (A X) := by_head X (A X)
    unfold ax
    linarith only [br_cs (mix (E X) (A X)) (core X),mul_le_mul_of_nonneg_right d hm]
  have m := originalM hm (nn _) (nn _) (nn _) a b eb ed sm oc (core_sum X) az (middle X) bf0
  obtain ⟨l,r⟩ := low_bounds X
  have g := originalG cl (nn _) (nn (B X)) (nn (F X)) tiny
    (by linarith only [sm,oc]) hg (low_parts X) l r
  have z : Z X ≤ (0.473*u+0.817*v)^2 := by
    have p : be X ≤ 0.473*u*Real.sqrt (Z X) := by
      apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) a) (Real.sqrt_nonneg _))
      rw [mul_pow,mul_pow,eb,Real.sq_sqrt hz]
      exact be0
    have q : cfv X ≤ 0.817*v*Real.sqrt (Z X) := by
      apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) b) (Real.sqrt_nonneg _))
      rw [mul_pow,mul_pow,ed,Real.sq_sqrt hz]
      have t := mul_nonneg (nn (F X)) hz
      linarith only [cf0,mul_le_mul_of_nonneg_right cu t,t]
    linarith only [p,q,band_add X,sq_nonneg (Real.sqrt (Z X)-(0.473*u+0.817*v)),Real.sq_sqrt hz]
  rw [← show u^2+v^2=O X by rw [eb,ed];rfl] at pos tiny
  have j := Edge.edge _ _ (energy2 X) u v pos tiny m z (by rw [show v^4=(v^2)^2 by ring,eb,ed];exact g)
  have eq : wedgeSq X = en (core X)+Z X+energy2 X := by unfold energy2;ring
  linarith only [h,j,eq]

theorem cloud_goal (X : Four) (n : N X=1) (occ : Cut.H X=8/3)
    (pos : 0 < O X) (tiny : O X ≤ 1/10000000000) : wedgeSq X < 31/27 :=
  wide_exact X n occ pos (by linarith only [tiny])

end MAAT.Fock.Cap.AB
