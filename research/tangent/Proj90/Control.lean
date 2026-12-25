import Joint.Realizes
import Global.Four

/-! A real field refuting a projection-only route to 90.
Its first purity is different from the one specified in the global problem. -/
noncomputable section
namespace Proj90
open Fock16 Purity16 Paper16 PairBox PairLift CPair
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

def testAmp (r : ℝ) : PairAmp :=
  ![34*r,13*r,13*r,13*r,11*r,11*r,11*r,12*r,12*r,12*r]

theorem control :
    ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x ≠ 7/54 ∧
      2.5745 ≤ FourCut.occupation (load x) ∧ FourCut.occupation (load x) ≤ 2.597 ∧
      3.1835 ≤ FourCut.occupation (load x) + 0.44*(occ (load x) 0 + occ (load x) 1) ∧
      32/27 < CPair.wt (CPair.coeff (load x)) := by
  let r := Real.sqrt (1/2458)
  have rs : r^2 = 1/2458 := Real.sq_sqrt (by norm_num)
  have rq : r^4 = (1/2458)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,rs]
  refine ⟨lift (testAmp r),?_,?_,?_⟩
  · rw [PairLift.norm_sq]
    simp [Fin.sum_univ_succ,testAmp]
    linarith only [rs]
  · have h := totalSq (testAmp r)
    simp [Fin.sum_univ_succ,degree,testAmp] at h
    unfold testAmp
    linarith only [rq,h]
  · rw [loaded,CPair.weight,PairLift.exterior]
    simp [FourCut.occupation,Fin.sum_univ_succ,show DeletionFock16.first 0 = 0 from rfl,
      show DeletionFock16.first 1 = 1 from rfl,show DeletionFock16.first 2 = 2 from rfl,
      show DeletionFock16.first 3 = 3 from rfl,PairLift.occupation,PairLift.block,degree,testAmp,W,haf]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [rs,rq]
end Proj90
#print axioms Proj90.control
