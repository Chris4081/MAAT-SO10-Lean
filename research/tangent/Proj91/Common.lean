import Proj91.Tangents

/-! Five support functions verified over the entire z interval.
The eight tangent subintervals cover both endpoints and all degeneracies. -/
noncomputable section
namespace Proj91
open BFProj
set_option maxHeartbeats 3200000

theorem common0 (q g : ℝ) (h : Common q g) : q+0.002152*g^2 ≤ 1.155786 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.57482 1.73457 0.58238 hz hu hz hu n ip cap p c <;> norm_num [check,top,other,tangent]

theorem common1 (q g : ℝ) (h : Common q g) : q+0.0084544*g^2 ≤ 1.159042 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.5684 1.74091 0.59485 hz hu hz hu n ip cap p c <;> norm_num [check,top,other,tangent]

theorem common2 (q g : ℝ) (h : Common q g) : q+0.0260667*g^2 ≤ 1.168378 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  rcases le_or_gt z 0.315 with h|h
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.5477 1.7607 0.63249 hz hu hz h n ip cap p c <;> norm_num [check,top,other,tangent]
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.57529 1.73411 0.58146 hz hu h.le hu n ip cap p c <;> norm_num [check,top,other,tangent]

theorem common3 (q g : ℝ) (h : Common q g) : q+0.079636*g^2 ≤ 1.200671 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  rcases le_or_gt z 0.261 with h|h
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.46747 1.82877 0.75029 hz hu hz h n ip cap p c <;> norm_num [check,top,other,tangent]
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.55548 1.75337 0.61877 hz hu h.le hu n ip cap p c <;> norm_num [check,top,other,tangent]

theorem common4 (q g : ℝ) (h : Common q g) : q+0.1895768*g^2 ≤ 1.306106 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := h
  rcases le_or_gt z 0.09 with h|h
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.21359 1.96549 0.95329 hz hu hz h n ip cap p c <;> norm_num [check,top,other,tangent]
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.40673 1.87182 0.81802 hz hu h.le hu n ip cap p c <;> norm_num [check,top,other,tangent]

end Proj91
#print axioms Proj91.common0
#print axioms Proj91.common1
#print axioms Proj91.common2
#print axioms Proj91.common3
#print axioms Proj91.common4
