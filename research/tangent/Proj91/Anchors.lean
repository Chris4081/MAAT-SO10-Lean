import Proj91.Tangents

/-! Twenty tangent intervals. Each local test is exact rational arithmetic. -/
noncomputable section
namespace Proj91
open BFProj
set_option maxHeartbeats 4200000

theorem anchor0 (q g : ℝ) (hs : Common q g) :
    q + 0.0149025*g^2 ≤ 1.1664688 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.56770364 1.74159058 0.59617544 hz hu hz hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor1 (q g : ℝ) (hs : Common q g) :
    q + 0.0910254*g^2 ≤ 1.2116029 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  rcases le_or_gt z 0.2795169 with h0|h0
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.45468761 1.83841713 0.76584487 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.57735027 1.73205081 0.57735027 hz hu h0.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor2 (q g : ℝ) (hs : Common q g) :
    q + 0.1567404*g^2 ≤ 1.2639876 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  rcases le_or_gt z 0.12086784 with h0|h0
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.26924697 1.94486971 0.92466866 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.26163136 with h1|h1
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.43873235 1.85001129 0.78423711 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.57735027 1.73205081 0.57735027 hz hu h1.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor3 (q g : ℝ) (hs : Common q g) :
    q + 0.1839887*g^2 ≤ 1.292944 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  rcases le_or_gt z 0.04858576 with h0|h0
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.17895442 1.9758355 0.96744541 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.09936369 with h1|h1
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.26958676 1.9447285 0.92447063 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.19254159 with h2|h2
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.36553213 1.8971449 0.85602133 hz hu h1.le h2 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.5146803 1.79033867 0.68571741 hz hu h2.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor4 (q g : ℝ) (hs : Common q g) :
    q + 0.2196409*g^2 ≤ 1.3430742 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  rcases le_or_gt z 0.03097672 with h0|h0
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.14952022 1.9831619 0.97738805 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.0708097 with h1|h1
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.20656713 1.9677373 0.95637861 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.25057611 with h2|h2
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.33674281 1.91306373 0.87932278 hz hu h1.le h2 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.57735027 1.73205081 0.57735027 hz hu h2.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor5 (q g : ℝ) (hs : Common q g) :
    q + 0.2361252*g^2 ≤ 1.3672441 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  rcases le_or_gt z 0.02960123 with h0|h0
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.14464474 1.98424638 0.97885433 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  rcases le_or_gt z 0.08025253 with h1|h1
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.20397867 1.96854721 0.95748911 hz hu h0.le h1 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.37964812 1.88880966 0.84364365 hz hu h1.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor6 (q g : ℝ) (hs : Common q g) :
    q + 0.3169085*g^2 ≤ 1.4883229 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  rcases le_or_gt z 0.05219504 with h0|h0
  · apply chord _ _ _ _ _ _ _ _ _ _ _ 0.14591128 1.98396817 0.97847831 hz hu hz h0 n ip cap p c <;>
      norm_num [check,top,other,tangent]
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.34017614 1.91124059 0.87667576 hz hu h0.le hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

theorem anchor7 (q g : ℝ) (hs : Common q g) :
    q + 0.4680194*g^2 ≤ 1.724864 := by
  obtain ⟨z,k,β,s,t,i,j,hz,hu,rfl,rfl,n,ip,cap,p,c⟩ := hs
  apply chord _ _ _ _ _ _ _ _ _ _ _ 0.2434104 1.9550586 0.93888378 hz hu hz hu n ip cap p c <;>
      norm_num [check,top,other,tangent]

end Proj91
#print axioms Proj91.anchor0
#print axioms Proj91.anchor1
#print axioms Proj91.anchor2
#print axioms Proj91.anchor3
#print axioms Proj91.anchor4
#print axioms Proj91.anchor5
#print axioms Proj91.anchor6
#print axioms Proj91.anchor7
