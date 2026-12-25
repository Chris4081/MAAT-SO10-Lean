import Dual89.Targets
import Dual89.Ordered
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91 PairBox PairLift

/-- A field inside the second strict subregion. Its top-four sum
is below the pure L cutoff for 90 and below the sharp endpoint. -/
theorem inside :
    ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ L₄ x = 244/93 ∧
      top2 x = 140/93 ∧ 2.6 ≤ L₄ x ∧ L₄ x < 2.6254 ∧
      10.825 ≤ 3*L₄ x+2*top2 x ∧ 972*P₂ x < 89 := by
  let a := Real.sqrt (52/93)
  let b := Real.sqrt (6/93)
  let c := Real.sqrt (23/279)
  have ae : a^2 = 52/93 := Real.sq_sqrt (by norm_num)
  have be : b^2 = 6/93 := Real.sq_sqrt (by norm_num)
  have ce : c^2 = 23/279 := Real.sq_sqrt (by norm_num)
  let z : PairAmp := ![a,b,b,b,0,0,0,c,c,c]
  have deg : degree z = ![70/93,52/93,64/279,64/279,64/279] := by
    funext j
    fin_cases j
    · change a^2+b^2+b^2+b^2=70/93;rw [ae,be];norm_num
    · change a^2+(0:ℝ)^2+0^2+0^2=52/93;rw [ae];norm_num
    all_goals change b^2+(0:ℝ)^2+c^2+c^2=64/279;rw [be,ce];norm_num
  have n : ∑ i, ‖lift z i‖^2 = 1 := by
    rw [norm_sq]
    simp [Fin.sum_univ_succ,z,ae,be,ce]
    norm_num
  have p : P₁ (lift z) = 7/54 := by
    have d := totalSq z
    rw [deg] at d
    simp [Fin.sum_univ_succ] at d
    linarith only [d]
  obtain ⟨_,_,_,_,eq,o,tr,s,_⟩ := frame _ n
  rw [eq] at tr s o
  rw [p] at s
  obtain ⟨h0,h1,h2,h3⟩ := threeValues _ o tr (by linarith only [s]) (by
    intro i
    obtain ⟨j,f⟩ := entry_value z i
    rw [f,deg]
    generalize PairLift.block j = k
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    all_goals exact Or.inr (Or.inr rfl))
  have l : L₄ (lift z) = 244/93 := by
    simp only [L₄,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change Attack91.spectrum (lift z) 0 + (Attack91.spectrum (lift z) 1 +
      (Attack91.spectrum (lift z) 2 + Attack91.spectrum (lift z) 3)) = _
    rw [h0,h1,h2,h3]; norm_num
  have t : top2 (lift z) = 140/93 := by rw [top2,h0,h1];norm_num
  have lo : 2.6 ≤ L₄ (lift z) := by rw [l];norm_num
  have mid : 10.825 ≤ 3*L₄ (lift z)+2*top2 (lift z) := by rw [l,t];norm_num
  exact ⟨_,n,p,l,t,lo,by rw [l];norm_num,mid,mixed89 _ n p lo mid⟩

end Dual89
#print axioms Dual89.inside
