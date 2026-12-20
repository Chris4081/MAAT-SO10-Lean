import Upper96.TestA
import Upper96.Final

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion MAAT.Fock.Cut
set_option maxHeartbeats 4200000

/-- Scalar data with positive multiplier which pass even the projected equation.
    No representability by a four-form is claimed. -/
theorem second_obstruction :
    relaxed (7/18) (2/9) (1/6) (1/9) (1/9) (7/17) (3/10) (79/510)
      (169/225) (17/45) (7/225) (11/25) (29/25) (272/729) (884/225) (4023/3400) ∧
    (13/15:ℝ)^2=169/225 ∧
    (7/17:ℝ)*(13/15) = 2*(7/18)*(29/25+4023/3400*(56/27-8/3)) ∧
    (7/18:ℝ)*(29/25+4023/3400*(56/27-8/3))^2 ≤ 1/9*(169/225) ∧
    ((29/25:ℝ)+58/27)/36=2233/24300 ∧ (89/972:ℝ)<2233/24300 := by
  norm_num [relaxed]

/-- End-to-end transfer. The orbit representative carries the projected equation,
    and all occupations are sorted with the first four moved to the last four slots. -/
theorem maximum_test (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (h : IsGreatest (rangeAt (7/54)) (p₂ X)) :
    89/972 ≤ p₂ X ∧ p₂ X < 287/2916 ∧
    ∃ (Y : Four) (t : Axis → ℝ) (μ ν : ℝ), Antitone t ∧ TM Y=Matrix.diagonal (t ∘ rotate) ∧
      N Y=1 ∧ S Y=56/27 ∧ wedgeSq Y=wedgeSq X ∧ p₁ Y=7/54 ∧ p₂ Y=p₂ X ∧
      (∀ Z, fderiv ℝ wedgeSq Y Z + μ*fderiv ℝ S Y Z + ν*fderiv ℝ N Y Z = 0) ∧
      0 < μ ∧ 2/27*wedgeSq Y ≤ μ*V Y ∧ μ*V Y=S Y*wedgeSq Y-J Y/2 ∧
      massAt Y 4*(wedgeSq Y + μ*(S Y-Cut.H Y))^2 ≤ massAt Y 0*en (core Y) := by
  obtain ⟨Y,t,ht,hT,ny,sy,wy,py,qy,μ,ν,st,pos,lo,eq⟩ := maximizer X n p h
  obtain ⟨n0,p0,q0,_⟩ := example_data
  exact ⟨h.2 ⟨witness,⟨n0,p0⟩,q0⟩,full287 X n p,
    Y,t,μ,ν,ht,hT,ny,sy,wy,py,qy,st,pos,lo,eq,(projection hT ny st).2⟩

end MAAT.Fock.Cap
