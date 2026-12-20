import Upper96.Stationary
import Upper96.Equality

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Each real global maximizer admits a natural frame with a positive multiplier.
    Our convention is d(W + μ S + ν N) = 0. -/
theorem maximizer (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (h : IsGreatest (rangeAt (7/54)) (p₂ X)) :
    ∃ (Y : Four) (t : Axis → ℝ), Antitone t ∧ TM Y=Matrix.diagonal (t ∘ rotate) ∧
    N Y=1 ∧ S Y=56/27 ∧ wedgeSq Y=wedgeSq X ∧ p₁ Y=7/54 ∧ p₂ Y=p₂ X ∧
    ∃ μ ν : ℝ, (∀ Z, fderiv ℝ wedgeSq Y Z + μ*fderiv ℝ S Y Z + ν*fderiv ℝ N Y Z = 0) ∧
      0 < μ ∧ 2/27*wedgeSq Y ≤ μ*V Y ∧ μ*V Y=S Y*wedgeSq Y-J Y/2 := by
  obtain ⟨Y,t,ht,hT,ny,dy,wy,_,_⟩ := sorted X
  have yn := ny.trans n
  have py : p₁ Y = 7/54 := by
    linarith only [dy,(identities X n).1,(identities Y yn).1,p]
  have qy : p₂ Y=p₂ X := by
    linarith only [wy,(identities X n).2,(identities Y yn).2,py,p]
  have sy : S Y = 56/27 := by
    change 4*(N Y)^2 - S Y = D X at dy
    rw [yn] at dy
    linarith only [dy,(identities X n).1,p]
  have max (Z : Four) (nz : N Z=1) (sz : S Z=56/27) : wedgeSq Z ≤ wedgeSq Y := by
    have d : 4*(N Z)^2-S Z=D Z := rfl
    rw [nz,sz] at d
    have pz : p₁ Z=7/54 := by linarith only [d,(identities Z nz).1]
    have b : p₂ Z ≤ p₂ X := h.2 ⟨Z,⟨nz,pz⟩,rfl⟩
    linarith only [b,qy,(identities Z nz).2,(identities Y yn).2,pz,py]
  obtain ⟨n0,p0,q0,_⟩ := example_data
  have lower : 89/972 ≤ p₂ X := h.2 ⟨witness,⟨n0,p0⟩,q0⟩
  have pos : 0 < wedgeSq Y := by linarith only [lower,qy,py,(identities Y yn).2]
  exact ⟨Y,t,ht,hT,yn,sy,wy,py,qy,stationary hT yn sy pos max⟩

end MAAT.Fock.Cap
