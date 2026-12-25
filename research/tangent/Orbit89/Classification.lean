import Orbit89.Reference
import Orbit89.Recover
import Orbit89.Compact

/- Both directions use the actual orbital group action.  In particular,
   the reverse direction recovers all three constraints from the orbit. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Attack91 Dual89 Orbit16
set_option maxHeartbeats 4400000

theorem orbit_iff (x : Input) :
    Hits x ↔ (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ Attack91.spectrum x = reference ∧
      972*P₂ x = 89 := by
  constructor
  · rintro ⟨U,hu,h⟩
    have n := (Cut16.norm_preserved U hu x).symm
    obtain ⟨p,q⟩ := Cut16.unchanged U hu x
    rw [h] at n p q
    have nx := n.trans star_data.1.1
    have px := p.symm.trans star_data.1.2.1
    exact ⟨nx,px,(endpoint_iff _ nx px).mp (recover_L _ nx px U hu (by rw [h,star_occ])),
      by rw [←q];exact star_data.2⟩
  · rintro ⟨n,p,h,q⟩
    exact to_star _ n p ((endpoint_iff x n p).mpr h) q

theorem sharp_orbit (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972*P₂ x = 89 + 27*distanceSq x + (3645/512)*distanceSq x^2 ↔ Hits x := by
  rw [sharp_iff x n p,orbit_iff]
  simp only [n,p,true_and]

theorem tensor_orbit (ψ : State) (alt : Alternating ψ) :
    (∃ U : Matrix10, Unitary16.Unitary U ∧ Unitary16.act U ψ = tensor (load starState)) ↔
      normalized ψ ∧ p₁ ψ = 7/54 ∧ Attack91.spectrum (compress ψ) = reference ∧
      972*p₂ ψ = 89 := by
  have eq : (∃ U : Matrix10, Unitary16.Unitary U ∧
      Unitary16.act U ψ = tensor (load starState)) ↔ Hits (compress ψ) := by
    constructor
    · rintro ⟨U,h,e⟩
      exact ⟨U,h,by rw [Cut16.move,tensor_compress ψ alt,e,compress_tensor]⟩
    · rintro ⟨U,h,e⟩
      have t := Cut16.transform U (compress ψ)
      rw [e,tensor_compress ψ alt] at t
      exact ⟨U,h,t.symm⟩
  rw [eq,orbit_iff,←load_norm,←tensor_norm _ (load_grade _),P₁,P₂,tensor_compress ψ alt]
  rfl

theorem single_orbit (x y : Input) (nx : ∑ i, ‖x i‖^2 = 1) (px : P₁ x = 7/54)
    (sx : Attack91.spectrum x = reference) (qx : 972*P₂ x = 89)
    (ny : ∑ i, ‖y i‖^2 = 1) (py : P₁ y = 7/54)
    (sy : Attack91.spectrum y = reference) (qy : 972*P₂ y = 89) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = y :=
  common_target x y starState ((orbit_iff x).mpr ⟨nx,px,sx,qx⟩)
    ((orbit_iff y).mpr ⟨ny,py,sy,qy⟩)

theorem refute_masses :
    ∃ x : Input, EndpointAudit.fixed x ∧ 972*P₂ x = 65 ∧ ¬ Hits x := by
  obtain ⟨_,x,_,f,_,_,h⟩ := EndpointAudit.same_marginal
  exact ⟨x,f,h,fun u => by linarith only [h,((orbit_iff x).mp u).2.2.2]⟩

theorem at_star : AtReference starState := by
  intro x n p l q
  have eq := Attack91.score x n p
  have h : 31/27 ≤ CPair.wt (CPair.coeff (load x)) := by
    rw [CPair.weight,DeletionFock16.split_total]
    change 31/27 ≤ Geom16.W (load x)
    linarith only [q,eq]
  exact classified_frame x n (rigid _ (load_grade x) ((load_norm x).trans n) l h)

theorem separation (ε : ℝ) (eps : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 →
      (∀ U : Matrix10, Unitary16.Unitary U → ε ≤ ∑ i, ‖Cut16.move U x i - starState i‖^2) →
      972*P₂ x + η ≤ 89 + 27*distanceSq x + (3645/512)*distanceSq x^2 :=
  away _ at_star ε eps

theorem convergence (ε : ℝ) (eps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Input, (∑ i, ‖x i‖^2) = 1 → P₁ x = 7/54 →
      8/3-δ ≤ L₄ x → 89-δ ≤ 972*P₂ x →
      ∃ U : Matrix10, Unitary16.Unitary U ∧ ∑ i, ‖Cut16.move U x i - starState i‖^2 < ε :=
  nearby _ at_star ε eps

end Orbit89
#check Orbit89.orbit_iff
#print axioms Orbit89.orbit_iff
#check Orbit89.sharp_orbit
#print axioms Orbit89.sharp_orbit
#check Orbit89.tensor_orbit
#print axioms Orbit89.tensor_orbit
#check Orbit89.single_orbit
#print axioms Orbit89.single_orbit
#check Orbit89.refute_masses
#print axioms Orbit89.refute_masses
#check Orbit89.at_star
#print axioms Orbit89.at_star
#check Orbit89.separation
#print axioms Orbit89.separation
#check Orbit89.convergence
#print axioms Orbit89.convergence
