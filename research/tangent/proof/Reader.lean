import Orbit89.Stability

/- Public mathematical interface for the reference slice. No prescribed first
   purity, pairing, phase, eigenbasis or nondegeneracy enters these hypotheses. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Attack91 Dual89 Orbit16
set_option maxHeartbeats 4500000

theorem forced_purity (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    (s : Attack91.spectrum x = reference) : P₁ x = 7/54 := by
  obtain ⟨_,_,_,_,e,_,_,tr,_⟩ := frame x n
  rw [e,s] at tr
  have r : ∑ i, (reference i)^2 = 56/27 := by
    norm_num [Fin.sum_univ_succ, reference]
  linarith only [tr,r]

theorem reference_result (x : Input) (n : ∑ i, ‖x i‖^2 = 1)
    (s : Attack91.spectrum x = reference) :
    P₁ x = 7/54 ∧ P₂ x ≤ 89/972 ∧
    (P₂ x = 89/972 ↔ ∃ U : Matrix10, Unitary16.Unitary U ∧ Cut16.move U x = starState) ∧
    (∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 1600*(89-972*P₂ x)) := by
  have p := forced_purity x n s
  obtain ⟨U,hu,h⟩ := reference_stability x n p s
  have a : 0 ≤ ∑ i, ‖Cut16.move U x i - starState i‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨p,by linarith only [a,h],?_,U,hu,h⟩
  change _ ↔ Hits x
  rw [orbit_iff]
  exact ⟨fun q => ⟨n,p,s,by linarith only [q]⟩,fun q => by linarith only [q.2.2.2]⟩

theorem reference_maximum :
    IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧
       Attack91.spectrum x = reference ∧ P₂ x = q} (89/972) := by
  refine ⟨⟨starState,star_data.1.1,star_data.1.2.2.2.1,by linarith only [star_data.2]⟩,?_⟩
  rintro _ ⟨x,n,s,rfl⟩
  exact (reference_result x n s).2.1

theorem tensor_reference (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (s : Attack91.spectrum (compress ψ) = reference) :
    p₁ ψ = 7/54 ∧ p₂ ψ ≤ 89/972 ∧
    (p₂ ψ = 89/972 ↔ ∃ U : Matrix10, Unitary16.Unitary U ∧
      Unitary16.act U ψ = tensor (load starState)) ∧
    (∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2) ≤ 1600*(89-972*p₂ ψ)) := by
  have nx : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,←tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  obtain ⟨p,q,_,U,hu,h⟩ := reference_result _ nx s
  unfold P₁ at p
  unfold P₂ at q h
  unfold Cut16.move at h
  rw [tensor_compress ψ alt] at p q h
  refine ⟨p,q,?_,U,hu,h⟩
  rw [tensor_orbit ψ alt]
  exact ⟨fun t => ⟨n,p,s,by linarith only [t]⟩,fun t => by linarith only [t.2.2.2]⟩

end Orbit89
#check Orbit89.forced_purity
#print axioms Orbit89.forced_purity
#check Orbit89.reference_result
#print axioms Orbit89.reference_result
#check Orbit89.reference_maximum
#print axioms Orbit89.reference_maximum
#check Orbit89.tensor_reference
#print axioms Orbit89.tensor_reference
