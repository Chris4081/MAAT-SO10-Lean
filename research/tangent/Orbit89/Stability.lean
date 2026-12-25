import Orbit89.Local
import Orbit89.Classification
import Orbit89.Ledger
import Orbit89.Counter
import Orbit89.Leakage

/- The global estimate is relative to the spectral envelope.  The
   positive correction 28 D cannot be dropped by this argument. -/
noncomputable section
namespace Orbit89
open Paper16 Purity16 Attack91 Dual89 Orbit16
set_option maxHeartbeats 6000000

theorem control (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    (1/2)*distanceSq x ≤ budget x := by
  obtain ⟨eq,hi⟩ := variance x n p
  unfold budget
  rw [eq]
  rcases le_or_gt 2.59 (L₄ x) with lo|lo
  · have t := mul_le_mul_of_nonneg_right (sub_le_sub_left lo (8/3)) (sub_nonneg.mpr hi)
    linarith only [t,score_bound x n p,hi]
  · linarith only [lo,Attack90.unrestricted907 x n p]

theorem budget_zero (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    budget x = 0 ↔ Hits x := by
  rw [orbit_iff,← endpoint_iff x n p]
  constructor
  · intro h
    have d := control x n p
    have v := variance x n p
    have l : L₄ x = 8/3 := by linarith only [h,d,v.1,v.2]
    refine ⟨n,p,l,?_⟩
    unfold budget at h
    linarith only [h,v.1,l]
  · rintro ⟨_,_,l,q⟩
    unfold budget
    rw [q,(variance x n p).1,l]; ring

theorem small_distance (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (tiny : budget x ≤ 0.00125) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 1600*budget x := by
  obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
  let y := Cut16.move R x
  have v := variance x n p
  have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
  have lo : 2.59 ≤ FourCut.occupation (load y) := by
    rw [show FourCut.occupation (load y) = L₄ x from l]
    linarith only [control x n p,tiny,v.1]
  have b : budget x = 27*(31/27-CPair.wt (CPair.coeff (load y))) +
      224/9*(8/3-FourCut.occupation (load y)) := by
    unfold y budget
    rw [v.1,Attack91.score x n p,l,w];ring
  obtain ⟨norm,cost⟩ := frame_small _ hx ny (by rw [tr,p];norm_num) hi lo b tiny
  obtain ⟨U,hu,h⟩ := distance y ((Cut16.norm_preserved R hr x).trans n)
  have pos : 0 ≤ ∑ i, ‖Cut16.move U y i - starState i‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨comp U R,comp_unitary _ _ hu hr,?_⟩
  rw [move_comp]
  change (∑ i, ‖Cut16.move U y i - starState i‖^2) ≤ 1600*budget x
  change 0.525 ≤ ‖shrink (load y)‖^2 at norm
  change error (load y) ≤ 25/11*budget x at cost
  have u : 0 ≤ budget x := le_trans (by unfold distanceSq;positivity) (control x n p)
  linarith only [mul_le_mul_of_nonneg_right norm pos,h,cost,u]

/-- Every admissible complex state admits a single orbital unitary.
    D is the squared, unnormalised occupation distance, not its square root. -/
theorem stability (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*P₂ x + (∑ i, ‖Cut16.move U x i - starState i‖^2)/1600 ≤
        89 + 28*distanceSq x := by
  rcases le_or_gt (budget x) 0.00125 with a|a
  · obtain ⟨U,hu,q⟩ := small_distance x n p a
    unfold budget at q
    exact ⟨U,hu,by linarith only [q]⟩
  · obtain ⟨U,hu,q⟩ := trivial_distance x n
    unfold budget at a
    exact ⟨U,hu,by linarith only [q,a]⟩

theorem reference_stability (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (s : Attack91.spectrum x = reference) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 1600*(89 - 972*P₂ x) := by
  have d := (variance x n p).1
  rw [(endpoint_iff _ n p).mpr s,sub_self,mul_zero] at d
  obtain ⟨U,hu,h⟩ := stability x n p
  exact ⟨U,hu,by linarith only [h,d]⟩

theorem challenger (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 < 972*P₂ x) :
    0 < distanceSq x ∧ ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) < 44800*distanceSq x := by
  obtain ⟨U,hu,h⟩ := stability x n p
  have z : 0 ≤ ∑ i, ‖Cut16.move U x i - starState i‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith only [h,z,q],U,hu,by linarith only [h,q]⟩

theorem tensor_stability (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*p₂ ψ + (∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2)/1600 ≤
        89 + 28*distanceSq (compress ψ) := by
  have n' : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]; exact n
  obtain ⟨U,h,e⟩ := stability (compress ψ) n' (by rw [P₁,tensor_compress ψ alt,p])
  unfold P₂ Cut16.move at e
  rw [tensor_compress ψ alt] at e
  exact ⟨U,h,e⟩

end Orbit89
#check Orbit89.control
#print axioms Orbit89.control
#check Orbit89.budget_zero
#print axioms Orbit89.budget_zero
#check Orbit89.small_distance
#print axioms Orbit89.small_distance
#check Orbit89.stability
#print axioms Orbit89.stability
#check Orbit89.reference_stability
#print axioms Orbit89.reference_stability
#check Orbit89.challenger
#print axioms Orbit89.challenger
#check Orbit89.tensor_stability
#print axioms Orbit89.tensor_stability
