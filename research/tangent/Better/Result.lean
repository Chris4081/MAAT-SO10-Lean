import Better.Distance
import Reader

/- End-to-end statements.  The 88 is a coefficient of a distance estimate
   on a smaller region, not an upper bound on the purity score. -/
noncomputable section
namespace Better
open Paper16 Purity16 Orbit16 Orbit89 Dual89 Attack91
set_option maxHeartbeats 6200000

theorem global150 (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ 150*budget x := by
  rcases le_or_gt (budget x) 0.015 with sm|sm
  · obtain ⟨R,hr,hx,ny,_,_,_,tr,w,_,l⟩ := frame x n
    let y := Cut16.move R x
    have v := variance x n p
    have hi : FourCut.occupation (load y) ≤ 8/3 := l.trans_le v.2
    have b : budget x = 27*(31/27-CPair.wt (CPair.coeff (load y))) +
        224/9*(8/3-FourCut.occupation (load y)) := by
      unfold y budget
      rw [v.1,Attack91.score x n p,l,w];ring
    have nn := (Cut16.norm_preserved R hr x).trans n
    have z : 0 ≤ budget x := le_trans (by unfold distanceSq;positivity) (control x n p)
    have tr' : ∑ i, CPair.occ (load y) i ^ 2 = 56/27 := by
      unfold y
      rw [tr,p];norm_num
    rcases le_or_gt (budget x) 0.010 with a|a
    · have lo : 2.653 ≤ FourCut.occupation (load y) := (wide x n p a).trans_eq l.symm
      obtain ⟨U,hu,h⟩ := Better.geometric y nn tr' hi b z lo a
      refine ⟨comp U R,comp_unitary _ _ hu hr,?_⟩
      rw [move_comp];exact h
    · have lo : 2.63 ≤ FourCut.occupation (load y) := (far x n p sm).trans_eq l.symm
      have mass0 := far_frame _ hx ny hi lo b sm
      obtain ⟨U,hu,h⟩ := floor_cost y nn 0.3 (by linarith only [mass0])
      refine ⟨comp U R,comp_unitary _ _ hu hr,?_⟩
      rw [move_comp]
      change (∑ i, ‖Cut16.move U y i - starState i‖^2) ≤ _
      linarith only [h,a]
  · obtain ⟨U,hu,h⟩ := trivial_distance x n
    exact ⟨U,hu,by linarith only [h,sm]⟩

theorem stability150 (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*P₂ x + (∑ i, ‖Cut16.move U x i - starState i‖^2)/150 ≤
        89 + 28*distanceSq x := by
  obtain ⟨U,h,e⟩ := global150 x n p
  unfold budget at e
  exact ⟨U,h,by linarith only [e]⟩

theorem challenger150 (x : Input) (n : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (q : 89 < 972*P₂ x) :
    0 < distanceSq x ∧ ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖Cut16.move U x i - starState i‖^2) < 4200*distanceSq x := by
  obtain ⟨U,hu,h⟩ := stability150 x n p
  have z : 0 ≤ ∑ i, ‖Cut16.move U x i - starState i‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith only [h,z,q],U,hu,by linarith only [h,q]⟩

theorem tensor150 (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*p₂ ψ + (∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2)/150 ≤
        89 + 28*distanceSq (compress ψ) := by
  have nx : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,←tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  obtain ⟨U,h,e⟩ := stability150 _ nx (by rw [P₁,tensor_compress ψ alt,p])
  unfold P₂ Cut16.move at e
  rw [tensor_compress ψ alt] at e
  exact ⟨U,h,e⟩

theorem tensor88 (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (small : 89 + 28*distanceSq (compress ψ) - 972*p₂ ψ ≤ 1/800) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      972*p₂ ψ + (∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2)/88 ≤
        89 + 28*distanceSq (compress ψ) := by
  have nx : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,←tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have sm : budget (compress ψ) ≤ 0.00125 := by
    rw [budget,P₂,tensor_compress ψ alt]
    linarith only [small]
  obtain ⟨U,h,e⟩ := near88 _ nx (by rw [P₁,tensor_compress ψ alt,p]) sm
  unfold budget P₂ Cut16.move at e
  rw [tensor_compress ψ alt] at e
  exact ⟨U,h,by linarith only [e]⟩

theorem reference150 (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (s : Attack91.spectrum (compress ψ) = reference) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧
      (∑ i, ‖compress (Unitary16.act U ψ) i - starState i‖^2) ≤ 150*(89-972*p₂ ψ) := by
  have p := (tensor_reference ψ alt n s).1
  obtain ⟨U,h,e⟩ := tensor150 ψ alt n p
  have d : distanceSq (compress ψ) = 0 := by simp [distanceSq,s]
  exact ⟨U,h,by linarith only [d,e]⟩

end Better
#check Better.global150
#print axioms Better.global150
#check Better.stability150
#print axioms Better.stability150
#check Better.challenger150
#print axioms Better.challenger150
#check Better.tensor150
#print axioms Better.tensor150
#check Better.tensor88
#print axioms Better.tensor88
#check Better.reference150
#print axioms Better.reference150
