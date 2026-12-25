import Upper
import ProjectionTest
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

set_option maxRecDepth 11500
open PairLift (blade)

theorem star_exchange : exchangeMass starState phIndex = 0 := by
  have none : ∀ i l : Orb, i ∈ blade 0 ∧ l ∉ blade 0 →
      ∀ h : Fin 10, blade h ≠ insert l ((blade 0).erase i) := by decide +kernel
  rw [←phStar,exchangeMass]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
  rw [exchangeEntry,phIndexBlade]
  split
  · rename_i h
    rw [phLoaded,phOutside _ _ _ (none i l h)]
    simp
  · rfl

theorem star_cost :
    floorCost starState 0 phIndex = 0 ∧ estimate starState 0 phIndex = 0 := by
  have f := phBoundary 3 (Real.sqrt (1/18)) (by norm_num) (Real.sq_sqrt (by norm_num))
  rw [phStar] at f
  have b : 0 < bladeWeight starState 0 phIndex := by
    rw [bladeWeight,reference_check.2.1,f.2.2.1]
    norm_num [mu]
  have ce : ceilingMass starState 0 phIndex = 2*disjointMass starState phIndex := by
    rw [ceilingMass,star_exchange,f.1,f.2.2.1,f.2.1,bladeWeight,reference_check.2.1,f.2.2.1]
    norm_num [mu]
  have hi := dominates _ star_data.1.1 star_diag 0 phIndex b.le
  rw [reference_check.2.2.2.2.2.2,mul_zero] at hi
  have l := (below _ star_data.1.1 star_data.1.2.1 star_diag _ reference_slope phIndex).mpr
    ⟨0,0,hi⟩
  have lo := minimum_distance _ star_data.1.1 star_data.1.2.1 star_diag _ reference_slope phIndex
  rw [star_data.2] at lo
  have le : 0 ≤ floorCost starState 0 phIndex := by
    rw [lo]
    norm_num
  have eq := le_antisymm l le
  have g := estimate_gap _ star_data.1.1 star_data.1.2.1 star_diag _ reference_slope phIndex
  rw [ce,sub_self,mul_zero,eq,sub_zero] at g
  exact ⟨eq,g⟩

/-- Sufficient test stated without an unknown global upper bound in the criterion. -/
theorem upper_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Ten.Maximal x ∧
      ∃ j : Fin 210, 0 < bladeWeight x (orbitalK x) j ∧ 0 < ‖x j‖^2 ∧
        estimate x (orbitalK x) j ≤ 0 := by
  constructor
  · intro mx
    have g := (tensor_iff.trans global_iff.symm).mp mx
    have f := phBoundary 3 (Real.sqrt (1/18)) (by norm_num) (Real.sq_sqrt (by norm_num))
    rw [phStar] at f
    have b : 0 < bladeWeight starState 0 phIndex := by
      rw [bladeWeight,reference_check.2.1,f.2.2.1]
      norm_num [mu]
    have k := read_k _ star_data.1.1 star_diag (by rw [reference_check.2.1];norm_num) 0
      ((reference_check.1 0).mpr rfl)
    refine ⟨starState,star_data.1.1,star_data.1.2.1,star_diag,?_,phIndex,
      by rw [k]; exact b,by rw [f.1];norm_num,by rw [k,star_cost.2]⟩
    intro y ny py
    have le : P₂ y ≤ 89/972 := g.2 ⟨y,ny,py,rfl⟩
    linarith only [star_data.2,le]
  · rintro ⟨x,n,p,dg,mx,j,b,a,h⟩
    have s := known_slope x n p dg mx
    exact Seven.pivot_iff.mpr ⟨x,n,p,dg,mx,j,b,a,
      (below x n p dg _ s j).mp ((upper x n p dg mx _ s j).trans h)⟩

theorem tensor_low (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (low : 972*p₂ ψ ≤ 69.112282) :
    ∃ U : Matrix10, Unitary16.Unitary U ∧ Diag (Cut16.move U (compress ψ)) ∧
    ∀ V : Matrix10, Unitary16.Unitary V →
      let y := Cut16.move V (compress ψ)
      Diag y → residualSq y (optimal y) < (W y+8/27)*(31/27-W y) := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  obtain ⟨U,hu,_,_,_,_,_,sq,_,_,_⟩ := Attack91.frame _ nx
  refine ⟨U,hu,sq.trans (by rw [px];norm_num),?_⟩
  intro V hv y dg
  have ny : N y = 1 := (Cut16.norm_preserved V hv _).trans nx
  have py : P₁ y = 7/54 := (Cut16.unchanged V hv _).1.trans px
  have z : P₂ y = p₂ ψ := by
    rw [show P₂ y = P₂ (compress ψ) from (Cut16.unchanged V hv _).2,
      P₂,tensor_compress ψ alt]
  have e : 972*P₂ y = 58+27*W y := Attack91.score y ny py
  rw [z] at e
  exact sub_pos.mp (margin_small y ny py dg (by linarith only [low,e]))

end SevenAudit
#check SevenAudit.star_exchange
#print axioms SevenAudit.star_exchange
#check SevenAudit.star_cost
#print axioms SevenAudit.star_cost
#check SevenAudit.upper_iff
#print axioms SevenAudit.upper_iff
#check SevenAudit.tensor_low
#print axioms SevenAudit.tensor_low
