import Seven.Combine
import Seven.GlobalBound
import Seven.ExactTensor

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def Pass (x : Input) : Prop :=
  ∃ j : Fin 210, 0 < bladeWeight x (orbitalK x) j ∧ 0 < ‖x j‖^2 ∧
    ∃ c : Mix, ∃ z : ℂ, budgetLeft x (orbitalK x) j c z ≤ 0

def Uncovered (x : Input) : Prop :=
  Ten.Region x ∧ 2.3716 < Attack91.L₄ x ∧ Rows x (orbitalK x) ∧ ¬ Pass x

theorem reduced :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
      ∀ x : Input, Uncovered x → 0 ≤ scalarDeficit x := by
  rw [Ten.final_iff]
  constructor
  · exact fun h x hx => h x hx.1
  intro h x r
  have n := r.1.1
  have p := r.1.2.1
  have dg := r.1.2.2.1
  have s := r.1.2.2.2.2.1
  apply (scalar_equiv x n p dg (orbitalK x) s).mpr
  by_contra! q
  have u : Uncovered x := by
    refine ⟨r,strongCut x n p q.le,(rows_iff x n p dg (orbitalK x)).mpr s,?_⟩
    rintro ⟨j,b,a,c,z,test⟩
    exact q.not_ge (one_pivot x n p dg _ s j b a c z test)
  exact q.not_ge (projected_bound x n p dg (h x u))

theorem star_diag : Diag starState := by
  rw [←phStar]
  exact phDiag _ _ (by norm_num) (Real.sq_sqrt (by norm_num))

theorem star_pass : Pass starState := by
  have f := phBoundary 3 (Real.sqrt (1/18)) (by norm_num) (Real.sq_sqrt (by norm_num))
  rw [phStar] at f
  have k := read_k _ star_data.1.1 star_diag (by rw [reference_check.2.1];norm_num) 0
    ((reference_check.1 0).mpr rfl)
  have b : 0 < bladeWeight starState 0 phIndex := by
    rw [bladeWeight,reference_check.2.1,f.2.2.1]
    norm_num [mu]
  rw [Pass,k]
  refine ⟨phIndex,b,by rw[f.1];norm_num,0,0,?_⟩
  have h := dominates _ star_data.1.1 star_diag 0 phIndex b.le
  rwa [reference_check.2.2.2.2.2.2,mul_zero] at h

theorem pivot_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ Maximal x ∧ Pass x := by
  refine (tensor_iff.trans global_iff.symm).trans ?_
  constructor
  · intro mx
    refine ⟨starState,star_data.1.1,star_data.1.2.1,star_diag,?_,star_pass⟩
    intro y ny py
    have le : P₂ y ≤ 89/972 := mx.2 ⟨y,ny,py,rfl⟩
    linarith only [star_data.2,le]
  · rintro ⟨x,n,p,dg,mx,j,b,a,c,z,test⟩
    have lo := mx starState star_data.1.1 star_data.1.2.1
    have q : 89 ≤ 972*P₂ x := by linarith only [lo,star_data.2]
    obtain ⟨k,⟨s,_⟩,_⟩ := regular_price x n p (by linarith only [q]) (critical x n p mx)
    have kx := read_k x n dg (score_positive x n p (by linarith only [q])) k
      (of_slope x n p dg k s)
    rw [kx] at b test
    have cap := one_pivot x n p dg k s j b a c z test
    refine ⟨⟨x,n,p,by linarith only [q,cap]⟩,?_⟩
    rintro v ⟨y,ny,py,rfl⟩
    exact (mx y ny py).trans (by linarith only [cap])

end Seven
#check Seven.reduced
#print axioms Seven.reduced
#check Seven.star_diag
#print axioms Seven.star_diag
#check Seven.star_pass
#print axioms Seven.star_pass
#check Seven.pivot_iff
#print axioms Seven.pivot_iff
