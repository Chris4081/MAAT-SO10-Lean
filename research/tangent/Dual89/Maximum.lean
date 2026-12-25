import Dual89.Witness
import Dual89.Rigidity
import Attack91.Tensor
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91 CPair

theorem maximum_at_endpoint :
    IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧
      L₄ x = 8/3 ∧ P₂ x = q} (89/972) := by
  refine ⟨attained,?_⟩
  rintro _ ⟨x,n,p,l,rfl⟩
  linarith only [endpoint89 x n p l]

theorem equality_case (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (l : L₄ x = 8/3) (q : 972*P₂ x = 89) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      let y := load (Cut16.move U x)
      Diagonal y ∧ occ y = reference ∧ profile y := by
  obtain ⟨U,hu,hx,n,o,_,_,_,w,d,b⟩ := frame x unit
  rw [l] at b
  refine ⟨U,hu,d,o.trans ((endpoint_iff x unit p).mp l),rigid _ hx n b ?_⟩
  rw [w]
  linarith only [q,Attack91.score x unit p]

theorem tensor_bound (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : p₁ ψ = 7/54) :
    972*p₂ ψ ≤ 89+27*distanceSq (compress ψ)+(3645/512)*distanceSq (compress ψ)^2 ∧
    (2.6254 ≤ L₄ (compress ψ) → 972*p₂ ψ < 90) ∧
    (L₄ (compress ψ) = 8/3 → 972*p₂ ψ ≤ 89) := by
  have n : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]
    exact unit
  have h : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have e : P₂ (compress ψ) = p₂ ψ := by rw [P₂,tensor_compress ψ alt]
  rw [←e]
  exact ⟨modulus _ n h,cutoff90 _ n h,endpoint89 _ n h⟩

theorem real_bound (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) :
    let y : Input := fun i => (x i:ℂ)
    972*P₂ y ≤ 89+27*distanceSq y+(3645/512)*distanceSq y^2 ∧
    (2.6254 ≤ L₄ y → 972*P₂ y < 90) ∧ (L₄ y = 8/3 → 972*P₂ y ≤ 89) := by
  have n : ∑ i, ‖(x i:ℂ)‖^2 = 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit
  exact ⟨modulus _ n p,cutoff90 _ n p,endpoint89 _ n p⟩

end Dual89
#print axioms Dual89.maximum_at_endpoint
#print axioms Dual89.equality_case
#print axioms Dual89.tensor_bound
#print axioms Dual89.real_bound
