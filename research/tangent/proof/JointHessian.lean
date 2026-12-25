import QuarticGuard
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


/-- Real Euclidean scalar product by polarization, in the coordinates of N. -/
def scalar (w v : Input) := (N (line w v 1) - N w - N v)/2

/-- A common test vector. Its orbital inner product is measured by the
    corresponding basis Hessian. We require tangency to the homogeneous level. -/
def Lift (x : Input) (c : Params) (w : Input) :=
  normalResponse x w = 0 ∧ scalar w (vel x c) = orbitH x c c

theorem residual_norm (x : Input) (c : Params) (w : Input) (l : Lift x c w)
    (b : 0 < N (vel x c)) :
    N (w + (-(orbitH x c c)/N (vel x c)) • vel x c) =
    N w - orbitH x c c ^ 2 / N (vel x c) := by
  have t := l.2
  unfold scalar at t
  rw [←real_line,n_line]
  have e : N (line w (vel x c) 1) - N w - N (vel x c) = 2*orbitH x c c := by linarith only [t]
  rw [e]
  field_simp
  ring

def Coupled (x : Input) (k : ℝ) :=
  ∀ c : Params,
    let v := vel x c
    let h := orbitH x c c
    0 ≤ h ∧ (∀ w : Input, ∀ a : ℝ, quadratic (lag x k) x (w + a • v) = quadratic (lag x k) x w) ∧
    ∀ w : Input, Lift x c w → 0 < N v →
      let z := w + (-h/N v) • v
      let d := N w - h^2 / N v
      0 ≤ d ∧ 0 ≤ -quadratic (lag x k) x w ∧
      -quadratic (lag x k) x w ≤ (3*J k x+capJ k)*d + J k x * radial x z ^ 2 ∧
      ∀ r : ℝ, 0 ≤ J k x + r^2*(quadratic (lag x k) x w +
        J k x*(2*d+radial x z^2)) + r^4*J k z

theorem joint (x : Input) (k : ℝ) (s : Survivor x k) : Coupled x k := by
  obtain ⟨⟨n,p,_,_,_,ku,st,qt,_⟩,_,hs,_⟩ := s
  intro c v h
  refine ⟨(matrix_iff x).mpr hs c, null_orbit x k st c,?_⟩
  intro w l b z d
  have e : N z = d := residual_norm x c w l b
  have f : quadratic (lag x k) x z = quadratic (lag x k) x w := null_orbit x k st c w (-h/N v)
  refine ⟨e ▸ (show 0 ≤ N z from sum_nonneg fun _ _ => sq_nonneg _),
    neg_nonneg.mpr (qt w l.1),?_,?_⟩
  · rw [←e,←f]
    exact guard_q x z k n p ku
  intro r
  rw [←e,←f]
  exact even_line x z k n p ku r

theorem tensor_joint (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, ∃ U : Matrix10, Unitary16.Unitary U ∧
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ Survivor x k ∧ LeastFrame x ∧ Coupled x k ∧
      ∀ V : Matrix10, Unitary16.Unitary V →
        let y := Cut16.move V (compress ψ)
        (972*p₂ ψ-89)/54000000 < oneMass y ∧
        ∃ A B : Tile, (A ∩ B).card = 1 ∧
          (972*p₂ ψ-89)/15000000000 < ‖load y A‖^2 * ‖load y B‖^2 := by
  obtain ⟨k,U,hu,e,c,l,_⟩ := simultaneous ψ alt n p mx high
  exact ⟨k,U,hu,e,c,l,joint _ _ c,tensor_bounds ψ alt n p _ high le_rfl⟩

end Audit
#check Audit.residual_norm
#print axioms Audit.residual_norm
#check Audit.joint
#print axioms Audit.joint
#check Audit.tensor_joint
#print axioms Audit.tensor_joint
