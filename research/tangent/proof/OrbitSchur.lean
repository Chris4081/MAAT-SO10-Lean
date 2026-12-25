import OrbitPair
import OrbitLift
import OrbitGuard

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem link (x : Input) (m : LeastFrame x) (c d : Params) :
    scalar (liftMap x c) (vel x d) = orbitH x c d := by
  rw [lift_spec _ _ _ (vel_tan x d),mixed x m]

theorem canonical (x : Input) (c : Params) :
    Audit.radial x (liftMap x c) = 0 ∧ Audit.Lift x c (liftMap x c) := by
  obtain ⟨r,t⟩ := (mem_tan x _).mp (lift_tan x c)
  exact ⟨r,t,(lift_spec _ _ _ (vel_tan x c)).trans (diagonal x c)⟩

theorem kernel_incl (x : Input) (m : LeastFrame x) (c : Params) (z : vel x c = 0) :
    orbitH x c = 0 := by
  ext d
  rw [LinearF.symmetric,← link x m,← inner_emb,z,map_zero,inner_zero_right]
  rfl

def NormalSolution (x : Input) (D : Params →ₗ[ℝ] Params) :=
  ∀ c e, scalar (vel x (D c)) (vel x e) = orbitH x c e

theorem linear_solve (x : Input) (m : LeastFrame x) :
    ∃ D, NormalSolution x D := by
  obtain ⟨L,h⟩ := solver x
  exact ⟨L.comp (liftMap x),fun c e => (h _ e).trans (link x m c e)⟩

theorem is_best (x : Input) (m : LeastFrame x) (D : Params →ₗ[ℝ] Params) (eq : NormalSolution x D)
    (c : Params) : Best x (liftMap x c) (D c) :=
  fun e => (eq c e).trans (link x m c e).symm

theorem fit_energy (x : Input) (D : Params →ₗ[ℝ] Params) (eq : NormalSolution x D)
    (c : Params) : N (vel x (D c)) = orbitH x c (D c) := by
  rw [←eq c (D c),←inner_emb,real_inner_self_eq_norm_sq,norm_emb]

theorem schur (x : Input) (m : LeastFrame x) (D : Params →ₗ[ℝ] Params)
    (eq : NormalSolution x D) (c : Params) :
    N (liftMap x c - vel x (D c)) = N (liftMap x c) - orbitH x c (D c) := by
  rw [norm_diff,link x m,fit_energy x D eq]
  ring

theorem budget (x : Input) (k : ℝ) (s : Survivor x k) (c d : Params) :
    let w := liftMap x c
    let z := w - vel x d
    0 ≤ -quadratic (lag x k) x w ∧
    -quadratic (lag x k) x w ≤ 2*remJ k x*N z + 2*Real.sqrt (remJ k x * remJ k z) ∧
    -quadratic (lag x k) x w ≤ cost x k * N z := by
  obtain ⟨⟨n,p,_,_,_,ku,st,qt,_⟩,_⟩ := s
  intro w z
  have t : emb z ∈ tangent x := by
    unfold z w
    rw [map_sub]
    exact (tangent x).sub_mem (lift_tan x c) (vel_tan x d)
  have th := (mem_tan x z).mp t
  have a : quadratic (lag x k) x z = quadratic (lag x k) x w := by
    simpa only [neg_smul,one_smul,sub_eq_add_neg,z] using null_orbit x k st d w (-1)
  rw [← a]
  exact ⟨neg_nonneg.mpr (qt z th.2),tight_guard x z k n p ku th.1⟩

end FrameBudget
#check FrameBudget.link
#print axioms FrameBudget.link
#check FrameBudget.canonical
#print axioms FrameBudget.canonical
#check FrameBudget.kernel_incl
#print axioms FrameBudget.kernel_incl
#check FrameBudget.linear_solve
#print axioms FrameBudget.linear_solve
#check FrameBudget.is_best
#print axioms FrameBudget.is_best
#check FrameBudget.fit_energy
#print axioms FrameBudget.fit_energy
#check FrameBudget.schur
#print axioms FrameBudget.schur
#check FrameBudget.budget
#print axioms FrameBudget.budget
