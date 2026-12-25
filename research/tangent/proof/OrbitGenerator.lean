import OrbitSchur

noncomputable section
namespace FrameBudget
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

theorem line_velocity (x u : Input) (c : Params) (a : ℝ) :
    vel (line x u a) c = line (vel x c) (vel u c) a := by
  have t := path_vel (line x u a) c
  have h := (path_vel x c).add ((path_vel u c).const_smul a)
  have e : (fun r : ℝ => shift (line x u a) (r • c)) =
      (fun r : ℝ => shift x (r • c)) + a • (fun r : ℝ => shift u (r • c)) := by
    funext r
    unfold shift
    rw [transportLine,real_line]
    rfl
  rw [e] at t
  rw [real_line]
  exact t.unique h

theorem scalar_skew (x y : Input) (c : Params) :
    scalar x (vel y c) = - scalar (vel x c) y := by
  have z (u : Input) : ⟪emb u,emb (vel u c)⟫_ℝ = 0 := by
    rw [inner_emb,Audit.scalar]
    have a := ((mem_tan u _).mp (vel_tan u c)).1
    unfold Audit.radial at a
    rw [a,zero_div]
  have q := z (line x y 1)
  rw [line_velocity,real_line,real_line,one_smul,one_smul,map_add,map_add,
    inner_add_left,inner_add_right,inner_add_right,z,z,real_inner_comm (emb (vel x c)) (emb y)] at q
  rw [← inner_emb,← inner_emb]
  linarith only [q]

end FrameBudget
#check FrameBudget.line_velocity
#print axioms FrameBudget.line_velocity
#check FrameBudget.scalar_skew
#print axioms FrameBudget.scalar_skew
