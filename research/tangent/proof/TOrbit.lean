import FullTangent
import TiltDecision

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

def velocities (x : Input) : Submodule ℝ FrameBudget.Field :=
  Submodule.span ℝ {v | ∃ A : Matrix10, (Matrix.of A)ᴴ = -(Matrix.of A) ∧ v = emb (generator A x)}

theorem start (x : Input) (A : Matrix10) : Cut16.move (flow A 0) x = x := by
  rw [flow_zero,AffineAttainment.id_move]

theorem path (x : Input) (A : Matrix10) :
    HasDerivAt (fun t => Cut16.move (flow A t) x) (generator A x) 0 :=
  hasDerivAt_pi.mpr (generator_derivative A x)

theorem flow_der (x : Input) (A : Matrix10) (f : Input → ℝ)
    (smooth : ContDiff ℝ 1 f) (const : ∀ t, f (Cut16.move (flow A t) x) = f x) :
    fderiv ℝ f x (generator A x) = 0 := by
  have a := (smooth.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 (path x A)
  simp only [Function.comp_def,start,const] at a
  exact a.unique (hasDerivAt_const _ _)

theorem n_move (U : Matrix10) (hu : Unitary16.Unitary U) (x : Input) : N (Cut16.move U x) = N x :=
  Cut16.norm_preserved U hu x

theorem generator_mem (x : Input) (A : Matrix10) (sk : (Matrix.of A)ᴴ = -(Matrix.of A)) :
    emb (generator A x) ∈ tangent x := by
  rw [mem_tan,← radial_derivative,normalResponse,directional_critical level smooth_level]
  refine ⟨flow_der x A N smooth_n (fun t => Cut16.norm_preserved _ (flow_unitary A sk t) _),
    flow_der x A level smooth_level ?_⟩
  intro t
  rw [level,level,S_purity,S_purity,n_move _ (flow_unitary A sk t),
    (Cut16.unchanged _ (flow_unitary A sk t) _).1]

theorem orbit_tan (x : Input) : velocities x ≤ tangent x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,h,rfl⟩
  exact generator_mem x A h

theorem turning (x w : Input) (A : Matrix10) :
    HasDerivAt (fun t => Cut16.move (flow A t) (line x w t)) (w + generator A x) 0 := by
  have h := (path x A).add ((hasDerivAt_id' (0:ℝ)).smul (path w A))
  simp only [real_line,start,zero_smul,one_smul,zero_add] at *
  convert h using 1
  · funext t;rw [← real_line,transportLine,real_line];rfl
  · exact add_comm _ _

theorem gen_null (x w : Input) (A : Matrix10) (sk : (Matrix.of A)ᴴ = -(Matrix.of A))
    (k : ℝ) (s : Slope x k) :
    Kform x k (w + generator A x) (w + generator A x) = Kform x k w w := by
  have move (t : ℝ) :
      lag x k (Cut16.move (flow A t) (line x w t)) = lag x k (line x w t) := by
    have hu := flow_unitary A sk t
    have ss : S (Cut16.move (flow A t) (line x w t)) = S (line x w t) := by
      rw [S_purity,S_purity,(Cut16.unchanged _ hu _).1]
    unfold lag objective level
    rw [ss,n_move _ hu,energyMove _ hu]
  have g := tail_limit x k s _ (by simp [start,real_line]) _ (turning x w A)
  simp_rw [move] at g
  have l : HasDerivAt (fun t : ℝ => line x w t) w 0 := by
    simpa only [one_smul,real_line] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  rw [k_diag,k_diag,tendsto_nhds_unique g (tail_limit x k s _ (by simp [real_line]) _ l)]

theorem kill (x : Input) (k : ℝ) (s : Slope x k) (v : FrameBudget.Field)
    (a : v ∈ velocities x) (w : Input) : Kform x k w (emb.symm v) = 0 := by
  induction a using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨A,sk,rfl⟩ := hy
    rw [LinearEquiv.symm_apply_apply]
    have b := gen_null x 0 A sk k s
    have h := gen_null x w A sk k s
    simp at b
    simp only [map_add,ContinuousLinearMap.add_apply,b,k_symm x k (generator A x) w] at h
    linarith
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add,hy,hz,add_zero]
  | smul a y _ hy => simp only [map_smul,hy,smul_zero]

theorem quotient_test (x : Input) (k : ℝ) (s : Slope x k) :
    FullTest.passes x k (tangent x) ↔ FullTest.passes x k (FullTest.slice x (velocities x)) := by
  refine FullTest.compress x k _ (orbit_tan x) ?_
  intro u hu w
  have e (z : Input) : Kform x k z u = 0 := by
    simpa using kill x k s _ hu z
  simp only [map_sub,ContinuousLinearMap.sub_apply,e,k_symm x k u w]
  ring

end FT
#check FT.start
#print axioms FT.start
#check FT.path
#print axioms FT.path
#check FT.flow_der
#print axioms FT.flow_der
#check FT.generator_mem
#print axioms FT.generator_mem
#check FT.orbit_tan
#print axioms FT.orbit_tan
#check FT.turning
#print axioms FT.turning
#check FT.gen_null
#print axioms FT.gen_null
#check FT.kill
#print axioms FT.kill
#check FT.quotient_test
#print axioms FT.quotient_test

#check FT.n_move
#print axioms FT.n_move
