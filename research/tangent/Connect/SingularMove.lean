import Connect.Endpoint

/- The first-purity normal transforms on the whole space. A left
   inverse of the exterior action suffices, even at singular points. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16
set_option maxHeartbeats 5600000

theorem transportLine (U : Matrix10) (x u : Input) (t : ℝ) :
    Cut16.move U (line x u t) = line (Cut16.move U x) (Cut16.move U u) t := by
  have sm (a : ℂ) : Cut16.move U (a • u) = a • Cut16.move U u := by
    have e := move_smul U a u
    rw [← load_smul] at e
    simpa only [read_load] using congrArg Purity16.read e
  have sub (a b : Input) : line a b t = a - (-(t:ℂ)) • b := by
    funext i
    simp [line]
  rw [sub,move_sub,sm,← sub]

theorem normalMove (U : Matrix10) (hu : Unitary16.Unitary U) (x u : Input) :
    normalResponse (Cut16.move U x) (Cut16.move U u) = normalResponse x u := by
  have eq (z : Input) : level (Cut16.move U z) = level z := by
    have nz : N (Cut16.move U z) = N z := Cut16.norm_preserved U hu z
    rw [level,level,S_purity,S_purity,(Cut16.unchanged U hu z).1,nz]
  unfold normalResponse
  simp_rw [← transportLine,eq]

theorem singularFrame (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (van : ∀ u, normalResponse x u = 0)
    (U : Matrix10) (hu : Unitary16.Unitary U) :
    N (Cut16.move U x) = 1 ∧ P₁ (Cut16.move U x) = 7/54 ∧
      ∀ u, normalResponse (Cut16.move U x) u = 0 := by
  refine ⟨(Cut16.norm_preserved U hu x).trans n, ((Cut16.unchanged U hu x).1).trans p, ?_⟩
  obtain ⟨V,hv,left⟩ := undo U hu
  intro u
  rw [← normalMove V hv,left,van]

theorem singularMove (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (van : ∀ u, normalResponse x u = 0)
    (U : Matrix10) (hu : Unitary16.Unitary U) : ∀ u, normalResponse (Cut16.move U x) u = 0 :=
  (singularFrame x n p van U hu).2.2

end Connect
#check Connect.singularFrame
#print axioms Connect.singularFrame
#check Connect.transportLine
#print axioms Connect.transportLine
#check Connect.normalMove
#print axioms Connect.normalMove
#check Connect.singularMove
#print axioms Connect.singularMove
