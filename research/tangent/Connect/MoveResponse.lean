import Connect.SingularMove

/- Along a straight line the field need not be normalized. Transfer
   the homogeneous energy first, treating the zero field separately. -/
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16
set_option maxHeartbeats 5600000

theorem energyMove (U : Matrix10) (hu : Unitary16.Unitary U) (x : Input) :
    energy (Cut16.move U x) = energy x := by
  let y := Cut16.move U x
  have n : N y = N x := Cut16.norm_preserved U hu x
  change energy y = energy x
  rcases (show 0 ≤ N x from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with z|p
  · obtain ⟨lx,hx,_⟩ := uniform x
    obtain ⟨ly,hy,_⟩ := uniform y
    rw [n] at ly hy
    rw [← z] at lx hx ly hy
    linarith only [lx,hx,ly,hy]
  have s : S y = S x := by
    rw [S_purity,S_purity]
    exact congrArg (16 * ·) (Cut16.unchanged U hu x).1
  let r := (Real.sqrt (N x))⁻¹
  have m : r^2*N x = 1 := by unfold r;rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have sm : Cut16.move U ((r:ℂ) • x) = (r:ℂ) • y := by
    have e := move_smul U (r:ℂ) x
    rw [← load_smul] at e
    simpa only [read_load] using congrArg Purity16.read e
  obtain ⟨nx,_,wx⟩ := scaling x r
  obtain ⟨ny,_,wy⟩ := scaling y r
  rw [n] at ny
  have a : W ((r:ℂ) • y) = W ((r:ℂ) • x) := by
    have i (v : Input) (nv : N v = 1) : W v = 2-32*P₁ v+36*P₂ v := Paper16.identity v nv
    rw [i _ (ny.trans m), i _ (nx.trans m), ← sm, (Cut16.unchanged U hu _).1,
      (Cut16.unchanged U hu _).2]
  rw [wy,wx] at a
  have w : W y = W x := mul_left_cancel₀ (show r^4 ≠ 0 by unfold r; positivity) a
  rw [energy,energy,w,s,n]

theorem responseMove (U : Matrix10) (hu : Unitary16.Unitary U) (x v : Input) :
    response (Cut16.move U x) (Cut16.move U v) = response x v := by
  have n (z : Input) : N (Cut16.move U z) = N z := Cut16.norm_preserved U hu z
  unfold response objective
  simp_rw [← transportLine,energyMove U hu,n]

theorem multiplierMove (U : Matrix10) (hu : Unitary16.Unitary U) (x : Input) (k : ℝ)
    (eq : ∀ v, response x v = k*normalResponse x v) :
    ∀ v, response (Cut16.move U x) v = k*normalResponse (Cut16.move U x) v := by
  obtain ⟨V,hv,left⟩ := undo U hu
  intro v
  rw [← responseMove V hv,← normalMove V hv,left,eq]

end Connect
#check Connect.energyMove
#print axioms Connect.energyMove
#check Connect.responseMove
#print axioms Connect.responseMove
#check Connect.multiplierMove
#print axioms Connect.multiplierMove
