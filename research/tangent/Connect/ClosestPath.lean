import Connect.Closest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Differentiate at the reference, not at a moving unknown state.
   The unitary inverse permits this change in the minimized function. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 AffineAttainment
open scoped InnerProductSpace
set_option maxHeartbeats 4200000

theorem sign_control (x : Input) :
    scalarMatrix (-1) ≠ idFrame ∧ Unitary16.Unitary (scalarMatrix (-1)) ∧
    Cut16.move (scalarMatrix (-1)) x = Cut16.move idFrame x := by
  refine ⟨?_,scalar_unitary (-1) (by simp),?_⟩
  · intro h
    have e := congrFun (congrFun h 0) 0
    norm_num [scalarMatrix,idFrame] at e
  · have a : Unitary16.act (scalarMatrix (-1)) (tensor (load x)) = tensor (load x) := by
      funext v
      rw [act_scalar]
      norm_num
    rw [id_move,Cut16.move,a,compress_tensor]

theorem move_sub (V : Matrix10) (x y : Input) :
    Cut16.move V (x-y) = Cut16.move V x - Cut16.move V y := by
  have h : load (x - y) = load x - load y := by
    ext s : 1
    by_cases hs : s.card = 4
    · rw [PiLp.sub_apply,load_at _ ⟨s,hs⟩,load_at _ ⟨s,hs⟩,load_at _ ⟨s,hs⟩];rfl
    · rw [PiLp.sub_apply,load_grade _ _ hs,load_grade _ _ hs,load_grade _ _ hs,sub_zero]
  funext i
  simp only [Cut16.move,compress,h,Unitary16.act,tensor,PiLp.sub_apply,Pi.sub_apply,
    mul_sub,sub_div,Finset.sum_sub_distrib]

theorem closest_star (x : Input) (U : Matrix10) (hu : Unitary16.Unitary U)
    (minU : ∀ V : Matrix10, Unitary16.Unitary V →
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ ∑ i, ‖Cut16.move V x i - starState i‖^2)
    (V : Matrix10) (hv : Unitary16.Unitary V) :
    (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤
      ∑ i, ‖Cut16.move U x i - Cut16.move V starState i‖^2 := by
  obtain ⟨R,hr,inv⟩ := undo V hv
  have h := minU (comp R U) (comp_unitary R U hr hu)
  rw [move_comp] at h
  have f := Cut16.norm_preserved R hr (Cut16.move U x - Cut16.move V starState)
  rw [move_sub,inv] at f
  exact h.trans_eq f

theorem stationary_path (x : Input) (U : Matrix10) (hu : Unitary16.Unitary U)
    (minU : ∀ V : Matrix10, Unitary16.Unitary V →
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ ∑ i, ‖Cut16.move V x i - starState i‖^2)
    (V : ℝ → Matrix10) (hv : ∀ t, Unitary16.Unitary (V t)) (v0 : V 0 = idFrame)
    (w : Input) (dw : ∀ i, HasDerivAt (fun t => Cut16.move (V t) starState i) (w i) 0) :
    ∑ i, inner ℝ (Cut16.move U x i - starState i) (w i) = 0 := by
  let y := Cut16.move U x
  let g (t : ℝ) (i : Fin 210) := y i - Cut16.move (V t) starState i
  have m : IsLocalMin (fun t => ∑ i, ‖g t i‖^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change (∑ i, ‖g 0 i‖^2) ≤ ∑ i, ‖g t i‖^2
    simpa only [g,y,v0,id_move] using
      (show (∑ i, ‖g 0 i‖^2) ≤ ∑ i, ‖g t i‖^2 from by
         simp only [g,y,v0,id_move]
         exact closest_star x U hu minU _ (hv t))
  have d (i : Fin 210) : HasDerivAt (fun t => ‖g t i‖^2)
      (2 * inner ℝ (g 0 i) (-w i)) 0 := ((dw i).const_sub (y i)).norm_sq
  have z := m.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i t => ‖g t i‖^2) (A':=fun i => 2 * inner ℝ (g 0 i) (-w i)) (fun i _ => d i))
  simp only [g,v0,id_move,y,inner_neg_right,← Finset.mul_sum,Finset.sum_neg_distrib] at z
  linarith only [z]

end Connect
#check Connect.sign_control
#print axioms Connect.sign_control
#check Connect.move_sub
#print axioms Connect.move_sub
#check Connect.closest_star
#print axioms Connect.closest_star
#check Connect.stationary_path
#print axioms Connect.stationary_path
