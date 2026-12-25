import Connect.Margin
import Connect.BlockFees

/- Full residual test with mixed real/imaginary pairs eliminated by
   conjugation symmetry of the tensors and all Gram correction rows. -/
noncomputable section
namespace Connect
open Paper16
open scoped ComplexConjugate
set_option maxHeartbeats 4200000

def ChannelCheck : Prop := ∀ i j : Fin 210,
    residual (axis (i,false)+axis (j,false))=0 ∧ residual (axis (i,true)+axis (j,true))=0

theorem reflect_residual (u : Input) : residual (reflectInput u) = residual u := by
  rw [residual,reflect_margin,reflect_fee,reflect_project];rfl

theorem mixed_zero (i j : Fin 210) :
    residual (axis (i,false)+axis (j,true)) = residual (axis (i,false))+residual (axis (j,true)) := by
  have eq : reflectInput (axis (i,false)+axis (j,true)) = axis (i,false)-axis (j,true) := by
    funext k
    by_cases h : j = k <;> simp [reflectInput,axis,h,apply_ite (conj : ℂ → ℂ),sub_eq_add_neg]
  have e := reflect_residual (axis (i,false)+axis (j,true))
  rw [eq] at e
  linarith only [e,residual_para (axis (i,false)) (axis (j,true))]

theorem channel_check (h : ChannelCheck) : FiniteCheck := by
  have z : residual 0 = 0 := by
    have e := residual_para 0 0
    simp only [zero_add,sub_zero] at e
    linarith only [e]
  have diag (i : Fin 210) (b : Bool) : residual (axis (i,b)) = 0 := by
    have d : residual (axis (i,b)+axis (i,b)) = 0 := by
      cases b
      · exact (h i i).1
      · exact (h i i).2
    have e := residual_para (axis (i,b)) (axis (i,b))
    rw [d,sub_self,z] at e
    linarith only [e]
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩
  · exact (h i j).1
  · rw [mixed_zero,diag,diag,zero_add]
  · rw [add_comm,mixed_zero,diag,diag,zero_add]
  · exact (h i j).2

theorem real_tests (h : ∀ i j : Fin 210,
    residual (axis (i,false)+axis (j,false))=0 ∧ residual (axis (i,true)+axis (j,true))=0)
    (u : Input) : residual u = 0 :=
  finite_zero residual residual_para residual_cont (channel_check h) u

theorem triangle_check (h : ∀ i j : Fin 210, i ≤ j →
    residual (axis (i,false)+axis (j,false))=0 ∧ residual (axis (i,true)+axis (j,true))=0) :
    ChannelCheck := by
  intro i j
  rcases le_total i j with hi|hj
  · exact h i j hi
  · rw [add_comm (axis (i,false)),add_comm (axis (i,true))]
    exact h j i hj

end Connect
#check Connect.reflect_residual
#print axioms Connect.reflect_residual
#check Connect.mixed_zero
#print axioms Connect.mixed_zero
#check Connect.channel_check
#print axioms Connect.channel_check
#check Connect.real_tests
#print axioms Connect.real_tests
#check Connect.triangle_check
#print axioms Connect.triangle_check
