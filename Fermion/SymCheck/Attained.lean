import SymCheck.Endpoint
noncomputable section
namespace PairBox
set_option maxHeartbeats 3200000
def witness (t : ℝ) : PairAmp := ![3*t,t,t,t,t,t,t,t,t,t]
lemma model (t : ℝ) (s : t^2=1/18) :
    admissible (witness t) (8/3) ∧ value (witness t)=89/972 := by
  have q : t^4=(1/18)^2 := by rw [← s];ring
  simp [admissible,value,W,haf,degree,witness,Fin.sum_univ_succ]
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> linarith only [s,q]
theorem sharp_endpoint :
    IsGreatest {p : ℝ | ∃ x : PairAmp, admissible x (8/3) ∧ value x=p} (89/972) := by
  refine ⟨⟨_,model (Real.sqrt (1/18)) (Real.sq_sqrt (by norm_num))⟩,?_⟩
  rintro p ⟨x,h,rfl⟩
  exact at_endpoint x h
end PairBox
#print axioms PairBox.sharp_endpoint
