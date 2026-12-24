import Joint.Realizes
import Joint.Second
import SymCheck.Attained

/- The lower and upper endpoints refer to exactly the same ordered partial
   traces on complex input. Compactness makes the strict upper bound apply
   to the maximum, not merely pointwise. -/
noncomputable section
namespace PairLift
open Purity16 Paper16 PairBox
set_option maxHeartbeats 4200000
open scoped ComplexConjugate

theorem attained89 :
    ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = 89/972 ∧
      FieldHessian.spectralL 4 x = 8/3 := by
  let t : ℝ := Real.sqrt (1/18)
  have s : t^2 = 1/18 := Real.sq_sqrt (by norm_num)
  obtain ⟨a,p⟩ := model t s
  have g : gap (witness t) := by
    simp [gap,degree,witness]
    all_goals constructor <;> linarith only [s]
  obtain ⟨u,h,l,q⟩ := realizes _ _ a g
  exact ⟨_,u,h,q.trans p,l⟩

theorem continuous_purity (n : ℕ) :
    Continuous (fun x : Input => purity (tensor (load x)) n) := by
  have elem (a : Four) : Continuous (fun x : Input => tensor (load x) a) := by
    apply Continuous.div_const
    apply continuous_const.mul
    change Continuous (fun x : Input =>
      if hs : (supp a).card = 4 then x (numbering.symm ⟨supp a,hs⟩) else 0)
    by_cases h : (supp a).card = 4
    · simp only [dif_pos h]
      exact continuous_apply _
    · simp only [dif_neg h]
      exact continuous_const
  have g (a b : First n) : Continuous (fun x : Input => gamma (tensor (load x)) n a b) := by
    unfold gamma amp
    apply continuous_finset_sum
    intro k _
    exact (elem _).mul ((elem _).star)
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finset_sum
  intro i _
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  apply continuous_finset_sum
  exact fun j _ => (g _ _).mul (g _ _)

def fields := {x : Input | (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54}

theorem compact : IsCompact fields := by
  have closed : IsClosed fields := by
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (continuous_purity 1) continuous_const
  refine (isCompact_closedBall (0 : Input) 1).of_isClosed_subset closed ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  intro i
  have a := Finset.single_le_sum (f:=fun i => ‖x i‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hx.1] at a
  nlinarith only [a]

theorem maximum915475 :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} m ∧
      89 ≤ 972*m ∧ 972*m < 91.5475 := by
  obtain ⟨v,u,p,q,_⟩ := attained89
  have hv : v ∈ fields := ⟨u,p⟩
  have c : Continuous P₂ := continuous_purity 2
  obtain ⟨x,hx,maximal⟩ := compact.exists_isMaxOn ⟨v,hv⟩ c.continuousOn
  refine ⟨P₂ x,⟨⟨x,hx.1,hx.2,rfl⟩,?_⟩,?_,CPair.unrestricted915475 x hx.1 hx.2⟩
  · rintro y ⟨z,uz,pz,rfl⟩
    exact maximal (show z ∈ fields from ⟨uz,pz⟩)
  · have lower : P₂ v ≤ P₂ x := maximal hv
    linarith only [lower,q]

end PairLift
#print axioms PairLift.attained89
#print axioms PairLift.continuous_purity
#print axioms PairLift.compact
#print axioms PairLift.maximum915475
