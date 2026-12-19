import MAATSO10.ChannelOperators
/-! Identifying the actual orthogonal projections, without an invariant-count
hypothesis or an assumption of completeness of the spectral list. -/
noncomputable section
namespace MAAT.Channels
set_option maxHeartbeats 1200000

variable {A : Eight → Eight} {j : Label} {F T : Eight}

lemma shape_ext (hf : Shape F) (ht : Shape T)
    (h : ∀ W, Shape W → ip W F = ip W T) : F = T := by
  have eq : ∑ x, (F x - T x)^2 = 0 := by
    have e₁ := h F hf
    have e₂ := h T ht
    have e₃ := ip_comm T F
    simp only [sub_sq]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_assoc,← Finset.mul_sum,pow_two,ip] at *
    linarith only [e₁,e₂,e₃]
  funext x
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq x (Finset.mem_univ _)))

lemma comp_ext (hf : Shape F) (ht : Shape T)
    (h : ∀ i W, Shape W → component i W F = component i W T) : F = T := by
  apply shape_ext hf ht
  intro W hw
  rw [resolve_ip, resolve_ip]
  simp only [fun i => h i W hw]

theorem commute (ht : Shape T) : L (R T) = R (L T) := by
  apply comp_ext ht.right.left ht.left.right
  intro i W hw
  rw [left_action i hw ht.right,right_action i hw ht.left,
      right_action i hw ht,left_action i hw ht]
  ring

lemma Selects.pairing (a : Selects A j) (hf : Shape F) (ht : Shape T) :
    ip F (A T) = component j F T := by
  rw [resolve_ip]
  simp only [fun i => a.filter i hf ht]
  cases j <;> simp +decide

lemma Selects.square (a : Selects A j) (ht : Shape T) :
    ip (A T) (A T) = component j T T := by
  rw [a.pairing (a.shape ht) ht,component_comm j T (A T),a.filter j ht ht,if_pos rfl]

lemma singleScale {T : Eight} (ht : Shape T) (c : ℝ) : Shape (c • T) := by
  simpa only [zero_smul,add_zero] using ht.lin ht c 0
lemma comp_scale (i : Label) (F T : Eight) (c : ℝ) :
    component i F (c • T) = c * component i F T := by
  simpa only [zero_smul,add_zero,zero_mul] using component_lin i F T T c 0

def joint (l r : ℝ) (T : Eight) := Shape T ∧ L T = l • T ∧ R T = r • T

/-- Characterization by membership and orthogonality of the residual. -/
def Projects (A : Eight → Eight) (l r : ℝ) : Prop :=
  ∀ T, Shape T → joint l r (A T) ∧ ∀ W, joint l r W → ip W (A T) = ip W T

lemma Selects.image (a : Selects A j) (ht : Shape T) :
    joint (leftValue j) (rightValue j) (A T) := by
  have hu := a.shape ht
  refine ⟨hu,comp_ext hu.left (singleScale hu _) ?_,comp_ext hu.right (singleScale hu _) ?_⟩
  · intro i W hw
    rw [left_action i hw hu,comp_scale,a.filter i hw ht]
    by_cases h : i = j <;> simp [h]
  · intro i W hw
    rw [right_action i hw hu,comp_scale,a.filter i hw ht]
    by_cases h : i = j <;> simp [h]

lemma values_unique (i j : Label)
    (l : leftValue i = leftValue j) (r : rightValue i = rightValue j) : i = j := by
  cases i <;> cases j <;> norm_num [leftValue,rightValue,exchange,traceIn] at *

lemma Selects.fixed (a : Selects A j) (h : joint (leftValue j) (rightValue j) T) : A T = T := by
  apply comp_ext (a.shape h.1) h.1
  intro i W hw
  rw [a.filter i hw h.1]
  split_ifs with he
  · rfl
  symm
  by_contra hn
  have hl := left_action i hw h.1
  have hr := right_action i hw h.1
  rw [h.2.1,comp_scale] at hl
  rw [h.2.2,comp_scale] at hr
  exact he (values_unique i j (mul_right_cancel₀ hn hl.symm) (mul_right_cancel₀ hn hr.symm))

theorem Selects.projects (a : Selects A j) : Projects A (leftValue j) (rightValue j) := by
  intro T ht
  refine ⟨a.image ht,?_⟩
  intro W hw
  rw [a.pairing hw.1 ht,component_comm j T W,← a.pairing ht hw.1,
      a.fixed hw,ip_comm]

theorem orthogonal5940 : Projects proj5940 2 (-6) := by
  convert filter5940.projects using 1 <;> norm_num [leftValue,rightValue,exchange,traceIn]
theorem orthogonal2100 : Projects proj2100 6 (-6) := by
  convert filter2100.projects using 1 <;> norm_num [leftValue,rightValue,exchange,traceIn]
theorem orthogonal45 : Projects proj45 16 36 := by
  convert filter45.projects using 1 <;> norm_num [leftValue,rightValue,exchange,traceIn]

end MAAT.Channels
