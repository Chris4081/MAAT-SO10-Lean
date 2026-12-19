import MAATSO10.TailBlocks
/-! Count head incidences and compare the mixed and residual blocks. -/
noncomputable section
namespace MAAT.Fock.Tail
open MAAT.Cone MAAT.Heavy
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def mass (j : ℕ) (x : Space) := ∑ s, if degree s = j then x s*x s else 0
def m (X : Four) (j : ℕ) := mass j (oct0 X)
def p (X : Four) (j : ℕ) := mass j (main X)
def q (X : Four) (j : ℕ) := mass j (rem X)

lemma positive (j : ℕ) (x : Space) : 0 ≤ mass j x := by
  apply Finset.sum_nonneg
  intro s _
  split <;> first | exact mul_self_nonneg _ | exact le_rfl

lemma weight (X : Four) : wedgeSq X = m X 1 + m X 2 + m X 3 := by
  rw [← oct_norm]
  simp only [en,br,m,mass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := degree_le s
  by_cases a : degree s = 0
  · rw [expansion,rem_low X s (by omega)]; simp [a]
  interval_cases degree s <;> simp_all

lemma incident_mass (X : Four) (i : Axis) :
    en (portion X i) = ∑ s, if i ∈ s then oct0 X s*oct0 X s else 0 := by
  simp only [portion,← oct0_down,en,br,put_take_at]
  refine Finset.sum_congr rfl fun s _ => ?_
  split <;> simp

lemma count (X : Four) : L X = 7*m X 1 + 6*m X 2 + 5*m X 3 := by
  have he : (∑ i, en (portion X i)) = 8*wedgeSq X := portion_mass X
  rw [sum_axes,weight] at he
  have ht : en (portion X 7)+en (portion X 8)+en (portion X 9) =
      m X 1 + 2*m X 2 + 3*m X 3 := by
    simp only [incident_mass,m,mass,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;>
      by_cases j : (9:Axis) ∈ s <;> norm_num [degree,bits,wt,h,i,j] <;> ring
  unfold L
  linarith only [he,ht]

lemma first_eq (X : Four) : m X 1 = p X 1 := by
  unfold m p mass
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · next h => rw [expansion,rem_low X s (by omega)]; simp [h]
  · rfl

lemma young (X : Four) {j : ℕ} (hj : 0 < j) (v : ℝ) (hv : 0 < v) :
    m X j ≤ (1+v)*p X j+(1+1/v)*q X j := by
  simp only [m,p,q,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  split
  · next h =>
      rw [expansion,if_neg (by omega : degree s ≠ 0)]
      generalize main X s = x
      generalize rem X s = y
      apply le_of_mul_le_mul_left _ hv
      field_simp
      nlinarith only [sq_nonneg (v*x-y)]
  · simp

lemma scaled_rest (X : Four) (v : ℝ) :
    wedgeSq (rest X v) = q X 2 + v^2*q X 3 := by
  rw [← oct_norm]
  simp only [en,br,q,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rem_scale]
  have h := degree_le s
  by_cases e : degree s ≤ 1
  · rw [rem_low _ _ e]; simp [show degree s ≠ 2 by omega,show degree s ≠ 3 by omega]
  rcases (by omega : degree s = 2 ∨ degree s = 3) with z|z <;> norm_num [z]
  ring

lemma rest_bound (X : Four) {v : ℝ} (hv : 0 ≤ v) :
    5*(q X 2 + v*q X 3) ≤ 9*(b X + v*c X)^2 := by
  let k := rest X (Real.sqrt v)
  have he := Eleventh.rest _ _ _ (defect_cap k) (wedge_three_quarters k)
  unfold k at he
  rw [scaled_rest,rest_mass,Real.sq_sqrt hv] at he
  exact he

lemma bounds (X : Four) : 0 ≤ a X ∧ 0 ≤ b X ∧ 0 ≤ c X ∧ 0 ≤ d X := by
  unfold a b c d atom
  exact ⟨nn _,add_nonneg (add_nonneg (nn _) (nn _)) (nn _),
    add_nonneg (add_nonneg (nn _) (nn _)) (nn _),nn _⟩

end MAAT.Fock.Tail
