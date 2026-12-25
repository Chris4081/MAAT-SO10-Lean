import PairMix
import PairShift

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open PairBox PairBox.Free
def point (k : Fin 10) : PairAmp := fun j => if k=j then 1 else 0
theorem vertex (i j : Fin 5) (ne : i ≠ j) :
    ∃ k : Fin 10, ∀ x : PairAmp, (∑ l, degree x l*dprob (point k) l) =
      degree x i + degree x j := by
  suffices h : ∀ i j : Fin 5, i < j → ∃ k : Fin 10, ∀ x : PairAmp,
      (∑ l, degree x l*dprob (point k) l) = degree x i + degree x j by
    rcases lt_or_gt_of_ne ne with l|l
    · exact h i j l
    obtain ⟨k,g⟩ := h j i l
    exact ⟨k,fun x => (g x).trans (add_comm _ _)⟩
  intro u v l
  fin_cases u <;> fin_cases v
  all_goals try (norm_num at l;done)
  · refine ⟨0,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨1,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨2,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨3,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨4,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨5,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨6,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨7,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨8,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]
  · refine ⟨9,fun x => ?_⟩;simp +decide [Fin.sum_univ_succ,dprob,point,degree]

def flat : PairAmp := fun _ => 1/10
theorem flat_curve (x : PairAmp) (h : PairBox.Free.N x = 1) (t : ℝ) :
    curve x flat t = 4/5+(1-t)^2*(D x-4/5) := by
  have g (i : Fin 5) : dprob flat i = 2/5 := by
    have s : Real.sqrt (1/10)^2=1/10 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> norm_num [dprob,flat,degree,s]
  have z := degree_sum x h
  simp [curve,g,D,Fin.sum_univ_succ] at z ⊢
  linear_combination 4/5*(1-t)*t*z

theorem reach (x : PairAmp) (h : PairBox.Free.N x = 1)
    (r : ℝ) (rp : 0 ≤ r) (rl : r ≤ 1/8192)
    (lo : 28/27-13*r ≤ D x) (hi : D x ≤ 28/27+13*r) :
    ∃ p : PairAmp, (∀ i, 0 ≤ p i) ∧ (∑ i,p i = 1) ∧
      ∃ t ∈ Set.Icc (0:ℝ) (502*r), curve x p t = 28/27 := by
  have u : 0 ≤ 502*r := by positivity
  have cont (p : PairAmp) : Continuous (curve x p) := by unfold curve;fun_prop
  have zero (p : PairAmp) : curve x p 0 = D x := by simp [curve_formula]
  rcases le_total (D x) (28/27) with a|a
  · obtain ⟨i,j,e,g⟩ := pick_two x h (by linarith only [lo,rl])
    obtain ⟨k,w⟩ := vertex i j e
    have l : 28/27 ≤ curve x (point k) (502*r) := by
      rw [curve_formula,w]
      have ep : 0 ≤ (502*r)^2 * (∑ i,(degree x i-dprob (point k) i)^2) := by positivity
      have m := mul_le_mul_of_nonneg_left (show 1.05 - 28/27 ≤ degree x i + degree x j - D x
        by linarith only [a,g]) u
      linarith only [lo,m,rp,ep]
    refine ⟨point k,fun i => by unfold point;split <;> norm_num,by simp [point],?_⟩
    exact intermediate_value_Icc u (cont _).continuousOn ⟨by rw [zero];exact a,l⟩
  have l : curve x flat (502*r) ≤ 28/27 := by
    rw [flat_curve x h]
    have q : (1-502*r)^2 ≤ 1-502*r := by nlinarith
    have z := mul_le_mul_of_nonneg_right q (show 0 ≤ D x-4/5 by linarith only [a])
    linarith only [z,hi,mul_le_mul_of_nonneg_left a u,rp]
  refine ⟨flat,fun i => by norm_num [flat],by norm_num [flat],?_⟩
  exact intermediate_value_Icc' u (cont _).continuousOn ⟨l,by rw [zero];exact a⟩

end BasisF
#check BasisF.vertex
#print axioms BasisF.vertex
#check BasisF.flat_curve
#print axioms BasisF.flat_curve
#check BasisF.reach
#print axioms BasisF.reach
