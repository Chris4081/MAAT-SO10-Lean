import Attack90.Broad
import Attack90.Rows
import New90.Rows

/-! The two least occupations and the *larger* of their two creation
costs in the normalized projection. Both estimates hold for one witness. -/
noncomputable section
namespace Attack90
open Fock16 Holes16 FourCut Purity16 Finset DeletionFock16 BFProj Fields16
open scoped InnerProductSpace ComplexConjugate
open CPair (occ remW)
set_option maxHeartbeats 6500000

def tail (x : Space) := occ x 8 + occ x 9

theorem two_rows (x : Space) (v : Ext) (hv : ‖v‖=1) (gv : grade 4 v)
    (pr : ∀ Y, ‖⟪TopMap16.top x,TopMap16.L Y⟫_ℂ‖ ≤ M x * ‖⟪v,Y⟫_ℂ‖) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      remW x 8+remW x 9 ≤ Vout x^2+2*z*M x^2 ∧
      ∃ u : Out, ‖u‖=1 ∧ z=1-‖lower u v‖^2 := by
  let c (i : Fin 6) := ‖create (axis i) v‖^2
  have axes (k : Fin 6) : ‖axis k‖=1 := by simp [axis]
  have e (k : Fin 6) : c k = 1-‖lower (axis k) v‖^2 := by
    have d := pyth (axis k) v
    rw [axes,hv,one_pow,mul_one] at d
    exact eq_sub_iff_add_eq.mpr d
  have control (k : Fin 6) : c k*M x^2 ≤ remW x (last k) :=
    row_axis x v pr (c k) k (by linarith only [e k])
  have tr : ∑ i, c i = 2 := by
    have d := trace_basis v gv (EuclideanSpace.basisFun (Fin 6) ℂ)
    simp [hv,c,axis] at d ⊢
    norm_num at d
    exact d
  have sum : (∑ i, remW x (last i)) = Vout x^2+2*M x^2 := by
    simp only [rem_row,high_count_full,v_sq,M,TopMap16.top_norm]
  have eq : remW x (last 0)+(remW x (last 1)+
      (remW x (last 2)+(remW x (last 3)+(remW x 8+remW x 9)))) =
      Vout x^2+2*M x^2 := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at sum
    exact sum
  have d : c 0+(c 1+(c 2+(c 3+(c 4+c 5))))=2 := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at tr
    exact tr
  have witness : ∃ k, c 4+c 5 ≤ 2*c k := by
    rcases le_total (c 4) (c 5) with h|h
    · exact ⟨5, by linarith⟩
    exact ⟨4, by linarith⟩
  obtain ⟨k,le⟩ := witness
  refine ⟨c k,sq_nonneg _,by rw [e];exact sub_le_self _ (sq_nonneg _),?_,axis k,axes k,e k⟩
  linarith only [eq,control 0,control 1,control 2,control 3,congrArg (fun r => r*M x^2) d,
    mul_le_mul_of_nonneg_right le (sq_nonneg (M x))]

theorem coupled_tail (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
    Geom16.K x ≤ (Real.sqrt z+Real.sqrt (4-3*z))/2 * mass first x 2 ∧
    2*CPair.wt (CPair.coeff x) ≤ Vout x^2+2*z*M x^2+6*tail x-3*tail x^2 ∧
    ∀ δ : ℝ, 0 ≤ δ →
      12*((tail x+2*δ)*M x^2-δ*(Vout x^2+2*z*M x^2)) ≤
        (6-occupation x+6*δ)^2*tail x := by
  obtain ⟨v,hv,gv,pr⟩ := normal (TopMap16.top x)
  obtain ⟨z,zl,zr,bd,u,hu,hz⟩ := two_rows x v hv gv pr
  refine ⟨z,zl,zr,Broad.projection x hx v hv gv pr u hu z hz zl zr,?_,?_⟩
  · have a := CPair.incident x hx 8
    have b := CPair.incident x hx 9
    rw [unit] at a b
    unfold tail
    unfold remW at bd
    linarith only [a,b,bd,sq_nonneg (occ x 8-occ x 9)]
  intro δ d
  unfold tail
  linarith only [New90.combined x hx unit δ d,mul_le_mul_of_nonneg_left bd d]
end Attack90
#print axioms Attack90.two_rows
#print axioms Attack90.coupled_tail
