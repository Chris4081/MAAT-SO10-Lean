import ProbeJoint

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open PairLift (blade lift)
open PairBox (PairAmp)
def standard : Fin 1 → Order10 := fun _ => Equiv.refl _

theorem wedge_chart (a : PairAmp) : W (lift a) = PairBox.W a := by
  let x := lift a
  have sp (i j : Orb) : missing x i j = (if i < j then missing x j i else 0) +
      (if j < i then missing x i j else 0) := by
    rcases lt_trichotomy i j with u|u|u
    · simp [u,not_lt.mpr u.le,missing_sym x i j]
    · subst j
      simp [missing_diag]
    · simp [u,not_lt.mpr u.le]
  have split : (∑ i, ∑ j, missing x i j) = 2*(∑ i, ∑ j with i < j, missing x j i) := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [sp]
    simp only [sum_add_distrib, sum_filter, two_mul]
    rw [sum_comm (f:=fun i j => if j < i then missing x i j else 0)]
  rw [missing_total] at split
  have eq : W x = ∑ i, ∑ j with i < j, missing x j i := by linarith
  rw [show W (lift a) = W x from rfl,eq,←PairLift.exterior]
  simp only [x,missing,CPair.coeff,PairLift.loaded]

theorem zero_frame (a : PairAmp) : oneMass (lift a) = 0 ∧ LeastFrame (lift a) := by
  have z : oneMass (lift a) = 0 := by
    apply (one_zero _).mpr
    rintro ⟨A,B,m,n,h⟩
    rw [PairLift.loaded] at m n
    have find (s : Tile) (ne : PairLift.state a s ≠ 0) : ∃ i, blade i = s := by
      by_contra! e
      exact ne (PairLift.outside _ _ e)
    obtain ⟨i,u⟩ := find _ m
    obtain ⟨j,v⟩ := find _ n
    rw [←u,←v] at h
    exact (show ∀ i j, (blade i ∩ blade j).card ≠ 1 by decide +kernel) i j h
  refine ⟨z,fun V _ => ?_⟩
  rw [z]
  exact sum_nonneg fun i _ => one_nonneg _ i

theorem lift_line (a b : PairAmp) (t : ℝ) :
    line (lift a) (lift b) t = lift (fun i => a i + t*b i) := by
  funext i
  change PairLift.state a (numbering i).val + (t : ℂ) * PairLift.state b (numbering i).val =
    PairLift.state (fun j => a j + t*b j) (numbering i).val
  by_cases e : ∃ j, blade j = (numbering i).val
  · obtain ⟨j,h⟩ := e
    rw [←h,PairLift.at_blade,PairLift.at_blade,PairLift.at_blade]
    push_cast
    rfl
  push Not at e
  simp [PairLift.outside _ _ e]

theorem in_standard (a : PairAmp) : InTest (rawCol standard) (lift a) := by
  have sum : lift a = ∑ j, a j • rawCol standard (0,j,false) := by
    funext i
    change (∑ j, if blade j = (numbering i).val then (a j : ℂ) else 0) = _
    rw [sum_apply]
    apply sum_congr rfl
    intro j _
    have c : (cell (standard 0) j).val = blade j := by simp [cell,standard]
    have eq : i = numbering.symm (cell (standard 0) j) ↔ blade j = (numbering i).val := by
      rw [←Equiv.apply_eq_iff_eq numbering,Equiv.apply_symm_apply,Subtype.ext_iff,c,eq_comm]
    simp [rawCol,bladeAxis,Pi.single_apply,eq,Complex.real_smul]
  rw [sum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0,j,false),rfl⟩)

theorem ns_chart (a : PairAmp) :
    N (lift a) = ∑ i, a i^2 ∧ S (lift a) = 2*∑ i, PairBox.degree a i ^ 2 := by
  rw [S_purity]
  exact ⟨PairLift.norm_sq a,PairLift.totalSq a⟩

end PairProbe
#check PairProbe.wedge_chart
#print axioms PairProbe.wedge_chart
#check PairProbe.zero_frame
#print axioms PairProbe.zero_frame
#check PairProbe.lift_line
#print axioms PairProbe.lift_line
#check PairProbe.in_standard
#print axioms PairProbe.in_standard
#check PairProbe.ns_chart
#print axioms PairProbe.ns_chart
