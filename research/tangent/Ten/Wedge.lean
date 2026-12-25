import Ten.Basic

/- A real dilation of one orbital multiplies exactly those exterior-square
   coefficients for which the complementary pair omits that orbital.
   This holds for arbitrary complex phases, including a zero coefficient. -/
noncomputable section
namespace Ten
open FieldHessian Paper16 Purity16 Fock16 DeletionFock16
set_option maxHeartbeats 6200000

theorem wedgeWeight (x : Input) : W x = CPair.wt (CPair.coeff (load x)) := by
  rw [CPair.weight,split_total]
  rfl

theorem axisDilation (x : Input) (i : Orb) (r : ℝ) :
    load (line x (axisDir x i) r) = CPair.dil (load x) i (1+r) := by
  ext s : 1
  rw [axisLoad]
  by_cases a : i ∈ s <;> simp [CPair.dil,a,Complex.real_smul,add_mul]

theorem axisWedgeExact (x : Input) (i : Orb) (r : ℝ) :
    W (line x (axisDir x i) r) = W x + (2*r+r^2)*w x i := by
  rw [wedgeWeight,axisDilation,wedgeWeight]
  unfold w CPair.inc CPair.wt
  rw [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases a : j = i ∨ k = i <;> simp [CPair.dil_coeff,CPair.test,a,mul_pow,-Complex.ofReal_add]
  ring

theorem axisWedge (x : Input) (i : Orb) :
    HasDerivAt (fun r => W (line x (axisDir x i) r)) (2*w x i) 0 := by
  simp only [axisWedgeExact]
  have d := hasDerivAt_id' (0 : ℝ)
  convert ((((d.const_mul 2).add (d.pow 2)).mul_const (w x i)).const_add (W x)) using 1
  norm_num

end Ten
#check Ten.wedgeWeight
#print axioms Ten.wedgeWeight
#check Ten.axisDilation
#print axioms Ten.axisDilation
#check Ten.axisWedgeExact
#print axioms Ten.axisWedgeExact
#check Ten.axisWedge
#print axioms Ten.axisWedge
