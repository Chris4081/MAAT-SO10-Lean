import Ten.PairWeighted
import Ten.Eliminate
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

open DeletionFock16 (phase pair phase_norm pair_formula)
def gradient6 (x : Input) := CPair.make (CPair.polar (load x)) (load x)
def alpha (x : Input) (m : ℝ) (A : Finset Orb) :=
  W x - m*(occSum x A-56/27)
def residualSq (x : Input) (m : ℝ) :=
  ∑ A : Finset Orb, ‖phase Aᶜ * gradient6 x Aᶜ - (alpha x m A : ℂ)*conj (load x A)‖^2

theorem residual_nonneg (x : Input) (m : ℝ) : 0 ≤ residualSq x m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_residual (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) : residualSq x (mu k) = 0 := by
  refine Finset.sum_eq_zero fun A _ => ?_
  unfold alpha gradient6
  rw [elCoordinate x n p dg k s A,show mu k = 1-k/9 by unfold mu;ring,sub_self,norm_zero]
  norm_num

theorem crossNorm (c d : ℂ) (a : ℝ) :
    ‖c-(a:ℂ)*conj d‖^2 = ‖c‖^2 + a^2*‖d‖^2 - 2*a*(c*d).re := by
  rw [norm_sub_sq (𝕜:=ℂ),norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_conj,RCLike.inner_apply]
  simp
  ring

theorem residual_split (x : Input) (n : N x = 1) (dg : Diag x) (m : ℝ) :
    residualSq x m = ‖gradient6 x‖^2 + W x^2 + m^2*Var x -
      2*(W x+m*(56/27))*(pair (gradient6 x) (load x)).re +
      2*m*(pair (gradient6 x) (load (weighted x))).re := by
  let e : Finset Orb ≃ Finset Orb := ⟨fun A => Aᶜ,fun A => Aᶜ,compl_compl,compl_compl⟩
  have swap (y : Space) : (pair (gradient6 x) y).re =
      ∑ A, (phase Aᶜ * gradient6 x Aᶜ * y A).re := by
    rw [pair_formula,←Equiv.sum_comp e,Complex.re_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    change (phase Aᶜ * gradient6 x Aᶜ * y Aᶜᶜ).re = _
    rw [compl_compl]
  have sum : ‖gradient6 x‖^2 = ∑ A, ‖gradient6 x Aᶜ‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Equiv.sum_comp e (fun A => ‖gradient6 x A‖^2)).symm
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have mass : (∑ A, (alpha x m A)^2*‖load x A‖^2) = W x^2 + m^2*Var x := by
    calc
      _ = W x^2*(∑ A, ‖load x A‖^2) + m^2*Var x - 2*W x*m*
         ((∑ A,occSum x A*‖load x A‖^2)-56/27*(∑ A,‖load x A‖^2)) := by
        simp only [Var,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        unfold alpha
        ring
      _ = _ := by rw [mean,total];ring
  rw [sum,swap,swap,add_assoc _ (W x^2),←mass]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have val : (phase Aᶜ * gradient6 x Aᶜ * load (weighted x) A).re =
      occSum x A * (phase Aᶜ * gradient6 x Aᶜ * load x A).re := by
    rw [weightedCoord,mul_left_comm,Complex.re_ofReal_mul]
  rw [crossNorm,norm_mul,phase_norm,one_mul,val]
  unfold alpha
  ring

end Ten
#check Ten.residual_nonneg
#print axioms Ten.residual_nonneg
#check Ten.zero_residual
#print axioms Ten.zero_residual
#check Ten.crossNorm
#print axioms Ten.crossNorm
#check Ten.residual_split
#print axioms Ten.residual_split
