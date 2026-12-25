import SupportRest

noncomputable section
namespace Rest
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open DeletionFock16 (pair pair_put pair_neg10)

def polarTerm (a b c : ℂ) := ‖b‖^2 + 2*(conj a*c).re

theorem polar_eq (a b c : ℂ) :
    (‖a+b+c‖^2+‖a-b+c‖^2)/2 - ‖a‖^2 - ‖c‖^2 = polarTerm a b c := by
  simp only [polarTerm,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem on_line (x v : Input) (r : ℝ) :
    load (line x v r) = load x + (r:ℂ) • load v := by
  ext A : 1
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases ha : A.card = 4
  · rw [load_at _ ⟨A,ha⟩,load_at x ⟨A,ha⟩,load_at v ⟨A,ha⟩];rfl
  simp [load_grade _ A ha]

def crossW (x v : Input) (i j : Orb) := pair (put j (load v)) (put i (load x))
def wedgeQ (x v : Input) :=
  (∑ i, ∑ j, polarTerm (CPair.coeff (load x) i j) (2*crossW x v i j)
    (CPair.coeff (load v) i j)) / 2

def rho (x y : Input) (i j : Orb) := ⟪take j (load x),take i (load y)⟫_ℂ
def densityQ (x v : Input) :=
  ∑ i, ∑ j, polarTerm (rho x x i j) (rho x v i j + rho v x i j) (rho v v i j)

theorem wedge_exact (x v : Input) : quadratic W x v = wedgeQ x v := by
  have one (i j : Orb) (r : ℝ) :
      CPair.coeff (load (line x v r)) i j = CPair.coeff (load x) i j +
      (r:ℂ)*(2*crossW x v i j) + (r:ℂ)^2*CPair.coeff (load v) i j := by
    have swap : pair (put j (load x)) (put i (load v)) =
        pair (put j (load v)) (put i (load x)) := by
      rw [pair_neg10,← pair_put j,pc j i,map_neg,LinearMap.neg_apply,neg_neg,pair_put]
    rw [on_line]
    simp only [CPair.coeff,crossW,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,swap]
    ring
  unfold quadratic wedgeQ
  simp only [wedgeWeight,CPair.wt,one,Complex.ofReal_one,Complex.ofReal_neg,one_mul,
    one_pow,neg_one_mul,neg_sq,←sub_eq_add_neg,←polar_eq,Finset.sum_sub_distrib,
    ←Finset.sum_div,Finset.sum_add_distrib]
  ring

theorem density_exact (x v : Input) : quadratic S x v = densityQ x v := by
  have one (i j : Orb) (r : ℝ) :
      ⟪take j (load (line x v r)),take i (load (line x v r))⟫_ℂ = rho x x i j +
      (r:ℂ)*(rho x v i j + rho v x i j) + (r:ℂ)^2*rho v v i j := by
    rw [on_line]
    simp only [rho,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal]
    ring
  unfold quadratic densityQ
  simp only [exchange_trace,one,Complex.ofReal_one,Complex.ofReal_neg,one_mul,
    one_pow,neg_one_mul,neg_sq,←sub_eq_add_neg,←polar_eq,Finset.sum_sub_distrib,
    ←Finset.sum_div,Finset.sum_add_distrib,rho]

end Rest
#check Rest.polar_eq
#print axioms Rest.polar_eq
#check Rest.on_line
#print axioms Rest.on_line
#check Rest.wedge_exact
#print axioms Rest.wedge_exact
#check Rest.density_exact
#print axioms Rest.density_exact
