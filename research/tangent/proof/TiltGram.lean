import TiltJet
import TiltMoments

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

def Zoff (x : Input) (i j : Orb) : Input →ₗ[ℝ] ℂ :=
  if j = i then 0 else dLin x i j

def dotOff (x u v : Input) := ∑ i, ∑ j, ⟪Zoff x i j u,Zoff x i j v⟫_ℝ

def extended (x : Input) (k : ℝ) : Input →ₗ[ℝ] Input →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => Kform x k u v + (9-k)*dotOff x u v)
    (by intros;simp only [map_add,ContinuousLinearMap.add_apply,dotOff,inner_add_left,
      sum_add_distrib];ring)
    (by intros;simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,dotOff,
      real_inner_smul_left,←mul_sum];ring)
    (by intros;simp only [map_add,dotOff,inner_add_right,sum_add_distrib];ring)
    (by intros;simp only [map_smul,smul_eq_mul,dotOff,real_inner_smul_right,←mul_sum];ring)

theorem ext_symm (x : Input) (k : ℝ) (u v : Input) :
    extended x k u v = extended x k v u := by
  change Kform x k u v + (9-k)*dotOff x u v = Kform x k v u + (9-k)*dotOff x v u
  rw [k_symm]
  unfold dotOff
  simp_rw [real_inner_comm (Zoff x _ _ u) (Zoff x _ _ v)]

theorem ext_diag (x : Input) (k : ℝ) (u : Input) :
    extended x k u u = Kform x k u u + (9-k)*lost x u 0 := by
  change Kform x k u u + (9-k)*dotOff x u u = _
  congr 2
  unfold dotOff lost
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : j=i
  · simp [Zoff,e]
  simp [Zoff,e,dLin,real_inner_self_eq_norm_sq]

theorem ext_axis (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (i j : Orb) :
    extended x k (axisDir x i) (axisDir x j) = tiltA x k i j := by
  have g (a b : ℝ) :
      extended x k (twoDirection x i j a b) (twoDirection x i j a b) =
        -4*pairCurvature x k i j a b := by
    rw [ext_diag]; exact pair_exact x n p dg k s i j a b
  have h1 := g 1 1
  have h2 := g 1 (-1)
  have ex (a b : ℝ) : (∑ l,(a*joint x i l+b*joint x j l)^2) =
      a^2*(∑ l,joint x i l^2)+2*a*b*(∑ l,joint x i l*joint x j l)+b^2*(∑ l,joint x j l^2) := by
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [twoDirection,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,pairCurvature,ex] at h1 h2
  rw [rawA x dg k (of_slope x n p dg k s)]
  linarith only [h1,h2,ext_symm x k (axisDir x i) (axisDir x j)]

end PairProbe
#check PairProbe.ext_symm
#print axioms PairProbe.ext_symm
#check PairProbe.ext_diag
#print axioms PairProbe.ext_diag
#check PairProbe.ext_axis
#print axioms PairProbe.ext_axis
