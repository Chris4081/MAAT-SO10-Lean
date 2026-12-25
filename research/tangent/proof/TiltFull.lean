import TiltGram

noncomputable section
namespace PairProbe
open Audit FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

abbrev Weight10 := Orb → ℝ
def pushAxis (x : Input) (v : Weight10) := ∑ i, v i • axisDir x i
def centered (x : Input) (v : Weight10) := pushAxis x v - (∑ i, v i*t x i) • x
def test10 (A : Orb → Orb → ℝ) (v : Weight10) :=
  ∑ i, ∑ j, v i * v j * A i j

theorem coord10 (x : Input) (v : Weight10) (l : Ix) :
    centered x v l = (∑ i, v i*((if i ∈ (numbering l).val then 1 else 0)-t x i)) • x l := by
  simp only [centered,pushAxis,Pi.sub_apply,sum_apply,Pi.smul_apply,mul_sub,sum_sub_distrib,
    sub_smul,sum_smul]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases e : i ∈ (numbering l).val <;> simp [axisDir,e]

theorem center_tan (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (v : Weight10) :
    Audit.radial x (centered x v) = 0 ∧
    normalResponse x (centered x v) = 4*∑ i, v i*h x i := by
  have l : level x = 0 := by rw [level,S_purity,n,p];norm_num
  have b := euler level smooth_level radius_level_smul x
  rw [l,mul_zero] at b
  have a : fderiv ℝ N x x = 2 := by
    rw [radial_derivative,Audit.radial,real_line,one_smul,←norm_emb,map_add,norm_add_sq_real,
      real_inner_self_eq_norm_sq,norm_emb,n];norm_num
  have da (i : Orb) : fderiv ℝ N x (axisDir x i) = 2*t x i := by
    rw [← directional_critical _ smooth_n]
    exact (axisVariation x n p dg i).1.deriv
  have db (i : Orb) : fderiv ℝ level x (axisDir x i) = 4*h x i := by
    rw [←directional_critical _ smooth_level]
    exact (axisVariation x n p dg i).2
  rw [←radial_derivative,normalResponse,directional_critical _ smooth_level]
  simp only [centered,pushAxis,map_sub,map_sum,map_smul,smul_eq_mul,da,db,a,b,mul_zero,sub_zero]
  constructor
  · rw [sum_mul,←sum_sub_distrib]
    exact sum_eq_zero fun _ _ => by ring
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem off_radius (x : Input) (p : P₁ x = 7/54) (dg : Diag x) (i j : Orb) :
    Zoff x i j x = 0 := by
  by_cases e : j=i
  · simp [Zoff,e]
  have z : delta x x i j = entry x i j + entry x i j := by
    simp [entry,delta,Z,T,gamma,sum_add_distrib,mul_add]
  rw [Zoff,if_neg e]
  change delta x x i j = _
  rw [z,entry_off x p dg i j e,add_zero]

theorem corrected10 (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (v : Weight10) :
    let u := centered x v
    Kform x k u u = test10 (tiltA x k) v - (9-k)*lost x u 0 := by
  intro u
  have z : extended x k u u = extended x k (pushAxis x v) (pushAxis x v) := by
    have d : dotOff x u u = dotOff x (pushAxis x v) (pushAxis x v) := by
      simp only [dotOff,u,centered,map_sub,map_smul,off_radius x p dg,smul_zero,sub_zero]
    change Kform x k u u + (9-k)*dotOff x u u = Kform x k (pushAxis x v) (pushAxis x v) + (9-k)*dotOff x (pushAxis x v) (pushAxis x v)
    rw [d,k_diag,k_diag]
    unfold u centered
    rw [remove_radius _ _ _ _ s]
  rw [eq_sub_iff_add_eq,←ext_diag x k u,z]
  simp only [pushAxis,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,ext_axis x n p dg k s,test10,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem full10 (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (m : Ten.Maximal x)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 9)
    (v : Weight10) (tang : ∑ i, v i*h x i = 0) :
    0 ≤ (9-k)*lost x (centered x v) 0 ∧
    (9-k)*lost x (centered x v) 0 ≤ test10 (tiltA x k) v := by
  have q := (center_tan x n p dg v).2
  rw [tang,mul_zero] at q
  have z := tangent_second x n p m k s _ q
  rw [← neg_nonneg,← k_diag,show Kform x k (centered x v) (centered x v) = _ from
     corrected10 x n p dg k s v,sub_nonneg] at z
  refine ⟨mul_nonneg (sub_nonneg.mpr lt.le) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_),z⟩
  split <;> positivity

end PairProbe
#check PairProbe.coord10
#print axioms PairProbe.coord10
#check PairProbe.center_tan
#print axioms PairProbe.center_tan
#check PairProbe.off_radius
#print axioms PairProbe.off_radius
#check PairProbe.corrected10
#print axioms PairProbe.corrected10
#check PairProbe.full10
#print axioms PairProbe.full10
