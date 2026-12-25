import TiltTensor

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

def ray (x : Input) (i j : Orb) := centered x (rot x i j)
def reserve (x : Input) (k : ℝ) := 2*gap10 x k - bill x k
def mixSq (x : Input) (k : ℝ) (w : Input) :=
  ∑ i, ∑ j, Kform x k (ray x i j) w ^ 2

theorem ray_mem (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (i j : Orb) : emb (ray x i j) ∈ tangent x := by
  obtain ⟨a,b⟩ := center_tan x n p dg (rot x i j)
  rw [rot_zero,mul_zero] at b
  exact (mem_tan x _).mpr ⟨a,b⟩

theorem account (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) :
    reserve x k = ∑ i, ∑ j, Kform x k (ray x i j) (ray x i j) := by
  have e (i j : Orb) : tiltA x k j i = tiltA x k i j := by
    rw [←ext_axis x n p dg k s,←ext_axis x n p dg k s,ext_symm]
  have z : (∑ i, ∑ j,TiltCore.pairQ (h x) (tiltA x k) i j) = 2*gap10 x k := by
    unfold gap10 test10 TiltCore.pairQ
    simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum,←sum_mul]
    ring
  rw [reserve,←z,bill,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [←rot_test x _ i j (e i j)]
  exact (corrected10 x n p dg k s (rot x i j)).symm

theorem tangent_cs (x : Input) (k : ℝ) (z : TangentSign x k) (v w : Input)
    (a : emb v ∈ tangent x) (b : emb w ∈ tangent x) :
    (Kform x k v w)^2 ≤ Kform x k v v * Kform x k w w := by
  apply discriminant _ _ _ (by rw [k_diag]; exact neg_nonneg.mpr (z w b))
  intro t
  have q : emb (v+t • w) ∈ tangent x := by
    rw [map_add,map_smul]
    exact Submodule.add_mem _ a (Submodule.smul_mem _ t b)
  have f := neg_nonneg.mpr (z _ q)
  rw [←k_diag] at f
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,k_symm x k w v] at f
  linarith only [f]

theorem trace_mix (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (z : TangentSign x k)
    (w : Input) (b : emb w ∈ tangent x) :
    mixSq x k w ≤ reserve x k * Kform x k w w := by
  rw [account x n p dg k s,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ => tangent_cs _ _ z _ _ (ray_mem x n p dg i j) b

theorem trace_price (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 67/10) (z : LevelSign x k)
    (w : Input) (b : emb w ∈ tangent x) (d : Params) :
    mixSq x k w ≤ reserve x k * (cost x k * N (w - vel x d)) := by
  have t := on_tangent x k z
  have a : 0 ≤ reserve x k := by
    rw [account x n p dg k s]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
      rw [k_diag]
      exact neg_nonneg.mpr (t _ (ray_mem x n p dg i j))
  refine (trace_mix _ n p dg k s t w b).trans (mul_le_mul_of_nonneg_left ?_ a)
  rw [k_diag]
  exact upper_without_max x k n p lt s w ((mem_tan x w).mp b).1 d

end PairProbe
#check PairProbe.ray_mem
#print axioms PairProbe.ray_mem
#check PairProbe.account
#print axioms PairProbe.account
#check PairProbe.tangent_cs
#print axioms PairProbe.tangent_cs
#check PairProbe.trace_mix
#print axioms PairProbe.trace_mix
#check PairProbe.trace_price
#print axioms PairProbe.trace_price
