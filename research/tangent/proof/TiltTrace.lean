import TiltFull

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Fock16 Connect Ten Finset FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

def rot (x : Input) (i j l : Orb) := (if i=l then h x j else 0) - (if j=l then h x i else 0)
def bill (x : Input) (k : ℝ) :=
  ∑ i, ∑ j, (9-k)*lost x (centered x (rot x i j)) 0
def gap10 (x : Input) (k : ℝ) :=
  (∑ i, h x i^2)*(∑ i, tiltA x k i i) - test10 (tiltA x k) (h x)

theorem rot_zero (x : Input) (i j : Orb) :
    ∑ l, rot x i j l * h x l = 0 := by
  simp [rot,sub_mul,ite_mul,sum_sub_distrib,mul_comm]

theorem rot_test (x : Input) (A : Orb → Orb → ℝ) (i j : Orb) (e : A j i = A i j) :
    test10 A (rot x i j) = TiltCore.pairQ (h x) A i j := by
  simp [test10,rot,sub_mul,mul_sub,ite_mul,mul_ite,sum_sub_distrib,TiltCore.pairQ,e]
  ring

theorem charge (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (m : Ten.Maximal x)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 9) :
    0 ≤ bill x k ∧ bill x k ≤ 2*gap10 x k := by
  have b (i j : Orb) := full10 x n p m dg k s lt _ (rot_zero x i j)
  have e (i j : Orb) : tiltA x k j i = tiltA x k i j := by
    rw [←ext_axis x n p dg k s,←ext_axis x n p dg k s,ext_symm]
  have z : (∑ i, ∑ j,TiltCore.pairQ (h x) (tiltA x k) i j) = 2*gap10 x k := by
    unfold gap10 test10 TiltCore.pairQ
    simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum,←sum_mul]
    ring
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => (b i j).1,?_⟩
  rw [←z]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [←rot_test x _ i j (e i j)]
  exact (b i j).2

theorem h_positive (x : Input) (n : N x = 1) (dg : Diag x) (v : 0 < Var x) :
    0 < ∑ i, h x i^2 := by
  by_contra! a
  have z := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun i => h x i^2)
    (fun i _ => sq_nonneg _)).mp (le_antisymm a (sum_nonneg fun _ _ => sq_nonneg _))
  have b (i : Orb) : h x i = 0 := sq_eq_zero_iff.mp (z i (mem_univ _))
  rw [←weighted_h x n dg] at v
  simp [b] at v

theorem sharp_trace (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (m : Ten.Maximal x)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 9) :
    0 ≤ bill x k / 2 ∧ bill x k / 2 ≤
      (∑ i,h x i^2)*(36*(56/27)*W x - 4*(9-k)*(2*Var x + ∑ i, ∑ j, cov x i j^2))
       - test10 (tiltA x k) (h x) := by
  obtain ⟨a,b⟩ := charge x n p m dg k s lt
  unfold gap10 at b
  rw [tilt_trace x dg k (of_slope x n p dg k s),weighted_h x n dg] at b
  exact ⟨by linarith only [a],by linarith only [b]⟩

end PairProbe
#check PairProbe.rot_zero
#print axioms PairProbe.rot_zero
#check PairProbe.rot_test
#print axioms PairProbe.rot_test
#check PairProbe.charge
#print axioms PairProbe.charge
#check PairProbe.h_positive
#print axioms PairProbe.h_positive
#check PairProbe.sharp_trace
#print axioms PairProbe.sharp_trace
