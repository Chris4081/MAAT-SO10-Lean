import Ten.Window
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

def loadH (x : Input) (A : Finset Orb) := ∑ i ∈ A, h x i
def loadR (x : Input) (A : Finset Orb) := ∑ i ∈ A, (W x - w x i)

theorem load_eq (x : Input) (A : Finset Orb) (a : A.card = 4) (k : ℝ)
    (e : Eqns x k) :
    mu k * loadH x A = (occSum x A - 2)*W x + loadR x A/2 := by
  have f (i : Orb) : mu k * h x i = t x i * W x - W x/2 + (W x - w x i)/2 := by
    unfold mu
    linear_combination e i/9
  have z := Finset.sum_congr (s₁:=A) rfl fun i _ => f i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,Finset.sum_const,a,nsmul_eq_mul,← Finset.sum_div] at z
  unfold loadH loadR occSum
  unfold t at z
  norm_num only [Nat.cast_ofNat] at z
  linarith only [z]

theorem row_upper (x : Input) (n : N x = 1) (i : Orb) :
    W x - w x i ≤ (1-t x i)^2 := by
  rw [← missing_row]
  have d := missing_control (load x) i
  rw [load_norm,show ∑ j, ‖x j‖^2 = 1 from n] at d
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => missing_sym x i j)) d

theorem load_bound (x : Input) (n : N x = 1) (dg : Diag x)
    (A : Finset Orb) (a : A.card = 4) :
    loadR x A ≤ 4/9 + (14/9)*(8/3-occSum x A) := by
  have low : 0 ≤ ∑ i ∈ Aᶜ, (t x i - 2/9)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have top := Finset.sum_le_sum (s:=A) fun i _ => row_upper x n i
  have p (i : Orb) : (1-t x i)^2 = 1 - 2*t x i + t x i^2 := by ring
  have r (i : Orb) : (t x i-2/9)^2 = t x i^2 - 4/9*t x i + 4/81 := by ring
  have c : Aᶜ.card = 6 := by rw [Finset.card_compl,a]; rfl
  simp only [p,r,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,c,a,nsmul_eq_mul,Nat.cast_ofNat] at low top
  have z := Finset.sum_add_sum_compl A (t x)
  rw [massTrace x n] at z
  have y := Finset.sum_add_sum_compl A fun i => t x i^2
  unfold Diag at dg
  rw [dg] at y
  change (∑ i ∈ A, (W x - w x i)) ≤ 4/9 + (14/9)*(8/3 - ∑ i ∈ A, t x i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,a,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [top,low,z,y]

def chargeTest (x : Input) (A : Finset Orb) : Prop :=
  5/3*(occSum x A-56/27) - (8/3-occSum x A)/5 ≤ loadH x A

theorem weight_lower (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (q : 89 < 972*P₂ x) (k : ℝ) (s : Slope x k)
    (j : Fin 210) (hc : chargeTest x (numbering j).val) :
    5/9 < bladeWeight x k j ∧
    W x - loadR x (numbering j).val/2 ≤ 5/3*bladeWeight x k j := by
  let A := (numbering j).val
  have a : A.card = 4 := (numbering j).property
  have m := abs_lt.mp (abs_k x n p dg k s q.le)
  have f : 0 < mu k := by unfold mu; linarith only [m.2]
  have z : mu k ≤ 7/4 := by unfold mu; linarith only [m.1]
  have g : 0 ≤ 8/3-occSum x A := sub_nonneg.mpr (four_window x n dg A a).2
  have b : 31/27 < W x := by unfold W; linarith only [q, Attack91.score x n p]
  have H : 5/3*(occSum x A-56/27) - (8/3-occSum x A)/5 ≤ loadH x A := hc
  have e := load_eq x A a k (of_slope x n p dg k s)
  have r := mul_le_mul_of_nonneg_left H f.le
  have u := mul_le_mul_of_nonneg_right z g
  have d := mul_le_mul_of_nonneg_right b.le g
  have val : bladeWeight x k j = W x - mu k * (occSum x A - 56/27) := by
    unfold bladeWeight mu A; ring
  constructor
  · rw [val]
    linarith only [r,e,u,d,b,g,load_bound x n dg A a]
  · rw [val]
    change W x - loadR x A/2 ≤ _
    linarith only [r,e,u,d,g]

end Ten
#check Ten.load_eq
#print axioms Ten.load_eq
#check Ten.row_upper
#print axioms Ten.row_upper
#check Ten.load_bound
#print axioms Ten.load_bound
#check Ten.weight_lower
#print axioms Ten.weight_lower
