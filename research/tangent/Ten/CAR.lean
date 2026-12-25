import Ten.Pairs
import Global.Compress
import Affine.Shape

/- The complementary form paired bilinearly with X is the conjugate of
   coeff X. Its creation and annihilation use mutually adjoint phases. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open NaturalOrbitals (slot)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6300000

theorem diagGamma (x : Input) (eq : ∑ i, t x i ^ 2 = S x) :
    ∀ i j : Orb, i ≠ j → gamma (tensor (load x)) 1 (fun _ => i) (fun _ => j) = 0 := by
  let g (i j : Orb) := ‖T x (slot i) (slot j)‖^2
  have sum : (∑ i, ∑ j, g i j) = S x := by
    rw [s_trace]
    unfold g
    rw [← slot.sum_comp (fun i => ∑ j, ‖T x i j‖^2)]
    exact Finset.sum_congr rfl fun i _ => slot.sum_comp (fun j => ‖T x (slot i) j‖^2)
  have diag (i : Orb) : g i i = t x i ^ 2 := by
    change ‖4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => i)‖^2 = _
    rw [CPair.contraction_entry (load x) (load_grade _) i i,inner_self_eq_norm_sq_to_K]
    change ‖(‖take i (load x)‖:ℂ)^2‖^2 = (‖take i (load x)‖^2)^2
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have nonneg (i : Orb) (_ : i ∈ Finset.univ) : 0 ≤ (∑ j, g i j) - t x i ^ 2 := by
    rw [← diag]
    exact sub_nonneg.mpr (Finset.single_le_sum (f:=g i) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  have gap : ∑ i, ((∑ j, g i j) - t x i ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib,sum,eq,sub_self]
  intro i j ne
  have r := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp gap i (Finset.mem_univ _)
  rw [← diag i,← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_sub_cancel_left] at r
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have b : g i j = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp r j hj
  have a : T x (slot i) (slot j) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp b)
  change 4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => j) = 0 at a
  exact (mul_eq_zero.mp a).resolve_left (by norm_num)

theorem polarPair (x : Input) :
    DeletionFock16.pair (CPair.make (CPair.polar (load x)) (load x)) (load x) = (W x : ℂ) := by
  rw [CPair.polar_pair,w_weight]

theorem polarDown (x : Input) (eq : ∑ i, t x i ^ 2 = S x) :
    (∑ i, ‖CPair.dn (CPair.polar (load x)) i (load x)‖^2) =
      ∑ i, t x i * (W x - w x i) := by
  have row (i : Orb) : ‖CPair.dn (CPair.polar (load x)) i (load x)‖^2 =
      ∑ j, missing x i j * t x j := by
    rw [CPair.dn,CPair.lower_diag _ (load_grade x) (diagGamma x eq)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖conj (CPair.coeff (load x) i j)‖^2 * t x j = _
    rw [Complex.norm_conj,missing]
  simp_rw [row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← missing_row,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [missing_sym x j i,mul_comm]

/-- Homogeneous CAR identity. No spectral cut, normalization or condition
    on the one-particle purity is needed beyond diagonal coordinates. -/
theorem carGeneral (x : Input) (eq : ∑ i, t x i ^ 2 = S x) :
    ‖CPair.make (CPair.polar (load x)) (load x)‖^2 =
      W x * N x - (∑ i, t x i*(W x - w x i)) +
        ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 := by
  have c := CPair.commute_energy (CPair.polar_alt (load x)) (load x)
  have a : CPair.wt (CPair.polar (load x)) = W x := by
    rw [w_weight]
    simp only [CPair.wt,CPair.polar,Complex.norm_conj]
  rw [polarDown x eq,a,load_norm] at c
  unfold N
  linarith only [c]

theorem carIdentity (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x) :
    ‖CPair.make (CPair.polar (load x)) (load x)‖^2 =
      W x - (∑ i, t x i*(W x - w x i)) +
        ‖CPair.kill (CPair.polar (load x)) (load x)‖^2 := by
  have eq : ∑ i, t x i ^ 2 = S x := by rw [S_purity,p,dg];norm_num
  rw [carGeneral x eq,n,mul_one]

end Ten
#check Ten.diagGamma
#print axioms Ten.diagGamma
#check Ten.polarPair
#print axioms Ten.polarPair
#check Ten.polarDown
#print axioms Ten.polarDown
#check Ten.carGeneral
#print axioms Ten.carGeneral
#check Ten.carIdentity
#print axioms Ten.carIdentity
