import ProbeJoint

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

open NaturalOrbitals (slot)

def entry (x : Input) (i j : Orb) := T x (slot i) (slot j)
def delta (x u : Input) (i j : Orb) := Z x u (slot i) (slot j)

theorem entry_line (x u : Input) (i j : Orb) (r : ℝ) :
    entry (line x u r) i j = entry x i j + (r:ℂ)*delta x u i j + (r:ℂ)^2*entry u i j := by
  unfold entry delta
  rw [congrFun (T_line x u) r]
  rfl

theorem delta_line (x u v : Input) (i j : Orb) (r : ℝ) :
    delta x (line u v r) i j = delta x u i j + (r:ℂ)*delta x v i j := by
  simp only [delta,Z,Matrix.of_apply,Purity16.amp,tensor_line,map_add,map_mul,
    Complex.conj_ofReal,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def dLin (x : Input) (i j : Orb) : Input →ₗ[ℝ] ℂ where
  toFun u := delta x u i j
  map_add' u v := by simpa [real_line] using delta_line x u v i j 1
  map_smul' r u := by
    have q := delta_line x 0 u i j r
    have z := delta_line x 0 0 i j 1
    rw [real_line,smul_zero,add_zero,Complex.ofReal_one,one_mul] at z
    have e : delta x 0 i j = 0 := by simpa using z.symm
    rw [real_line,zero_add,e,zero_add] at q
    exact q.trans (Complex.real_smul.symm)

theorem entry_norm (x : Input) (i : Orb) : ‖entry x i i‖^2 = (t x i)^2 := by
  change ‖4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => i)‖^2 = _
  rw [CPair.contraction_entry (load x) (load_grade _) i i,exchange_diag]

theorem entry_off (x : Input) (p : P₁ x = 7/54) (dg : Diag x)
    (i j : Orb) (ne : j ≠ i) : entry x i j = 0 := by
  change 4 * gamma (tensor (load x)) 1 (fun _ => i) (fun _ => j) = 0
  rw [diagGamma x (by rw [S_purity,p]; unfold Diag at dg;rw [dg];norm_num) i j ne.symm,mul_zero]

def lost (x u : Input) (r : ℝ) :=
  ∑ i, ∑ j, if j = i then 0 else ‖delta x u i j + (r:ℂ)*entry u i j‖^2

theorem lost_cont (x u v : Input) :
    Continuous (fun r : ℝ => lost x (u+r • v) r) := by
  simp only [lost,←real_line,delta_line,entry_line]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases e : j=i
  · simp [e];exact continuous_const
  simp only [if_neg e]
  fun_prop

theorem off_split (x u : Input) (p : P₁ x = 7/54) (dg : Diag x) (r : ℝ) :
    S (line x u r) = (∑ i, t (line x u r) i ^ 2) + r^2*lost x u r := by
  rw [s_trace,←slot.sum_comp (fun i => ∑ j, ‖T (line x u r) i j‖^2),lost,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←slot.sum_comp (fun j => ‖T (line x u r) (slot i) j‖^2),mul_sum]
  have z : (t (line x u r) i)^2 = ∑ j : Orb, if j = i then (t (line x u r) i)^2 else 0 := by simp
  rw [z,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change ‖entry (line x u r) i j‖^2 = _
  by_cases e : j=i
  · subst j
    simp [entry_norm]
  rw [if_neg e,if_neg e,zero_add,entry_line,entry_off x p dg i j e,zero_add,
    show (r:ℂ)*delta x u i j + (r:ℂ)^2*entry u i j =
      (r:ℂ)*(delta x u i j + (r:ℂ)*entry u i j) by ring,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]

end PairProbe
#check PairProbe.entry_line
#print axioms PairProbe.entry_line
#check PairProbe.delta_line
#print axioms PairProbe.delta_line
#check PairProbe.entry_norm
#print axioms PairProbe.entry_norm
#check PairProbe.entry_off
#print axioms PairProbe.entry_off
#check PairProbe.lost_cont
#print axioms PairProbe.lost_cont
#check PairProbe.off_split
#print axioms PairProbe.off_split
