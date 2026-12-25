import FixedGap

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open Finset
def agree (i j : Orb) (k : Fin 210) : Prop :=
  i ∈ (numbering k).val ↔ j ∈ (numbering k).val
instance (i j : Orb) (k : Fin 210) : Decidable (agree i j k) := by unfold agree;infer_instance

def keep (i j : Orb) (x : Input) : Input :=
  fun k => if agree i j k then x k else 0
def dropOdd (i j : Orb) (x : Input) : Input :=
  fun k => if agree i j k then 0 else x k

theorem reflect_amplitude (i j : Orb) (ne : i ≠ j) (x : Input) (k : Fin 210) :
    turn x i j (-1) 0 k = if agree i j k then x k else -x k := by
  let v := labels (numbering k)
  let ψ := tensor (load x)
  have e : supp v = (numbering k).val := supp_labels _
  have hv : Function.Injective v := (supp_card v).mp (by rw [e];exact (numbering k).property)
  have y : turn x i j (-1) 0 k =
      (Real.sqrt 24:ℂ)*Unitary16.act (rot i j (-1) 0) ψ v := rfl
  have z : (Real.sqrt 24:ℂ)*ψ v = x k := congrFun (compress_tensor x) k
  rw [y]
  simp only [agree,←e]
  by_cases occ : i ∈ supp v ∨ j ∈ supp v
  · rw [spin_act _ _ ne _ _ v hv ψ (tensor_alt _) occ]
    by_cases h : i ∈ supp v
    · by_cases g : j ∈ supp v
      · simp [h,g,z]
      simp [h,g,z]
    have g := occ.resolve_left h
    simp [h,g,z]
  push Not at occ
  rw [spin_empty _ _ _ _ _ _ occ.1 occ.2,z,if_pos (by simp [occ.1,occ.2])]

theorem invariance (x : Input) (i j : Orb) (ne : i ≠ j) :
    S (turn x i j (-1) 0) = S x ∧ W (turn x i j (-1) 0) = W x := by
  have hu := unit_rot i j ne (-1) 0 (by simp [Circle])
  have e := energyMove _ hu x
  have g : S (turn x i j (-1) 0) = S x := by
    rw [S_purity,S_purity,turn,(Cut16.unchanged _ hu x).1]
  refine ⟨g,?_⟩
  have n : N (turn x i j (-1) 0) = N x := Cut16.norm_preserved _ hu x
  change energy (turn x i j (-1) 0) = energy x at e
  unfold energy at e
  rw [n,g] at e
  linarith only [e]

theorem split_norm (i j : Orb) (x : Input) :
    N (keep i j x) + N (dropOdd i j x) = N x := by
  rw [N,N,N,←sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold keep dropOdd;split <;> simp

theorem even_line (x : Input) (i j : Orb) (ne : i ≠ j) (a t : ℝ) :
    let y := keep i j x
    let u := (a:ℂ) • dropOdd i j x
    turn (line y u t) i j (-1) 0 = line y u (-t) ∧
    N (line y u t) = N y + t^2*N u := by
  intro y u
  constructor
  · funext k
    rw [reflect_amplitude i j ne]
    by_cases h : agree i j k <;> simp [line,y,u,keep,dropOdd,h]
  simp only [N, line, Finset.mul_sum, ← Finset.sum_add_distrib, y,u,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold keep dropOdd
  split
  · simp
  simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end BasisF
#check BasisF.reflect_amplitude
#print axioms BasisF.reflect_amplitude
#check BasisF.invariance
#print axioms BasisF.invariance
#check BasisF.split_norm
#print axioms BasisF.split_norm
#check BasisF.even_line
#print axioms BasisF.even_line
