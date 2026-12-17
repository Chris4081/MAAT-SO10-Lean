import MAATSO10.Realization
import MAATSO10.Exterior
import MAATSO10.Values
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

def pulled (g : Rotation) (x : Four) : A4 := fun a b c d => pull g x (a,b) (c,d)
def changeAxes (g : Rotation) (x : Four) : Four := pack (pulled g x)

theorem pulled_alt (g : Rotation) (x : Four) : alt (pulled g x) := by
  refine ⟨?_,?_,?_⟩ <;> intro i j k l <;>
    simp only [pulled,pull_sum,← Finset.sum_neg_distrib]
  · conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [flip₁ x a b c d]; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [flip₂ x a b c d]; ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [flip₃ x a b c d]; ring

theorem change_op (g : Rotation) (x : Four) :
    op (changeAxes g x) = (liftPair g)ᵀ * op x * liftPair g := by
  ext ⟨a,b⟩ ⟨c,d⟩
  exact e_pack _ (pulled_alt g x) a b c d

theorem lift_trans (g : Rotation) : liftPair gᵀ = (liftPair g)ᵀ := by
  ext i j; rfl

theorem op_injective : Function.Injective op := by
  intro x y he
  have hh : e x = e y := by
    funext a b c d
    exact congrArg (fun A : Mat => A (a,b) (c,d)) he
  rw [← pack_e x,hh,pack_e]

def TM (x : Four) : Rotation := Matrix.of (T x)
def ptr (A : Mat) : Rotation :=
  Matrix.of (fun i j => ∑ k, A (i,k) (j,k))

theorem ptr_op (x : Four) : ptr (op x * op x) = (6:ℝ) • TM x := by
  ext i j
  simp only [ptr,op_sq,TM,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,T_partial,partialTr]
  ring

theorem partial_equiv (g : Rotation) (hg : g*gᵀ = 1) (A : Mat) :
    ptr ((liftPair g)ᵀ * A * liftPair g) = gᵀ * ptr A * g := by
  ext i j
  simp only [ptr,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,liftPair]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (d : Axis) : (∑ k, g b k * g d k) = if b = d then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using
      congrArg (fun M : Rotation => M b d) hg
  calc
    _ = ∑ d, (g a i * A (a,b) (c,d) * g c j) * (∑ k, g b k * g d k) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by simp [h]

theorem change_T (g : Rotation) (hg : g*gᵀ = 1) (x : Four) :
    TM (changeAxes g x) = gᵀ * TM x * g := by
  have hu := lift_orth (g := gᵀ) (by rwa [Matrix.transpose_transpose])
  rw [lift_trans,Matrix.transpose_transpose] at hu
  have he := ptr_op (changeAxes g x)
  rw [change_op,← mul_assoc,← mul_assoc,mul_assoc _ (liftPair g) (liftPair g)ᵀ,hu,
      mul_one,mul_assoc _ (op x) (op x),partial_equiv g hg,ptr_op,
      Matrix.mul_smul,Matrix.smul_mul] at he
  exact smul_right_injective _ (by norm_num : (6:ℝ) ≠ 0) he.symm

theorem TM_symm (x : Four) (i j : Axis) : TM x j i = TM x i j := by
  simp only [TM,Matrix.of_apply,T,gram,mul_comm]

theorem trace_TM (x : Four) : (TM x).trace = 4*N x := by
  simp only [Matrix.trace,Matrix.diag_apply,TM,Matrix.of_apply,T,gram,← Finset.sum_div,
    Fintype.sum_prod_type,slices,N,sqNorm,Q,pow_two]
  ring

theorem trace_TM2 (x : Four) : (TM x * TM x).trace = sqNorm (T x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (TM x * TM x) i i = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TM_symm x i j, pow_two]; rfl

theorem change_data (g : Rotation) (hg : g*gᵀ = 1) (x : Four) :
    N (changeAxes g x) = N x ∧ D (changeAxes g x) = D x ∧
    wedgeSq (changeAxes g x) = wedgeSq x := by
  have hu := lift_orth (g := gᵀ) (by rwa [Matrix.transpose_transpose])
  have he : op (changeAxes g x) = liftPair gᵀ * op x * (liftPair gᵀ)ᵀ := by
    rw [change_op,lift_trans,Matrix.transpose_transpose]
  have h₂ := trace₂ (changeAxes g x)
  have h₄ := trace₄ (changeAxes g x)
  simp only [he,conj_mul hu,conj_trace hu,trace₂,trace₄] at h₂ h₄
  have hn : N (changeAxes g x) = N x := by linarith
  have hd : D (changeAxes g x) = D x := by
    unfold D
    rw [hn,← trace_TM2,← trace_TM2,change_T g hg,← mul_assoc,← mul_assoc,
        mul_assoc _ g gᵀ,hg,mul_one,mul_assoc _ (TM x) (TM x),
        Matrix.trace_mul_cycle,hg,one_mul]
  refine ⟨hn,hd,?_⟩
  have a := exterior_identity (changeAxes g x)
  have b := exterior_identity x
  rw [P,hn,hd] at a
  rw [P] at b
  linarith
end MAAT
