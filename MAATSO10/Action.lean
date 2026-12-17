import MAATSO10.Traces
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix
abbrev Rotation := Matrix Axis Axis ℝ
def liftPair (g : Rotation) : Mat :=
  Matrix.of (fun i j => g i.1 j.1 * g i.2 j.2)
def Special {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℝ) := g.det = 1
theorem special_id (ι : Type) [Fintype ι] [DecidableEq ι] : Special (1 : Matrix ι ι ℝ) := Matrix.det_one
def Moves (g : Rotation) (X Y : Four) : Prop :=
  gᵀ * g = 1 ∧ Special g ∧ op Y = liftPair g * op X * (liftPair g)ᵀ
def Orbit (v : ℝ) (Y : Four) := ∃ g, Moves g (X₀ v) Y
def Invariant (F : Four → ℝ) := ∀ g X Y, Moves g X Y → F Y = F X

theorem lift_orth {g : Rotation} (h : gᵀ * g = 1) :
    (liftPair g)ᵀ * liftPair g = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have a := congrArg (fun m : Rotation => m i k) h
  have b := congrArg (fun m : Rotation => m j l) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  calc
    _ = (∑ p, g p i * g p k) * ∑ q, g q j * g q l := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.transpose_apply,liftPair, Matrix.of_apply]; ring
    _ = _ := by
      rw [a,b]
      by_cases ik : i = k <;> by_cases jl : j = l <;>
        simp [Matrix.one_apply,ik,jl]

theorem reference_mem (v : ℝ) : Orbit v (X₀ v) := by
  have h : liftPair 1 = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases ik : i = k <;> by_cases jl : j = l <;>
      simp [liftPair,Matrix.one_apply,ik,jl]
  refine ⟨1,?_,?_,?_⟩
  · rw [Matrix.transpose_one,one_mul]
  · exact special_id Axis
  · rw [h,Matrix.transpose_one,one_mul,mul_one]

theorem conj_mul {U : Mat} (h : Uᵀ * U = 1) (A B : Mat) :
    U*A*Uᵀ * (U*B*Uᵀ) = U*(A*B)*Uᵀ := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U*A) Uᵀ U, h, mul_one, mul_assoc U A B]

theorem conj_trace {U : Mat} (h : Uᵀ * U = 1) (A : Mat) :
    (U*A*Uᵀ).trace = A.trace := by rw [Matrix.trace_mul_cycle, h, one_mul]

theorem invariant_data {g : Rotation} {x y : Four} (m : Moves g x y) :
    N y = N x ∧ C y = C x ∧ P y = P x := by
  have u := lift_orth m.1
  have h₂ := trace₂ y
  have h₃ := trace₃ y
  have h₄ := trace₄ y
  simp only [m.2.2, conj_mul u, conj_trace u,trace₂,trace₃,trace₄] at h₂ h₃ h₄
  have hn : N y = N x := by linarith
  refine ⟨hn,by linarith,?_⟩
  rw [P,P,hn]; linarith

theorem invariantV (v a b l : ℝ) : Invariant (V v a b l) := by
  intro g x y m
  obtain ⟨hn,hc,hp⟩ := invariant_data m
  rw [V,V,hn,hc,hp]

theorem invariantVhat (v a b l K : ℝ) : Invariant (Vhat v a b l K) := by
  intro g x y m
  rw [Vhat,Vhat,invariantV v a b l g x y m,(invariant_data m).2.1]

def pull (g : Rotation) (Z : Four) := (liftPair g)ᵀ * op Z * liftPair g

lemma pull_sum (g : Rotation) (Z : Four) (i j : PairIx) :
    pull g Z i j = ∑ a, ∑ b, ∑ c, ∑ d,
      (g a i.1 * g b i.2 * e Z a b c d) * (g c j.1 * g d j.2) := by
  simp only [pull,Matrix.mul_apply,Finset.sum_mul,Matrix.transpose_apply,
    liftPair,op,Q,Matrix.of_apply]
  rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

lemma pull_diag (g : Rotation) (Z : Four) (i : PairIx) :
    pull g Z i i = 0 := by
  have h : pull g Z i i = -pull g Z i i := by
    rw [pull_sum]
    simp_rw [← Fintype.sum_prod_type']
    let swap : (Axis × Axis × Axis × Axis) ≃ (Axis × Axis × Axis × Axis) :=
      ⟨fun ⟨a,b,c,d⟩ => (c,b,a,d),fun ⟨a,b,c,d⟩ => (c,b,a,d),fun _ => rfl,fun _ => rfl⟩
    conv_lhs => rw [← Equiv.sum_comp swap]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨a,b,c,d⟩ _ => ?_
    dsimp [swap]
    rw [flip₁ Z b c a d,flip₂ Z b a c d, flip₁ Z a b c d]; ring
  linarith

lemma pull_swap (g : Rotation) (Z : Four) (i j : PairIx) :
    pull g Z i j.swap = -pull g Z i j := by
  rw [pull_sum,pull_sum]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [flip₃ Z a b c d]
  simp only [Prod.fst_swap,Prod.snd_swap]; ring

end MAAT
