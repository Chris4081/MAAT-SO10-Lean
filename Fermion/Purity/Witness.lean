import Purity.Family
import Purity.Endpoints
import Purity89
noncomputable section
namespace MAAT.Sample
open MAAT.Fermion
set_option maxHeartbeats 4800000
set_option maxRecDepth 9000

def checkT (A : PairIx → Row) (i j : Axis) :=
  addFin 10 fun k => readRow (A (i,k)) (j,k)

lemma evalT {f : ℕ → ℤ} {A B : PairIx → Row} (q : validTable f A = true)
    (g : gtest f A B = true) (i j : Axis) :
    T (integerForm f) i j = (checkT B i j : ℝ)/6 := by
  rw [T_partial,partialTr,checkT,addFin_eq,Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : readRow (B (i,k)) (j,k) = squareZ f (i,k) (j,k) := by
    rw [gram_ok q]
    exact (eq_of_beq (test_ok g (i,k) (j,k))).symm
  rw [h,gram_cast]

lemma ydiag : testFin 10 (fun i => testFin 10 (fun j =>
    checkT YangG i j == checkT MinusG i j)) = true := by decide +kernel

theorem sign_matrix (a b : ℝ) : gamma₁ (model a b) = gamma₁ (model a (-b)) := by
  rw [one,one]
  congr 1
  ext i j
  change T _ i j = T _ i j
  have hd : T (model 1 1) i j = T (model (-1) 1) i j := by
    rw [yForm,mForm,evalT Yangq Yangg,evalT Minusq Minusg,
      eq_of_beq (testFin_ok _ _ (testFin_ok _ _ ydiag i) j)]
  have q : QuadF (fun z => T z i j) := by
    simp only [T_partial,partialTr]
    exact (QuadF.sum fun k => quad_gram (i,k) (j,k)).div _
  obtain ⟨c,h⟩ := q unitBlade R
  change ∀ x y, T (model x y) i j = _ at h
  have z : c=0 := by linarith only [h 1 1,h (-1) 1,hd]
  rw [h,h,z]
  ring

lemma u_sq (s : ℝ) : unit s ^2 = 1/(1+9*s^2) := by
  rw [unit,div_pow,one_pow,Real.sq_sqrt (by positivity)]
theorem signed_data (s : ℝ) :
    N (signed s) = 1 ∧ gamma₁ (signed s) = gamma₁ (signed (-s)) ∧
    p₁ (signed s) = 1/10+3/20*((1-s^2)/(1+9*s^2))^2 ∧
    1+20*p₁ (signed s)-36*p₂ (signed s) = 24*s^2*(1-s)^2/(1+9*s^2)^2 := by
  have hn : 0 < 1+9*s^2 := by positivity
  have h4 : unit s ^ 4 = (1/(1+9*s^2))^2 := by rw [← u_sq]; ring
  have hu : unit (-s) = unit s := by simp [unit]
  unfold signed p₁ p₂
  rw [norm_model,hu,neg_mul, (purity_formula _ _).1, (purity_formula _ _).2]
  refine ⟨?_,sign_matrix _ _,?_,?_⟩
  · rw [mul_pow,u_sq]; field_simp
  · simp only [mul_pow,h4,u_sq]; field_simp; ring
  · simp only [mul_pow,h4,u_sq,show 8 * unit s * (s^3 * unit s^3) = 8*s^3*(1/(1+9*s^2))^2 by
      rw [← h4]; ring]
    field_simp
    ring

theorem examples :
    N (signed (1/3)) = 1 ∧ N (signed (-(1/3))) = 1 ∧
    gamma₁ (signed (1/3)) = gamma₁ (signed (-(1/3))) ∧
    p₁ (signed (1/3)) = 7/54 ∧ p₁ (signed (-(1/3))) = 7/54 ∧
    p₂ (signed (1/3)) = 89/972 ∧ p₂ (signed (-(1/3))) = 65/972 := by
  obtain ⟨a,b,c,d⟩ := signed_data (1/3)
  obtain ⟨e,_,f,g⟩ := signed_data (-(1/3))
  refine ⟨a,e,b,?_⟩
  norm_num at c d f g
  exact ⟨c,f,by linarith only [c,d],by linarith only [f,g]⟩

theorem restricted {a b : ℝ} (n : N (model a b)=1) (h : p₁ (model a b)=7/54) :
    (a = 3*b ∧ p₂ (model a b)=89/972) ∨ (a = -3*b ∧ p₂ (model a b)=65/972) := by
  obtain ⟨f,g⟩ := purity_formula a b
  rw [norm_model] at n
  unfold p₁ at h
  unfold p₂
  have hh : (a^2-9*b^2)*(13*a^2+27*b^2)=0 := by
    linarith only [f,h,congrArg (fun z : ℝ => z^2) n]
  have e : a^2=9*b^2 := by
    rcases mul_eq_zero.mp hh with k|k
    · linarith
    · nlinarith only [k,n,sq_nonneg a,sq_nonneg b]
  have k : (a-3*b)*(a+3*b)=0 := by linarith only [e]
  have z : b^4=(1/18:ℝ)^2 := by
    have r : b^2 = 1/18 := by linarith only [n,e]
    rw [← r]; ring
  rcases mul_eq_zero.mp k with u|u
  · left
    have p : a=3*b := by linarith only [u]
    rw [p] at g ⊢
    exact ⟨rfl,by linarith only [g,z]⟩
  · right
    have p : a= -3*b := by linarith only [u]
    rw [p] at g ⊢
    exact ⟨rfl,by linarith only [g,z]⟩

theorem restricted_max : IsGreatest
    {v : ℝ | ∃ a b : ℝ, N (model a b)=1 ∧ p₁ (model a b)=7/54 ∧ p₂ (model a b)=v}
    (89/972) := by
  refine ⟨⟨unit (1/3),1/3*unit (1/3),examples.1,examples.2.2.2.1,examples.2.2.2.2.2.1⟩,?_⟩
  rintro v ⟨a,b,n,h,rfl⟩
  rcases restricted n h with k|k <;> linarith only [k.2]

end MAAT.Sample
