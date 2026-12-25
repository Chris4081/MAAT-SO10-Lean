import SupportLift
import Heavy

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000

theorem reunit (z : Input) (p : 0 < N z) (m : N z ≤ 1) (l : ¬ Meet z 1) :
    ∃ y : Input, N y = 1 ∧ ¬ Meet y 1 ∧ W z ≤ W y ∧
        S z ≤ S y ∧ S y ≤ S z + 8*(1-N z) := by
  let a := (Real.sqrt (N z))⁻¹
  let y := (a:ℂ) • z
  have k : a^2*N z = 1 := by unfold a;rw [inv_pow,Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']
  have v : N z^2*a^4=1 := by rw [show N z^2*a^4=(a^2*N z)^2 by ring,k,one_pow]
  obtain ⟨nm,ss,ww⟩ := Connect.scaling z a
  have n : N y = 1 := nm.trans k
  have sp : N z^2*S y = S z := by rw [show S y = _ from ss,←mul_assoc,v,one_mul]
  have wp : N z^2*W y = W z := by rw [show W y = _ from ww,←mul_assoc,v,one_mul]
  have d : N z^2 ≤ 1 := by nlinarith only [p,m]
  have pos := (S_safe.2 y).1
  have bound := (S_safe.2 y).2
  rw [n] at bound
  refine ⟨y,n,?_,wp.symm.le.trans (mul_le_of_le_one_left (W_safe.2 y).1 d),
    sp.symm.le.trans (mul_le_of_le_one_left pos d),?_⟩
  · have sub (A : Finset Orb) (e : load y A ≠ 0) : load z A ≠ 0 := by
      intro h;apply e;unfold y;rw [load_smul];simp [h]
    rintro ⟨A,B,g,b,c⟩
    exact l ⟨A,B,sub A g,sub B b,c⟩
  linarith only [sp,sq_nonneg (1-N z),mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr d)]

theorem transfer (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (m r : ℝ) (mp : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/8192) (e : 210*m = r^2) (h : maxOne x ≤ m^2) :
    NearPair x r := by
  let z := heavy x m
  have d := discarded x m mp
  have eq : N z + N (light x m) = 1 := (lossless x m).trans n
  have nn : 0 ≤ N (light x m) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have small : r^2 ≤ r/8192 := by nlinarith only [rp,l]
  have pos : 0 < N z := by linarith only [eq,d,e,small,l]
  obtain ⟨y,ny,lightfree,w,s,t⟩ := reunit z pos (by linarith only [eq,nn]) (cut_clean x m mp h)
  obtain ⟨se,we⟩ := cut_errors x n m r mp rp l e
  have zz : W x - W z ≤ 20*r := (abs_le.mp we).2
  have yy : 1 < W y := by
    have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
    linarith only [sc,b,zz,w,l]
  obtain ⟨f,hp⟩ := paired_large y ny yy lightfree
  have ee := trace_pair y f hp
  have sx : S x = 56/27 := by rw [S_purity,p];norm_num
  have dif : |S x-S z| ≤ 20*r := se
  refine ⟨y,f,hp,ny,?_,?_,?_⟩
  · linarith only [sx,(abs_le.mp dif).2,s,ee,rp]
  · linarith only [sx,(abs_le.mp dif).1,t,ee,small,d,eq,e,rp]
  linarith only [zz,w,rp]

end BasisF
#check BasisF.reunit
#print axioms BasisF.reunit
#check BasisF.transfer
#print axioms BasisF.transfer
