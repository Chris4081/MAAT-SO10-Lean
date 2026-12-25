import Vertex
import WeightTarget

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open PairBox
open PairBox.Free (D Feasible boundW)

/-- Uniform estimate on the paired chart even when D differs from 28/27. -/
theorem robust_chart (x : PairAmp) (h : PairBox.Free.N x = 1) (hx : ∀ i, 0 ≤ x i)
    (r : ℝ) (rp : 0 ≤ r) (rl : r ≤ 1/8192)
    (lo : 28/27-13*r ≤ D x) (hi : D x ≤ 28/27+13*r) :
    27*PairBox.W x ≤ 31+35400*r := by
  obtain ⟨p,hp,np,t,ht,f⟩ := reach x h r rp rl lo hi
  have t1 : t ≤ 1 := by linarith only [ht.2,rl]
  have z : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,t1⟩
  have feas : Feasible (mix x p t) := by
    refine ⟨mix_unit _ _ h hp np _ z,?_⟩
    have e : D (mix x p t) = curve x p t := by simp only [D,curve,mix_degree x p hp t z]
    rw [e,f]; norm_num
  have ub := (dominance _ _ hx hp _ z).trans (boundW _ feas)
  have lower : 0.88 ≤ (1-t)^2 := by
    nlinarith only [sq_nonneg (t-502/8192),ht.2,rl]
  apply le_of_mul_le_mul_left _ (show 0 < (1-t)^2 by linarith only [lower])
  linarith only [ub,mul_le_mul_of_nonneg_right lower rp,ht.2,rp,sq_nonneg t]

theorem robust_paired (y : Input) (f : Equiv.Perm Orb) (hp : ToPair.paired y f)
    (h : N y = 1) (r : ℝ) (rp : 0 ≤ r) (rl : r ≤ 1/8192)
    (lo : 56/27-26*r ≤ ∑ i, t y i ^ 2)
    (hi : (∑ i, t y i ^ 2) ≤ 56/27+26*r) :
    27*FieldHessian.W y ≤ 31+35400*r := by
  have e : (∑ i, t y i ^ 2) = 2*D (ToPair.amp y f) := by
    rw [← Equiv.sum_comp f]
    simp_rw [ToPair.occ_chart y f hp]
    simp [D,Fin.sum_univ_succ,PairLift.block]
    ring
  have b := robust_chart (ToPair.amp y f) ((ToPair.norm_chart _ _ hp).trans h)
    (fun _ => norm_nonneg _) r rp rl (by linarith only [lo,e]) (by linarith only [hi,e])
  linarith only [b,ToPair.total_le y f hp]

def maxOne (x : Input) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Single.term x)

def NearPair (x : Input) (r : ℝ) : Prop :=
  ∃ y : Input, ∃ f : Equiv.Perm Orb, ToPair.paired y f ∧ N y = 1 ∧
    56/27-26*r ≤ ∑ i, t y i ^ 2 ∧
    (∑ i, t y i ^ 2) ≤ 56/27+26*r ∧ FieldHessian.W x ≤ FieldHessian.W y + 21*r

/-- A sufficient transfer assumption, deliberately explicit. -/
def TransferGap (x : Input) : Prop :=
  let r := 210*Real.sqrt (maxOne x)
  r ≤ 1/8192 → NearPair x r

theorem explicit_gap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (tr : TransferGap x) :
    ∃ A B : Finset Orb, (A ∩ B).card = 1 ∧
      ((972*P₂ x-89)/7560000)^2 ≤ ‖load x A‖^2 * ‖load x B‖^2 := by
  let r := 210*Real.sqrt (maxOne x)
  have rp : 0 ≤ r := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have cap : 972*P₂ x-89 ≤ 36000*r := by
    rcases le_total r (1/8192) with l|l
    · obtain ⟨y,f,hp,k,lo,hi,w⟩ := tr l
      have z := robust_paired _ _ hp k r rp l lo hi
      have e : 972*P₂ x = 58+27*FieldHessian.W x := Attack91.score x n p
      change FieldHessian.W x ≤ FieldHessian.W y + 21*r at w
      linarith only [z,e,w,rp]
    linarith only [unrestrictedTight x n p,l]
  obtain ⟨⟨A,B⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Single.term x)
  change maxOne x = _ at e
  have nn : 0 ≤ maxOne x := by rw [e];exact one_nonneg x _
  have eq := Real.sq_sqrt nn
  have pos : 0 < (972*P₂ x-89)/7560000 := by linarith only [b]
  have g : (972*P₂ x-89)/7560000 ≤ Real.sqrt (maxOne x) := by
    unfold r at cap;linarith only [cap]
  have k := (pow_le_pow_left₀ pos.le g 2).trans_eq (eq.trans e)
  simp only [Single.term] at k
  split at k
  · exact ⟨A,B,by assumption,k⟩
  exact ((sq_pos_of_pos pos).not_ge k).elim

end BasisF
#check BasisF.robust_chart
#print axioms BasisF.robust_chart
#check BasisF.robust_paired
#print axioms BasisF.robust_paired
#check BasisF.explicit_gap
#print axioms BasisF.explicit_gap
