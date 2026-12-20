import BridgeCheck.Global
import TailCheck.Cloud
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192
def lowerFive : Finset Axis := {1,2,3,4,5}
def upperFive : Finset Axis := {0,6,7,8,9}
def q5 (X : Four) := ∑ i ∈ lowerFive, T X i i
lemma q5_eq (X : Four) : q5 X=fourTail X+T X 5 5 := by
  unfold q5 lowerFive fourTail
  rw [Finset.sum_insert (by decide : (1:Axis) ∉ ({2,3,4,5} : Finset Axis)),
    Finset.sum_insert (by decide : (2:Axis) ∉ ({3,4,5} : Finset Axis)),
    Finset.sum_insert (by decide : (3:Axis) ∉ ({4,5} : Finset Axis)),
    Finset.sum_insert (by decide : (4:Axis) ∉ ({5} : Finset Axis)), Finset.sum_singleton]
  ring
lemma two_groups (f : Axis → ℝ) :
    (∑ i ∈ lowerFive, f i)+(∑ i ∈ upperFive,f i) = ∑ i, f i := by
  rw [← Finset.sum_union (by decide : Disjoint lowerFive upperFive),
    show lowerFive ∪ upperFive=Finset.univ by decide]
lemma cnt4 (j : Axis) (hj : j ∈ lowerFive) : ((lowerFive.erase j).card:ℝ)=4 := by
  rw [Finset.card_erase_of_mem hj,show lowerFive.card=5 by decide]; norm_num
lemma cnt5 : (upperFive.card:ℝ)=5 := by rw [show upperFive.card=5 by decide];norm_num
lemma partial5 (X : Four) (j : Axis) (hj : j ∈ lowerFive) :
    ∑ i ∈ lowerFive.erase j, T X i i = q5 X - T X j j := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact Finset.add_sum_erase lowerFive (fun i => T X i i) hj

lemma squares_group (S : Finset Axis) (f : Axis → ℝ) (k : ℝ) (hk : 0<k)
    (card : (S.card:ℝ)=k) :
    (∑ i ∈ S,f i)^2/k ≤ ∑ i ∈ S,(f i)^2 := by
  apply (div_le_iff₀ hk).mpr
  rw [mul_comm _ k,← card]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

theorem raw_four (X : Four) (n : N X=1) (j : Axis) (hj : j ∈ lowerFive) :
    3*(wedgeSq X-en (portion X j)) ≤
    4*(1-T X j j)*q5 (erased X j)-4*∑ i ∈ lowerFive.erase j, (T (erased X j) i i)^2 := by
  let Y := erased X j
  let y := oct0 Y
  have fix : absent y j = y := by
    have e : Y = dilate X j 0 := by funext s; simp [Y,erased,dilate]
    funext s
    rw [absent,take_put_at]
    by_cases h : j ∈ s <;> simp [h,y,e,oct_dilate]
  have zero : take j y = 0 := by
    rw [← fix,absent]
    funext s; by_cases h : j ∈ s <;> simp [take_at,h]
  have tot : ∑ i, en (take i y) = (↑(8:ℕ):ℝ)*en y := direct.energy (oct0_level Y)
  rw [← two_groups,← Finset.add_sum_erase lowerFive _ hj,zero,show en 0=0 from br_zero _] at tot
  norm_num at tot
  have cap : ∑ i ∈ upperFive, en (take i y) ≤ 5*en y := by
    have r := Finset.sum_le_sum (s:=upperFive) (fun i _ =>
      show en (take i y) ≤ en y by linarith only [pyth i y,en_pos (put i y)])
    rw [Finset.sum_const,nsmul_eq_mul,cnt5] at r
    exact r
  have cost (i : Axis) (hi : i ∈ lowerFive.erase j) :
      en (take i y) ≤ 4*T Y i i*(N Y-T Y i i) := by
    have q := submass Y i j
    rw [if_neg (Finset.mem_erase.mp hi).1,sub_zero] at q
    change en (take i (absent y j)) ≤ _ at q
    rwa [fix] at q
  have z : ∑ i ∈ lowerFive.erase j, T Y i i = q5 Y := by
    rw [partial5 Y j hj,show T Y j j=0 from erase_self X j,sub_zero]
  have sum := Finset.sum_le_sum cost
  have form (i : Axis) : 4*T Y i i*(N Y-T Y i i)=4*N Y*T Y i i-4*(T Y i i)^2 := by ring
  simp only [form,Finset.sum_sub_distrib,← Finset.mul_sum,z] at sum
  have eq : en y = wedgeSq X-en (portion X j) := (oct_norm Y).trans (erase_wedge X j)
  have nt : N Y = 1-T X j j := by rw [← n]; exact erase_norm X j
  rw [nt] at sum
  unfold Y at *
  linarith only [tot,cap,sum,eq]

theorem residual_four (X : Four) (n : N X=1) (j : Axis) (hj : j ∈ lowerFive) :
    3*(wedgeSq X-en (portion X j)) ≤
    4*(1-T X j j)*q5 (erased X j)-(q5 (erased X j))^2 := by
  let Y := erased X j
  have b := raw_four X n j hj
  have a := squares_group (lowerFive.erase j) (fun i => T Y i i) 4 (by norm_num) (cnt4 j hj)
  rw [partial5 Y j hj,show T Y j j=0 from erase_self X j,sub_zero] at a
  unfold Y at a
  linarith only [b,a]
end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.residual_four
