import Coupled.Data
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


def levels (i : Axis) : ℝ := if i.val<6 then 2/9 else 2/3

def Critical (X : Four) (μ ν : ℝ) : Prop :=
  ∀ Y, fderiv ℝ wedgeSq X Y + μ*fderiv ℝ S X Y + ν*fderiv ℝ N X Y = 0

lemma levels_dot {X : Four} (hd : TM X=Matrix.diagonal levels) (Y : Four) :
    (∑ i, T X i i*T Y i i) = 8/9*N Y+4/9*Cut.H Y := by
  have t (i : Axis) : T X i i = levels i := by
    change TM X i i=_
    rw [hd,Matrix.diagonal_apply_eq]
  have z (i : Axis) : T X i i*T Y i i =
      2/9*T Y i i + 4/9*(if 6 ≤ i.val then T Y i i else 0) := by
    rw [t,levels]
    split_ifs <;> first | omega | ring
  simp only [z,Finset.sum_add_distrib,← Finset.mul_sum,axis_total,top_sum,Cut.H]
  ring

lemma levels_data {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1) :
    Cut.H X=8/3 ∧ S X=56/27 := by
  have t (i : Axis) : T X i i = levels i := by
    change TM X i i=_
    rw [hd,Matrix.diagonal_apply_eq]
  have l : Cut.H X=8/3 := by simp only [Cut.H,t];norm_num [levels]
  have e := diag_natural hd
  unfold diagD D at e
  have y := levels_dot hd X
  rw [n,l] at y
  simp only [← pow_two] at y
  exact ⟨l,by unfold S;linarith only [y,e]⟩

lemma graded_dot {X : Four} (hd : TM X=Matrix.diagonal levels) (k : ℕ) :
    br (amp0 (Cut.block X k)) (amp0 X)=massAt X k ∧
    br (weightedOp X (amp0 X)) (amp0 (Cut.block X k))=(8+4*(k:ℝ))/9*massAt X k := by
  constructor
  · rw [massAt,← amp_norm,en]
    apply Finset.sum_congr rfl
    intro s _
    rw [amp_block]
    split <;> simp
  have c (i : Axis) : br (mask i (amp0 X)) (amp0 (Cut.block X k)) =
      T (Cut.block X k) i i := by
    rw [one_mass]
    apply Finset.sum_congr rfl
    intro s _
    simp only [mask,amp_block]
    split_ifs <;> simp
  rw [weightedOp,br_sum]
  simp only [br_smul,c]
  rw [levels_dot hd,graded]
  unfold massAt
  ring

theorem graded_variation {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    {μ ν : ℝ} (st : Critical X μ ν) (k : ℕ) :
    br (mix (Cut.block X k) X) (oct0 X) =
    2*massAt X k*(wedgeSq X + μ*(56/27-(8+4*(k:ℝ))/9)) := by
  have ep := st X
  have r : br (weightedOp X (amp0 X)) (amp0 X) = S X := by
    have e := tangent hd n
    rw [center_amp,br_sub,br_smul,← en,amp_norm,n,mul_one] at e
    exact sub_eq_zero.mp e
  rw [along (strictN X) (dnorm X X),along (strictW X) (dwedge X X),
    along (strictS X) (dtrace hd X),r,self_mix,br_smul,← en,oct_norm,← en,amp_norm,n,
    (levels_data hd n).2] at ep
  have q := st (Cut.block X k)
  rw [along (strictN X) (dnorm X _),along (strictW X) (dwedge X _),
    along (strictS X) (dtrace hd _),(graded_dot hd k).1,(graded_dot hd k).2] at q
  linarith only [q,congrArg (fun t : ℝ => t*massAt X k) ep]

lemma second_product (X : Four) : br (mix (B X) X) (oct0 X)=bf X + be X := by
  have e : mix (B X) X = mix (B X) (F X) + mix (E X) (B X) := by
    rw [mix_comm]
    conv_lhs => lhs; rw [fields X]
    funext s
    have h := limit s
    have t (i : ℕ) (u : 2 ≤ i) := mix_layer X i 3 s (by omega)
    simp only [B,F,E,mix_add,Pi.add_apply,t 2 (by decide),t 3 (by decide),t 4 (by decide),
      zero_add,mix_comm (Cut.block X 1) (Cut.block X 3),add_comm]
  rw [e,br_add,bf,be]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases h : deg s=4
    · simp [core,h]
    · simp [B,F,mix_layer X 3 1 s h]
  · apply Finset.sum_congr rfl
    intro s _
    by_cases h : deg s=3
    · simp [band,h]
    · simp [E,B,mix_layer X 0 3 s h]

theorem ab_eq {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    {μ ν : ℝ} (st : Critical X μ ν) :
    ax X=2*N (A X)*(wedgeSq X + μ*(56/27-8/3)) ∧
    bf X+be X=2*N (B X)*(wedgeSq X + μ*(56/27-20/9)) := by
  have r := graded_variation hd n st 4
  have s := graded_variation hd n st 3
  rw [first_product] at r
  rw [second_product] at s
  constructor
  · simpa only [ax,A,massAt,show ((8+4*(↑(4:ℕ):ℝ))/9)=8/3 by norm_num] using r
  · simpa only [B,massAt,show ((8+4*(↑(3:ℕ):ℝ))/9)=20/9 by norm_num] using s

end MAAT.Fock.Cap.AB
