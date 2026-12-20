import Coupled.Low
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


def proj (X : Four) (i j : ℕ) :=
  br (mix (Cut.block X i) (Cut.block X j)) (oct0 X)

lemma proj_swap (X : Four) (i j : ℕ) : proj X i j=proj X j i := by
  rw [proj,proj,mix_comm]

lemma proj_out (X : Four) (i j : ℕ) (h : i+j<2 ∨ 4 < i+j) : proj X i j=0 := by
  unfold proj br
  apply Finset.sum_eq_zero
  intro s _
  by_cases k : deg s=i+j
  · have := limit s
    rw [small_oct X s (by omega),mul_zero]
  · rw [mix_layer X i j s k,zero_mul]

lemma select_eq (X : Four) (i j : ℕ) (Y : Space)
    (hy : ∀ s, deg s=i+j → Y s=oct0 X s) :
    proj X i j = br (mix (Cut.block X i) (Cut.block X j)) Y := by
  unfold proj br
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : deg s=i+j
  · rw [hy s h]
  · rw [mix_layer X i j s h,zero_mul,zero_mul]

lemma proj_total (X : Four) (i : ℕ) :
    br (mix (Cut.block X i) X) (oct0 X)=proj X i 0+proj X i 1+proj X i 2+
      proj X i 3+proj X i 4 := by
  conv_lhs => lhs; rhs; rw [fields X]
  simp only [mix_right,br_add,proj]

theorem remaining {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    {μ ν : ℝ} (st : Critical X μ ν) :
    ax X + be X + ce X = 2*N (E X)*(wedgeSq X + μ*(56/27-8/9)) ∧
    bf X+(Z X-be X)+2*ff X=2*N (F X)*(wedgeSq X + μ*(56/27-12/9)) ∧
    2*br (oct0 (C X)) (core X)+(Z X-be X)+ce X =
      2*N (C X)*(wedgeSq X + μ*(56/27-16/9)) := by
  have a := graded_variation hd n st 0
  have b := graded_variation hd n st 1
  have c := graded_variation hd n st 2
  have p04 : proj X 0 4=ax X := select_eq X 0 4 _ (by intro s h; simp [core,h])
  have p03 : proj X 0 3=be X := select_eq X 0 3 _ (by intro s h; simp [band,h])
  have p02 : proj X 0 2=ce X := select_eq X 0 2 _ (by intro s h; simp [low,h])
  have p13 : proj X 1 3=bf X := by
    rw [proj_swap]
    exact select_eq X 3 1 _ (by intro s h; simp [core,h])
  have p12 : proj X 1 2=cfv X := select_eq X 1 2 _ (by intro s h; simp [band,h])
  have p11 : proj X 1 1=2*ff X := by
    rw [select_eq X 1 1 (low X) (by intro s h; simp [low,h]),self_mix,br_smul];rfl
  have p22 : proj X 2 2=2*br (oct0 (C X)) (core X) := by
    rw [select_eq X 2 2 (core X) (by intro s h; simp [core,h]),self_mix,br_smul]
  rw [proj_total,proj_out X 0 0 (by decide),proj_out X 0 1 (by decide),p02,p03,p04] at a
  rw [proj_total,proj_out X 1 0 (by decide),p11,p12,p13,proj_out X 1 4 (by decide)] at b
  rw [proj_total,proj_swap X 2 0,p02,proj_swap X 2 1,p12,p22,
    proj_out X 2 3 (by decide),proj_out X 2 4 (by decide)] at c
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,massAt] at a b c
  unfold E F C
  refine ⟨?_,?_,?_⟩
  · linarith only [a]
  · linarith only [b,band_add X]
  · linarith only [c,band_add X]

end MAAT.Fock.Cap.AB
