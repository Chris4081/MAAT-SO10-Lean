import Coupled.Stationary
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


def energy2 (X : Four) := wedgeSq X-en (core X)-Z X

lemma weight_level {X : Four} {n : ℕ} {u : Space} (hd : TM X=Matrix.diagonal levels)
    (hu : direct.level n u) (s : Face) :
    weightedOp X u s=(2*(n:ℝ)+4*(deg s : ℝ))/9*u s := by
  have t (i : Axis) : T X i i = levels i := by
    change TM X i i=_
    rw [hd,Matrix.diagonal_apply_eq]
  have e : (∑ i, mask i u s)=(n:ℝ)*u s := by
    change ∑ i, put i (take i u) = (n:ℝ) • u at hu
    have d := congrFun hu s
    simpa only [Finset.sum_apply,put_take_at,mask,Pi.smul_apply,smul_eq_mul] using d
  have w (i : Axis) : T X i i * mask i u s = 2/9*mask i u s +
      4/9*(if 6 ≤ i.val then mask i u s else 0) := by
    rw [t,levels]
    split_ifs <;> first | omega | ring
  simp only [weightedOp,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,Finset.sum_add_distrib,
    ← Finset.mul_sum,e,top_sum]
  simp only [mask,deg,hit]
  split_ifs <;> push_cast <;> ring

lemma var_value {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1) :
    V X=16/81*((4-8/3)^2*N (A X)+(3-8/3)^2*N (B X)+(2-8/3)^2*N (C X)+
      (1-8/3)^2*N (F X)+(0-8/3)^2*N (E X)) := by
  rw [V,← amp_norm,center_amp,(levels_data hd n).2]
  simp only [A,B,C,F,E,← amp_norm,en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,weight_level hd (amp0_level X),amp_block]
  have h := limit s
  interval_cases j : deg s <;> norm_num [j] <;> ring

lemma jy {X : Four} (hd : TM X=Matrix.diagonal levels) :
    0 ≤ energy2 X ∧ J X=(32*wedgeSq X-4*(Z X+2*energy2 X))/9 := by
  have g : energy2 X = ∑ s, if deg s=2 then (oct0 X s)^2 else 0 := by
    rw [energy2,← oct_norm,Z]
    simp only [en,br,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have h := limit s
    by_cases q : deg s < 2
    · simp [core,band,small_oct X s q]
    interval_cases j : deg s <;> norm_num [j,core,band]
    ring
  rw [g]
  refine ⟨Finset.sum_nonneg fun s _ => by split <;> positivity,?_⟩
  rw [J,← oct_norm,Z]
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  rw [weight_level hd (oct0_level X)]
  have h := limit s
  by_cases q : deg s < 2
  · simp [small_oct X s q,band]
  interval_cases j : deg s <;> norm_num [j,band] <;> ring

end MAAT.Fock.Cap.AB
