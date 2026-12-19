import MAATSO10.WedgePairing

/-! The diagonal pairing is half the mass incident to that axis. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 2200000
variable (X : Four) (i : Axis)

def eatLin : Op where
  toFun := eat X
  map_add' := by intros; simp [eat,smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [eat,map_smul,RingHom.id_apply,Finset.smul_sum,smul_smul,mul_comm,mul_assoc]

lemma eat_take (y : Space) : eat X (take i y) = take i (eat X y) := by
  have move (a b c d : Axis) : take i (take a (take b (take c (take d y)))) =
      take a (take b (take c (take d (take i y)))) := by
    rw [take_take i a,take_take i b,take_take i c,take_take i d]
    simp
  simp only [eat,map_smul,map_sum,move]

lemma put_eat (y : Space) : put i (eat X y) = eat X (put i y) + take3 X i y := by
  have h (a b c d : Axis) : put i (take a (take b (take c (take d y)))) =
      (if i=a then take b (take c (take d y)) else 0) -
      (if i=b then take a (take c (take d y)) else 0) +
      (if i=c then take a (take b (take d y)) else 0) -
      (if i=d then take a (take b (take c y)) else 0) +
      take a (take b (take c (take d (put i y)))) := by
    simp only [car,map_sub,apply_ite (take _),map_zero]
    abel
  have h2 (a c d : Axis) : e X a i c d = -e X i a c d := flip₁ X i a c d
  have h3 (a b d : Axis) : e X a b i d = e X i a b d := by
    rw [flip₂ X a i b d,h2,neg_neg]
  have h4 (a b c : Axis) : e X a b c i = -e X i a b c := by
    rw [flip₃ X a b i c,h3]
  have iSum (j : Axis) (f : Axis → Space) :
      (∑ k, if i=j then f k else 0) = if i=j then (∑ k, f k) else 0 := by
    by_cases hj : i=j <;> simp [hj]
  simp only [eat,map_smul,map_sum,h,smul_add,smul_sub,smul_ite,smul_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,iSum,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,h2,h3,h4,
    neg_smul,Finset.sum_neg_distrib,take3]
  module

lemma amp1_br (y : Space) :
    br (amp1 X i) y = -br (take3 X i y) empty := by
  simp only [amp1,amp2,amp3,amp4,br_build,br_smul,take3,br_sum,Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  simp_rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨a,b,c⟩ _ => ?_
  rw [take_take a b,take_take a c,map_neg,neg_neg,take_take b c,br_neg,br_flip empty]
  norm_num
  ring

lemma incident_pair (y : Space) (hy : put i (take i y) = y) :
    br (oct0 X) y = 2*br (take3 X i y) (put i (amp0 X)) := by
  have l : br (take3 X i y) (put i (amp0 X)) = -br (take3 X i (take i y)) (amp0 X) := by
    have q : take i (take3 X i y) = -take3 X i (take i y) := by
      have hh (a b c : Axis) : take i (take a (take b (take c y))) =
          -take a (take b (take c (take i y))) := by
        rw [take_take i a,take_take i b,take_take i c]
        simp
      simp only [take3,map_smul,map_sum,hh,smul_neg,Finset.sum_neg_distrib]
    rw [br_flip,coadj,q,br_neg]
  have a := put_eat X i (take i y)
  rw [hy] at a
  rw [oct_br,← sub_eq_iff_eq_add.mpr a,br_sub,coadj,amp0_down,amp1_br,l]
  have hc : take3 X i (eat X (take i y)) = eat X (take3 X i (take i y)) := by
    have move (a b c : Axis) :
        take a (take b (take c (eat X (take i y)))) = eat X (take a (take b (take c (take i y)))) := by
      simp only [eat_take]
    change _ = eatLin X _
    simp only [take3,move,map_smul,map_sum]
    rfl
  rw [hc,← amp_br,br_flip (amp0 X)]
  ring

theorem portion_exact : en (portion X i) = 2*localTerm X i := by
  have e : br (oct0 X) (portion X i) = en (portion X i) := by
    rw [portion_norm,br_flip,portion,coadj,oct0_down]; rfl
  rw [← e]
  exact incident_pair X i _ (by rw [take_portion]; rfl)

theorem incident : en (portion X i) ≤ 6*T X i i*(N X-T X i i) := by
  linarith only [local_sharp X i,portion_exact X i]

end MAAT.Fock
