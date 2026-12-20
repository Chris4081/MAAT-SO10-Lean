import Coupled.Mixed
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

lemma cross_twice (X : Four) {v : Coeff} (cv : cross v) :
    kill v (kill v (eat (Cut.block X 1) full))=0 := by
  have two (i j k l : Axis) (ij : ¬(i.val<6 ↔ j.val<6)) (kl : ¬(k.val<6 ↔ l.val<6)) :
      e (Cut.block X 1) i j k l=0 := by
    have ax (s : Face) (i : Axis) (hi : 6 ≤ i.val) (h : i ∉ s) :
        deg (insert i s) = deg s+1 := by
      fin_cases i <;> norm_num at hi <;>
        simp_all [deg,hit] <;> omega
    unfold e pick
    split
    · rename_i h
      have q : deg {i,j,k,l} ≠ 1 := by
        have h1 : i ∉ ({j,k,l} : Face) := by
          intro h0
          rw [Finset.insert_eq_of_mem h0] at h
          have a : ({j,k,l} : Face).card ≤ 3 := by
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)
          omega
        have h2 : j ∉ ({k,l} : Face) := by
          intro h0
          rw [Finset.insert_eq_of_mem h0] at h
          have a : ({i,k,l} : Face).card ≤ 3 := by
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)
          omega
        have h3 : k ≠ l := by
          intro e; subst l; tauto
        have kl2 : deg {k,l}=1 := by
          by_cases g : k.val<6
          · rw [small_insert _ _ g,show ({l} : Face) = insert l ∅ by simp,ax _ _ (by omega) (by simp)]
            decide
          · rw [ax _ _ (by omega) (by simp [h3]),show ({l} : Face) = insert l ∅ by simp,
              small_insert _ _ (by omega)]
            decide
        by_cases g : i.val<6
        · rw [small_insert _ _ g,ax _ _ (by omega) h2,kl2]; decide
        · rw [ax _ _ (by omega) h1,small_insert _ _ (by omega),kl2];decide
      simp [Cut.block,q]
    · simp
  have q (i j k l : Axis) :
      v k l • (v i j • put l (put k (put j (put i (eat (Cut.block X 1) full)))))=0 := by
    by_cases h : i.val<6 ↔ j.val<6
    · rw [cv _ _ h,zero_smul,smul_zero]
    by_cases a : k.val<6 ↔ l.val<6
    · rw [cv _ _ a,zero_smul]
    rw [dual4_down,tri0_down,tri1_down,tri2_down,tri3,two i j k l h a,zero_smul,smul_zero,smul_zero]
  unfold kill rowPut
  simp only [map_sum,map_smul,Finset.smul_sum]
  simp only [smul_comm (v _ _) (2:ℝ)⁻¹,q,smul_zero,Finset.sum_const_zero]

lemma cross_gain {v : Coeff} (hv : skew v) (cv : cross v) (X : Four) :
    2*en (eat (Cut.block X 1) (make v full)) ≤ 3*norm2 v*massAt X 1 := by
  let x := eat (Cut.block X 1) full
  have h : en (kill v x) ≤ norm2 v * en x := by
    rcases (en_pos (kill v x)).eq_or_lt with a|a
    · rw [← a]; exact mul_nonneg (by unfold norm2; positivity) (en_pos _)
    apply le_of_mul_le_mul_left _ a
    have cs := br_cs (make v (kill v x)) x
    rw [dual_pair] at cs
    have b := mul_le_mul_of_nonneg_right (make_bound0 hv (cross_twice X cv)) (en_pos x)
    change en (make v (kill v x))*en x ≤ norm2 v * en (kill v x)*en x at b
    unfold en at *
    linarith only [cs,b]
  rw [eat_make,massAt,← dual4_norm]
  exact show 2*en (make v x) ≤ 3*norm2 v*en x from by
    linarith only [h,four_cost hv (level4 (Cut.block X 1))]

lemma cf_test (X Y : Four) :
    br (mix (Cut.block X 1) (Cut.block X 2)) (band Y)^2 ≤
      6*massAt X 2*massAt X 1*Z Y := by
  obtain ⟨v,hv,cv,eq,nv⟩ := band_dual Y
  have h := cross_gain hv cv X
  rw [eq,nv] at h
  rw [mix_br,swap (Cut.block X 2),← two_mul,mul_pow]
  have c := br_cs (eat (Cut.block X 1) (band Y)) (amp0 (Cut.block X 2))
  rw [amp_norm] at c
  unfold massAt at *
  linarith only [c,mul_le_mul_of_nonneg_right h (nn (Cut.block X 2))]

theorem cf (X : Four) :
    en (mix (Cut.block X 1) (Cut.block X 2)) ≤ 6*massAt X 2*massAt X 1 := by
  let Y := Cut.block X 1 + Cut.block X 2
  have eq : band Y = mix (Cut.block X 1) (Cut.block X 2) := by
    funext s
    unfold band
    split
    · rename_i h
      unfold Y
      rw [oct_add,Pi.add_apply,Pi.add_apply,
        oct_layer X 1 s (by omega),oct_layer X 2 s (by omega),zero_add,zero_add]
    · rename_i h
      exact (mix_layer X 1 2 s h).symm
  have e := cf_test X Y
  rw [Z,eq,← en] at e
  rcases (en_pos (mix (Cut.block X 1) (Cut.block X 2))).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg (mul_nonneg (by norm_num) (nn _)) (nn _)
  · apply le_of_mul_le_mul_right _ h
    rwa [← pow_two]

end MAAT.Fock.Cap.AB
