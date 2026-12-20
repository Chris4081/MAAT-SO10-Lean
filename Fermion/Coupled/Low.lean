import Coupled.Screen
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


def low (X : Four) : Space := fun s => if deg s=2 then oct0 X s else 0
def ce (X : Four) := br (J2 X) (low X)
def ff (X : Four) := br (K X) (low X)
def onlyTop (w : Coeff) := ∀ i j, i.val < 6 → w i j=0

lemma low_energy (X : Four) : en (low X) = energy2 X := by
  rw [energy2,← oct_norm,Z]
  simp only [en,br,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have h := limit s
  by_cases q : deg s < 2
  · simp [core,band,low,small_oct X s q]
  interval_cases j : deg s <;> norm_num [j,core,band,low]

lemma low_parts (X : Four) : ce X+ff X=energy2 X := by
  have t : J2 X+K X=low X := by funext s; exact (separated X s).symm
  rw [ce,ff,← br_add,t,← en,low_energy]

lemma low_dual (X : Four) :
    ∃ v, skew v ∧ onlyTop v ∧ make v full=low X ∧ norm2 v=energy2 X := by
  have q : direct.level 8 (low X) := by
    change ∑ i, put i (take i (low X)) = _
    funext s
    have a : ∑ i, put i (take i (oct0 X)) = (↑(8:ℕ):ℝ) • oct0 X := oct0_level X
    have b := congrFun a s
    simp only [Finset.sum_apply,put_take_at,Pi.smul_apply,smul_eq_mul] at b ⊢
    by_cases h : deg s = 2
    · simpa only [low,h,if_true] using b
    · simp [low,h]
  have u := duality q (m:=2) rfl
  refine ⟨dual2 (low X),dual_skew _,?_,dual_inverse u,(dual_norm u).trans (low_energy X)⟩
  intro i j h
  have aux : ∀ i j : Axis, i.val<6 → deg ((Finset.univ.erase j).erase i) ≠ 2 := by decide +kernel
  simp only [dual2,put_at,low,aux i j h]
  split_ifs <;> simp_all only [mul_zero]

lemma kill_one (X : Four) {w : Coeff} (hw : skew w) (h : onlyTop w) :
    kill w (eat (F X) full)=0 := by
  have z (i j : Axis) (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) :
      put j (put i (eat (F X) full))=0 := by
    have a (k l : Axis) : e (F X) i j k l = 0 := by
      have aux : ∀ i j : Axis, 6 ≤ i.val → 6 ≤ j.val → i ≠ j →
          ∀ s : Face, i ∈ s → j ∈ s → 2 ≤ deg s := by
        intro u v hu hv uv s a b
        have bit (a : Axis) (ha : 6 ≤ a.val) : a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
          fin_cases a <;> first | decide | norm_num at ha
        rcases bit u hu with rfl|rfl|rfl|rfl <;> rcases bit v hv with rfl|rfl|rfl|rfl <;>
          first | contradiction | simp [deg,hit,a,b] <;> omega
      unfold e pick
      split
      · rename_i h4
        have ij : i ≠ j := by
          intro eq
          subst j
          rw [Finset.insert_eq_of_mem (by simp : i ∈ ({i,k,l} : Face))] at h4
          have a : ({i,k,l} : Face).card ≤ 3 := by
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)
          omega
        have t := aux i j hi hj ij {i,j,k,l} (by simp) (by simp)
        have u : deg {i,j,k,l} ≠ 1 := by omega
        simp [F,Cut.block,u]
      · simp
    rw [dual4_down,tri0_down]
    simp [tri1,tri2,tri3,a,Frame.build]
  have q (i j : Axis) : w i j • put j (put i (eat (F X) full))=0 := by
    by_cases hi : i.val<6
    · rw [h _ _ hi,zero_smul]
    by_cases hj : j.val<6
    · rw [hw,h _ _ hj,neg_zero,zero_smul]
    rw [z i j (by omega) (by omega),smul_zero]
  simp only [kill,rowPut,q,Finset.sum_const_zero,smul_zero]

theorem low_bounds (X : Four) :
    (ce X)^2 ≤ 4*N (C X)*N (E X)*energy2 X ∧ (ff X)^2 ≤ N (F X)^2*energy2 X := by
  constructor
  · have c := br_cs (J2 X) (low X)
    have h : en (J2 X) ≤ 4*N (E X)*N (C X) := by_head X (C X)
    have p := mul_le_mul_of_nonneg_right h (en_pos (low X))
    rw [low_energy] at c p
    unfold ce
    linarith only [c,p]
  · obtain ⟨v,hv,cv,eq,nv⟩ := low_dual X
    have t := make_bound0 hv (kill_one X hv cv)
    rw [← eat_make,eq,nv,dual4_norm] at t
    have k := br_cs (eat (F X) (low X)) (amp0 (F X))
    rw [amp_norm] at k
    change br (oct0 (F X)) (low X)^2 ≤ _
    rw [oct_br]
    linarith only [k,mul_le_mul_of_nonneg_right t (nn (F X))]

end MAAT.Fock.Cap.AB
