import Purity.Mixed
noncomputable section
namespace MAAT.Fock.Rigidity
set_option maxHeartbeats 2600000
variable {w : Coeff} {x : Space}

lemma lower_two {n : ℕ} (w : Coeff) (hx : holes.level (n+2) x) :
    holes.level n (kill w x) := by
  have he (i j : Axis) : ∑ k, take k (put k (put j (put i x))) =
      (n:ℝ) • (put j (put i x)) := holes.lower (holes.lower hx i) j
  change ∑ k, take k (put k (kill w x)) = _
  unfold kill rowPut
  simp only [map_smul,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Finset.smul_sum,he]
  simp only [smul_smul]
  ring_nf

lemma expand_en (v z : Space) (r : ℝ) :
    en (v-r • z) = en v - 2*r*br v z + r^2*en z := by
  have eq : br (r • z) (r • z) = r^2*en z := en_smul _ _
  rw [en,br_sub,br_flip v (_-_),br_sub,br_flip (_ • _) (_-_),br_sub,eq,
    br_smul,br_flip z v,br_flip v (r • z),br_smul,br_flip z v,← en]
  ring

lemma norm_align (v z : Space) (r : ℝ) (h : en v ≤ r^2 * en z) (e : br v z = r * en z) :
    v = r • z := by
  apply sub_eq_zero.mp
  apply vanishes
  have hh := en_pos (v-r • z)
  rw [expand_en,e] at hh ⊢
  linarith only [hh,h]

lemma row_error {n : ℕ} (w : Coeff) (hx : holes.level (n+2) x) (c : ℝ) :
    ∑ i, en (take i (kill w x) - c • rowPut w i x) =
    (10-n+4*c)*en (kill w x) + c^2 * ∑ i, en (rowPut w i x) := by
  let y := kill w x
  have mass : (∑ k, en (put k y)) = (n:ℝ)*en y := holes.energy (lower_two w hx)
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl fun k _ => pyth k y
  rw [Finset.sum_add_distrib,mass,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 10 by rfl,nsmul_eq_mul] at total
  have ts : ∑ k, term w x k = 2*en y := by
    unfold term
    rw [← br_sum]
    change _ = 2*br (kill w x) (kill w x)
    conv_rhs => rhs; lhs; unfold kill
    rw [br_smul]
    ring
  have tb : ∑ i, br (take i y) (rowPut w i x) = -2 * en y := by
    simp_rw [term_other] at ts
    rw [Finset.sum_neg_distrib] at ts
    simp_rw [br_flip (take _ _) (rowPut _ _ _)]
    dsimp only [y] at *
    linarith only [ts]
  simp only [expand_en,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  dsimp only [y] at *
  norm_num at total
  rw [tb]
  rw [show ∑ i, en (take i (kill w x)) = (10-n:ℝ)*en (kill w x) by linarith only [total]]
  ring

lemma four_cost (hw : skew w) (hx : holes.level 4 x) :
    en (make w x) ≤ norm2 w * en x + en (kill w x)/2 := by
  have h := row_error (n:=2) w hx (-4)
  have p := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => en_pos (take i (kill w x) - (-4:ℝ) • rowPut w i x))
  rw [h] at p
  norm_num at p
  linarith only [p,commutator hw x]

lemma two_cost (hw : skew w) (hx : holes.level 2 x) :
    en (make w x) ≤ norm2 w * en x + 3*en (kill w x)/5 := by
  have h := row_error (n:=0) w hx (-5)
  have p := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => en_pos (take i (kill w x) - (-5:ℝ) • rowPut w i x))
  rw [h] at p
  norm_num at p
  linarith only [p,commutator hw x]

lemma full_norm : en full = 1 := by simpa [en] using br_full 1 1

lemma full_make (hw : skew w) : en (make w full) = norm2 w := by
  have a := commutator hw full
  have e : kill w full = 0 := by simp [kill,rowPut,put_full]
  have r (i : Axis) : rowPut w i full = 0 := by simp [rowPut,put_full]
  simpa only [e,r,full_norm,show en 0 = 0 from br_zero _,mul_one,zero_add,
    Finset.sum_const_zero,add_zero] using a

lemma top_scalar (w : Coeff) (hx : holes.level 2 x) :
    kill w x = br (make w full) x • full := by
  have h := level_top (lower_two (n:=0) w hx)
  have z : br (make w full) x = kill w x Finset.univ := by
    rw [dual_pair]
    simp [br,full,Pi.single_apply]
  rw [z]
  exact h

lemma two_kill (hw : skew w) (hx : holes.level 2 x) :
    en (kill w x) ≤ norm2 w * en x := by
  have a := br_cs (make w full) x
  rw [full_make hw] at a
  rw [top_scalar w hx,en_smul,full_norm,mul_one]
  exact a

end MAAT.Fock.Rigidity
