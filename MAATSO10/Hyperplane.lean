import MAATSO10.WedgeHodge

/-! Remove one axis before summing the incident masses.
The dual of an eight-form supported in a hyperplane has one free index.
This gives a dimension-sensitive improvement even for a small nonzero eigenvalue. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 2600000
variable (X : Four) (i j : Axis)

lemma missing_bound {y : Space} (hl : holes.level 2 y) (hm : take j y = 0) :
    en (take3 X i y) ≤ en y * T X i i := by
  obtain ⟨w,hw,hn⟩ := one_hole (holes.lower hl j)
  simp only [holes] at hw hn
  have he : take j (put j y) = y := by rw [car',if_pos rfl,hm,map_zero,sub_zero]
  have hx : take3 X i y = -rowTake w 0 (take j (tri0 X i)) := by
    conv_lhs => rw [← he,← hw]
    have move (a b c k : Axis) :
        take a (take b (take c (take j (take k full)))) =
        -take k (take j (take a (take b (take c full)))) := by
      simp only [take_take j k,take_take c k,take_take b k,take_take a k,
        take_take c j,take_take b j,take_take a j,map_neg,neg_neg]
    let op : Op := {
      toFun := take3 X i
      map_add' := by intros; simp [take3,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [take3,map_smul,RingHom.id_apply,Finset.smul_sum,smul_smul,mul_comm,mul_assoc] }
    have key (k : Axis) : op (take j (take k full)) = -take k (take j (tri0 X i)) := by
      change take3 X i _ = _
      rw [← take3_full]
      simp only [take3,map_sum,map_smul,move,smul_neg,Finset.sum_neg_distrib]
    change op _ = _
    simp only [rowTake,map_sum,map_smul,key,smul_neg,Finset.sum_neg_distrib]
  have hp := pyth j y
  rw [hm,show en 0 = 0 from br_zero _,add_zero] at hp
  have hh := row_pyth w 0 (take j (tri0 X i))
  rw [hn,hp] at hh
  have he' : en (take j (tri0 X i)) ≤ T X i i := by
    linarith only [tri_norm X i,pyth j (tri0 X i),en_pos (put j (tri0 X i))]
  rw [hx,show ∀ z, en (-z) = en z by intro z; simp [en,br]]
  linarith only [hh,en_pos (rowPut w 0 (take j (tri0 X i))),
    mul_le_mul_of_nonneg_left he' (en_pos y)]

def absent (x : Space) (j : Axis) := take j (put j x)

lemma absent_level : direct.level 8 (absent (oct0 X) j) := by
  have a : ∑ k, put k (take k (oct0 X)) = (↑(8:ℕ):ℝ) • oct0 X := oct0_level X
  change ∑ k, put k (take k (absent (oct0 X) j)) = _
  funext s
  have h := congrFun a s
  simp only [Finset.sum_apply,occupation,Pi.smul_apply,smul_eq_mul] at h ⊢
  unfold absent
  rw [take_put_at]
  split <;> simp [h]

lemma submass :
    en (take i (absent (oct0 X) j)) ≤
      4*T X i i*(N X-T X i i) - (if i=j then 4*T X i i*(N X-T X i i) else 0) := by
  let A := absent (oct0 X) j
  let y := put i (take i A)
  have miss : take j A = 0 := by
    funext s; by_cases h : j ∈ s <;> simp [A,absent,take_at,h]
  by_cases hij : i=j
  · subst i
    rw [if_pos rfl,sub_self]
    change en (take j A) ≤ 0
    rw [miss,en,br_zero]
  rw [if_neg hij,sub_zero]
  have hi : direct.level 7 (take i A) := direct.lower (absent_level X j) i
  have hl : holes.level 2 y := holes.lower (duality hi (m := 3) rfl) i
  have hm : take j y = 0 := by
    rw [show y = put i (take i A) from rfl,car',if_neg (Ne.symm hij),
      take_take j i,miss,map_zero,neg_zero,map_zero,sub_zero]
  have hy : put i (take i y) = y := by
    funext s; rw [put_take_at]; split
    · rfl
    · simp [y,put_at, *]
  have hh : en (take i A) = en y := by
    have q := pyth i (take i A)
    have z : take i (take i A) = 0 := by
      funext s; by_cases h : i ∈ s <;> simp [take_at,h]
    rw [z,show en 0 = 0 from br_zero _,add_zero] at q
    exact q.symm
  have hb : br (oct0 X) y = en y := by
    simp only [y,A,absent,en,br,put_take_at,take_put_at]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> ring
  change en (take i A) ≤ _
  rw [hh]
  have ht : 0 ≤ T X i i := by rw [← tri_norm]; exact en_pos _
  have hn : 0 ≤ N X - T X i i := by rw [← amp_rest]; exact en_pos _
  rcases (en_pos y).eq_or_lt with h|h
  · rw [← h]; positivity
  have he := incident_pair X i y hy
  rw [hb] at he
  have hs := br_cs (take3 X i y) (put i (amp0 X))
  rw [amp_rest] at hs
  have b := hs.trans (mul_le_mul_of_nonneg_right (missing_bound X i j hl hm) hn)
  apply le_of_mul_le_mul_left _ h
  linarith only [b,congrArg (fun z : ℝ => z^2) he]

theorem codimension :
    8*(wedgeSq X-en (portion X j)) ≤ 4*(∑ i, T X i i*(N X-T X i i)) -
      4*T X j j*(N X-T X j j) := by
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => submass X i j
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at a
  have b : ∑ i, en (take i (absent (oct0 X) j)) =
      (↑(8:ℕ):ℝ) * en (absent (oct0 X) j) := direct.energy (absent_level X j)
  have h : en (absent (oct0 X) j) = en (put j (oct0 X)) := by
    have q := pyth j (put j (oct0 X))
    have z : put j (put j (oct0 X)) = 0 := by
      funext s; by_cases hj : j ∈ s <;> simp [put_at,hj]
    rw [z,show en 0 = 0 from br_zero _,zero_add] at q
    exact q
  rw [b,h,slice_complement] at a
  norm_num at a
  simpa only [Finset.mul_sum,mul_assoc] using a

end MAAT.Fock
