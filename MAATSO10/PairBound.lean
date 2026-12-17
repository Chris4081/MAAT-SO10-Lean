import MAATSO10.PairOps
noncomputable section
namespace MAAT.Fock
variable {w : Coeff}

lemma make_bound0 (hw : skew w) {y : Space} (h : kill w y = 0) :
    en (make w y) ≤ norm2 w * en y := by
  have hc := commutator hw y
  rw [h,show en 0 = 0 from br_zero _,zero_add] at hc
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => en_pos _)).trans hc.le

lemma kill_twice (w : Coeff) {x : Space} (hx : holes.level 3 x) : kill w (kill w x) = 0 := by
  have he (i j k l : Axis) : put i (put j (put k (put l x))) = 0 := by
    have hh : holes.level 0 (put j (put k (put l x))) :=
      holes.lower (holes.lower (holes.lower hx l) k) j
    rw [level_top hh,map_smul,put_full,smul_zero]
  simp only [kill,rowPut,map_sum,map_smul,he,smul_zero,Finset.sum_const_zero]

theorem make_bound (hw : skew w) {x : Space} (hx : holes.level 3 x) :
    en (make w x) ≤ 2 * norm2 w * en x := by
  have h : en (kill w x) ≤ norm2 w * en x := by
    rcases (en_pos (kill w x)).eq_or_lt with h|h
    · rw [← h]
      exact mul_nonneg (by unfold norm2; positivity) (en_pos _)
    apply le_of_mul_le_mul_left _ h
    have hcs := br_cs (make w (kill w x)) x
    rw [dual_pair] at hcs
    calc
      _ = br (kill w x) (kill w x)^2 := (pow_two _).symm
      _ ≤ _ := hcs
      _ ≤ norm2 w * en (kill w x) * en x :=
        mul_le_mul_of_nonneg_right (make_bound0 hw (kill_twice w hx)) (en_pos _)
      _ = _ := by ring
  have hp : 0 ≤ ∑ i, en (rowPut w i x) := Finset.sum_nonneg fun _ _ => en_pos _
  linarith only [h,hp,commutator hw x]

def dual2 (x : Space) (i j : Axis) : ℝ := put j (put i x) Finset.univ

lemma dual_skew (x : Space) : skew (dual2 x) := by
  intro i j
  unfold dual2
  rw [put_put j i,Pi.neg_apply]

lemma dual_top {x : Space} (hx : holes.level 2 x) (i j : Axis) :
    put j (put i x) = dual2 x i j • full :=
  level_top (holes.lower (holes.lower hx i) j)

theorem dual_norm {x : Space} (hx : holes.level 2 x) : norm2 (dual2 x) = en x := by
  have hi (i : Axis) : ∑ j, (dual2 x i j)^2 = en (put i x) := by
    have h : (∑ j, en (put j (put i x))) = (↑(1:ℕ):ℝ)*en (put i x) :=
      holes.energy (holes.lower hx i)
    simp only [dual_top hx,en,br_full,Nat.cast_one,one_mul] at h
    simpa only [pow_two] using h
  have h : ∑ i, en (put i x) = (↑(2:ℕ):ℝ)*en x := holes.energy hx
  simp only [norm2,hi,h]
  norm_num

theorem dual_inverse {x : Space} (hx : holes.level 2 x) : make (dual2 x) full = x := by
  have hi (i : Axis) : rowTake (dual2 x) i full = put i x := by
    have h : ∑ j, take j (put j (put i x)) = (↑(1:ℕ):ℝ) • put i x := holes.lower hx i
    simpa only [dual_top hx,map_smul,Nat.cast_one,one_smul] using h
  have h : ∑ i, take i (put i x) = (↑(2:ℕ):ℝ) • x := hx
  simp only [make,hi,h]
  norm_num [smul_smul]

theorem two_holes {x : Space} (hx : direct.level 8 x) :
    ∃ w, skew w ∧ make w full = x ∧ norm2 w = en x := by
  have h := duality hx (m := 2) rfl
  exact ⟨dual2 x,dual_skew x,dual_inverse h,dual_norm h⟩
end MAAT.Fock
