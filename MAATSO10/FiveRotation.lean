import MAATSO10.Occupancy

/-! Every four-form restricted to a five-plane is simple. We only need the
mass estimate, obtained by absorbing the other four entries one at a time. -/
noncomputable section
namespace MAAT.Cone
open scoped Matrix
set_option maxHeartbeats 1500000

lemma align_two (x y : ℝ) :
    ∃ t : ℝ, (Real.cos t*x+Real.sin t*y)^2 = x^2+y^2 := by
  let f : ℝ → ℝ := fun t => Real.cos t*y-Real.sin t*x
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = y := by simp [f]
  have hp : f Real.pi = -y := by simp [f]
  have he : (0:ℝ) ∈ f '' Set.Icc 0 Real.pi := by
    rcases le_total y 0 with h|h
    · apply intermediate_value_Icc Real.pi_pos.le hc.continuousOn
      rw [h0,hp]
      exact ⟨h,by linarith⟩
    · apply intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
      rw [h0,hp]
      exact ⟨by linarith,h⟩
  obtain ⟨t,_,ht⟩ := he
  refine ⟨t,?_⟩
  unfold f at ht
  have hsq := congrArg (fun w : ℝ => w^2) ht
  dsimp only at hsq
  linarith only [hsq,congrArg (fun w : ℝ => w*(x^2+y^2)) (Real.cos_sq_add_sin_sq t)]

lemma fixed_pair {a b j k : Axis} (haj : a ≠ j) (hak : a ≠ k)
    (hbj : b ≠ j) (hbk : b ≠ k) (hjk : j ≠ k) (Y : Four) (t : ℝ) :
    e (changeAxes (plane j k t) Y) a b j k = e Y a b j k := by
  change op (changeAxes _ _) (a,b) (j,k) = _
  rw [change_op]
  change pull (plane j k t) Y (a,b) (j,k) = _
  rw [pull_sum]
  have hj : e Y a b j j = 0 := by linarith only [flip₃ Y a b j j]
  have hk : e Y a b k k = 0 := by linarith only [flip₃ Y a b k k]
  simp [plane,rotCol,haj,hak,hbj,hbk,hjk.symm,Pi.single_apply,add_mul,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,hj,hk,flip₃ Y a b j k]
  linear_combination (e Y a b j k) * Real.cos_sq_add_sin_sq t

lemma absorb {a b c j k : Axis} (haj : a ≠ j) (hak : a ≠ k)
    (hbj : b ≠ j) (hbk : b ≠ k) (hcj : c ≠ j) (hck : c ≠ k)
    (Y : Four) : ∃ t : ℝ, (e (changeAxes (plane j k t) Y) a b c j)^2 =
       (e Y a b c j)^2 + (e Y a b c k)^2 := by
  obtain ⟨t,ht⟩ := align_two (e Y a b c j) (e Y a b c k)
  exact ⟨t,by rw [plane_apply haj hak hbj hbk hcj hck,ht]⟩

lemma entry_sq (Y : Four) (a b c d : Axis) :
    (e Y a b c d)^2 = (pick Y {a,b,c,d})^2 := by
  by_cases h : ({a,b,c,d} : Finset Axis).card = 4
  · rw [e,mul_pow,← Int.cast_pow,sign_unit a b c d h,Int.cast_one,one_mul]
  simp [e,pick,h]

def mass5 (Y : Four) : ℝ :=
  (e Y 0 1 2 3)^2+(e Y 0 1 2 4)^2+(e Y 0 1 3 4)^2+(e Y 0 2 3 4)^2+(e Y 1 2 3 4)^2

lemma mass5_le {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) : mass5 (changeAxes g X) ≤ (X first)^2 := by
  let Y4 := changeAxes g X
  obtain ⟨t3,h3⟩ := absorb (a:=0) (b:=1) (c:=2) (j:=3) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Y4
  let Y3 := changeAxes (plane 3 4 t3) Y4
  have e30 := congrArg (fun u : ℝ => u^2) (fixed_pair (a:=1) (b:=2) (j:=3) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y4 t3)
  have e31 := congrArg (fun u : ℝ => u^2) (fixed_pair (a:=0) (b:=2) (j:=3) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y4 t3)
  have e32 := congrArg (fun u : ℝ => u^2) (fixed_pair (a:=0) (b:=1) (j:=3) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y4 t3)
  have hg3 := ortho_mul _ _ hg (plane_orth 3 4 (by decide) t3)
  obtain ⟨t2,h2⟩ := absorb (a:=0) (b:=1) (c:=3) (j:=2) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Y3
  let Y2 := changeAxes (plane 2 4 t2) Y3
  have e20 := congrArg (fun u : ℝ => u^2) (fixed_pair (a:=1) (b:=3) (j:=2) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y3 t2)
  have e21 := congrArg (fun u : ℝ => u^2) (fixed_pair (a:=0) (b:=3) (j:=2) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y3 t2)
  have hg2 := ortho_mul _ _ hg3 (plane_orth 2 4 (by decide) t2)
  obtain ⟨t1,h1⟩ := absorb (a:=0) (b:=2) (c:=3) (j:=1) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Y2
  let Y1 := changeAxes (plane 1 4 t1) Y2
  have e10 := congrArg (fun u : ℝ => u^2) (fixed_pair (a:=2) (b:=3) (j:=1) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y2 t1)
  have hg1 := ortho_mul _ _ hg2 (plane_orth 1 4 (by decide) t1)
  obtain ⟨t0,h0⟩ := absorb (a:=1) (b:=2) (c:=3) (j:=0) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Y1
  let Y0 := changeAxes (plane 0 4 t0) Y1
  have hg0 := ortho_mul _ _ hg1 (plane_orth 0 4 (by decide) t0)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (max_abs h hg0) 2
  simp only [← change_mul,sq_abs] at hs
  have he : Y0 first = e Y0 0 1 2 3 := by
    rw [e,show sgn4 0 1 2 3 = 1 by decide,Int.cast_one,one_mul,pick,
      dif_pos (show ({0,1,2,3} : Finset Axis).card = 4 by decide)]
    rfl
  change (Y0 first)^2 ≤ _ at hs
  rw [he] at hs
  change mass5 Y4 ≤ _
  unfold mass5
  simp only [entry_sq,Finset.insert_comm] at h3 e30 e31 e32 h2 e20 e21 h1 e10 h0 hs ⊢
  rw [show ({0,1,3,2} : Finset Axis) = {0,1,2,3} by decide] at h2
  rw [show ({0,2,3,1} : Finset Axis) = {0,1,2,3} by decide] at h1
  rw [show ({1,2,3,0} : Finset Axis) = {0,1,2,3} by decide] at h0
  linarith only [h3,e30,e31,e32,h2,e20,e21,h1,e10,h0,hs]

end MAAT.Cone
