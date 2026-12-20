import Purity.Weights

noncomputable section
namespace MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000
variable (X : Four) (i j : Axis) (s : ℝ)

lemma norm_dilation : N (dilate X j s) = N X + (s^2-1)*T X j j := by
  have a := pyth j (amp0 (dilate X j s))
  rw [amp_kept,amp_scaled,en_smul,amp0_down,amp_slice,amp_rest,amp_norm] at a
  linarith

lemma marginal_dilation (h : j ≠ i) :
    T (dilate X j s) i i = T X i i + (s^2-1)*en (put j (tri0 X i)) := by
  have same : en (put j (tri0 X i)) = en (take i (take j (amp0 X))) := by
    have q : ∑ b, ∑ c, en (tri3 X i j b c) = ∑ b, ∑ c, en (amp4 X i j b c) := by
      simp only [tri3,amp4,en,br_full,br_empty]
    simp only [tri2_mass,amp3_mass,one_mul,tri1_mass,amp2_mass] at q
    have hh := take_take i j (amp0 X)
    rw [hh,show ∀ z : Space, en (-z) = en z from fun z => by
      simp [en,br],amp0_down,amp1_down,tri0_down]
    linarith only [q]
  have z (Y : Four) : T Y i i =
      en (take i (put j (amp0 Y))) + en (take i (take j (amp0 Y))) := by
    have p := pyth j (take i (amp0 Y))
    rw [car,if_neg h,zero_sub,take_take j i] at p
    have hh (u : Space) : en (-u) = en u := by simp [en,br]
    rw [hh,hh] at p
    rw [← amp_slice,← amp0_down]
    exact p.symm
  rw [z,z X,amp_kept,amp_scaled,map_smul,en_smul,same]
  ring

lemma portion_dilation (h : j ≠ i) :
    en (portion (dilate X j s) i) = en (portion X i) +
      (s^2-1)*(en (portion X i)-en (put j (portion X i))) := by
  have z (Y : Four) : en (portion Y i) =
      en (take i (put j (oct0 Y))) + en (take i (take j (oct0 Y))) := by
    have p := pyth j (take i (oct0 Y))
    rw [car,if_neg h,zero_sub,take_take j i] at p
    have hh (u : Space) : en (-u) = en u := by simp [en,br]
    rw [hh,hh] at p
    rw [portion_norm,← oct0_down]
    exact p.symm
  have k : en (put j (portion X i)) = en (take i (put j (oct0 X))) := by
    have q := pyth i (put j (portion X i))
    have r : put i (put j (portion X i)) = 0 := by
      rw [put_put i j]
      have e : put i (portion X i) = 0 := by
        funext u; by_cases a : i ∈ u <;> simp [portion,put_at,a]
      rw [e,map_zero,neg_zero]
    rw [r,show en 0 = 0 from br_zero _,zero_add,car',if_neg h.symm,zero_sub,
      take_portion,← oct0_down,car,if_neg h,zero_sub,neg_neg] at q
    exact q.symm
  rw [z,z X,oct_kept,oct_scaled,map_smul,en_smul,k]
  ring

lemma slope_zero {A B : ℝ} (h : ∀ s : ℝ, 0 ≤ (s^2-1)*(A+(s^2-1)*B)) : A = 0 := by
  have pos : ∀ d : ℝ, 0 < 1+d → 0 ≤ d*(A+d*B) := by
    intro d hd
    simpa only [Real.sq_sqrt hd.le,add_sub_cancel_left] using h (Real.sqrt (1+d))
  let C := |A|+|B|+1
  have hc : 0 < C := by unfold C; positivity
  have hh : 0 < 1+(-A/C) := by
    rw [← mul_pos_iff_of_pos_right hc]
    field_simp
    unfold C
    linarith only [le_abs_self A,abs_nonneg B]
  have hj := pos _ hh
  have ha : 0 < C-B := by unfold C; linarith only [le_abs_self B,abs_nonneg A]
  by_contra hb
  have u := mul_pos (sq_pos_of_ne_zero hb) ha
  field_simp at hj
  linarith only [hj,u]

theorem relation (h : j ≠ i) (hn : N X = 1)
    (hp : 0 < T X i i) (hq : T X i i < 1)
    (hs : en (portion X i) = 6*T X i i*(1-T X i i)) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1/4 ∧ T X j j = T X i i + (2-5*T X i i)*z := by
  let t := T X i i
  let v := T X j j
  let u := en (portion X i)
  let r := en (put j (portion X i))
  let p := en (put j (tri0 X i))
  have hu : u = 6*t*(1-t) := hs
  have up : 0 < u := by rw [hu]; dsimp [t]; exact mul_pos (by positivity) (sub_pos.mpr hq)
  have he : u*p = u*t-3*r*t ∧ 4*r ≤ u :=
    local_weights X i j h hp (by rw [hn]; linarith only [hq]) (by rw [hn]; exact hs)
  have e : 6*((1-2*t)*p+t*v)-(u-r) = 0 := by
    apply slope_zero (B:=6*p*(v-p))
    intro a
    have d := incident (dilate X j a) i
    rw [norm_dilation,marginal_dilation _ _ _ _ h,portion_dilation _ _ _ _ h,hn] at d
    dsimp [u,r,p,v,t]
    linarith only [d,hs]
  refine ⟨r/u, div_nonneg (en_pos _) up.le, (div_le_iff₀ up).mpr (by linarith only [he.2]), ?_⟩
  change v = t+(2-5*t)*(r/u)
  have ht : 0 < t := hp
  field_simp
  apply mul_left_cancel₀ (show 6*t ≠ 0 by positivity)
  linear_combination u*e - 6*(1-2*t)*he.1 + (u-r)*hu

end MAAT.Fock.Rigidity
