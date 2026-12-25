import New91.Top3

/-! A sharper three-occupation bound. Keep the same masses in both parts
of the energy and support the resulting two-dimensional image by four lines. -/
namespace Spec90.M
set_option maxHeartbeats 3200000

theorem support (a e p r s : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : p^2 ≤ 4*a*e*(r*s)) : p ≤ r*a+s*e := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,sq_nonneg (r*a-s*e)]

theorem sector (a b c e p q t C D k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (tot : a+b+c+e=1) (occ : 2.038 ≤ 3*a+2*b+c)
    (pp : p^2 ≤ 4*a*e) (qq : 3*q^2 ≤ 16*b*c)
    (eq : t=11/10*b+2*c+30/11*e)
    (hD : 0 ≤ D) (A : 0 ≤ C-3*D) (B : 0 ≤ C-2*D-11/10*k)
    (H : 0 ≤ C-D-2*k) (E : 0 ≤ C-30/11*k)
    (ae : 1 ≤ (C-3*D)*(C-30/11*k))
    (bc : 4/3 ≤ (C-2*D-11/10*k)*(C-D-2*k)) :
    p + q ≤ C - D*2.038 - k*t := by
  have x := support a e p _ _ ha he A E (by
    linarith only [pp,mul_nonneg (mul_nonneg ha he) (sub_nonneg.mpr ae)])
  have y := support b c q _ _ hb hc B H (by
    linarith only [qq,mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr bc)])
  rw [eq]
  linarith only [x,y,congrArg (C * ·) tot,mul_le_mul_of_nonneg_left occ hD]

theorem chord (p t u v C k : ℝ)
    (nn : 0 ≤ p) (b : p ≤ C - k*t)
    (lo : u ≤ t) (hi : t ≤ v) (uv : u < v)
    (left : (C-k*u)^2 + u^2/3 < 109/90) (right : (C-k*v)^2 + v^2/3 < 109/90) :
    p^2 + t^2/3 < 109/90 := by
  have h := pow_le_pow_left₀ nn b 2
  have h₁ := mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr hi)
  have aux := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo))
    (show 0 ≤ (v-u)*(k^2+1/3) from mul_nonneg (sub_nonneg.mpr uv.le) (by positivity))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr uv.le)
  rcases lo.eq_or_lt with rfl | l
  · linarith only [mul_lt_mul_of_pos_left left (sub_pos.mpr uv),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr uv.le)]
  linarith only [h₁,mul_lt_mul_of_pos_left right (sub_pos.mpr l),aux,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr uv.le)]

theorem threeScalar (a b c e p q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (tot : a+b+c+e=1) (occ : 2.038 ≤ 3*a+2*b+c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pp : p^2 ≤ 4*a*e) (qq : 3*q^2 ≤ 16*b*c) :
    (p+q)^2+(11/10*b+2*c+30/11*e)^2/3 < 109/90 := by
  let t := 11/10*b+2*c+30/11*e
  have bd := fun C D k => sector a b c e p q t C D k ha hb hc he tot occ pp qq rfl
  have nn := add_nonneg hp hq
  have low : 0 ≤ t := by unfold t; positivity
  have high : t ≤ 1.07 := by unfold t;linarith only [occ,tot,hc,he]
  rcases le_total t 0.95 with l|l
  · apply chord _ _ _ _ _ _ nn (bd 1.785 0.40824 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) low l <;> norm_num
  rcases le_total t 0.965 with m|m
  · apply chord _ _ _ _ _ _ nn (bd 2.61548 0.699441 0.25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) l m <;> norm_num
  rcases le_total t 0.97 with n|n
  · apply chord _ _ _ _ _ _ nn (bd 2.91256 0.802951 0.34 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) m n <;> norm_num
  apply chord _ _ _ _ _ _ nn (bd 3.04434 0.848773 0.38 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) n high <;> norm_num

open Fock16 Purity16 CPair

theorem triple (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1)
    (w : 109/90 ≤ wt (coeff x)) : occ x 0 + occ x 1 + occ x 2 < 2.038 := by
  obtain ⟨a,b,c,e,p,q,ha,hb,hc,he,tot,eq,hp,hq,pp,qq,bnd⟩ :=
    New91.three x hx h (11/10) (by norm_num) (by norm_num)
  rw [eq]
  by_contra! o
  have t := threeScalar _ _ _ _ _ _ ha hb hc he tot o hp hq pp qq
  linarith only [w,t,bnd]

#print axioms triple
end Spec90.M
