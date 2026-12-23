import Mathlib
/-! Product-preserving perturbation at fixed sum. -/
namespace PCT.Profil
open Set

lemma root_between (h : ℝ → ℝ) (hc : Continuous h) {a b : ℝ}
    (hab : a < b) (ha : h a < 0) (hb : 0 < h b) :
    ∃ x ∈ Ioo a b, h x = 0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (h a) (h b) from ⟨ha.le,hb.le⟩)
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, he⟩

lemma vieta (a b c e x y z : ℝ) (hxy : x < y) (hyz : y < z)
    (hx : (x-a)*(x-b)*(x-c)+e*x = 0)
    (hy : (y-a)*(y-b)*(y-c)+e*y = 0)
    (hz : (z-a)*(z-b)*(z-c)+e*z = 0) :
    x+y+z = a+b+c ∧ x*y*z = a*b*c ∧ x*y+x*z+y*z = a*b+a*c+b*c+e := by
  let g (t u : ℝ) := t^2+t*u+u^2-(a+b+c)*(t+u)+a*b+a*c+b*c+e
  have g1 : g x y = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*g x y=0 by unfold g; linear_combination hx - hy)).resolve_left
    exact sub_ne_zero.mpr hxy.ne
  have g2 : g y z = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*g y z=0 by unfold g; linear_combination hy - hz)).resolve_left
    exact sub_ne_zero.mpr hyz.ne
  unfold g at g1 g2
  have hsum : x+y+z = a+b+c := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-z)*(x+y+z-(a+b+c))=0 by linear_combination g1-g2)).resolve_left
    exact sub_ne_zero.mpr (hxy.trans hyz).ne
  have hs : x*y+x*z+y*z = a*b+a*c+b*c+e := by
    linear_combination (x+y)*hsum - g1
  exact ⟨hsum, by linear_combination hx - x^2*hsum + x*hs, hs⟩

theorem triple {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z=a+b+c ∧ x*y*z=a*b*c ∧
      1/a+1/b+1/c < 1/x+1/y+1/z := by
  let d := (b+c)/2
  have hb := ha.trans_le hab
  have hc := hb.trans hbc
  have hbd : b < d := by unfold d; linarith
  have hdc : d < c := by unfold d; linarith
  have hd := hb.trans hbd
  have hf : (d-a)*(d-b)*(d-c)<0 :=
    mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (hab.trans_lt hbd))
      (sub_pos.mpr hbd)) (sub_neg.mpr hdc)
  let e := -((d-a)*(d-b)*(d-c))/(2*d)
  have he : 0 < e := div_pos (neg_pos.mpr hf) (by positivity)
  let h (t : ℝ) := (t-a)*(t-b)*(t-c)+e*t
  have hcont : Continuous h := by unfold h; fun_prop
  have h0 : h 0 < 0 := by unfold h; simpa using mul_pos (mul_pos ha hb) hc
  have h1 : 0 < h a := by simpa [h] using mul_pos he ha
  have h2 : h d < 0 := by
    have eq : h d = (d-a)*(d-b)*(d-c)/2 := by unfold h e; field_simp; ring
    rw [eq]; linarith
  have h3 : 0 < h c := by simpa [h] using mul_pos he hc
  obtain ⟨x,hx,hxe⟩ := root_between h hcont ha h0 h1
  obtain ⟨y,hy,hye⟩ := root_between (fun t => -h t) hcont.neg
    (hab.trans_lt hbd) (neg_neg_of_pos h1) (neg_pos.mpr h2)
  obtain ⟨z,hz,hze⟩ := root_between h hcont hdc h2 h3
  obtain ⟨hs,hp,hq⟩ := vieta a b c e x y z (hx.2.trans hy.1) (hy.2.trans hz.1)
    hxe (neg_eq_zero.mp hye) hze
  have xx := hx.1
  have yy := ha.trans hy.1
  have zz := hd.trans hz.1
  refine ⟨x,y,z,xx,yy,zz,hs,hp,?_⟩
  apply (mul_lt_mul_iff_right₀ (show 0 < a*b*c by positivity)).mp
  calc
    _ = a*b+a*c+b*c := by field_simp; ring
    _ < x*y+x*z+y*z := by linarith
    _ = _ := by rw [← hp]; field_simp; ring
end PCT.Profil
