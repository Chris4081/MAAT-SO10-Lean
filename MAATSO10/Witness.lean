import MAATSO10.Coordinates
noncomputable section
namespace MAAT

def XC (v b : ℝ) : Four := (if b < 0 then v / Real.sqrt 14 else -v / Real.sqrt 14) • phi

lemma cayley_energy (hn : N phi = 14) (hc : C phi = 168) (hp : P phi = 588)
    (v a b l : ℝ) :
    V v a b l (XC v b) = v^4*(3*a-12*|b|/Real.sqrt 14) := by
  let r := Real.sqrt 14
  have hr : r ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by unfold r; positivity
  have hs : (v/r)^2 = v^2/14 := by rw [div_pow, hr]
  have ht : (v/r)^3 = v^2/14 * (v/r) := by rw [pow_succ,hs]
  have hf : (v/r)^4 = (v^2/14)^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hs]
  unfold V XC
  rw [N_scale,C_scale,P_scale,hn,hc,hp]
  change l*((if b < 0 then v/r else -v/r)^2*14-v^2)^2 +
    a*((if b < 0 then v/r else -v/r)^4*588) +
    b*v*((if b < 0 then v/r else -v/r)^3*168) = v^4*(3*a-12*|b|/r)
  split_ifs with hb
  · rw [abs_of_neg hb,hs,ht,hf]; ring
  · rw [abs_of_nonneg (not_lt.mp hb),neg_div,neg_sq,show (-(v/r))^4 = (v/r)^4 by ring,
      show (-(v/r))^3 = -(v/r)^3 by ring,hs,ht,hf]; ring

lemma lower_energy {v a b l : ℝ} (h : Conditions v a b l) :
    v^4*(3*a-12*|b|/Real.sqrt 14) < 0 := by
  obtain ⟨hv,ha,_,hb,_⟩ := h
  have hr : 0 < Real.sqrt 14 := by positivity
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [sub_neg,lt_div_iff₀ hr]
  linarith only [(lt_div_iff₀ ha).mp hb]

lemma normal_positive {v a b l : ℝ} (h : Conditions v a b l) :
    0 < 24*a ∧ 0 < 16*a+6*b ∧ 0 < 16*a-6*b ∧ 0 < 8*l := by
  obtain ⟨_,ha,hl,_,hb⟩ := h
  have hh := abs_lt.mp ((div_lt_iff₀ ha).mp hb)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
end MAAT
