import BridgeCheck.Distance
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 3200000

/- Target has identical real coefficients along each of the three outer pairs.
   Its six inner coordinates in the complementary real basis are proportional
   to the real means of the input. -/
def target (s : Central) (i : Fin 6) := mean (s i).re / Real.sqrt (3*retained s)
def centralDist (s : Central) :=
  ∑ i, (sq (shift (s i).re (target s i)) + sq (s i).im +
    ∑ j, (sq ((s i).left j) + sq ((s i).right j)))
def outerDist (l : Frame3) (e : ℝ) :=
  let v := Real.sqrt e
  let u := Real.sqrt (1/6)
  ((v*l.x-u)^2+(v*l.y-u)^2+(v*l.z-u)^2)/3
def witnessDist (l : Frame3) (s : Central) (a e o : ℝ) :=
  o+R a (1/2)+outerDist l e+centralDist s

lemma witness_norm (s : Central) (hp : 0 < retained s) :
    ∑ i, 3*(target s i)^2 = 1/3 := by
  simp only [target,div_pow,Real.sq_sqrt (show 0 ≤ 3*retained s by positivity),
    ← mul_div_assoc,← Finset.sum_div]
  change retained s/(3*retained s)=1/3
  field_simp

lemma central_metric (s : Central) (hp : 0 < retained s) :
    centralDist s = mass s - retained s + R (retained s) (1/3) := by
  have q (i : Fin 6) : sq (shift (s i).re (target s i)) + sq (s i).im +
      (∑ j, (sq ((s i).left j) + sq ((s i).right j))) =
      size (s i)+3*(target s i)^2-2*axis (s i).re/Real.sqrt (3*retained s) := by
    simp only [shift,sq,size,axis,mean,target]; ring
  rw [centralDist]
  simp_rw [q]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,witness_norm s hp,← Finset.sum_div,
      ← Finset.mul_sum]
  change mass s+1/3-2*retained s/Real.sqrt (3*retained s) = _
  have top : retained s/Real.sqrt (3*retained s)=Real.sqrt (retained s)*Real.sqrt (1/3) := by
    have n : 0 < Real.sqrt (3*retained s) := Real.sqrt_pos.mpr (by positivity)
    rw [div_eq_iff n.ne',mul_assoc,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3),
       show (1:ℝ)/3*(3*retained s)=retained s by ring,← pow_two,Real.sq_sqrt hp.le]
  rw [mul_div_assoc,top,R,sub_sq,Real.sq_sqrt hp.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
  ring

lemma outer_metric (l : Frame3) (e : ℝ) (he : 0 ≤ e) :
    outerDist l e = R e (1/6)+2*Real.sqrt (e/6)*angle l := by
  have q : Real.sqrt (e/6)=Real.sqrt e*Real.sqrt (1/6) := by
    rw [← Real.sqrt_mul he];congr 1;ring
  simp only [outerDist,q,angle,mean,vec,R,sub_sq,mul_pow,Real.sq_sqrt he,
     Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6)]
  linarith only [congrArg (fun z => e*z) l.unit]

lemma lower_loss {a b d e δ V : ℝ} {l : Frame3} {s : Central}
    (h : Inputs a b (mass s) d e δ V)
    (bound : (a+3*e+2*mass s)^2/3 + 4*mass s*e - V ≤
      4*a*e + 4*(mass s)^2/3 + 4*Real.sqrt (a*e/3)*totalQ l s + 4*e*totalLine l s) :
    0.56*loss l s ≤ V := by
  have j := window h
  have e0 : 0 ≤ e := h.he
  have a0 : 0 ≤ a := h.ha
  have k := Real.sq_sqrt (show 0 ≤ a*e/3 by positivity)
  have z : 0 ≤ Real.sqrt (a*e/3) := Real.sqrt_nonneg _
  have m : 0.56 ≤ 4*Real.sqrt (a*e/3) := by
    by_contra! p
    have v := mul_le_mul j.A j.E (by norm_num) a0
    linarith only [v,k,mul_pos (show 0 < 0.14-Real.sqrt (a*e/3) by linarith)
      (show 0 < 0.14+Real.sqrt (a*e/3) by linarith only [z])]
  have t : 6*Real.sqrt (a*e/3) ≤ a+3*e := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [k,sq_nonneg (a-3*e)]
  obtain ⟨pq,pl,_,_⟩ := signs l s
  unfold loss
  linarith only [bound,mul_le_mul_of_nonneg_right t h.hc,sq_nonneg (a-3*e),
     mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr pq),
     mul_nonneg (sub_nonneg.mpr j.E) (sub_nonneg.mpr pl)]

theorem adapted {a b d e δ V : ℝ} {l : Frame3} {s : Central}
    (h : Inputs a b (mass s) d e δ V)
    (bound : (a+3*e+2*mass s)^2/3 + 4*mass s*e - V ≤
      4*a*e + 4*(mass s)^2/3 + 4*Real.sqrt (a*e/3)*totalQ l s + 4*e*totalLine l s) :
    angle l ≤ 0.014 ∧ (∑ i, 3*(target s i)^2)=1/3 ∧
    witnessDist l s a e (b+d) ≤ 0.60*budget δ (b+d) ∧
    144/145 < (1-witnessDist l s a e (b+d)/2)^2 := by
  have g := lower_loss h bound
  obtain ⟨t,p,_,_⟩ := directed h g
  have hp : 0 < retained s := by linarith only [p]
  have w : witnessDist l s a e (b+d) ≤ 0.60*budget δ (b+d) := by
    rw [witnessDist,outer_metric l e h.he,central_metric s hp]
    have m := distance h g
    unfold proposed at m
    linarith only [m]
  exact ⟨t,witness_norm s hp,w,comparison w h.near⟩
end MAAT.Bridge
#print axioms MAAT.Bridge.witness_norm
#print axioms MAAT.Bridge.central_metric
#print axioms MAAT.Bridge.adapted
