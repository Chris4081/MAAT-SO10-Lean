import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
noncomputable section
namespace VZero
set_option maxHeartbeats 6500000

-- H² = 4 c²/3 - ||C²||², g² = ce - ||CE||². Z is the variance of C and E alone.
def Cost (Z c e H g : ℝ) : Prop :=
  ∃ q n V : ℝ, q^2=(c-e)^2 ∧ n^2=c*e ∧ Z ≤ 3/4*H^2+V^2 ∧
  0 ≤ V ∧ c*V ≤ q*H+2*n*g

theorem pay (Z c e H g k r : ℝ) (cost : Cost Z c e H g)
    (hc : 0 < c) (hr : 0 ≤ r) (hk : 0 < k-3*r/4)
    (cond : r*((c-e)^2+(k-3*r/4)*c*e) ≤ (k-3*r/4)*c^2) :
    r*Z ≤ k*H^2+4*g^2 := by
  obtain ⟨q,n,V,q2,n2,z,hV,est⟩ := cost
  let B := k-3*r/4
  have Bp : 0 < B := hk
  have C : r*(q^2+B*n^2) ≤ B*c^2 := by rw [q2,n2]; unfold B; linarith only [cond]
  have cs : B*(q*H+2*n*g)^2 ≤ (q^2+B*n^2)*(B*H^2+4*g^2) := by
    linarith only [sq_nonneg (B*n*H-2*q*g)]
  have vv := pow_le_pow_left₀ (mul_nonneg hc.le hV) est 2
  have P := mul_le_mul_of_nonneg_right C
    (add_nonneg (mul_nonneg Bp.le (sq_nonneg H)) (show 0 ≤ 4*g^2 by linarith [sq_nonneg g]))
  have J : r*V^2 ≤ B*H^2+4*g^2 := by
    by_contra! bad
    linarith only [mul_pos (mul_pos Bp (mul_pos hc hc)) (sub_pos.mpr bad),P,
      mul_le_mul_of_nonneg_left cs hr,mul_le_mul_of_nonneg_left vv (mul_nonneg hr Bp.le)]
  unfold B at J
  linarith only [J,mul_le_mul_of_nonneg_left z hr]

-- p = sqrt(3ae), u = sqrt(3)/2 ||C²||.
theorem drop (p u c H k : ℝ) (hp : (k-1)*c ≤ p) (_hu : 0 ≤ u) (hc : 0 ≤ c)
    (hk : 1 ≤ k) (h : H^2=4/3*(c^2-u^2)) :
    4/3*(p+u)^2+k*H^2 ≤ 4/3*(p+c)^2 := by
  have cu : u ≤ c := by
    by_contra! big
    linarith only [h,sq_nonneg H,mul_pos (sub_pos.mpr big) (show 0 < u+c by linarith)]
  have aux := congrArg (fun x : ℝ => k*x) h
  dsimp only at aux
  linarith only [aux,h,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr cu),
      mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (c-u))]

def EvenData (W D c : ℝ) : Prop :=
  ∃ p u H g : ℝ, 0 ≤ c ∧ 0 ≤ u ∧ 0 ≤ p ∧ 0 ≤ 1/3+D/4-c/2 ∧
  p^2=3*(2/3-D/4-c/2)*(1/3+D/4-c/2) ∧ H^2=4/3*(c^2-u^2) ∧
  Cost (8/9*D-5/12*D^2) c (1/3+D/4-c/2) H g ∧
  W ≤ 4/3*(p+u)^2+4*c*(1/3+D/4-c/2)-4*g^2

theorem interval (W D c k r : ℝ) (data : EvenData W D c) (hk : 1 < k) (hr : 0 ≤ r)
    (hkr : 0 < k-3*r/4)
    (che : r=0 ∨ (0 < c ∧ r*((c-(1/3+D/4-c/2))^2+(k-3*r/4)*c*(1/3+D/4-c/2)) ≤ (k-3*r/4)*c^2))
    (cap : 4*k*(2/3-D/4-c/2)*(1/3+D/4-c/2)+
      (k-1)*(4/3*k*c^2+4*c*(1/3+D/4-c/2)-r*(8/9*D-5/12*D^2)-31/27) ≤ 0) :
    W ≤ 31/27 := by
  obtain ⟨p,u,H,g,_,_,_,_,pp,hh,hc,w⟩ := data
  have charge : r*(8/9*D-5/12*D^2) ≤ k*H^2+4*g^2 := by
    rcases che with zz | ⟨pos,tmp⟩
    · rw [zz]
      linarith only [mul_nonneg (show 0 ≤ k by linarith) (sq_nonneg H),sq_nonneg g]
    · exact pay _ _ _ _ _ _ _ hc pos hr hkr tmp
  have step : W+r*(8/9*D-5/12*D^2) ≤ 4/3*((p+u)^2+k*(c^2-u^2))+4*c*(1/3+D/4-c/2) := by
    have Hk := congrArg (fun t : ℝ => k*t) hh
    dsimp only at Hk
    linarith only [Hk,w,charge]
  have v := congrArg (fun t : ℝ => k*t) pp
  dsimp only at v
  by_contra! bad
  linarith only [cap,mul_le_mul_of_nonneg_left step (sub_nonneg.mpr hk.le),v,
    sq_nonneg (p-(k-1)*u),mul_pos (sub_pos.mpr hk) (sub_pos.mpr bad)]

#print axioms pay
#print axioms drop
#print axioms interval
end VZero
