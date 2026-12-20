import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Upper96
set_option maxHeartbeats 3000000
-- S = tr T². Each active blade has weight S in the singular case.
theorem singular (S x y : ℝ) (s : S=56/27) (left : x=S) (right : y=S)
    (disjoint : x+y ≤ 4) : False := by linarith

-- λ for stationary W + λ S at fixed N. V = variance of the blade weights.
theorem multiplier (S W L V μ : ℝ) (s : S=56/27) (pos : 0 < W)
    (v : 0 < V) (l : L ≤ 4*W) (stationary : L-2*S*W+2*μ*V=0) :
    0 < μ ∧ 2/27*W ≤ μ*V := by
  rw [s] at stationary
  have p : 2/27*W ≤ μ*V := by linarith
  constructor
  · by_contra ht
    linarith only [p,pos,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) v.le]
  · exact p

-- D(s) = d0 + s*d1 + s²*d2, W(s)=w0+s*w, where the orbital is scaled by √s.
theorem scale (d0 d1 d2 w0 w W t : ℝ)
    (d : d0+d1+d2=52/27) (decomp : W=w0+w)
    (erased : 2*w0 ≤ d0) (three : d2 ≤ 2*t^2)
    (scaled : 4*(w0+3/2*w) ≤ 3*(d0+3/2*d1+9/4*d2))
    (contraction : w ≤ 6*t*(1-t)) :
    7*W ≤ 26/3+6*t-3/2*t^2 := by linarith


theorem interval (W t : ℝ) (claim : 38/27 ≤ W)
    (low : 7*W ≤ 26/3+6*t-3/2*t^2)
    (high : W ≤ 6*t*(1-t)+(1-t)^2) :
    0.208 < t ∧ t < 0.681 := by
  constructor
  · by_contra ht
    linarith only [claim,low,le_of_not_gt ht,sq_nonneg (t-0.208)]
  · by_contra ht
    linarith only [claim,high,le_of_not_gt ht,sq_nonneg (t-0.681)]

-- A,B,C,D,E squared masses for 4,3,2,1,0 indices in the top four.
-- x,y,z = norms of the three contributions to the top-four sector.
theorem sector (k a b c d e x y z L M : ℝ)
    (k2 : k^2=12) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (n : a+b+c+d+e=1) (l : L=4*a+3*b+2*c+d)
    (hx : x^2 ≤ 4*a*e) (hy : y^2 ≤ 4*b*d) (hz : 3*z^2 ≤ 4*c^2)
    (hm : M ≤ (x+y+z)^2) : 12*M ≤ (6-L)^2 := by
  have p : 12*x^2 ≤ (2*a+6*e)^2 := by linarith only [hx,sq_nonneg (2*a-6*e)]
  have q : 12*y^2 ≤ (3*b+5*d)^2 := by linarith only [hy,sq_nonneg (3*b-5*d),mul_nonneg hb hd]
  have r : 12*z^2 ≤ (4*c)^2 := by linarith only [hz]
  have lin : ∀ u v : ℝ, 0 ≤ v → 12*u^2 ≤ v^2 → |k*u| ≤ v := by
    intro u v hv hh
    have hu : |k*u|^2 ≤ v^2 := by rw [sq_abs,mul_pow,k2];exact hh
    nlinarith [abs_nonneg (k*u)]
  have b1 := abs_le.mp (lin x (2*a+6*e) (by linarith) p)
  have b2 := abs_le.mp (lin y (3*b+5*d) (by linarith) q)
  have b3 := abs_le.mp (lin z (4*c) (by linarith) r)
  have bl : 0 ≤ 6-L-k*(x+y+z) := by linarith
  have br : 0 ≤ 6-L+k*(x+y+z) := by linarith
  have ab := mul_nonneg bl br
  have mul := congrArg (fun t => t*(x+y+z)^2) k2
  linarith only [ab,mul,hm]

theorem global96 (W p M a b c d e f g h i j : ℝ)
    (ord : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g ∧ g ≥ h ∧ h ≥ i ∧ i ≥ j)
    (sum : a+b+c+d+e+f+g+h+i+j=4) (pur : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27)
    (conv : W=2-32*(7/54)+36*p)
    (unionBound : W-M ≤ (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2)
    (upper : 12*M ≤ (6-(a+b+c+d))^2)
    (ha : 7*W ≤ 26/3+6*a-3/2*a^2 ∧ W ≤ 6*a*(1-a)+(1-a)^2)
    (hj : 7*W ≤ 26/3+6*j-3/2*j^2 ∧ W ≤ 6*j*(1-j)+(1-j)^2)
    : p < 96/972 := by
  by_contra hn
  have claim : 38/27 ≤ W := by linarith only [conv,le_of_not_gt hn]
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  have hh := (interval W a claim ha.1 ha.2).2
  have ll := (interval W j claim hj.1 hj.2).1
  have big : 2.65 < a+b+c+d := by
    by_contra hm
    have small := le_of_not_gt hm
    have r1 := mul_nonneg (sub_nonneg.mpr o1) (show 0 ≤ (0.681)-(a) by linarith)
    have r2 := mul_nonneg (sub_nonneg.mpr o2) (show 0 ≤ (0.681+0.681)-(a+b) by linarith)
    have r3 := mul_nonneg (sub_nonneg.mpr o3) (show 0 ≤ (0.681+0.681+0.681)-(a+b+c) by linarith)
    have r4 := mul_nonneg (sub_nonneg.mpr o4) (show 0 ≤ (0.681+0.681+0.681+0.607)-(a+b+c+d) by linarith)
    have r5 := mul_nonneg (sub_nonneg.mpr o5) (show 0 ≤ (0.681+0.681+0.681+0.607+0.31)-(a+b+c+d+e) by linarith)
    have r6 := mul_nonneg (sub_nonneg.mpr o6) (show 0 ≤ (0.681+0.681+0.681+0.607+0.31+0.208)-(a+b+c+d+e+f) by linarith)
    have r7 := mul_nonneg (sub_nonneg.mpr o7) (show 0 ≤ (0.681+0.681+0.681+0.607+0.31+0.208+0.208)-(a+b+c+d+e+f+g) by linarith)
    have r8 := mul_nonneg (sub_nonneg.mpr o8) (show 0 ≤ (0.681+0.681+0.681+0.607+0.31+0.208+0.208+0.208)-(a+b+c+d+e+f+g+h) by linarith)
    have r9 := mul_nonneg (sub_nonneg.mpr o9) (show 0 ≤ (0.681+0.681+0.681+0.607+0.31+0.208+0.208+0.208+0.208)-(a+b+c+d+e+f+g+h+i) by linarith)
    have last := congrArg (fun x : ℝ => j*x) sum
    have dot : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2 ≤ a*0.681+b*0.681+c*0.681+d*0.607+e*0.31+f*0.208+g*0.208+h*0.208+i*0.208+j*0.208 := by
      linarith only [last,r1,r2,r3,r4,r5,r6,r7,r8,r9]
    linarith only [dot,pur,sq_nonneg (a-0.681),sq_nonneg (b-0.681),sq_nonneg (c-0.681),sq_nonneg (d-0.607),sq_nonneg (e-0.31),sq_nonneg (f-0.208),sq_nonneg (g-0.208),sq_nonneg (h-0.208),sq_nonneg (i-0.208),sq_nonneg (j-0.208)]
  have tail : (4-(a+b+c+d))^2 ≤ 6*(e^2+f^2+g^2+h^2+i^2+j^2) := by
    have su : 4-(a+b+c+d)=e+f+g+h+i+j := by linarith only [sum]
    rw [su]
    linarith only [sq_nonneg (e-f),sq_nonneg (e-g),sq_nonneg (e-h),sq_nonneg (e-i),sq_nonneg (e-j),sq_nonneg (f-g),sq_nonneg (f-h),sq_nonneg (f-i),sq_nonneg (f-j),sq_nonneg (g-h),sq_nonneg (g-i),sq_nonneg (g-j),sq_nonneg (h-i),sq_nonneg (h-j),sq_nonneg (i-j)]
  linarith only [claim,big,tail,unionBound,pur,upper,sq_nonneg (a+b+c+d-2.65)]
#print axioms singular
#print axioms multiplier
#print axioms scale
#print axioms interval
#print axioms sector
#print axioms global96
end Upper96
