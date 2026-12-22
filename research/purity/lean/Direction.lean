import Joint
import Free
noncomputable section
namespace Columns
set_option maxHeartbeats 5600000

-- s and t are the two singular pair weights of F^2 / norm(F^2).
-- w is the relative F mass in the first two inner rows.
theorem direction (s t w r : ℝ) (hs : 0 ≤ s) (norm : s^2+t^2=1)
    (ord : t^2 ≤ s^2) (mass : 0.49*s ≤ w)
    (proj : r ≤ t^2*w+s^2*(1-w)) : r ≤ 0.543 := by
  have hi : s ≤ 1 := by nlinarith [sq_nonneg t]
  have lo : 0.7 ≤ s := by nlinarith
  have diff : 0 ≤ 2*s^2-1 := by linarith
  have bound : 2*s^2-1 ≤ 3.4*(s-0.7) := by
    linarith only [lo,mul_nonneg (show 0 ≤ s-0.69 by linarith) (sub_nonneg.mpr hi)]
  have l : r ≤ 0.5+(2*s^2-1)*(0.5-w) := by
    linarith only [proj,congrArg (fun z => z*w) norm]
  linarith only [l,mul_le_mul_of_nonneg_left mass diff,
    mul_le_mul_of_nonneg_right bound (show 0 ≤ 0.5-0.49*s by linarith),
    sq_nonneg (s-0.86),sq_nonneg (s-0.861)]

-- The complementary inner projection of JF interchanges the two pair weights.
theorem rows (s t w l a b u : ℝ)
    (nu : 0 ≤ u) (ns : 0 ≤ s) (nt : 0 ≤ t)
    (L : 0 ≤ l) (H : l ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (aa : a^2 ≤ l*w) (bb : b^2 ≤ (1-l)*(1-w)) (cap : u ≤ t*a+s*b) :
    u^2 ≤ t^2*w+s^2*(1-w) := by
  have cross : a*b ≤ Real.sqrt l * Real.sqrt (1-l) * Real.sqrt w * Real.sqrt (1-w) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt L,Real.sq_sqrt (sub_nonneg.mpr H),
      Real.sq_sqrt w0,Real.sq_sqrt (sub_nonneg.mpr w1)]
    linarith only [mul_le_mul aa bb (sq_nonneg _) (mul_nonneg L w0)]
  have sq := sq_nonneg (t*Real.sqrt (1-l)*Real.sqrt w-s*Real.sqrt l*Real.sqrt (1-w))
  rw [sub_sq,mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt L,Real.sq_sqrt (sub_nonneg.mpr H),
      Real.sq_sqrt w0,Real.sq_sqrt (sub_nonneg.mpr w1)] at sq
  linarith only [sq,pow_le_pow_left₀ nu cap 2,mul_le_mul_of_nonneg_left cross (mul_nonneg ns nt),
    mul_le_mul_of_nonneg_left aa (sq_nonneg t),mul_le_mul_of_nonneg_left bb (sq_nonneg s)]

-- Arbitrary orthogonal projection, with mass c decomposed into x^2 + y^2.
theorem weighted (x y u v p c j R0 h Z : ℝ)
    (hp : 0 ≤ p) (pr : x^2+y^2=c) (tg : u^2+v^2=j)
    (hr : u^2 ≤ R0) (hh : h ≤ x^2) (hz : 0 ≤ Z) (zz : Z ≤ 2*(x*u+y*v)) :
    Z^2 ≤ 4*(j+p*R0)*(c-p/(1+p)*h) := by
  have ua : (1+p)*u^2+v^2 ≤ j+p*R0 := by
    linarith only [tg,mul_le_mul_of_nonneg_left hr hp]
  have xb : x^2+(1+p)*y^2 ≤ (1+p)*c-p*h := by
    linarith only [pr,congrArg (fun t => p*t) pr,mul_le_mul_of_nonneg_left hh hp]
  have n : 0 ≤ j+p*R0 := le_trans (by positivity) ua
  have s := mul_le_mul ua xb (by positivity) n
  apply le_of_mul_le_mul_left _ (show 0 < 1+p by linarith)
  have hc : (1+p)*(c-p/(1+p)*h)=(1+p)*c-p*h := by field_simp
  rw [← mul_assoc (1+p) (4*(j+p*R0)), mul_comm (1+p) (4*(j+p*R0)), mul_assoc (4*(j+p*R0)) (1+p), hc]
  linarith only [s,sq_nonneg (x*v-(1+p)*y*u),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz zz 2) (show 0 ≤ 1+p by linarith)]
#print axioms direction
#print axioms rows
#print axioms weighted
end Columns
