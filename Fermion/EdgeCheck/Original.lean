import EdgeCheck.CloudLink
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma toRoot {M x k : ℝ} (m : 0 ≤ M) (h : 12*x^2 ≤ k^2*M) (p : 0 ≤ k) :
    12*x ≤ k*Real.sqrt (12*M) := by
  apply le_of_sq_le_sq _ (mul_nonneg p (Real.sqrt_nonneg _))
  rw [mul_pow k,Real.sq_sqrt (by linarith only [m])]
  linarith only [h]

lemma originalM {M a b c d e x y z u v : ℝ} (m : 0 ≤ M)
    (pa : 0≤a) (pc : 0≤c) (pe : 0≤e)
    (pu : 0≤u) (pv : 0≤v) (eb : u^2=b) (ed : v^2=d)
    (sum : a+b+c+d+e=1) (occ : 4*a+3*b+2*c+d=8/3)
    (total : x+y+z=M) (ax0 : x^2 ≤ 4*a*e*M) (mid : 3*z^2 ≤ 4*c^2*M)
    (bf0 : y^2 ≤ 4*0.667*b*d*M) :
    M ≤ 25/27-5/3*u^2-25/9*v^2+3.145*u*v+3*(u^2+v^2)^2 := by
  let r := Real.sqrt (12*M)
  have rr : r^2=12*M := Real.sq_sqrt (by positivity)
  have ur : 0 ≤ r := Real.sqrt_nonneg _
  have x0 : 12*x ≤ (2*a+6*e)*r := toRoot m (by
    linarith only [ax0,mul_nonneg (sq_nonneg (2*a-6*e)) m]) (by positivity)
  have y0 : 12*y ≤ 5.661*u*v*r := toRoot m (by
    rw [← eb,← ed] at bf0
    linarith only [bf0,mul_nonneg (sq_nonneg (u*v)) m]) (by positivity)
  have z0 : 12*z ≤ 4*c*r := toRoot m (by linarith only [mid]) (by positivity)
  let t := 3*u^2+5*v^2-5.661*u*v
  have cap : r ≤ 10/3-t := by
    rcases ur.eq_or_lt with h|h
    · unfold t
      linarith only [pa,pc,pe,sum,occ,eb,ed,h,mul_nonneg pu pv]
    apply le_of_mul_le_mul_right _ h
    have q : 10/3-t=2*a+6*e+4*c+5.661*u*v := by unfold t;linarith only [occ,sum,eb,ed]
    rw [q]
    linarith only [total,x0,y0,z0,rr]
  have low : 0 ≤ t := by unfold t;linarith only [sq_nonneg (u-v),sq_nonneg v,mul_nonneg pu pv]
  have high : t ≤ 6*(u^2+v^2) := by unfold t;linarith only [sq_nonneg v,sq_nonneg u,mul_nonneg pu pv]
  have h := pow_le_pow_left₀ low high 2
  have f := pow_le_pow_left₀ ur cap 2
  unfold t at h f
  linarith only [rr,h,f]

lemma originalG {b c d e f g G : ℝ} (hc : 0.3333 ≤ c)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hd : 0 ≤ d) (tiny : b+d ≤ 1/10000000000)
    (ep : e=1/3-b/4-c/2-3*d/4) (hg : 0 ≤ G)
    (s : f+g=G) (a : f^2 ≤ 4*c*e*G) (t : g^2 ≤ d^2*G) :
    G ≤ 2/9-0.3333*(b+3*d)+0.944*d+d^2 := by
  have gl : G ≤ 4*c*e+2*g := by
    rcases hg.eq_or_lt with h|h
    · rw [← h] at a t s ⊢
      have j : g=0 := sq_eq_zero_iff.mp (by linarith only [t,sq_nonneg g])
      linarith only [j,mul_nonneg (show 0≤c by linarith only [hc]) he]
    apply le_of_mul_le_mul_left _ h
    rw [show f=G-g by linarith only [s]] at a
    linarith only [a,sq_nonneg g]
  have ec : 4*c*e ≤ 2/9-0.3333*(b+3*d) := by
    rw [ep]
    linarith only [sq_nonneg (c-1/3),mul_le_mul_of_nonneg_right hc (show 0≤b+3*d by linarith only [hb,hd])]
  have capG : G ≤ 0.2227 := by
    have p : d^2 ≤ (1/10000000000)^2 := pow_le_pow_left₀ hd (by linarith only [tiny,hb]) 2
    linarith only [t,gl,ec,hb,hd,mul_le_mul_of_nonneg_right p hg,sq_nonneg (g-0.0001)]
  have l0 : g ≤ 0.472*d := by
    by_contra! h
    linarith only [t,mul_pos (sub_pos.mpr h) (show 0<g+0.472*d by linarith only [hd,h]),
      mul_le_mul_of_nonneg_left capG (sq_nonneg d),sq_nonneg d]
  linarith only [gl,ec,l0,sq_nonneg d]

end MAAT.Fock.Cap.AB
