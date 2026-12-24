import Global.Four
import Sectors

/-! The three supporting lines of the addendum. The same probe and
the same masses supply every component of the estimate. -/
noncomputable section
namespace FourCut
open Fock16 Purity16 DeletionFock16
set_option maxHeartbeats 5400000

theorem young (x a b r : ℝ) (ra : 0 ≤ a) (rb : 0 ≤ b) (p : 0 < r)
    (h : x^2 ≤ 4*a*b) : x ≤ r*a+(1/r)*b := by
  by_contra! hh
  have pos := mul_nonneg (one_div_pos.mpr p).le rb
  have t := mul_pos (sub_pos.mpr hh)
    (show 0 < x+(r*a+(1/r)*b) by linarith [mul_nonneg p.le ra,pos])
  have e : r*(1/r)=1 := mul_one_div_cancel (ne_of_gt p)
  linarith only [t,h,sq_nonneg (r*a-(1/r)*b),congrArg (fun u : ℝ => u*a*b) e]

theorem support_raw {a b c d e K Lambda m r z y η : ℝ}
    (h : High15.Data a b c d e K Lambda m r z y η)
    (cap : 3*K^2 ≤ 4*c^2)
    (D l τ A B E : ℝ)
    (d0 : 0 < D) (a0 : 0 < A) (b0 : 0 < B) (e0 : 0 < E) (t0 : 0 ≤ τ)
    (aa : A = D-4*l) (bb : B = D-3*l-τ^2/D)
    (ee : E = D-l-1/B) (cond : 1/A+τ^2/B ≤ D)
    (cg : 1.154701+3*τ^2/(2*E) ≤ D-2*l) :
    m+τ*|r+z| ≤ D*(a+b+c+d+e)-l*(4*a+3*b+2*c+d) := by
  obtain ⟨U,R,x,P,Q,u,w,p,q,re,uu,ww,pp,qq,rr,xb,pm,qm,tot⟩ := h.cost
  obtain ⟨ρ,i,j,f,g,eq,hi,_,cc,_,zz⟩ := h.mixed
  have hu : 0 ≤ U := by linarith only [uu,sq_nonneg u]
  have hr : 0 ≤ R := by linarith only [ww,sq_nonneg w]
  have hx : 0 ≤ x := by linarith only [pp,sq_nonneg p]
  have hb : 0 ≤ b := hx.trans xb
  have hc : 0 ≤ c := by linarith only [cc,sq_nonneg f,sq_nonneg g]
  have hd := h.nd
  have qcap : q^2 ≤ b := by linarith only [qq,hx,mul_le_mul_of_nonneg_right h.hi hb]
  have kcap : K ≤ 1.154701*c := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [cap,sq_nonneg c]
  have zcap : z^2 ≤ 4*d*(3/2*c) := by
    apply zz.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have rq : ρ ≤ 1/2 := by
      nlinarith only [eq,sq_nonneg (Lambda-1/2),sq_nonneg (ρ-1/2)]
    have iq : i^2+j^2 ≤ 3/2 := by linarith only [hi,rq]
    have u1 := mul_le_mul_of_nonneg_right iq hc
    rw [← cc] at u1 ⊢
    linarith only [u1,sq_nonneg (i*g-j*f)]
  have splitr : |r+z| ≤ |2*u*p|+|2*w*q|+|z| := by
    have rr' : |r| ≤ |2*u*p+2*w*q| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs,sq_abs]
      linarith only [rr]
    exact (abs_add_le r z).trans (add_le_add (rr'.trans (abs_add_le _ _)) le_rfl)
  have p1 := young P a U A h.na hu a0 pm
  have q1 := young Q (b-x) d B (sub_nonneg.mpr xb) hd b0 (by linarith only [qm])
  have x1 := young (τ*|2*u*p|) x (τ^2*U) B hx (mul_nonneg (sq_nonneg _) hu) b0 (by
    rw [mul_pow,sq_abs,← pp,← uu]
    exact le_of_eq (by ring))
  have y1 := young (τ*|2*w*q|) R (τ^2*b) D hr (by positivity) d0 (by
    rw [mul_pow,sq_abs,← ww]
    linarith only [mul_le_mul_of_nonneg_left qcap
      (show 0 ≤ τ^2*w^2 by positivity)])
  have z1 := young (τ*|z|) d (τ^2*(3/2*c)) E hd (by positivity) e0 (by
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left zcap (sq_nonneg τ)])
  rw [div_eq_mul_inv] at bb
  simp only [div_eq_mul_inv] at cond
  rw [div_eq_mul_inv,mul_inv_rev,show (2:ℝ)⁻¹=1/2 by norm_num] at cg
  simp only [one_div] at p1 q1 x1 y1 z1 ee
  rw [re]
  linarith only [tot,kcap,p1,q1,x1,y1,z1,mul_le_mul_of_nonneg_left splitr t0,
    mul_le_mul_of_nonneg_right cond hu,mul_le_mul_of_nonneg_right cg hc,
    congrArg (fun t : ℝ => t*a) aa,congrArg (fun t : ℝ => t*b) bb,
    congrArg (fun t : ℝ => t*d) ee]

theorem support (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (D l τ A B E : ℝ)
    (d0 : 0 < D) (a0 : 0 < A) (b0 : 0 < B) (e0 : 0 < E) (t0 : 0 ≤ τ)
    (aa : A = D-4*l) (bb : B = D-3*l-τ^2/D)
    (ee : E = D-l-1/B) (cond : 1/A+τ^2/B ≤ D)
    (cg : 1.154701+3*τ^2/(2*E) ≤ D-2*l) :
    M x + τ*Vout x ≤ D - l*occupation x := by
  obtain ⟨J,G,_,h,w⟩ := Geom16.transfer x hx
  have b := support_raw h (projection x hx) D l τ A B E d0 a0 b0 e0 t0 aa bb ee cond cg
  have tv : (VDrop16.r x J+VDrop16.z x J)^2 = vn x := by
    have yy : yn x = VDrop16.y x ^ 2 := YRows16.physical x
    rw [Geom16.W,Geom16.M,TopMap16.top_norm,← yy] at w
    linarith only [w]
  have eq := (four x hx unit).2.2.1
  unfold Geom16.blocks at b
  rw [total_mass,unit,mul_one,← eq,← Real.sqrt_sq_eq_abs,tv] at b
  exact b


theorem line (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) (D l τ : ℝ)
    (d0 : 0 < D) (a0 : 0 < D-4*l) (b0 : 0 < D-3*l-τ^2/D)
    (e0 : 0 < D-l-1/(D-3*l-τ^2/D)) (t0 : 0 ≤ τ)
    (cond : 1/(D-4*l)+τ^2/(D-3*l-τ^2/D) ≤ D)
    (cg : 1.154701+3*τ^2/(2*(D-l-1/(D-3*l-τ^2/D))) ≤ D-2*l) :
    M x + τ*Vout x ≤ D - l*occupation x :=
  support x hx unit D l τ _ _ _ d0 a0 b0 e0 t0 rfl rfl rfl cond cg

def penalty (x : Space) := ∑ i, (1-CPair.occ x (first i))^2

theorem top4 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    DoubleStep.Top4 (CPair.wt (CPair.coeff x)) (occupation x) (penalty x) := by
  obtain ⟨_,_,_,w,q,_,m⟩ := four x hx unit
  have b : (4-occupation x)^2/4 ≤ penalty x := by
    have d := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun _ => (1:ℝ)) (fun i => 1-CPair.occ x (first i))
    simp [Finset.sum_sub_distrib] at d
    unfold occupation penalty
    linarith only [d]
  refine ⟨M x,Vout x,norm_nonneg _,Real.sqrt_nonneg _,?_,?_,m,?_,?_,?_⟩
  · linarith only [q,b,sq_nonneg (Yout x)]
  · linarith only [w,q,b]
  · apply line x hx unit 2.0051825 0.3742464 0.18 <;> norm_num
  · apply line x hx unit 2.1915126 0.4292664 0.27 <;> norm_num
  · apply line x hx unit 2.4176569 0.493454 0.38 <;> norm_num

end FourCut

#print axioms FourCut.top4
