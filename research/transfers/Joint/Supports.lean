import Joint.Dual

/-! Young's block estimate adapted from Support91.support. This version
uses the common two-component mass splitting of BFProj.Common. -/
noncomputable section
namespace Joint91
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4400000

theorem support (m v L D l τ A B E σ : ℝ) (data : Data m v L)
    (d0 : 0 < D) (a0 : 0 < A) (b0 : 0 < B) (e0 : 0 < E) (t0 : 0 ≤ τ)
    (aa : A = D-4*l) (bb : B = D-3*l-τ^2/D)
    (ee : E = D-l-1/B) (ss : σ=τ^2/E) (cond : 1/A+τ^2/B ≤ D)
    (cg : ∀ q g, Common q g → q+σ*g^2 ≤ D-2*l) :
    m+τ*v ≤ D-l*L := by
  obtain ⟨a,b,c,d,U,R,h,q,g,P,Q,X,Y,Z,ha,hb,hc,hd,hu,hr,hh,hb',total,degree,
    common,p,qh,x,y,z,mm,vv⟩ := data
  have pp := FourCut.young _ _ _ A ha hu a0 p
  have qq := FourCut.young _ _ _ B hh hd b0 (show Q^2 ≤ 4*h*d by linarith only [qh])
  have xx := FourCut.young _ _ _ B (sub_nonneg.mpr hb') (mul_nonneg (sq_nonneg τ) hu) b0
    (show (τ*X)^2 ≤ 4*(b-h)*(τ^2*U) by linarith only [mul_le_mul_of_nonneg_left x (sq_nonneg τ)])
  have yy := FourCut.young _ _ _ D hr (mul_nonneg (sq_nonneg τ) hb) d0
    (show (τ*Y)^2 ≤ 4*R*(τ^2*b) by linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg τ)])
  have zz := FourCut.young _ _ _ E hd (mul_nonneg (mul_nonneg (sq_nonneg τ) hc) (sq_nonneg g)) e0
    (show (τ*Z)^2 ≤ 4*d*(τ^2*c*g^2) by linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg τ)])
  rw [div_eq_mul_inv] at bb ss
  rw [one_div] at ee
  rw [one_div, div_eq_mul_inv] at cond
  simp only [one_div] at pp qq xx yy zz
  linarith only [pp,qq,xx,yy,zz,mm,mul_le_mul_of_nonneg_left vv t0,
    mul_le_mul_of_nonneg_right cond hu,mul_le_mul_of_nonneg_right (cg q g common) hc,
    congrArg (fun t : ℝ => t*a) aa,congrArg (fun t : ℝ => t*b) bb,
    congrArg (fun t : ℝ => t*d) ee,congrArg (fun t : ℝ => t*c*g^2) ss,
    congrArg (fun t : ℝ => D*t) total,congrArg (fun t : ℝ => l*t) degree]

theorem line1 (m v L : ℝ) (data : Data m v L) :
    m+0.18*v ≤ 1.869-0.329*L := by
  apply support m v L 1.869 0.329 0.18 (553/1000) (269343/311500) (5164411/13467150) (21816783/258220550) data <;> try norm_num
  intro q g h
  linarith only [common1 q g h,sq_nonneg g]

theorem line2 (m v L : ℝ) (data : Data m v L) :
    m+0.33*v ≤ 2.15-0.41*L := by
  apply support m v L 2.15 0.41 0.33 (51/100) (18691/21500) (551117/934550) (20354499/110223400) data <;> try norm_num
  intro q g h
  linarith only [common2 q g h,sq_nonneg g]

theorem close (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.584 ≤ occupation x) (d : Data (M x) (Vout x) (occupation x)) :
    CPair.wt (CPair.coeff x) < 497/400 := by
  obtain ⟨hl,_,_,w,q,_,mz⟩ := four x hx unit
  have hm : 0 ≤ M x := norm_nonneg _
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have hi : Vout x ≤ 0.71 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hp,q,sq_nonneg (Yout x)]
  rcases le_or_gt (Vout x) 0.18 with h1|h1
  · have v := pow_le_pow_left₀ (show 0 ≤ Vout x from Real.sqrt_nonneg _) h1 2
    have r := pow_le_pow_left₀ (show 0 ≤ 6-occupation x by linarith only [hl])
      (sub_le_sub_left lo 6) 2
    linarith only [hp,w,q,mz,v,r]
  rcases le_or_gt (Vout x) 0.47 with h2|h2
  · have e := pow_le_pow_left₀ hm (show M x ≤ 1.869-0.329*2.584-0.18*Vout x by
      linarith only [line1 _ _ _ d,lo]) 2
    linarith only [hp,w,q,e,h1,h2,mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2)]
  have e := pow_le_pow_left₀ hm (show M x ≤ 2.15-0.41*2.584-0.33*Vout x by
    linarith only [line2 _ _ _ d,lo]) 2
  linarith only [hp,w,q,e,h2,hi,mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr hi)]

end Joint91
#print axioms Joint91.support
#print axioms Joint91.line1
#print axioms Joint91.line2
#print axioms Joint91.close
