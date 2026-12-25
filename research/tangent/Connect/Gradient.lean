import Connect.Differential
import Connect.Bounds

/- The linear term cancels in every real direction in the complex space.
   Two sharp support inequalities at star suffice. No matrix oracle. -/
noncomputable section
namespace Connect
open FieldHessian Paper16 Purity16 Orbit89 Fock16 DeletionFock16
set_option maxHeartbeats 8200000

def ceiling (x : Input) :=
  (9/5)*(N x-8/9*sector 0 x)^2 +
  (8/3)*sector 0 x*(sector 0 x+N x-occ4 x/2+(sector 1 x-sector 3 x)/2) +
  (6*N x-occ4 x)^2/30

theorem upper_support (x : Input) : W x ≤ ceiling x := by
  have t := total_mass first (load x)
  rw [load_norm] at t
  change sector 0 x + sector 1 x + sector 2 x + sector 3 x + sector 4 x = N x at t
  have v : sector 4 x = sector 0 x+N x-occ4 x/2+(sector 1 x-sector 3 x)/2 :=
    by linarith only [t,occ_id x]
  have h := defect_cap _ (load_grade x)
  rw [load_norm,← w_weight] at h
  have b := yang_nonneg _ (shrink_grade (load_grade x))
  have g : 0 ≤ vectorError (load x) := sq_nonneg _
  rw [ceiling,← v]
  unfold sector occ4 N
  linarith only [h,b,g]

theorem star_values :
    N starState = 1 ∧ S starState = 56/27 ∧ W starState = 31/27 ∧
    occ4 starState = 8/3 ∧ sector 0 starState = 1/2 ∧ sector 1 starState = 0 ∧
    sector 3 starState = 0 := by
  obtain ⟨⟨n,p,_,_,_,a,b,_,d,_⟩,q⟩ := star_data
  refine ⟨n,?_,?_,star_occ,a,b,d⟩
  · rw [S_purity,p];norm_num
  · unfold W
    rw [Paper16.identity _ n,p]
    linarith only [q]

theorem support_deriv (h : Input) {n l : ℝ}
    (dn : HasDerivAt (fun t => N (line starState h t)) n 0)
    (dl : HasDerivAt (fun t => occ4 (line starState h t)) l 0) :
    HasDerivAt (fun t => W (line starState h t)) (14/3*n-8/9*l) 0 ∧
    HasDerivAt (fun t => S (line starState h t)) (16/9*n+8/9*l) 0 := by
  obtain ⟨n0,s0,w0,l0,a0,b0,d0⟩ := star_values
  have db := vanishing h 1 b0
  have dd := vanishing h 3 d0
  have da : DifferentiableAt ℝ (fun t => sector 0 (line starState h t)) 0 := mass_diff _ _ _
  have dw := (q_diff (w_quart starState h)).hasDerivAt
  have ds := (q_diff (s_quart starState h)).hasDerivAt
  have su : HasDerivAt (fun t => ceiling (line starState h t)) (14/3*n-8/9*l) 0 := by
    have H := da.hasDerivAt
    have p := (((((dn.sub (H.const_mul (8/9))).pow 2).const_mul (9/5)).add
       ((H.const_mul (8/3)).mul (((H.add dn).sub (dl.div_const 2)).add
       ((db.sub dd).div_const 2)))).add ((((dn.const_mul 6).sub dl).pow 2).div_const 30))
    simp only [Pi.sub_apply,Pi.add_apply,origin,n0,l0,a0,b0,d0] at p
    convert p using 1
    ring
  constructor
  · have m := min_deriv (fun t => sub_nonneg.mpr (upper_support (line starState h t)))
      (by simp only [origin,ceiling,n0,l0,a0,b0,d0,w0];norm_num) (su.sub dw)
    rwa [sub_eq_zero.mp m]
  · have v := ((dn.const_mul (16/9)).add (dl.const_mul (8/9))).sub_const (56/27)
    have m := min_deriv (fun t => sub_nonneg.mpr (diag_support (line starState h t)))
      (by change S (line starState h 0) - (16/9*N (line starState h 0) +
           8/9*occ4 (line starState h 0)-56/27) = 0
          rw [origin,n0,l0,s0];norm_num) (ds.sub v)
    rwa [←sub_eq_zero.mp m]

theorem grad_zero (h : Input) : HasDerivAt (fun t => energy (line starState h t)) 0 0 := by
  have dn := (n_diff starState h).hasDerivAt
  have dl := (occ_diff starState h).hasDerivAt
  obtain ⟨dw,ds⟩ := support_deriv h dn dl
  have g := ((dw.add ds).const_mul 9).sub ((dn.pow 2).const_mul 29)
  simp only [origin,star_values.1] at g
  convert g using 1
  ring
end Connect
#check Connect.upper_support
#print axioms Connect.upper_support
#check Connect.star_values
#print axioms Connect.star_values
#check Connect.support_deriv
#print axioms Connect.support_deriv
#check Connect.grad_zero
#print axioms Connect.grad_zero
