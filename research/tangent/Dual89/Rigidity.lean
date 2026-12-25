import Dual89.Envelope
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open DeletionFock16
lemma balance {a b c d e K Lambda m r z y η : ℝ} (h : High15.Data a b c d e K Lambda m r z y η)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e)
    (bound : 3*K^2 ≤ 4*c^2) (m0 : 0 ≤ m) (sat : 12*m^2 = (2*a+3*b+4*c+5*d+6*e)^2) :
    b = 0 ∧ d = 0 ∧ a = 3*e ∧ 3*K^2 = 4*c^2 := by
  obtain ⟨U,R,x,P,Q,u,w,p,q,re,uu,ww,pp,_,_,_,pm,qm,tot⟩ := h.cost
  have a0 := h.na
  have d0 := h.nd
  have rt : (Real.sqrt 12)^2 = 12 := Real.sq_sqrt (by norm_num)
  have ae := mul_nonneg a0 (show 0 ≤ e-U by linarith only [re,ww,sq_nonneg w])
  have dx := mul_nonneg d0 (show 0 ≤ x by linarith only [pp,sq_nonneg p])
  have ap : Real.sqrt 12 * P ≤ 2*a + 6*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    linarith only [pm,ae,sq_nonneg (2*a-6*e)]
  have bq : Real.sqrt 12 * Q ≤ 2.8*b + 4.5*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    linarith only [qm,dx,sq_nonneg (2.8*b-4.5*d),mul_nonneg b0 d0]
  have ck : Real.sqrt 12 * K ≤ 4*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt]
    linarith only [bound]
  have lower : 2*a+3*b+4*c+5*d+6*e ≤ Real.sqrt 12*(P+Q+K) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left tot (Real.sqrt_nonneg 12))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rt,sat]
  have pe : Real.sqrt 12 * P = 2*a+6*e := by linarith only [ap,bq,ck,lower,b0,d0]
  have ke : Real.sqrt 12 * K = 4*c := by linarith only [ap,bq,ck,lower,b0,d0]
  have p2 := congrArg (fun w : ℝ => w^2) pe
  have k2 := congrArg (fun w : ℝ => w^2) ke
  dsimp only at p2 k2
  rw [mul_pow,rt] at p2 k2
  refine ⟨by linarith only [ap,bq,ck,lower,b0,d0],by linarith only [ap,bq,ck,lower,b0,d0],?_,?_⟩
  · have f : (a-3*e)^2 ≤ 0 := by linarith only [p2,pm,ae]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm f (sq_nonneg _)))
  · linarith only [k2]

def profile (x : Space) : Prop :=
  mass first x 0 = 1/2 ∧ mass first x 1 = 0 ∧ mass first x 2 = 1/3 ∧
  mass first x 3 = 0 ∧ mass first x 4 = 1/6 ∧
  (M x)^2 = 25/27 ∧ Vout x = 0 ∧ (Yout x)^2 = 2/9 ∧ (Geom16.K x)^2 = 4/27

theorem rigid (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) (l : occupation x = 8/3)
    (val : 31/27 ≤ CPair.wt (CPair.coeff x)) : profile x := by
  obtain ⟨_,_,degree,w,q,_,mc⟩ := four x hx unit
  have env := geometric x hx unit (by rw [l];norm_num) l.le
  rw [l] at q mc env degree
  unfold cap at env
  have vz : Vout x = 0 := sq_eq_zero_iff.mp (by linarith only [sq_nonneg (Vout x),val,env])
  rw [vz] at q w
  have m : (M x)^2 = 25/27 := by linarith only [val,mc,w,q]
  have y : (Yout x)^2 = 2/9 := by linarith only [val,mc,w,q]
  have t := total_mass first x
  rw [unit] at t
  obtain ⟨_,_,_,data,_⟩ := Geom16.transfer x hx
  have eq : 2*mass first x 0+3*mass first x 1+4*mass first x 2+5*mass first x 3+
      6*mass first x 4 = 10/3 := by linarith only [t,degree]
  have s : 12*(M x)^2 = (2*mass first x 0+3*mass first x 1+4*mass first x 2+
      5*mass first x 3+6*mass first x 4)^2 := by rw [m,eq];norm_num
  obtain ⟨b,d,a,k⟩ := balance data (nonneg x 1) (nonneg x 2) (nonneg x 4)
    (projection x hx) (norm_nonneg _) s
  change mass first x 1 = 0 at b
  change mass first x 3 = 0 at d
  change mass first x 0 = 3*mass first x 4 at a
  change 3*(Geom16.K x)^2 = 4*(mass first x 2)^2 at k
  have c : mass first x 2 = 1/3 := by linarith only [t,degree,b,d,a]
  rw [c] at k
  exact ⟨by linarith only [t,degree,b,d,a],b,c,d,by linarith only [t,degree,b,d,a],
    m,vz,y,by linarith only [k]⟩

end Dual89
#print axioms Dual89.balance
#print axioms Dual89.rigid
