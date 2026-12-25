import TiltScalar

noncomputable section
namespace PairProbe
open FieldHessian Paper16 Purity16 Fock16 Connect Ten Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

def cov (x : Input) (i j : Orb) := joint x i j - t x i * t x j
def cubicD (x : Input) (i j : Orb) :=
  triCharge x i j - 56/27*joint x i j - t x i*h x j - t x j*h x i
def wedgeL (x : Input) (i j : Orb) :=
  CPair.shared (load x) j i - 2*t x i*w x j - 2*t x j*w x i + 4*W x*t x i*t x j
def tiltA (x : Input) (k : ℝ) (i j : Orb) :=
  36*W x*cov x i j - 18*wedgeL x i j -
    4*(9-k)*(cubicD x i j + ∑ l, cov x i l*cov x j l)

theorem cov_h (x : Input) (dg : Diag x) (i : Orb) :
    ∑ j, cov x i j*t x j = h x i := by
  have e : (∑ j, cov x i j*t x j) =
      (∑ j, t x j * joint x i j) - t x i * (∑ j, t x j^2) := by
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold cov;ring
  unfold Diag at dg
  rw [e,corr_h,dg];ring

theorem cov_square (x : Input) (dg : Diag x) (i j : Orb) :
    (∑ l, cov x i l * cov x j l) = (∑ l, joint x i l * joint x j l) -
      t x i*h x j - t x j*h x i - 56/27*t x i*t x j := by
  rw [←cov_h x dg i,←cov_h x dg j,←show (∑ l,t x l^2) = 56/27 from dg]
  simp only [mul_sum,sum_mul,←sum_sub_distrib]
  exact sum_congr rfl fun l _ => by unfold cov;ring

theorem rawA (x : Input) (dg : Diag x) (k : ℝ) (e : Eqns x k) (i j : Orb) :
    tiltA x k i j = -2*mixedCost x k i j -
      4*(9-k)*(∑ l,joint x i l * joint x j l) + 4*penalty x k*t x i*t x j := by
  rw [tiltA,cov_square x dg]
  unfold mixedCost penalty cubicD wedgeL cov
  linarith only [congrArg (fun z => 8*t x i*z) (e j),congrArg (fun z => 8*t x j*z) (e i)]

theorem no_self (x : Input) (k : ℝ) (e : Eqns x k) (i : Orb) :
    mixedCost x k i i = 0 := by
  have r : triCharge x i i = h x i + 56/27*t x i := by
    rw [←corr_h]
    simp [triCharge,tri,joint,CPair.joint,and_comm]
  have u : joint x i i = t x i := by simp [joint,CPair.joint,t,CPair.occ_sum]
  have q : CPair.shared (load x) i i = w x i := by
    simp [CPair.shared,w,CPair.inc,CPair.wt,CPair.test,apply_ite (fun z : ℂ => ‖z‖)]
  rw [mixedCost,q,r,u,penalty]
  linarith only [e i]

theorem tilt_trace (x : Input) (dg : Diag x) (k : ℝ) (e : Eqns x k) :
    (∑ i, tiltA x k i i) =
      36*(56/27)*W x - 4*(9-k)*(2*(∑ i, t x i*h x i) + ∑ i, ∑ j, cov x i j^2) := by
  have r (i : Orb) : tiltA x k i i = 36*W x*t x i^2 -
      4*(9-k)*(2*(t x i*h x i) + ∑ j, cov x i j^2) := by
    simp only [rawA x dg k e,no_self x k e,sq,cov_square x dg,penalty]
    ring
  simp only [r,sum_sub_distrib,sum_add_distrib,←mul_sum]
  unfold Diag at dg
  rw [dg]
  ring

end PairProbe
#check PairProbe.cov_h
#print axioms PairProbe.cov_h
#check PairProbe.cov_square
#print axioms PairProbe.cov_square
#check PairProbe.rawA
#print axioms PairProbe.rawA
#check PairProbe.no_self
#print axioms PairProbe.no_self
#check PairProbe.tilt_trace
#print axioms PairProbe.tilt_trace
