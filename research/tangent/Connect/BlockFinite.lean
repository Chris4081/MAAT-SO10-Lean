import FermionGeometry.Paper16
import Mathlib.Topology.Instances.RealVectorSpace

/- A finite test for vanishing on the underlying 420 real coordinates.
   Continuity is used when extending additivity of the polar expression
   to real scalar multiplication. -/
noncomputable section
namespace Connect
open Paper16 Finset
set_option maxHeartbeats 4200000

def axis (i : Fin 210 × Bool) : Input :=
  fun k => if i.1 = k then (if i.2 then Complex.I else 1) else 0

def realCoordinate (x : Input) (i : Fin 210 × Bool) : ℝ :=
  if i.2 then (x i.1).im else (x i.1).re

theorem axis_expansion (x : Input) : ∑ i, realCoordinate x i • axis i = x := by
  funext k
  rw [Fintype.sum_prod_type]
  simp [sum_apply,realCoordinate,axis,sum_add_distrib,Complex.real_smul,add_comm]

theorem additive_test (f : Input → ℝ) (cont : Continuous f)
    (add : ∀ x y, f (x+y) = f x + f y) (basis : ∀ i, f (axis i) = 0) :
    ∀ x, f x = 0 := by
  let L : Input →+ ℝ := AddMonoidHom.mk' f add
  intro x
  have c : Continuous L := cont
  have b : ∀ i, L (axis i) = 0 := basis
  change L x = 0
  rw [← axis_expansion x,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_real_smul L c,b,smul_zero]

def mixTerm (f : Input → ℝ) (x y : Input) := f (x+y)-f x-f y

theorem mixed_add (f : Input → ℝ)
    (pa : ∀ x y, f (x+y)+f (x-y)=2*f x+2*f y) (x y z : Input) :
    mixTerm f (x+y) z = mixTerm f x z + mixTerm f y z := by
  have hz : f 0 = 0 := by
    have e := pa 0 0
    simp only [zero_add,sub_zero] at e
    linarith only [e]
  have h (a b : Input) :
      mixTerm f (a+b) z + mixTerm f (a-b) z = 2*mixTerm f a z := by
    unfold mixTerm
    rw [show a+b+z = a+z+b by abel,show a-b+z = a+z-b by abel]
    linarith only [pa (a+z) b,pa a b]
  have e := h y x
  rw [add_comm y x,show y-x = -(x-y) by abel] at e
  have t := h 0 (x-y)
  simp only [zero_add,zero_sub] at t
  rw [show mixTerm f 0 z = 0 by simp [mixTerm,hz]] at t
  linarith only [t,e,h x y]

theorem finite_zero (f : Input → ℝ)
    (pa : ∀ x y, f (x+y)+f (x-y)=2*f x+2*f y) (cont : Continuous f)
    (points : ∀ i j, f (axis i + axis j) = 0) :
    ∀ x, f x = 0 := by
  have hz : f 0 = 0 := by
    have e := pa 0 0
    simp only [zero_add,sub_zero] at e
    linarith only [e]
  have a (i) : f (axis i) = 0 := by
    have h := pa (axis i) (axis i)
    rw [points,sub_self,hz] at h
    linarith only [h]
  have b (x y : Input) : mixTerm f x y = mixTerm f y x := by
    unfold mixTerm
    rw [add_comm x y]
    ring
  have c (z : Input) : Continuous (fun x => mixTerm f x z) :=
    ((cont.comp (continuous_id.add continuous_const)).sub cont).sub continuous_const
  have h (i) : ∀ x, mixTerm f x (axis i) = 0 :=
    additive_test _ (c _) (fun x y => mixed_add f pa x y _)
      (fun j => by simp [mixTerm,points,a])
  have g (z : Input) : ∀ x, mixTerm f x z = 0 :=
    additive_test _ (c _) (fun x y => mixed_add f pa x y _)
      (fun i => (b _ _).trans (h i z))
  intro x
  have e := g x x
  unfold mixTerm at e
  have k := pa x x
  rw [sub_self,hz] at k
  linarith only [k,e]

end Connect
#check Connect.axis_expansion
#print axioms Connect.axis_expansion
#check Connect.additive_test
#print axioms Connect.additive_test
#check Connect.mixed_add
#print axioms Connect.mixed_add
#check Connect.finite_zero
#print axioms Connect.finite_zero
