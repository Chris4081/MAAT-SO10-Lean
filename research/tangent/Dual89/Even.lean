import Dual89.Rigidity
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open DeletionFock16
lemma no_rows (x : Space) (d : mass first x 3 = 0) : Blocks16.F x = 0 := by
  rw [Blocks16.mass_F,CF16.mass] at d
  apply Blocks16.B.toBasis.ext
  intro i
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
    ‖Blocks16.F x (Blocks16.B j)‖)).mp d i (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp z)

lemma evenY (x : Space) (hx : grade 4 x) (d : mass first x 3 = 0) :
    Yout x ^ 2 ≤ 4*mass first x 2*mass first x 4 := by
  have f := no_rows x d
  obtain ⟨_,_,_,data,_⟩ := Geom16.transfer x hx
  obtain ⟨_,_,_,u,v,_,_,_,ct,eta,_⟩ := data.mixed
  have z : CFFock16.ff (Blocks16.F x) = 0 := by
    rw [f]
    ext i j
    simp [CFFock16.ff,CF16.jf,CF16.jp]
  have e : Yout x ^ 2 = 4*(VDrop16.eta x)^2 := by
    rw [y_sq,YRows16.physical,z,VDrop16.eta,CFFock16.eta,CFFock16.y,add_zero]
    rw [Real.sq_sqrt (by unfold CF16.sq;positivity),
        Real.sq_sqrt (by unfold CF16.sq;positivity)]
    simp [CF16.sq,LinearMap.smul_apply,mul_pow,←Finset.mul_sum]
    ring
  change u^2+v^2 = mass first x 2 at ct
  change (VDrop16.eta x)^2 ≤ mass first x 4 * u^2 at eta
  rw [e,←ct]
  linarith only [eta,mul_nonneg (FourCut.nonneg x 4) (sq_nonneg v)]

theorem strict_cap (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.584 ≤ occupation x) (hi : occupation x < 8/3) :
    CPair.wt (CPair.coeff x) < cap (occupation x) := by
  by_contra! h
  have env := geometric x hx unit lo hi.le
  obtain ⟨_,_,degree,w,q,_,mc⟩ := four x hx unit
  unfold cap at h env
  have vz : Vout x = 0 := sq_eq_zero_iff.mp (by linarith only [sq_nonneg (Vout x),h,env])
  rw [vz] at q w
  have t := total_mass first x
  rw [unit] at t
  obtain ⟨_,_,_,data,_⟩ := Geom16.transfer x hx
  have eq : 2*mass first x 0+3*mass first x 1+4*mass first x 2+5*mass first x 3+
      6*mass first x 4 = 6-occupation x := by linarith only [t,degree]
  have s : 12*(M x)^2 = (2*mass first x 0+3*mass first x 1+4*mass first x 2+
      5*mass first x 3+6*mass first x 4)^2 := by rw [eq];linarith only [h,mc,w,q]
  obtain ⟨b,d,a,_⟩ := balance data (nonneg x 1) (nonneg x 2) (nonneg x 4)
    (projection x hx) (norm_nonneg _) s
  change mass first x 1 = 0 at b
  change mass first x 3 = 0 at d
  change mass first x 0 = 3*mass first x 4 at a
  have c : mass first x 2 = 3-occupation x := by linarith only [t,degree,b,d,a]
  have e : mass first x 4 = (occupation x-2)/4 := by linarith only [t,degree,b,d,a]
  have y := evenY x hx d
  rw [c,e] at y
  linarith only [y,h,mc,w,pow_pos (sub_pos.mpr hi) 2]

end Dual89
#print axioms Dual89.no_rows
#print axioms Dual89.evenY
#print axioms Dual89.strict_cap
