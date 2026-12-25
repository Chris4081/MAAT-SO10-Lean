import Orbit89.Transport

/- The reference has half its squared norm on the top blade. Optimizing
   the final complex scalar before the phase estimate saves a factor 9/5. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16
set_option maxHeartbeats 4200000

theorem compensate (x y : Space) :
    ‖x - y‖^2 + ‖(4:ℝ) • x + y‖^2/4 = 5*‖x‖^2 + (5/4)*‖y‖^2 := by
  rw [norm_sub_sq (𝕜:=ℝ),norm_add_sq (𝕜:=ℝ),real_inner_smul_left,norm_smul]
  norm_num
  ring

theorem correct_scalar (x s : Space) (hx : grade 4 x) (hs : grade 4 s)
    (n : ‖s‖^2 = 1) (m : mass first s 0 = 1/2) :
    ∃ b : ℂ, ‖x-b • s‖^2 ≤ 5*‖shrink x‖^2 := by
  let p := Fields16.amp x
  let a := Fields16.amp s
  have asq : ‖a‖^2 = 1/2 := (Fields16.massA hs).symm.trans m
  have nz : a ≠ 0 := by intro h;rw [h,norm_zero] at asq;norm_num at asq
  let b := ((4:ℂ)/9)*p/a
  have eq : b*a = ((4:ℂ)/9)*p := div_mul_cancel₀ _ nz
  have bn : ‖b • s‖^2 = (32/81)*‖p‖^2 := by
    rw [norm_smul,mul_pow,n,mul_one]
    have h := congrArg (fun w : ℂ => ‖w‖^2) eq
    dsimp only at h
    rw [norm_mul,norm_mul,mul_pow,mul_pow,asq] at h
    norm_num at h
    linarith only [h]
  let r := (4:ℝ) • x + b • s
  have g : grade 4 r := by
    intro u h
    simp [r,hx u h,hs u h]
  have atp : Fields16.amp r = ((40:ℂ)/9)*p := by
    change (4:ℝ) • p + b*a = _
    rw [eq,Complex.real_smul]
    norm_num
    ring
  have lower : (1600/81)*‖p‖^2 ≤ ‖r‖^2 := by
    have q : mass first r 0 ≤ ‖r‖^2 := by
      linarith only [total_mass first r,FourCut.nonneg r 1,FourCut.nonneg r 2,FourCut.nonneg r 3,FourCut.nonneg r 4]
    rw [Fields16.massA g,atp,norm_mul,mul_pow] at q
    norm_num at q
    exact q
  refine ⟨b,?_⟩
  have q : ‖x-b • s‖^2 + ‖r‖^2/4 = 5*‖x‖^2 + 5/4*‖b • s‖^2 := compensate _ _
  rw [shrink_norm,Fields16.massA hx]
  change ‖x-b • s‖^2 ≤ 5*(‖x‖^2 - 8/9*‖p‖^2)
  linarith only [q,bn,lower]

theorem unshrink5 (x : Paper16.Input) (a : ℂ) :
    ∃ c : ℂ, ‖load x - c • load starState‖^2 ≤ 5 * ‖shrink (load x) - YangOrbit.representative a‖^2 := by
  let k := (Real.sqrt (1/18) : ℂ)
  have kn : k ≠ 0 := by
    unfold k
    exact_mod_cast (show Real.sqrt (1/18) ≠ 0 by positivity)
  have e : shrink ((a/k) • load starState) = YangOrbit.representative a := by
    rw [shrink_smul,star_shrink]
    ext s : 1
    change a/k * (if s ∈ YangOrbit.blades then k else 0) =
      (if s ∈ YangOrbit.blades then a else 0)
    split
    · exact div_mul_cancel₀ _ kn
    · rw [mul_zero]
  let y := load x - (a/k) • load starState
  have g : grade 4 y := by
    intro s h
    simp [y,load_grade x s h,load_grade starState s h]
  have sub : shrink y = shrink (load x) - YangOrbit.representative a := by
    rw [← e]
    ext s : 1
    simp only [y,shrink_apply,PiLp.sub_apply]
    split <;> ring
  obtain ⟨n,_,_,_,_,m⟩ := star_data.1
  obtain ⟨b,q⟩ := correct_scalar y _ g (load_grade starState) ((load_norm _).trans n) m.1
  rw [sub] at q
  refine ⟨a/k+b,?_⟩
  rw [add_smul,← sub_sub]
  exact q

end Orbit89
#check Orbit89.compensate
#print axioms Orbit89.compensate
#check Orbit89.correct_scalar
#print axioms Orbit89.correct_scalar
#check Orbit89.unshrink5
#print axioms Orbit89.unshrink5
