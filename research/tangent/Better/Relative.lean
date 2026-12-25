import Better.Project
import Better.CloudProof

noncomputable section
namespace Better
open Paper16 Purity16 Orbit16 Orbit89 CPair
open scoped InnerProductSpace
set_option maxHeartbeats 6500000

theorem relative_charge {a B E N : ℝ} (pos : 0 ≤ B) (small : B ≤ 0.00702)
    (n : N = 1-8/9*a) (h : E+0.8*(a-1/2)^2 ≤ 0.52*B) :
    E ≤ 0.95*B*N ∧ E ≤ 1.71*B*N^2 := by
  let t := a-1/2
  have eq : N = 5/9-8/9*t := by unfold t;linarith only [n]
  have u : 0.52 ≤ 0.95*N + 113*t^2 := by
    rw [eq]
    linarith only [sq_nonneg (t-0.95*4/(9*113))]
  have v : 0.52 ≤ 1.71*N^2 + 113*t^2 := by
    rw [eq]
    linarith only [sq_nonneg (t-1.71*40/(81*113)),sq_nonneg t]
  have k : E ≤ (0.52-113*t^2)*B := by
    change E+0.8*t^2 ≤ _ at h
    linarith only [h,mul_le_mul_of_nonneg_right small (sq_nonneg t),sq_nonneg t]
  constructor
  · linarith only [k,mul_le_mul_of_nonneg_right u pos]
  · linarith only [k,mul_le_mul_of_nonneg_right v pos]

/-- From a small polar deficit to a relative bound for the deficit
of the wedge square of the *same* masked two-form. -/
theorem square_charge (x : Input) {b : ℝ}
    (cap : (22/3)*error (load x) ≤ b*(‖shrink (load x)‖^2)^2)
    (n : 0 < ‖shrink (load x)‖^2) :
    let w := mask (shrink (load x))
    8/5*(wt w)^2 - ‖make w (make w vac)‖^2 ≤ b*(wt w)^2 := by
  intro w
  let z := shrink (load x)
  let t := make w (make w vac)
  have p := approx_projection (mask_alt z) (shrink_grade (load_grade x)) (mask_pair z)
  have cs : ‖⟪t,z⟫_ℂ‖^2 ≤ ‖t‖^2*‖z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm t z) 2
  have id : 9/5*(‖z‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  change ‖z‖^2 * (8/5*(wt w)^2*‖z‖^2-‖⟪t,z⟫_ℂ‖^2) ≤ 8/5*(wt w)^2*(55/12)*_ at p
  rw [id] at p
  change _ ≤ b*(‖z‖^2)^2 at cap
  change 8/5*(wt w)^2 - ‖t‖^2 ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < ‖z‖^2 from n) 2)
  linarith only [p,mul_le_mul_of_nonneg_left cs (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_left cap (sq_nonneg (wt w))]

theorem scale_model (x : Input) (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hab : 10*b*(4+a^2)^2 ≤ 16*(1-a^2)^2)
    (cap : (22/3)*error (load x) ≤ b*(‖shrink (load x)‖^2)^2)
    (n : 0 < ‖shrink (load x)‖^2) :
    ∃ (U : Matrix10) (r : ℂ), Unitary16.Unitary U ∧
       ‖shrink (load x)‖^2 * ‖shrink (load (Cut16.move U x))-YangOrbit.representative r‖^2 ≤
          (6/(1+a)^2+1)*(55/12)*error (load x) := by
  let y := shrink (load x)
  let w := mask y
  have hw : Alt w := mask_alt y
  obtain ⟨c,h⟩ := approx_weighted hw (shrink_grade (load_grade x)) (mask_pair y)
  obtain ⟨U,d,hu,nd,sw,hd,et,en⟩ := transport x w hw (mask_cross _) c
  have u : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ b*(∑ i, d i^2)^2 := by
    rw [sw,weightedSquare,en]
    exact square_charge x cap n
  obtain ⟨r,dist⟩ := flat_distance_small (shrink (load (Cut16.move U x))) d hd nd c a b ha ha' hab u
  rw [sw,et,en] at dist
  refine ⟨U,r,hu,?_⟩
  have k := mul_le_mul_of_nonneg_left dist (sq_nonneg ‖y‖)
  have id : 9/5*(‖y‖^2)^2 - CPair.wt w = error (load x) := mask_defect _
  rw [id] at h
  have f : 0 ≤ 6/(1+a)^2+1 := by positivity
  change ‖y‖^2 * _ ≤ _
  linarith only [k,mul_le_mul_of_nonneg_left h f]

end Better
#check Better.relative_charge
#print axioms Better.relative_charge
#check Better.square_charge
#print axioms Better.square_charge
#check Better.scale_model
#print axioms Better.scale_model
