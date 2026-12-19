import MAATSO10.EightResult

/-! Retain the actual projection z in the spectral estimate.
The eighth scalar test alone omits this coupling. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 2000000

theorem reflected_floor {Z : Four} (ha : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    D (r • unitBlade+Z)+4*r^2*(3*|proj Z unitBlade|-2*N Z) ≤ P (r • unitBlade+Z) := by
  obtain ⟨k,hk⟩ := P_split hz
  have pos := hk r 1
  have neg := hk (-3*r) 1
  rw [one_smul] at pos neg
  have hv := P_upper ((-3*r) • unitBlade+Z)
  rw [D_split ha hz] at hv ⊢
  have hz' := proj_bound Z
  unfold s₂ at hz'
  unfold quartCurv at pos neg
  have hD := quartic_five_fourths Z
  linarith only [pos,neg,hv,hD,mul_le_mul_of_nonneg_left hz' (sq_nonneg r),
    mul_le_mul_of_nonneg_left (interior_lower ha) (sq_nonneg r)]

theorem joint_frame {Y : Four} (hy : Nearest 1 Y (X₀ 1)) (h : 4*(Y first)^2 ≤ N Y) :
    11/8*(N Y)^2+4*(Y first)^2*(3*|normalZ Y (X₀ 1)|-2*(N Y-(Y first)^2)) ≤ P Y := by
  let r := Y first
  let Z := Y-r • unitBlade
  have hz : Z first = 0 := by simp [Z,r,unit_single]
  have sum : r • unitBlade+Z = Y := by unfold Z; abel
  have hs := N_split hz r 1
  rw [one_smul,sum,one_pow,one_mul] at hs
  have hq : N Y-r^2 = N Z := by linarith only [hs]
  have he := reflected_floor (Z := Z) (normal hy) hz r
  rw [sum] at he
  have ev : |normalZ Y (X₀ 1)| = |proj Z unitBlade| := by
    rw [normalZ,X₀,one_smul,show dot Y unitBlade = Y first by simp [dot,unit_single,Pi.single_apply]]
    unfold oriented
    split <;> simp [Z,r]
  rw [ev,show N Y-(Y first)^2 = N Z from hq]
  exact (add_le_add_right ((two_spectral_floors hy).1 h) _).trans he

theorem joint_small {X x : Four} (hx : Nearest 1 X x) (h : 4*(dot X x)^2 ≤ N X) :
    11/8*(N X)^2+4*(dot X x)^2*(3*|normalZ X x|-2*(N X-(dot X x)^2)) ≤ P X := by
  obtain ⟨g,m⟩ := hx.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ 1 := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest (by norm_num) hx hg
  rw [he] at hc
  have hh : dot X x = changeAxes g X first := by
    unfold dot
    rw [← change_dot g hg X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  have hz : normalZ (changeAxes g X) (X₀ 1) = normalZ X x := by
    rw [← he,normalZ,normalZ,oC _ hg,
      show dot (changeAxes g X) (changeAxes g x) = dot X x from change_dot g hg X x,
      ← change_scale,← change_sub,proj_invariant hg]
  rw [hh,← oN g hg X] at h
  rw [← hz,hh,← oN g hg X,← oP g hg X]
  exact joint_frame hc h

theorem projected_second {X x : Four} (hx : Nearest 1 X x) (hn : N X = 1)
    (hr : dot X x = 9/20) (hz : |normalZ X x| = 3/4) : 38111/20000 ≤ P X := by
  have h := joint_small hx (by rw [hn,hr]; norm_num)
  rw [hn,hr,hz] at h
  linarith only [h]

theorem projected_obstruction :
    let r : ℝ := 9/20
    let d := Real.sqrt (319/400)
    let z : ℝ := 3/4
    Seven 1 2 (-2) r d z ∧ eighthBound 1 2 r ∧
      11/8+4*r^2*(3*|z|-2*(1-r^2)) ≤ 2 ∧
      Benchmark.a*2+Benchmark.b*(-2)+0.03*(-2)^2 < 0 := by
  let d := Real.sqrt (319/400)
  have old : Seven 1 (17/10) (-2) (9/20) d (3/4) := second_scalar.1
  have hs : d^2 = 319/400 := Real.sq_sqrt (by norm_num)
  dsimp only
  change Seven 1 2 (-2) (9/20) d (3/4) ∧ _
  refine ⟨⟨⟨old.hr,old.hd,old.split,?_,?_,old.cube,?_,?_⟩,old.z_bound,?_⟩,?_,?_,?_⟩ <;>
    norm_num [seventhBound,eighthBound,hs,max_def,Benchmark.a,Benchmark.b]

end MAAT.Cone
