import MAATSO10.CloudTenth
import MAATSO10.Tenth
import MAATSO10.ErasedResult

/-! Scale the simple summand. All parameters are real. No hypothesis about
the nearest blade of the scaled field occurs in this argument. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 2600000

def rayX (Z : Four) (r t : ℝ) : Four := (t*r) • unitBlade+Z
def pairing (Z : Four) (r : ℝ) :=
  (wedgeSq (r • unitBlade+Z)+4*r^2*s₀ Z-wedgeSq Z)/4

structure ScaleData (X : Four) (r q u v b : ℝ) (Y : ℝ → Four) : Prop where
  start : Y 1 = X
  split : q = N X - r^2
  nonzeroSector : 0 ≤ u
  singleSector : 0 ≤ v
  dscale : ∀ t, D (Y t) = D X-(1-t^2)*r^2*(4*q+4*u+2*v)
  wscale : ∀ t, wedgeSq (Y t) = wedgeSq X-4*(1-t)*b+4*(1-t)^2*r^2*u

theorem scale_normal {Z : Four} (ha : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    ScaleData (r • unitBlade+Z) r (N Z) (s₀ Z) (s₁ Z) (pairing Z r) (rayX Z r) := by
  refine ⟨by simp [rayX],?_,zero_mass Z,single_mass ha,?_,?_⟩
  · have e := N_split hz r 1
    rw [one_smul] at e
    linarith only [e]
  · intro t
    rw [rayX,sector_D ha hz,sector_D ha hz]
    linear_combination (4*t^2*r^2-4*r^2) * (mass_split Z).symm
  · intro t
    obtain ⟨k,hk⟩ := P_split hz
    have h (x : ℝ) :
        wedgeSq (x • unitBlade+Z) = 4*x^2*s₀ Z-x*k+wedgeSq Z := by
      have e := hk x 1
      rw [one_smul,exterior_identity,D_split ha hz,exterior_identity,quartCurv] at e
      unfold s₀ s₁ s₂
      linarith only [e]
    rw [rayX,pairing,h,h]
    ring

theorem scale_frame {X : Four} (hx : Nearest 1 X (X₀ 1)) :
    let r := X first
    let Z := X-r • unitBlade
    ScaleData X r (N Z) (s₀ Z) (s₁ Z) (pairing Z r) (rayX Z r) := by
  let Z := X-X first • unitBlade
  have hz : Z first = 0 := by simp [Z,unit_single]
  have h := scale_normal (normal hx) hz (X first)
  have he : X first • unitBlade + (X-X first • unitBlade) = X := by abel
  rw [he] at h
  exact h

theorem scale_nearest {X x : Four} (hx : Nearest 1 X x) :
    let r := dot X x
    ∃ u v b, ScaleData X r (N X-r^2) u v b (fun t => (t*r) • x+(X-r • x)) := by
  obtain ⟨g,m⟩ := hx.1
  have hg := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes g x = X₀ 1 := by
    apply op_injective
    have hu := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  have hc := change_nearest (by norm_num) hx hg
  rw [he] at hc
  have hr : changeAxes g X first = dot X x := by
    unfold dot
    rw [← change_dot g hg X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  have s := scale_frame hc
  dsimp only at s
  rw [hr] at s
  have h := s.split
  rw [oN _ hg] at h
  rw [h] at s
  let r := dot X x
  have line (t : ℝ) :
      rayX (changeAxes g X-r • unitBlade) r t =
        changeAxes g ((t*r) • x+(X-r • x)) := by
    rw [rayX,change_add,change_scale,change_sub,change_scale,he,X₀,one_smul]
  let Z := changeAxes g X-r • unitBlade
  refine ⟨s₀ Z,s₁ Z,pairing Z r,by simp, rfl,s.nonzeroSector,s.singleSector,?_,?_⟩
  · intro t
    have y := s.dscale t
    rw [line,oD _ hg,oD _ hg] at y
    exact y
  · intro t
    have y := s.wscale t
    rw [line,(change_data g hg _).2.2,(change_data g hg _).2.2] at y
    exact y

namespace ScaleData
variable {X : Four} {r q u v b : ℝ} {Y : ℝ → Four} (s : ScaleData X r q u v b Y)
include s

theorem cs : b^2 ≤ wedgeSq X*(r^2*u) := by
  have h : ∀ x : ℝ, (r^2*u)*(x*x)+(-2*b)*x+wedgeSq X ≥ 0 := by
    intro x
    have a := exterior_nonneg (Y (1-x/2))
    rw [s.wscale] at a
    linarith only [a]
  have a := discrim_le_zero h
  unfold discrim at a
  linarith only [a]

theorem gram_exact (t : ℝ) :
    16*wedgeSq X-16*(7-t)*b+4*(7-t)^2*r^2*u = 16*wedgeSq (Y ((t-3)/4)) := by
  rw [s.wscale]
  ring

theorem defect (t : ℝ) :
    3*((7-t)*(D X-4*(1-t^2)*r^2*q)-4*(1+t)*wedgeSq X) =
    (7-t)*(3*D (Y t)-4*wedgeSq (Y t)) + 16*(1-t)*wedgeSq (Y ((t-3)/4)) +
    6*(7-t)*(1-t^2)*r^2*v := by
  have h := Tenth.defect t (r^2) q u v (D X) (wedgeSq X) b _ _ (s.dscale t) (s.wscale t)
  rw [s.gram_exact] at h
  linarith only [h]

theorem family {t : ℝ} (lo : -1 ≤ t) (hi : t ≤ 1) :
    4*(1+t)*wedgeSq X ≤ (7-t)*(D X-4*(1-t^2)*r^2*q) :=
  Tenth.family t (r^2) q u v (D X) (wedgeSq X) b _ _ lo hi (sq_nonneg r) s.singleSector
    (s.dscale t) (s.wscale t) (wedge_three_quarters (Y t))
    (Tenth.gram t (r^2) u _ b (exterior_nonneg X)
      (mul_nonneg (sq_nonneg r) s.nonzeroSector) s.cs)

theorem half : 12*wedgeSq X ≤ 13*(D X-3*r^2*q) := by
  apply Tenth.half (r^2) q u v _ _ b (D (Y (1/2))) (wedgeSq (Y (1/2)))
    (sq_nonneg r) s.singleSector _ _ (wedge_three_quarters _)
  · linarith only [s.gram_exact (1/2),exterior_nonneg (Y (((1:ℝ)/2-3)/4))]
  · linarith only [s.dscale (1/2)]
  · linarith only [s.wscale (1/2)]

end ScaleData

theorem cloud_all {X x : Four} (hx : Nearest 1 X x) {t : ℝ} (lo : -1 ≤ t) (hi : t ≤ 1) :
    4*(1+t)*wedgeSq X ≤ (7-t)*(D X-4*(1-t^2)*(dot X x)^2*(N X-(dot X x)^2)) := by
  obtain ⟨_,_,_,s⟩ := scale_nearest hx
  exact s.family lo hi

theorem cloud_challenge {X x : Four} (hx : Nearest 1 X x)
    (hn : N X = 1) (hr : dot X x = 0.56) (hd : D X = 19/12) :
    wedgeSq X ≤ 57133063/56250000 ∧ wedgeSq X < 7/6 ∧
    120991937/56250000 ≤ P X ∧ 2 < P X ∧
    0.00399042 < 0.08355109347883612*P X-0.14786264428575807*2+0.03*2^2 := by
  obtain ⟨_,_,_,s⟩ := scale_nearest hx
  apply Tenth.challenge _ _ _ _ _ hd _ _ (exterior_identity X) s.half
  · rw [hr]; norm_num
  · rw [hn]

end MAAT.Cone
