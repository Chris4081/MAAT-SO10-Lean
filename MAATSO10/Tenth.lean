import MAATSO10.Dilate
import MAATSO10.NinthNext

/-! Scale down the three highest occupied axes. N is the squared norm.
The same attenuation applies to each exterior coefficient at most once per axis. -/
noncomputable section
namespace MAAT.Cone
open Fock Heavy
open scoped Matrix
set_option maxHeartbeats 2400000

def shrink3 (Y : Four) (u : ℝ) :=
  dilate (dilate (dilate Y 0 u) 1 u) 2 u

lemma shrink3_wedge (Y : Four) {u : ℝ} (hu : u^2 ≤ 1) :
    u^6*wedgeSq Y ≤ wedgeSq (shrink3 Y u) := by
  have a := wedge_dilate Y 0 u hu
  have b := wedge_dilate (dilate Y 0 u) 1 u hu
  have c := wedge_dilate (dilate (dilate Y 0 u) 1 u) 2 u hu
  unfold shrink3
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ u^4 by positivity),
    mul_le_mul_of_nonneg_left b (sq_nonneg u),c]

lemma shrink3_norm (Y : Four) (u : ℝ) :
    2*N (shrink3 Y u) ≤ 2*N Y-(1-u^4)*(T Y 0 0+T Y 1 1+T Y 2 2)+
      (1-3*u^4+2*u^6)*en (amp3 Y 0 1 2) := by
  rw [one_mass,one_mass,one_mass,← amp_norm,← amp_norm,
    three_mass Y (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)]
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h0 : (0:Axis) ∈ s <;> by_cases h1 : (1:Axis) ∈ s <;>
    by_cases h2 : (2:Axis) ∈ s <;>
    simp only [mask,shrink3,amp_dilate,h0,h1,h2,if_false,if_true] <;>
    linarith only [sq_nonneg ((1-u^2)*amp0 Y s)]

theorem triple_dilation {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) {t : Axis → ℝ} (he : TM (changeAxes g X) = Matrix.diagonal t)
    {u : ℝ} (hu : u^2 ≤ 1) :
    let a := 2*N X-(1-u^4)*(t 0+t 1+t 2)+(1-3*u^4+2*u^6)*(X first)^2
    0 ≤ a ∧ 20*u^6*wedgeSq X ≤ 9*a^2 := by
  have e (i : Axis) : T (changeAxes g X) i i = t i := by
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  have c := triple_bound h hg (Equiv.refl _)
  simp only [Equiv.refl_apply] at c
  have b := shrink3_norm (changeAxes g X) u
  rw [oN _ hg,e,e,e] at b
  have hγ : 0 ≤ 1-3*u^4+2*u^6 := by
    linarith only [sq_nonneg (1-u^2),sq_nonneg (u*(1-u^2))]
  have m := b.trans (add_le_add_left (mul_le_mul_of_nonneg_left c hγ) _)
  have w := shrink3_wedge (changeAxes g X) hu
  rw [(change_data g hg X).2.2] at w
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (nn (shrink3 (changeAxes g X) u))
  refine ⟨hn.trans m,?_⟩
  dsimp only
  linarith only [w,uniform_square (shrink3 (changeAxes g X) u),pow_le_pow_left₀ hn m 2]

def tenthBound (n R S W : ℝ) : Prop :=
  0 ≤ 64*n-30*S+27*R ∧ 320*W ≤ 9*(64*n-30*S+27*R)^2

theorem tenth_frame {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) {t : Axis → ℝ} (he : TM (changeAxes g X) = Matrix.diagonal t) :
    tenthBound (N X) ((X first)^2) (t 0+t 1+t 2) (wedgeSq X) := by
  obtain ⟨a,b⟩ := triple_dilation h hg he (u:=1/2) (by norm_num)
  constructor <;> linarith only [a,b]

theorem next_rejected :
    ¬ tenthBound 1 (0.56^2) (nextT 0+nextT 1+nextT 2) (7/6) := by
  norm_num [tenthBound,nextT]

theorem tenth_nearest {X x : Four} (hx : Nearest 1 X x)
    {g : Rotation} (hg : g*gᵀ = 1) {t : Axis → ℝ}
    (ht : TM (changeAxes g X) = Matrix.diagonal t) :
    tenthBound (N X) ((dot X x)^2) (t 0+t 1+t 2) (wedgeSq X) := by
  obtain ⟨u,m⟩ := hx.1
  have hu := Matrix.mul_eq_one_comm.mp m.1
  have he : changeAxes u x = X₀ 1 := by
    apply op_injective
    have hh := lift_orth m.1
    rw [change_op,m.2.2,← mul_assoc,← mul_assoc,hh,one_mul,mul_assoc,hh,mul_one]
  have hc := change_nearest (by norm_num) hx hu
  rw [he] at hc
  have hr : dot X x = changeAxes u X first := by
    unfold dot
    rw [← change_dot u hu X x,he]
    simp [X₀,unit_single,Pi.single_apply]
  have hgu : (uᵀ*g)*(uᵀ*g)ᵀ = 1 := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,← mul_assoc,mul_assoc uᵀ,
      hg,mul_one,m.1]
  have ht' : TM (changeAxes (uᵀ*g) (changeAxes u X)) = Matrix.diagonal t := by
    rw [change_mul,← mul_assoc,hu,one_mul,ht]
  rw [hr,← oN u hu X,← (change_data u hu X).2.2]
  exact tenth_frame hc hgu ht'

theorem next_impossible {X x : Four} (hx : Nearest 1 X x)
    (hn : N X = 1) (hr : dot X x = 0.56) (hw : wedgeSq X = 7/6)
    {g : Rotation} (hg : g*gᵀ = 1) {t : Axis → ℝ}
    (ht : TM (changeAxes g X) = Matrix.diagonal t)
    (hs : 9/4 ≤ t 0+t 1+t 2) : False := by
  obtain ⟨a,b⟩ := tenth_nearest hx hg ht
  rw [hn,hr] at a
  rw [hn,hr,hw] at b
  have low : 0 ≤ 4.9672-(64-30*(t 0+t 1+t 2)+27*0.56^2) := by linarith only [hs]
  linarith only [a,b,low,mul_nonneg a low]

end MAAT.Cone
