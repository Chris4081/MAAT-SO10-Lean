import MAATSO10.Occupancy
import MAATSO10.Residual
import MAATSO10.Sixth

/-! The eigenframe and the nearest frame play different roles. All scalar
bounds refer to the same attained global maximum over unit simple forms. -/
noncomputable section
namespace MAAT.Cone
open Heavy
open scoped Matrix
set_option maxHeartbeats 1300000

lemma spectral_occupancy {Y : Four} {t : Axis → ℝ} (ht : Antitone t)
    (he : TM Y = Matrix.diagonal t) :
    N Y * (4*N Y - interior Y) ≤ D Y := by
  obtain ⟨sum,defect⟩ := diagonal_defect he
  have item (i : Axis) :
      N Y * (t i - tag i*t i) + t 3 * (N Y * tag i - t i) ≤ t i*(N Y-t i) := by
    obtain ⟨h0,h1⟩ := diagonal_bounds he i
    by_cases h : inside i
    · have h3 := ht (show i ≤ 3 by unfold inside at h; exact Fin.le_def.mpr (by change i.val ≤ 3; omega))
      rw [tag,if_pos h]
      linarith only [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1)]
    · have h3 := ht (show (3:Axis) ≤ i by unfold inside at h; exact Fin.le_def.mpr (by change 3 ≤ i.val; omega))
      rw [tag,if_neg h]
      linarith only [mul_nonneg (sub_nonneg.mpr h3) h0]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => item i
  have hi : interior Y = ∑ i, tag i*t i := by
    apply Finset.sum_congr rfl
    intro i _
    change tag i * TM Y i i = _
    rw [he,Matrix.diagonal_apply_eq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,tag_sum,sum,← hi,← defect] at total
  linarith only [total]

theorem sixth_refined {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) {t : Axis → ℝ} (ht : Antitone t)
    (he : TM (changeAxes g X) = Matrix.diagonal t) :
    5*N X*(2*N X-4*(X first)^2+2*(changeAxes g X first)^2) ≤ 4*P X := by
  have hc := count_tail (changeAxes g X)
  have hd := spectral_occupancy ht he
  rw [oN _ hg] at hc
  rw [oN _ hg,oD _ hg] at hd
  have hu := triple_sum_max h hg
  linarith only [hd,quartic_five_fourths X,mul_le_mul_of_nonneg_left hc (nn X),
    mul_le_mul_of_nonneg_left hu (nn X)]

theorem sixth {X : Four} (h : Nearest 1 X (X₀ 1)) :
    5*N X*(2*N X-4*(X first)^2) ≤ 4*P X := by
  obtain ⟨g,hg,t,ht,he⟩ := ordered_axes X
  linarith only [sixth_refined h hg ht he,mul_nonneg (nn X) (sq_nonneg (changeAxes g X first))]

structure Six (n p c r d : ℝ) : Prop where
  hr : 0 ≤ r
  hd : 0 ≤ d
  split : n = r^2+d^2
  tail : 5*n*d^2 ≤ 4*p
  floor : 8*r^2*d^2 ≤ p
  cube : |c| ≤ 3*r*d^2+5.59*d^3
  residual : 7*(max 0 (|c|-3*r*d^2))^2 ≤ 85*d^2*(p-8*r^2*d^2)
  shadow : 5*n*(2*n-4*r^2) ≤ 4*p

theorem six_frame {Y : Four} (hy : Nearest 1 Y (X₀ 1)) :
    ∃ d, Six (N Y) (P Y) (C Y) (Y first) d := by
  let r := Y first
  let Z := Y - r • unitBlade
  let d := Real.sqrt (N Z)
  have hz : Z first = 0 := by simp [Z,r,unit_single]
  obtain ⟨hr,ht⟩ := tail_five hy
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : N Z = d^2 := (Real.sq_sqrt (nn Z)).symm
  have ha : AngularOnly Z := normal hy
  have sum : r • unitBlade + Z = Y := by unfold Z; abel
  have e := N_split hz r 1
  rw [one_smul,sum,one_pow,one_mul,hs] at e
  have hp := normal_floor ha hz r
  rw [sum,hs] at hp
  have hh : N Y-(Y first)^2 = d^2 := by change N Y-r^2 = d^2; linarith
  rw [hh] at ht

  have hc := C_split Z r 1
  rw [one_smul,sum,one_pow,one_mul,one_pow,one_mul] at hc
  have hf := (curvature_floor ha).2
  rw [hs] at hf
  have cap : |C Y| ≤ 3*r*d^2+|C Z| := by
    rw [hc]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left hf hr]
  have h5 := Residual.quantitative hr ha hz
  rw [sum,hs] at h5
  exact ⟨d,hr,hd,e,ht,hp,by linarith only [cap,cube_five59 Z hd hs],h5,sixth hy⟩

lemma best_simple {X x : Four} (hx : Nearest 1 X x) :
    ∀ z, Orbit 1 z → |dot X z| ≤ dot X x ∧
      ∀ t : ℝ, N (X - dot X x • x) ≤ N (X - t • z) := by
  intro z hz
  have x1 := (on_orbit hx.1).1
  obtain ⟨z1,zd⟩ := (orbit_iff (by norm_num : (0:ℝ)<1) z).mp hz
  have neg : Orbit 1 ((-1:ℝ) • z) := by
    refine (orbit_iff (by norm_num) _).mpr ⟨?_,?_⟩
    · rw [← dot_self,dot_smul,dot_right,dot_self,z1]; ring
    · rw [quart_D.smul,zd,mul_zero]
  have hi := hx.2 z hz
  have lo := hx.2 _ neg
  rw [n_sub,n_sub,x1,z1] at hi
  rw [n_sub,n_sub,x1,(on_orbit neg).1,dot_right] at lo
  have hm : |dot X z| ≤ dot X x := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hm,fun t => ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  rw [n_sub,n_sub,dot_right,dot_right,← dot_self (dot X x • x),← dot_self (t • z),
    dot_smul,dot_smul,dot_right,dot_right,dot_self,dot_self,x1,z1]
  linarith only [hs,sq_nonneg (t-dot X z)]

theorem six_nearest {X x : Four} (hx : Nearest 1 X x) :
    ∃ d, Six (N X) (P X) (C X) (dot X x) d := by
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
  rw [hh,← oN g hg X,← oP g hg X,← oC g hg X]
  exact six_frame hc

theorem six_geometry (X : Four) :
    ∃ x d, Nearest 1 X x ∧ Six (N X) (P X) (C X) (dot X x) d := by
  obtain ⟨x,hx⟩ := nearest_exists (by norm_num : (0:ℝ)<1) X
  obtain ⟨d,hd⟩ := six_nearest hx
  exact ⟨x,d,hx,hd⟩

end MAAT.Cone
