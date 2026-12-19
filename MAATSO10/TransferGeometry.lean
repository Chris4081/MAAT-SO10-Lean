import MAATSO10.SharpCube
import MAATSO10.Transfer
import MAATSO10.CloudCayley

/-! All transfer hypotheses on the same nearest frame, and the original
two-field comparison for arbitrary nonnegative kappa above 12/5. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 900000

lemma tail_five {X : Four} (h : Nearest 1 X (X₀ 1)) :
    0 ≤ X first ∧ 5*N X*(N X-(X first)^2) ≤ 4*P X := by
  obtain ⟨g,hg,t,ht,hT⟩ := ordered_axes X
  have bound := max_abs h hg
  have hd := spectral_tail ht hT
  rw [oN _ hg,oD _ hg] at hd
  have he := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at he
  refine ⟨(abs_nonneg _).trans bound,?_⟩
  linarith only [mul_le_mul_of_nonneg_left he (nn X),hd,quartic_five_fourths X]

lemma floor_remainder {Z : Four} (h : AngularOnly Z) (hz : Z first = 0) (r : ℝ) :
    8*r^2*N Z + D Z/2 ≤ P (r • unitBlade + Z) := by
  obtain ⟨k,hp⟩ := P_split hz
  have pos := hp r 1
  have neg := hp (-r) 1
  rw [one_smul] at pos neg
  have upper := P_upper ((-r) • unitBlade + Z)
  rw [D_split h hz] at upper
  unfold quartCurv at pos neg
  linarith only [pos,neg,upper,quartic_five_fourths Z,
    mul_le_mul_of_nonneg_left (interior_lower h) (sq_nonneg r)]

theorem joint_geometry (X : Four) :
    ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ N X = r^2+d^2 ∧
      5*N X*d^2 ≤ 4*P X ∧ 8*r^2*d^2 ≤ P X ∧ |C X| ≤ 3*r*d^2+5.59*d^3 ∧
      (8*r^2*d^2 = P X → |C X| ≤ 3*r*d^2) := by
  obtain ⟨Y,hy,hN,hP,hC⟩ := nearest_frame X
  rw [← hN,← hP,← hC]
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
  refine ⟨r,d,hr,hd,e,ht,hp,?_⟩
  have hc := C_split Z r 1
  rw [one_smul,sum,one_pow,one_mul,one_pow,one_mul] at hc
  have hf := (curvature_floor ha).2
  rw [hs] at hf
  have cap : |C Y| ≤ 3*r*d^2+|C Z| := by
    rw [hc]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left hf hr]
  refine ⟨by linarith only [cap,cube_five59 Z hd hs],?_⟩
  intro hit
  have hf' := floor_remainder ha hz r
  rw [sum,hs] at hf'
  have dz : D Z = 0 := by linarith only [hf',hit,D_nonneg Z]
  have cz : C Z = 0 := by
    by_cases hz0 : Z = 0
    · rw [hz0,c0]
    have hn := N_pos hz0
    have ho := (orbit_iff (Real.sqrt_pos.mpr hn) Z).mpr ⟨(Real.sq_sqrt hn.le).symm,dz⟩
    exact (on_orbit ho).2.1
  simpa only [cz,abs_zero,add_zero] using cap

theorem transfer_geometry (X : Four) :
    ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ N X = r^2+d^2 ∧
      5*N X*d^2 ≤ 4*P X ∧ 8*r^2*d^2 ≤ P X ∧ |C X| ≤ 3*r*d^2+5.59*d^3 := by
  obtain ⟨r,d,hr,hd,he,hD,hP,hC,_⟩ := joint_geometry X
  exact ⟨r,d,hr,hd,he,hD,hP,hC⟩

end MAAT.Cone

namespace MAAT.Benchmark
open Heavy
set_option maxHeartbeats 1100000

lemma zero_case {x : Four} (hx : ¬ Orbit 1 x) (hp : P x = 0) (k : ℝ) :
    0 < W k x := by
  obtain ⟨hd,hc⟩ := zero_P hp
  have ne : N x ≠ 1 := fun e => hx ((orbit_iff (by norm_num : (0:ℝ)<1) x).mpr
    ⟨by rw [e,one_pow],hd⟩)
  rw [expansion,hc,hp]
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))

theorem transfer_positive {k : ℝ} (hk : 12/5 ≤ k) (x : Four) (hx : ¬ Orbit 1 x) :
    0 < W k x := by
  rcases ((quartic_bounds x).2.trans (quartic_bounds x).1).eq_or_lt with h|h
  · exact zero_case hx h.symm k
  obtain ⟨r,d,hr,hd,hs,hD,hP,hC⟩ := Cone.transfer_geometry x
  have he := Transfer.benchmark _ _ _ _ _ k (nn x) h hr hd hs hD hP hC hk
  rw [expansion]
  norm_num [K,a,b] at he ⊢
  rw [mul_comm k 9]
  exact he

theorem transfer_ground {k : ℝ} (hk : 12/5 ≤ k) :
    ExactPair 1 (energy 1 0.08355109347883612 0.14786264428575807 3 6 3 k) :=
  high_of_positive (by norm_num) (by linarith only [hk]) (transfer_positive hk)

theorem transfer_strict : star < 12/5 :=
  (exact_threshold (by norm_num)).mp (transfer_ground le_rfl)

theorem cloud_polynomial (k t : ℝ) (hk : 0 ≤ k) :
    8*(36+14*k*t^2)*W k (Ray.X t) = CayleyCertificate.F k t := by
  rw [show 36+14*k*t^2 = 36+k*N (Ray.X t) by rw [(Ray.data t).1]; ring,
    budget _ _ hk,Ray.restrict_bare,Ray.restrict_slope]
  unfold Ray.v Ray.d Ray.A Ray.B a b CayleyCertificate.F
  ring

theorem cloud_rational_test :
    (∀ k, 0 ≤ k → k ≤ CayleyCertificate.lo → W k (Ray.X CayleyCertificate.t0) < 0) ∧
    (∀ t, 0 < W CayleyCertificate.hi (Ray.X t)) := by
  constructor
  · intro k hk h
    apply neg_of_mul_neg_right _ (show 0 ≤ 8*(36+14*k*CayleyCertificate.t0^2) by positivity)
    rw [cloud_polynomial _ _ hk]
    exact CayleyCertificate.excluded k h
  · intro t
    have hk : 0 ≤ CayleyCertificate.hi := by norm_num [CayleyCertificate.hi]
    apply pos_of_mul_pos_right _ (show 0 ≤ 8*(36+14*CayleyCertificate.hi*t^2) by positivity)
    rw [cloud_polynomial _ _ hk]
    exact CayleyCertificate.upper t

end MAAT.Benchmark
