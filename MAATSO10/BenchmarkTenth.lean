import MAATSO10.ConeDistance
import MAATSO10.BenchmarkScalar

/-! A constant coefficient 1/10 suffices at the specified light couplings.
Only the original quartic bounds P ≥ D ≥ 0 are used. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 1300000

theorem cube_bound (Z : Four) {d : ℝ} (hd : 0 ≤ d) (he : N Z = d^2) :
    |C Z| ≤ 6*d^3 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PairIx × PairIx))
    (fun p => gram (Q Z) p.1 p.2) (fun p => Q Z p.1 p.2)
  simp only [Fintype.sum_prod_type] at cs
  have hec : (8*C Z)^2 ≤ (16*tr4 Z)*(24*N Z) := by
    unfold C tr4 N
    rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0)]
    simp only [sqNorm,Fintype.sum_prod_type]
    exact cs
  have h4 : tr4 Z ≤ 6*(N Z)^2 := sub_nonneg.mp
    ((quartic_bounds Z).2.trans (quartic_bounds Z).1)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 6*d^3)).mp
  rw [sq_abs]
  rw [he] at hec h4
  linarith only [hec,mul_le_mul_of_nonneg_right h4 (sq_nonneg d)]

theorem cone_estimates (X : Four) :
    ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ N X = r^2+d^2 ∧
      N X*(N X-r^2) ≤ P X ∧ 8*r^2*d^2 ≤ P X ∧ |C X| ≤ (3*r+6*d)*d^2 := by
  obtain ⟨Y,hy,hN,hP,hC⟩ := nearest_frame X
  rw [← hN,← hP,← hC]
  let r := Y first
  let Z := Y - r • unitBlade
  let d := Real.sqrt (N Z)
  have hz : Z first = 0 := by simp [Z,r,unit_single]
  have hr : 0 ≤ r := (tail hy).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : N Z = d^2 := (Real.sq_sqrt (nn Z)).symm
  have ha : AngularOnly Z := normal hy
  have sum : r • unitBlade + Z = Y := by unfold Z; abel
  have e := N_split hz r 1
  rw [one_smul,sum,one_pow,one_mul,hs] at e
  have hp := normal_floor ha hz r
  rw [sum,hs] at hp
  refine ⟨r,d,hr,hd,e,(tail hy).2,hp,?_⟩
  have hc := C_split Z r 1
  rw [one_smul,sum,one_pow,one_mul,one_pow,one_mul] at hc
  rw [hc]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hr]
  have hf := (curvature_floor ha).2
  rw [hs] at hf
  linarith only [mul_le_mul_of_nonneg_left hf hr,cube_bound Z hd hs]

end MAAT.Cone

namespace MAAT.Benchmark
open Heavy

lemma zero_P {X : Four} (hp : P X = 0) : D X = 0 ∧ C X = 0 := by
  have hd := le_antisymm ((quartic_bounds X).1.trans hp.le) (D_nonneg X)
  refine ⟨hd,?_⟩
  by_cases hx : X = 0
  · rw [hx,c0]
  have h := N_pos hx
  have he := (orbit_iff (Real.sqrt_pos.mpr h) X).mpr ⟨(Real.sq_sqrt h.le).symm,hd⟩
  exact (on_orbit he).2.1

theorem tenth_positive (X : Four) (hx : ¬ Orbit 1 X) :
    0 < Vhat 1 a b 3 (1/10) X := by
  have pp := (quartic_bounds X).2.trans (quartic_bounds X).1
  rcases pp.eq_or_lt with hp|hp
  · obtain ⟨hd,hc⟩ := zero_P hp.symm
    have ne : N X ≠ 1 := fun e => hx ((orbit_iff (by norm_num : (0:ℝ)<1) X).mpr
      ⟨by rw [e,one_pow],hd⟩)
    simp only [Vhat,V,one_pow,← hp,hc,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  · obtain ⟨r,d,hr,hs,he,hd,hq,hc⟩ := Cone.cone_estimates X
    simpa only [Vhat,V,one_pow,mul_one,div_one] using
      scalar_positive (nn X) hr hs he hp hd hq hc

theorem tenth_ground : ExactGround 1 (Vhat 1 a b 3 (1/10)) := by
  intro X
  constructor
  · intro hm
    by_contra hn
    have h := hm (X₀ 1)
    rw [orbit_zero _ _ _ _ _ (reference_mem 1)] at h
    exact (not_lt.mpr h) (tenth_positive X hn)
  · intro hx Y
    rw [orbit_zero _ _ _ _ _ hx]
    by_cases hy : Orbit 1 Y
    · exact (orbit_zero _ _ _ _ _ hy).symm.le
    · exact (tenth_positive Y hy).le

end MAAT.Benchmark
