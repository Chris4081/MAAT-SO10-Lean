import Affine.Raise
import Global.Square
import Holes.Curve

/-! A three-form with one occupied direction and one empty direction.
The remaining eight occupations sum to twice its squared norm. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open ParticleHole (one S projected)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4400000

theorem occupied_grade (w : Form) {y : Space} (hy : grade 1 y) :
    grade 3 (make w y) :=
  YangOrbit.make_grade w hy

/-- Subtracting the squared error of the empty diagonal entry
improves the ten-dimensional trace estimate to the nine-axis one. -/
theorem occupied_trace (x : Space) (hx : grade 3 x) (u : V Orb)
    (huv : ‖u‖ = 1) (hu : create u x = 0)
    {j : Orb} (e : take j x = 0) (v : u j = 0) :
    3*(‖x‖^2)^2 - S x ≤ 3/2*(‖x‖^2)^2 := by
  let a := ‖x‖^2/4
  let b := 3*a
  let f (i k : Orb) := one x i k - (if i=k then (a:ℂ) else 0) - (b:ℂ)*conj (u i)*u k
  have entry (i k : Orb) :
      ‖f i k‖^2 = (if i=k then a^2 - 2*a*(one x i i).re + 2*a*b*‖u i‖^2 else 0) +
      b^2*‖u i‖^2*‖u k‖^2 + ‖one x i k‖^2 - 2*b*⟪one x i k,conj (u i)*u k⟫_ℝ := by
    unfold f
    by_cases h : i=k
    · subst k
      simp [Complex.sq_norm,Complex.normSq_apply]
      ring
    · simp [h,Complex.sq_norm,Complex.normSq_apply]
      ring
  have tr : ∑ i, (one x i i).re = 3*‖x‖^2 := by
    have d (i : Orb) : (one x i i).re = ‖take i x‖^2 := by
      rw [one,inner_self_eq_norm_sq_to_K]
      change ((↑‖take i x‖:ℂ)^2).re = _
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
    simp_rw [d]
    rw [trace_take _ hx,Nat.cast_ofNat]
  have nn : a^2 ≤ ∑ i, ∑ k, ‖f i k‖^2 := by
    have s : ‖f j j‖^2 = a^2 := by
      simp [f,e,v,one,Real.norm_eq_abs]
    rw [← s]
    exact (single_le_sum (f:=fun k => ‖f j k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f:=fun i => ∑ k, ‖f i k‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  have un : ∑ i, ‖u i‖^2 = 1 := by rw [←EuclideanSpace.norm_sq_eq,huv,one_pow]
  have q : ‖lower u x‖^2 = ‖x‖^2 := by simpa [hu,huv] using pyth u x
  simp only [entry,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,
    if_true,sum_const,card_univ,nsmul_eq_mul] at nn
  simp only [← mul_sum,un,mul_one,tr,projected,q,show Fintype.card Orb = 10 from rfl,
    Nat.cast_ofNat] at nn
  unfold S
  unfold b a at nn
  linarith only [nn]

theorem make_raise (w : Form) (u : V Orb) (x : Space) :
    create u (make w x) = make w (create u x) := by
  have e (i : Orb) : create u (put i (up w i x)) = put i (up w i (create u x)) := by
    rw [← DeletionFock16.create_axis i,skew,up,skew u,map_neg,neg_neg]
  simp only [make,map_smul,map_sum,e]

theorem occupied {w : Form} (hw : Alt w) {y : Space} (hy : grade 1 y) {i : Orb}
    (e : take i y=0) (v : ∀ j, w i j = 0) :
    3*(‖make w y‖^2)^2 - S (make w y) ≤ 3/2*(‖make w y‖^2)^2 := by
  let r : V Orb := WithLp.toLp 2 fun j => (take j y) ∅
  have rr : create r vac = y := by
    have a := ParticleHole.count y hy
    have h (j : Orb) : take j y = r j • vac := vacuum _ (down hy j)
    simp only [h,map_smul,Nat.cast_one,one_smul] at a
    simp only [create,LinearMap.sum_apply,LinearMap.smul_apply]
    exact a
  by_cases z : r = 0
  · have zy : y = 0 := by rw [← rr,z];simp [create]
    simp [zy,make,S,one]
  have rz : create r y = 0 := by
    rw [← rr]
    have h := skew r r vac
    have g : (2:ℂ) • create r (create r vac) = 0 := by
      rw [two_smul,add_eq_zero_iff_eq_neg];exact h
    exact (smul_eq_zero.mp g).resolve_left (by norm_num)
  let u := ‖r‖⁻¹ • r
  have pos := norm_pos_iff.mpr z
  have un : ‖u‖=1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne']
  have zero : u i = 0 := by simp [u,r,e]
  have mc : create u (make w y) = 0 := by
    have q : create u y = 0 := by
      change C ((↑(‖r‖⁻¹):ℂ) • r) y = 0
      rw [map_smul,LinearMap.smul_apply,show C r y = 0 from rz,smul_zero]
    rw [make_raise,q]
    simp [make]
  have tz : take i (make w y) = 0 := by
    rw [comm hw,e,ups]
    simp [v,make]
  exact occupied_trace _ (occupied_grade w hy) u un mc tz zero

#print axioms occupied_grade
#print axioms occupied_trace
#print axioms occupied
end CPair
