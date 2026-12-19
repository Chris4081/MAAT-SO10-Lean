import MAATSO10.TransferGeometry
import MAATSO10.WeightsF

/-! A unit simple maximizer controls the norm of every triple contraction
in an arbitrary orthonormal frame. Construct the test frame explicitly. -/
noncomputable section
namespace MAAT.Cone
open Matrix
open scoped Matrix
set_option maxHeartbeats 1400000

def testCol (u : Vec) (B : ℝ) (i : Axis) : Vec :=
  (Pi.single i 1 : Vec) - (u i/B) • u

def testFrame (σ : Equiv.Perm Axis) (u : Vec) (B : ℝ) : Rotation :=
  Matrix.of (fun a i => testCol u B (σ i) a)

lemma test_orth (σ : Equiv.Perm Axis) (u : Vec) {B : ℝ}
    (hb : B ≠ 0) (hu : u ⬝ᵥ u = 2*B) :
    testFrame σ u B * (testFrame σ u B)ᵀ = 1 := by
  apply Matrix.mul_eq_one_comm.mp
  ext i j
  change testCol u B (σ i) ⬝ᵥ testCol u B (σ j) = _
  rw [Matrix.one_apply]
  simp only [testCol,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    single_dotProduct,dotProduct_single,Pi.sub_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,hu,
    EmbeddingLike.apply_eq_iff_eq,one_mul,mul_one]
  simp only [eq_comm (a := j) (b := i)]
  split <;> field_simp <;> ring

lemma triple_test (Y : Four) (σ : Equiv.Perm Axis) (v : Vec)
    (hv : v = e Y (σ 0) (σ 1) (σ 2))
    {d : ℝ} (hd : d ≠ 0) (hm : d ≠ v (σ 3)) (hs : v ⬝ᵥ v = d^2) :
    ∃ g : Rotation, g*gᵀ = 1 ∧ changeAxes g Y first = d := by
  let m := σ 3
  let u := d • (Pi.single m 1 : Vec) - v
  let B := d*(d-v m)
  have hb : B ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hm)
  have hu : u ⬝ᵥ u = 2*B := by
    simp only [u,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      single_dotProduct,dotProduct_single,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,hs,B]
    ring
  let g := testFrame σ u B
  refine ⟨g,test_orth σ u hb hu,?_⟩
  have fix (i : Axis) (hi : i ≠ 3) (hz : v (σ i) = 0) (a : Axis) :
      g a i = if a = σ i then 1 else 0 := by
    have hu0 : u (σ i) = 0 := by simp [u,m,hz,hi]
    change testCol u B (σ i) a = _
    simp [testCol,hu0,Pi.single_apply]
  have c0 := fix 0 (by decide) (by simp [hv,e,sgn4,cmp])
  have c1 := fix 1 (by decide) (by simp [hv,e,sgn4,cmp])
  have c2 := fix 2 (by decide) (by simp [hv,e,sgn4,cmp])
  have c3 (a : Axis) : g a 3 = v a / d := by
    change testCol u B m a = _
    have hz : u m / B = 1/d := by
      simp only [u,B,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      have h : d-v m ≠ 0 := sub_ne_zero.mpr hm
      field_simp
    rw [testCol,hz]
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  have first_entry (W : Four) : W first = e W 0 1 2 3 := by
    rw [e,show sgn4 0 1 2 3 = 1 by decide,Int.cast_one,one_mul,pick,
      dif_pos (show ({0,1,2,3} : Finset Axis).card = 4 by decide)]
    rfl
  rw [first_entry (changeAxes g Y)]
  change op (changeAxes g Y) (0,1) (2,3) = _
  rw [change_op]
  change pull g Y (0,1) (2,3) = _
  rw [pull_sum]
  simp [c0,c1,c2,c3,← hv,← mul_div_assoc,← Finset.sum_div]
  change (v ⬝ᵥ v) / d = d
  rw [hs]
  field_simp

theorem triple_bound {X : Four} (h : Nearest 1 X (X₀ 1)) {g : Rotation}
    (hg : g*gᵀ = 1) (σ : Equiv.Perm Axis) :
    Fock.en (Fock.amp3 (changeAxes g X) (σ 0) (σ 1) (σ 2)) ≤ (X first)^2 := by
  rw [← one_mul (Fock.en _),← Fock.amp3_mass]
  simp only [Fock.amp4,Fock.en,Fock.br_empty]
  let v : Vec := e (changeAxes g X) (σ 0) (σ 1) (σ 2)
  change v ⬝ᵥ v ≤ _
  by_cases hp : v ⬝ᵥ v ≤ 0
  · exact hp.trans (sq_nonneg _)
  let t := Real.sqrt (v ⬝ᵥ v)
  have ht : 0 < t := Real.sqrt_pos.mpr (lt_of_not_ge hp)
  have hh : v ⬝ᵥ v = t^2 := (Real.sq_sqrt (lt_of_not_ge hp).le).symm
  have test (d : ℝ) (hd : d ≠ 0) (hm : d ≠ v (σ 3)) (hs : v ⬝ᵥ v = d^2) :
      v ⬝ᵥ v ≤ (X first)^2 := by
    obtain ⟨q,hq,he⟩ := triple_test (changeAxes g X) σ v rfl hd hm hs
    have hm' := max_abs h (ortho_mul g q hg hq)
    rw [← change_mul,he] at hm'
    rw [hs,← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) hm' 2
  by_cases he : t = v (σ 3)
  · exact test (-t) (neg_ne_zero.mpr ht.ne') (by linarith only [he,ht]) (by rw [neg_sq,← hh])
  exact test t ht.ne' he hh

end MAAT.Cone
