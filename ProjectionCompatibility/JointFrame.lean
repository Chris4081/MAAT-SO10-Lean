import ProjectionCompatibility.Frame
import ProjectionCompatibility.TopPairs
namespace FullPf
open Matrix Finset PCT.Profil PCT.FixedD
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] [DecidableEq M] {r : ℕ}

lemma real_sq (s : ℝ) (x : K) : ‖s • x‖^2 = s^2 * ‖x‖^2 := by
  simp [norm_smul,mul_pow]

lemma join_frames {J : Type*} [Fintype J] (D : Matrix M M K) (U : Matrix (Rows r) M K)
    (w a : J → ℝ) (B : J → Matrix M M K) (b : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hs : ∑ e, w e = 1) (ea : ∀ e, (a e)^2 = 1)
    (hv : ∀ F : Matrix (Rows r) M K, g D F = b • ∑ e, w e • a e • g (B e) F)
    (hf : ∀ e, (∀ i, sq (cof (B e) U i) ≤ 1) ∧
        2*‖g (B e) U‖^2 + mass (outside (B e) U) ≤ 2) :
    (∀ i, sq (cof D U i) ≤ b^2) ∧ 2*‖g D U‖^2 + mass (outside D U) ≤ 2*b^2 := by
  have hp (i j) : cof D U i j = b • ∑ e, w e • a e • cof (B e) U i j :=
    hv (U.updateRow i (Pi.single j 1))
  constructor
  · intro i
    unfold sq
    simp only [hp,real_sq,← mul_sum]
    apply mul_le_of_le_one_right (sq_nonneg _)
    apply (sum_le_sum (s:=univ) (fun j _ =>
        square_average w hw hs (fun e => a e • cof (B e) U i j))).trans
    simp_rw [real_sq,ea,one_mul]
    rw [sum_comm]
    apply le_trans _ hs.le
    apply sum_le_sum
    intro e _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hw e) ((hf e).1 i)
  · let L (e) (p : Rows r × M) := a e • outside (B e) U p.1 p.2
    have hl (e) : 2*‖a e • g (B e) U‖^2 + ∑ p, ‖L e p‖^2 ≤ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [L,real_sq,ea,one_mul]
      exact (hf e).2
    have hj := transverse_budget w hw hs _ L hl
    have ho (i j) : outside D U i j = b • ∑ e, w e • L e (i,j) := by
      simp only [L,outside,of_apply,hp,hv U,smul_sub,smul_mul_assoc,sum_sub_distrib,sum_mul]
    unfold mass sq
    rw [hv U]
    simp only [ho,real_sq,← mul_sum]
    rw [Fintype.sum_prod_type] at hj
    change 2 * (b^2 * _) + b^2 * _ ≤ 2 * b^2
    rw [← mul_assoc,mul_comm 2, mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)

theorem selected_frame {D : Matrix M M K} {U : Matrix (Rows r) M K} {m : ℝ}
    (hs : Selected D r m) (hu : U * Uᴴ = 1) :
    (∀ i, sq (cof D U i) ≤ m^2) ∧ 2*‖g D U‖^2 + mass (outside D U) ≤ 2*m^2 := by
  obtain ⟨h,d,V,A,t,hn,hc,⟨ht,ha,hb⟩,rfl⟩ := hs
  rw [hn.eq]
  let w := wt (fun i => d i / t) A
  let a (e : Fin h → Bool) := ∏ i ∈ A, sign (e i)
  let B (e : Fin h → Bool) := model (fun i => sign (e i)) V
  let b := ∏ i ∈ A, d i
  have hw : ∀ e, 0 ≤ w e := wt_nonneg (fun i => d i / t) A (fun i => div_nonneg (hn.pos i).le ht.le)
    (fun i hi => (one_le_div ht).mpr (ha i hi)) (fun i hi => (div_le_one ht).mpr (hb i hi))
  have hs : ∑ e, w e = 1 := wt_sum (fun i => d i / t) A
  have ea (e) : (a e)^2 = 1 := by
    unfold a; rw [← prod_pow]
    apply prod_eq_one
    intro i _
    unfold sign; cases e i <;> norm_num
  have hv (F : Matrix (Rows r) M K) :
      g (model d V) F = b • ∑ e, w e • a e • g (B e) F := mixture d V F A hc ht ha
  have hf (e : Fin h → Bool) := short_frame (U:=U) (model_skew (fun i => sign (e i)) V) (short_signed hn.orth e) hu
  exact join_frames (model d V) U w a B b hw hs ea hv hf
end
end FullPf
