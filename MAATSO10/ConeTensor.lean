import MAATSO10.HeavyGround
/-! Quantitative estimates in a nearest simple frame. -/
noncomputable section
namespace MAAT.Cone
open scoped Matrix
open Heavy
set_option maxHeartbeats 1500000

def tag (i : Axis) : ℝ := if inside i then 1 else 0
def interior (Z : Four) : ℝ := ∑ i, tag i * T Z i i

lemma tag_sum : ∑ i, tag i = 4 := by
  simp only [Axis,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [tag,inside]

lemma unit_T (i j : Axis) : T unitBlade i j = if i=j then tag i else 0 := by
  have he := congrArg (fun A : Rotation => A i j) (ptr_op unitBlade)
  simp only [ptr,TM,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul] at he
  change (∑ k, (A0*A0) (i,k) (j,k)) = _ at he
  simp only [projector_entry,core,Prod.swap_prod_mk,Prod.mk.injEq, and_true] at he
  by_cases hij : i = j
  · subst j
    by_cases hi : inside i
    · have h (k : Axis) :
          (if inside i ∧ inside k then 2*((1:ℝ)-
          (if k=i ∧ i=k then 1 else 0)) else 0) = 2*tag k - (if k=i then 2 else 0) := by
        by_cases e : k=i
        · subst k; simp [hi,tag]
        · by_cases hk : inside k <;> simp [e,hi,hk,tag]
      simp only [if_true,h,Finset.sum_sub_distrib,← Finset.mul_sum,tag_sum] at he
      simp [tag,hi]
      simp at he
      linarith
    · simp [hi] at he
      simp [hi,tag,he]
  · have hn (k : Axis) : ¬(k=j ∧ i=k) := fun h => hij (h.2.trans h.1)
    simp [hij,hn] at he
    simp [he,hij]

lemma mixt {Z : Four} (h : AngularOnly Z) (i j : Axis) (u : Tri) :
    slices unitBlade i u * slices Z j u = 0 := by
  obtain ⟨b,c,d⟩ := u
  by_cases hh : inside b ∧ inside c ∧ inside d
  · have hv := h b c d j hh.1 hh.2.1 hh.2.2
    rw [rotate Z b c d j] at hv
    simp [slices,neg_eq_zero.mp hv]
  have he : e unitBlade i b c d = 0 := by
    by_cases hi : core (i,b)
    · have hl : ¬core (c,d) := fun hd => hh ⟨hi.2,hd⟩
      exact (op_sym unitBlade (i,b) (c,d)).trans (A0_support _ _ hl)
    · exact A0_support (i,b) (c,d) hi
  simp [slices,he]

lemma T_split {Z : Four} (h : AngularOnly Z) (u : ℝ) (i j : Axis) :
    T (u • unitBlade + Z) i j = u^2*T unitBlade i j + T Z i j := by
  have e (i : Axis) (q : Tri) : slices (u • unitBlade + Z) i q =
      u*slices unitBlade i q + slices Z i q := by
    change op (u • unitBlade + Z) (i,q.1) (q.2.1,q.2.2) = _
    rw [op_add,op_scale]; rfl
  simp only [T,gram,e,← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  linear_combination u * mixt h i j q + u * mixt h j i q

lemma D_split {Z : Four} (h : AngularOnly Z) (hz : Z first = 0) (u : ℝ) :
    D (u • unitBlade + Z) = D Z + u^2 * (8*N Z - 2*interior Z) := by
  have hn := N_split hz u 1
  rw [one_smul, one_pow,one_mul] at hn
  have row (i : Axis) :
      ∑ j, T (u • unitBlade + Z) i j ^ 2 =
        (∑ j, T Z i j ^ 2) + u^4*tag i + 2*u^2*(tag i*T Z i i) := by
    simp only [T_split h,unit_T,add_sq,mul_pow,ite_pow,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    by_cases hi : inside i <;> simp [tag,hi]
    ring
  simp only [D,hn,sqNorm,row,Finset.sum_add_distrib,← Finset.mul_sum,tag_sum,interior]
  ring

end MAAT.Cone
