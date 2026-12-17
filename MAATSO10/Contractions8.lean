import MAATSO10.Shuffle
noncomputable section
namespace MAAT

theorem uncrossed (X : Four) :
    ip (block X) (block X) = (24*N X)^2 := by
  rw [← norm_ordered]
  simp only [ip,Fintype.sum_prod_type,block,S]
  rw [pow_two]
  simp only [Finset.sum_mul,Finset.mul_sum]
  simp_rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,i,j,k,l⟩ _ => ?_
  ring

lemma rotate (X : Four) (a b c d : Axis) : e X a b c d = -e X d a b c := by
  rw [flip₃ X a b d c,flip₂ X a d b c,flip₁ X d a b c]; ring

theorem single_cross (X : Four) :
    ip (s3 (block X)) (block X) = - (36 * sqNorm (T X)) := by
  have he : sqNorm (T X) = sqNorm (gram (slices X)) / 36 := by
    simp only [T,sqNorm,div_pow, ← Finset.sum_div]; norm_num
  rw [he,mul_div_cancel₀ _ (by norm_num : (36:ℝ) ≠ 0)]
  simp only [ip,s3,block,sqNorm,gram,pow_two,Finset.sum_mul_sum,
    Fintype.sum_prod_type,slices]
  simp_rw [← Fintype.sum_prod_type']
  let u : Oct ≃ Oct :=
    ⟨fun ⟨a,b,c,d,i,j,k,l⟩ => (d,i,a,j,b,k,c,l),
      fun ⟨d,i,a,j,b,k,c,l⟩ => (a,b,c,d,i,j,k,l), fun _ => rfl,fun _ => rfl⟩
  conv_rhs => rw [← Equiv.sum_comp u, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,i,j,k,l⟩ _ => ?_
  dsimp [u]
  rw [rotate X a b c i,rotate X a b c d]; ring

theorem double_cross (X : Four) :
    ip (cross (block X)) (block X) = 16 * tr4 X := by
  rw [tr4,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
  simp only [ip,cross,s3,s2,s4,block,sqNorm,gram,pow_two,Finset.sum_mul_sum,
    Fintype.sum_prod_type,Q]
  simp_rw [← Fintype.sum_prod_type']
  let u : Oct ≃ Oct :=
    ⟨fun ⟨a,b,c,d,i,j,k,l⟩ => (a,b,k,l,c,i,d,j),
      fun ⟨a,b,k,l,c,i,d,j⟩ => (a,b,c,d,i,j,k,l), fun _ => rfl,fun _ => rfl⟩
  conv_rhs => rw [← Equiv.sum_comp u]
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,i,j,k,l⟩ _ => ?_
  dsimp [u]
  rw [pair_swap X c d k l,pair_swap X i j k l]; ring

end MAAT
