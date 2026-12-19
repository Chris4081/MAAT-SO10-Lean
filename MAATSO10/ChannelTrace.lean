import MAATSO10.ChannelBase
import MAATSO10.SymmetryBase
/-! Closure of the contraction diagrams on the diagonal X ⊗ X. -/
noncomputable section
namespace MAAT.Channels
set_option maxHeartbeats 1600000

lemma close31 (X : Four) : d031 (block X) (block X) = d130 (block X) (block X) := by
  unfold d031 d130
  apply perm8 ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => (b,c,d,a,h,e,f,g),
    fun ⟨b,c,d,a,h,e,f,g⟩ => (a,b,c,d,e,f,g,h), fun _ => rfl, fun _ => rfl⟩
  intro a b c d e f g h
  simp only [Equiv.coe_fn_mk,block]
  rw [rotate X b c d a,rotate X b c d h]
  ring

lemma close22 (X : Four) : d022 (block X) (block X) = d220 (block X) (block X) := by
  unfold d022 d220
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,e,f,g,h⟩ _ => ?_
  simp only [block]
  rw [pair_swap X g h e f,pair_swap X g h c d]
  ring

lemma close211 (X : Four) : d121 (block X) (block X) = d211 (block X) (block X) := by
  unfold d121 d211
  apply perm8 ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => (c,a,b,d,e,g,h,f),
    fun ⟨c,a,b,d,e,g,h,f⟩ => (a,b,c,d,e,f,g,h), fun _ => rfl, fun _ => rfl⟩
  intro a b c d e f g h
  simp only [Equiv.coe_fn_mk,block]
  conv_lhs =>
    rw [flip₁ X a c b d,flip₂ X a b c d,pair_swap X g h c e,
        flip₁ X a f b e,flip₂ X a b f e,flip₃ X a b e f,pair_swap X g h f d,flip₃ X g h d f]
  ring

lemma closeTr (X : Four) :
    d220 (block X) (block X) = sqNorm (gram (Q X)) := by
  simp only [d220,sqNorm,gram,pow_two,Finset.sum_mul_sum,Q,Fintype.sum_prod_type,block]
  simp_rw [← Fintype.sum_prod_type']
  let r : Oct ≃ Oct :=
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => (c,d,e,f,a,g,b,h),
     fun ⟨c,d,e,f,a,g,b,h⟩ => (a,b,c,d,e,f,g,h),fun _ => rfl,fun _ => rfl⟩
  conv_rhs => rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,e,f,g,h⟩ _ => ?_
  dsimp only [r,Equiv.coe_fn_mk]
  rw [pair_swap X a b c d,pair_swap X a b e f,pair_swap X g h c d,pair_swap X g h e f]

lemma closeTw (X : Four) :
    d211 (block X) (block X) = twist (gram (Q X)) := by
  simp only [d211,twist,gram,Finset.sum_mul_sum,Q,Fintype.sum_prod_type,block]
  simp_rw [← Fintype.sum_prod_type']
  let r : Oct ≃ Oct :=
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => (c,d,e,f,a,g,b,h),
     fun ⟨c,d,e,f,a,g,b,h⟩ => (a,b,c,d,e,f,g,h),fun _ => rfl,fun _ => rfl⟩
  conv_rhs => rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,e,f,g,h⟩ _ => ?_
  dsimp only [r,Equiv.coe_fn_mk]
  rw [pair_swap X a b c d,pair_swap X a b e f,pair_swap X g h c e,pair_swap X g h d f]
end MAAT.Channels
