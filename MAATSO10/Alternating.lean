import MAATSO10.Shuffle
noncomputable section
namespace MAAT
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
theorem wedge_alt0 (X : Four) : s0 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X b a u v = -e X a b u v := flip₁ X a b
  have q : ∀ u v, e X u b a v = -e X u a b v := fun u => flip₂ X u a b
  have r : ∀ u v, e X u v b a = -e X u v a b := fun u v => flip₃ X u v a b
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,p]
  ring

theorem wedge_alt1 (X : Four) : s1 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X c b u v = -e X b c u v := flip₁ X b c
  have q : ∀ u v, e X u c b v = -e X u b c v := fun u => flip₂ X u b c
  have r : ∀ u v, e X u v c b = -e X u v b c := fun u v => flip₃ X u v b c
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,p,q]
  ring

theorem wedge_alt2 (X : Four) : s2 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X d c u v = -e X c d u v := flip₁ X c d
  have q : ∀ u v, e X u d c v = -e X u c d v := fun u => flip₂ X u c d
  have r : ∀ u v, e X u v d c = -e X u v c d := fun u v => flip₃ X u v c d
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,p,q,r]
  ring

theorem wedge_alt3 (X : Four) : s3 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X i d u v = -e X d i u v := flip₁ X d i
  have q : ∀ u v, e X u i d v = -e X u d i v := fun u => flip₂ X u d i
  have r : ∀ u v, e X u v i d = -e X u v d i := fun u v => flip₃ X u v d i
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,p,q,r]
  ring

theorem wedge_alt4 (X : Four) : s4 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X j i u v = -e X i j u v := flip₁ X i j
  have q : ∀ u v, e X u j i v = -e X u i j v := fun u => flip₂ X u i j
  have r : ∀ u v, e X u v j i = -e X u v i j := fun u v => flip₃ X u v i j
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,p,q,r]
  ring

theorem wedge_alt5 (X : Four) : s5 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X k j u v = -e X j k u v := flip₁ X j k
  have q : ∀ u v, e X u k j v = -e X u j k v := fun u => flip₂ X u j k
  have r : ∀ u v, e X u v k j = -e X u v j k := fun u v => flip₃ X u v j k
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,q,r]
  ring

theorem wedge_alt6 (X : Four) : s6 (wedge X) = wedge X := by
  funext ⟨a,b,c,d,i,j,k,l⟩
  have p : ∀ u v, e X l k u v = -e X k l u v := flip₁ X k l
  have q : ∀ u v, e X u l k v = -e X u k l v := fun u => flip₂ X u k l
  have r : ∀ u v, e X u v l k = -e X u v k l := fun u v => flip₃ X u v k l
  simp only [s0,s1,s2,s3,s4,s5,s6,wedge,half,cross,Pi.add_apply,block,r]
  ring

theorem wedge_alt (X : Four) : blockAlt (wedge X) :=
  ⟨wedge_alt0 X,wedge_alt1 X,wedge_alt2 X,wedge_alt4 X,wedge_alt5 X,wedge_alt6 X⟩

theorem norm_shuffle (X : Four) : wedgeSq X = ip (wedge X) (block X) / 576 := by
  have eq := shuffle_ip X (wedge X) (wedge_alt X)
  rw [ip_comm (block X), ip_s3, wedge_alt3,ip_comm (block X),cross,ip_s3,wedge_alt3,
      ip_s2,wedge_alt2,ip_s4,wedge_alt4,ip_s3,wedge_alt3,ip_comm (block X)] at eq
  unfold wedgeSq
  simp only [pow_two]
  change ip (wedge X) (wedge X) / 40320 = _
  linarith only [eq]
end MAAT
