import MAATSO10.SharpWedge

/-! Pairing the ordered shuffle with an arbitrary exterior state.
The constants here use the same coordinates as the paper proof. -/
noncomputable section
namespace MAAT.Fock
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

def eat (X : Four) (y : Space) :=
  (24:ℝ)⁻¹ • ∑ a, ∑ b, ∑ c, ∑ d, e X a b c d • take a (take b (take c (take d y)))

def probe8 (y : Space) : Eight := fun ⟨a,b,c,d,f,g,h,k⟩ =>
  br empty (take k (take h (take g (take f (take d (take c (take b (take a y))))))))

lemma shuffled (X : Four) (y : Space) :
    ip (wedge X) (probe8 y) = 70 * ip (block X) (probe8 y) := by
  have h0 : s0 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s0,probe8,take_take a b,map_neg]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h1 : s1 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s1,probe8,take_take b c,map_neg]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h2 : s2 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s2,probe8,take_take c d,map_neg]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h3 : s3 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s3,probe8,take_take d f,map_neg]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h4 : s4 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s4,probe8,take_take f g,map_neg]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h5 : s5 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s5,probe8,take_take g h,map_neg]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h6 : s6 (probe8 y) = probe8 y := by
    funext ⟨a,b,c,d,f,g,h,k⟩
    simp only [s6,probe8,take_take h k]
    rw [br_flip _ (-_),br_neg,neg_neg,br_flip]
  have h := shuffle_ip X _ ⟨h0,h1,h2,h4,h5,h6⟩
  rw [ip_s3,h3,cross,ip_s3,h3,ip_s2,h2,ip_s4,h4,ip_s3,h3] at h
  linarith only [h]

lemma amp_br (X : Four) (y : Space) :
    br (amp0 X) y = br (eat X y) empty := by
  simp only [amp0,amp1,amp2,amp3,amp4,br_build,br_smul,eat,br_sum,Finset.mul_sum]
  simp_rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨a,b,c,d⟩ _ => ?_
  rw [reverse_order a b c d,br_flip empty]
  norm_num
  ring

lemma oct_br (X : Four) (y : Space) :
    br (oct0 X) y = br (eat X y) (amp0 X) := by
  have ha : br (oct0 X) y = (40320:ℝ)⁻¹ * ip (wedge X) (probe8 y) := by
    simp only [oct0,oct1,oct2,oct3,oct4,oct5,oct6,oct7,oct8,br_build,br_smul,
      ← Finset.mul_sum,ip,Fintype.sum_prod_type,probe8]
    norm_num
    ring
  have hb : br (eat X y) (amp0 X) = (576:ℝ)⁻¹ * ip (block X) (probe8 y) := by
    simp only [eat,br_smul,br_sum]
    simp_rw [br_flip _ (amp0 X)]
    simp only [amp0,amp1,amp2,amp3,amp4,br_build,br_smul,← Finset.mul_sum]
    simp only [ip,Fintype.sum_prod_type,block,probe8,Finset.mul_sum]
    simp_rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ⟨a,b,c,d,f,g,h,k⟩ _ => ?_
    rw [reverse_order a b c d]
    ring
  rw [ha,hb,shuffled]
  ring

end MAAT.Fock
