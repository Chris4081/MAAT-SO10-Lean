import MAATSO10.ChannelIdentities
import MAATSO10.Count
import MAATSO10.Exterior
/-! An independent normalization check and uniqueness on real four-forms.
Linear independence uses the exact probes of the original project. -/
noncomputable section
namespace MAAT.Channels
set_option maxHeartbeats 1500000

theorem singleTrace (X : Four) : d031 (block X) (block X) = 36 * sqNorm (T X) := by
  rw [← neg_neg (36 * sqNorm (T X)), ← single_cross]
  simp only [d031,ip,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ⟨a,b,c,d,e,f,g,h⟩ _ => ?_
  simp only [s3]
  ring

theorem exterior_channel (X : Four) : 70 * J45 X = wedgeSq X := by
  have e := exterior_identity X
  rw [J45,filter45.value]
  simp only [component,singleTrace,close22,closeTr,d040_ip,uncrossed,P,D,tr4] at e ⊢
  linear_combination -e

theorem D_channels (X : Four) :
    D X = 5*J5940 X + 9*J2100 X + 40*J45 X := by
  linarith only [exterior_channel X,exterior_identity X,P_channels X]

theorem independent {x y z : ℝ} (h : ∀ X, x*J5940 X + y*J2100 X + z*J45 X = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have he : ∀ X, expansion 0 0 0 (11*x/56-y/8+z/35)
      (-x/28+y/12-z/70) (-x/10+y/18) 0 X = 0 := by
    intro X
    rw [expansion,angular,D_channels,P_channels,← Heavy.U_sq,U_channels]
    linear_combination h X
  obtain ⟨_,_,_,ht,hr,hs,_⟩ := independent7 he
  exact ⟨by linarith, by linarith, by linarith⟩

theorem P_unique {x y z : ℝ} (h : ∀ X, P X = x*J5940 X + y*J2100 X + z*J45 X) :
    x = 10 ∧ y = 18 ∧ z = 10 := by
  have e := independent (x := x-10) (y := y-18) (z := z-10)
    (fun X => by linear_combination P_channels X - h X)
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2.1,sub_eq_zero.mp e.2.2⟩

theorem U_unique {x y z : ℝ} (h : ∀ X, N (Heavy.U X) = x*J5940 X + y*J2100 X + z*J45 X) :
    x = -15/4 ∧ y = 45/4 ∧ z = 75 := by
  have e := independent (x := x-(-15/4)) (y := y-45/4) (z := z-75)
    (fun X => by linear_combination U_channels X - h X)
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2.1,sub_eq_zero.mp e.2.2⟩

theorem admissible_iff {a δ : ℝ} (ha : 0 < a) :
    (0 < 10*a - 15*δ/8 ∧ 0 < 18*a + 45*δ/8 ∧ 0 < 10*a + 75*δ/2) ↔
      -(4:ℝ)*a/15 < δ ∧ δ < 16*a/3 := by
  constructor
  · rintro ⟨h,_,k⟩
    constructor <;> linarith
  · exact fun h => admissible_shift ha h.1 h.2

end MAAT.Channels
