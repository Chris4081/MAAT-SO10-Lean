import MAATSO10.Alternating
import MAATSO10.Contractions8

namespace MAAT

theorem exterior_identity (X : Four) : P X = 2*D X - wedgeSq X := by
  rw [norm_shuffle,shuffle_ip X _ (block_alt X),uncrossed,single_cross,double_cross,P,D]
  ring

theorem exterior_nonneg (X : Four) : 0 ≤ wedgeSq X := by
  unfold wedgeSq; positivity

theorem P_upper (X : Four) : P X ≤ 2*D X := by
  rw [exterior_identity]; exact sub_le_self _ (exterior_nonneg X)

theorem exterior_iff (X : Four) : D X ≤ P X ↔ wedgeSq X ≤ D X := by
  rw [exterior_identity]; constructor <;> intro <;> linarith

end MAAT
