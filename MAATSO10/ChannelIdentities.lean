import MAATSO10.ChannelProjection
import MAATSO10.ChannelTrace
/-! Equation (4) of the symmetry note, on every real four-form.
Each J is a sum of squares of the actual joint orthogonal projection. -/
noncomputable section
namespace MAAT.Channels

def squaredProjection (A : Eight → Eight) (X : Four) : ℝ :=
  (∑ p, (A (block X) p)^2) / 576
def J5940 := squaredProjection proj5940
def J2100 := squaredProjection proj2100
def J45 := squaredProjection proj45

theorem normalized (X : Four) : squaredProjection id X = (N X)^2 := by
  unfold squaredProjection
  simp only [id_eq,pow_two]
  change ip (block X) (block X) / 576 = _
  rw [uncrossed]; ring

theorem Selects.value {A : Eight → Eight} {j : Label} (a : Selects A j) (X : Four) :
    squaredProjection A X = component j (block X) (block X) / 576 := by
  rw [← a.square (input X)]
  simp only [squaredProjection,ip,pow_two]

set_option maxHeartbeats 1300000 in
theorem P_channels (X : Four) :
    P X = 10*J5940 X + 18*J2100 X + 10*J45 X := by
  rw [J5940,J2100,J45,filter5940.value,filter2100.value,filter45.value]
  simp only [component,close31,close22,close211,closeTr,d040_ip,uncrossed,P,tr4]
  ring

set_option maxHeartbeats 1300000 in
theorem U_channels (X : Four) :
    N (Heavy.U X) = -(15:ℝ)/4*J5940 X + 45/4*J2100 X + 75*J45 X := by
  rw [J5940,J2100,J45,filter5940.value,filter2100.value,filter45.value,Heavy.U_sq]
  simp only [component,close31,close22,close211,closeTr,d040_ip,uncrossed,closeTw,Z4]
  ring

theorem gradient_channels (X : Four) :
    (∑ i : Blade, (fderiv ℝ C X (Pi.single i 1) / 6)^2) =
      -(15:ℝ)/4*J5940 X + 45/4*J2100 X + 75*J45 X := by
  rw [← U_channels,Heavy.U_sq,Z4_gradient]; rfl

theorem retune (a δ : ℝ) (X : Four) :
    (10*a - 15*δ/8)*J5940 X + (18*a + 45*δ/8)*J2100 X +
    (10*a + 75*δ/2)*J45 X = a*P X + δ*N (Heavy.U X)/2 := by
  rw [P_channels,U_channels]; ring

/-- A stronger open range than the single numerical example in the note. -/
theorem admissible_shift {a δ : ℝ} (ha : 0 < a) (lo : -(4:ℝ)*a/15 < δ)
    (hi : δ < 16*a/3) :
    0 < 10*a - 15*δ/8 ∧ 0 < 18*a + 45*δ/8 ∧ 0 < 10*a + 75*δ/2 := by
  constructor
  · linarith
  constructor <;> linarith

end MAAT.Channels
