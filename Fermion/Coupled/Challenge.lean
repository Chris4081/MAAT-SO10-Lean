import Coupled.Screen
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

set_option maxHeartbeats 9600000

/-- Scalar consequences of the other three projections. s is the BE term.
    The formula for the last inequality is the two-orthogonal-vectors budget. -/
def more (b c d e M Z G W μ m x y z s U R q r ce ff : ℝ) : Prop :=
  ce+ff=G ∧
  x*m+s+ce=2*e*(W+μ*(56/27-8/9)) ∧
  y*m+(Z-s)+2*ff=2*d*(W+μ*(56/27-12/9)) ∧
  2*z*m+(Z-s)+ce=2*c*(W+μ*(56/27-16/9)) ∧
  ce^2 ≤ 4*c*e*G ∧ ff^2 ≤ d^2*G ∧
  s^2 ≤ 4*b*e*Z ∧ R*q^2+U*r^2 ≤ 4*U*R*b*Z ∧
  m^2=M

/-- tau is the smallest squared singular pair weight of the normalised
    external dual two-form. This is a scalar test, not a basis reduction. -/
def spectral (b c h z tau : ℝ) : Prop :=
  0 ≤ tau ∧ tau ≤ 1/3 ∧ 2*tau*b ≤ h ∧ h ≤ (1-tau)*b ∧
  (z^2 ≤ c^2 ∨ ((z/c)^3-z/c)^2 ≤ tau*(1-tau)^2)

theorem third :
    screen (17/40) (1/10) (7/24) (1/12) (1/10)
      (74647/182050) (234/1375) (167047/496500) (121/144) (21/100) (419/3600)
      (797/1800) (7/6) (1324/3645) (16003/4050) (32373/26480)
      (11/12) (20411/496500) (327774977/3314220250) (1823524/1657110125)
      (164268/1890625) (33/1000) (8053/993000) ∧
    more (1/10) (7/24) (1/12) (1/10) (121/144) (21/100) (419/3600)
      (7/6) (32373/26480) (11/12) (74647/182050) (234/1375) (167047/496500)
      (20411/496500) (327774977/3314220250) (1823524/1657110125)
      (33/1000) (8053/993000) (105403/993000) (61027/5958000) := by
  norm_num [screen,relaxed,Parts,more]

theorem third_fails (h tau : ℝ) (hy : (234/1375:ℝ)^2 ≤ 4*(1/12)*h) :
    ¬ spectral (1/10) (7/24) h (167047/496500) tau := by
  rintro ⟨l,u,_,b,hz|hz⟩
  · norm_num at hz
  · have k : tau ≤ 0.132 := by linarith only [hy,b]
    have w : (1-tau)^2 ≤ 1 := by
      linarith only [mul_nonneg l (show 0 ≤ 2-tau by linarith only [k])]
    linarith only [hz,mul_le_mul_of_nonneg_left w l,k]

/-- Passing these scalar checks does not exhibit any four-form. -/
theorem fourth :
    screen (157/360) (1/12) (109/360) (1/15) (1/9)
      (1845692/4219875) (183/1375) (5843599/16879500) (121/144) (49/250) (2227/18000)
      (3991/9000) (29/25) (1364/3645) (79529/20250) (161199/136400)
      (11/12) (129367/3069000) (43395910304/395718778125) (190947607/131906259375)
      (100467/1512500) (37/1000) (7907/1534500) ∧
    more (1/12) (109/360) (1/15) (1/9) (121/144) (49/250) (2227/18000) (29/25)
      (161199/136400) (11/12) (1845692/4219875) (183/1375) (5843599/16879500)
      (129367/3069000) (43395910304/395718778125) (190947607/131906259375)
      (37/1000) (7907/1534500) (77309/613800) (-4561/2046000) ∧
    spectral (1/12) (109/360) (100467/1512500) (5843599/16879500) (1/5) ∧
    ((29/25:ℝ)+58/27)/36=2233/24300 ∧ (89/972:ℝ)<2233/24300 := by
  norm_num [screen,relaxed,Parts,more,spectral]

end MAAT.Fock.Cap.AB
