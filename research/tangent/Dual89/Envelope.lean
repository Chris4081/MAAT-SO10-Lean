import Dual89.Strip
import Dual89.Variance
import BFProj.Coupled
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91

def cap (L : ℝ) := (6-L)^2/12 + (4-L)^2/8

theorem geometric (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (lo : 2.584 ≤ occupation x) (hi : occupation x ≤ 8/3) :
    CPair.wt (CPair.coeff x) + 0.001*Vout x ^ 2 ≤ cap (occupation x) := by
  obtain ⟨hl,_,_,w,q,_⟩ := four x hx unit
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_left lo 4) 2
  have vb : Vout x ≤ 0.71 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hp,q,sq_nonneg (Yout x)]
  have k := projected (M x) (Vout x) _ lo hi (norm_nonneg _) (Real.sqrt_nonneg _) vb (coupled x hx unit)
  unfold cap
  linarith only [w,q,k]

theorem mono {a b : ℝ} (ab : a ≤ b) (hi : b ≤ 4) : cap b ≤ cap a :=
  add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (by linarith only [hi]) (sub_le_sub_left ab 6) 2) (by norm_num))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (sub_nonneg.mpr hi) (sub_le_sub_left ab 4) 2) (by norm_num))

theorem envelope (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    Geom16.W (load x) ≤ cap (L₄ x) := by
  rcases le_or_gt 2.584 (L₄ x) with lo|lo
  · obtain ⟨U,_,hx,n,_,_,_,_,w,_,l⟩ := frame x unit
    have g := geometric _ hx n (l.symm ▸ lo) (l.symm ▸ (variance x unit p).2)
    rw [w,l] at g
    linarith only [g,sq_nonneg (Vout (load (Cut16.move U x)))]
  · exact (wedge x unit p).le.trans ((show (11:ℝ)/9 ≤ cap 2.584 by norm_num [cap]).trans
      (mono lo.le (by norm_num)))

theorem score_bound (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x ≤ 89 + 24*(8/3-L₄ x) + (45/8)*(8/3-L₄ x)^2 := by
  rw [Attack91.score x unit p]
  have e := envelope x unit p
  unfold cap at e
  linarith only [e]

theorem modulus (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972*P₂ x ≤ 89 + 27*distanceSq x + (3645/512)*distanceSq x^2 := by
  rw [(variance x unit p).1]
  linarith only [score_bound x unit p]

theorem cutoff90 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (lo : 2.6254 ≤ L₄ x) : 972 * P₂ x < 90 := by
  rw [Attack91.score x unit p]
  have e := (envelope x unit p).trans (mono lo (by linarith only [(variance x unit p).2]))
  unfold cap at e
  linarith only [e]

theorem endpoint89 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (l : L₄ x = 8/3) : 972 * P₂ x ≤ 89 := by
  have e := score_bound x unit p
  rw [l] at e
  linarith only [e]

end Dual89
#print axioms Dual89.geometric
#print axioms Dual89.envelope
#print axioms Dual89.score_bound
#print axioms Dual89.modulus
#print axioms Dual89.cutoff90
#print axioms Dual89.endpoint89
