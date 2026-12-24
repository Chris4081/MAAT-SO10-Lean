import BFProj.Coupled
import Joint.Supports
import Range91.Strong

/-! No frame, gap, projection or stationarity assumptions on the input. -/
noncomputable section
namespace CPair
open Paper16

theorem unrestricted915475 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x < 91.5475 := by
  obtain ⟨U,_,hx,n,o,_,tr,s,w,diag⟩ := data x unit
  by_contra! h
  have b := Range91.strong _ hx n o tr (by rw [s,p]; norm_num) diag (by linarith only [h,p,w])
  have t := Joint91.close _ hx n (by linarith only [b]) (BFProj.coupled _ hx n)
  linarith only [w,p,t,h]

theorem real915475 (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 91.5475 :=
  unrestricted915475 _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

end CPair
#print axioms CPair.unrestricted915475
#print axioms CPair.real915475
