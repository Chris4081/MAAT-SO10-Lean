import Attack91.Intrinsic
import Joint.Maximum
import Spec91.Strong
import Proj91.Close

/-! No chosen basis, mass bounds, stationarity or pairing hypothesis. -/
noncomputable section
namespace Attack91
open Paper16 Purity16 CPair
set_option maxHeartbeats 4200000

theorem upper (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x < 91.4 := by
  obtain ⟨U,_,hx,n,_,o,tr,s,w,diag,_⟩ := frame x unit
  by_contra! h
  have b := Spec91.strong _ hx n o tr (by rw [s,p]; norm_num) diag
    (by linarith only [h,score x unit p,w])
  have t := Proj91.close _ hx n 2.5695 (by norm_num) (by norm_num) b (BFProj.coupled _ hx n)
  linarith only [w,score x unit p,t,h]

theorem real_upper (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 91.4 :=
  upper _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

theorem maximum :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} m ∧
      89 ≤ 972*m ∧ 972*m < 91.4 := by
  obtain ⟨m,hm,l,_⟩ := PairLift.maximum915475
  obtain ⟨x,n,p,q⟩ := hm.1
  exact ⟨m,hm,l,q ▸ upper x n p⟩

theorem window (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : 11/9 ≤ Geom16.W (load x)) :
    2.495 ≤ L₄ x ∧ L₄ x < 2.5853 := by
  obtain ⟨U,_,hx,n,_,o,tr,s,w,diag,e⟩ := frame x unit
  rw [←e]
  refine ⟨Spec91.target _ hx n o tr (by rw [s,p]; norm_num) diag (w.symm ▸ h),?_⟩
  by_contra! b
  have t := Proj91.close _ hx n 2.5853 (by norm_num) (by norm_num) b (BFProj.coupled _ hx n)
  linarith only [w,h,t]

theorem cloud16 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : 91 ≤ 972 * P₂ x) : 2.40 < L₄ x := by
  linarith only [(window x unit p ((threshold x unit p).mp h)).1]

theorem necessary (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : 91 ≤ 972 * P₂ x) :
    11/9 ≤ Geom16.W (load x) ∧ Geom16.W (load x) < 167/135 ∧
    2.495 ≤ L₄ x ∧ L₄ x < 2.5853 ∧
    ∀ U : Orbit16.Matrix10, Unitary16.Unitary U → Cut16.InBox (Cut16.move U x) →
      Paper16.mass (Cut16.move U x) 2 < K (Cut16.move U x) := by
  have w := (threshold x unit p).mp h
  exact ⟨w,by linarith only [score x unit p,upper x unit p],(window x unit p w).1,
    (window x unit p w).2,Cut16.outside x unit p h⟩

end Attack91
#print axioms Attack91.upper
#print axioms Attack91.real_upper
#print axioms Attack91.maximum
#print axioms Attack91.window
#print axioms Attack91.cloud16
#print axioms Attack91.necessary
