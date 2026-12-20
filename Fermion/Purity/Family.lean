import MAATSO10.Fermion
import MAATSO10.Binary
import MAATSO10.TableRef
import Purity.Rest
import Purity.Yang
import Purity.Minus
import Purity.Trial

/-! The distinguished pair product has weight a and the nine others weight b.
All identities use MAAT.Four, including the off-diagonal entries of T. -/
noncomputable section
namespace MAAT.Sample
open MAAT.Fermion
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

def R := integerForm Restf
def model (a b : ℝ) : Four := a • unitBlade + b • R
def unit (s : ℝ) := 1 / Real.sqrt (1+9*s^2)
def signed (s : ℝ) := model (unit s) (s*unit s)

lemma yForm : model 1 1 = integerForm Yangf := by
  funext i
  simp only [model,unitBlade,R,integerForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    simpleCoeff,Restf,Yangf]
  split_ifs <;> norm_num

lemma mForm : model (-1) 1 = integerForm Minusf := by
  funext i
  simp only [model,unitBlade,R,integerForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    simpleCoeff,Restf,Minusf]
  split_ifs <;> norm_num

lemma tForm : model 3 1 = integerForm Trialf := by
  funext i
  simp only [model,unitBlade,R,integerForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    simpleCoeff,Restf,Trialf]
  split_ifs <;> norm_num

lemma base : N unitBlade = 1 ∧ D unitBlade = 0 ∧ P unitBlade = 0 := by
  have h : data4 unitBlade = (1,0,0,0,0) := rRefdata
  simp only [data4,Prod.mk.injEq] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma restData : N R = 9 ∧ D R = 192 ∧ P R = 264 := by
  have h := Restdata
  simp only [data4,Prod.mk.injEq] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma yData : N (model 1 1) = 10 ∧ D (model 1 1) = 240 ∧ P (model 1 1) = 300 := by
  rw [yForm]
  have h := Yangdata
  simp only [data4,Prod.mk.injEq] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma mData : D (model (-1) 1) = 240 ∧ P (model (-1) 1) = 396 := by
  rw [mForm]
  have h := Minusdata
  simp only [data4,Prod.mk.injEq] at h
  exact ⟨h.2.1,h.2.2.1⟩

lemma tData : D (model 3 1) = 624 ∧ P (model 3 1) = 876 := by
  rw [tForm]
  have h := Trialdata
  simp only [data4,Prod.mk.injEq] at h
  exact ⟨h.2.1,h.2.2.1⟩

theorem norm_model (a b : ℝ) : N (model a b) = a^2 + 9*b^2 := by
  obtain ⟨c,h⟩ := quad_N unitBlade R
  change ∀ x y, N (model x y) = _ at h
  have z : c = 0 := by linarith only [h 1 1,base.1,restData.1,yData.1]
  rw [h,base.1,restData.1,z]
  ring

theorem d_model (a b : ℝ) : D (model a b) = 48*a^2*b^2+192*b^4 := by
  obtain ⟨u,v,w,h⟩ := quart_D unitBlade R
  change ∀ x y, D (model x y) = _ at h
  have h1 := h 1 1
  have h2 := h (-1) 1
  have h3 := h 3 1
  rw [base.2.1,restData.2.1,yData.2.1] at h1
  rw [base.2.1,restData.2.1,mData.1] at h2
  rw [base.2.1,restData.2.1,tData.1] at h3
  have hu : u = 0 := by linarith
  have hv : v = 48 := by linarith
  have hw : w = 0 := by linarith
  rw [h,base.2.1,restData.2.1,hu,hv,hw]
  ring

theorem p_model (a b : ℝ) : P (model a b) = 84*a^2*b^2-48*a*b^3+264*b^4 := by
  obtain ⟨u,v,w,h⟩ := quart_P unitBlade R
  change ∀ x y, P (model x y) = _ at h
  have h1 := h 1 1
  have h2 := h (-1) 1
  have h3 := h 3 1
  rw [base.2.2,restData.2.2,yData.2.2] at h1
  rw [base.2.2,restData.2.2,mData.2] at h2
  rw [base.2.2,restData.2.2,tData.2] at h3
  have hu : u = 0 := by linarith
  have hv : v = 84 := by linarith
  have hw : w = -48 := by linarith
  rw [h,base.2.2,restData.2.2,hu,hv,hw]
  ring

theorem purity_formula (a b : ℝ) :
    purity (gamma₁ (model a b)) = (a^4+6*a^2*b^2+33*b^4)/4 ∧
    purity (gamma₂ (model a b)) = (a^4+4*a^2*b^2+8*a*b^3+37*b^4)/6 := by
  have d := d_model a b
  have p := p_model a b
  unfold D at d
  unfold P at p
  rw [norm_model] at d p
  obtain ⟨e,f⟩ := purities (model a b)
  constructor
  · linarith only [e,d]
  · linarith only [f,p]

end MAAT.Sample
