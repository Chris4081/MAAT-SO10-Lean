import SpinBasis

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def nx (a b : ℂ) : ℝ := 2*(a*conj b).re
def ny (a b : ℂ) : ℝ := 2*(a*conj b).im
def nz (a b : ℂ) : ℝ := ‖a‖^2-‖b‖^2

theorem circle_iff (a b : ℂ) : Circle a b ↔ ‖a‖^2+‖b‖^2=1 := by
  rw [Circle,mul_comm (conj a),mul_comm (conj b),Complex.mul_conj,Complex.mul_conj,
    Complex.sq_norm,Complex.sq_norm,←Complex.ofReal_add, Complex.ofReal_eq_one]

theorem on_sphere (a b : ℂ) (h : Circle a b) :
    nx a b ^ 2 + ny a b ^ 2 + nz a b ^ 2 = 1 := by
  have e := (circle_iff _ _).mp h
  simp only [nx,ny,nz,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im] at e ⊢
  linear_combination (a.re*a.re+a.im*a.im+(b.re*b.re+b.im*b.im)+1)*e

theorem full_sphere (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    ∃ a b : ℂ, Circle a b ∧ nx a b = x ∧ ny a b = y ∧ nz a b = z := by
  by_cases k : z = -1
  · have u : x = 0 := by nlinarith [sq_nonneg y]
    have v : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨0,1,by simp [Circle], by simp [nx,u],by simp [ny,v],by simp [nz,k]⟩
  have l : -1 ≤ z := by nlinarith [sq_nonneg x,sq_nonneg y]
  have p : 0 < (1+z)/2 := by linarith [lt_of_le_of_ne l (Ne.symm k)]
  let r := Real.sqrt ((1+z)/2)
  have rp : 0 < r := Real.sqrt_pos.mpr p
  have rr : r^2=(1+z)/2 := Real.sq_sqrt p.le
  let b : ℂ := ⟨x/(2*r),-y/(2*r)⟩
  have aa : ‖(r:ℂ)‖^2=(1+z)/2 := by rw [Complex.norm_real,Real.norm_eq_abs, sq_abs,rr]
  have bb : ‖b‖^2=(1-z)/2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x/(2*r)*(x/(2*r))+ -y/(2*r)*(-y/(2*r)) = _
    field_simp
    nlinarith [congrArg (fun t : ℝ => t*z) rr]
  refine ⟨r,b,(circle_iff _ _).mpr (by rw [aa,bb];ring),?_,?_,by rw [nz,aa,bb];ring⟩
  · simp [nx,b];field_simp
  · simp [ny,b];field_simp

def center (u v : ℂ) := (‖u‖^2+‖v‖^2)/2
def dx (u v : ℂ) := (conj u*v).re
def dy (u v : ℂ) := (conj u*v).im
def dz (u v : ℂ) := (‖u‖^2-‖v‖^2)/2

theorem intensities (a b : ℂ) (h : Circle a b) (u v : ℂ) :
    ‖a*u+b*v‖^2 = center u v + (nx a b*dx u v + ny a b*dy u v + nz a b*dz u v) ∧
    ‖conj a*v + -conj b*u‖^2 = center u v - (nx a b*dx u v + ny a b*dy u v + nz a b*dz u v) := by
  have e := (circle_iff _ _).mp h
  simp only [nx,ny,nz,dx,dy,dz,center,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im] at e ⊢
  constructor <;> linear_combination (u.re^2+u.im^2+v.re^2+v.im^2)/2*e

end BasisF
#check BasisF.circle_iff
#print axioms BasisF.circle_iff
#check BasisF.on_sphere
#print axioms BasisF.on_sphere
#check BasisF.full_sphere
#print axioms BasisF.full_sphere
#check BasisF.intensities
#print axioms BasisF.intensities
