import PolarBridge
noncomputable section
namespace Polar
open SharedJ
set_option maxHeartbeats 4100000
def cols {n : ℕ} (U : V ≃ₗᵢ[ℂ] V) (x y : Fin n → V) : W :=
  ∑ i, wedge (U (x i)) (U (y i))

def dual : W →ₗ[ℂ] ℂ where
  toFun x := x 0+x 5
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem onCols {n : ℕ} (U : V ≃ₗᵢ[ℂ] V) (x y : Fin n → V) :
    dual (cols U x y) = pair U x y := by
  unfold cols pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [dual,wedge,eval,omega]
  ring

def orient (f s t : ℝ) : W := !₂[↑(f*s),0,0,0,0,↑(f*t)]

theorem phase {s t f : ℝ} (nf : 0 ≤ f) (ns : 0 ≤ s) (nt : 0 ≤ t)
    (U : V ≃ₗᵢ[ℂ] V) (X Y : Fin 4 → V) (A B : Fin 6 → V)
    (p : ℂ) (unit : ‖p‖=1)
    (rep : (2:ℂ) • cols U X Y + (2:ℂ) • cols U A B = p • orient f s t) :
    f*(s+t)=‖2*pair U X Y+2*pair U A B‖ := by
  have eq := congrArg dual rep
  rw [map_add,map_smul,map_smul,map_smul,onCols,onCols,smul_eq_mul,smul_eq_mul,smul_eq_mul] at eq
  have h : dual (orient f s t) = ↑(f*(s+t)) := by
    simp [dual,orient]
    ring
  rw [eq,h,norm_mul,unit,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem fixed {s t w r old : ℝ} (a : VB.Pieces 0.8 1.4 1 (5937/4585) old)
    (U : V ≃ₗᵢ[ℂ] V) (X Y : Fin 4 → V) (A B : Fin 6 → V)
    (hX : energy X=a.x^2) (hY : energy Y=a.y^2) (hxy : 0 ≤ a.x*a.y)
    (part : a.P ≤ energy A) (sum : energy A + energy B = a.P+a.Q)
    (p : ℂ) (unit : ‖p‖=1)
    (rep : (2:ℂ) • cols U X Y + (2:ℂ) • cols U A B = p • orient (528/917) s t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ord : t^2 ≤ s^2)
    (un : s^2+t^2=1) (mass : (528/917)*s ≤ w)
    (proj : r ≤ t^2*w+s^2*(1-w)) :
    0.9133 < s ∧ r < 0.482714 := by
  have pr := phase (by norm_num) hs ht U X Y A B p unit rep
  obtain ⟨b⟩ := pieces a U X Y A B hX hY hxy part sum pr
  exact Polar6.projection s t w r b hs ht ord un mass proj

-- In the four-parameter family of section 3 of Beweis.md, the polar
-- support exceeds the constant obtained for unit 2-forms.
theorem distinct :
    let a : ℝ := 2
    let b : ℝ := 1
    let c : ℝ := 4
    let d : ℝ := 4
    let n := a^2+b^2+c^2+d^2
    let j := (0.8*a^2+0.2*b^2+c^2+d^2+0.8*c*d)/n
    let f := 2*(a*c+b*d)/n
    j+0.35*f=283/185 ∧ 1.4995 < j+0.35*f ∧ j+0.35*f < 1.561 := by
  norm_num

#print axioms distinct
#print axioms onCols
#print axioms phase
#print axioms fixed
end Polar
