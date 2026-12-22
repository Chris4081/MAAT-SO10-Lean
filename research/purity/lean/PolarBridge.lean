import Polar6
import Assembly
noncomputable section
namespace Polar
open SharedJ VB
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def omega (x y : V) : ℂ := x 0*y 1-x 1*y 0+x 2*y 3-x 3*y 2

-- Complex bilinear in x,y. The rotation to the polar basis acts on both slots.
theorem comass (x y : V) : ‖omega x y‖ ≤ ‖x‖*‖y‖ := by
  let a : V := !₂[conj (x 0),conj (x 1),conj (x 2),conj (x 3)]
  let b : V := !₂[y 1,-y 0,y 3,-y 2]
  have e : ⟪a,b⟫_ℂ = omega x y := by
    simp [a,b,omega,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]
    ring
  have ha : ‖a‖=‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [a,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  have hb : ‖b‖=‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [b,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    ring
  rw [← e,← ha,← hb]
  exact norm_inner_le_norm a b

def eval (U : V ≃ₗᵢ[ℂ] V) (x y : V) := omega (U x) (U y)
def pair {n : ℕ} (U : V ≃ₗᵢ[ℂ] V) (x y : Fin n → V) := ∑ i, eval U (x i) (y i)
def energy {n : ℕ} (x : Fin n → V) := ∑ i, ‖x i‖^2

theorem complementary {n : ℕ} (U : V ≃ₗᵢ[ℂ] V) (x y : Fin n → V) :
    ‖pair U x y‖^2 ≤ energy x * energy y := by
  have h (i : Fin n) : ‖eval U (x i) (y i)‖ ≤ ‖x i‖*‖y i‖ := by
    simpa [eval] using comass (U (x i)) (U (y i))
  have g := (norm_sum_le Finset.univ (fun i => eval U (x i) (y i))).trans
    (Finset.sum_le_sum (fun i _ => h i))
  exact (pow_le_pow_left₀ (norm_nonneg _) g 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem gain (s t f : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ord : t ≤ s)
    (un : s^2+t^2=1) (hf : 0 ≤ f) : f/s ≤ f*(s+t) := by
  apply (div_le_iff₀ hs).mpr
  linarith only [mul_nonneg hf (mul_nonneg ht (sub_nonneg.mpr ord)),congrArg (fun x => f*x) un]

-- The original product/mass data can be supplied by an earlier Pieces proof.
-- Its scalar pair and cross hypotheses are discarded.
theorem pieces {L K d j f old s t : ℝ} (a : VB.Pieces L K d j old)
    (U : V ≃ₗᵢ[ℂ] V) (X Y : Fin 4 → V) (A B : Fin 6 → V)
    (hX : energy X=a.x^2) (hY : energy Y=a.y^2) (hxy : 0 ≤ a.x*a.y)
    (part : a.P ≤ energy A) (sum : energy A + energy B = a.P+a.Q)
    (total : f*(s+t)=‖2*pair U X Y+2*pair U A B‖) :
    Nonempty (VB.Pieces L K d j (f*(s+t))) := by
  have h := complementary U X Y
  rw [hX,hY,←mul_pow] at h
  have q := le_of_sq_le_sq h hxy
  have g := complementary U A B
  refine ⟨⟨a.x,a.y,a.P,a.Q,a.A,a.B,a.mid,2*‖pair U A B‖,a.pos,a.weights,a.sum,
    a.left,a.cap,a.prod,?_,?_,?_⟩⟩
  · rw [total]
    have w := norm_add_le (2*pair U X Y) (2*pair U A B)
    rw [norm_mul,norm_mul,Complex.norm_ofNat] at w
    linarith only [q,w]
  · have u := a.pos
    apply le_of_sq_le_sq _ (by linarith [u.1,u.2])
    rw [←sum]
    linarith only [g,sq_nonneg (energy A-energy B)]
  · intro o
    have e : energy B = a.P+a.Q-energy A := by linarith
    rw [e] at g
    linarith only [g,mul_nonneg (sub_nonneg.mpr part) (sub_nonneg.mpr o),sq_nonneg (energy A-a.P)]
#print axioms comass
#print axioms complementary
#print axioms gain
#print axioms pieces
end Polar
