import Connect.Gradient
import Connect.ClosestChart

/- Interpolate exactly at t=±1 in the normalized chord direction.
   There is no assumption about a matrix representation of the Hessian. -/
noncomputable section
namespace Connect
open FieldHessian Paper16 Orbit89 Orbit16
open scoped Matrix
set_option maxHeartbeats 6000000

def Q (u : Input) := deriv (deriv (fun t => energy (line starState u t))) 0 / 2
def A₁ (u : Input) := deriv (fun t => level (line starState u t)) 0
def radialSq (u : Input) := (∑ i, inner ℝ (starState i) (u i))^2
def Normal (u : Input) : Prop :=
  ∀ A : Matrix10, (Matrix.of A)ᴴ = -(Matrix.of A) →
    (∑ i, inner ℝ (u i) (generator A starState i)) = 0

def margin (u : Input) := -12*(N u-radialSq u) + 729/64 * (A₁ u)^2 - Q u

theorem energy_poly (u : Input) :
    ∃ c : ℝ, (∀ t : ℝ, energy (line starState u t) =
       t^2*Q u + t^3*c + t^4*energy u) ∧
       HasDerivAt (deriv (fun t => energy (line starState u t))) (2*Q u) 0 := by
  obtain ⟨l,q,c,p⟩ := (quartics starState u).1
  obtain ⟨a,b⟩ := poly_deriv p
  have z : l = 0 := a.unique (grad_zero u)
  have he : Q u = q := by unfold Q;rw [b.deriv];ring
  refine ⟨c,fun t => ?_,he.symm ▸ b⟩
  have e := p t
  simpa only [base_value.1,z,he,mul_zero,zero_add] using e

theorem level_poly (u : Input) :
    ∃ q c : ℝ, ∀ t : ℝ, level (line starState u t) =
       t*A₁ u + t^2*q + t^3*c + t^4*level u := by
  obtain ⟨l,q,c,p⟩ := (quartics starState u).2
  have e : A₁ u = l := (poly_deriv p).1.deriv
  exact ⟨q,c,fun t => by simpa only [e,base_value.2,zero_add] using p t⟩

theorem chord_norm (u : Input) (n : N u = 1) {d : ℝ} (pos : 0 < d)
    (close : N (line starState u d) = 1) (t : ℝ) :
    N (line starState u t) = 1-t*d+t^2 := by
  have h := n_line starState u d
  rw [n,star_values.1,close] at h
  have a : N (line starState u 1) - 1 - 1 = -d := by
    apply mul_left_cancel₀ pos.ne'
    linarith only [h]
  rw [n_line,star_values.1,n,a]
  ring

theorem chord_scalar {d l q c e : ℝ} (p : 0 < d) (cap : d ≤ 0.1)
    (z : d*l+d^2*q+d^3*c+d^4*e=0)
    (a : -(13/27)*(2-d)^2 ≤ l+q+c+e) (b : l+q+c+e ≤ (52/27)*(2-d)^2)
    (f : -(13/27)*(2+d)^2 ≤ -l+q-c+e) (g : -l+q-c+e ≤ (52/27)*(2+d)^2)
    (i : -(13/27) ≤ e) (j : e ≤ 52/27) :
    l^2 ≤ (8.22*d)^2 := by
  have k : 1-d^2 > 0 := by linarith only [pow_le_pow_left₀ p.le cap 2]
  have z' : l+d*q+d^2*c+d^3*e=0 := by
    apply mul_left_cancel₀ p.ne'
    linarith only [z]
  have sm : 0 ≤ d*(0.01-d^2) := mul_nonneg p.le (by linarith only [pow_le_pow_left₀ p.le cap 2])
  have plus : 0 ≤ d*(1+d) := by positivity
  have minus : 0 ≤ d*(1-d) := mul_nonneg p.le (by linarith only [cap])
  have lo : -(8.22*d) ≤ l := by
    apply le_of_mul_le_mul_left _ k
    linarith only [mul_le_mul_of_nonneg_left b plus,mul_le_mul_of_nonneg_left g minus,
      mul_le_mul_of_nonneg_left i (mul_pos p k).le,z',p,sm]
  have hi : l ≤ 8.22*d := by
    apply le_of_mul_le_mul_left _ k
    linarith only [mul_le_mul_of_nonneg_left a plus,mul_le_mul_of_nonneg_left f minus,
      mul_le_mul_of_nonneg_left j (mul_pos p k).le,z',p,sm]
  linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem chord_control (u : Input) (n : N u = 1) {d : ℝ} (p : 0 < d) (cap : d ≤ 0.1)
    (close : N (line starState u d) = 1) (eq : level (line starState u d) = 0) :
    (A₁ u)^2 ≤ (8.22*d)^2 ∧
    energy (line starState u d) ≤ d^2*(Q u + 45*d + 7*d^2) := by
  obtain ⟨w₁,w₂,w₃,w₄⟩ := uniform (line starState u 1)
  obtain ⟨v₁,v₂,v₃,v₄⟩ := uniform (line starState u (-1))
  obtain ⟨_,r,s,t⟩ := uniform u
  rw [n] at r s t
  have norm := chord_norm u n p close
  have pl : N (line starState u 1) = 2-d := by rw [norm];ring
  have mi : N (line starState u (-1)) = 2+d := by rw [norm];ring
  obtain ⟨q,c,j⟩ := level_poly u
  obtain ⟨b,h,_⟩ := energy_poly u
  rw [pl,h] at w₂
  rw [mi,h] at v₁
  rw [pl,j] at w₃ w₄
  rw [mi,j] at v₃ v₄
  rw [j] at eq
  have z : b ≤ 45 := by linarith only [w₂,v₁,cap,pow_le_pow_left₀ p.le cap 2]
  constructor
  · exact chord_scalar p cap eq (by linarith only [w₃]) (by linarith only [w₄])
      (by linarith only [v₃]) (by linarith only [v₄]) (by linarith only [s]) (by linarith only [t])
  · rw [h]
    linarith only [mul_le_mul_of_nonneg_left z (pow_pos p 3).le,
      mul_le_mul_of_nonneg_left r (pow_pos p 4).le]

theorem signed_chord (u : Input) (n : N u = 1) {d : ℝ} (p : 0 < d) (cap : d ≤ 0.098)
    (close : N (line starState u d) = 1) (eq : level (line starState u d) = 0)
    (rad : ∑ i, inner ℝ (starState i) (u i) = -d/2) :
    energy (line starState u d) ≤ d^2*(-0.1 - margin u) := by
  obtain ⟨s,e⟩ := chord_control u n p (by linarith only [cap]) close eq
  have u1 : Q u + 45*d + 7*d^2 ≤ -0.1 - margin u := by
    unfold margin radialSq
    rw [rad,n]
    linarith only [cap,pow_le_pow_left₀ p.le cap 2,s]
  exact e.trans (mul_le_mul_of_nonneg_left u1 (sq_nonneg _))
end Connect
#check Connect.energy_poly
#print axioms Connect.energy_poly
#check Connect.level_poly
#print axioms Connect.level_poly
#check Connect.chord_norm
#print axioms Connect.chord_norm
#check Connect.chord_scalar
#print axioms Connect.chord_scalar
#check Connect.chord_control
#print axioms Connect.chord_control
#check Connect.signed_chord
#print axioms Connect.signed_chord
