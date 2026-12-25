import TBridge

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

theorem w0 (v : Input) : 0 ≤ W v := by
  rw [W_tensor];unfold wedgeSq;positivity

theorem w9 (v : Input) (n : N v = 1) : W v ≤ 1.8 := by
  have a := CPair.affine v n
  have b := (norm_range v n).1
  rw [S_purity] at b
  have e : W v = 2-32*P₁ v+36*P₂ v := Paper16.identity v n
  linarith only [a,b,e]

theorem cubic_cap (u : Input) (b d : ℝ) (hd : 0 < d) (cap : d ≤ 0.1)
    (norm : ∀ t, N (line starState u t) = 1-t*d+t^2)
    (en : ∀ t, energy (line starState u t) = t^2*Q u+t^3*b+t^4*energy u) :
    b ≤ 34.4 ∧ Q u + 2*b + 4*energy u ≤ 43.75 := by
  have a := (uniform (line starState u 1.7)).2.1
  have c := (uniform (line starState u (-1.7))).1
  have f := (uniform (line starState u 2)).2.1
  rw [en,norm] at a c f
  constructor
  · linarith only [a,c,cap,pow_le_pow_left₀ hd.le cap 2]
  · linarith only [f,hd,mul_le_mul_of_nonneg_left cap hd.le]

theorem scale (u : Input) (d r : ℝ) (hd : 0 < d) (cap : d ≤ 0.1)
    (n : N u = 1) (close : N (line starState u d) = 1)
    (eq : level (line starState u d) = 0)
    (val : energy (line starState u d) = d^2*r) (bad : -8 ≤ r) :
    A₁ u / d ≤ 3.9 ∧ -(A₁ u / d) ≤ W u + 2.58 + 0.113*(r+8) := by
  have norm := chord_norm u n hd close
  have pl : N (line starState u 1) = 2-d := by rw [norm];ring
  have mi : N (line starState u (-1)) = 2+d := by rw [norm];ring
  obtain ⟨q,c,j⟩ := level_poly u
  obtain ⟨b,h,_⟩ := energy_poly u
  have f := (uniform (line starState u 1)).2.2.1
  have g := (uniform (line starState u (-1))).2.2.1
  have z (v : Input) : level v ≤ energy v/9 + 31/27*(N v)^2 := by
    unfold level energy;linarith only [w0 v]
  have y := z (line starState u 1)
  have x := z (line starState u (-1))
  rw [pl,j] at f y
  rw [mi,j] at g x
  rw [h] at y x val
  rw [j] at eq
  have a := (uniform u).2.2.2
  rw [n] at a
  have conv : energy u/9 = W u + level u - 31/27 := by
    unfold level energy;rw [n];ring
  have k : 0 < 1-d^2 := by linarith only [pow_le_pow_left₀ hd.le cap 2]
  have k' : 0.99 ≤ 1-d^2 := by linarith only [pow_le_pow_left₀ hd.le cap 2]
  have plus : 0 ≤ 1+d := by positivity
  have minus : 0 ≤ 1-d := by linarith
  have div : d*(A₁ u / d) = A₁ u := mul_div_cancel₀ _ hd.ne'
  have e : A₁ u / d + q+d*c+d^2*level u = 0 := by
    apply mul_left_cancel₀ (pow_pos hd 2).ne'
    linarith only [congrArg (d * ·) div, eq]
  have e' : Q u + d*b + d^2*energy u = r := by
    apply mul_left_cancel₀ (pow_pos hd 2).ne'
    linarith only [val]
  constructor
  · apply le_of_mul_le_mul_left _ k
    linarith only [mul_le_mul_of_nonneg_left f plus,mul_le_mul_of_nonneg_left g minus,
      mul_le_mul_of_nonneg_left a k.le, e, congrArg (d * ·) div,k']
  · apply le_of_mul_le_mul_left _ k
    have rr := mul_le_mul_of_nonneg_right k' (show 0 ≤ r+8 by linarith)
    linarith only [mul_le_mul_of_nonneg_left y plus,mul_le_mul_of_nonneg_left x minus,
      e,congrArg (d * ·) div,e',congrArg ((1-d^2) * ·) conv,k',rr,bad]

end FT
#check FT.w0
#print axioms FT.w0
#check FT.w9
#print axioms FT.w9
#check FT.cubic_cap
#print axioms FT.cubic_cap
#check FT.scale
#print axioms FT.scale
