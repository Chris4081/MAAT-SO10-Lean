import Spectral
noncomputable section
namespace Polar
set_option maxHeartbeats 6000000

-- Positive top eigenvector on the three paired coordinates.
-- Its last coordinate is chosen to have minimum modulus.
theorem eigen (a b c u v w k : ℝ)
    (unit : a^2+b^2+c^2=1) (un : u^2+v^2+w^2=1)
    (ray : k=2*(a*v*w+b*u*w+c*u*v)) :
    k^2 ≤ 1+2*w^2-3*w^4 := by
  have eq : k^2+4*((a*u*w-b*v*w)^2+(a*u*v-c*v*w)^2+(b*u*v-c*u*w)^2)
      +(u^2-v^2)^2=1+2*w^2-3*w^4 := by
    rw [ray]
    linear_combination 4*((v*w)^2+(u*w)^2+(u*v)^2)*unit + (u^2+v^2+3*w^2+1)*un
  linarith only [eq,sq_nonneg (u^2-v^2),sq_nonneg (a*u*w-b*v*w),
    sq_nonneg (a*u*v-c*v*w),sq_nonneg (b*u*v-c*u*w)]

theorem outer (a b c x y w : ℝ)
    (min1 : c^2 ≤ a^2) (min2 : c^2 ≤ b^2) (unit : x+y+w=1)
    (nx : 0 ≤ x) (ny : 0 ≤ y) :
    (1-a^2)*x+(1-b^2)*y+(1-c^2)*w ≤ 1-c^2 := by
  linarith only [unit,congrArg (fun z => c^2*z) unit,
    mul_le_mul_of_nonneg_right min1 nx,mul_le_mul_of_nonneg_right min2 ny]

-- q is the C^2 coefficient, U is the real top mass fraction, X is
-- the squared projected norm of the normalized Riesz vector.
structure Top (q U X : ℝ) where
  k : ℝ
  t : ℝ
  z : ℝ
  eig : k^2-k*t+t^2=1
  ord : t ≤ k
  un : U ≤ 1
  ray : q ≤ k*U+t*(1-U)
  min : k^2 ≤ 1+2*z-3*z^2
  proj : 2*X ≤ 1-z

theorem mass {q U X : ℝ} (a : Top q U X) (hq : 1 < q) :
    1/2 ≤ U ∧ 3*q^2 ≤ 4*(1-U+U^2) ∧ (q-1) ≤ (1-2*X)*(2*U-1) := by
  obtain ⟨k,t,z,e,o,u,r,m,p⟩ := a
  have s : k+t ≤ 2 := by nlinarith only [e,sq_nonneg (k-t),sq_nonneg (k+t-2)]
  have l : 1/2 ≤ U := by
    by_contra! h
    linarith only [s,r,hq,mul_nonneg (sub_nonneg.mpr o) (sub_nonneg.mpr h.le)]
  have g : k-1 ≤ 1-2*X := by linarith only [m,p,sq_nonneg (k-1),sq_nonneg z]
  refine ⟨l,?_,?_⟩
  · have h := pow_le_pow_left₀ (show 0 ≤ q by linarith) r 2
    linarith only [h,congrArg (fun v => v*(1-U+U^2)) e,
      sq_nonneg ((2*k-t)*(1-U)-(2*t-k)*U)]
  · linarith only [r,mul_le_mul_of_nonneg_right g (show 0 ≤ 2*U-1 by linarith),
      mul_le_mul_of_nonneg_right s (sub_nonneg.mpr u)]

theorem trade {q U X : ℝ} (a : Top q U X) (hq : 1.0396 ≤ q) :
    0.746 ≤ U ∧ X ≤ 0.5-0.0792+0.0792*(2*U-1) := by
  obtain ⟨h,p,l⟩ := mass a (by linarith)
  have low : 0.746 ≤ U := by
    by_contra! b
    linarith only [p,b,mul_nonneg (sub_nonneg.mpr b.le) (sub_nonneg.mpr h),
      pow_le_pow_left₀ (by norm_num) hq 2]
  refine ⟨low,?_⟩
  by_contra! b
  linarith only [l,hq,mul_pos (sub_pos.mpr b) (show 0 < 2*U-1 by linarith),sq_nonneg (2*U-1.5)]

#print axioms eigen
#print axioms outer
#print axioms mass
#print axioms trade
end Polar
