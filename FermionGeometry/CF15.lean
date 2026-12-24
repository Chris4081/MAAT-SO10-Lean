import FermionGeometry.Poly15
noncomputable section
namespace High15
set_option maxHeartbeats 6500000

theorem poly {L ρ : ℝ} (l : 0.5 ≤ L) (u : L ≤ 1) (r : ρ^2=L*(1-L)) :
    1.62 ≤ cap L ∧ cap L*(cap L-1-0.57522) ≥ (cap L-2*0.57522)*ρ := by
  have b : 1.62 ≤ cap L := by
    unfold cap
    linarith only [u,mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr u)]
  refine ⟨b,?_⟩
  have h : 0 ≤ gap L := by
    rcases le_total L 0.8 with t | t
    · exact segment0 L l t
    · exact segment1 L t u
  unfold gap at h
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by linarith))
  rw [mul_pow,r]
  linarith only [h]

-- Projection of J F' to pure CE rows has squared mass r.
-- For the total mass j the leading two singular directions can be used
-- in a different frame. Only the invariant j is transferred.
theorem pure_bound {a t r j x y : ℝ}
    (p : r ≤ a*(1-t)+(1-a)*t) (d : j-r ≤ (x+y)^2)
    (xs : x^2=a*t) (ys : y^2=(1-a)*(1-t)) : j+r ≤ 2 := by
  linarith only [p,d,xs,ys,sq_nonneg (x-y)]

theorem singular_bound {L ρ t j x y : ℝ}
    (pr : 0 ≤ ρ) (hr : ρ^2=L*(1-L))
    (p : j ≤ L*(1-t)+(1-L)*t+(x+y)^2)
    (xs : x^2=L*t) (ys : y^2=(1-L)*(1-t)) : j ≤ 1+ρ := by
  have h : 2*x*y ≤ ρ := by
    apply le_of_sq_le_sq _ pr
    have e : (2*x*y)^2 = 4*ρ^2*t*(1-t) := by
      rw [mul_pow,mul_pow,xs,ys,hr];ring
    linarith only [e,sq_nonneg (ρ*(2*t-1))]
  linarith only [h,p,xs,ys]

theorem two_costs {d U A a b u v z : ℝ}
    (dn : 0 ≤ d) (U0 : 0 < U) (UA : 0 < U-A)
    (test : z^2 ≤ 4*d*(a*u+b*v)^2)
    (det : U*a^2+(U-A)*b^2 ≤ (U-A)*U) :
    z^2 ≤ 4*d*((U-A)*u^2+U*v^2) := by
  have t : 0 ≤ (U-A)*u^2+U*v^2 := by positivity
  have g : (a*u+b*v)^2 ≤ (U-A)*u^2+U*v^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos UA U0)
    linarith only [sq_nonneg (U*a*v-(U-A)*b*u),mul_le_mul_of_nonneg_right det t]
  exact test.trans (mul_le_mul_of_nonneg_left g (by positivity))

structure CF (L z η : ℝ) : Prop where
  low : 0.5 ≤ L
  high : L ≤ 1
  split : ∃ ρ a b u v : ℝ, ρ^2=L*(1-L) ∧
    a^2+b^2 ≤ 1+ρ ∧ 2*a^2+b^2 ≤ 2 ∧
    u^2+v^2=0.27145 ∧ η^2 ≤ 0.0982*u^2 ∧
    z^2 ≤ 4*0.1263*(a*u+b*v)^2

theorem cf {L z η : ℝ} (h : CF L z η) :
    0.65461*z^2+1.93716*η^2 ≤ 0.65461*4*0.1263*0.27145*cap L := by
  obtain ⟨ρ,a,b,u,v,t,j,r,m,k,test⟩ := h.split
  obtain ⟨hn,top⟩ := poly h.low h.high t
  have det : cap L*a^2+(cap L-0.57522)*b^2 ≤ (cap L-0.57522)*cap L := by
    linarith only [top,r,mul_le_mul_of_nonneg_left j (show 0 ≤ cap L-2*0.57522 by linarith)]
  have w := two_costs (by norm_num) (by linarith) (by linarith) test det
  linarith only [w,k,sq_nonneg u,congrArg (fun x => cap L*x) m]
end High15
