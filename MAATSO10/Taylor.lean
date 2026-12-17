import MAATSO10.Stationary
noncomputable section
namespace MAAT

def leading (a l : ℝ) (y : Four) := l*(N y)^2+a*P y
def cubicPart (v a b l : ℝ) (x y : Four) := (V v a b l (x+y)-V v a b l (x-y))/2

theorem V_expansion (v a b l : ℝ) (x y : Four) :
    ∃ r s u : ℝ, ∀ t : ℝ, V v a b l (line x y t) =
      V v a b l x + t*r + t^2*s + t^3*u + t^4*leading a l y := by
  obtain ⟨n,hn⟩ := quad_N x y
  obtain ⟨p,q,z,hp⟩ := quart_P x y
  refine ⟨2*l*(N x-v^2)*n+a*p+b*v*(3/8*(op x*op x*op y).trace),
    l*(n^2+2*(N x-v^2)*N y)+a*q+b*v*(3/8*(op y*op y*op x).trace),
    2*l*n*N y+a*z+b*v*C y,?_⟩
  intro t
  have na := hn 1 t
  have pa := hp 1 t
  rw [one_smul] at na pa
  rw [line,V,na,pa,cubicTaylor,V,leading]
  ring

theorem orbit_expansion {v a b l : ℝ} (h : Conditions v a b l)
    {x : Four} (hx : Orbit v x) (y : Four) (t : ℝ) :
    V v a b l (line x y t) = t^2 * (Hess (V v a b l) x (fun _ => y)/2 +
      t*cubicPart v a b l x y + t^2*leading a l y) := by
  obtain ⟨r,s,u,he⟩ := V_expansion v a b l x y
  have hh := line_hessian (poly_smooth (DegreeLE.potential v a b l)) x y
  have hz := stationary_line (poly_smooth (DegreeLE.potential _ _ _ _)) (stationary_V h.1 hx a b l) y
  have hf : V v a b l x = 0 := by
    obtain ⟨hn,hc,hp⟩ := on_orbit hx; simp [V,hn,hc,hp]
  have hl : (V v a b l ∘ line x y) = fun t =>
      0 + t*r + t^2*s + t^3*u + t^4*leading a l y := by rw [← hf]; exact funext he
  rw [hl,derivative_of_four] at hh
  change deriv (V v a b l ∘ line x y) 0 = _ at hz
  rw [hl] at hz
  have d := hasDerivAt_id' (0:ℝ)
  have hr := (((((d.mul_const r).const_add 0).add ((d.pow 2).mul_const s)).add
    ((d.pow 3).mul_const u)).add ((d.pow 4).mul_const (leading a l y))).deriv
  change deriv (fun t => 0 + t*r + t^2*s + t^3*u + t^4*leading a l y) 0 = _ at hr
  rw [hr] at hz
  norm_num at hz
  have hp₁ := he 1
  have hm₁ := he (-1)
  simp only [line,one_smul,neg_one_smul,← sub_eq_add_neg] at hp₁ hm₁
  rw [cubicPart,hp₁,hm₁,he,← hh,hz,hf]
  ring
end MAAT
