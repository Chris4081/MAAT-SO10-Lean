import MAATSO10.Odd
import MAATSO10.Rank
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
noncomputable section
namespace MAAT

theorem poly_smooth {n : ℕ} {f : Four → ℝ} (hf : DegreeLE n f) : ContDiff ℝ 2 f := by
  obtain ⟨p,hd,hp⟩ := hf
  rw [← funext hp]
  clear hp hd
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p i h => simp only [map_mul,MvPolynomial.eval_X]; exact h.mul (contDiff_apply ℝ ℝ _)

def Hess (f : Four → ℝ) (x : Four) := iteratedFDeriv ℝ 2 f x

def line (x y : Four) (t : ℝ) := x+t • y

theorem smooth_line (x y : Four) : ContDiff ℝ 2 (line x y) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem line_deriv (x y : Four) : deriv (line x y) = fun _ => y := by
  ext t : 1
  apply HasDerivAt.deriv
  simpa only [line,one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x

theorem line_hessian {f : Four → ℝ} (hf : ContDiff ℝ 2 f) (x y : Four) :
    iteratedDeriv 2 (f ∘ line x y) 0 = Hess f x (fun _ => y) := by
  rw [iteratedDeriv_vcomp_two hf.contDiffAt (smooth_line x y).contDiffAt,
    show iteratedDeriv 2 (line x y) = deriv (iteratedDeriv 1 (line x y)) from
      iteratedDeriv_succ, iteratedDeriv_one,line_deriv]
  simp [Hess,line]

theorem same_curv {f g : Four → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {x : Four} (he : Hess f x = Hess g x) (y : Four) :
    iteratedDeriv 2 (fun t => f (line x y t) - g (line x y t)) 0 = 0 := by
  change iteratedDeriv 2 ((f ∘ line x y) - (g ∘ line x y)) 0 = _
  rw [iteratedDeriv_sub (hf.comp (smooth_line x y)).contDiffAt
    (hg.comp (smooth_line x y)).contDiffAt,line_hessian hf,line_hessian hg,he,sub_self]

theorem radial_eval (v a b l r : ℝ) :
    V v a b l (X₀ r) = l*(r^2-v^2)^2 := by
  obtain ⟨hn,hc,hp⟩ := reference_data r
  simp [V,hn,hc,hp]

theorem radial_test {v a b l : ℝ} {f : Four → ℝ} (hf : ContDiff ℝ 2 f) (hv : 0 < v)
    (hm : GlobalAt f (X₀ v)) (he : Hess f (X₀ v) = Hess (V v a b l) (X₀ v))
    {c p q : ℝ} (hr : ∀ r, f (X₀ r) - V v a b l (X₀ r) = c+p*r^2+q*r^4) :
    p = 0 ∧ q = 0 := by
  have minR : IsLocalMin (fun r => f (X₀ r)) v :=
    (show IsMinOn (fun r => f (X₀ r)) Set.univ v from fun r _ => hm _).isLocalMin
      (Filter.univ_mem)
  have der : HasDerivAt (fun r => f (X₀ r)) (2*v*p+4*v^3*q) v := by
    have rr : (fun r => f (X₀ r)) = fun r => c+p*r^2+q*r^4+l*(r^2-v^2)^2 := by
      ext r
      rw [← radial_eval v a b l r,← hr]; ring
    rw [rr]
    have u := hasDerivAt_id' v
    convert (((((u.pow 2).const_mul p).const_add c).add ((u.pow 4).const_mul q)).add
       ((((u.pow 2).sub_const (v^2)).pow 2).const_mul l)) using 1
    norm_num; ring
  apply radial_unique hv (minR.hasDerivAt_eq_zero der)
  have hh := same_curv hf (by simpa using smoothV v a b l 2) he unitBlade
  have line_eq : ∀ t, line (X₀ v) unitBlade t = X₀ (v+t) := by
    intro t; simp only [line,X₀,add_smul]
  simp only [line_eq,hr] at hh
  have d : deriv (fun t => c+p*(v+t)^2+q*(v+t)^4) =
      fun t => 2*p*(v+t)+4*q*(v+t)^3 := by
    ext t
    apply HasDerivAt.deriv
    have u := (hasDerivAt_id' t).const_add v
    convert (((u.pow 2).const_mul p).const_add c).add ((u.pow 4).const_mul q) using 1
    norm_num; ring
  have u := (hasDerivAt_id' (0:ℝ)).const_add v
  have dd := ((u.const_mul (2*p)).add ((u.pow 3).const_mul (4*q))).deriv
  change deriv (fun t => 2*p*(v+t)+4*q*(v+t)^3) 0 = _ at dd
  rw [show (2 : ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,d,dd] at hh
  norm_num at hh
  linarith
end MAAT
