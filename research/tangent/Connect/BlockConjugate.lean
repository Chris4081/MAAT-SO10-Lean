import Connect.Polynomial
import Connect.BlockLaw

/- Real structure of the physical tensors and both Taylor coefficients.
   The opposite parity terms drop out before any Hessian table is used. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 FieldHessian
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 4200000

def reflectInput (u : Input) : Input := fun k => conj (u k)

theorem reflect_inner (x y : ℂ) : inner ℝ (conj x) y = inner ℝ x (conj y) := by
  have eq : ‖conj x + y‖^2 = ‖x + conj y‖^2 := by
    conv_rhs => rw [← RCLike.norm_conj (x+conj y)]
    simp
  simp only [norm_add_sq_real,RCLike.norm_conj] at eq
  linarith only [eq]

theorem reflect_star (k : Fin 210) : conj (starState k) = starState k := by
  simp only [starState,PairLift.lift,Purity16.read,PairLift.state,PiLp.toLp_apply,map_sum,
    apply_ite (conj : ℂ → ℂ),Complex.conj_ofReal,map_zero]

theorem reflect_orient (v : Four) : conj (orient v) = orient v := by
  have vr (s : Finset Orb) : conj (vac s) = vac s := by
    simp [vac,mono,EuclideanSpace.single_apply,apply_ite (conj : ℂ → ℂ)]
  simp only [orient,word,Fock16.put_at,apply_ite (conj : ℂ → ℂ),map_zero,map_mul,
    Fock16.sg_conj,vr]

theorem reflect_load (u : Input) (s : Finset Orb) :
    load (reflectInput u) s = conj (load u s) := by
  by_cases h : s.card = 4
  · rw [load_at _ ⟨s,h⟩,load_at _ ⟨s,h⟩];rfl
  · rw [load_grade _ _ h,load_grade _ _ h,map_zero]

theorem reflect_tensor (u : Input) (v : Four) :
    tensorX (reflectInput u) v = conj (tensorX u v) := by
  rw [tensorX,tensorX,tensor,tensor,reflect_load,map_div₀,map_mul,reflect_orient,Complex.conj_ofReal]

theorem reflect_W (u : Input) : W (reflectInput u) = W u := by
  have eq (i : Eight) : antisym (tensorX (reflectInput u)) i = conj (antisym (tensorX u) i) := by
    simp only [antisym,Purity16.term,copies,reflect_tensor,map_sum,map_mul,eps_conj]
  simp only [W_tensor,wedgeSq,eq,RCLike.norm_conj]

theorem reflect_S (u : Input) : S (reflectInput u) = S u := by
  have eq (i j : FieldHessian.A) :
      T (reflectInput u) i j = conj (T u i j) := by
    simp only [T,Matrix.smul_apply,smul_eq_mul,gamma,amp,reflect_tensor,map_mul,map_ofNat,map_sum]
  simp only [s_trace,eq,RCLike.norm_conj]

theorem reflect_lines (u : Input) (t : ℝ) :
    line starState (reflectInput u) t = reflectInput (line starState u t) := by
  funext k
  simp only [line,reflectInput,map_add,reflect_star,map_mul,Complex.conj_ofReal]

theorem reflect_margin (u : Input) : margin (reflectInput u) = margin u := by
  have n (v : Input) : N (reflectInput v) = N v := by simp only [N,reflectInput,RCLike.norm_conj]
  have e (v : Input) : energy (reflectInput v) = energy v := by
    rw [energy,reflect_W,reflect_S,n];rfl
  have l (v : Input) : level (reflectInput v) = level v := by rw [level,reflect_S,n];rfl
  have r : radialSq (reflectInput u) = radialSq u := by
    simp only [radialSq,reflectInput,← reflect_inner,reflect_star]
  simp only [margin,n,r,q_formula,a_formula,reflect_lines,e,l]

theorem reflect_project (u : Input) : project (reflectInput u) = project u := by
  let f : Input → ℝ := fun x => projected_imag (fun i => (x i).im)
  have pa : ∀ x y, f (x+y)+f (x-y)=2*f x+2*f y := regular_imag.2
  have h := pa 0 u
  have z := pa 0 0
  simp only [zero_add,zero_sub,neg_zero] at h z
  have eq : f (-u) = f u := by linarith only [h,z]
  have g : project (reflectInput u) = projected_real (fun i => (u i).re) + f (-u) := by
    simp only [project,reflectInput,Complex.conj_re,Complex.conj_im,f,Pi.neg_apply,Complex.neg_im]
  rw [g,eq];rfl

end Connect
#check Connect.reflect_inner
#print axioms Connect.reflect_inner
#check Connect.reflect_star
#print axioms Connect.reflect_star
#check Connect.reflect_orient
#print axioms Connect.reflect_orient
#check Connect.reflect_load
#print axioms Connect.reflect_load
#check Connect.reflect_tensor
#print axioms Connect.reflect_tensor
#check Connect.reflect_W
#print axioms Connect.reflect_W
#check Connect.reflect_S
#print axioms Connect.reflect_S
#check Connect.reflect_lines
#print axioms Connect.reflect_lines
#check Connect.reflect_margin
#print axioms Connect.reflect_margin
#check Connect.reflect_project
#print axioms Connect.reflect_project
