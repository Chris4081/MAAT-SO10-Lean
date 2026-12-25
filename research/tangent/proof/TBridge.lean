import TLedger
import TTest
import Connect.BlockReal

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

theorem at_star : Slope starState 0 := by
  intro v
  simp only [Connect.response, Connect.objective, base_value.1, zero_mul, sub_zero, (grad_zero v).deriv]

theorem star_K (u : Input) : Kform starState 0 u u = -Q u := by
  rw [k_diag,q_formula]
  simp only [quadratic,lag,Connect.objective,base_value.1,zero_mul,sub_zero]

def margin16 (u : Input) := -16*(N u-radialSq u) + 6561/256 * (A₁ u)^2 - Q u
def mismatch (u : Input) := margin16 u + 4/3*tangentFee u - ledger u

theorem mismatch_cont : Continuous mismatch := by
  have f (r : ℝ) := energies_cont.1.comp (line_cont r)
  have g (r : ℝ) := energies_cont.2.comp (line_cont r)
  have q : Continuous Q := by
    rw [funext q_formula]
    exact (((f 1).add (f (-1))).div_const 2).sub energies_cont.1
  have l : Continuous A₁ := by
    rw [funext a_formula]
    exact (continuous_const.mul ((g 1).sub (g (-1)))).sub (((g 2).sub (g (-2))).div_const 12)
  have r : Continuous radialSq := by unfold radialSq; fun_prop
  have m : Continuous margin16 := by
    exact ((continuous_const.mul (n_cont.sub r)).add (continuous_const.mul (l.pow 2))).sub q
  exact (m.add (continuous_const.mul fee_continuous)).sub ledger_regular.1

theorem mismatch_para (u v : Input) : mismatch (u+v)+mismatch (u-v) =
    2*mismatch u + 2*mismatch v := by
  have hn : N (u+v)+N (u-v) = 2*N u + 2*N v := by
    simp only [N,Pi.add_apply,Pi.sub_apply,norm_add_sq_real,norm_sub_sq_real,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have hr : radialSq (u+v)+radialSq (u-v) = 2*radialSq u+2*radialSq v := by
    simp only [radialSq,Pi.add_apply,Pi.sub_apply,inner_add_right,inner_sub_right,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have ha : A₁ (u+v)^2 + A₁ (u-v)^2 = 2*A₁ u^2 + 2*A₁ v^2 := by
    rw [a_linear,sub_eq_add_neg,← neg_one_smul ℝ v,a_linear,a_smul];ring
  unfold mismatch margin16
  linarith only [hn,hr,ha,q_para u v,fee_para u v,ledger_regular.2 u v]

theorem reflect_margin16 (u : Input) : margin16 (reflectInput u) = margin16 u := by
  have n (v : Input) : N (reflectInput v) = N v := by simp only [N,reflectInput,RCLike.norm_conj]
  have e (v : Input) : energy (reflectInput v) = energy v := by
    rw [energy,reflect_W,reflect_S,n];rfl
  have l (v : Input) : level (reflectInput v) = level v := by rw [level,reflect_S,n];rfl
  have r : radialSq (reflectInput u) = radialSq u := by
    simp only [radialSq,reflectInput,← reflect_inner,reflect_star]
  simp only [margin16,n,r,q_formula,a_formula,reflect_lines,e,l]

theorem reflect_ledger (u : Input) : ledger (reflectInput u) = ledger u := by
  let f : Input → ℝ := fun x => imagG (fun i => (x i).im)
  have pa : ∀ x y, f (x+y)+f (x-y)=2*f x+2*f y := imagG_reg.2
  have h := pa 0 u
  have z := pa 0 0
  simp only [zero_add,zero_sub,neg_zero] at h z
  have eq : f (-u) = f u := by linarith only [h,z]
  have g : ledger (reflectInput u) = realG (fun i => (u i).re) + f (-u) := by
    simp only [ledger,reflectInput,Complex.conj_re,Complex.conj_im,f,Pi.neg_apply,Complex.neg_im]
  rw [g,eq];rfl

def AxisCheck : Prop := ∀ i j : Fin 210 × Bool, mismatch (axis i + axis j) = 0

def Channels16 : Prop := ∀ i j : Fin 210,
    mismatch (axis (i,false)+axis (j,false))=0 ∧ mismatch (axis (i,true)+axis (j,true))=0

theorem reflect_mismatch (u : Input) : mismatch (reflectInput u) = mismatch u := by
  rw [mismatch,reflect_margin16,reflect_fee,reflect_ledger];rfl

theorem mixed16 (i j : Fin 210) :
    mismatch (axis (i,false)+axis (j,true)) = mismatch (axis (i,false))+mismatch (axis (j,true)) := by
  have eq : reflectInput (axis (i,false)+axis (j,true)) = axis (i,false)-axis (j,true) := by
    funext k
    by_cases h : j = k <;> simp [reflectInput,axis,h,apply_ite (conj : ℂ → ℂ),sub_eq_add_neg]
  have e := reflect_mismatch (axis (i,false)+axis (j,true))
  rw [eq] at e
  linarith only [e,mismatch_para (axis (i,false)) (axis (j,true))]

theorem channels16 (h : Channels16) : AxisCheck := by
  have z : mismatch 0 = 0 := by
    have e := mismatch_para 0 0
    simp only [zero_add,sub_zero] at e
    linarith only [e]
  have diag (i : Fin 210) (b : Bool) : mismatch (axis (i,b)) = 0 := by
    have d : mismatch (axis (i,b)+axis (i,b)) = 0 := by
      cases b
      · exact (h i i).1
      · exact (h i i).2
    have e := mismatch_para (axis (i,b)) (axis (i,b))
    rw [d,sub_self,z] at e
    linarith only [e]
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩
  · exact (h i j).1
  · rw [mixed16,diag,diag,zero_add]
  · rw [add_comm,mixed16,diag,diag,zero_add]
  · exact (h i j).2

theorem axis16 (h : ∀ i j : Fin 210,
    mismatch (axis (i,false)+axis (j,false))=0 ∧ mismatch (axis (i,true)+axis (j,true))=0)
    (u : Input) : mismatch u = 0 :=
  finite_zero mismatch mismatch_para mismatch_cont (channels16 h) u

theorem triangle16 (h : ∀ i j : Fin 210, i ≤ j →
    mismatch (axis (i,false)+axis (j,false))=0 ∧ mismatch (axis (i,true)+axis (j,true))=0) :
    Channels16 := by
  intro i j
  rcases le_total i j with hi|hj
  · exact h i j hi
  · rw [add_comm (axis (i,false)),add_comm (axis (i,true))]
    exact h j i hj


/-- The outstanding entrywise comparison, with the mixed channel already proved. -/
def Entries : Prop := ∀ i j : Fin 210, i ≤ j →
    mismatch (axis (i,false)+axis (j,false))=0 ∧ mismatch (axis (i,true)+axis (j,true))=0

theorem normal_estimate (h : Entries) (u : Input) (nor : Normal u) :
    0 ≤ margin16 u := by
  have t := axis16 (triangle16 h) u
  rw [mismatch,fee_zero u nor,mul_zero,add_zero] at t
  rw [sub_eq_zero.mp t]
  exact ledger_psd _

theorem restricted (h : Entries) (u : Input) (nor : Normal u)
    (a : A₁ u = 0) (b : radialSq u = 0) : 16 * N u ≤ Kform starState 0 u u := by
  rw [star_K]
  have t := normal_estimate h u nor
  rw [margin16,a,b] at t
  linarith

end FT
#check FT.at_star
#print axioms FT.at_star
#check FT.star_K
#print axioms FT.star_K
#check FT.mismatch_cont
#print axioms FT.mismatch_cont
#check FT.mismatch_para
#print axioms FT.mismatch_para
#check FT.reflect_margin16
#print axioms FT.reflect_margin16
#check FT.reflect_ledger
#print axioms FT.reflect_ledger
#check FT.reflect_mismatch
#print axioms FT.reflect_mismatch
#check FT.mixed16
#print axioms FT.mixed16
#check FT.channels16
#print axioms FT.channels16
#check FT.axis16
#print axioms FT.axis16
#check FT.triangle16
#print axioms FT.triangle16
#check FT.normal_estimate
#print axioms FT.normal_estimate
#check FT.restricted
#print axioms FT.restricted
