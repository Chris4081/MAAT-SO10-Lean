import Connect.Chord
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16
set_option maxHeartbeats 6000000

theorem line_smul (x u : Input) (t a : ℝ) :
    line x (a • u) t = line x u (t*a) := by
  ext i
  simp [line,Complex.real_smul,mul_assoc]

theorem line_add (x u v : Input) (a t : ℝ) :
    line x (u+t • v) a = line (line x u a) v (a*t) := by
  ext i
  simp [line,Complex.real_smul]
  ring

theorem q_formula (u : Input) :
    Q u = (energy (line starState u 1)+energy (line starState u (-1)))/2-energy u := by
  obtain ⟨_,p,_⟩ := energy_poly u
  rw [p,p];ring

theorem a_formula (u : Input) :
    A₁ u = (2/3)*(level (line starState u 1)-level (line starState u (-1))) -
      (level (line starState u 2)-level (line starState u (-2)))/12 := by
  obtain ⟨_,_,p⟩ := level_poly u
  rw [p,p,p,p];ring

theorem energy_smul (u : Input) (a : ℝ) : energy (a • u) = a^4 * energy u := by
  have e : a • u = (a:ℂ) • u := by ext; simp [Complex.real_smul]
  obtain ⟨n,s,w⟩ := scaling u a
  unfold energy
  rw [e,n,s,w];ring

theorem q_smul (u : Input) (a : ℝ) : Q (a • u) = a^2*Q u := by
  obtain ⟨_,p,_⟩ := energy_poly u
  rw [q_formula,line_smul,line_smul,p,p,energy_smul]
  ring

theorem a_smul (u : Input) (a : ℝ) : A₁ (a • u) = a*A₁ u := by
  obtain ⟨_,_,p⟩ := level_poly u
  rw [a_formula,line_smul,line_smul,line_smul,line_smul,p,p,p,p]
  ring

theorem q_cubic (u v : Input) :
    ∃ b c d : ℝ, ∀ t : ℝ, Q (u+t • v) = Q u+t*b+t^2*c+t^3*d := by
  obtain ⟨b,c,d,p⟩ := (quartics (line starState u 1) v).1
  obtain ⟨f,g,h,m⟩ := (quartics (line starState u (-1)) v).1
  obtain ⟨j,k,l,z⟩ := (quartics u v).1
  refine ⟨(b-f)/2-j,(c+g)/2-k,(d-h)/2-l,fun t => ?_⟩
  have r : u+t • v = line u v t := by ext; simp [line,Complex.real_smul]
  dsimp only at p m z
  rw [q_formula,q_formula u,line_add,line_add,r,p,m,z];ring

theorem a_cubic (u v : Input) :
    ∃ b c d : ℝ, ∀ t : ℝ, A₁ (u+t • v) = A₁ u+t*b+t^2*c+t^3*d := by
  obtain ⟨b,c,d,p⟩ := (quartics (line starState u 1) v).2
  obtain ⟨f,g,h,m⟩ := (quartics (line starState u (-1)) v).2
  obtain ⟨j,k,l,z⟩ := (quartics (line starState u 2) v).2
  obtain ⟨r,s,w,y⟩ := (quartics (line starState u (-2)) v).2
  refine ⟨(2/3)*(b+f)-(j+r)/6,(2/3)*(c-g)-(k-s)/3,(2/3)*(d+h)-(2/3)*(l+w),fun t => ?_⟩
  dsimp only at p m z y
  rw [a_formula,a_formula u,line_add,line_add,line_add,line_add,p,m,z,y];ring

theorem exchange (u v : Input) {t : ℝ} (p : t ≠ 0) :
    u+t • v = t • (v+t⁻¹ • u) := by
  rw [smul_add,smul_smul,mul_inv_cancel₀ p,one_smul,add_comm]

theorem q_para (u v : Input) : Q (u+v)+Q (u-v) = 2*Q u+2*Q v := by
  obtain ⟨b,c,d,p⟩ := q_cubic u v
  obtain ⟨f,g,h,m⟩ := q_cubic v u
  have a (t : ℝ) (nt : t ≠ 0) := (p t).symm.trans
    ((congrArg Q (exchange u v nt)).trans ((q_smul _ t).trans
      (congrArg (fun r : ℝ => t^2*r) (m t⁻¹))))
  have e := p 1
  have r := p (-1)
  simp only [one_smul,neg_one_smul,←sub_eq_add_neg] at e r
  linarith only [e,r,a 1 (by norm_num),a (-1) (by norm_num),a 2 (by norm_num),a (-2) (by norm_num)]

theorem a_linear (u v : Input) : A₁ (u+v) = A₁ u+A₁ v := by
  obtain ⟨b,c,d,p⟩ := a_cubic u v
  obtain ⟨f,g,h,m⟩ := a_cubic v u
  have a (t : ℝ) (nt : t ≠ 0) := (p t).symm.trans
    ((congrArg A₁ (exchange u v nt)).trans ((a_smul _ t).trans
      (congrArg (fun r : ℝ => t*r) (m t⁻¹))))
  have e := p 1
  rw [one_smul] at e
  linarith only [e,a 1 (by norm_num),a (-1) (by norm_num),a 2 (by norm_num),a (-2) (by norm_num),
    a 3 (by norm_num),a (-3) (by norm_num)]
end Connect
#check Connect.line_smul
#print axioms Connect.line_smul
#check Connect.line_add
#print axioms Connect.line_add
#check Connect.q_formula
#print axioms Connect.q_formula
#check Connect.a_formula
#print axioms Connect.a_formula
#check Connect.energy_smul
#print axioms Connect.energy_smul
#check Connect.q_smul
#print axioms Connect.q_smul
#check Connect.a_smul
#print axioms Connect.a_smul
#check Connect.q_cubic
#print axioms Connect.q_cubic
#check Connect.a_cubic
#print axioms Connect.a_cubic
#check Connect.exchange
#print axioms Connect.exchange
#check Connect.q_para
#print axioms Connect.q_para
#check Connect.a_linear
#print axioms Connect.a_linear
