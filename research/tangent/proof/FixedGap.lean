import HeavyLift

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

def epsilon (q : ℝ) : ℝ := ((q-89)/36000)^4/44100

theorem epsilon_pos (q : ℝ) (h : 89 < q) : 0 < epsilon q :=
  div_pos (pow_pos (div_pos (sub_pos.mpr h) (by norm_num)) _) (by norm_num)

theorem quantitative (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : ℝ) (b : 89 < q) (u : q ≤ 972*P₂ x) : epsilon q < maxOne x := by
  let r := (q-89)/36000
  have rp : 0 < r := div_pos (sub_pos.mpr b) (by norm_num)
  have rl : r ≤ 1/8192 := by unfold r;linarith only [unrestrictedTight x n p,u]
  let m := r^2/210
  have mp : 0 ≤ m := div_nonneg (sq_nonneg _) (by norm_num)
  have e : 210*m = r^2 := by unfold m;ring
  have eq : epsilon q = m^2 := by unfold epsilon m r;ring
  rw [eq]
  by_contra! h
  obtain ⟨y,f,hp,k,lo,hi,w⟩ := transfer x n p (b.trans_le u) m r mp rp rl e h
  have z := robust_paired _ _ hp k r rp.le rl lo hi
  have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
  have d : 36000*r = q-89 := by unfold r;ring
  linarith only [z,sc,w,rp,u,d]

theorem tensor_epsilon (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (q : ℝ) (b : 89 < q) (u : q ≤ 972*p₂ ψ) :
    0 < epsilon q ∧ ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      epsilon q < oneMass x ∧ ∃ A B : Finset Orb, (A ∩ B).card = 1 ∧
        epsilon q < ‖load x A‖^2 * ‖load x B‖^2 := by
  refine ⟨epsilon_pos q b,?_⟩
  intro U hu x
  obtain ⟨nx,px,g⟩ := transport ψ alt n p U hu
  have h := quantitative x nx px q b (by rw [show P₂ x = _ from g];exact u)
  obtain ⟨⟨A,B⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Single.term x)
  change maxOne x = _ at e
  rw [e] at h
  have aux {ι : Type} [Fintype ι] (f : ι → ℝ) (pos : ∀ i, 0 ≤ f i) (j : ι) :
      f j ≤ ∑ i, f i := Finset.single_le_sum (f:=f) (fun i _ => pos i) (Finset.mem_univ j)
  refine ⟨h.trans_le (aux (Single.term x) (one_nonneg x) (A,B)),?_⟩
  simp only [Single.term] at h
  split at h
  · exact ⟨A,B,by assumption,h⟩
  exact ((epsilon_pos q b).not_ge h.le).elim

end BasisF
#check BasisF.epsilon_pos
#print axioms BasisF.epsilon_pos
#check BasisF.quantitative
#print axioms BasisF.quantitative
#check BasisF.tensor_epsilon
#print axioms BasisF.tensor_epsilon
