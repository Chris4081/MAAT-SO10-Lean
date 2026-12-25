import ProbeJoint

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

/-- No maximality or Hessian sign is assumed in this predicate besides the finite PSD test. -/
def Search (x : Input) (k : ℝ) : Prop :=
  N x = 1 ∧ P₁ x = 7/54 ∧ 89 < 972*P₂ x ∧ 972*P₂ x < 90.69808 ∧
  -718497/242393 ≤ k ∧ k < 67/10 ∧ Slope x k ∧ LeastFrame x ∧
  (combined x k perm22).PosSemidef ∧
  (972*P₂ x-89)/54000000 < oneMass x ∧ (972*P₂ x-89)/15000000000 < maxOne x

theorem make_search (x : Input) (k : ℝ) (s : Survivor x k) (l : LeastFrame x) :
    Search x k := by
  obtain ⟨u,p,h,up,lo,ku,st,z,_⟩ := s.1
  exact ⟨u,p,h,up,lo,ku,st,l,all_sign _ _ _ z,improved_cost x u p h⟩

theorem all_probes (x : Input) (k : ℝ) (h : Search x k) :
    LevelSign x k ∧ ∀ n (f : Fin n → Order10), (combined x k f).PosSemidef := by
  obtain ⟨u,p,_,_,_,_,s,_,ps,_⟩ := h
  have t := (exact22 x k u p s).mp ps
  exact ⟨t,fun _ f => all_sign x k f t⟩

theorem tensor_probes (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, ∃ U : Matrix10, Unitary16.Unitary U ∧
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ Search x k ∧
      ∀ m (f : Fin m → Order10), (combined x k f).PosSemidef := by
  obtain ⟨k,U,hu,e,c,l,_⟩ := tensor_matrix ψ alt n p mx high
  have a := make_search _ _ c l
  exact ⟨k,U,hu,e,a,(all_probes _ _ a).2⟩

theorem target_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
      p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x k, Search x k := by
  constructor
  · rintro h ⟨x,k,n,p,hi,_⟩
    let ψ := Purity16.tensor (load x)
    have a : Alternating ψ := tensor_alt _
    have u : normalized ψ := (tensor_norm _ (load_grade x)).trans ((load_norm _).trans n)
    have le : P₂ x ≤ 89/972 := h.2 ⟨ψ,a,u,p,rfl⟩
    linarith only [hi,le]
  intro none
  apply FrameBudget.reduction.mpr
  rintro ⟨x,k,s,l,_⟩
  exact none ⟨x,k,make_search x k s l⟩

end PairProbe
#check PairProbe.make_search
#print axioms PairProbe.make_search
#check PairProbe.all_probes
#print axioms PairProbe.all_probes
#check PairProbe.tensor_probes
#print axioms PairProbe.tensor_probes
#check PairProbe.target_iff
#print axioms PairProbe.target_iff
