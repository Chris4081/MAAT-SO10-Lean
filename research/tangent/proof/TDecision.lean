import TConclusion
import TBorder
import TiltHidden

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

open PairLift (lift)
open PairProbe

theorem rejectD (a b c d e f k : ℝ)
    (u : 0.788355 ≤ c+e) (v : 0.136432 ≤ d+f) (w : 0.950159 ≤ -(a+b))
    (ku : k ≤ 4.1068) (n : N (lift (ampD a b c d e f)) = 1)
    (p : P₁ (lift (ampD a b c d e f)) = 7/54)
    (j : Audit.J k (lift (ampD a b c d e f)) ≤ 18.786403)
    (s : Slope (lift (ampD a b c d e f)) k) :
    ¬ (test (lift (ampD a b c d e f)) k).PosSemidef := by
  intro good
  obtain ⟨t,z,_⟩ := hidden_direction a b c d e f k u v w ku n p j
  have pass := (quotient_test _ k s).mpr ((basis_test _ k _).mpr good)
  linarith only [pass _ t,z]

def Candidate (x : Input) (k : ℝ) :=
  Screen x k ∧ (test x k).PosSemidef ∧ indexOne x k ∧
  (Entries → 1/15000 < Orbit89.budget x ∧ 1/420000 < Dual89.distanceSq x ∧
     ∀ V, Unitary16.Unitary V → 1/100 < gapSq x V)

theorem target_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
      p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x k, Candidate x k := by
  constructor
  · rintro h ⟨x,k,⟨n,p,hi,_⟩,_⟩
    let ψ := Purity16.tensor (load x)
    have a : Alternating ψ := tensor_alt _
    have u : normalized ψ := (tensor_norm _ (load_grade x)).trans ((load_norm _).trans n)
    have le : P₂ x ≤ 89/972 := h.2 ⟨ψ,a,u,p,rfl⟩
    linarith only [hi,le]
  intro none
  obtain ⟨m,⟨⟨x,n,p,q⟩,maxi⟩,lb,_⟩ := maximumTight
  let ψ := Purity16.tensor (load x)
  have a : Alternating ψ := tensor_alt _
  have u : normalized ψ := (tensor_norm _ (load_grade x)).trans ((load_norm _).trans n)
  have f : p₁ ψ = 7/54 := p
  have g : p₂ ψ = m := q
  have h (φ : State) (e : Alternating φ) (w : normalized φ) (l : p₁ φ = 7/54) :
      p₂ φ ≤ p₂ ψ := by
    rw [g]
    exact maxi ⟨compress φ,(compress_norm φ e).trans w,
      by rw [P₁,tensor_compress φ e,l],by rw [P₂,tensor_compress φ e]⟩
  have ub : 972*p₂ ψ ≤ 89 := by
    by_contra! hi
    obtain ⟨k,_,⟨V,hv,dv⟩,z⟩ := dual_frame ψ a u f h hi
    let y := Cut16.move V (compress ψ)
    have scr : Screen y k := (z V hv dv).1
    obtain ⟨ny,py,win,_,_,_,_,sk,_⟩ := scr
    have my : Ten.Maximal y := by
      intro t nt pt
      have ey : P₂ y = p₂ ψ := by
        unfold y
        rw [(Cut16.unchanged V hv _).2,P₂,tensor_compress ψ a]
      rw [ey]
      exact h _ (tensor_alt _) ((tensor_norm _ (load_grade t)).trans ((load_norm _).trans nt)) pt
    have le := tangent_second y ny py my k sk
    exact none ⟨y,k,(z V hv dv).1,(one_test y k ny py sk).mpr le,
      (index_iff y k ny py (by linarith only [win])).mpr le,fun E => outside E y ny py win⟩
  have val : p₂ ψ = 89/972 := by linarith only [g,lb,ub]
  refine ⟨⟨ψ,a,u,f,val⟩,?_⟩
  rintro r ⟨φ,e,w,l,rfl⟩
  exact (h φ e w l).trans_eq val



end FT
#check FT.rejectD
#print axioms FT.rejectD
#check FT.target_iff
#print axioms FT.target_iff
