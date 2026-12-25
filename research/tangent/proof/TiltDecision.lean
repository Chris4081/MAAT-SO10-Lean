import TiltBudget
import ProbeSearch

noncomputable section
namespace PairProbe
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

/-- A necessary test in one natural basis. Neither a maximum nor the sign
of the full Hessian is part of this definition. -/
def Screen (x : Input) (k : ℝ) :=
  N x = 1 ∧ P₁ x = 7/54 ∧ 89 < 972*P₂ x ∧ 972*P₂ x < 90.69808 ∧
  Diag x ∧ -718497/242393 ≤ k ∧ k < 67/10 ∧ Slope x k ∧
  0 < ∑ i,h x i^2 ∧ 0 < cost x k ∧ cost x k < 76.77 ∧
  (972*P₂ x-89)/54000000 < oneMass x ∧ (972*P₂ x-89)/15000000000 < maxOne x ∧
  0 ≤ reserve x k ∧
  ∀ w, emb w ∈ tangent x → ∀ d : Params,
    mixSq x k w ≤ reserve x k * (cost x k * N (w - vel x d))

theorem dual_frame (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, (∃ U : Matrix10, Unitary16.Unitary U ∧ Search (Cut16.move U (compress ψ)) k) ∧
      (∃ V : Matrix10, Unitary16.Unitary V ∧ Diag (Cut16.move V (compress ψ))) ∧
      ∀ V : Matrix10, Unitary16.Unitary V →
        let y := Cut16.move V (compress ψ)
        Diag y → Screen y k ∧ Verdict y k ∧
          ∀ w, emb w ∈ tangent y → mixSq y k w ≤ reserve y k * Kform y k w w := by
  obtain ⟨k,U,hu,e,c,l,z⟩ := LinearF.simultaneous ψ alt n p mx high
  obtain ⟨nx,px,_⟩ := tensor_data ψ alt n p mx
  obtain ⟨V,hv,dv,_⟩ := natural_frame _ nx px
  refine ⟨k,⟨U,hu,make_search _ _ c l⟩,⟨V,hv,dv⟩,?_⟩
  intro V hv y dg
  obtain ⟨s,tg,_⟩ := z V hv
  obtain ⟨a,b,_,upper,kl,ku,_⟩ := c.1
  have ny : N y = 1 := (Cut16.norm_preserved V hv _).trans nx
  have py : P₁ y = 7/54 := (Cut16.unchanged V hv _).1.trans px
  have ey : P₂ y = p₂ ψ := by
    unfold y
    rw [(Cut16.unchanged V hv _).2,P₂,tensor_compress ψ alt]
  have my : Ten.Maximal y := by
    intro w nw pw
    rw [ey]
    exact mx _ (tensor_alt _) ((tensor_norm _ (load_grade w)).trans ((load_norm _).trans nw)) pw
  let x := Cut16.move U (compress ψ)
  have he : P₂ x = P₂ y := e.trans ey.symm
  have hi : 89 < 972*P₂ y := by rw [ey];exact high
  have eq : W x = W y := by
    have ax : 972*P₂ x = 58+27*W x := Attack91.score x a b
    have ay : 972*P₂ y = 58+27*W y := Attack91.score y ny py
    linarith only [ax,ay,he]
  have cp : cost x k = cost y k := by
    unfold cost remJ J
    rw [eq,a,ny,S_purity,S_purity,b,py]
  have cl : 0 < cost y k ∧ cost y k < 76.77 := cp ▸ price_limit x k c
  have po : 0 < W y := by
    have ay : 972*P₂ y = 58+27*W y := Attack91.score y ny py
    linarith only [ay,hi]
  have r := verdict y ny py my dg k s (by linarith only [ku]) (variance_regular y ny dg po)
  obtain ⟨mf,mm⟩ := improved_cost _ ny py hi
  refine ⟨⟨ny,py,hi,?_,dg,kl,ku,s,r.1,cl.1,cl.2,mf,mm,?_,trace_price y ny py dg k s ku tg⟩,
    r,trace_mix y ny py dg k s (on_tangent y k tg)⟩
  · rw [←he];exact upper
  exact sub_nonneg.mpr r.2.2.2.2.2.1.2

theorem screen_iff :
    IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
      p₁ ψ = 7/54 ∧ p₂ ψ = q} (89/972) ↔ ¬ ∃ x k, Screen x k := by
  constructor
  · rintro h ⟨x,k,n,p,hi,_⟩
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
    exact none ⟨_,k,(z V hv dv).1⟩
  have val : p₂ ψ = 89/972 := by linarith only [g,lb,ub]
  refine ⟨⟨ψ,a,u,f,val⟩,?_⟩
  rintro r ⟨φ,e,w,l,rfl⟩
  exact (h φ e w l).trans_eq val

end PairProbe
#check PairProbe.dual_frame
#print axioms PairProbe.dual_frame
#check PairProbe.screen_iff
#print axioms PairProbe.screen_iff
