import Attack91.Intrinsic
import Joint.Maximum
import Spec90.Mid
import Proj90.ContrastB
import Proj90.HighB

/-! Strict unrestricted bound for a single pure complex four-fermion state.
No spectral gap, reality, stationarity, or paired ansatz is required. -/
noncomputable section
namespace Attack90
open Attack91 Paper16 Purity16 CPair Fock16
set_option maxHeartbeats 4200000

theorem natural907 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) : wt (coeff x) < 109/90 := by
  by_contra! h
  obtain ⟨lo,cond⟩ := Spec90.mid x hx unit o tr s diag h
  have hi : FourCut.occupation x ≤ 2.597 := by
    by_contra! b
    exact (not_lt.mpr h) (Proj90.Adapt.high x hx unit b.le)
  exact (not_lt.mpr h) (Proj90.Adapt.contrast x hx unit lo hi (cond hi))

theorem wedge907 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    Geom16.W (load x) < 109/90 := by
  obtain ⟨U,_,hx,n,_,o,tr,s,w,diag,_⟩ := frame x unit
  rw [←w]
  exact natural907 _ hx n o tr (by rw [s,p]; norm_num) diag

theorem unrestricted907 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972 * P₂ x < 907/10 := by
  rw [score x unit p]
  linarith only [wedge907 x unit p]

theorem real907 (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 907/10 :=
  unrestricted907 _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

theorem fock907 (y : Space) (hy : grade 4 y) (unit : ‖y‖^2 = 1)
    (p : p₁ (tensor y) = 7/54) :
    Geom16.W y < 109/90 ∧ p₂ (tensor y) < (907/10)/972 := by
  obtain ⟨x,rfl⟩ := load_surj y hy
  have n := (load_norm x).symm.trans unit
  refine ⟨wedge907 x n p,?_⟩
  change P₂ x < (907/10)/972
  linarith only [unrestricted907 x n p]

theorem maximum907 :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ x : Input, (∑ i, ‖x i‖^2) = 1 ∧ P₁ x = 7/54 ∧ P₂ x = q} m ∧
      89/972 ≤ m ∧ m < (907/10)/972 := by
  obtain ⟨v,u,p,q,_⟩ := PairLift.attained89
  have hv : v ∈ PairLift.fields := ⟨u,p⟩
  have c : Continuous P₂ := PairLift.continuous_purity 2
  obtain ⟨x,hx,maximal⟩ := PairLift.compact.exists_isMaxOn ⟨v,hv⟩ c.continuousOn
  refine ⟨P₂ x,⟨⟨x,hx.1,hx.2,rfl⟩,?_⟩,?_,?_⟩
  · rintro y ⟨z,uz,pz,rfl⟩
    exact maximal (show z ∈ PairLift.fields from ⟨uz,pz⟩)
  · exact q ▸ (show P₂ v ≤ P₂ x from maximal hv)
  · linarith only [unrestricted907 x hx.1 hx.2]

end Attack90
#print axioms Attack90.natural907
#print axioms Attack90.wedge907
#print axioms Attack90.unrestricted907
#print axioms Attack90.real907
#print axioms Attack90.fock907
#print axioms Attack90.maximum907

/-! A second entry point with arbitrary ordered tensor amplitudes.
This makes the partial trace convention explicit and checks surjectivity. -/
noncomputable section
namespace Attack90
open Purity16 Paper16
open scoped ComplexOrder
set_option maxHeartbeats 4200000

theorem tensor907 (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : p₁ ψ = 7/54) :
    wedgeSq ψ < 109/90 ∧ p₂ ψ < (907/10)/972 := by
  have n : ∑ i, ‖compress ψ i‖^2 = 1 := by
    rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt]
    exact unit
  have q : P₁ (compress ψ) = 7/54 := by
    rw [P₁,tensor_compress ψ alt,p]
  have z := unrestricted907 (compress ψ) n q
  rw [P₂,tensor_compress ψ alt] at z
  constructor <;> linarith only [z,Purity16.score alt unit p]

theorem traces907 (ψ : State) (alt : Alternating ψ) (unit : normalized ψ)
    (p : (gamma ψ 1 * gamma ψ 1).trace = (7/54 : ℂ)) :
    (gamma ψ 1).PosSemidef ∧ (gamma ψ 2).PosSemidef ∧
    (gamma ψ 1).trace = 1 ∧ (gamma ψ 2).trace = 1 ∧
    (∑ i, ∑ j, ‖gamma ψ 2 i j‖^2) < (907/10)/972 := by
  have u : p₁ ψ = 7/54 := by
    unfold p₁ purity
    rw [p];norm_num
  have v := (tensor907 ψ alt unit u).2
  unfold p₂ purity at v
  rw [trace_hs,Complex.ofReal_re] at v
  exact ⟨positive_density ψ 1,positive_density ψ 2,trace_one unit 1,trace_one unit 2,v⟩

theorem tensorMaximum907 :
    ∃ m : ℝ, IsGreatest {q : ℝ | ∃ ψ : State, Alternating ψ ∧ normalized ψ ∧
        p₁ ψ = 7/54 ∧ p₂ ψ = q} m ∧ 89/972 ≤ m ∧ m < (907/10)/972 := by
  obtain ⟨m,hm,lo,hi⟩ := maximum907
  obtain ⟨x,n,p,q⟩ := hm.1
  refine ⟨m,⟨⟨tensor (load x),tensor_alt _,(tensor_norm _ (load_grade _)).trans
    ((load_norm _).trans n),p,q⟩,?_⟩,lo,hi⟩
  rintro z ⟨ψ,h,u,s,t⟩
  apply hm.2
  refine ⟨compress ψ,?_,?_,?_⟩
  · rw [← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ h]
    exact u
  · rw [P₁,tensor_compress ψ h,s]
  · rw [P₂,tensor_compress ψ h,t]

end Attack90
#print axioms Attack90.tensor907
#print axioms Attack90.traces907
#print axioms Attack90.tensorMaximum907
