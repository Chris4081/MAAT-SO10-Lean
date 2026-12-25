import PairFilter
import HeavyChart

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

theorem projected (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x) (m r : ℝ) (mp : 0 ≤ m) (rp : 0 < r)
    (l : r ≤ 1/20000) (e : 210*m = r) (h : maxOne x ≤ m^2) :
    NearPair x r := by
  obtain ⟨f,hf⟩ := heavy_chart x n p b m r mp rp l e h
  obtain ⟨z,hz,nz,lower,s,w⟩ := complete_chart x n f m mp hf
  obtain ⟨y,ny,same,wy,sy,ys⟩ := scaled z (by linarith only [lower,l,e]) nz
  have hp : ToPair.paired y f := fun A a => hz A ((same A).mp a)
  have ee := trace_pair y f hp
  have sx : S x = 56/27 := by rw [S_purity,p];norm_num
  refine ⟨y,f,hp,ny,?_,?_,?_⟩
  · linarith only [sx,(abs_le.mp s).2,sy,ee,rp,lower,e]
  · linarith only [sx,(abs_le.mp s).1,ys,ee,lower,e,rp]
  linarith only [(abs_le.mp w).2,wy,lower,e,rp]

def gainFloor (q : ℝ) := ((q-89)/7560000)^2

theorem floor_positive (q : ℝ) (b : 89 < q) : 0 < gainFloor q :=
  sq_pos_of_pos (div_pos (sub_pos.mpr b) (by norm_num))

theorem quadratic_gap (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (q : ℝ) (b : 89 < q) (u : q ≤ 972*P₂ x) : gainFloor q < maxOne x := by
  let r := (q-89)/36000
  have rp : 0 < r := div_pos (sub_pos.mpr b) (by norm_num)
  have rl : r ≤ 1/20000 := by unfold r;linarith only [unrestrictedTight x n p,u]
  let m := (q-89)/7560000
  have mp : 0 ≤ m := div_nonneg (sub_nonneg.mpr b.le) (by norm_num)
  have e : 210*m = r := by unfold m r;ring
  by_contra! h
  obtain ⟨y,f,hp,k,lo,hi,w⟩ := projected x n p (b.trans_le u) m r mp rp rl e h
  have z := robust_paired _ _ hp k r rp.le (by linarith only [rl]) lo hi
  have sc : 972*P₂ x = 58+27*W x := Attack91.score x n p
  have d : 36000*r = q-89 := by unfold r;ring
  linarith only [z,sc,w,rp,u,d]

theorem tensor_gap_squared (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (q : ℝ) (b : 89 < q) (u : q ≤ 972*p₂ ψ) :
    0 < gainFloor q ∧ ∀ U : Matrix10, Unitary16.Unitary U →
      let x := Cut16.move U (compress ψ)
      gainFloor q < oneMass x ∧ ∃ A B : Finset Orb, (A ∩ B).card = 1 ∧
        gainFloor q < ‖load x A‖^2 * ‖load x B‖^2 := by
  refine ⟨floor_positive q b,?_⟩
  intro U hu x
  obtain ⟨nx,px,g⟩ := transport ψ alt n p U hu
  have h := quadratic_gap x nx px q b (by rw [show P₂ x = _ from g];exact u)
  obtain ⟨⟨A,B⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Single.term x)
  change maxOne x = _ at e
  rw [e] at h
  have aux {ι : Type} [Fintype ι] (f : ι → ℝ) (pos : ∀ i, 0 ≤ f i) (j : ι) :
      f j ≤ ∑ i, f i := Finset.single_le_sum (f:=f) (fun i _ => pos i) (Finset.mem_univ j)
  refine ⟨h.trans_le (aux (Single.term x) (one_nonneg x) (A,B)),?_⟩
  simp only [Single.term] at h
  split at h
  · exact ⟨A,B,by assumption,h⟩
  exact ((floor_positive q b).not_ge h.le).elim


theorem combined (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ)
    (high : 89 < 972*p₂ ψ) :
    ∃ k : ℝ, ∃ U : Matrix10, Unitary16.Unitary U ∧
      let x := Cut16.move U (compress ψ)
      P₂ x = p₂ ψ ∧ Candidate x k ∧ Linked x ∧
      ∀ V : Matrix10, Unitary16.Unitary V →
        let y := Cut16.move V (compress ψ)
        Slope y k ∧ (∀ v, normalResponse y v = 0 → quadratic (lag y k) y v ≤ 0) ∧
        (Diag y → orbitalK y = k) ∧
        gainFloor (972*p₂ ψ) < oneMass y ∧
        ∃ A B : Finset Orb, (A ∩ B).card = 1 ∧
          gainFloor (972*p₂ ψ) < ‖load y A‖^2 * ‖load y B‖^2 := by
  obtain ⟨k,U,hu,e,c,l,z⟩ := tensor_candidate ψ alt n p mx high
  refine ⟨k,U,hu,e,c,l,?_⟩
  intro V hv
  obtain ⟨s,t,d⟩ := z V hv
  exact ⟨s,t,d,(tensor_gap_squared ψ alt n p _ high le_rfl).2 V hv⟩

end BasisF
#check BasisF.projected
#print axioms BasisF.projected
#check BasisF.floor_positive
#print axioms BasisF.floor_positive
#check BasisF.quadratic_gap
#print axioms BasisF.quadratic_gap
#check BasisF.tensor_gap_squared
#print axioms BasisF.tensor_gap_squared
#check BasisF.combined
#print axioms BasisF.combined
