import TRadius

noncomputable section
namespace FT
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF Audit FrameBudget
open scoped InnerProductSpace ComplexConjugate Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 4600

theorem control (h : Entries) (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (U : Matrix10) (hu : Nearest x U) (cap : gapSq x U ≤ 1/100) :
    972*P₂ x + 24*gapSq x U ≤ 89 ∧
    (972*P₂ x + 24*gapSq x U = 89 ↔ Hits x) ∧
    (gapSq x U ≤ (1/200)^2 → 972*P₂ x + 47*gapSq x U ≤ 89) := by
  by_cases a : Hits x
  · rw [(nearest_zero x U hu).mpr a,((orbit_iff _).mp a).2.2.2]
    norm_num [a]
  obtain ⟨d,u,hd,b,t,o,j,_,v,l,r⟩ := chord_frame x n p U hu a
  have cap' : d ≤ 0.1 := by nlinarith
  have strict : 972*P₂ x + 24*gapSq x U < 89 := by
    linarith only [near h u d hd cap' t o j v l,b,r]
  refine ⟨strict.le,iff_of_false strict.ne a,?_⟩
  intro small
  have tiny : d ≤ 1/200 := by nlinarith
  obtain ⟨pr,er⟩ := chord_control u t hd cap' v l
  have m := normal_estimate h u o
  rw [margin16,radialSq,j,t] at m
  have z : Q u+45*d+7*d^2 ≤ -47/3 := by
    linarith only [m,pr,tiny,small,b]
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg d),r,er,b]

theorem outside (h : Entries) (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (win : 89 < 972*P₂ x) : 1/15000 < Orbit89.budget x ∧
      1/420000 < Dual89.distanceSq x ∧ ∀ V, Unitary16.Unitary V → 1/100 < gapSq x V := by
  obtain ⟨U,hu⟩ := nearest_exists x
  have sep : 1/100 < gapSq x U := by
    by_contra! no
    have d : 0 ≤ gapSq x U := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [win,d,(control h x n p U hu no).1]
  have z : 1/15000 < Orbit89.budget x := by linarith only [(joined x n p U hu).1,sep]
  refine ⟨z,?_,fun V hv => sep.trans_le (hu.2 V hv)⟩
  unfold Orbit89.budget at z
  linarith

theorem tensor_near (h : Entries) (ψ : State) (alt : Alternating ψ)
    (n : normalized ψ) (p : p₁ ψ = 7/54) :
    let x := compress ψ
    (∃ U, Nearest x U) ∧
    (∀ U, Nearest x U → gapSq x U ≤ (1/10)^2 →
      972*p₂ ψ + 24*gapSq x U ≤ 89 ∧ (972*p₂ ψ + 24*gapSq x U = 89 ↔ Hits x) ∧
      (gapSq x U ≤ (1/200)^2 → 972*p₂ ψ + 47*gapSq x U ≤ 89)) ∧
    (89 < 972*p₂ ψ → 1/15000 < Orbit89.budget x ∧ 1/420000 < Dual89.distanceSq x ∧
      ∀ V, Unitary16.Unitary V → 1/100 < gapSq x V) := by
  intro x
  have nx : N x = 1 := by unfold x;rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ x = 7/54 := by unfold x;rw [P₁,tensor_compress ψ alt,p]
  have ex : P₂ x = p₂ ψ := by unfold x;rw [P₂,tensor_compress ψ alt]
  rw [← ex]
  exact ⟨nearest_exists x,fun U hu cap => control h x nx px U hu (by linarith),outside h x nx px⟩

end FT
#check FT.control
#print axioms FT.control
#check FT.outside
#print axioms FT.outside
#check FT.tensor_near
#print axioms FT.tensor_near
