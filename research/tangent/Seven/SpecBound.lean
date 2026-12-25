import Seven.SpecLoss
noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Attack91
open DeletionFock16 (phase phase_norm)
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

theorem trialMean (x : Input) (n : N x = 1) (dg : Diag x) :
    (∑ A, trial (occSum x A)*‖load x A‖^2) = Var x := by
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have shift : (∑ A, (occSum x A-56/27)*‖load x A‖^2) = 0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,total,mean,mul_one,sub_self]
  calc
    _ = Var x + 1.7744*(∑ A, (occSum x A-56/27)*‖load x A‖^2) := by
      unfold Var
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      unfold trial
      ring
    _ = _ := by rw [shift,mul_zero,add_zero]

/-- Uniform real recentering of the complex residual. The mixed term
vanishes only after all coordinates are paired with the same X. -/
theorem shiftedLoss (x : Input) (n : N x = 1) (dg : Diag x) (c : ℝ) :
    (∑ A, ‖phase Aᶜ * gradient6 x Aᶜ - (((alpha x 1 A + c) : ℝ) : ℂ)*conj (load x A)‖^2) =
    residualSq x 1 + c^2 := by
  let e : Finset Orb ≃ Finset Orb := ⟨fun A => Aᶜ,fun A => Aᶜ,compl_compl,compl_compl⟩
  have swap : (∑ A, (phase Aᶜ * gradient6 x Aᶜ * load x A).re) = W x := by
    have sw : (DeletionFock16.pair (gradient6 x) (load x)).re =
        ∑ A, (phase Aᶜ * gradient6 x Aᶜ * load x A).re := by
      rw [DeletionFock16.pair_formula,←Equiv.sum_comp e,Complex.re_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      change (phase Aᶜ * gradient6 x Aᶜ * load x Aᶜᶜ).re = _
      rw [compl_compl]
    rw [←sw,gradient6,polarPair,Complex.ofReal_re]
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  calc
    _ = residualSq x 1 + (2*c*(W x + 56/27)+c^2)*(∑ A, ‖load x A‖^2)
        - 2*c*(∑ A, occSum x A*‖load x A‖^2)
        - 2*c*(∑ A, (phase Aᶜ * gradient6 x Aᶜ * load x A).re) := by
      simp only [residualSq,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [crossNorm,crossNorm]
      unfold alpha
      ring
    _ = _ := by rw [total,mean,swap];ring

theorem separated (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (w : 31/27 ≤ W x)
    (bounds : ∀ A : Finset Orb, A.card = 4 → 0.67475 ≤ occSum x A ∧ occSum x A ≤ 2.3716) :
    False := by
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun A _ => lossPiece x n w bounds A
  rw [Finset.sum_add_distrib,trialMean x n dg,← Finset.mul_sum,← EuclideanSpace.norm_sq_eq,
    Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,total,← Finset.mul_sum] at sum
  rw [shiftedLoss x n dg] at sum
  have f : Var x ≤ reserve (W x) + residualSq x 1 + 0.2275^2 := by
    linarith only [sum,raisedNorm x 1.699]
  unfold reserve at f
  linarith only [f,gap_nonneg x p dg,identity_all x n p dg]

theorem strongCut (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (q : 89 ≤ 972*P₂ x) :
    2.3716 < L₄ x := by
  have fs : 972*P₂ x = 58+27*W x := score x n p
  have h : 31/27 ≤ W x := by linarith only [fs,q]
  obtain ⟨U,hu,_,_,spec,_,_,sq,_,_,_⟩ := frame x n
  let y := Cut16.move U x
  have ny : N y = 1 := (Cut16.norm_preserved U hu _).trans n
  have py : P₁ y = 7/54 := (Cut16.unchanged U hu _).1.trans p
  have dy : Diag y := sq.trans (by rw [p];norm_num)
  have ys : t y = spectrum x := spec
  have w : 31/27 ≤ W y := by
    have z : 972*P₂ y = 58+27*W y := score y ny py
    have t' : P₂ y = P₂ x := (Cut16.unchanged U hu _).2
    rw [t'] at z
    linarith only [q,z]
  by_contra! hi
  apply separated y ny py dy w
  intro A a
  change _ ≤ ∑ i ∈ A, t y i ∧ ∑ i ∈ A, t y i ≤ _
  rw [ys]
  exact ⟨by linarith only [sortedTail x A a,pairSpectrum x n h],(sorted_four x A a).trans hi⟩

theorem tensorStrong (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (lo : L₄ (compress ψ) ≤ 2.3716) :
    972*p₂ ψ < 89 := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  rw [show p₂ ψ = P₂ (compress ψ) by rw [P₂,tensor_compress ψ alt]]
  exact lt_of_not_ge fun q => (not_lt.mpr lo) (strongCut _ nx px q)

end Seven
#check Seven.shiftedLoss
#print axioms Seven.shiftedLoss
#check Seven.trialMean
#print axioms Seven.trialMean
#check Seven.separated
#print axioms Seven.separated
#check Seven.strongCut
#print axioms Seven.strongCut
#check Seven.tensorStrong
#print axioms Seven.tensorStrong
