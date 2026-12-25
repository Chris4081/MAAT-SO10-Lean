import Ten.SecondExchange

/- At a maximum, each blade obeys a joint exclusion involving the
   disjoint mass and the single-exchange mass in the same frame. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 8500000

theorem exchange_support (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (dg : Diag x)
    (j : Fin 210) (c : ℂ) (ph : (conj (x j)*c).re = 0) (r : ℝ) :
    56/27 + 2*(r^2*‖c‖^2)*(occSum x (numbering j).val + exchangeMass x j) ≤
      S (line x (bladeDir j c) r) := by
  let y := line x (bladeDir j c) r
  let z := r^2*‖c‖^2
  have shift : (∑ A, occSum x A * ‖load y A‖^2) - (∑ A, occSum x A * ‖load x A‖^2) =
      occSum x (numbering j).val * (N y-N x) := by
    unfold N
    rw [←load_norm,←load_norm,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : A = (numbering j).val
    · rw [h,mul_sub]
    simp [y,bladeLine,bladeLoad,h]
  have ny : N y = 1+z := (blade_phase_data x n dg j c ph r).1
  have cross : ∑ i, t x i * t y i = 56/27 + occSum x (numbering j).val*z := by
    rw [occMoment,occMoment,ny,n,add_sub_cancel_left] at shift
    have d : ∑ i, CPair.occ (load x) i * CPair.occ (load x) i = 56/27 := by
      simpa only [Diag,t,sq] using dg
    unfold t
    linarith only [shift,d]
  have z0 := Finset.sum_nonneg (s:=Finset.univ) fun i _ => sq_nonneg (t x i - t y i)
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at z0
  unfold Diag at dg
  rw [cross,dg] at z0
  have b : (∑ i, t y i ^ 2) + 2*z*exchangeMass x j ≤ S y := exchange_cost x p dg j c r
  change 56/27 + 2*z*(occSum x (numbering j).val + exchangeMass x j) ≤ S y
  linarith only [z0,b]

theorem exchange_second (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 9)
    (j : Fin 210) (c : ℂ) (ph : (conj (x j)*c).re = 0) :
    18*‖c‖^2 * (2*disjointMass x j + (1-k/9)*exchangeMass x j - bladeWeight x k j) ≤
      quadratic (lag x k) x (bladeDir j c) := by
  let E := 18*‖c‖^2 * (2*disjointMass x j + (1-k/9)*exchangeMass x j - bladeWeight x k j)
  let F (r : ℝ) := E - r^2*‖c‖^4*penalty x k
  change E ≤ _
  rw [← show F 0 = E by simp [F]]
  apply compare_curves x n p k s _ 0 F (by unfold F; fun_prop)
  intro r
  rw [smul_zero,add_zero,lag_form x n p,blade_w_line,bladeReal x n p dg k s j c,ph,
    (blade_phase_data x n dg j c ph r).1]
  refine le_trans ?_ (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exchange_support x n p dg j c ph r) (sub_nonneg.mpr lt.le))) le_rfl)
  unfold F E penalty bladeWeight
  exact le_of_eq (by ring)

theorem exchange_test (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    2*disjointMass x j + (1-k/9)*exchangeMass x j ≤ bladeWeight x k j := by
  obtain ⟨c,ne,ph⟩ := imaginary_choice (x j)
  have lo := mx starState star_data.1.1 star_data.1.2.1
  have lt := price_cap x n p (by linarith only [lo,star_data.2]) k s
  have tan := (bladeNormal x n p dg j c).2
  rw [ph,mul_zero,zero_mul] at tan
  have b := (exchange_second x n p dg k s lt j c ph).trans (tangent_second x n p mx k s _ tan)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (by positivity))

theorem exchange_test_all (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (k : ℝ) (s : Slope x k)
    (U : Matrix10) (hu : Unitary16.Unitary U) (dg : Diag (Cut16.move U x)) :
    let y := Cut16.move U x
    ∀ j : Fin 210, 2*disjointMass y j + (1-k/9)*exchangeMass y j ≤ bladeWeight y k j := by
  have my : Maximal (Cut16.move U x) := by
    intro z nz pz
    rw [(Cut16.unchanged U hu _).2]
    exact mx z nz pz
  exact exchange_test _ ((Cut16.norm_preserved U hu _).trans n)
    ((Cut16.unchanged U hu _).1.trans p) my dg k (multiplierMove U hu x k s)

end Ten
#check Ten.exchange_support
#print axioms Ten.exchange_support
#check Ten.exchange_second
#print axioms Ten.exchange_second
#check Ten.exchange_test
#print axioms Ten.exchange_test
#check Ten.exchange_test_all
#print axioms Ten.exchange_test_all
