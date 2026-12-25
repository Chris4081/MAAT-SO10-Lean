import Ten.SecondMask
import Ten.SecondTest

/- Every coordinate, including a zero coordinate, admits a nonzero complex
   direction which leaves its squared magnitude fixed to first order. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 8500000

theorem blade_square_zero (j : Fin 210) (a b : Orb) :
    CPair.coeff (load (bladeUnit j)) a b = 0 := by
  let A := (numbering j).val
  have ne : (Aᶜ.erase b).erase a ≠ A := by
    intro e
    have card : A.card = 4 := (numbering j).property
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have h : i ∈ (Aᶜ.erase b).erase a := e.symm ▸ hi
    have z := (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    exact (Finset.mem_compl.mp z) hi
  change bladeMixed (bladeUnit j) j a b = 0
  rw [blade_top]
  unfold A at ne
  simp [put_at,bladeLoad,ne]

theorem imaginary_choice (z : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ (conj z*c).re = 0 := by
  by_cases e : z = 0
  · exact ⟨1,one_ne_zero,by simp [e]⟩
  refine ⟨z*Complex.I,mul_ne_zero e Complex.I_ne_zero,?_⟩
  rw [← mul_assoc,Complex.conj_mul',Complex.mul_I_re]
  simp [sq,Complex.mul_im]

theorem blade_w_line (x : Input) (j : Fin 210) (c : ℂ) (r : ℝ) :
    W (line x (bladeDir j c) r) = W x + r*(4*(c*bladeContraction x j).re)
      + 4*r^2*‖c‖^2 * disjointMass x j := by
  let f (a b : Orb) := 4*(c*(conj (CPair.coeff (load x) a b)*bladeMixed x j a b)).re
  have term (a b : Orb) :
      ‖CPair.coeff (load (line x (bladeDir j c) r)) a b‖^2 =
      ‖CPair.coeff (load x) a b‖^2 + r*f a b + 4*r^2*‖c‖^2 * ‖bladeMixed x j a b‖^2 := by
    rw [bladeCoeff,blade_square_zero,mul_zero,mul_zero,add_zero]
    unfold f
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  have fsum : (∑ a, ∑ b, f a b)/2 = 4*(c*bladeContraction x j).re := by
    simp only [f,bladeContraction,←mul_div_assoc,Complex.div_ofNat_re,Finset.mul_sum,
      Complex.re_sum]
  rw [wedgeWeight,wedgeWeight,CPair.wt,CPair.wt]
  simp only [term,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [blade_mixed_mass,← fsum]
  ring

theorem blade_phase_data (x : Input) (n : N x = 1) (dg : Diag x)
    (j : Fin 210) (c : ℂ) (ph : (conj (x j)*c).re = 0) (r : ℝ) :
    N (line x (bladeDir j c) r) = 1+r^2*‖c‖^2 ∧
      56/27 + 2*(r^2*‖c‖^2)*occSum x (numbering j).val ≤ S (line x (bladeDir j c) r) := by
  let A := (numbering j).val
  let u := bladeDir j c
  let z := r^2*‖c‖^2
  have coeff (B : Finset Orb) :
      ‖load (line x u r) B‖^2 = ‖load x B‖^2 + (if B=A then z else 0) := by
    unfold u A
    rw [bladeLine,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,bladeLoad]
    by_cases h : B = (numbering j).val
    · subst B
      rw [if_pos rfl,if_pos rfl,mul_one,load_at,Equiv.symm_apply_apply]
      simp only [z,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im] at ph ⊢
      linarith only [congrArg (fun t => 2*r*t) ph]
    simp [h]
  constructor
  · change N (line x u r) = 1+z
    rw [← n]
    unfold N
    rw [← load_norm,← load_norm,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [coeff,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  apply occ_support _ _ _ _ dg
  intro i
  have term (B : Finset Orb) :
      (if i ∈ B then ‖load (line x u r) B‖^2 else 0) =
        (if i ∈ B then ‖load x B‖^2 else 0) +
          (if B=A then z * (if i ∈ A then 1 else 0) else 0) := by
    rw [coeff]
    by_cases h : B=A
    · subst B
      by_cases hi : i ∈ A <;> simp [hi]
    simp only [if_neg h,add_zero]
  change CPair.occ (load (line x u r)) i = CPair.occ (load x) i + z*(if i ∈ A then 1 else 0)
  rw [CPair.occ_sum,CPair.occ_sum]
  simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]


theorem blade_second_lower (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (lt : k < 9)
    (j : Fin 210) (c : ℂ) (ph : (conj (x j)*c).re = 0) :
    18*‖c‖^2 * (2*disjointMass x j - bladeWeight x k j) ≤
      quadratic (lag x k) x (bladeDir j c) := by
  let F (r : ℝ) := 18*‖c‖^2 * (2*disjointMass x j - bladeWeight x k j) -
    r^2*‖c‖^4*penalty x k
  have E : F 0 = 18*‖c‖^2 * (2*disjointMass x j - bladeWeight x k j) := by simp [F]
  rw [← E]
  apply compare_curves x n p k s _ 0 F (by unfold F; fun_prop)
  intro r
  rw [smul_zero,add_zero,lag_form x n p,blade_w_line,bladeReal x n p dg k s j c,ph]
  obtain ⟨nm,sl⟩ := blade_phase_data x n dg j c ph r
  rw [nm]
  refine le_trans ?_ (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left sl
    (sub_nonneg.mpr lt.le))) le_rfl)
  unfold F penalty bladeWeight
  exact le_of_eq (by ring)

theorem blade_test (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    2*disjointMass x j ≤ bladeWeight x k j := by
  obtain ⟨c,ne,ph⟩ := imaginary_choice (x j)
  have lo := mx starState star_data.1.1 star_data.1.2.1
  have lt := price_cap x n p (by linarith only [lo,star_data.2]) k s
  have tan := (bladeNormal x n p dg j c).2
  rw [ph,mul_zero,zero_mul] at tan
  have b := (blade_second_lower x n p dg k s lt j c ph).trans (tangent_second x n p mx k s _ tan)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (by positivity))

theorem blade_test_all (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (mx : Maximal x) (k : ℝ) (s : Slope x k)
    (U : Matrix10) (hu : Unitary16.Unitary U) (dg : Diag (Cut16.move U x)) :
    ∀ j : Fin 210, 2*disjointMass (Cut16.move U x) j ≤ bladeWeight (Cut16.move U x) k j := by
  have my : Maximal (Cut16.move U x) := by
    intro z nz pz
    rw [(Cut16.unchanged U hu _).2]
    exact mx z nz pz
  exact blade_test _ ((Cut16.norm_preserved U hu _).trans n)
    ((Cut16.unchanged U hu _).1.trans p) my dg k (multiplierMove U hu x k s)

end Ten
#check Ten.blade_square_zero
#print axioms Ten.blade_square_zero
#check Ten.imaginary_choice
#print axioms Ten.imaginary_choice
#check Ten.blade_w_line
#print axioms Ten.blade_w_line
#check Ten.blade_phase_data
#print axioms Ten.blade_phase_data
#check Ten.blade_second_lower
#print axioms Ten.blade_second_lower
#check Ten.blade_test
#print axioms Ten.blade_test
#check Ten.blade_test_all
#print axioms Ten.blade_test_all
