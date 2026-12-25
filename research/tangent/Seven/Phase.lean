import Seven.Dual

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- A relative phase cannot be corrected by any real price. -/
theorem leading_gap (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18)
    (m : ℝ) :
    2*a.im^2/729 ≤ ‖mismatch (phState a b) m phIndex‖^2 := by
  let c := Complex.I*a*b
  let x := phState a b
  have t := (bladeWedge x phIndex c).unique (phTangent a b hb)
  have e : (c*mismatch x m phIndex).re = -a.im/27 := by
    rw [mismatch,mul_sub,Complex.sub_re,mul_left_comm c (alpha x m (numbering phIndex).val : ℂ),
      Complex.re_ofReal_mul,mul_comm c (conj (x phIndex)),phTangentZero,mul_zero,sub_zero]
    linarith only [t]
  have z : ‖c‖^2 = 1/2 := by
    rw [show c = Complex.I*a*b by rfl,norm_mul,norm_mul,mul_pow,mul_pow,ha,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,hb]
    norm_num
  have u (d : ℂ) : d.re^2 ≤ ‖d‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; linarith only [sq_nonneg d.im]
  have f := u (c*mismatch x m phIndex)
  rw [e,norm_mul,mul_pow,z] at f
  change _ ≤ ‖mismatch x m phIndex‖^2
  linarith only [f]

theorem phase_floor (a : ℂ) (b : ℝ) (ha : ‖a‖^2 = 9) (hb : b^2 = 1/18)
    (m : ℝ) (U : Matrix10) (hu : Unitary16.Unitary U)
    (d : Diag (Cut16.move U (phState a b))) :
    8*a.im^2/729 ≤ ∑ A ∈ triples, loss (Cut16.move U (phState a b)) m A := by
  obtain ⟨n,p⟩ := phData a b ha hb
  rw [invariant _ n p (phDiag a b ha hb) m U hu d]
  unfold loss
  rw [double_count]
  have f := (leading_gap a b ha hb m).trans
    (Finset.single_le_sum (f:=fun i => ‖mismatch (phState a b) m i‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  linarith only [f]

theorem obstruction (q : ℝ) (lo : 65 < q) (hi : q < 89) :
    ∃ x : Input, N x = 1 ∧ P₁ x = 7/54 ∧ Diag x ∧ 972*P₂ x = q ∧
      Eqns x (9/40*(89-q)) ∧ (∀ k, ¬Slope x k) ∧
      ∀ U : Matrix10, Unitary16.Unitary U → Diag (Cut16.move U x) → ∀ m : ℝ,
      (89-q)*(q-65)/1458 ≤ ∑ A ∈ triples, loss (Cut16.move U x) m A := by
  let u := (q-77)/4
  let a : ℂ := ⟨u,Real.sqrt (9-u^2)⟩
  let b := Real.sqrt (1/18)
  have f : 0 < 9-u^2 := by
    unfold u;linarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have im : a.im^2 = 9-u^2 := Real.sq_sqrt f.le
  have ha : ‖a‖^2 = 9 := by
    rw [Complex.sq_norm,Complex.normSq_apply,←sq a.im,im,show a.re = u from rfl]; ring
  have hb : b^2 = 1/18 := Real.sq_sqrt (by norm_num)
  obtain ⟨n,p⟩ := phData a b ha hb
  refine ⟨phState a b,n,p,phDiag _ _ ha hb,?_,?_,phNoSlope _ _ ha hb
    ((Real.sqrt_pos.mpr f).ne'),?_⟩
  · rw [phScore a b ha hb,show a.re = (q-77)/4 from rfl];ring
  · rw [show 9/40*(89-q) = 27/10*(1-a.re/3) by rw [show a.re = (q-77)/4 from rfl];ring]
    exact phEqns a b ha hb
  intro U hu d m
  have z := phase_floor a b ha hb m U hu d
  rw [im] at z
  unfold u at z
  linarith only [z]

end Seven
#check Seven.leading_gap
#print axioms Seven.leading_gap
#check Seven.phase_floor
#print axioms Seven.phase_floor
#check Seven.obstruction
#print axioms Seven.obstruction
