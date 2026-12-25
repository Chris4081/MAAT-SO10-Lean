import Ten.PhaseRow

/- Rotate only the leading determinant. The line used to differentiate
   at zero is the tangent of that rotation and need not stay on the sphere. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Fock16 Connect Finset
open PairLift (blade block edge mate code isolated absent present)
open DeletionFock16 (pair pair_formula pair_neg10 pair_put phase split_total)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 9300000
set_option maxRecDepth 11500

def phIndex := numbering.symm ⟨blade 0, by decide +kernel⟩

theorem phFirst (a : ℂ) (b : ℝ) : phState a b phIndex = a*b := by
  rw [phState,Purity16.read,phIndex,Equiv.apply_symm_apply,phAt]
  rfl

theorem phLine (a : ℂ) (b : ℝ) (r : ℝ) :
    line (phState a b) (bladeDir phIndex (Complex.I*a*b)) r =
      phState (a+r*Complex.I*a) b := by
  have eq : (numbering phIndex).val = blade 0 := by simp [phIndex]
  apply_fun load using fun x y h => (read_load x).symm.trans
    ((congrArg Purity16.read h).trans (read_load y))
  rw [bladeLine,phLoaded,phLoaded]
  ext A : 1
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,bladeLoad,eq]
  by_cases u : ∀ i, blade i ≠ A
  · rw [phOutside _ _ A u,phOutside _ _ A u,if_neg (Ne.symm (u 0))]
    ring
  push Not at u
  obtain ⟨m,rfl⟩ := u
  simp only [phAt,PairLift.inj.eq_iff]
  fin_cases m <;> simp [phVec]
  ring

theorem phTangent (a : ℂ) (b : ℝ) (hb : b^2 = 1/18) :
    HasDerivAt (fun r => W (line (phState a b) (bladeDir phIndex (Complex.I*a*b)) r))
      (-4*a.im/27) 0 := by
  simp only [phLine,phW _ b hb]
  apply (poly_deriv (a:=2/9+‖a+2‖^2/27) (q:=‖a‖^2/27) (c:=0) (e:=0) ?_).1
  intro r
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem phTangentZero (a : ℂ) (b : ℝ) :
    (conj (phState a b phIndex)*(Complex.I*a*b)).re = 0 := by
  rw [phFirst]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

end Ten
#check Ten.phFirst
#print axioms Ten.phFirst
#check Ten.phLine
#print axioms Ten.phLine
#check Ten.phTangent
#print axioms Ten.phTangent
#check Ten.phTangentZero
#print axioms Ten.phTangentZero
