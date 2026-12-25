import Ten.BladeBound

/- The same complementary pair amplitude is shared by all blade tests.
   No phase can be varied separately when two masks overlap. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

def bladePool (I : Finset (Fin 210)) := I.biUnion allowedPairs
def pooled (x : Input) (I : Finset (Fin 210)) (c : Fin 210 → ℂ) :=
  ∑ j ∈ I, c j • bladeForm x j
def demand (x : Input) (k : ℝ) (I : Finset (Fin 210)) (c : Fin 210 → ℂ) :=
  ∑ j ∈ I, c j * ((bladeWeight x k j:ℂ)*conj (x j))

theorem poolInner (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (I : Finset (Fin 210)) (c : Fin 210 → ℂ) :
    ⟪maskedForm x (bladePool I),pooled x I c⟫_ℂ = 2*demand x k I c := by
  rw [pooled,inner_sum,demand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have sub : allowedPairs j ⊆ bladePool I := fun _ h => Finset.mem_biUnion.mpr ⟨j,hj,h⟩
  rw [inner_smul_right,maskedInner x j _ sub,bladeStationarity x n p dg k s]
  ring

theorem poolBound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (I : Finset (Fin 210)) (c : Fin 210 → ℂ) :
    4*‖demand x k I c‖^2 ≤ ‖maskedForm x (bladePool I)‖^2 * ‖pooled x I c‖^2 := by
  have b := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜:=ℂ) (maskedForm x (bladePool I)) (pooled x I c)) 2
  rw [poolInner x n p dg k s,norm_mul,Complex.norm_ofNat,mul_pow,mul_pow] at b
  linarith only [b]

def bladeSlack (x : Input) (k : ℝ) (j : Fin 210) :=
  outsideMass x j * disjointMass x j - (bladeWeight x k j)^2*‖x j‖^2

def bladeResidual (x : Input) (k : ℝ) (j : Fin 210) :=
  (disjointMass x j : ℂ) • maskedForm x (allowedPairs j) -
    ((bladeWeight x k j : ℂ)*x j) • bladeForm x j

theorem bladeDefect (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    ‖bladeResidual x k j‖^2 = 2*disjointMass x j*bladeSlack x k j := by
  rw [bladeResidual,norm_sub_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,
    maskedInner _ _ _ (by exact fun _ h => h),bladeStationarity x n p dg k s j]
  have e : conj (disjointMass x j : ℂ)*((bladeWeight x k j : ℂ)*x j *
      (2*((bladeWeight x k j : ℂ)*conj (x j)))) =
      ((2*disjointMass x j*(bladeWeight x k j)^2*‖x j‖^2 : ℝ):ℂ) := by
    rw [Complex.conj_ofReal,Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj]
    push_cast
    ring
  rw [e,show ∀ v : ℝ, RCLike.re (v:ℂ) = v from fun _ => rfl,norm_smul,norm_smul,norm_mul,mul_pow,mul_pow,mul_pow,
    maskedFormNorm,bladeFormNorm,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,bladeSlack]
  ring

theorem bladeTight (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (tight : bladeSlack x k j = 0) (a b : Orb) (ha : a ∉ (numbering j).val)
    (hb : b ∉ (numbering j).val) :
    (disjointMass x j:ℂ) * CPair.coeff (load x) a b =
      (bladeWeight x k j:ℂ) * x j * bladeMixed x j a b := by
  have y := bladeDefect x n p dg k s j
  rw [tight,mul_zero] at y
  have z := norm_eq_zero.mp (sq_eq_zero_iff.mp y)
  have e := congrArg (fun u : PairSpace => u (a,b)) (sub_eq_zero.mp z)
  have h : (a,b) ∈ allowedPairs j := by simp [allowedPairs,ha,hb]
  simpa only [PiLp.smul_apply,smul_eq_mul,maskedForm,bladeForm,PiLp.toLp_apply,if_pos h] using e

end Ten
#check Ten.poolInner
#print axioms Ten.poolInner
#check Ten.poolBound
#print axioms Ten.poolBound
#check Ten.bladeDefect
#print axioms Ten.bladeDefect
#check Ten.bladeTight
#print axioms Ten.bladeTight
