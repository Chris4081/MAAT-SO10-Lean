import Seven.Frames

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

/-- In a triple A single out one pivot j. The other six use the same
    pair form. Subtract the part outside j's mask BEFORE projecting. -/
def cut (j : Fin 210) (y : PairSpace) : PairSpace :=
  WithLp.toLp 2 fun e => if e ∈ allowedPairs j then y e else 0

def off (x : Input) (j : Fin 210) :=
  maskedForm x Finset.univ - maskedForm x (allowedPairs j)

def output (x : Input) (k : ℝ) (j : Fin 210) (A : Finset Orb) (c : Fin 210 → ℂ) :=
  let I := (row A).erase j
  let y := pooled x I c
  (disjointMass x j : ℂ) * (2*demand x k I c - ⟪off x j,y⟫_ℂ)
    - ((bladeWeight x k j:ℂ)*conj (x j)) * ⟪bladeForm x j,y⟫_ℂ

theorem six_neighbors {A : Finset Orb} (a : A ∈ triples) {j : Fin 210} (b : j ∈ row A) :
    ((row A).erase j).card = 6 := by
  rw [Finset.card_erase_of_mem b,width A a]

theorem cutResidual (x : Input) (k : ℝ) (j : Fin 210) (y : PairSpace) :
    ⟪bladeResidual x k j,cut j y⟫_ℂ = ⟪bladeResidual x k j,y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ allowedPairs j
  · simp [cut,h]
  obtain ⟨a,b⟩ := e
  have z : bladeMixed x j a b = 0 := by
    rw [blade_top]
    have b0 : b ∉ (numbering j).valᶜ ∨ a ∉ ((numbering j).valᶜ.erase b) := by
      by_cases u : b ∈ (numbering j).valᶜ
      · exact Or.inr fun v => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_compl.mp (Finset.mem_erase.mp v).2,Finset.mem_compl.mp u⟩)
      · exact Or.inl u
    rcases b0 with b0|a0
    · rw [put_at,if_neg b0,mul_zero]
    · rw [put_at,put_at,if_neg a0,mul_zero,ite_self,mul_zero]
  simp [bladeResidual,maskedForm,bladeForm,z,h]

theorem ortho (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210) :
    ⟪bladeResidual x k j,bladeForm x j⟫_ℂ = 0 := by
  rw [bladeResidual,inner_sub_left,inner_smul_left,inner_smul_left,
    maskedInner _ _ _ (by exact fun _ h => h),bladeStationarity x n p dg k s j,
    inner_self_eq_norm_sq_to_K]
  have realForm : ((RCLike.ofReal ‖bladeForm x j‖ : ℂ))^2 = (2:ℂ)*disjointMass x j := by
    change (↑‖bladeForm x j‖ : ℂ)^2 = _
    rw [←Complex.ofReal_pow,bladeFormNorm]
    push_cast
    rfl
  rw [realForm,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

theorem fullInner (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (I : Finset (Fin 210)) (c : Fin 210 → ℂ) :
    ⟪maskedForm x Finset.univ,pooled x I c⟫_ℂ = 2*demand x k I c := by
  rw [pooled,inner_sum,demand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,maskedInner x j _ (Finset.subset_univ _),bladeStationarity x n p dg k s]
  ring

def testColumn (x : Input) (j : Fin 210) (A : Finset Orb) (c : Fin 210 → ℂ) (z : ℂ) :=
  cut j (pooled x ((row A).erase j) c) - z • bladeForm x j

theorem measured (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (A : Finset Orb) (c : Fin 210 → ℂ) (z : ℂ) :
    ⟪bladeResidual x k j,testColumn x j A c z⟫_ℂ = output x k j A c := by
  rw [testColumn,inner_sub_right,inner_smul_right,ortho x n p dg k s,mul_zero,sub_zero,
    cutResidual,bladeResidual,inner_sub_left,inner_smul_left,inner_smul_left]
  simp only [output,off,inner_sub_left,fullInner x n p dg k s,map_mul,Complex.conj_ofReal]
  ring

theorem projected (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (dg : Diag x) (k : ℝ) (s : Slope x k) (j : Fin 210)
    (A : Finset Orb) (c : Fin 210 → ℂ) (z : ℂ) :
    ‖output x k j A c‖^2 ≤
      2*disjointMass x j*bladeSlack x k j*‖testColumn x j A c z‖^2 := by
  rw [←measured x n p dg k s _ _ _ z,←bladeDefect x n p dg k s,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end Seven
#check Seven.six_neighbors
#print axioms Seven.six_neighbors
#check Seven.cutResidual
#print axioms Seven.cutResidual
#check Seven.ortho
#print axioms Seven.ortho
#check Seven.fullInner
#print axioms Seven.fullInner
#check Seven.measured
#print axioms Seven.measured
#check Seven.projected
#print axioms Seven.projected
