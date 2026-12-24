import Holes.Curve
/-! Reduction from any n-particle sector through nine orbitals.
    Only the nontrivial four-particle envelope below uses a compatibility
    hypothesis relating a contracted kernel to the Hodge exterior square. -/
noncomputable section
namespace ParticleHole
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

-- Increasing pair coordinates are counted four times in the ordered sum.
def purity1 (n : ℕ) (x : H ι) : ℝ := S x / (n:ℝ)^2
def purity2 (n : ℕ) (x : H ι) : ℝ := Q x / (count2 n)^2

theorem delta_purity {n : ℕ} (x : H ι) (hn : 0 < n) :
    delta n x = n - (n:ℝ)^2*purity1 n x := by
  rw [purity1,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem formula (n : ℕ) (x : H ι) :
    purity2 n x = (count2 n - ((n:ℝ)-2)*delta n x + residual n x)/(count2 n)^2 := by
  unfold purity2 residual
  ring

theorem by_purity {n m : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (dim : Fintype.card ι = n+m) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    let a := (n:ℝ) - (n:ℝ)^2 * purity1 n x
    a = (m:ℝ) - (m:ℝ)^2 * purity1 m (dual x) ∧
    count2 n ^2 * purity2 n x - count2 n + ((n:ℝ)-2)*a =
      count2 m ^2 * purity2 m (dual x) - count2 m + ((m:ℝ)-2)*a := by
  have hn' : 0 < count2 n := by
    have e : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    exact div_pos (mul_pos (by linarith only [e]) (sub_pos.mpr e)) (by norm_num)
  have hm' : 0 < count2 m := by
    have e : (1:ℝ) < m := by exact_mod_cast (show 1<m by omega)
    exact div_pos (mul_pos (by linarith only [e]) (sub_pos.mpr e)) (by norm_num)
  dsimp only
  rw [← delta_purity _ (show 0<n by omega),← delta_purity _ (show 0<m by omega),
    dual_delta x hx hu dim]
  refine ⟨rfl,?_⟩
  rw [purity2,purity2,mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  have q := dual_residual x hx hu dim
  unfold residual at q
  rw [dual_delta x hx hu dim] at q
  exact q.symm

-- An exact reduction with no compatibility hypotheses.
theorem through_nine {n m : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (dim : Fintype.card ι = n+m) (d : Fintype.card ι ≤ 9) :
    (min n m ≤ 3 ∧ purity2 n x =
      (count2 n - ((n:ℝ)-2)*delta n x)/(count2 n)^2) ∨
    (min n m = 4 ∧ 8 ≤ Fintype.card ι ∧ ∃ y : H ι, (y=x ∨ y=dual x) ∧
      grade 4 y ∧ ‖y‖^2 = 1 ∧ delta 4 y = delta n x ∧ residual 4 y = residual n x ∧
      purity2 n x = (count2 n - ((n:ℝ)-2)*delta 4 y + residual 4 y)/(count2 n)^2) := by
  by_cases e : min n m ≤ 3
  · left
    rw [formula,small_side _ hx hu dim e,add_zero]
    exact ⟨e,rfl⟩
  right
  refine ⟨by omega,by omega,?_⟩
  by_cases h : n=4
  · subst n
    exact ⟨x,Or.inl rfl,hx,hu,rfl,rfl,formula _ _⟩
  have a : m=4 := by omega
  subst m
  refine ⟨dual x,Or.inr rfl,dual_grade x hx dim,dual_unit x hu,
    dual_delta x hx hu dim,dual_residual x hx hu dim,?_⟩
  rw [dual_delta x hx hu dim,dual_residual x hx hu dim,formula]

-- The missing bridge is independent of the inequality. It is an equality
-- of two polynomials in the amplitudes and their complex conjugates.
def Compatible (x : H ι) : Prop :=
  residual 4 x = if Fintype.card ι = 8 then ‖⟪x,dual x⟫_ℂ‖^2 else W x

def upper (d : ℕ) (D : ℝ) :=
  if d = 9 ∧ 2 < D then (5 + Real.sqrt (72*(4-D)-128))^2/81 else D/2

theorem four_upper (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1)
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9) (c : Compatible x) :
    residual 4 x ≤ upper (Fintype.card ι) (delta 4 x) := by
  rw [c,upper]
  rcases d with d|d
  · rw [if_pos d,if_neg (by omega)]
    linarith only [eight x hx hu d]
  rw [if_neg (by omega : Fintype.card ι ≠ 8)]
  split
  · rw [delta,Nat.cast_ofNat,sub_sub_cancel]
    exact curve x hx hu d
  · linarith only [nine x hx hu d]

theorem through_nine_upper {n m : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1)
    (dim : Fintype.card ι = n+m) (d : Fintype.card ι ≤ 9)
    (c : min n m = 4 → ∀ y : H ι, (y=x ∨ y=dual x) → grade 4 y → Compatible y) :
    purity2 n x ≤ (count2 n - ((n:ℝ)-2)*delta n x +
      (if min n m ≤ 3 then 0 else upper (Fintype.card ι) (delta n x))) / count2 n ^2 := by
  rcases through_nine x hx hu dim d with ⟨k,q⟩|⟨k,b,y,oy,hy,hv,dd,_,eq⟩
  · rw [if_pos k,add_zero,q]
  rw [if_neg (by omega : ¬min n m ≤ 3),eq,←dd]
  exact div_le_div_of_nonneg_right
    (add_le_add_left (four_upper _ hy hv (by omega) (c k y oy hy)) _) (sq_nonneg _)

theorem at_seven_over_54 (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1)
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9) (p : purity1 4 x = 7/54)
    (c : Compatible x) : purity2 4 x ≤ 84/972 := by
  have a := four_upper x hx hu d c
  rw [delta_purity x (show 0<4 by decide),p,upper,if_neg (by norm_num)] at a
  rw [formula,delta_purity x (show 0<4 by decide),p]
  norm_num [count2] at a ⊢
  linarith only [a]

#print axioms by_purity
#print axioms through_nine
#print axioms through_nine_upper
#print axioms at_seven_over_54
end ParticleHole
