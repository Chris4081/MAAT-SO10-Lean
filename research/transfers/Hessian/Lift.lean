import Hessian.Branches

/-! Drop the equal-value equation. The remaining eighteen rows describe
stationary pairs at common occupation. The original inverse certificate
also lifts any prescribed perturbation of its last row. -/
noncomputable section
namespace BranchTransfer
open PairBox
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

def Stationary (z : X) : Prop :=
  admissible (minus z) (z 18) ∧ admissible (plus z) (z 18) ∧
  normal (minus z) (z 7) (z 8) (z 9)=0 ∧ normal (plus z) (z 15) (z 16) (z 17)=0

theorem relaxed (z : X) (h : ∀ i : Fin 19, i ≠ 18 → equations z i = 0) : Stationary z := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · have a : eq7 z=0 := h 7 (by decide)
    simp [Fin.sum_univ_succ,minus]
    unfold eq7 at a
    linarith only [a]
  · have a : eq8 z=0 := h 8 (by decide)
    simp [Fin.sum_univ_succ,degree,minus]
    unfold eq8 at a
    linarith only [a]
  · have a : eq9 z=0 := h 9 (by decide)
    simp [degree,minus]
    unfold eq9 at a
    linarith only [a]
  · have a : eq15 z=0 := h 15 (by decide)
    simp [Fin.sum_univ_succ,plus]
    unfold eq15 at a
    linarith only [a]
  · have a : eq16 z=0 := h 16 (by decide)
    simp [Fin.sum_univ_succ,degree,plus]
    unfold eq16 at a
    linarith only [a]
  · have a : eq17 z=0 := h 17 (by decide)
    simp [degree,plus]
    unfold eq17 at a
    linarith only [a]
  · funext i
    fin_cases i
    · have a : eq0 z=0 := h 0 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq0 at a
      linarith only [a]
    · have a : eq1 z=0 := h 1 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq1 at a
      linarith only [a]
    · have a : eq2 z=0 := h 2 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq2 at a
      linarith only [a]
    · have a : eq2 z=0 := h 2 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq2 at a
      linarith only [a]
    · have a : eq3 z=0 := h 3 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq3 at a
      linarith only [a]
    · have a : eq4 z=0 := h 4 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq4 at a
      linarith only [a]
    · have a : eq4 z=0 := h 4 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq4 at a
      linarith only [a]
    · have a : eq5 z=0 := h 5 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq5 at a
      linarith only [a]
    · have a : eq5 z=0 := h 5 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq5 at a
      linarith only [a]
    · have a : eq6 z=0 := h 6 (by decide)
      simp [normal,haf,degree,minus]
      unfold eq6 at a
      linarith only [a]
  · funext i
    fin_cases i
    · have a : eq10 z=0 := h 10 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq10 at a
      linarith only [a]
    · have a : eq11 z=0 := h 11 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq11 at a
      linarith only [a]
    · have a : eq12 z=0 := h 12 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq12 z=0 := h 12 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq11 z=0 := h 11 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq11 at a
      linarith only [a]
    · have a : eq12 z=0 := h 12 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq12 z=0 := h 12 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq12 at a
      linarith only [a]
    · have a : eq13 z=0 := h 13 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq13 at a
      linarith only [a]
    · have a : eq13 z=0 := h 13 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq13 at a
      linarith only [a]
    · have a : eq14 z=0 := h 14 (by decide)
      simp [normal,haf,degree,plus]
      unfold eq14 at a
      linarith only [a]

theorem relax_shift (u : X) (h : ∀ i : Fin 19, i ≠ 18 → shifted u i = 0) :
    Stationary (actual u) := by
  apply relaxed
  intro i hi
  fin_cases i
  · have e : rhs0 u = 0 := h 0 (by decide)
    rw [← expand0] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs1 u = 0 := h 1 (by decide)
    rw [← expand1] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs2 u = 0 := h 2 (by decide)
    rw [← expand2] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs3 u = 0 := h 3 (by decide)
    rw [← expand3] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs4 u = 0 := h 4 (by decide)
    rw [← expand4] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs5 u = 0 := h 5 (by decide)
    rw [← expand5] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs6 u = 0 := h 6 (by decide)
    rw [← expand6] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs7 u = 0 := h 7 (by decide)
    rw [← expand7] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs8 u = 0 := h 8 (by decide)
    rw [← expand8] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs9 u = 0 := h 9 (by decide)
    rw [← expand9] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs10 u = 0 := h 10 (by decide)
    rw [← expand10] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs11 u = 0 := h 11 (by decide)
    rw [← expand11] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs12 u = 0 := h 12 (by decide)
    rw [← expand12] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs13 u = 0 := h 13 (by decide)
    rw [← expand13] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs14 u = 0 := h 14 (by decide)
    rw [← expand14] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs15 u = 0 := h 15 (by decide)
    rw [← expand15] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs16 u = 0 := h 16 (by decide)
    rw [← expand16] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have e : rhs17 u = 0 := h 17 (by decide)
    rw [← expand17] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)

  · exact (hi rfl).elim

theorem relax_last (u : X) :
    shifted u 18 = 10^144 * ((W (minus (actual u)) - W (plus (actual u))) / 4) := by
  change rhs18 u = _
  rw [← expand18]
  simp [eq18,W,haf,minus,plus,Fin.sum_univ_succ]
  ring

theorem back (u : X) (i : Fin 19) :
    den*u i - evalR (matrix i) u = combo (shifted u) i := by
  fin_cases i
  · exact back0 u
  · exact back1 u
  · exact back2 u
  · exact back3 u
  · exact back4 u
  · exact back5 u
  · exact back6 u
  · exact back7 u
  · exact back8 u
  · exact back9 u
  · exact back10 u
  · exact back11 u
  · exact back12 u
  · exact back13 u
  · exact back14 u
  · exact back15 u
  · exact back16 u
  · exact back17 u
  · exact back18 u

theorem affine_combo (u w : X) (r : ℝ) :
    combo (u - r • w) = combo u - r • combo w := by
  funext i
  fin_cases i
  · change combo0 (u-r • w) = combo0 u-r*combo0 w
    simp only [combo0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo1 (u-r • w) = combo1 u-r*combo1 w
    simp only [combo1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo2 (u-r • w) = combo2 u-r*combo2 w
    simp only [combo2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo3 (u-r • w) = combo3 u-r*combo3 w
    simp only [combo3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo4 (u-r • w) = combo4 u-r*combo4 w
    simp only [combo4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo5 (u-r • w) = combo5 u-r*combo5 w
    simp only [combo5, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo6 (u-r • w) = combo6 u-r*combo6 w
    simp only [combo6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo7 (u-r • w) = combo7 u-r*combo7 w
    simp only [combo7, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo8 (u-r • w) = combo8 u-r*combo8 w
    simp only [combo8, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo9 (u-r • w) = combo9 u-r*combo9 w
    simp only [combo9, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo10 (u-r • w) = combo10 u-r*combo10 w
    simp only [combo10, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo11 (u-r • w) = combo11 u-r*combo11 w
    simp only [combo11, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo12 (u-r • w) = combo12 u-r*combo12 w
    simp only [combo12, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo13 (u-r • w) = combo13 u-r*combo13 w
    simp only [combo13, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo14 (u-r • w) = combo14 u-r*combo14 w
    simp only [combo14, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo15 (u-r • w) = combo15 u-r*combo15 w
    simp only [combo15, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo16 (u-r • w) = combo16 u-r*combo16 w
    simp only [combo16, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo17 (u-r • w) = combo17 u-r*combo17 w
    simp only [combo17, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change combo18 (u-r • w) = combo18 u-r*combo18 w
    simp only [combo18, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

def residual (u : X) := u - step matrix den u
def axis : X := Pi.single 18 1
def target (r : ℝ) : X := (r / den) • combo axis

theorem lifted (u : X) (r : ℝ) (h : residual u = target r) :
    Stationary (actual u) ∧
    10^144 * ((W (minus (actual u)) - W (plus (actual u))) / 4) = r := by
  have pos : (den:ℝ) ≠ 0 := by norm_num [den]
  have e : shifted u - r • axis = 0 := by
    apply trivialKer
    rw [affine_combo]
    funext i
    change combo (shifted u) i - r * combo axis i = 0
    rw [← back]
    have eq : u i - evalR (matrix i) u / den = r / den * combo axis i := congrFun h i
    field_simp at eq
    linear_combination eq
  have v := sub_eq_zero.mp e
  constructor
  · apply relax_shift
    intro i hi
    rw [v]
    simp [axis,hi]
  · rw [← relax_last,v]
    simp [axis]

end BranchTransfer

#print axioms BranchTransfer.lifted
