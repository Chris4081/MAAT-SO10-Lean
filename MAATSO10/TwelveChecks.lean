import MAATSO10.TwelveResult

/-! Spectral transfer at the original radius. A five-axis projection
which follows from the individual incidence bounds. -/
noncomputable section
namespace MAAT.Cone
open MAAT.Fock
open scoped Matrix

theorem last_four {X : Four} {g : Rotation} (hg : g*gᵀ = 1)
    {t : Axis → ℝ} (he : TM (changeAxes g X) = Matrix.diagonal t) :
    wedgeSq X ≤ 2.2*N X*(t 6+t 7+t 8+t 9) := by
  have h := Cut.linear (changeAxes g X)
  have e (i : Axis) : T (changeAxes g X) i i = t i := by
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  rw [Cut.H,e,e,e,e,(change_data g hg X).2.2,oN _ hg] at h
  exact h

theorem last_three_impossible {X : Four} {g : Rotation} (hg : g*gᵀ = 1)
    (he : TM (changeAxes g X) = Matrix.diagonal LastThree.occ)
    (hn : N X = LastThree.n) (hw : wedgeSq X = LastThree.W₁) : False := by
  have h := last_four hg he
  rw [hn,hw] at h
  norm_num [LastThree.occ,LastThree.W₁,LastThree.n] at h

theorem stronger_threshold (X : Four) (hn : N X = 1) (hd : D X = 1.499252)
    (hh : Cut.H X ≤ 0.288) : 2.364904 ≤ P X := by
  have h := Cut.linear X
  rw [hn] at h
  linarith only [h,hh,hd,exterior_identity X]

theorem five_profile {n W : ℝ} {t w : Axis → ℝ} (h : AxisProfile n W t w) :
    W ≤ 2*(t 5*(n-t 5)+t 6*(n-t 6)+t 7*(n-t 7)+t 8*(n-t 8)+t 9*(n-t 9)) := by
  have hs := h.1
  rw [sum_axes] at hs
  linarith only [hs,(h.2 0).2.1,(h.2 1).2.1,(h.2 2).2.1,(h.2 3).2.1,(h.2 4).2.1,
    (h.2 5).2.2.1,(h.2 6).2.2.1,(h.2 7).2.2.1,(h.2 8).2.2.1,(h.2 9).2.2.1]

theorem five (X : Four) :
    let h := T X 5 5 + Cut.H X
    wedgeSq X ≤ 2*N X*h - 2/5*h^2 := by
  have m := five_profile (profile X)
  dsimp only [Cut.H] at *
  linarith only [m,sq_nonneg (T X 5 5-T X 6 6),sq_nonneg (T X 5 5-T X 7 7),
    sq_nonneg (T X 5 5-T X 8 8),sq_nonneg (T X 5 5-T X 9 9),
    sq_nonneg (T X 6 6-T X 7 7),sq_nonneg (T X 6 6-T X 8 8),
    sq_nonneg (T X 6 6-T X 9 9),sq_nonneg (T X 7 7-T X 8 8),
    sq_nonneg (T X 7 7-T X 9 9),sq_nonneg (T X 8 8-T X 9 9)]

end MAAT.Cone
