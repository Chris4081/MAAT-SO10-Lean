import FreeL.Regular
import FreeL.Path
import FreeL.Rigid
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
def lineAt (x z : PairAmp) (t : ℝ) : PairAmp := fun i => x i + t * z i
def lag (a b : ℝ) (x : PairAmp) := W x - 4*a*N x - b*(2*D x)
def dot (u z : PairAmp) := ∑ i, u i * z i

theorem coordD (x z : PairAmp) (i : Fin 10) :
    HasDerivAt (fun t => lineAt x z t i) (z i) 0 :=
  ((hasDerivAt_id' (0:ℝ)).mul_const (z i) |>.const_add (x i)).congr_deriv (one_mul _)

theorem derivativeN (x z : PairAmp) :
    HasDerivAt (fun t => N (lineAt x z t)) (dot (gradN x) z) 0 := by
  have d := coordD x z
  have v := (((d 0).fun_pow 2).fun_add
      (((d 1).fun_pow 2).fun_add
      (((d 2).fun_pow 2).fun_add
      (((d 3).fun_pow 2).fun_add
      (((d 4).fun_pow 2).fun_add
      (((d 5).fun_pow 2).fun_add
      (((d 6).fun_pow 2).fun_add
      (((d 7).fun_pow 2).fun_add
      (((d 8).fun_pow 2).fun_add
      (((d 9).fun_pow 2).fun_add
      (hasDerivAt_const (0:ℝ) (0:ℝ))))))))))))
  apply v.congr_deriv
  simp [lineAt,dot,gradN,Fin.sum_univ_succ]


theorem derivativeS (x z : PairAmp) :
    HasDerivAt (fun t => 2 * D (lineAt x z t)) (dot (gradS x) z) 0 := by
  have d := coordD x z
  have v := ((((((((d 0).fun_pow 2).fun_add ((d 1).fun_pow 2)).fun_add ((d 2).fun_pow 2)).fun_add ((d 3).fun_pow 2)).fun_pow 2).fun_add
      (((((((d 0).fun_pow 2).fun_add ((d 4).fun_pow 2)).fun_add ((d 5).fun_pow 2)).fun_add ((d 6).fun_pow 2)).fun_pow 2).fun_add
      (((((((d 1).fun_pow 2).fun_add ((d 4).fun_pow 2)).fun_add ((d 7).fun_pow 2)).fun_add ((d 8).fun_pow 2)).fun_pow 2).fun_add
      (((((((d 2).fun_pow 2).fun_add ((d 5).fun_pow 2)).fun_add ((d 7).fun_pow 2)).fun_add ((d 9).fun_pow 2)).fun_pow 2).fun_add
      (((((((d 3).fun_pow 2).fun_add ((d 6).fun_pow 2)).fun_add ((d 8).fun_pow 2)).fun_add ((d 9).fun_pow 2)).fun_pow 2).fun_add
      (hasDerivAt_const (0:ℝ) (0:ℝ))))))).const_mul 2)
  apply v.congr_deriv
  simp [lineAt,dot,degree,gradS,degSum,Fin.sum_univ_succ]
  ring

theorem derivativeW (x z : PairAmp) :
    HasDerivAt (fun t => W (lineAt x z t)) (8 * dot (normal x 0 0 0) z) 0 := by
  have d := coordD x z
  have v := (((((((d 4).fun_mul (d 9)).fun_add ((d 5).fun_mul (d 8))).fun_add ((d 6).fun_mul (d 7))).fun_pow 2).fun_add
      ((((((d 1).fun_mul (d 9)).fun_add ((d 2).fun_mul (d 8))).fun_add ((d 3).fun_mul (d 7))).fun_pow 2).fun_add
      ((((((d 0).fun_mul (d 9)).fun_add ((d 2).fun_mul (d 6))).fun_add ((d 3).fun_mul (d 5))).fun_pow 2).fun_add
      ((((((d 0).fun_mul (d 8)).fun_add ((d 1).fun_mul (d 6))).fun_add ((d 3).fun_mul (d 4))).fun_pow 2).fun_add
      ((((((d 0).fun_mul (d 7)).fun_add ((d 1).fun_mul (d 5))).fun_add ((d 2).fun_mul (d 4))).fun_pow 2).fun_add
      (hasDerivAt_const (0:ℝ) (0:ℝ))))))).const_mul 4)
  apply v.congr_deriv
  simp [lineAt,dot,haf,normal,Fin.sum_univ_succ]
  ring

theorem lag_derivative (x z : PairAmp) (a b : ℝ) :
    HasDerivAt (fun t => lag a b (lineAt x z t)) (8 * dot (normal x a b 0) z) 0 := by
  apply (((derivativeW x z).fun_sub ((derivativeN x z).const_mul (4*a))).fun_sub
    ((derivativeS x z).const_mul b)).congr_deriv
  simp [dot,gradN,gradS,degSum,normal,Fin.sum_univ_succ]
  ring

theorem regular_derivatives (x : PairAmp) (h : Feasible x) (a b : ℝ)
    (test : ∀ z, a * deriv (fun t => N (lineAt x z t)) 0 +
      b * deriv (fun t => 2 * D (lineAt x z t)) 0 = 0) : a = 0 ∧ b = 0 := by
  apply regular x h a b
  intro i
  specialize test (fun j => if i = j then 1 else 0)
  rw [(derivativeN ..).deriv,(derivativeS ..).deriv] at test
  simpa [dot,Finset.sum_ite_eq] using test

theorem stationarity (x : PairAmp) (a b : ℝ) :
    (∀ z, deriv (fun t => lag a b (lineAt x z t)) 0 = 0) ↔ normal x a b 0 = 0 := by
  constructor
  · intro test
    funext i
    specialize test (fun j => if i = j then 1 else 0)
    rw [(lag_derivative ..).deriv] at test
    simpa [dot,Finset.sum_ite_eq] using test
  · intro eq z
    rw [(lag_derivative ..).deriv,eq]
    simp [dot]

theorem candidate (t : ℝ) (s : t^2 = 1/18) : normal (witness t) (29/18) (-1) 0 = 0 := by
  have u : t^3=t/18 := by linear_combination t*s
  funext i
  fin_cases i <;> simp [normal,witness,degree,haf] <;> linarith only [u]

theorem top_stationary (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x)
    (nn : ∀ i, 0 ≤ x i) :
    ∃ p : G, rel x p = witness (Real.sqrt (1/18)) ∧
        ∀ z, deriv (fun t => lag (29/18) (-1) (lineAt (rel x p) z t)) 0 = 0 := by
  obtain ⟨p,hp⟩ := positive_shape x h w nn
  refine ⟨p,hp,(stationarity ..).mpr ?_⟩
  rw [hp]
  exact candidate _ (Real.sq_sqrt (by norm_num))
end PairBox.Free
