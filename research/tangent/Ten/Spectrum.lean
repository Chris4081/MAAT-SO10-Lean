import Ten.Universal
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped ComplexConjugate
set_option maxHeartbeats 6500000

open Attack91

theorem sorted_four (x : Input) (A : Finset Orb) (a : A.card = 4) :
    ∑ i ∈ A, spectrum x i ≤ L₄ x := by
  let c := spectrum x 3
  let f (i : Orb) := max (spectrum x i - c) 0
  have b : ∑ i ∈ A, (spectrum x i-c) ≤ ∑ i, f i :=
    (Finset.sum_le_sum (s:=A) fun i _ => le_max_left (spectrum x i-c) 0).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => le_max_right _ _))
  have g : ∑ i, f i = L₄ x - 4*c := by
    have low (i : Orb) (hi : i ≤ 3) : f i = spectrum x i - c :=
      max_eq_left (sub_nonneg.mpr (ordered x hi))
    have top (i : Orb) (hi : 3 ≤ i) : f i = 0 :=
      max_eq_right (sub_nonpos.mpr (ordered x hi))
    have a1 : L₄ x = spectrum x 0 + (spectrum x 1 + (spectrum x 2 + (spectrum x 3 + 0))) := by
      unfold L₄
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
      rfl
    have a2 : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
        (f 7 + (f 8 + (f 9 + 0))))))))) := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
      rfl
    rw [a1,a2,low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),
      top 4 (by decide),top 5 (by decide),top 6 (by decide),top 7 (by decide),
      top 8 (by decide),top 9 (by decide)]
    ring
  rw [g,Finset.sum_sub_distrib,Finset.sum_const,a,nsmul_eq_mul,Nat.cast_ofNat] at b
  linarith only [b]

theorem var_interval (x : Input) (n : N x = 1) (dg : Diag x)
    (l u : ℝ) (interval : ∀ A : Finset Orb, A.card = 4 → l ≤ occSum x A ∧ occSum x A ≤ u) :
    Var x ≤ (u-56/27)*(56/27-l) := by
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [Diag,t,sq] using dg
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have v : (∑ A, (occSum x A)^2*‖load x A‖^2) ≤
      ∑ A, ((l+u)*(occSum x A*‖load x A‖^2) - l*u*‖load x A‖^2) := by
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases h : A.card = 4
    · obtain ⟨hl,hu⟩ := interval A h
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
        (sq_nonneg ‖load x A‖)]
    · simp [load_grade _ A h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,mean,total] at v
  rw [varMoment x n dg]
  linarith only [v]

theorem spectral_curve (x : Input) (n : N x = 1) (p : P₁ x = 7/54) :
    W x * (W x - 23/27) ≤ (L₄ x-56/27)*(56/27-8/15) := by
  obtain ⟨U,hu,_,_,spec,_,_,sq,_,_,_⟩ := frame x n
  let y := Cut16.move U x
  have ny : N y = 1 := (Cut16.norm_preserved U hu _).trans n
  have py : P₁ y = 7/54 := (Cut16.unchanged U hu _).1.trans p
  have dy : Diag y := sq.trans (by rw [p];norm_num)
  have ys : t y = spectrum x := spec
  have w : W y = W x := by
    have z : 972*P₂ y = 58+27*W y := score y ny py
    have t' : P₂ y = P₂ x := (Cut16.unchanged U hu _).2
    rw [t'] at z
    unfold W at *
    linarith only [z,score x n p]
  have hi := var_interval y ny dy (8/15) (L₄ x) (by
    intro A a
    refine ⟨(four_window y ny dy A a).1,?_⟩
    change ∑ i ∈ A, t y i ≤ _
    rw [ys]; exact sorted_four x A a)
  rw [←w]
  linarith only [hi,identity_all y ny py dy,gap_nonneg y py dy,residual_nonneg y 1]

theorem small_top (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (l : L₄ x ≤ 179/78) : 972*P₂ x ≤ 89 := by
  by_contra! h
  have w : 31/27 < W x := by unfold W; linarith only [h,score x n p]
  have g : 0 < W x + 8/27 := by linarith only [w]
  linarith only [spectral_curve x n p,l,mul_pos g (sub_pos.mpr w)]

end Ten
#check Ten.sorted_four
#print axioms Ten.sorted_four
#check Ten.var_interval
#print axioms Ten.var_interval
#check Ten.spectral_curve
#print axioms Ten.spectral_curve
#check Ten.small_top
#print axioms Ten.small_top
