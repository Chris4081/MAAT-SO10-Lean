import TightRegion
import Range91.Coupled

/- Retain the common deletion at the bottom pair. The rotation killing
one off-diagonal entry is allowed even with degenerate occupations. -/
noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Attack91
set_option maxHeartbeats 6500000

theorem pairFloor {w m n p : ℝ} (hw : 31/27 ≤ w) (hn : 0 ≤ n)
    (test : Range91.Two 1 w m n p) :
    2699/8000 < m+n := by
  by_contra! h
  have z : 0 ≤ 2699/8000-m-n := by linarith only [h]
  linarith only [test 2 (by norm_num),hw,z,sq_nonneg (2699/8000-m-n),
    mul_nonneg z hn,sq_nonneg (p-(m/22+7*n/11-1/11)),sq_nonneg (m-21147/116000)]

theorem pairSpectrum (x : Input) (n : N x = 1) (hw : 31/27 ≤ W x) :
    2699/8000 < spectrum x 7 + spectrum x 9 := by
  obtain ⟨_,_,hx,u,eq,o,_,_,w,dg,_⟩ := frame x n
  obtain ⟨_,_,t',nn,two⟩ := Range91.last_pair _ hx u o dg
  have v := pairFloor (hw.trans w.ge) nn two
  rw [←eq]; linarith only [t',v]

theorem sortedTail (x : Input) (A : Finset Orb) (a : A.card = 4) :
    2*(spectrum x 7+spectrum x 9) ≤ ∑ i ∈ A, spectrum x i := by
  let c := spectrum x 6
  let f (i : Orb) := max (c-spectrum x i) 0
  have bound : ∑ i ∈ A, (c-spectrum x i) ≤ ∑ i, f i :=
    (Finset.sum_le_sum (s:=A) fun i _ => le_max_left (c-spectrum x i) 0).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => le_max_right _ _))
  have low (i : Orb) (hi : i ≤ 6) : f i = 0 :=
    max_eq_right (sub_nonpos.mpr (ordered x hi))
  have top (i : Orb) (hi : 6 ≤ i) : f i = c-spectrum x i :=
    max_eq_left (sub_nonneg.mpr (ordered x hi))
  have a2 : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
      (f 7 + (f 8 + (f 9 + 0))))))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    rfl
  rw [a2,low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),
    low 4 (by decide),low 5 (by decide),low 6 (by decide),top 7 (by decide),
    top 8 (by decide),top 9 (by decide),Finset.sum_sub_distrib,Finset.sum_const,a,
    nsmul_eq_mul,Nat.cast_ofNat] at bound
  unfold c at bound
  linarith only [bound,ordered x (show (6:Orb) ≤ 7 by decide),
    ordered x (show (8:Orb) ≤ 9 by decide)]

theorem tailCurve (x : Input) (n : N x = 1) (p : P₁ x = 7/54) :
    W x * (W x - 23/27) ≤ (L₄ x-56/27)*(56/27-2*(spectrum x 7+spectrum x 9)) := by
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
  have hi := var_interval y ny dy (2*(spectrum x 7+spectrum x 9)) (L₄ x) (by
    intro A a
    change _ ≤ ∑ i ∈ A, t y i ∧ ∑ i ∈ A, t y i ≤ _
    rw [ys]; exact ⟨sortedTail x A a,sorted_four x A a⟩)
  rw [←w]
  linarith only [hi,identity_all y ny py dy,gap_nonneg y py dy,residual_nonneg y 1]

theorem cutoffStrict (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (q : 89 ≤ 972*P₂ x) :
    1050568/453381 < L₄ x := by
  have fs : 972*P₂ x = 58+27*W x := score x n p
  have h : 31/27 ≤ W x := by linarith only [fs,q]
  have pos : 0 < W x+8/27 := by linarith only [h]
  have k := mul_nonneg (sub_nonneg.mpr h) pos.le
  have hi : 0 < L₄ x-56/27 := by linarith only [k,spectral_curve x n p]
  linarith only [tailCurve x n p,k,mul_pos hi (sub_pos.mpr (pairSpectrum x n h))]

theorem tensorTail (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (lo : L₄ (compress ψ) ≤ 1050568/453381) :
    972*p₂ ψ < 89 := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  rw [show p₂ ψ = P₂ (compress ψ) by rw [P₂,tensor_compress ψ alt]]
  exact lt_of_not_ge fun q => (not_lt.mpr lo) (cutoffStrict _ nx px q)

end Seven
#check Seven.pairFloor
#print axioms Seven.pairFloor
#check Seven.pairSpectrum
#print axioms Seven.pairSpectrum
#check Seven.sortedTail
#print axioms Seven.sortedTail
#check Seven.tailCurve
#print axioms Seven.tailCurve
#check Seven.cutoffStrict
#print axioms Seven.cutoffStrict
#check Seven.tensorTail
#print axioms Seven.tensorTail
