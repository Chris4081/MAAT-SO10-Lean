import Connect.Quartic
noncomputable section
namespace Connect
open FieldHessian Paper16 Purity16 Orbit89 Fock16 DeletionFock16
open scoped ComplexConjugate
set_option maxHeartbeats 5600000

theorem w_weight (x : Input) : W x = CPair.wt (CPair.coeff (load x)) := by
  rw [W_tensor, tensorX, pair_wedge _ (load_grade _), CPair.weight]

theorem diag_support (x : Input) :
    16/9*N x + 8/9*FourCut.occupation (load x) - 56/27 ≤ S x := by
  rw [S_purity]
  apply le_trans _ (Slater.diag_lower x)
  let t := CPair.occ (load x)
  have tr : ∑ i, t i = 4*N x := by
    change ∑ i, ‖take i (load x)‖^2 = _
    rw [trace_take _ (load_grade _),load_norm]; norm_num [N]
  have z := Finset.sum_nonneg (s:=Finset.univ) fun (i : Fin 4) _ => sq_nonneg (t (first i)-2/3)
  have u := Finset.sum_nonneg (s:=Finset.univ) fun (i : Fin 6) _ => sq_nonneg (t (last i)-2/9)
  simp only [sub_sq, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at z u
  rw [split_ten] at tr
  change 16/9*N x + 8/9*(∑ i, t (first i)) - 56/27 ≤ ∑ i, t i^2
  rw [split_ten]
  linarith only [z,u,tr]

theorem norm_range (x : Input) (n : N x = 1) :
    8/5 ≤ S x ∧ S x ≤ 4 ∧ -(73/5) ≤ energy x ∧ energy x ≤ 7 := by
  have t := Slater.upper x n
  have a := CPair.affine x n
  have s : 8/5 ≤ S x := by
    rw [S_purity]
    apply le_trans _ (Slater.diag_lower x)
    have v := spread_sum _ (load_grade x)
    have z : 0 ≤ spread (load x) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [v,load_norm,show ∑ i, ‖x i‖^2 = 1 from n] at z
    linarith only [z]
  have w : 0 ≤ W x := by rw [W_tensor];unfold wedgeSq;positivity
  have e : W x = 2-32*P₁ x+36*P₂ x := Paper16.identity x n
  unfold energy
  rw [S_purity] at s ⊢
  rw [n]
  refine ⟨s,by linarith only [t],by linarith only [s,w],by linarith only [t,e,a]⟩

theorem scaling (x : Input) (t : ℝ) :
    let y := (t:ℂ) • x
    N y = t^2*N x ∧ S y = t^4*S x ∧ W y = t^4*W x := by
  let y := (t:ℂ) • x
  have e (i : Four) : tensorX y i = (t:ℂ)*tensorX x i := by
    unfold tensorX y
    rw [load_smul]
    simp only [tensor,PiLp.smul_apply,smul_eq_mul]
    ring
  have m (i j : A) : T y i j = (t:ℂ)^2 * T x i j := by
    simp only [T,Matrix.smul_apply,smul_eq_mul,gamma,amp,e,map_mul,Complex.conj_ofReal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have w (i : Eight) : antisym (tensorX y) i = (t:ℂ)^2*antisym (tensorX x) i := by
    simp only [antisym,Purity16.term,copies,e,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  change N y = _ ∧ S y = _ ∧ W y = _
  refine ⟨?_,?_,?_⟩
  · simp only [N,y,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Finset.mul_sum]
  · simp only [s_trace,m,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,mul_pow,Finset.mul_sum]
    simp only [← pow_mul]
  · simp only [W_tensor,wedgeSq,w,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,mul_pow,← Finset.mul_sum,← pow_mul]
    ring

theorem uniform (x : Input) :
    -(73/5)*N x^2 ≤ energy x ∧ energy x ≤ 7*N x^2 ∧
    -(13/27)*N x^2 ≤ level x ∧ level x ≤ 52/27*N x^2 := by
  rcases (show 0 ≤ N x from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with z|p
  · have a : load x = 0 := by
      have u : ‖load x‖^2 = 0 := (load_norm x).trans z.symm
      simpa using u
    have q : x = 0 := by rw [← read_load x,a];ext; simp [Purity16.read]
    obtain ⟨_,s,w⟩ := scaling x 0
    rw [q] at s w z ⊢
    simp only [Complex.ofReal_zero,zero_smul,zero_pow (by decide : 4 ≠ 0),zero_mul] at s w
    unfold energy level
    rw [s,w,←z];norm_num
  let r := (Real.sqrt (N x))⁻¹
  have m : r^2*N x = 1 := by unfold r;rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have k : r^4*N x^2 = 1 := by rw [show r^4=(r^2)^2 by ring,← mul_pow,m];ring
  obtain ⟨n,s,w⟩ := scaling x r
  obtain ⟨lo,hi,f,g⟩ := norm_range _ (n.trans m)
  unfold energy at f g ⊢
  unfold level
  rw [w,s,n,m] at f g
  rw [s] at lo hi
  have rp : 0 < r^4 := by unfold r; positivity
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ rp <;>
    linarith only [f,g,k,lo,hi]
end Connect
#check Connect.w_weight
#print axioms Connect.w_weight
#check Connect.diag_support
#print axioms Connect.diag_support
#check Connect.norm_range
#print axioms Connect.norm_range
#check Connect.scaling
#print axioms Connect.scaling
#check Connect.uniform
#print axioms Connect.uniform
