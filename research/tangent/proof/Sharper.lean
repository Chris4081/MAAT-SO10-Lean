import Connect.Sign
noncomputable section
namespace Connect
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16
set_option maxHeartbeats 6300000

/- Strengthen weightedVariation, retaining the numerical value. -/
theorem varianceIdentity (x u : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27)
    (direction : ∀ j, u j = (occSum x (numbering j).val : ℂ) * x j) :
    normalResponse x u = 4*((∑ A, (occSum x A)^2 * ‖load x A‖^2) - (56/27)^2) := by
  let m := ∑ A, (occSum x A)^2 * ‖load x A‖^2
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [sq] using diag
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have coeff (t : ℝ) (A : Finset Orb) :
      ‖load (line x u t) A‖^2 = (1+t*occSum x A)^2*‖load x A‖^2 := by
    by_cases h : A.card=4
    · have e : load (line x u t) A = ((1+t*occSum x A : ℝ) : ℂ)*load x A := by
        rw [load_at _ ⟨A,h⟩,load_at x ⟨A,h⟩]
        simp only [line,direction,Equiv.apply_symm_apply,Complex.ofReal_add,Complex.ofReal_mul,
          Complex.ofReal_one]
        ring
      rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · simp [load_grade _ A h]
  have norm (t : ℝ) : N (line x u t) = 1 + t*(2*(56/27)) + t^2*m := by
    unfold N m
    rw [← load_norm,EuclideanSpace.norm_sq_eq,← mean,← total]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [coeff]
    ring
  have dt := hasDerivAt_id' (0:ℝ)
  have dn : HasDerivAt (fun t => N (line x u t)) (2*(56/27)) 0 := by
    rw [funext norm]
    convert (((dt.mul_const (2*(56/27))).const_add 1).add ((dt.pow 2).mul_const m)) using 1
    norm_num
  have low (t : ℝ) : 56/27 + t*(4*m) ≤ S (line x u t) := by
    let y := line x u t
    have est : (∑ i, (2*(CPair.occ (load x) i * CPair.occ (load y) i) -
        CPair.occ (load x) i ^ 2)) ≤ ∑ i, CPair.occ (load y) i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [sq_nonneg (CPair.occ (load y) i - CPair.occ (load x) i)]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,diag,← occMoment] at est
    rw [S_purity]
    apply le_trans _ (est.trans (Slater.diag_lower y))
    rw [← mean]
    unfold m y
    rw [le_sub_iff_add_le]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [coeff]
    have pos : 0 ≤ occSum x A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg pos 3))
      (sq_nonneg ‖load x A‖)]
  have df : HasDerivAt (fun t => level (line x u t)) (normalResponse x u) 0 :=
    (q_diff (quartics x u).2).hasDerivAt
  have dd := df.sub ((((dt.mul_const (4*m)).const_add (56/27))).sub
    ((dn.pow 2).const_mul (56/27)))
  have d := min_deriv (fun t => sub_nonneg.mpr (show
      56/27 + t*(4*m) - (56/27)*N (line x u t)^2 ≤ level (line x u t) from
        sub_le_sub (low t) le_rfl)) (by
        rw [level,S_purity,origin,p]
        norm_num) dd
  simp only [origin,n] at d
  unfold m at d
  linarith only [d]

theorem four_window (x : Input) (n : N x = 1)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27)
    (A : Finset Orb) (a : A.card = 4) :
    8/15 ≤ occSum x A ∧ occSum x A ≤ 8/3 := by
  let t := CPair.occ (load x)
  have tr : ∑ i, t i = 4 := by
    change ∑ i, ‖take i (load x)‖^2 = _
    rw [trace_take _ (load_grade _),load_norm,show ∑ i, ‖x i‖^2 = 1 from n];norm_num
  have b (c d : ℝ) :
      0 ≤ (56/27:ℝ) - 2*d*4 + 10*d^2 - 2*c*occSum x A + 4*(c^2+2*c*d) := by
    have e : 0 ≤ ∑ i, (t i ^ 2 - 2*d*t i + d^2 -
        2*c*(if i ∈ A then t i else 0) + (if i ∈ A then c^2+2*c*d else 0)) := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases h : i ∈ A
      · simp only [h,if_true];linarith only [sq_nonneg (t i-c-d)]
      · simp only [h,if_false];linarith only [sq_nonneg (t i-d)]
    change ∑ i, t i ^ 2 = 56/27 at diag
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,a,Finset.card_univ,
      nsmul_eq_mul,tr,diag] at e
    have card : Fintype.card Orb = 10 := rfl
    rw [card] at e
    norm_num at e
    unfold occSum
    unfold t at e
    linarith only [e]
  constructor
  · linarith only [b (-4/9) (26/45)]
  · linarith only [b (4/9) (2/9)]

theorem variance_bound (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (diag : ∑ i, CPair.occ (load x) i ^ 2 = 56/27) :
    normalResponse x (weighted x) ≤ 4*(3328/3645) := by
  have mean : (∑ A, occSum x A * ‖load x A‖^2) = 56/27 := by
    rw [occMoment]
    simpa only [sq] using diag
  have total : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm];exact n
  have v : (∑ A, (occSum x A)^2*‖load x A‖^2) ≤
      ∑ A, ((8/15+8/3)*(occSum x A*‖load x A‖^2) - (8/15)*(8/3)*‖load x A‖^2) := by
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases h : A.card = 4
    · obtain ⟨l,r⟩ := four_window x n diag A h
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r))
        (sq_nonneg ‖load x A‖)]
    · simp [load_grade _ A h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,mean,total] at v
  rw [varianceIdentity x (weighted x) n p diag (fun _ => rfl)]
  linarith only [v]

theorem cap89 (x : Input) (n : N x = 1) (p : P₁ x = 7/54) (q : 89 ≤ 972*P₂ x)
    (k : ℝ) (s : Slope x k) : k ≤ 13581/1664 := by
  obtain ⟨U,hu,_,_,_,_,_,diag,_,_,_⟩ := Attack91.frame x n
  obtain ⟨p1,p2⟩ := Cut16.unchanged U hu x
  have norm : N (Cut16.move U x) = 1 := (Cut16.norm_preserved U hu x).trans n
  rw [p] at diag
  have dg := diag.trans (show (16:ℝ)*(7/54) = 56/27 by norm_num)
  obtain ⟨c,_,b⟩ := weighted_price _ norm (p1.trans p) dg
    (by rw [p2];linarith only [q]) k (multiplierMove U hu x k s)
  have l := mul_le_mul_of_nonneg_left (variance_bound _ norm (p1.trans p) dg) (sub_nonneg.mpr c.le)
  unfold W at b
  linarith only [b,l,q,p2,Attack91.score _ norm (p1.trans p)]

theorem tensor_cap (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54)
    (mx : ∀ φ : State, Alternating φ → normalized φ → p₁ φ = 7/54 → p₂ φ ≤ p₂ ψ) :
    ∃! k : ℝ, Slope (compress ψ) k ∧ k ≤ 13581/1664 := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have low := mx _ (tensor_alt _) ((tensor_norm _ (load_grade starState)).trans
    ((load_norm _).trans star_data.1.1)) star_data.1.2.1
  change P₂ starState ≤ p₂ ψ at low
  obtain ⟨k,⟨s,_⟩,uniq⟩ := tensor_price ψ alt n p mx
  have q : 89 ≤ 972*P₂ (compress ψ) := by
    rw [P₂,tensor_compress ψ alt]
    linarith only [low,star_data.2]
  exact ⟨k,⟨s,cap89 _ nx px q k s⟩,fun i h => uniq i ⟨h.1,by linarith only [h.2]⟩⟩
end Connect
#check Connect.varianceIdentity
#print axioms Connect.varianceIdentity
#check Connect.four_window
#print axioms Connect.four_window
#check Connect.variance_bound
#print axioms Connect.variance_bound
#check Connect.cap89
#print axioms Connect.cap89
#check Connect.tensor_cap
#print axioms Connect.tensor_cap
