import Ten.Final

/- Local check of the upper bound versus attained maximum in Ten.tensor_small.
   The natural-frame transfer below follows Ten.spectral_curve. -/
noncomputable section
namespace SixCheck
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Attack91
set_option maxHeartbeats 6500000

theorem six (x : Input) (B : Finset Orb) (b : B.card = 6) :
    ∑ i ∈ B, spectrum x i ≤ 3/2 * L₄ x := by
  let c := spectrum x 3
  let f (i : Orb) := max (spectrum x i - c) 0
  have bound : ∑ i ∈ B, (spectrum x i-c) ≤ ∑ i, f i :=
    (Finset.sum_le_sum (s:=B) fun i _ => le_max_left (spectrum x i-c) 0).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => le_max_right _ _))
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
  rw [a2,low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),
    top 4 (by decide),top 5 (by decide),top 6 (by decide),top 7 (by decide),
    top 8 (by decide),top 9 (by decide),Finset.sum_sub_distrib,Finset.sum_const,b,
    nsmul_eq_mul,Nat.cast_ofNat] at bound
  unfold c at bound
  linarith only [bound,a1,ordered x (show (0:Orb) ≤ 3 by decide),
    ordered x (show (1:Orb) ≤ 3 by decide),ordered x (show (2:Orb) ≤ 3 by decide)]

theorem curve (x : Input) (n : N x = 1) (p : P₁ x = 7/54) :
    W x * (W x - 23/27) ≤ (L₄ x-56/27)*(56/27-4+3/2*L₄ x) := by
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
  have hi := var_interval y ny dy (4-3/2*L₄ x) (L₄ x) (by
    intro A a
    change 4-3/2*L₄ x ≤ ∑ i ∈ A, t y i ∧ ∑ i ∈ A, t y i ≤ L₄ x
    have z := Finset.sum_add_sum_compl A (t y)
    rw [massTrace y ny,ys] at z
    rw [ys]
    have b : Aᶜ.card = 6 := by rw [Finset.card_compl,a];rfl
    exact ⟨by linarith only [z,six x Aᶜ b],sorted_four x A a⟩)
  rw [←w]
  linarith only [hi,identity_all y ny py dy,gap_nonneg y py dy,residual_nonneg y 1]

lemma finite {L W : ℝ} (a : W*(W-23/27) ≤ (L-56/27)*(56/27-8/15))
    (b : W*(W-23/27) ≤ (L-56/27)*(56/27-4+3/2*L)) (lo : L ≤ 2.297776) :
    W < 31/27 := by
  by_contra! h
  have k := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ W+8/27 by linarith only [h])
  have u : 179/78 ≤ L := by linarith only [k,a]
  linarith only [k,b,lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr u)]

theorem strict (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (lo : L₄ x ≤ 2.297776) : 972*P₂ x < 89 := by
  have f := finite (spectral_curve x n p) (curve x n p) lo
  unfold W at f
  linarith only [score x n p,f]

theorem tensor (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) (low : L₄ (compress ψ) ≤ 2.297776) :
    972*p₂ ψ < 89 := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have z := strict _ nx px low
  rwa [P₂,tensor_compress ψ alt] at z


def cutoff : ℝ := (136 + 4*Real.sqrt 157)/81

theorem crossing :
    (cutoff-56/27)*(56/27-4+3/2*cutoff) = 248/729 ∧
    2.297776 < cutoff ∧ cutoff < 2.297777 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 157 by norm_num)
  have lower : (81*2.297776-136)/4 < Real.sqrt 157 := by
    by_contra! h
    linarith only [sq,pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2]
  have upper : Real.sqrt 157 < (81*2.297777-136)/4 := by
    by_contra! h
    linarith only [sq,pow_le_pow_left₀ (by norm_num) h 2]
  unfold cutoff
  exact ⟨by linarith only [sq], by linarith only [lower], by linarith only [upper]⟩

theorem at_or_above {x : Input} (n : N x = 1) (p : P₁ x = 7/54)
    (q : 89 ≤ 972*P₂ x) : cutoff ≤ L₄ x ∧ (89 < 972*P₂ x → cutoff < L₄ x) := by
  have fs : 972*P₂ x = 58+27*W x := score x n p
  have h : 31/27 ≤ W x := by linarith only [fs,q]
  have pos : 0 < W x+8/27 := by linarith only [h]
  have k := mul_nonneg (sub_nonneg.mpr h) pos.le
  have u : 179/78 ≤ L₄ x := by linarith only [k,spectral_curve x n p]
  have a : 0 < 3/2*(cutoff+L₄ x)-4-28/27 := by linarith only [u,crossing.2.1]
  constructor
  · by_contra! lo
    linarith only [mul_pos (sub_pos.mpr lo) a,crossing.1,k,curve x n p]
  · intro qq
    by_contra! lo
    have j : 31/27 < W x := by linarith only [fs,qq]
    linarith only [mul_nonneg (sub_nonneg.mpr lo) a.le,crossing.1,
      mul_pos (sub_pos.mpr j) pos,curve x n p]

theorem tensor_exact (ψ : State) (alt : Alternating ψ) (n : normalized ψ)
    (p : p₁ ψ = 7/54) :
    (L₄ (compress ψ) < cutoff → 972*p₂ ψ < 89) ∧
    (L₄ (compress ψ) ≤ cutoff → 972*p₂ ψ ≤ 89) := by
  have nx : N (compress ψ) = 1 := by
    rw [N,← load_norm,← tensor_norm _ (load_grade _),tensor_compress ψ alt];exact n
  have px : P₁ (compress ψ) = 7/54 := by rw [P₁,tensor_compress ψ alt,p]
  have eq : p₂ ψ = P₂ (compress ψ) := by rw [P₂,tensor_compress ψ alt]
  rw [eq]
  constructor
  · exact fun lo => lt_of_not_ge fun q => (not_le.mpr lo) (at_or_above nx px q).1
  · exact fun lo => le_of_not_gt fun q => (not_lt.mpr lo) ((at_or_above nx px q.le).2 q)

end SixCheck
#check SixCheck.six
#print axioms SixCheck.six
#check SixCheck.curve
#print axioms SixCheck.curve
#check SixCheck.finite
#print axioms SixCheck.finite
#check SixCheck.strict
#print axioms SixCheck.strict
#check SixCheck.tensor
#print axioms SixCheck.tensor
#check SixCheck.cutoff
#check SixCheck.crossing
#print axioms SixCheck.crossing
#check SixCheck.at_or_above
#print axioms SixCheck.at_or_above
#check SixCheck.tensor_exact
#print axioms SixCheck.tensor_exact
