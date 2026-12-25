import FourWitness
noncomputable section
namespace Audit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single Rest BasisF Finset LinearF
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500


/-- A deleted row must have enough surviving neighbours, taken together,
    to exhaust the unused deletion allowance. -/
theorem reserve (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (D L : ℝ) (dl : D < 1) (l : 0 < L)
    (s : Protected x D) (g : Mask) (d : N (gone x g) + L ≤ D)
    (clean : ¬ Meet (stay x g) 1) :
    L*(972*P₂ x-89) ≤ 3100 * oneMass x ∧
    L*(972*P₂ x-89) ≤ 5208000 * maxOne x := by
  let a := stay x g
  obtain ⟨y,ny,w,cy,same⟩ := core x n D dl s g (by linarith only [d,l]) clean
  obtain ⟨f,hp⟩ := paired_large y ny w cy
  have fp : ToPair.paired a f := fun A h => hp _ ((same A).mpr h)
  obtain ⟨z,nz,hz,hk,sz,wz⟩ := filter_chart x n f univ
  have paired : ToPair.paired z f :=
    (pair_coords z f).mpr fun k b i => hz k b i (mem_univ _)
  have fine := LinearF.penalty x z n p f paired nz sz wz
  have charged : L*(N x-N z) ≤ ∑ k, ∑ B, pay x a (numbering k).val B := by
    rw [N,N,←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases e : z k = x k
    · rw [e,sub_self,mul_zero]
      exact sum_nonneg fun B _ => pay_nn _ _ _ _
    have bad : ¬ ∀ i, member f i k := fun h => e (hk k fun i _ => h i)
    have h0 : load a (numbering k).val = 0 := by
      by_contra v
      exact bad (fp _ v)
    have high := all_lost x n D dl s g clean f fp k bad
    refine le_trans ?_ (paid_row x g k h0)
    have b : L ≤ N (gone x (prune g (numbering k).val)) - N (gone x g) := by
      linarith only [high,d]
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ‖x k‖),mul_nonneg l.le (sq_nonneg ‖z k‖)]
  have total : (∑ k, ∑ B, pay x a (numbering k).val B) ≤ 840 * maxOne x := by
    calc
      _ ≤ ∑ _ : Fin 210, 4 * maxOne x := sum_le_sum fun k _ =>
        four_pay x a f fp _ (numbering k).property
      _ = _ := by simp;ring
  rw [n] at charged
  have u := mul_le_mul_of_nonneg_left fine l.le
  exact ⟨by linarith only [u,charged,invoices x a],by linarith only [u,charged,total]⟩

theorem mass_route (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x)
    (D m : ℝ) (dl : D < 1) (mp : 0 < m) (s : Protected x D)
    (slack : 210*(4*m^2) + oneMass x ≤ 4*m*(D-1/17000)) :
    (972*P₂ x-89)/54000000 < oneMass x := by
  have d : N (gone x (greedy x m)) + 1/17000 ≤ D := by
    rw [←le_sub_iff_add_le]
    exact le_of_mul_le_mul_left ((greedy_bound _ _ mp).trans slack) (by positivity)
  have h := (reserve x n p D (1/17000) dl (by norm_num) s _ d (independent _ _)).1
  linarith only [h,b]

theorem peak_route (x : Input) (n : N x = 1) (p : P₁ x = 7/54)
    (b : 89 < 972*P₂ x)
    (D m : ℝ) (dl : D < 1) (mp : 0 < m) (s : Protected x D)
    (slack : 210*m + 1/2860 ≤ D) (small : maxOne x ≤ m^2) :
    (972*P₂ x-89)/15000000000 < maxOne x := by
  let g (i : Fin 210) := m < ‖x i‖^2
  have hs : stay x g = heavy x m := by
    funext k
    unfold stay heavy g
    by_cases t : m < ‖x k‖^2 <;> simp [t]
  have hg : gone x g = BasisF.light x m := by
    funext k
    unfold gone BasisF.light g
    by_cases t : m < ‖x k‖^2 <;> simp [t]
  have d : N (gone x g) + 1/2860 ≤ D := by
    rw [hg]
    linarith only [discarded x m mp.le,slack]
  have h := (reserve x n p D (1/2860) dl (by norm_num) s g d
    (by rw [hs]; exact cut_clean x m mp.le small)).2
  linarith only [h,b]

end Audit
#check Audit.reserve
#print axioms Audit.reserve
#check Audit.mass_route
#print axioms Audit.mass_route
#check Audit.peak_route
#print axioms Audit.peak_route
