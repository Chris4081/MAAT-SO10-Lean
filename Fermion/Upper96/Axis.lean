import Upper96.Sector
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Fock.Rigidity
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def diagD (X : Four) := 4*(N X)^2 - ∑ i, T X i i ^2
def loss (X : Four) (j i : Axis) := T X i i-T (erased X j) i i
def quad (X : Four) (j : Axis) := 4*(T X j j)^2-∑ i, (loss X j i)^2

lemma diag_natural {X : Four} {t : Axis → ℝ} (hd : TM X = Matrix.diagonal t) :
    diagD X = D X := by
  have e (i : Axis) : T X i i=t i := by change TM X i i=_; rw [hd,Matrix.diagonal_apply_eq]
  rw [diagD,← diag_sum,(diagonal_defect hd).2]
  simp only [e]

lemma loss_sum (X : Four) (j : Axis) : ∑ i, loss X j i = 4*T X j j := by
  unfold loss
  rw [Finset.sum_sub_distrib,axis_total,axis_total,erase_norm]
  ring

lemma quad_cap (X : Four) (j : Axis) : quad X j ≤ 2*(T X j j)^2 := by
  let t := T X j j
  have z : loss X j j = t := by simp [loss,erase_self,t]
  have low := Finset.single_le_sum (f:=fun i => (loss X j i-t/3)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  simp only [z,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,loss_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 10 by rfl,nsmul_eq_mul] at low
  unfold quad
  unfold t at low
  norm_num at low
  linarith only [low]

lemma diag_changed (X : Four) (j i : Axis) (u : ℝ) :
    T (dilate X j u) i i = T (erased X j) i i + u^2*loss X j i := by
  have ez : erased X j = dilate X j 0 := by funext s; simp [erased,dilate]
  rw [loss,ez,one_mass,one_mass,one_mass]
  simp only [br,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> simp [mask,a,b,amp_dilate]; ring

lemma diag_poly (X : Four) (j : Axis) (u : ℝ) :
    diagD (dilate X j u) = diagD (erased X j)+
      u^2*(diagD X-diagD (erased X j)-quad X j)+u^4*quad X j := by
  have e (i : Axis) : T (dilate X j u) i i ^2 = T (erased X j) i i ^2 +
      u^2*(T X i i ^2 - T (erased X j) i i ^2 - loss X j i ^2)+u^4*loss X j i ^2 := by
    rw [diag_changed,loss]
    ring
  simp only [diagD,norm_dilation,e,erase_norm,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,quad]
  ring

lemma wedge_poly (X : Four) (j : Axis) (u : ℝ) :
    wedgeSq (dilate X j u) = wedgeSq (erased X j)+u^2*en (portion X j) := by
  have b := pyth j (oct0 (dilate X j u))
  rw [oct_kept,oct_scaled,en_smul,oct_norm,slice_complement,oct0_down,← portion_norm] at b
  rw [erase_wedge]; linarith only [b]

lemma erased_cap (X : Four) (j : Axis) : 2*wedgeSq (erased X j) ≤ diagD (erased X j) := by
  have h := codimension (erased X j) j
  have p := incident (erased X j) j
  rw [erase_self,diag_sum] at h
  rw [erase_self] at p
  unfold diagD
  linarith only [h,p]

theorem scaled (X : Four) (j : Axis) (s : ℝ) (hs : 0 ≤ s) :
    4*(wedgeSq (erased X j)+s*en (portion X j)) ≤ 3*(diagD (erased X j) +
      s*(diagD X-diagD (erased X j)-quad X j)+s^2*quad X j) := by
  have a := diagonal_sharp (dilate X j (Real.sqrt s))
  rw [diag_sum,← diagD,diag_poly,wedge_poly,show Real.sqrt s ^4 = s^2 by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt hs],Real.sq_sqrt hs] at a
  exact a

theorem axis_data (X : Four) (j : Axis) (hn : N X=1) (hd : diagD X=52/27) :
    7*wedgeSq X ≤ 26/3+6*T X j j-3/2*(T X j j)^2 ∧
    wedgeSq X ≤ 6*T X j j*(1-T X j j)+(1-T X j j)^2 := by
  have a := incident X j
  have b := hodge_one X j
  rw [hn] at a b
  refine ⟨?_,by linarith only [a,b]⟩
  apply Upper96.scale (diagD (erased X j)) (diagD X-diagD (erased X j)-quad X j)
    (quad X j) (wedgeSq (erased X j)) (en (portion X j)) _ _ (by linarith only [hd])
    (by rw [erase_wedge];ring) (erased_cap X j) (quad_cap X j) _ a
  convert scaled X j (3/2) (by norm_num) using 1
  ring

end MAAT.Fock.Cap
