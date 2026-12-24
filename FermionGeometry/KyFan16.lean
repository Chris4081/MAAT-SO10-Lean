import FermionGeometry.Paper16
noncomputable section
namespace KyFan16
open Fock16 VDrop16 Fields16 CF16
open scoped InnerProductSpace
set_option maxHeartbeats 6000000

def Lambda (J : Probe) := sSup (Set.range fun D : Basis4 Inn => top D J)

-- Projection onto ANY two-dimensional subspace costs at most the two
-- leading squared singular values. No rank or simplicity hypothesis.
theorem maximum (J : Probe) :
    ∃ (D : Basis4 Inn) (A : OrthonormalBasis Spec16.Six ℂ Holes16.Out)
      (l : Fin 4 → ℝ), (∀ i, 0 ≤ l i) ∧ (∀ i, J (D i) = (l i:ℂ) • A (.inl i)) ∧
        Antitone (fun i => ‖J (D i)‖^2) ∧ (∀ R : Basis4 Inn, top R J ≤ top D J) ∧
        Lambda J = top D J ∧ Lambda J = (l 0)^2 + (l 1)^2 := by
  obtain ⟨D,A,l,nn,co,dec,full⟩ := Spec16.rectangular (by simp) (by simp) J
  have fld (x : Inn) :
      ‖J x‖^2 = ∑ i, ‖J (D i)‖^2*‖⟪D i,x⟫_ℂ‖^2 := by
    have orth := orthonormal_iff_ite.mp A.orthonormal
    have ij (i : Fin 4) : ⟪A (.inl i), J x⟫_ℂ = D.repr x i * (l i:ℂ) := by
      rw [full,inner_sum]
      simp [inner_smul_right,orth]
    have zero (i : Fin 2) : ⟪A (.inr i), J x⟫_ℂ = 0 := by
      rw [full,inner_sum]
      simp [inner_smul_right,orth]
    rw [← A.sum_sq_norm_inner_right (J x),Fintype.sum_sum_type]
    simp only [zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Finset.sum_const_zero,add_zero,ij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [co,norm_smul,A.orthonormal.1,mul_one,D.repr_apply_apply,norm_mul]
    ring
  have m (R : Basis4 Inn) : top R J ≤ top D J := by
    let a (i : Fin 4) := ‖⟪D i,R 0⟫_ℂ‖^2 + ‖⟪D i,R 1⟫_ℂ‖^2
    have an (i : Fin 4) : 0 ≤ a i := by unfold a;positivity
    have mx (i : Fin 4) : a i ≤ 1 := by
      have t := R.sum_sq_norm_inner_left (D i)
      rw [Fin.sum_univ_four,D.orthonormal.1] at t
      unfold a
      linarith only [t,sq_nonneg ‖⟪D i,R 2⟫_ℂ‖,sq_nonneg ‖⟪D i,R 3⟫_ℂ‖]
    have s : ∑ i, a i ≤ 2*1 := by
      unfold a
      rw [Finset.sum_add_distrib,D.sum_sq_norm_inner_right,D.sum_sq_norm_inner_right,
        R.orthonormal.1,R.orthonormal.1]
      norm_num
    have z := Holes16.weights _ a _ dec (fun _ => sq_nonneg _) an mx s
    rw [mul_one] at z
    unfold top
    rw [fld (R 0),fld (R 1),← Finset.sum_add_distrib]
    simp_rw [← mul_add]
    exact z
  have t : Lambda J = top D J :=
    IsGreatest.csSup_eq (show IsGreatest (Set.range fun R : Basis4 Inn => top R J) (top D J) from
      ⟨⟨D,rfl⟩,by rintro _ ⟨R,rfl⟩;exact m R⟩)
  refine ⟨D,A,l,nn,co,dec,m,t,?_⟩
  rw [t,top,co,co,norm_smul,norm_smul,A.orthonormal.1,A.orthonormal.1]
  simp [Complex.norm_real,Real.norm_eq_abs,sq_abs]

open Geom16 Purity16
def Norming (X : X10) (J : Probe) : Prop :=
  mass basis J = 1 ∧ VTest16.proj J (fun i j => DeletionFock16.coeff X
    (DeletionFock16.first i) (DeletionFock16.last j)) = Real.sqrt (DeletionFock16.vn X)

theorem exists_test (X : X10) : ∃ J : Probe, Norming X J := by
  obtain ⟨J,a,b,_⟩ := VTest16.test (fun i j => DeletionFock16.coeff X
    (DeletionFock16.first i) (DeletionFock16.last j))
  exact ⟨J,a,b⟩

theorem transfer (X : X10) (hx : grade 4 X) (J : Probe) (hj : Norming X J) :
    High15.Data (blocks X 0) (blocks X 1) (blocks X 2) (blocks X 3) (blocks X 4)
      (K X) (Lambda J) (M X) (r X J) (z X J) (y X) (eta X) ∧
    W X = (M X)^2+(r X J+z X J)^2+(y X)^2 := by
  obtain ⟨hJ,hv⟩ := hj
  rw [ZRows16.projection,ZRows16.physical] at hv
  change r X J + z X J = Real.sqrt (DeletionFock16.vn X) at hv
  obtain ⟨D,_,_,_,_,_,mx,ld,_⟩ := maximum J
  obtain ⟨R,lo,_,spec⟩ := Holes16.frame basis J hJ
  have lower := lo.trans (mx R)
  have upper : top D J ≤ 1 := by
    have h := (mass_inv D basis J).trans hJ
    unfold mass at h
    rw [Fin.sum_univ_four] at h
    unfold top
    linarith only [h,sq_nonneg ‖J (D 2)‖,sq_nonneg ‖J (D 3)‖]
  have b := BF16.estimate hx J D hJ (by linarith only [lower])
    (fun Z hz => (spec Z hz).trans (mul_le_mul_of_nonneg_right (mx R) (sq_nonneg _)))
  rw [← BE16.physical hx J] at b
  rw [ld]
  constructor
  · exact ⟨(sq_nonneg _).trans_eq (DeletionFock16.block_mass X 0),
      (sq_nonneg _).trans_eq (DeletionFock16.block_mass X 3),norm_nonneg _,Real.sqrt_nonneg _,
      lower,upper,b,VDrop16.mixed X J hJ D,del X J hJ⟩
  · rw [W,← TopMap16.top_norm,hv,Real.sq_sqrt (by unfold DeletionFock16.vn;positivity),
        YRows16.physical]
    rfl

theorem measured (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (J : Probe) (hj : Norming (load x) J) :
    0.5 ≤ Lambda J ∧ Lambda J ≤ 1 ∧
    2 - 32*Paper16.P₁ x + 36*Paper16.P₂ x ≤
      High15.bound (Paper16.mass x 0) (Paper16.mass x 1) (Paper16.mass x 2)
        (Paper16.mass x 3) (Paper16.mass x 4) (Paper16.K x) (Lambda J) := by
  obtain ⟨d,w⟩ := transfer _ (load_grade x) J hj
  rw [← Paper16.identity x unit]
  exact ⟨d.lo,d.hi,w.le.trans (High15.master d)⟩

theorem threshold (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (J : Probe) (hj : Norming (load x) J) (p : Paper16.P₁ x = 7/54)
    (big : 91 ≤ 972*Paper16.P₂ x) :
    11/9 ≤ High15.bound (Paper16.mass x 0) (Paper16.mass x 1) (Paper16.mass x 2)
        (Paper16.mass x 3) (Paper16.mass x 4) (Paper16.K x) (Lambda J) := by
  linarith only [p,big,(measured x unit J hj).2.2]

end KyFan16
