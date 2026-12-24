import FermionGeometry.Bridge16

/-! A common axis for the two projected terms. Everything is expressed in
the six outer coordinates, including the zero-target case. -/
noncomputable section
namespace BFProj
open Fock16 Holes16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

/-- The arithmetic mean 1/3 cannot replace the minimum. Even a single
determinant has a unit direction whose creation cost vanishes. -/
theorem zero_axis :
    ∃ (v : Ext) (u : Out), grade 4 v ∧ ‖v‖ = 1 ∧ ‖u‖ = 1 ∧ ‖lower u v‖^2 = 1 := by
  let s : Finset (Fin 6) := {0,1,2,3}
  let v : Ext := EuclideanSpace.single s 1
  let u : Out := EuclideanSpace.single 0 1
  have g : grade 4 v := by
    intro t ht
    have d : t ≠ s := fun e => ht (e ▸ (by decide : s.card = 4))
    simp [v, EuclideanSpace.single_apply,d]
  have hv : ‖v‖=1 := by simp [v]
  have hu : ‖u‖=1 := by simp [u]
  have e : create u v = 0 := by
    have q : create u v = put 0 v := by simp [u,create,EuclideanSpace.single_apply,ite_smul]
    rw [q]
    ext t : 1
    have d : t.erase 0 ≠ s := fun e => Finset.notMem_erase 0 t (e.symm ▸ (by decide : 0 ∈ s))
    simp [put_at,v,EuclideanSpace.single_apply,d]
  refine ⟨v,u,g,hv,hu,?_⟩
  simpa only [e,hv,hu,norm_zero,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),zero_add]
    using pyth u v

theorem adj_grade (M : TopMap16.Target) : grade 4 (LinearMap.adjoint TopMap16.L M) := by
  intro s ne
  have e : TopMap16.L (EuclideanSpace.single s 1) = 0 := by
    ext ⟨i,j⟩ : 1
    by_cases q : i < j
    · have h : ({i,j}ᶜ : Finset (Fin 6)) ≠ s := by
        intro a
        apply ne
        rw [← a,Finset.card_compl]
        simp [q.ne]
      apply norm_eq_zero.mp
      rw [TopMap16.coord_norm _ i j q]
      simp only [EuclideanSpace.single_apply,if_neg h,norm_zero]
    · simp [TopMap16.L_apply,q]
  have g := LinearMap.adjoint_inner_right TopMap16.L (EuclideanSpace.single s 1) M
  simpa [e,EuclideanSpace.inner_single_left] using g

theorem normal (M : TopMap16.Target) :
    ∃ v : Ext, ‖v‖=1 ∧ grade 4 v ∧
        ∀ Y, ‖⟪M,TopMap16.L Y⟫_ℂ‖ ≤ ‖M‖ * ‖⟪v,Y⟫_ℂ‖ := by
  let w := LinearMap.adjoint TopMap16.L M
  by_cases hw : w=0
  · obtain ⟨v,_,g,hv,_⟩ := zero_axis
    refine ⟨v,hv,g,fun Y => ?_⟩
    rw [←LinearMap.adjoint_inner_left,show LinearMap.adjoint TopMap16.L M=0 from hw,
      inner_zero_left,norm_zero]
    positivity
  have ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let v := (‖w‖:ℂ)⁻¹ • w
  have unit : ‖v‖=1 := by
    rw [show v=(‖w‖:ℂ)⁻¹ • w from rfl,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ ne]
  have g : grade 4 v := by
    intro t ht
    simp [v,w,adj_grade M t ht]
  have repr : LinearMap.adjoint TopMap16.L M = (‖w‖:ℂ) • v := by
    unfold v
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast ne),one_smul]
  refine ⟨v,unit,g,fun Y => ?_⟩
  rw [←LinearMap.adjoint_inner_left,repr,inner_smul_left,norm_mul,
    RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (TopMap16.adj_bound M) (norm_nonneg _)

theorem minimum (v : Ext) (hv : ‖v‖=1) (gv : grade 4 v) :
    ∃ (u : Out) (z : ℝ), ‖u‖=1 ∧ z=1-‖lower u v‖^2 ∧ 0 ≤ z ∧ z ≤ 1/3 ∧
      ∀ y : Out, ‖lower y v‖^2 ≤ (1-z)*‖y‖^2 := by
  let T : Out →ₗ[ℂ] Ext := C.flip v
  let B := EuclideanSpace.basisFun (Fin 6) ℂ
  have ht : Continuous (fun y => ‖T y‖^2) := T.continuous_of_finiteDimensional.norm.pow 2
  have hs : (Metric.sphere (0:Out) 1).Nonempty :=
    ⟨B 0, by simp [B]⟩
  obtain ⟨u,hu,low⟩ := (isCompact_sphere (0:Out) 1).exists_isMinOn hs ht.continuousOn
  have u1 : ‖u‖=1 := by simpa [Metric.mem_sphere] using hu
  let z := ‖T u‖^2
  have hz : z=1-‖lower u v‖^2 := by
    have eq := pyth u v
    rw [u1,hv,one_pow,mul_one] at eq
    exact eq_sub_iff_add_eq.mpr eq
  have test (y : Out) (hy : ‖y‖=1) : z ≤ ‖T y‖^2 :=
    low (by simpa [Metric.mem_sphere] using hy)
  have cap : z ≤ 1/3 := by
    have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => test (B i) (B.orthonormal.1 i)
    change ∑ _ : Fin 6, z ≤ ∑ i, ‖create (B i) v‖^2 at b
    rw [trace_basis v gv B,hv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b
    norm_num at b
    linarith
  refine ⟨u,z,u1,hz,sq_nonneg _,cap,fun y => ?_⟩
  have t : z*‖y‖^2 ≤ ‖T y‖^2 := by
    by_cases h : y = 0
    · simp [h]
    have n := norm_ne_zero_iff.mpr h
    have q := test ((‖y‖:ℂ)⁻¹ • y) (by
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ n])
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      mul_pow,inv_pow,← div_eq_inv_mul] at q
    exact (le_div_iff₀ (sq_pos_of_ne_zero n)).mp q
  have p := pyth y v
  rw [hv,one_pow,mul_one] at p
  change z * ‖y‖^2 ≤ ‖create y v‖^2 at t
  linarith only [t,p]

#print axioms zero_axis
#print axioms normal
#print axioms minimum
end BFProj
