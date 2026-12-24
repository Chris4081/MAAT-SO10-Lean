import FermionGeometry.DeleteBlocks16

/-! Simultaneous trace preservation for an arbitrary number of axes.
Minimize the sum of squares on a compact fiber of frames with both
traces fixed. Any unequal pair could be improved by a planar rotation. -/
noncomputable section
namespace AxisBalance
open Deletion16
open scoped Real InnerProductSpace
set_option maxHeartbeats 4200000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

def spin (e : Fin n → E) (i j : Fin n) (r : ℝ) (k : Fin n) : E :=
  if k=i then rot (e i) (e j) r else
  if k=j then rot (e j) (-e i) r else e k

theorem spin_orth (e : Fin n → E) (o : Orthonormal ℝ e) (i j : Fin n) (h : i ≠ j) (r : ℝ) :
    Orthonormal ℝ (spin e i j r) := by
  apply orthonormal_iff_ite.mpr
  intro k l
  have eq := orthonormal_iff_ite.mp o
  simp only [spin,rot]
  split_ifs <;> subst_vars <;>
    simp_all only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      inner_neg_left,inner_neg_right,if_true,if_false] <;>
    (try split_ifs) <;> subst_vars <;> first | contradiction | nlinarith only [Real.cos_sq_add_sin_sq r]

theorem spin_sum (e : Fin n → E) (i j : Fin n) (h : i ≠ j) (r : ℝ) (A : E → ℝ) :
    ∑ k, A (spin e i j r k) =
    ∑ k, A (e k) + (A (rot (e i) (e j) r)-A (e i)) +
      (A (rot (e j) (-e i) r)-A (e j)) := by
  have f (k : Fin n) : A (spin e i j r k) =
      A (e k) + (if i=k then A (rot (e i) (e j) r)-A (e i) else 0) +
      (if j=k then A (rot (e j) (-e i) r)-A (e j) else 0) := by
    by_cases ki : k=i
    · subst k; simp [spin,h.symm]
    by_cases kj : k=j
    · subst k; simp [spin,h,h.symm]
    simp [spin,ki,kj,Ne.symm ki,Ne.symm kj]
  simp [f,Finset.sum_add_distrib]

theorem trace_equal [FiniteDimensional ℝ E] (A R : E → ℝ)
    (ca : Continuous A) (cr : Continuous R) (ta : HasRotationTrace A)
    (tr : HasRotationTrace R) (e : Fin n → E) (o : Orthonormal ℝ e) :
    ∃ b : Fin n → E, Orthonormal ℝ b ∧
      (∑ i, A (b i)) = ∑ i, A (e i) ∧ (∑ i, R (b i)) = ∑ i, R (e i) ∧
      ∀ i j, A (b i) = A (b j) := by
  let S := {b : Fin n → E | Orthonormal ℝ b ∧
      (∑ i, A (b i)) = ∑ i, A (e i) ∧ (∑ i, R (b i)) = ∑ i, R (e i)}
  have co : IsClosed {b : Fin n → E | Orthonormal ℝ b} := by
    simp_rw [orthonormal_iff_ite]
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro j
    exact isClosed_eq (by fun_prop) continuous_const
  have cs : IsClosed S :=
    co.inter ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))
  have cp : IsCompact S := by
    refine (isCompact_closedBall (0:Fin n → E) 1).of_isClosed_subset cs ?_
    intro b hb
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hb.1.norm_eq_one i).le
  obtain ⟨b,hb,minimal⟩ := cp.exists_isMinOn ⟨e,o,rfl,rfl⟩
    (f:=fun f => ∑ i, A (f i)^2) (by exact Continuous.continuousOn (by fun_prop))
  refine ⟨b,hb.1,hb.2.1,hb.2.2,?_⟩
  intro i j
  by_cases ij : i=j
  · rw [ij]
  let f (r : ℝ) := A (rot (b i) (b j) r)
  have cf : Continuous f := by unfold f rot;fun_prop
  have avg : (f 0+f (π/2))/2 ∈ Set.uIcc (f 0) (f (π/2)) := by
    rw [Set.mem_uIcc]
    rcases le_total (f 0) (f (π/2)) with l | l
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨r,_,eq⟩ := intermediate_value_uIcc cf.continuousOn avg
  have eq₁ : A (rot (b i) (b j) r) = (A (b i)+A (b j))/2 := by
    simpa [f,rot] using eq
  have eq₂ : A (rot (b j) (-b i) r) = (A (b i)+A (b j))/2 := by
    linarith only [ta (b i) (b j) r,eq₁]
  have mem : spin b i j r ∈ S := by
    refine ⟨spin_orth b hb.1 i j ij r,?_,?_⟩
    · rw [spin_sum _ _ _ ij,hb.2.1]
      linarith only [ta (b i) (b j) r]
    · rw [spin_sum _ _ _ ij,hb.2.2]
      linarith only [tr (b i) (b j) r]
  have c := minimal mem
  change (∑ k, A (b k)^2) ≤ ∑ k, A (spin b i j r k)^2 at c
  rw [spin_sum b i j ij r (fun x => A x ^ 2),eq₁,eq₂] at c
  nlinarith only [c,sq_nonneg (A (b i)-A (b j))]

theorem trace_all [FiniteDimensional ℝ E]
    {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (U : E →ₗ[ℝ] F) (V : E →ₗ[ℝ] G)
    (bound : ∀ u, ‖u‖=1 → ‖V u‖ ≤ ‖U u‖^2)
    {e : Fin n → E} (orth : Orthonormal ℝ e) :
    n * (∑ i, ‖V (e i)‖^2) ≤ (∑ i, ‖U (e i)‖^2)^2 := by
  obtain ⟨b,hb,a,r,h⟩ := trace_equal _ _
    (U.continuous_of_finiteDimensional.norm.pow 2)
    (V.continuous_of_finiteDimensional.norm.pow 2)
    (norm_trace U) (norm_trace V) _ orth
  rw [← r,← a]
  by_cases hn : n=0
  · subst n
    simp
  let j : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  have t := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (bound _ (hb.norm_eq_one i)) 2
  simp_rw [fun i => h i j] at t ⊢
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t ⊢
  exact (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans (by ring_nf;exact le_rfl)

open Fock16 DeletionFock16
theorem deletion_all (x : H (Fin 10)) (e : Fin n ↪ Fin 10) :
    n * (∑ i, ‖sq x (axis (e i))‖^2) ≤ (∑ i, ‖create (axis (e i)) x‖^2)^2 := by
  letI := InnerProductSpace.rclikeToReal ℂ (V (Fin 10))
  letI := InnerProductSpace.rclikeToReal ℂ (H (Fin 10))
  have o : Orthonormal ℂ (fun i => axis (e i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [axis,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply]
  have r : Orthonormal ℝ (fun i => axis (e i)) := by
    refine ⟨o.norm_eq_one,fun i j ne => ?_⟩
    change RCLike.re ⟪axis (e i),axis (e j)⟫_ℂ = (0:ℝ)
    rw [o.inner_eq_zero ne,map_zero]
  haveI : FiniteDimensional ℝ (V (Fin 10)) := Module.Finite.trans ℂ (V (Fin 10))
  exact trace_all ((C.flip x).restrictScalars ℝ) ((sq x).restrictScalars ℝ)
    (square_estimate x) r

end AxisBalance
#print axioms AxisBalance.deletion_all
