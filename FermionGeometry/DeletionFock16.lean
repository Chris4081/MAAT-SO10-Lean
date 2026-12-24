import FermionGeometry.Fock16
import FermionGeometry.Deletion16
noncomputable section
namespace DeletionFock16
open Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3300000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

-- For |s|=5 the number of ordered inversions internal to s is ten.
-- Thus the sign below is the shuffle sign of (s,sᶜ) in degree five.
def phase (s : Finset ι) : ℂ := ∏ j ∈ s, sg j (Finset.univ : Finset ι)

theorem phase_sq (s : Finset ι) : phase s * phase s = 1 := by
  rw [phase,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => sg_sq j _)

theorem phase_norm (s : Finset ι) : ‖phase s‖ = 1 := by
  have p := congrArg (fun z => ‖z‖) (phase_sq s)
  simp only [norm_mul,norm_one] at p
  nlinarith only [p,norm_nonneg (phase s)]

theorem phase_step (s : Finset ι) (i : ι) (hi : i ∉ s) :
    phase (insert i s) * sg i s = phase s * sg i sᶜ := by
  have c : sg i s * sg i sᶜ = sg i (Finset.univ : Finset ι) :=
    Finset.prod_mul_prod_compl s _
  rw [phase, Finset.prod_insert hi,← c,phase]
  rw [show ∀ x y z : ℂ, x*y*z*x = z*y*(x*x) by intros;ring,sg_sq,mul_one]

def pair : H ι →ₗ[ℂ] H ι →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := fun y => ∑ s, phase s * x s * y sᶜ
    map_add' := by intros;simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c y
      simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring }
  map_add' x y := by
    ext z : 1
    simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    ext z : 1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,PiLp.smul_apply,RingHom.id_apply,
      LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

theorem pair_formula (x y : H ι) :
    pair x y = ∑ s, phase s * x s * y sᶜ := rfl

theorem pair_put (i : ι) (x y : H ι) : pair (put i x) y = pair x (put i y) := by
  let e : Finset ι ≃ Finset ι :=
    ⟨fun s => if i ∈ s then s.erase i else insert i s,
      fun s => if i ∈ s then s.erase i else insert i s,
      fun s => by by_cases h : i ∈ s <;> simp [h,Finset.insert_erase],
      fun s => by by_cases h : i ∈ s <;> simp [h,Finset.insert_erase]⟩
  rw [pair_formula,pair_formula]
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s
  · simp [e,h,put_at]
  · simp [e,h,put_at]
    rw [if_neg h,Finset.erase_insert h,← mul_assoc,phase_step _ i h,Finset.compl_insert]
    ring

theorem pair_create (u : V ι) (x y : H ι) :
    pair (create u x) y = pair x (create u y) := by
  simp only [create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    pair_put]

theorem pair_bound (x y : H ι) : ‖pair x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [pair_formula]
  apply le_of_sq_le_sq _ (by positivity)
  have p := norm_sum_le Finset.univ (fun s => phase s * x s * y sᶜ)
  simp only [norm_mul,phase_norm,one_mul] at p
  refine (pow_le_pow_left₀ (norm_nonneg _) p 2).trans ?_
  have q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖x s‖) (fun s => ‖y sᶜ‖)
  let e : Finset ι ≃ Finset ι := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  have c : (∑ s, ‖y sᶜ‖^2) = ∑ s, ‖y s‖^2 := Equiv.sum_comp e (fun s => ‖y s‖^2)
  rw [c] at q
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact q

def sq (X : H ι) : V ι →ₗ[ℂ] V ι where
  toFun u := WithLp.toLp 2 fun i => pair (C u X) (put i X)
  map_add' u v := by ext i : 1; simp
  map_smul' r u := by ext i : 1; simp

theorem sq_apply (X : H ι) (u : V ι) (i : ι) :
    sq X u i = pair (create u X) (put i X) := rfl

theorem sq_test (X : H ι) (u v : V ι) :
    ∑ i, v i * sq X u i = pair (create u X) (create v X) := by
  simp only [sq_apply,create,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    smul_eq_mul,Finset.mul_sum]

theorem sq_bound (X : H ι) (u v : V ι) (hu : ‖u‖=1) :
    ‖∑ i, v i * sq X u i‖ ≤ ‖v‖ * ‖create u X‖^2 := by
  let Z := lower u (create u X)
  have ex : pair (create u X) (create v X) = pair (create u X) (create v Z) := by
    have eq : X = Z+create u (lower u X) := by
      simpa only [hu,Complex.ofReal_one,one_pow,one_smul] using (ac u X).symm
    have n : create u (create u X)=0 := by
      have h : (2:ℂ) • create u (create u X) = 0 := by
        rw [two_smul,add_eq_zero_iff_eq_neg];exact skew u u X
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    conv_lhs => rhs;rw [eq]
    rw [map_add,map_add,skew v u,map_neg,← pair_create u,n,map_zero,
      LinearMap.zero_apply,neg_zero,add_zero]
  have z : ‖Z‖ ≤ ‖create u X‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have t := pyth u (create u X)
    rw [hu,one_pow,one_mul] at t
    linarith only [t,sq_nonneg ‖create u (create u X)‖]
  rw [sq_test,ex]
  apply (pair_bound _ _).trans
  rw [_root_.sq,←mul_assoc,mul_comm ‖v‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((bound v Z).trans
    (mul_le_mul_of_nonneg_left z (norm_nonneg _))) (norm_nonneg _)

theorem square_estimate (X : H ι) (u : V ι) (hu : ‖u‖=1) :
    ‖sq X u‖ ≤ ‖create u X‖^2 := by
  let v : V ι := WithLp.toLp 2 fun i => conj (sq X u i)
  have vn : ‖v‖ = ‖sq X u‖ := by
    have e : ‖v‖^2=‖sq X u‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      simp [v]
    exact le_antisymm (le_of_sq_le_sq e.le (norm_nonneg _))
      (le_of_sq_le_sq e.ge (norm_nonneg _))
  have vv : ∑ i, v i * sq X u i = ⟪sq X u,sq X u⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp [v,RCLike.inner_apply,mul_comm]
  have p := sq_bound X u v hu
  rw [vn,vv,inner_self_eq_norm_sq_to_K,norm_pow] at p
  change ‖(‖sq X u‖ : ℂ)‖^2 ≤ _ at p
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at p
  rcases (norm_nonneg (sq X u)).eq_or_lt with hz | hp
  · rw [← hz]; exact sq_nonneg _
  · rw [_root_.sq] at p
    exact le_of_mul_le_mul_left p hp

theorem deletion (X : H ι) {e : Fin 4 → V ι} (orth : Orthonormal ℂ e) :
    (∑ i, ‖sq X (e i)‖^2) ≤ (∑ i, ‖create (e i) X‖^2)^2/4 := by
  letI := InnerProductSpace.rclikeToReal ℂ (V ι)
  letI := InnerProductSpace.rclikeToReal ℂ (H ι)
  have r : Orthonormal ℝ e := by
    refine ⟨orth.norm_eq_one,fun i j ne => ?_⟩
    change RCLike.re ⟪e i,e j⟫_ℂ = (0:ℝ)
    rw [orth.inner_eq_zero ne,map_zero]
  haveI : FiniteDimensional ℝ (V ι) := Module.Finite.trans ℂ (V ι)
  exact Deletion16.trace_bound ((C.flip X).restrictScalars ℝ) ((sq X).restrictScalars ℝ)
    (square_estimate X) r

end DeletionFock16
