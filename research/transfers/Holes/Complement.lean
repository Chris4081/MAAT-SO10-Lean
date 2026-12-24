import Holes.Small
/-! Pairing an eight-form with an oriented complement.
    The transposed product estimate avoids choosing natural orbitals. -/
noncomputable section
namespace ParticleHole
open Fock16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem dual_take' (x : H ι) (i : ι) : dual (take i x) = put i (dual x) := by
  ext s : 1
  rw [put_at,dual_at,take_at]
  by_cases hi : i ∈ s
  · have step := phase_step (s.erase i) i (Finset.notMem_erase i s)
    rw [Finset.insert_erase hi,sg_erase] at step
    have hc : (s.erase i)ᶜ = insert i sᶜ := by
      ext k
      simp only [Finset.mem_compl,Finset.mem_erase,Finset.mem_insert]
      tauto
    rw [hc,sg_self] at step
    have e : phase s * sg i sᶜ = sg i s * phase (s.erase i) := by
      linear_combination (sg i s * sg i sᶜ)*step -
        (phase s*sg i sᶜ)*(sg_sq i s) + (phase (s.erase i)*sg i s)*(sg_sq i sᶜ)
    rw [if_pos hi,if_neg (by simpa using hi),dual_at,map_mul,sg_conj,
      ← mul_assoc,e,mul_assoc,hc]
  · simp [hi]

theorem invol (x : H ι) : dual (dual x) = phase (Finset.univ : Finset ι) • x := by
  ext s : 1
  have p : phase s * phase sᶜ = phase Finset.univ := Finset.prod_mul_prod_compl s _
  have h : conj (phase sᶜ) = phase sᶜ := by simp [phase,sg_conj]
  rw [dual_at,dual_at,map_mul,h,starRingEnd_self_apply,compl_compl,← mul_assoc,p]
  rfl

theorem symmetry (hp : phase (Finset.univ : Finset ι) = 1) (u v : H ι) :
    ⟪u,dual v⟫_ℂ = ⟪v,dual u⟫_ℂ := by
  rw [← dual_inner (dual u) v,invol,hp,one_smul]

theorem norm_cpl (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = conj z * z := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]

omit [LinearOrder ι] in
theorem norm_coord (z : H ι) :
    ((‖z‖^2:ℝ):ℂ) = ∑ s, conj (z s) * z s := by
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
  simp only [norm_cpl]

def cross (x y : H ι) (s : Finset ι) : H ι :=
  ∑ i, conj (take i x s) • take i y

theorem cross_formula (x y : H ι) :
    ((∑ s, ‖cross x y s‖^2 : ℝ):ℂ) =
    ∑ i, ∑ j, conj (one x i j) * one y i j := by
  have e (s : Finset ι) : ((‖cross x y s‖^2:ℝ):ℂ) =
      ⟪cross x y s,cross x y s⟫_ℂ := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  have c (i j : ι) : conj (one x i j) * one y i j =
      ∑ s, take i x s * (conj (take j x s) * ⟪take i y,take j y⟫_ℂ) := by
    rw [one,one,PiLp.inner_apply,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [RCLike.inner_apply,map_mul,starRingEnd_self_apply]
    ring
  simp only [Complex.ofReal_sum,e,c]
  unfold cross
  simp only [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem cross_delta {n : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1) :
    ∑ s, ‖cross x (dual x) s‖^2 = delta n x := by
  have e := cross_formula x (dual x)
  apply_fun Complex.re at e
  rw [Complex.ofReal_re, Complex.re_sum] at e
  rw [e,delta,← pairOne_self,←pairOne_expand x x hu hx hu,pairOne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]

theorem cross_squared (x y : H ι) :
    ∑ i, ∑ j, ⟪take i x,take j y⟫_ℂ * ⟪take j x,take i y⟫_ℂ =
    ∑ s, ∑ t, cross x y s t * cross x y t s := by
  have e (s t : Finset ι) : cross x y s t =
      ∑ i, conj (take i x s) * take i y t := by
    rw [cross,eval_sum]
    simp
  simp only [e,PiLp.inner_apply,RCLike.inner_apply,Finset.sum_mul,Finset.mul_sum]
  have swap (f : ι → ι → Finset ι → Finset ι → ℂ) :
      ∑ i, ∑ j, ∑ s, ∑ t, f i j s t = ∑ s, ∑ t, ∑ i, ∑ j, f i j s t := by
    have p := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun a : ι × ι => fun b : Finset ι × Finset ι => f a.1 a.2 b.1 b.2)
    simpa only [Fintype.sum_prod_type] using p
  rw [swap]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem cross_bound (x y : H ι) :
    ‖∑ i, ∑ j, ⟪take i x,take j y⟫_ℂ * ⟪take j x,take i y⟫_ℂ‖ ≤ ∑ s, ‖cross x y s‖^2 := by
  rw [cross_squared]
  let a (s t : Finset ι) := ‖cross x y s t‖
  calc
    _ ≤ ∑ s, ∑ t, (a s t ^2 + a t s ^2) / 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))
      rw [norm_mul]
      change a s t * a t s ≤ _
      nlinarith only [sq_nonneg (a s t - a t s)]
    _ = _ := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib,EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm (f:=fun s t => a t s^2)]
      unfold a
      ring

end ParticleHole
