import FermionGeometry.Grade16
import FermionGeometry.DeletionFock16
/-! Particle and hole kernels in the same complex Fock coordinates.
    Conjugate Hodge complementation uses the inherited sign convention,
    up to one constant sign on each homogeneous sector. -/
noncomputable section
namespace ParticleHole
open Fock16 DeletionFock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def dual (x : H ι) : H ι := WithLp.toLp 2 fun s => phase s * conj (x sᶜ)

theorem dual_at (x : H ι) (s : Finset ι) : dual x s = phase s * conj (x sᶜ) := rfl

theorem dual_grade {n m : ℕ} (x : H ι) (hx : grade n x) (dim : Fintype.card ι = n+m) :
    grade m (dual x) := by
  intro s ne
  have b := Finset.card_le_univ s
  rw [dual_at, hx sᶜ (by rw [Finset.card_compl]; omega)]
  simp

theorem dual_inner (x y : H ι) : ⟪dual x,dual y⟫_ℂ = ⟪y,x⟫_ℂ := by
  let e : Finset ι ≃ Finset ι := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : conj (phase s) = phase s := by simp [phase,sg_conj]
  simp only [e, Equiv.coe_fn_mk,dual_at,RCLike.inner_apply, map_mul, h,starRingEnd_self_apply]
  rw [show phase s * conj (y sᶜ) * (phase s * x sᶜ) =
      x sᶜ * conj (y sᶜ) * (phase s * phase s) by ring, phase_sq,mul_one]

theorem dual_unit (x : H ι) (hu : ‖x‖^2 = 1) : ‖dual x‖^2 = 1 := by
  have eq := dual_inner x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at eq
  have e : ‖dual x‖ ^ 2 = ‖x‖ ^ 2 := by
    change (↑‖dual x‖ : ℂ)^2 = (↑‖x‖ : ℂ)^2 at eq
    exact_mod_cast eq
  exact e.trans hu

theorem dual_take (x : H ι) (i : ι) : take i (dual x) = dual (put i x) := by
  ext s : 1
  rw [take_at,dual_at,dual_at,put_at]
  by_cases hi : i ∈ s
  · simp [hi]
  rw [if_neg hi, if_pos (Finset.mem_compl.mpr hi),map_mul, sg_conj, Finset.compl_insert,
    ← mul_assoc, mul_comm (sg i s),phase_step _ i hi, mul_assoc]

def one (x : H ι) (i k : ι) : ℂ := ⟪take i x, take k x⟫_ℂ
def two (x : H ι) (i j k l : ι) : ℂ :=
  ⟪take j (take i x), take l (take k x)⟫_ℂ

theorem one_dual (x : H ι) (i k : ι) :
    one (dual x) i k = ⟪put k x,put i x⟫_ℂ := by
  rw [one,dual_take,dual_take,dual_inner]

theorem take_adj (i : ι) (x y : H ι) :
    ⟪take i x,y⟫_ℂ = ⟪x,put i y⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ),←adj,inner_conj_symm]

theorem one_car (x : H ι) (hu : ‖x‖^2 = 1) (i k : ι) :
    one (dual x) i k = (if i = k then 1 else 0) - one x i k := by
  rw [one_dual,adj,car',inner_sub_right,←take_adj,one]
  congr 1
  split_ifs with h h h
  · have eq := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
    change ⟪x,x⟫_ℂ = (↑‖x‖ : ℂ)^2 at eq
    rw [eq,← Complex.ofReal_pow,hu,Complex.ofReal_one]
  · exact False.elim (by grind)
  · exact False.elim (by grind)
  · exact inner_zero_right _

theorem two_left (x : H ι) (i j k l : ι) : two x j i k l = - two x i j k l := by
  rw [two,two,take_take i j,inner_neg_left]

theorem two_right (x : H ι) (i j k l : ι) : two x i j l k = - two x i j k l := by
  rw [two,two,take_take k l,inner_neg_right]

theorem two_car (x : H ι) (i j k l : ι) :
    two (dual x) i j k l - two x i j k l =
      (if j=l then one (dual x) i k else 0) -
      (if j=k then one (dual x) i l else 0) +
      (if i=l then one x j k else 0) -
      (if i=k then one x j l else 0) := by
  have ir (p : Prop) [Decidable p] (u v : H ι) :
      ⟪u,if p then v else 0⟫_ℂ = if p then ⟪u,v⟫_ℂ else 0 := by split <;> simp
  have il (p : Prop) [Decidable p] (u v : H ι) :
      ⟪if p then u else 0,v⟫_ℂ = if p then ⟪u,v⟫_ℂ else 0 := by split <;> simp
  unfold two
  rw [dual_take,dual_take,dual_take,dual_take,dual_inner,adj l,car',inner_sub_right,
    ←take_adj j,car' j k,inner_sub_left,il,←adj l x (put i x),car' l i,
    inner_sub_right,ir (l=i),
    adj k (take j x) x,adj k (take j x) (put i (take l x)),car' k i,
    inner_sub_right, ←take_adj i (take j x) (take k (take l x)),
    take_take i j,take_take k l,inner_neg_left,inner_neg_right,neg_neg]
  rw [one_dual, one_dual]
  simp only [one,ir,
    eq_comm (a:=l),eq_comm (a:=k) (b:=i)]
  ring


theorem count {n : ℕ} (x : H ι) (hx : grade n x) :
    ∑ i, put i (take i x) = (n:ℂ) • x := by
  ext s : 1
  rw [eval_sum,PiLp.smul_apply,smul_eq_mul]
  simp only [put_take_at,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  by_cases h : s.card = n
  · rw [h]
  · rw [hx s h,mul_zero,mul_zero]

theorem contract_two {n : ℕ} (x : H ι) (hx : grade n x) (i k : ι) :
    ∑ j, two x i j k j = ((n:ℂ)-1) * one x i k := by
  have h : ∑ j, put j (take j (take k x)) = ((n:ℂ)-1) • take k x := by
    have e (j : ι) : put j (take j (take k x)) =
        take k (put j (take j x)) - (if k = j then take j x else 0) := by
      rw [car', take_take k j,map_neg]
      abel
    simp_rw [e]
    rw [Finset.sum_sub_distrib,← map_sum,count x hx,map_smul,sub_smul,one_smul]
    simp
  simp only [two,take_adj _ (take i x)]
  rw [← inner_sum,h,inner_smul_right,one]

theorem trace {n : ℕ} (x : H ι) (hx : grade n x) (hu : ‖x‖^2 = 1) :
    ∑ i, (one x i i).re = n := by
  have e (i : ι) : (one x i i).re = ‖take i x‖^2 := by
    rw [one,inner_self_eq_norm_sq_to_K]
    change ((↑‖take i x‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simp_rw [e]
  rw [trace_take _ hx,hu,mul_one]

#print axioms dual_grade
#print axioms dual_take
#print axioms two_car
#print axioms contract_two

end ParticleHole
