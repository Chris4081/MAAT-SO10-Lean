import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
-- Complex Fock space in subset coordinates. Sign and CAR proof adapted from MAATSO10/CAR.
noncomputable section
namespace Fock16
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
abbrev H (ι : Type) [Fintype ι] := EuclideanSpace ℂ (Finset ι)
abbrev V (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι
variable {ι : Type} [LinearOrder ι]
def sg (i : ι) (s : (Finset ι)) : ℂ := ∏ j ∈ s, if j < i then (-1:ℂ) else 1

theorem sg_sq (i : ι) (s : (Finset ι)) : sg i s * sg i s = 1 := by
  rw [sg,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split <;> norm_num

theorem sg_insert (i j : ι) (s : (Finset ι)) (h : j ∉ s) :
    sg i (insert j s) = (if j < i then -1 else 1) * sg i s :=
  Finset.prod_insert h

@[simp]
theorem sg_self (i : ι) (s : (Finset ι)) : sg i (insert i s) = sg i s := by
  by_cases h : i ∈ s
  · rw [Finset.insert_eq_of_mem h]
  · simp [sg_insert i i s h]

@[simp]
theorem sg_erase (i : ι) (s : (Finset ι)) : sg i (s.erase i) = sg i s := by
  by_cases h : i ∈ s
  · rw [← sg_self,Finset.insert_erase h]
  · rw [Finset.erase_eq_of_notMem h]

variable [Fintype ι]
def put (i : ι) : H ι →ₗ[ℂ] H ι where
  toFun x := WithLp.toLp 2 fun s => if i ∈ s then sg i s * x (s.erase i) else 0
  map_add' x y := by ext s : 1; simp [mul_add]; split <;> simp
  map_smul' c x := by ext s : 1; simp; split <;> ring

def take (i : ι) : H ι →ₗ[ℂ] H ι where
  toFun x := WithLp.toLp 2 fun s => if i ∈ s then 0 else sg i s * x (insert i s)
  map_add' x y := by ext s : 1; simp [mul_add]; split <;> simp
  map_smul' c x := by ext s : 1; simp; split <;> ring

theorem put_at (i : ι) (x : H ι) (s : (Finset ι)) :
    put i x s = if i ∈ s then sg i s * x (s.erase i) else 0 := rfl
theorem take_at (i : ι) (x : H ι) (s : (Finset ι)) :
    take i x s = if i ∈ s then 0 else sg i s * x (insert i s) := rfl

theorem put_take_at (i : ι) (x : H ι) (s : (Finset ι)) :
    put i (take i x) s = if i ∈ s then x s else 0 := by
  by_cases h : i ∈ s <;> simp [h,put_at,take_at,← mul_assoc,sg_sq]
  rw [Finset.insert_erase h]

theorem take_put_at (i : ι) (x : H ι) (s : (Finset ι)) :
    take i (put i x) s = if i ∈ s then 0 else x s := by
  by_cases h : i ∈ s <;> simp [h,put_at,take_at,← mul_assoc,sg_sq]

  rw [Finset.erase_insert h]

theorem take_take (i j : ι) (x : H ι) : take i (take j x) = -take j (take i x) := by
  ext s : 1
  by_cases hi : i ∈ s
  · simp [take_at,hi]
  by_cases hj : j ∈ s
  · simp [take_at,hj]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [take_at,hi,hj,h.ne,h.ne',sg_insert _ _ _ hi,sg_insert _ _ _ hj,
      h,not_lt.mpr h.le]; rw [Finset.insert_comm j i]; ring
  · simp [take_at,hi]
  · simp [take_at,hi,hj,h.ne,h.ne',sg_insert _ _ _ hi,sg_insert _ _ _ hj,
      h,not_lt.mpr h.le]; rw [Finset.insert_comm j i]; ring

theorem car (i j : ι) (x : H ι) :
    put i (take j x) = (if i = j then x else 0) - take j (put i x) := by
  ext s : 1
  by_cases h : i = j
  · subst j
    rw [put_take_at,PiLp.sub_apply,take_put_at,if_pos rfl]; split <;> simp
  rw [if_neg h,zero_sub]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [put_at,take_at,hi,hj,Ne.symm h]
    have hsj := sg_insert j i (s.erase i) (Finset.notMem_erase i s)
    rw [Finset.insert_erase hi] at hsj
    simp only [PiLp.neg_apply,put_at,take_at,Finset.mem_erase,
      h,Finset.mem_insert,hi,hj,sg_insert i j s hj,
      or_true,if_true,and_false,if_false]
    rw [hsj,Finset.erase_insert_of_ne (Ne.symm h)]
    rcases lt_or_gt_of_ne h with l|l <;> simp [l,not_lt.mpr l.le] <;> ring
  · simp [put_at,take_at,h,hi]

theorem car' (i j : ι) (x : H ι) :
    take i (put j x) = (if i = j then x else 0) - put j (take i x) := by
  rw [car]; simp only [eq_comm (a := j) (b := i),sub_sub_cancel]


omit [Fintype ι] in
theorem sg_conj (i : ι) (s : Finset ι) : conj (sg i s) = sg i s := by
  simp [sg,apply_ite (conj : ℂ → ℂ)]

theorem adj (i : ι) (x y : H ι) : ⟪put i x,y⟫_ℂ = ⟪x,take i y⟫_ℂ := by
  let e : Finset ι ≃ Finset ι :=
    ⟨fun s => if i ∈ s then s.erase i else insert i s,
      fun s => if i ∈ s then s.erase i else insert i s,
      fun s => by by_cases h : i ∈ s <;> simp [h,Finset.insert_erase],
      fun s => by by_cases h : i ∈ s <;> simp [h,Finset.insert_erase]⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s
  · simp [e,h,take_at,put_at]
  · simp [e,h,take_at,put_at,RCLike.inner_apply,sg_conj]
    rw [if_neg h,Finset.erase_insert h]
    ring

def create (u : V ι) : H ι →ₗ[ℂ] H ι := ∑ i, u i • put i
def lower (u : V ι) : H ι →ₗ[ℂ] H ι := ∑ i, (conj (u i)) • take i

theorem ca (u : V ι) (x y : H ι) :
    ⟪create u x,y⟫_ℂ = ⟪x,lower u y⟫_ℂ := by
  simp only [create,lower,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,adj]

theorem ac (u : V ι) (x : H ι) :
    lower u (create u x) + create u (lower u x) = (‖u‖^2:ℂ) • x := by
  simp only [create,lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have aa : (‖u‖^2:ℂ) = ∑ i, conj (u i)*u i := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u
    change ⟪u,u⟫_ℂ = (‖u‖^2:ℂ) at hh
    rw [← hh, PiLp.inner_apply]
    simp [RCLike.inner_apply,mul_comm]
  rw [aa,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · rw [car',if_pos rfl,smul_sub,mul_comm (u i)]
    abel
  · intro j _ hj
    rw [car',if_neg (Ne.symm hj),zero_sub,smul_neg,mul_comm (u j),neg_add_cancel]
  · simp

theorem pyth (u : V ι) (x : H ι) :
    ‖create u x‖^2 + ‖lower u x‖^2 = ‖u‖^2 * ‖x‖^2 := by
  have p := congrArg (fun y => ⟪x,y⟫_ℂ) (ac u x)
  dsimp only at p
  rw [inner_add_right,← ca,← inner_conj_symm (𝕜:=ℂ) x (create u (lower u x)),
    ca u (lower u x) x,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at p
  simp only [map_pow, RCLike.conj_ofReal] at p
  change (↑‖create u x‖ : ℂ)^2 + (↑‖lower u x‖ : ℂ)^2 = (↑‖u‖ : ℂ)^2 * (↑‖x‖ : ℂ)^2 at p
  exact_mod_cast p

def C : V ι →ₗ[ℂ] H ι →ₗ[ℂ] H ι where
  toFun := create
  map_add' u v := by simp [create,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp [create,Finset.smul_sum,smul_smul]

theorem skew_lower (u v : V ι) (x : H ι) :
    lower u (lower v x) = - lower v (lower u x) := by
  simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Finset.smul_sum,smul_smul,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [take_take,smul_neg,mul_comm]

theorem skew (u v : V ι) (x : H ι) :
    create u (create v x) = - create v (create u x) := by
  apply ext_inner_right ℂ
  intro y
  rw [inner_neg_left,ca,ca,ca,ca,skew_lower,inner_neg_right]

theorem projection (u : V ι) (hu : ‖u‖=1) (x : H ι) :
    C u (LinearMap.adjoint (C u) (C u x))=C u x := by
  have adjc : LinearMap.adjoint (C u) = lower u := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    rw [LinearMap.adjoint_inner_right]
    exact ca _ _ _
  rw [adjc]
  change create u (lower u (create u x)) = _
  have n : create u (create u x)=0 := by
    have e := skew u u x
    have h : (2:ℂ) • create u (create u x) = 0 := by
      rw [two_smul,add_eq_zero_iff_eq_neg];exact e
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have p := ac u (create u x)
  rw [n,map_zero,zero_add,hu] at p
  simpa only [Complex.ofReal_one,one_pow,one_smul] using p

theorem bound (u : V ι) (x : H ι) :
    ‖create u x‖ ≤ ‖u‖*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [pyth u x,sq_nonneg ‖lower u x‖]

end Fock16
