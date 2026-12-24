import FermionGeometry.OrbitSum16
import FermionGeometry.Grade16
import FermionGeometry.DeleteMass16
noncomputable section
namespace Purity16
set_option linter.unusedSimpArgs false
open Finset Equiv Function Fock16 DeletionFock16
set_option maxHeartbeats 6500000
abbrev Space := H Orb
def mono (s : Finset Orb) (z : ℂ) : Space := EuclideanSpace.single s z
def vac := mono ∅ 1
def word (x : Four) : Space := put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
def orient (x : Four) : ℂ := word x (supp x)
def tensor (X : Space) (x : Four) : ℂ := orient x * X (supp x) / (Real.sqrt 24 : ℂ)

theorem pc (i j : Orb) (X : Space) : put i (put j X) = -put j (put i X) := by
  simpa only [create_axis] using Fock16.skew (axis i) (axis j) X

theorem word_swap (x : Four) (i j : I) (ne : i ≠ j) :
    word (x ∘ Equiv.swap i j) = -word x := by
  fin_cases i <;> fin_cases j
  · exact False.elim (ne rfl)
  · change put (x 1) (put (x 0) (put (x 2) (put (x 3) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 1) (x 0)]
  · change put (x 2) (put (x 1) (put (x 0) (put (x 3) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 2) (x 1)]; try simp only [map_neg,neg_neg]
    rw [pc (x 2) (x 0)]; try simp only [map_neg,neg_neg]
    rw [pc (x 1) (x 0)]; try simp only [map_neg,neg_neg]
  · change put (x 3) (put (x 1) (put (x 2) (put (x 0) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 3) (x 1)]; try simp only [map_neg,neg_neg]
    rw [pc (x 3) (x 2)]; try simp only [map_neg,neg_neg]
    rw [pc (x 3) (x 0)]; try simp only [map_neg,neg_neg]
    rw [pc (x 2) (x 0)]; try simp only [map_neg,neg_neg]
    rw [pc (x 1) (x 0)]; try simp only [map_neg,neg_neg]
  · change put (x 1) (put (x 0) (put (x 2) (put (x 3) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 1) (x 0)]
  · exact False.elim (ne rfl)
  · change put (x 0) (put (x 2) (put (x 1) (put (x 3) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 2) (x 1)]
    simp only [map_neg]
  · change put (x 0) (put (x 3) (put (x 2) (put (x 1) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 3) (x 2)]; try simp only [map_neg,neg_neg]
    rw [pc (x 3) (x 1)]; try simp only [map_neg,neg_neg]
    rw [pc (x 2) (x 1)]; try simp only [map_neg,neg_neg]
  · change put (x 2) (put (x 1) (put (x 0) (put (x 3) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 2) (x 1)]; try simp only [map_neg,neg_neg]
    rw [pc (x 2) (x 0)]; try simp only [map_neg,neg_neg]
    rw [pc (x 1) (x 0)]; try simp only [map_neg,neg_neg]
  · change put (x 0) (put (x 2) (put (x 1) (put (x 3) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 2) (x 1)]
    simp only [map_neg]
  · exact False.elim (ne rfl)
  · change put (x 0) (put (x 1) (put (x 3) (put (x 2) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 3) (x 2)]
    simp only [map_neg]
  · change put (x 3) (put (x 1) (put (x 2) (put (x 0) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 3) (x 1)]; try simp only [map_neg,neg_neg]
    rw [pc (x 3) (x 2)]; try simp only [map_neg,neg_neg]
    rw [pc (x 3) (x 0)]; try simp only [map_neg,neg_neg]
    rw [pc (x 2) (x 0)]; try simp only [map_neg,neg_neg]
    rw [pc (x 1) (x 0)]; try simp only [map_neg,neg_neg]
  · change put (x 0) (put (x 3) (put (x 2) (put (x 1) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 3) (x 2)]; try simp only [map_neg,neg_neg]
    rw [pc (x 3) (x 1)]; try simp only [map_neg,neg_neg]
    rw [pc (x 2) (x 1)]; try simp only [map_neg,neg_neg]
  · change put (x 0) (put (x 1) (put (x 3) (put (x 2) vac))) = -put (x 0) (put (x 1) (put (x 2) (put (x 3) vac)))
    rw [pc (x 3) (x 2)]
    simp only [map_neg]
  · exact False.elim (ne rfl)

theorem word_alt (x : Four) (σ : Perm I) : word (x ∘ σ) = eps σ • word x := by
  induction σ using Perm.swap_induction_on' with
  | one => simp [eps]
  | mul_swap p i j ne ih =>
    rw [Perm.coe_mul,← Function.comp_assoc,word_swap _ _ _ ne,ih,eps_mul]
    have h : eps (Equiv.swap i j) = -1 := by simp [eps,Perm.sign_swap ne]
    rw [h];simp

theorem tensor_alt (X : Space) : Alternating (tensor X) := by
  intro x σ
  unfold tensor orient
  rw [word_alt,PiLp.smul_apply,supp_perm,smul_eq_mul]
  ring

theorem mono_at (s : Finset Orb) (z : ℂ) (t : Finset Orb) :
    mono s z t = if t=s then z else 0 := EuclideanSpace.single_apply _ _ _

theorem mono_put {i : Orb} {s : Finset Orb} (h : i ∉ s) (z : ℂ) :
    put i (mono s z) = mono (insert i s) (sg i s * z) := by
  ext t : 1
  rw [put_at,mono_at,mono_at]
  by_cases e : t = insert i s
  · subst t
    rw [if_pos rfl,if_pos (mem_insert_self _ _),erase_insert h,if_pos rfl,sg_self]
  · rw [if_neg e]
    split
    · rename_i ht
      have ne : t.erase i ≠ s := fun hn => e (by rw [← hn,insert_erase ht])
      rw [if_neg ne,mul_zero]
    · rfl

theorem word_formula (x : Four) (hx : Injective x) :
    word x = mono (supp x) (orient x) ∧ orient x * orient x = 1 := by
  have hw : supp x = {x 0,x 1,x 2,x 3} := by
    rw [supp,show (univ : Finset I) = {0,1,2,3} by decide]; simp only [image_insert,image_singleton]
  have n0 : x 0 ∉ ({x 1,x 2,x 3} : Finset Orb) := by simp [hx.eq_iff]
  have n1 : x 1 ∉ ({x 2,x 3} : Finset Orb) := by simp [hx.eq_iff]
  have n2 : x 2 ∉ ({x 3} : Finset Orb) := by simp [hx.eq_iff]
  have n3 : x 3 ∉ (∅ : Finset Orb) := by simp
  unfold orient word vac
  rw [mono_put n3,show insert (x 3) (∅ : Finset Orb) = {x 3} by simp,mono_put n2,mono_put n1,mono_put n0,hw,mono_at,if_pos rfl]
  refine ⟨rfl,?_⟩
  have mul {a b : ℂ} (ha : a*a=1) (hb : b*b=1) : a*b*(a*b)=1 := by
    rw [mul_mul_mul_comm,ha,hb,one_mul]
  exact mul (sg_sq _ _) (mul (sg_sq _ _) (mul (sg_sq _ _) (mul (sg_sq _ _) (one_mul 1))))

theorem orient_unit (x : Four) (hx : Injective x) : ‖orient x‖ = 1 := by
  have t := congrArg (fun z : ℂ => ‖z‖) (word_formula x hx).2
  simp only [norm_mul,norm_one] at t
  nlinarith only [t,norm_nonneg (orient x)]

theorem tensor_norm (X : Space) (hx : grade 4 X) : ∑ x, ‖tensor X x‖^2 = ‖X‖^2 := by
  rw [orbit_sum (tensor_alt X),EuclideanSpace.norm_sq_eq]
  have hv : Fintype.card I = 4 := rfl
  have cut : ∑ s ∈ (univ : Finset Orb).powersetCard (Fintype.card I), ‖X s‖^2 =
      ∑ s, ‖X s‖^2 := by
    refine sum_subset (subset_univ _) ?_
    intro s _ h
    have ne : s.card ≠ 4 := fun e => h (mem_powersetCard.mpr ⟨subset_univ _,e⟩)
    simp [hx s ne]
  rw [← cut]
  refine sum_congr rfl ?_
  intro s hs
  rw [single_fiber (mem_powersetCard.mp hs).2 (‖X s‖^2/24) ?_]
  · norm_num [hv,Nat.factorial];ring
  · intro x h h'
    rw [tensor,h',norm_div,norm_mul,orient_unit x h,one_mul,div_pow,Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]

end Purity16
