import Global.Cap

/- Orbital reflection on the full Fock space. In dimension ten the
   volume pairing acquires a minus sign, including for complex axes. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open DeletionFock16 (axis pair pair_create pair_put pair_neg10 create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

def flipU (u : V Orb) (x : Space) := x - (2:ℂ) • create u (lower u x)
theorem negZero {x : Space} (h : x = -x) : x = 0 := by
  have t : (2:ℂ) • x = 0 := by rw [two_smul];exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

theorem twice0 (u : V Orb) (x : Space) : lower u (lower u x) = 0 := by
  have t := skew_lower u u x
  exact negZero t

theorem flip_grade (u : V Orb) {x : Space} (hx : grade 4 x) :
    grade 4 (flipU u x) := by
  intro s ne
  simp only [flipU,PiLp.sub_apply,PiLp.smul_apply,hx s ne,create,LinearMap.sum_apply,
    LinearMap.smul_apply,eval_sum]
  suffices ∀ i, put i (lower u x) s = 0 by simp [this]
  intro i
  rw [put_at]
  split
  · rename_i h
    have d : (s.erase i).card ≠ 3 := by
      have q := card_pos.mpr (show s.Nonempty from ⟨i,h⟩)
      rw [card_erase_of_mem h];omega
    simp [lower,LinearMap.sum_apply,LinearMap.smul_apply,eval_sum,
      show ∀ k, take k x (s.erase i) = 0 from fun k => down hx k _ d]
  · simp

theorem flip_norm (u : V Orb) (hu : ‖u‖=1) (x : Space) : ‖flipU u x‖^2 = ‖x‖^2 := by
  have e := ac u (lower u x)
  rw [twice0,map_zero,add_zero,hu,Complex.ofReal_one,one_pow,one_smul] at e
  have a : ⟪flipU u x,flipU u x⟫_ℂ = ⟪x,x⟫_ℂ := by
    have b : ⟪x,create u (lower u x)⟫_ℂ = ⟪lower u x,lower u x⟫_ℂ := by
      rw [← inner_conj_symm,ca,inner_conj_symm]
    simp only [flipU,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      map_ofNat,b,ca,e];ring
  simp only [inner_self_eq_norm_sq_to_K] at a
  exact_mod_cast a

theorem pair_take (i : Orb) (x y : Space) :
    pair (take i x) y = pair x (take i y) := by
  have z (y : Space) : take i (take i y) = 0 := by ext s : 1;simp [take_at]
  have p := cut_pair (take i x) y i
  have q := cut_pair x (take i y) i
  rw [z,map_zero,map_zero,LinearMap.zero_apply,zero_add,← pair_put] at p
  rw [z,map_zero,map_zero,add_zero] at q
  exact p.symm.trans q

theorem flip_pair (u : V Orb) (hu : ‖u‖=1) (x y : Space) :
    pair (flipU u x) (flipU u y) = -pair x y := by
  have l (z v : Space) : pair (lower u z) v = pair z (lower u v) := by
    simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,pair_take]
  have z : create u (create u (lower u y)) = 0 :=
    negZero (skew u u (lower u y))
  have h := ac u y
  rw [hu,Complex.ofReal_one,one_pow,one_smul] at h
  simp only [flipU,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    pair_create,l,z,map_zero]
  rw [eq_sub_of_add_eq h,map_sub]
  ring

theorem flip_put (u : V Orb) (hu : ‖u‖=1) (i : Orb) (x : Space) :
    put i (flipU u x) = flipU u (put i x) - (2*conj (u i)) • flipU u (create u x) := by
  have a : lower u (put i x) = conj (u i) • x - put i (lower u x) := by
    simp only [lower,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,car',smul_sub,
      sum_sub_distrib,smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true]
  have b : create u (put i (lower u x)) = -put i (create u (lower u x)) := by
    rw [←create_axis i,skew]
  have z : create u (create u (lower u x)) = 0 :=
    negZero (skew u u (lower u x))
  simp only [flipU,a,map_sub,map_smul,b,eq_sub_of_add_eq (ac u x),z,sub_zero,hu,Complex.ofReal_one,one_pow,one_smul]
  module

theorem flip_invol (u : V Orb) (hu : ‖u‖=1) (x : Space) :
    flipU u (flipU u x) = x := by
  have e := ac u (lower u x)
  rw [twice0,map_zero,add_zero,hu,Complex.ofReal_one,one_pow,one_smul] at e
  simp only [flipU,map_sub,map_smul,e]
  module

theorem house (u v : V Orb) (hu : ‖u‖=1) :
    ‖v - ((2:ℂ)*⟪u,v⟫_ℂ) • u‖^2 = ‖v‖^2 := by
  have h : ⟪v - ((2:ℂ)*⟪u,v⟫_ℂ) • u,v - ((2:ℂ)*⟪u,v⟫_ℂ) • u⟫_ℂ =
      ⟪v,v⟫_ℂ := by
    have e : ⟪u,u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu];norm_num
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      map_mul,map_ofNat,inner_conj_symm,e]
    ring
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem row_flip (u : V Orb) (hu : ‖u‖=1) (x y : Space) :
    ∑ i, ‖pair (put i (flipU u x)) (flipU u y)‖^2 = ∑ i, ‖pair (put i x) y‖^2 := by
  let v : V Orb := WithLp.toLp 2 fun i => conj (pair (put i x) y)
  have e : ⟪u,v⟫_ℂ = conj (pair (create u x) y) := by
    simp only [v,PiLp.inner_apply,RCLike.inner_apply,create,
      LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_mul,map_smul,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have g (i : Orb) :
      ‖pair (put i (flipU u x)) (flipU u y)‖^2 =
      ‖(v - ((2:ℂ)*⟪u,v⟫_ℂ) • u) i‖^2 := by
    rw [flip_put _ hu,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      flip_pair _ hu,flip_pair _ hu,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,e]
    conv_lhs => rw [← Complex.norm_conj,←norm_neg]
    simp only [map_sub,map_neg,map_mul,map_ofNat,starRingEnd_self_apply,show v i = conj (pair (put i x) y) from rfl]
    congr 2; ring
  simp_rw [g]
  rw [←EuclideanSpace.norm_sq_eq,house _ _ hu,EuclideanSpace.norm_sq_eq]
  simp [v]

theorem flip_energy (u : V Orb) (hu : ‖u‖=1) (x : Space) :
    wt (coeff (flipU u x)) = wt (coeff x) := by
  have a (i : Orb) := row_flip u hu x (flipU u (put i (flipU u x)))
  simp only [flip_invol _ hu] at a
  unfold wt coeff
  simp_rw [a]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have r (i : Orb) :
      ‖pair (put j x) (flipU u (put i (flipU u x)))‖ ^2 =
      ‖pair (put i (flipU u x)) (flipU u (put j x))‖^2 := by
    rw [pair_neg10, norm_neg,←norm_neg (pair (flipU u _) _),← flip_pair u hu,flip_invol _ hu]
  simp_rw [r]
  exact row_flip u hu x (put j x)

#print axioms flip_energy
end CPair
