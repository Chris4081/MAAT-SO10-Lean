import PairAxis.Contraction
/-! Mixed two-form norm identity. The CAR computation follows
Affine.Pair in the six outer coordinates, with the weight and
the pair annihilation now determined by the two input forms. -/
noncomputable section
namespace PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

theorem mul2_comm {x y : Ext} (hx : grade 2 x) (hy : grade 2 y) :
    mul2 x y = mul2 y x := by
  let T : Ext →ₗ[ℂ] Ext := (2:ℂ)⁻¹ • ∑ i, (put i).comp (create (oneForm (take i x)))
  have eq (z : Ext) : T z = mul2 x z := by simp [T,mul2]
  conv_lhs => rhs; rw [← from_vac hy]
  rw [← eq, mul2, map_smul,map_sum]
  conv_rhs => rw [mul2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq,← create_axis i,moved,moved,from_vac hx]

theorem link {x y z : Ext} (_hx : grade 2 x) (_hy : grade 2 y) (_hz : grade 2 z) :
    ‖pair x (mul2 y z)‖ = ‖pair (mul2 x y) z‖ := by
  rw [mul2_comm _hx _hy,paired,norm_neg]

def kill (A D : Ext) := (2:ℂ)⁻¹ • ∑ i, lower (oneForm (take i A)) (take i D)

theorem adj_mul (A x y : Ext) : ⟪mul2 A x,y⟫_ℂ = ⟪x,kill A y⟫_ℂ := by
  simp only [mul2,kill,inner_smul_left,inner_smul_right,sum_inner,inner_sum,adj,
    ca,map_inv₀,map_ofNat]

theorem kill_norm (A D : Ext) (ha : grade 2 A) (hd : grade 2 D) :
    ‖kill A D‖^2 = ‖⟪A,D⟫_ℂ‖^2 := by
  have g : grade 0 (kill A D) := by
    intro s ne
    rw [kill,PiLp.smul_apply,eval_sum,Finset.sum_eq_zero,smul_zero]
    intro i _
    exact downV (down hd i) _ s ne
  have h := adj_mul A vac D
  rw [from_vac ha,vac,EuclideanSpace.inner_single_left] at h
  simp only [map_one,one_mul] at h
  rw [Blocks16.scalar_row _ g,h]

theorem ups (A : Ext) (i : I) (x : Ext) :
    create (oneForm (take i A)) x = ∑ j, oneForm (take i A) j • put j x := by
  simp [create]

theorem dns (A : Ext) (i : I) (x : Ext) :
    lower (oneForm (take i A)) x = ∑ j, conj (oneForm (take i A) j) • take j x := by
  simp [lower]

theorem commute_energy (A x : Ext) (ha : grade 2 A) :
    ‖mul2 A x‖^2 + ∑ i, ‖lower (oneForm (take i A)) x‖^2 = ‖kill A x‖^2 + ‖A‖^2 * ‖x‖^2 := by
  have aux (i : I) :
      ⟪create (oneForm (take i A)) x,mul2 A (take i x)⟫_ℂ =
      ⟪kill A x,lower (oneForm (take i A)) (take i x)⟫_ℂ +
        ∑ j, conj (oneForm (take i A) j) * ⟪x,create (oneForm (take j A)) (take i x)⟫_ℂ := by
    rw [ups,dns,sum_inner,inner_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have d (z : Ext) : ⟪x,mul2 A z⟫_ℂ = ⟪kill A x,z⟫_ℂ := by
      rw [← inner_conj_symm,adj_mul,inner_conj_symm]
    rw [inner_smul_left,inner_smul_right,adj,take_mul,inner_add_right,d,mul_add]
    ring
  have neg : (∑ i, ∑ j, conj (oneForm (take i A) j) * ⟪x,create (oneForm (take j A)) (take i x)⟫_ℂ) =
      -∑ j, ⟪lower (oneForm (take j A)) x,lower (oneForm (take j A)) x⟫_ℂ := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e (y : Ext) : ⟪x,create (oneForm (take j A)) y⟫_ℂ = ⟪lower (oneForm (take j A)) x,y⟫_ℂ := by
      rw [← inner_conj_symm,ca,inner_conj_symm]
    conv_rhs => arg 1; rhs; rw [dns]
    simp only [inner_sum,inner_smul_right,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [e,cross A i j,map_neg,neg_mul]
  have hh : ⟪mul2 A x,mul2 A x⟫_ℂ = (2:ℂ)⁻¹ *
      (∑ i, (⟪create (oneForm (take i A)) x,mul2 A (take i x)⟫_ℂ + ⟪create (oneForm (take i A)) x,create (oneForm (take i A)) x⟫_ℂ)) := by
    conv_lhs => lhs; unfold mul2
    have ee (i : I) := (take_mul A x i).trans (add_comm _ _)
    simp only [inner_smul_left,map_inv₀,map_ofNat,sum_inner,adj,ee,inner_add_right]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => aux i)
  rw [Finset.sum_add_distrib,neg,← inner_sum] at he
  have h₁ : ⟪kill A x,∑ i, lower (oneForm (take i A)) (take i x)⟫_ℂ = 2 * ⟪kill A x,kill A x⟫_ℂ := by
    conv_rhs => rhs;rhs;unfold kill
    rw [inner_smul_right];ring
  rw [Finset.sum_add_distrib,he,h₁] at hh
  have eq : ‖mul2 A x‖^2 = (2:ℝ)⁻¹ * (2 * ‖kill A x‖^2 + -∑ i, ‖lower (oneForm (take i A)) x‖^2 +
      ∑ i, ‖create (oneForm (take i A)) x‖^2) := by
    simp only [inner_self_eq_norm_sq_to_K] at hh
    apply Complex.ofReal_injective
    push_cast
    exact hh
  have r (i : I) := pyth (oneForm (take i A)) x
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => r i
  simp_rw [one_norm (down ha _)] at a
  rw [Finset.sum_add_distrib,← Finset.sum_mul,trace_take A ha,Nat.cast_ofNat] at a
  linarith only [a,eq]

theorem overlap (A D : Ext) (ha : grade 2 A) (hd : grade 2 D)
    (z : ℝ) (hz : ∀ u : Out, z*‖u‖^2 ≤ ‖lower u A‖^2) :
    ‖mul2 A D‖^2 ≤ ‖A‖^2*‖D‖^2 + ‖⟪A,D⟫_ℂ‖^2 - 2*z*‖D‖^2 := by
  have p := commute_energy D A hd
  rw [mul2_comm hd ha, kill_norm D A hd ha, ← inner_conj_symm, RCLike.norm_conj] at p
  have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hz (oneForm (take i D))
  simp_rw [one_norm (down hd _)] at l
  rw [← Finset.mul_sum, trace_take D hd, Nat.cast_ofNat] at l
  linarith only [l,p]

#print axioms mul2_comm
#print axioms link
#print axioms commute_energy
#print axioms overlap
end PairAxis
