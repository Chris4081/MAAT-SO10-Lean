import Global.Upper
import Holes.Invariant

/- A mixed angular estimate controls the defect of a product of a
   two-form with a three-form sharing a missing orbital. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

theorem scalar_product (m P N W B D H T : ℝ)
    (mn : 0 ≤ m) (pn : 0 ≤ P) (bn : 0 ≤ N)
    (dn : 0 ≤ D) (dh : D ≤ H)
    (cost : m ≤ 2*P) (prod : N ≤ W*m) (oop : B ≤ 3/2*N^2)
    (mix : T ≤ m^2+m*P) (angular : (3*m^2-T)^2 ≤ B*D) :
    6*(max 0 (m-P))^2 ≤ W^2*H := by
  rcases le_or_gt m P with p|p
  · rw [max_eq_left (sub_nonpos.mpr p)]
    simpa using mul_nonneg (sq_nonneg W) (dn.trans dh)
  rw [max_eq_right (sub_nonneg.mpr p.le)]
  have l : 3*m*(m-P) ≤ 3*m^2-T := by
    linarith only [mix,mul_le_mul_of_nonneg_left cost mn]
  have q := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr p.le)) l 2
  have t := mul_le_mul_of_nonneg_right oop dn
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bn prod 2) dn
  have r := mul_le_mul_of_nonneg_left dh (sq_nonneg (W*m))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (lt_of_le_of_lt pn p))
  linarith only [q,angular,t,s,r]

theorem diagonal_cost (z : Space) :
    3*(‖z‖^2)^2 - ParticleHole.S z ≤ delta3 z := by
  apply sub_le_sub_left
  refine sum_le_sum fun i _ => ?_
  have h := single_le_sum (f:=fun j => ‖ParticleHole.one z i j‖^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  apply le_trans _ h
  simp only [ParticleHole.one,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    sq_abs,occ,le_refl]

theorem kill_missing (w : Form) {z : Space} {i : Orb} (e : take i z=0) :
    take i (kill w z)=0 := by
  have h (j k : Orb) : take i (take k (take j z)) = 0 := by
    rw [take_take i k,take_take i j,e,map_zero,neg_zero,map_zero,neg_zero]
  simp [kill,dns,map_sum,h]

theorem product_of_mixed {w : Form} (hw : Alt w) {z : Space}
    (hz : grade 3 z) {i : Orb} (e : take i z=0)
    (dn : 0 ≤ 3*(‖z‖^2)^2-ParticleHole.S z)
    (mix : let y := kill w z
           let b := make w y
           (∑ i, ∑ j, ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ).re ≤
              (‖y‖^2)^2 + ‖y‖^2 * ∑ i, ‖CPair.dn w i z‖^2)
    (occupied : let b := make w (kill w z)
                3*(‖b‖^2)^2 - ParticleHole.S b ≤ 3/2*(‖b‖^2)^2)
    (angular : let b := make w (kill w z)
               (3*(⟪b,z⟫_ℂ)^2 - ∑ i, ∑ j,
                 ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ).re ^ 2 ≤
                 (3*(‖b‖^2)^2-ParticleHole.S b)*(3*(‖z‖^2)^2-ParticleHole.S z)) :
    ProductDefect w z := by
  let y := kill w z
  let b := make w y
  have a : ‖b‖^2 ≤ wt w * ‖y‖^2 := by
    have d := commute_energy hw y
    rw [twice _ (down2 w hz),norm_zero] at d
    unfold b
    linarith only [d,sum_nonneg (s:=univ) fun j _ => sq_nonneg ‖CPair.dn w j y‖]
  have r : ⟪b,z⟫_ℂ = ((‖y‖^2:ℝ):ℂ) := by
    rw [show b = make w y from rfl,dual]
    change ⟪y,y⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  change (3*(⟪b,z⟫_ℂ)^2 - ∑ i, ∑ j,
    ⟪take i b,take j z⟫_ℂ * ⟪take j b,take i z⟫_ℂ).re ^ 2 ≤ _ at angular
  rw [r,Complex.sub_re,← Complex.ofReal_pow,
    show (3:ℂ)=((3:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,Complex.ofReal_re] at angular
  exact scalar_product _ _ _ _ _ _ _ _ (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _) dn (diagonal_cost z) (cost w hz e) a occupied mix angular

#print axioms product_of_mixed
end CPair
