import Connect.Chord
import Connect.BlockTangent

/- 69 tangent directions from rational Gram-Schmidt. A true flag denotes
   i(Eab+Eba), including 2 i Eaa. A false flag denotes Eab-Eba.
   The external check in checks/exact.py reconstructs the orbit term.
   The three properties of the fee below hold for arbitrary weights. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89
set_option maxHeartbeats 4500000

abbrev FeeTerm := ℝ × Bool × Orb × Orb
abbrev FeeData := List (ℝ × List FeeTerm)

def feeWeights : FeeData :=
-- BEGIN WEIGHTS
  [(36, [(1, false, 0, 2)]),
   (36, [(1, false, 0, 3)]),
   (108/7, [(1, false, 0, 4)]),
   (108/7, [(1, false, 0, 5)]),
   (108/7, [(1, false, 0, 6)]),
   (108/7, [(1, false, 0, 7)]),
   (108/7, [(1, false, 0, 8)]),
   (108/7, [(1, false, 0, 9)]),
   (9/14, [(7, false, 1, 4), (-5, false, 0, 5)]),
   (9/14, [(7, false, 1, 5), (5, false, 0, 4)]),
   (9/14, [(7, false, 1, 6), (-5, false, 0, 7)]),
   (9/14, [(7, false, 1, 7), (5, false, 0, 6)]),
   (9/14, [(7, false, 1, 8), (-5, false, 0, 9)]),
   (9/14, [(7, false, 1, 9), (5, false, 0, 8)]),
   (108/7, [(1, false, 2, 4)]),
   (108/7, [(1, false, 2, 5)]),
   (108/7, [(1, false, 2, 6)]),
   (108/7, [(1, false, 2, 7)]),
   (108/7, [(1, false, 2, 8)]),
   (108/7, [(1, false, 2, 9)]),
   (9/14, [(7, false, 3, 4), (-5, false, 2, 5)]),
   (9/14, [(7, false, 3, 5), (5, false, 2, 4)]),
   (9/14, [(7, false, 3, 6), (-5, false, 2, 7)]),
   (9/14, [(7, false, 3, 7), (5, false, 2, 6)]),
   (9/14, [(7, false, 3, 8), (-5, false, 2, 9)]),
   (9/14, [(7, false, 3, 9), (5, false, 2, 8)]),
   (36, [(1, false, 4, 6)]),
   (36, [(1, false, 4, 7)]),
   (36, [(1, false, 4, 8)]),
   (36, [(1, false, 4, 9)]),
   (36, [(1, false, 6, 8)]),
   (36, [(1, false, 6, 9)]),
   (9/2, [(1, true, 0, 0)]),
   (36, [(1, true, 0, 2)]),
   (36, [(1, true, 0, 3)]),
   (108/7, [(1, true, 0, 4)]),
   (108/7, [(1, true, 0, 5)]),
   (108/7, [(1, true, 0, 6)]),
   (108/7, [(1, true, 0, 7)]),
   (108/7, [(1, true, 0, 8)]),
   (108/7, [(1, true, 0, 9)]),
   (9/14, [(7, true, 1, 4), (5, true, 0, 5)]),
   (9/14, [(7, true, 1, 5), (-5, true, 0, 4)]),
   (9/14, [(7, true, 1, 6), (5, true, 0, 7)]),
   (9/14, [(7, true, 1, 7), (-5, true, 0, 6)]),
   (9/14, [(7, true, 1, 8), (5, true, 0, 9)]),
   (9/14, [(7, true, 1, 9), (-5, true, 0, 8)]),
   (9/14, [(4, true, 2, 2), (-3, true, 0, 0)]),
   (108/7, [(1, true, 2, 4)]),
   (108/7, [(1, true, 2, 5)]),
   (108/7, [(1, true, 2, 6)]),
   (108/7, [(1, true, 2, 7)]),
   (108/7, [(1, true, 2, 8)]),
   (108/7, [(1, true, 2, 9)]),
   (9/14, [(7, true, 3, 4), (5, true, 2, 5)]),
   (9/14, [(7, true, 3, 5), (-5, true, 2, 4)]),
   (9/14, [(7, true, 3, 6), (5, true, 2, 7)]),
   (9/14, [(7, true, 3, 7), (-5, true, 2, 6)]),
   (9/14, [(7, true, 3, 8), (5, true, 2, 9)]),
   (9/14, [(7, true, 3, 9), (-5, true, 2, 8)]),
   (9/287, [(21, true, 4, 4), (-1, true, 0, 0), (-1, true, 2, 2)]),
   (36, [(1, true, 4, 6)]),
   (36, [(1, true, 4, 7)]),
   (36, [(1, true, 4, 8)]),
   (36, [(1, true, 4, 9)]),
   (9/4141, [(82, true, 6, 6), (-3, true, 0, 0), (-3, true, 2, 2), (-19, true, 4, 4)]),
   (36, [(1, true, 6, 8)]),
   (36, [(1, true, 6, 9)]),
   (3/2020, [(101, true, 8, 8), (-3, true, 0, 0), (-3, true, 2, 2), (-19, true, 4, 4), (-19, true, 6, 6)])]
-- END WEIGHTS

def feeTest (t : FeeTerm) : Input →ₗ[ℝ] ℝ where
  toFun := fun u => t.1 * tangentTest u starState
    (if t.2.1 then imTest t.2.2.1 t.2.2.2 else reTest t.2.2.1 t.2.2.2)
  map_add' := by
    intro u v
    simp only [tangentTest,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,inner_add_left,
      Finset.sum_add_distrib,mul_add]
  map_smul' := by
    intro r u
    simp only [tangentTest,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,real_inner_smul_left,
      ← Finset.mul_sum,RingHom.id_apply,smul_eq_mul]
    ring

def feeRow (l : List FeeTerm) : Input →ₗ[ℝ] ℝ := (l.map feeTest).sum

def feeWith (l : FeeData) (u : Input) : ℝ :=
  (l.map fun t => t.1 * (feeRow t.2 u)^2).sum

def tangentFee (u : Input) : ℝ := feeWith feeWeights u

theorem fee_zero (u : Input) (n : Normal u) : tangentFee u = 0 := by
  have t0 (t : FeeTerm) : feeTest t u = 0 := by
    change t.1 * (∑ i, inner ℝ (u i) (generator _ starState i)) = 0
    rw [n,mul_zero]
    split
    · exact imTest_skew _ _
    · exact reTest_skew _ _
  have row (l : List FeeTerm) : feeRow l u = 0 := by
    unfold feeRow
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,t0,ih,zero_add]
  unfold tangentFee feeWith
  exact List.sum_eq_zero fun x h => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    simp [row]

theorem fee_para (u v : Input) :
    tangentFee (u+v)+tangentFee (u-v) = 2*tangentFee u + 2*tangentFee v := by
  have h (l : FeeData) : feeWith l (u+v) + feeWith l (u-v) =
      2*feeWith l u + 2*feeWith l v := by
    induction l with
    | nil => simp [feeWith]
    | cons t l ih =>
      unfold feeWith at *
      simp only [List.map_cons,List.sum_cons,map_add,map_sub] at ih ⊢
      linear_combination ih
  exact h feeWeights

theorem fee_continuous : Continuous tangentFee := by
  have h (l : FeeData) : Continuous (feeWith l) := by
    induction l with
    | nil => exact continuous_const
    | cons t l ih =>
      have c : Continuous (fun u => t.1 * (feeRow t.2 u)^2) :=
        continuous_const.mul ((feeRow t.2).continuous_of_finiteDimensional.pow 2)
      simpa only [feeWith,List.map_cons,List.sum_cons] using c.add ih
  exact h feeWeights

end Connect
#check Connect.fee_zero
#print axioms Connect.fee_zero
#check Connect.fee_para
#print axioms Connect.fee_para
#check Connect.fee_continuous
#print axioms Connect.fee_continuous
