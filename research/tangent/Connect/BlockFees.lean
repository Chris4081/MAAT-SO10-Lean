import Connect.BlockConjugate
import Connect.Gram

/- The parity of a whole fee row must be common. A combination of real
   and imaginary generators in the same row would invalidate this proof. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 4700000

theorem reflect_update (v : Four) (i : I) (j : Orb) :
    conj (updateTerm starState v i j) = updateTerm starState v i j := by
  have eq : reflectInput starState = starState := funext reflect_star
  simp only [updateTerm,map_mul,reflect_orient,← reflect_load,eq]

theorem reflect_reTest (a b : Orb) (i : Fin 210) :
    conj (generator (reTest a b) starState i) = generator (reTest a b) starState i := by
  simp only [generator_blade,map_sum,map_mul,reflect_update,reTest,stepMatrix,Pi.sub_apply,
    map_sub,apply_ite (conj : ℂ → ℂ),map_zero,map_one]

theorem reflect_imTest (a b : Orb) (i : Fin 210) :
    conj (generator (imTest a b) starState i) = -generator (imTest a b) starState i := by
  simp only [generator_blade,map_sum,map_mul,reflect_update,imTest,stepMatrix,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,map_add,apply_ite (conj : ℂ → ℂ),map_zero,map_one,
    Complex.conj_I,neg_mul,Finset.sum_neg_distrib]

def rowSign (b : Bool) : ℝ := if b then -1 else 1

theorem reflect_test (u : Input) (t : FeeTerm) :
    feeTest t (reflectInput u) = rowSign t.2.1 * feeTest t u := by
  rcases t with ⟨r,_|_,a,b⟩
  · simp only [feeTest,reflectInput,tangentTest,LinearMap.coe_mk,AddHom.coe_mk,rowSign,
      Bool.false_eq_true,if_false,reflect_inner,reflect_reTest,one_mul]
  · simp only [feeTest,reflectInput,tangentTest,LinearMap.coe_mk,AddHom.coe_mk,rowSign,
      if_true,reflect_inner,reflect_imTest,inner_neg_right,Finset.sum_neg_distrib,mul_neg,
      neg_mul,one_mul]

theorem reflect_row (u : Input) (l : List FeeTerm) (b : Bool)
    (e : ∀ t ∈ l, t.2.1 = b) :
    feeRow l (reflectInput u) = rowSign b * feeRow l u := by
  induction l with
  | nil => simp [feeRow]
  | cons t l ih =>
    have h := ih (fun s hs => e s (List.mem_cons_of_mem _ hs))
    unfold feeRow at *
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,reflect_test,
      e t List.mem_cons_self,h,mul_add]

def rowCheck (l : List FeeTerm) : Bool :=
  (l.all fun t => t.2.1) || (l.all fun t => !t.2.1)

theorem fee_channels : feeWeights.all (fun r => rowCheck r.2) = true := by decide +kernel

theorem reflect_fee (u : Input) : tangentFee (reflectInput u) = tangentFee u := by
  have h (r) (hr : r ∈ feeWeights) : ∃ b : Bool, ∀ t ∈ r.2, t.2.1 = b := by
    have chk : rowCheck r.2 = true := List.all_eq_true.mp fee_channels r hr
    rw [rowCheck,Bool.or_eq_true] at chk
    rcases chk with p|p
    · exact ⟨true,List.all_eq_true.mp p⟩
    · exact ⟨false,fun t ht => by simpa using List.all_eq_true.mp p t ht⟩
  unfold tangentFee feeWith
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨b,hb⟩ := h r hr
  rw [reflect_row u r.2 b hb,mul_pow]
  cases b <;> simp [rowSign]

end Connect
#check Connect.reflect_update
#print axioms Connect.reflect_update
#check Connect.reflect_reTest
#print axioms Connect.reflect_reTest
#check Connect.reflect_imTest
#print axioms Connect.reflect_imTest
#check Connect.reflect_test
#print axioms Connect.reflect_test
#check Connect.reflect_row
#print axioms Connect.reflect_row
#check Connect.fee_channels
#print axioms Connect.fee_channels
#check Connect.reflect_fee
#print axioms Connect.reflect_fee
