import MinFrame

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open PairBox PairBox.Free
def mix (x p : PairAmp) (t : ℝ) : PairAmp := fun i =>
  Real.sqrt ((1-t)*(x i)^2 + t*p i)
def dprob (p : PairAmp) := degree (fun i => Real.sqrt (p i))

theorem mix_sq (x p : PairAmp) (hp : ∀ i, 0 ≤ p i) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 10) :
    mix x p t i ^2 = (1-t)*(x i)^2 + t*p i :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)) (mul_nonneg ht.1 (hp i)))

theorem mix_unit (x p : PairAmp) (h : PairBox.Free.N x = 1) (hp : ∀ i, 0 ≤ p i) (np : ∑ i,p i = 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : PairBox.Free.N (mix x p t) = 1 := by
  simp only [PairBox.Free.N,mix_sq x p hp t ht,Finset.sum_add_distrib,← Finset.mul_sum]
  change (1-t)*PairBox.Free.N x + t*(∑ i,p i) = _
  rw [h,np];ring

theorem mix_degree (x p : PairAmp) (hp : ∀ i, 0 ≤ p i) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : Fin 5) : degree (mix x p t) i = (1-t)*degree x i+t*dprob p i := by
  have sq (j : Fin 10) := Real.sq_sqrt (hp j)
  fin_cases i <;> simp [degree,dprob,mix_sq x p hp t ht,sq] <;> ring

def curve (x p : PairAmp) (t : ℝ) :=
  ∑ i, ((1-t)*degree x i + t*dprob p i)^2

theorem curve_formula (x p : PairAmp) (t : ℝ) :
    curve x p t = D x + 2*t*((∑ i,degree x i*dprob p i)-D x) +
      t^2*(∑ i,(degree x i-dprob p i)^2) := by
  simp only [curve,D,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dominance (x p : PairAmp) (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)^2*PairBox.W x ≤ PairBox.W (mix x p t) := by
  have k := sub_nonneg.mpr ht.2
  have pair (i j : Fin 10) : (1-t)*(x i*x j) ≤ mix x p t i*mix x p t j := by
    have low (l : Fin 10) : Real.sqrt (1-t)*x l ≤ mix x p t l := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [mul_pow,Real.sq_sqrt k,mix_sq x p hp t ht l]
      exact le_add_of_nonneg_right (mul_nonneg ht.1 (hp l))
    have h := mul_le_mul (low i) (low j) (mul_nonneg (Real.sqrt_nonneg _) (hx j)) (Real.sqrt_nonneg _)
    rwa [mul_mul_mul_comm,←sq,Real.sq_sqrt k] at h
  have bound (i : Fin 5) : (1-t)*haf x i ≤ haf (mix x p t) i := by
    fin_cases i <;> simp [haf,mul_add] <;> exact add_le_add (add_le_add (pair _ _) (pair _ _)) (pair _ _)
  rw [PairBox.W,PairBox.W,←mul_assoc,mul_comm _ (4:ℝ),mul_assoc,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  rw [←mul_pow]
  have z : 0 ≤ haf x i := by
    have g (a b : Fin 10) := mul_nonneg (hx a) (hx b)
    fin_cases i <;> simp [haf] <;> exact add_nonneg (add_nonneg (g _ _) (g _ _)) (g _ _)
  exact pow_le_pow_left₀ (mul_nonneg k z) (bound i) _

end BasisF
#check BasisF.mix_sq
#print axioms BasisF.mix_sq
#check BasisF.mix_unit
#print axioms BasisF.mix_unit
#check BasisF.mix_degree
#print axioms BasisF.mix_degree
#check BasisF.curve_formula
#print axioms BasisF.curve_formula
#check BasisF.dominance
#print axioms BasisF.dominance
