import Connect.OccSlope

/- Differentiate the exterior square along the diagonal occupation weight.
   Complementary blades carry total weight four minus the two missing
   occupations, independently of the complex phases of the amplitudes. -/
noncomputable section
namespace Connect
open FieldHessian Paper16 Purity16 Fock16 DeletionFock16
set_option maxHeartbeats 6300000

def weighted (x : Input) : Input :=
  fun j => (occSum x (numbering j).val : ℂ) * x j

theorem weighted_load (x : Input) (s : Finset Orb) (r : ℝ) :
    load (line x (weighted x) r) s =
    load x s + r • ((occSum x s : ℂ) * load x s) := by
  by_cases h : s.card = 4
  · rw [load_at _ ⟨s,h⟩,load_at x ⟨s,h⟩,line,weighted,Equiv.apply_symm_apply,Complex.real_smul]
  · rw [load_grade _ _ h,load_grade x _ h]
    simp

theorem weighted_put (x : Input) (s : Finset Orb) (i : Orb) :
    HasDerivAt (fun r : ℝ => put i (load (line x (weighted x) r)) s)
      ((occSum x (s.erase i) : ℂ) * put i (load x) s) 0 := by
  by_cases h : i ∈ s
  · simp only [put_at,h,if_true,weighted_load]
    have d := (((hasDerivAt_id' (0:ℝ)).smul_const
      ((occSum x (s.erase i) : ℂ) * load x (s.erase i))).const_add (load x (s.erase i))).const_mul
      (sg i s)
    simpa only [one_smul,mul_left_comm (sg i s)] using d
  · simp only [put_at,h,if_false,mul_zero]
    exact hasDerivAt_const _ _

theorem weighted_pair (x : Input) (n : N x = 1) (i j : Orb) :
    HasDerivAt (fun r : ℝ => pair (put i (load (line x (weighted x) r)))
      (put j (load (line x (weighted x) r))))
      ((4 - CPair.occ (load x) i - CPair.occ (load x) j : ℝ) •
        pair (put i (load x)) (put j (load x))) 0 := by
  have total : ∑ k, CPair.occ (load x) k = 4 := by
    simp only [CPair.occ,trace_take _ (load_grade x),load_norm,Nat.cast_ofNat]
    unfold N at n
    rw [n,mul_one]
  simp only [pair_formula,Finset.smul_sum]
  apply HasDerivAt.fun_sum
  intro s _
  have d := ((weighted_put x s i).const_mul (phase s)).mul (weighted_put x sᶜ j)
  rw [origin] at d
  convert d using 1
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ sᶜ
    · have eq : 4 - CPair.occ (load x) i - CPair.occ (load x) j =
          occSum x (s.erase i) + occSum x (sᶜ.erase j) := by
        unfold occSum
        linarith only [Finset.sum_erase_add _ (fun k => CPair.occ (load x) k) hi,
          Finset.sum_erase_add _ (fun k => CPair.occ (load x) k) hj,
          Finset.sum_add_sum_compl s (fun k => CPair.occ (load x) k),total]
      rw [eq,Complex.real_smul,Complex.ofReal_add]
      ring
    · simp [put_at,hj]
  · simp [put_at,hi]

theorem wedgeSlope (x : Input) (n : N x = 1) :
    deriv (fun s => W (line x (weighted x) s)) 0 ≤ 8*W x := by
  let f (i j : Orb) (r : ℝ) :=
    ‖pair (put i (load (line x (weighted x) r))) (put j (load (line x (weighted x) r)))‖^2
  let g (i j : Orb) :=
    2 * ((4 - CPair.occ (load x) i - CPair.occ (load x) j) *
      ‖pair (put i (load x)) (put j (load x))‖^2)
  have d (i j : Orb) : HasDerivAt (f i j) (g i j) 0 := by
    have h := (weighted_pair x n i j).norm_sq
    simpa only [origin,real_inner_smul_right,real_inner_self_eq_norm_sq] using h
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i r => ∑ j with i < j, f i j r)
    (A':=fun i => ∑ j with i < j, g i j)
    (fun i _ => HasDerivAt.fun_sum (A:=f i) (A':=g i) (fun j _ => d i j))
  unfold W Geom16.W
  simp only [← split_total]
  rw [H.deriv,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold g
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold CPair.occ
  linarith only [sq_nonneg ‖Fock16.take i (load x)‖,sq_nonneg ‖Fock16.take j (load x)‖]

end Connect
#check Connect.weighted_load
#print axioms Connect.weighted_load
#check Connect.weighted_put
#print axioms Connect.weighted_put
#check Connect.weighted_pair
#print axioms Connect.weighted_pair
#check Connect.wedgeSlope
#print axioms Connect.wedgeSlope
