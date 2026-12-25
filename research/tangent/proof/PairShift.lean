import MinFrame

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

open PairBox PairBox.Free

theorem two_large (a b c d e : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (n : 0 ≤ e) (l : a+b+c+d+e=2)
    (s : 1.03 < a^2+b^2+c^2+d^2+e^2) : 1.05 < a+b := by
  have large : 0.55 < a := by
    by_contra! h
    have g : a^2+b^2+c^2+d^2+e^2 ≤
        0.55*(a+b+c)+d*(2-3*0.55) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (cd.trans (bc.trans ab))),
        mul_nonneg (sub_nonneg.mpr (ab.trans h)) (sub_nonneg.mpr (cd.trans bc)),
        mul_nonneg (sub_nonneg.mpr (bc.trans (ab.trans h))) (sub_nonneg.mpr cd),
        mul_nonneg n (sub_nonneg.mpr de),congrArg (fun x : ℝ => d*x) l]
    rcases le_total d 0.35 with t|t
    · linarith only [s,g,h,ab,bc,t]
    linarith only [s,g,l,n,t]
  by_contra! k
  have upper : a ≤ 11/15 := by linarith
  have z : a^2+b^2+c^2+d^2+e^2 ≤ a^2+(1.05-a)*(2-a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr bc) (n.trans (de.trans cd)),
      mul_nonneg (sub_nonneg.mpr (cd.trans bc)) (n.trans de),
      mul_nonneg (sub_nonneg.mpr (de.trans (cd.trans bc))) n,
      mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 2-a by linarith),
      congrArg (fun r : ℝ => b*r) l]
  linarith only [s,z,large,mul_nonneg (sub_nonneg.mpr large.le) (sub_nonneg.mpr upper)]

theorem degree_sum (x : PairAmp) (h : PairBox.Free.N x = 1) :
    ∑ i, degree x i = 2 := by
  simp [PairBox.Free.N, Fin.sum_univ_succ, degree] at h ⊢
  linarith only [h]

theorem pick_two (x : PairAmp) (h : PairBox.Free.N x = 1) (k : 1.03 < D x) :
    ∃ i j : Fin 5, i ≠ j ∧ 1.05 < degree x i + degree x j := by
  let p := Tuple.sort (fun i => -degree x i)
  have f : Antitone (fun i => degree x (p i)) :=
    fun _ _ e => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -degree x i) e)
  have z := degree_sum x h
  rw [←Equiv.sum_comp p] at z
  unfold D at k
  rw [←Equiv.sum_comp p] at k
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.succ_zero_eq_one] at z k
  have pos (i : Fin 5) : 0 ≤ degree x i := by
    fin_cases i <;> simp [degree] <;> positivity
  exact ⟨p 0,p 1,p.injective.ne (by decide),two_large _ _ (degree x (p 2)) (degree x (p 3))
    (degree x (p 4)) (f (by decide : (0:Fin 5) ≤ 1)) (f (by decide : (1:Fin 5) ≤ 2))
    (f (by decide : (2:Fin 5) ≤ 3)) (f (by decide : (3:Fin 5) ≤ 4)) (pos _) (by
      simp only [←add_assoc] at z;exact z) (by simp only [←add_assoc] at k;exact k)⟩

end BasisF
#check BasisF.two_large
#print axioms BasisF.two_large
#check BasisF.degree_sum
#print axioms BasisF.degree_sum
#check BasisF.pick_two
#print axioms BasisF.pick_two
