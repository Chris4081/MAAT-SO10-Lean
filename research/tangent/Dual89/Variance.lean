import Attack91.Global
noncomputable section
namespace Dual89
open BFProj FourCut Purity16 Fock16
set_option maxHeartbeats 4800000

open Paper16 Attack91

def reference (i : Orb) : ℝ := if i.val < 4 then 2/3 else 2/9

def distanceSq (x : Input) : ℝ := ∑ i, (Attack91.spectrum x i - reference i)^2

lemma diff (f : Orb → ℝ) (tr : ∑ i, f i = 4) (s : ∑ i, f i^2 = 56/27) :
    (∑ i, (f i-reference i)^2) =
      (8/9)*(8/3-∑ i : Fin 4, f (DeletionFock16.first i)) := by
  have e : (∑ i, (f i-reference i)^2) - (∑ i, f i^2) + (4/9)*(∑ i, f i) =
      4*(2/3)^2 + 6*(2/9)^2 - (8/9)*∑ i : Fin 4, f (DeletionFock16.first i) := by
    simp [Fin.sum_univ_succ, reference, DeletionFock16.first, Fin.castAddEmb]
    ring
  linarith only [e,tr,s]

theorem variance (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    distanceSq x = (8/9)*(8/3-L₄ x) ∧ L₄ x ≤ 8/3 := by
  obtain ⟨_,_,_,_,eq,_,tr,s,_⟩ := frame x unit
  rw [eq] at tr s
  rw [p] at s
  have w : distanceSq x = (8/9)*(8/3-L₄ x) :=
    diff _ tr (by linarith only [s])
  exact ⟨w,by linarith only [w,show 0 ≤ distanceSq x from
    Finset.sum_nonneg fun _ _ => sq_nonneg _]⟩

theorem endpoint_iff (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    L₄ x = 8/3 ↔ Attack91.spectrum x = reference := by
  have d := (variance x unit p).1
  unfold distanceSq at d
  constructor
  · intro l
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
      (Attack91.spectrum x i - reference i))).mp (by rw [d,l];ring)
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (z i (Finset.mem_univ _)))
  · intro e
    simp only [e,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Finset.sum_const_zero] at d
    linarith only [d]

end Dual89
#print axioms Dual89.variance
#print axioms Dual89.endpoint_iff
