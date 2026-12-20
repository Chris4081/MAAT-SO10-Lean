import Proof28.Moments
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Fermion
set_option maxHeartbeats 3200000
abbrev Levels := Fin 45 → ℝ
def nearest (x : ℝ) : ℝ :=
  if x ≤ 1/2 then 0 else if x ≤ 5 then 1 else if x ≤ 17 then 9 else 25
def poly (x : ℝ) := x*(x-1)*(x-9)*(x-25)
def defect45 (e : Levels) := ∑ i, (poly (e i))^2
def count45 (e : Levels) (r : ℝ) := (Finset.univ.filter fun i => nearest (e i) = r).card

lemma closest (x : ℝ) : 40 * |x-nearest x| ≤ |poly x| := by
  unfold nearest poly
  simp only [abs_mul]
  split_ifs with a b c
  · rw [sub_zero]
    calc
      _ ≤ |x| * (1/2) * 8 * 20 := by nlinarith [abs_nonneg x]
      _ ≤ _ := by gcongr <;> linarith [neg_le_abs (x-1),neg_le_abs (x-9),neg_le_abs (x-25)]
  · calc
      _ = 1/2 * |x-1| * 4 * 20 := by ring
      _ ≤ _ := by gcongr <;> linarith [le_abs_self x,neg_le_abs (x-9),neg_le_abs (x-25)]
  · calc
      _ ≤ 5 * 4 * |x-9| * 8 := by nlinarith [abs_nonneg (x-9)]
      _ ≤ _ := by gcongr <;> linarith [le_abs_self x,le_abs_self (x-1),neg_le_abs (x-25)]
  · calc
      _ ≤ 17 * 16 * 8 * |x-25| := by nlinarith [abs_nonneg (x-25)]
      _ ≤ _ := by gcongr <;> linarith [le_abs_self x,le_abs_self (x-1),le_abs_self (x-9)]

lemma near_sum (e : Levels) (d : defect45 e ≤ 1/12) :
    ∑ i, |e i-nearest (e i)| ≤ 1/20 := by
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 45 => (1:ℝ))
    (fun i => |poly (e i)|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] at b
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => closest (e i))
  rw [← Finset.mul_sum] at u
  unfold defect45 at d
  nlinarith

lemma err_sq (e : Levels) (d : defect45 e ≤ 1/12) :
    |(∑ i, nearest (e i)^2) - ∑ i, (e i)^2| ≤ 3 := by
  have l := near_sum e d
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i, 51 * |e i-nearest (e i)| := by
      apply Finset.sum_le_sum
      intro i hi
      have q : |e i-nearest (e i)| ≤ 1/20 :=
        (Finset.single_le_sum (f:=fun i => |e i-nearest (e i)|)
          (fun _ _ => abs_nonneg _) hi).trans l
      have j : 0 ≤ nearest (e i) ∧ nearest (e i) ≤ 25 := by
        unfold nearest
        split_ifs <;> norm_num
      rw [abs_sub_comm, sq_sub_sq,abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_le] at q ⊢
      constructor <;> linarith
    _ ≤ 3 := by rw [← Finset.mul_sum];linarith

lemma four_values (e : Levels) (f : ℝ → ℝ) :
    ∑ i, f (nearest (e i)) = f 25 * count45 e 25 + f 9 * count45 e 9 +
      f 1 * count45 e 1 + f 0 * count45 e 0 := by
  have item (r : ℝ) : f r * count45 e r = ∑ i, if nearest (e i) = r then f r else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [item,item,item,item,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold nearest
  split_ifs <;> norm_num at *

theorem real_clusters (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (lo : 89/972 ≤ p₂ X) (e : Levels)
    (h : ∑ i, e i = 108) (s : ∑ i, (e i)^2 = 11664*p₂ X)
    (d : defect45 e ≤ 1/12) :
    count45 e 25=1 ∧ count45 e 9=5 ∧ count45 e 1=38 ∧ count45 e 0=1 := by
  apply real_moment_gate X n p lo
  · have j := four_values e (fun _ => 1)
    norm_num at j
    exact_mod_cast j.symm
  · have j := four_values e (fun x => x)
    norm_num at j
    rw [← j,← h,abs_sub_comm,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (near_sum e d)
  · have j := four_values e (fun x => x^2)
    norm_num at j
    rw [← j,← s]
    exact err_sq e d
end MAAT.Fock.Cap.AB
