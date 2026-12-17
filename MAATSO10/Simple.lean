import MAATSO10.SupportFour
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

theorem lift_mul (g h : Rotation) : liftPair (g*h) = liftPair g * liftPair h := by
  ext i j
  simp only [liftPair,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem lift_diag (d : Axis → ℝ) :
    liftPair (Matrix.diagonal d) = Matrix.diagonal (fun p => d p.1*d p.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i=k <;> by_cases q : j=l <;>
    simp [liftPair,Matrix.diagonal_apply,h,q]

theorem scaled_entry (d : Axis → ℝ) (i j : PairIx) :
    d i.1*d i.2*op unitBlade i j*(d j.1*d j.2) =
    (∏ k ∈ first.val, d k) * op unitBlade i j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,e'⟩ := j
  simp only [op,Matrix.of_apply,Q,e,pick,unit_single]
  split_ifs with h
  · rw [Pi.single_apply]
    split_ifs with he
    · have eq : ({a,b,c,e'} : Finset Axis) = first.val := congrArg Subtype.val he
      have u : ({b,c,e'} : Finset Axis).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (cardPair _ _) _)
      have ha : a ∉ ({b,c,e'} : Finset Axis) := by
        intro ha; rw [Finset.insert_eq_of_mem ha] at h; omega
      rw [Finset.card_insert_of_notMem ha] at h
      have hb : b ∉ ({c,e'} : Finset Axis) := by
        intro hb; rw [Finset.insert_eq_of_mem hb] at h; have := cardPair c e'; omega
      rw [Finset.card_insert_of_notMem hb] at h
      have hc : c ∉ ({e'} : Finset Axis) := by
        simp only [Finset.mem_singleton]; rintro rfl; simp at h
      rw [← eq, Finset.prod_insert ha,Finset.prod_insert hb,Finset.prod_insert hc,
        Finset.prod_singleton]; ring
    · ring
  · ring

theorem diag_action (d : Axis → ℝ) (v : ℝ) :
    liftPair (Matrix.diagonal d) * op (X₀ v) * (liftPair (Matrix.diagonal d))ᵀ =
    op ((∏ k ∈ first.val, d k) • X₀ v) := by
  rw [lift_diag,Matrix.diagonal_transpose,op_scale,X₀,op_scale]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  linear_combination v * scaled_entry d i j

theorem det_sq {ι : Type} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℝ}
    (h : g*gᵀ = 1) : g.det^2 = 1 := by
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_transpose,← pow_two,Matrix.det_one] at he
  exact he

theorem det_adjust {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℝ)
    (d : ι → ℝ) (h : g.det * (∏ i, d i) = 1) : Special (g * Matrix.diagonal d) := by
  unfold Special
  rw [Matrix.det_mul,Matrix.det_diagonal,h]

def adjustment (r t : ℝ) (i : Axis) := if i=0 then r else if i=9 then r*t else 1

theorem adjust_first (r t : ℝ) : (∏ i ∈ first.val, adjustment r t i) = r := by
  change (∏ i ∈ ({0,1,2,3} : Finset Axis), adjustment r t i) = _
  rw [Finset.prod_insert (by decide : (0 : Axis) ∉ ({1,2,3} : Finset Axis)),
    Finset.prod_insert (by decide : (1 : Axis) ∉ ({2,3} : Finset Axis)),
    Finset.prod_insert (by decide : (2 : Axis) ∉ ({3} : Finset Axis)),Finset.prod_singleton]
  norm_num [adjustment,Fin.ext_iff]

theorem adjust_all (r t : ℝ) (hr : r^2=1) (ht : t^2=1) :
    t*(∏ i : Axis, adjustment r t i) = 1 := by
  simp only [Axis,Fin.prod_univ_succ,Fin.prod_univ_zero]
  norm_num [adjustment,Fin.ext_iff]
  linear_combination t^2*hr + ht

theorem recover_orbit (v : ℝ) (X : Four) (g : Rotation) (hg : g*gᵀ = 1)
    (r : ℝ) (hr : r^2 = 1) (hx : changeAxes g X = r • X₀ v) : Orbit v X := by
  let d := adjustment r g.det
  let A := Matrix.diagonal d
  have hh : Aᵀ * A = 1 := by
    unfold A
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    have he : (fun i => d i*d i) = (fun _ => 1) := by
      funext i
      unfold d adjustment
      split_ifs <;> simp only [← pow_two,mul_pow,hr,det_sq hg,one_pow]
    rw [he]; rfl
  refine ⟨g*A,?_,det_adjust g d (adjust_all r g.det hr (det_sq hg)),?_⟩
  · rw [Matrix.transpose_mul,← mul_assoc,mul_assoc Aᵀ gᵀ g,Matrix.mul_eq_one_comm.mp hg,
      mul_one,hh]
  · have eq : liftPair A * op (X₀ v) * (liftPair A)ᵀ = op (r • X₀ v) := by
      rw [diag_action,adjust_first]
    have hg' := lift_orth (g := gᵀ) (by rwa [Matrix.transpose_transpose])
    rw [lift_trans,Matrix.transpose_transpose] at hg'
    rw [lift_mul,Matrix.transpose_mul,mul_assoc _ (liftPair A) _,← mul_assoc _ (liftPair A)ᵀ _,
      mul_assoc (liftPair g) _ (liftPair A)ᵀ,eq,← hx,change_op,← mul_assoc,← mul_assoc,
      hg',one_mul,mul_assoc,hg',mul_one]

theorem zero_defect {v : ℝ} (hv : 0 < v) : ZeroDefect v := by
  intro X hn hd
  obtain ⟨g,hg,t,ht,hT⟩ := ordered_axes X
  obtain ⟨hN,hD,_⟩ := change_data g hg X
  obtain ⟨r,hr,hx⟩ := diagonal_simple hv hT ht (hD.trans hd) (hN.trans hn)
  exact recover_orbit v X g hg r hr hx
end MAAT
