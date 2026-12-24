import PairAxis.Mass
/-! Full transfer of the projected C² estimate. The same test form
used by the BF bound fixes the missing mass z. -/
noncomputable section
namespace PairAxis
open Fock16 Holes16 Fields16 Slices16
open DeletionFock16 (axis pair pair_put pair_create pair_bound create_axis)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4200000

open DeletionFock16 (block row_block phase phase_norm coeff last)
open Factor16 (factor row_put_out)
open TopMap16 (L top)

theorem row2 {X : X10} (hx : grade 4 X) (s : Face4) :
    grade 2 (row (block X 2) s) := by
  rw [row_block]
  split
  · rename_i h
    simpa only [h] using grade_row hx s
  · intro t _
    rfl

theorem row_sum (X : X10) :
    ∑ s, ‖row (block X 2) s‖^2 = Geom16.blocks X 2 := by
  rw [Geom16.blocks,mass_row]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [row_block]
  split <;> simp

def cc (X : X10) :=
  ∑ s : Face4, (-phase s) • mul2 (row (block X 2) s) (row (block X 2) sᶜ)

theorem identify {X : X10} (hx : grade 4 X) :
    top (block X 2) = L (cc X) := by
  ext ⟨i,j⟩ : 1
  change (if i < j then coeff (block X 2) (last i) (last j) else 0) = _
  rw [TopMap16.L_apply]
  split
  · rw [coeff,factor]
    change _ = Phi16.vol (put i (put j (cc X)))
    rw [cc,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have four : s.card+sᶜ.card=4 := by rw [Finset.card_compl]; have h := Finset.card_le_univ s; simp at h ⊢;omega
    rw [row_put_out,row_put_out,map_smul,map_smul,map_smul,map_smul,LinearMap.smul_apply,
      map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,coord (row2 hx s)]
    have phase4 : (-1:ℂ)^s.card*(-1:ℂ)^sᶜ.card = 1 := by rw [←pow_add,four];norm_num
    linear_combination -phase s * Phi16.vol (put i (put j
      (mul2 (row (block X 2) s) (row (block X 2) sᶜ)))) * phase4
  · rfl

theorem projected_cc (X : X10) (hx : grade 4 X) (v : Ext) (hv : ‖v‖=1)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2)
    (zl : 0 ≤ z) (zr : z ≤ 1/3) :
    ‖⟪v,cc X⟫_ℂ‖ ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)*Geom16.blocks X 2 := by
  rw [cc,inner_sum]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (g:=fun s : Face4 => ((Real.sqrt z+Real.sqrt (4-3*z))/2)/2*
      (‖row (block X 2) s‖^2+‖row (block X 2) sᶜ‖^2)) (fun s _ => ?_)).trans ?_
  · rw [inner_smul_right,norm_mul,norm_neg,phase_norm,one_mul]
    exact projected_mul v hv u hu z hz zl zr (row2 hx s) (row2 hx sᶜ)
  · let e : Face4 ≃ Face4 := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
    have comp : ∑ s : Face4, ‖row (block X 2) sᶜ‖^2 = Geom16.blocks X 2 :=
      (Equiv.sum_comp e (fun s => ‖row (block X 2) s‖^2)).trans (row_sum X)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,comp,row_sum]
    exact le_of_eq (by ring)

theorem projection (X : X10) (hx : grade 4 X) (v : Ext) (hv : ‖v‖=1)
    (_gv : grade 4 v)
    (pr : ∀ Y, ‖⟪top X,L Y⟫_ℂ‖ ≤ ‖top X‖ * ‖⟪v,Y⟫_ℂ‖)
    (u : Out) (hu : ‖u‖=1) (z : ℝ) (hz : z=1-‖lower u v‖^2)
    (zl : 0 ≤ z) (zr : z ≤ 1/3) :
    Geom16.K X ≤ ((Real.sqrt z+Real.sqrt (4-3*z))/2)*Geom16.blocks X 2 := by
  apply le_trans _ (projected_cc X hx v hv u hu z hz zl zr)
  rw [Geom16.K,BF16.projected,TopMap16.K,identify hx]
  rcases (norm_nonneg (top X)).eq_or_lt with z0|p
  · rw [← z0,div_zero];exact norm_nonneg _
  · rw [div_le_iff₀ p,mul_comm]
    exact pr _

#print axioms identify
#print axioms projection
end PairAxis
