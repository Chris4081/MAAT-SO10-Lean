import Upper96.Exterior
noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma expansion4 (X : Four) :
    core X = mix (Cut.block X 0) (Cut.block X 4) + mix (Cut.block X 3) (Cut.block X 1) +
      oct0 (Cut.block X 2) := by
  funext s
  unfold core
  split
  · rename_i h
    have hm (i j : ℕ) (e : i+j ≠ 4) := mix_layer X i j s (by omega)
    have ho (i : ℕ) (e : i+i ≠ 4) := oct_layer X i s (by omega)
    conv_lhs => rw [fields X]
    simp only [oct_add,mix_add,Pi.add_apply,hm 0 1 (by decide),hm 0 2 (by decide),
      hm 0 3 (by decide),hm 1 2 (by decide),hm 1 4 (by decide),hm 2 3 (by decide),
      hm 2 4 (by decide),hm 3 4 (by decide),ho 0 (by decide),ho 1 (by decide),
      ho 3 (by decide),ho 4 (by decide),mix_comm (Cut.block X 1) (Cut.block X 3)]
    ring
  · rename_i h
    rw [Pi.add_apply,Pi.add_apply,mix_layer X 0 4 s h,mix_layer X 3 1 s h,
      oct_layer X 2 s h,zero_add,zero_add]

theorem components (X : Four) :
    ∃ x y z : ℝ, x^2 ≤ 4*massAt X 4*massAt X 0 ∧ y^2 ≤ 4*massAt X 3*massAt X 1 ∧
      3*z^2 ≤ 4*massAt X 2^2 ∧ en (core X) = (x+y+z)^2 := by
  rcases (en_pos (core X)).eq_or_lt with a|a
  · refine ⟨0,0,0,?_,?_,?_,?_⟩
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg (by norm_num) (nn _)) (nn _)
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg (by norm_num) (nn _)) (nn _)
    · nlinarith only [sq_nonneg (massAt X 2)]
    · simpa using a.symm
  let u := mix (Cut.block X 0) (Cut.block X 4)
  let v := mix (Cut.block X 3) (Cut.block X 1)
  let w := oct0 (Cut.block X 2)
  let l := Real.sqrt (en (core X))
  have p : l^2 = en (core X) := Real.sq_sqrt a.le
  refine ⟨br u (core X)/l,br v (core X)/l,br w (core X)/l,?_,?_,?_,?_⟩
  · rw [div_pow,p,div_le_iff₀ a]
    have b : en u ≤ 4*massAt X 0*massAt X 4 := by_head X _
    linarith only [br_cs u (core X),mul_le_mul_of_nonneg_right b a.le]
  · rw [div_pow,p,div_le_iff₀ a]; exact odd X
  · rw [div_pow,p,← mul_div_assoc,div_le_iff₀ a]; exact middle X
  · have eq : u+v+w = core X := (expansion4 X).symm
    rw [← add_div,← add_div,← br_add,← br_add,eq,← en,div_pow,p]
    field_simp

theorem sector (X : Four) (n : N X = 1) : 12*en (core X) ≤ (6-Cut.H X)^2 := by
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := components X
  obtain ⟨a,b,_,l⟩ := totals X
  exact Upper96.sector (Real.sqrt 12) (massAt X 4) (massAt X 3) (massAt X 2)
    (massAt X 1) (massAt X 0) x y z _ _ (Real.sq_sqrt (by norm_num))
    (nn _) (nn _) (nn _) (nn _) (nn _) (by linarith only [n,a,b]) (by linarith only [l])
    hx hy hz e.le

lemma missing (X : Four) :
    wedgeSq X - en (core X) ≤
      en (put 6 (oct0 X)) + en (put 7 (oct0 X)) + en (put 8 (oct0 X)) + en (put 9 (oct0 X)) := by
  have e (i : Axis) : en (put i (oct0 X)) = ∑ s, (if i ∈ s then 0 else oct0 X s)*oct0 X s := by
    rw [en,coadj]
    simp only [br,take_put_at]
  rw [← oct_norm,e,e,e,e]
  simp only [en,br,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases a : (6:Axis) ∈ s <;> by_cases b : (7:Axis) ∈ s <;>
    by_cases c : (8:Axis) ∈ s <;> by_cases d : (9:Axis) ∈ s <;>
    norm_num [core,deg,hit,a,b,c,d] <;> nlinarith only [sq_nonneg (oct0 X s)]

theorem union_bound (X : Four) (n : N X = 1) : wedgeSq X - en (core X) ≤
    (1-T X 6 6)^2+(1-T X 7 7)^2+(1-T X 8 8)^2+(1-T X 9 9)^2 := by
  have e (i : Axis) : en (put i (oct0 X)) ≤ (1-T X i i)^2 := by
    rw [slice_complement,← n]; exact hodge_one X i
  exact (missing X).trans (add_le_add (add_le_add (add_le_add (e _) (e _)) (e _)) (e _))

end MAAT.Fock.Cap
