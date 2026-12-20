import OrbitCheck.Covariance
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

lemma tenSum (f : Axis → ℝ) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  simp only [Axis,Fin.sum_univ_succ,add_assoc,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

def fourTail (X : Four) : ℝ := T X 1 1 + T X 2 2 + T X 3 3 + T X 4 4

/-- After deletion, every remaining eight-blade meets the chosen four axes at least
three times. Cauchy on these four incidences, then the nine-orbital bound. -/
lemma remaining_four (X : Four) (n : N X=1) :
    3*(wedgeSq X-en (portion X 5)) ≤
    4*(1-T X 5 5)*fourTail (erased X 5)-(fourTail (erased X 5))^2 := by
  let Y := erased X 5
  let y := oct0 Y
  have fix : absent y 5 = y := by
    have e : Y = dilate X 5 0 := by funext s; simp [Y,erased,dilate]
    funext s
    rw [absent,take_put_at]
    by_cases h : (5:Axis) ∈ s <;> simp [h,y,e,oct_dilate]
  have zero : take 5 y = 0 := by
    rw [← fix,absent]
    funext s; by_cases h : (5:Axis) ∈ s <;> simp [take_at,h]
  have tot : ∑ i, en (take i y) = (↑(8:ℕ):ℝ)*en y := direct.energy (oct0_level Y)
  rw [tenSum,zero,show en 0=0 from br_zero _] at tot
  norm_num at tot
  have cap (i : Axis) : en (take i y) ≤ en y := by
    linarith only [pyth i y,en_pos (put i y)]
  have lo : 3*en y ≤ en (take 1 y)+en (take 2 y)+en (take 3 y)+en (take 4 y) := by
    linarith only [tot,cap 0,cap 6,cap 7,cap 8,cap 9]
  have cost (i : Axis) (hi : i ≠ 5) : en (take i y) ≤ 4*T Y i i*(N Y-T Y i i) := by
    have q := submass Y i 5
    rw [if_neg hi,sub_zero] at q
    change en (take i (absent y 5)) ≤ _ at q
    rwa [fix] at q
  have wt : en y = wedgeSq X-en (portion X 5) := (oct_norm Y).trans (erase_wedge X 5)
  have nt : N Y = 1-T X 5 5 := by rw [← n]; exact erase_norm X 5
  have aux (i : Axis) : 0 ≤ (2*T Y i i - fourTail Y /2)^2 := sq_nonneg _
  have claim : 3*en y ≤ 4*N Y*fourTail Y - (fourTail Y)^2 := by
    have a := aux 1
    have b := aux 2
    have c := aux 3
    have d := aux 4
    unfold fourTail at a b c d ⊢
    linarith only [lo,cost 1 (by decide),cost 2 (by decide),cost 3 (by decide),
      cost 4 (by decide),a,b,c,d]
  rwa [wt,nt] at claim

lemma floor1368 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.368 ≤ wedgeSq X) : 0.1815 ≤ T X j j := by
  have a := scaled X j 2.2 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  have e := cov_bound X j n hd 0.133
  have ht : 0 ≤ T X j j := by rw [← tri_norm]; exact en_pos _
  by_contra! h
  linarith only [a,b,c,hi,e,h,ht,mul_nonneg ht (sub_nonneg.mpr h.le)]

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.remaining_four
#print axioms MAAT.Fock.Cap.AB.floor1368
