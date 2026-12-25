import Orbit89.Defect

/- A spectral and geometric price for saturation. Moving from the Yang
   deficit to the affine deficit removes the linear term in a*(8/3-L).
   All terms use one and the same ordered natural frame. -/
noncomputable section
namespace Orbit89
open Purity16 Fock16 DeletionFock16 FourCut
set_option maxHeartbeats 4800000

def excess (x : Space) := yangDeficit x - (3/4)*spread x

theorem excess_nonneg (x : Space) (hx : grade 4 x) :
    0 ≤ excess x := sub_nonneg.mpr (yang_stability x hx)

theorem shrink_first (x : Space) (i : Fin 4) :
    CPair.occ (shrink x) (first i) = CPair.occ x (first i) - 8/9*mass first x 0 := by
  have p := CPair.putnorm (shrink x) (first i)
  rw [shrink_put,CPair.putnorm,shrink_norm] at p
  linarith only [p]

theorem shrink_last (x : Space) (hx : grade 4 x) (i : Fin 6) :
    CPair.occ (shrink x) (last i) = CPair.occ x (last i) := by
  have z (u : Finset Orb) (hi : last i ∈ u) (h : miss first u = 0) : x u = 0 := by
    obtain ⟨⟨s,t⟩,rfl⟩ := Slices16.equiv.surjective u
    change last i ∈ Slices16.join s t at hi
    change miss first (Slices16.join s t) = 0 at h
    rw [Slices16.mem₂] at hi
    rw [Slices16.missed] at h
    apply hx
    change (Slices16.join s t).card ≠ 4
    rw [Slices16.join_card]
    have := Finset.card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
    omega
  have t : take (last i) (shrink x) = take (last i) x := by
    ext s : 1
    rw [take_at,take_at,shrink_apply]
    by_cases h : miss first (insert (last i) s) = 0
    · rw [if_pos h,z _ (Finset.mem_insert_self _ _) h,zero_div]
    · rw [if_neg h]
  rw [CPair.occ,CPair.occ,t]

theorem spread_exact (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (tr2 : (∑ i, CPair.occ x i ^ 2) = 56/27) :
    3/4 * spread (shrink x) =
      (64/45)*(mass first x 0 - 1/2)^2 + (4/3)*mass first x 0*(8/3-occupation x) := by
  rw [split_ten] at tr2
  rw [spread_sum _ (shrink_grade hx),shrink_norm,unit,split_ten,occupation]
  simp only [shrink_first,shrink_last x hx,sub_sq,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [tr2]

theorem price (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1)
    (tr2 : (∑ i, CPair.occ x i ^ 2) = 56/27) :
    CPair.wt (CPair.coeff x) + excess (shrink x) + 1/10*vectorError x ≤
      31/27 + (8/3-occupation x)^2/30 + 2*(8/3-occupation x)/9 +
      8*(mass first x 0-1/2)^2/3 + 4*mass first x 0*(mass first x 1 - mass first x 3)/3 := by
  have d := defect_cap x hx
  rw [unit] at d
  have t := total_mass first x
  rw [unit] at t
  have e : mass first x 4 = mass first x 0 + (2-occupation x+mass first x 1-mass first x 3)/2 := by
    linarith only [t,(four x hx unit).2.2.1]
  rw [e] at d
  rw [excess,spread_exact x hx unit tr2]
  linarith only [d]

theorem price_frame (x : Paper16.Input) (unit : ∑ i, ‖x i‖^2 = 1)
    (p : Paper16.P₁ x = 7/54) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      let y := load (Cut16.move U x)
      CPair.Diagonal y ∧ CPair.occ y = Attack91.spectrum x ∧ 0 ≤ excess (shrink y) ∧
      972*Paper16.P₂ x + 27*excess (shrink y) + 27/10*vectorError y ≤
        89 + 9/10*(8/3-Attack91.L₄ x)^2 + 6*(8/3-Attack91.L₄ x) +
        72*(mass first y 0-1/2)^2 + 36*mass first y 0*(mass first y 1-mass first y 3) := by
  obtain ⟨U,hu,hx,n,e,_,_,tr2,w,g,l⟩ := Attack91.frame x unit
  refine ⟨U,hu,g,e,excess_nonneg _ (shrink_grade hx),?_⟩
  have r := price _ hx n (by rw [tr2,p]; norm_num)
  rw [w,l] at r
  linarith only [r,Attack91.score x unit p]

end Orbit89
#check Orbit89.excess_nonneg
#print axioms Orbit89.excess_nonneg
#check Orbit89.shrink_first
#print axioms Orbit89.shrink_first
#check Orbit89.shrink_last
#print axioms Orbit89.shrink_last
#check Orbit89.spread_exact
#print axioms Orbit89.spread_exact
#check Orbit89.price
#print axioms Orbit89.price
#check Orbit89.price_frame
#print axioms Orbit89.price_frame
