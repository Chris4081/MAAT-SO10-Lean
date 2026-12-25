import Better.ProjectAux
import Orbit89.Variable

/- Project the weighted square onto the Yang line using the mean of the ten
   pair amplitudes. Both the line and the distance live in the Fock space. -/
noncomputable section
namespace Better
open Purity16 CPair Finset YangOrbit Orbit89
set_option maxHeartbeats 13000000

def center (d : Fin 5 → ℝ) : ℝ := ((∑ i, d i)^2 - ∑ i, d i^2)/10

theorem projection_identity (d : Fin 5 → ℝ) (hw : Alt (weighted d)) :
    let S := ∑ i, d i^2
    let H := ∑ i, d i
    let T := weightedSquare d
    ‖T - representative (center d)‖^2 + (8/5*S^2 - ‖T‖^2) =
      (5*S-H^2)*(3*S+H^2)/10 := by
  dsimp only
  rw [weighted_dist d hw,weighted_deficit d hw]
  simp [center,Fin.sum_univ_succ,leftEdge,rightEdge]
  ring

theorem projection_bound (d : Fin 5 → ℝ) (hw : Alt (weighted d)) (nd : ∀ i, 0 ≤ d i) :
    let S := ∑ i, d i^2
    let T := weightedSquare d
    ‖T - representative (center d)‖^2 ≤ 6*(8/5*S^2 - ‖T‖^2) := by
  have aux := projection_quartic d nd
  have id := projection_identity d hw
  dsimp only at id aux ⊢
  rw [weighted_deficit d hw] at id ⊢
  have p : 2*∑ i, (d i^2 - (∑ j, d j^2)/5)^2 =
      2*(∑ i, d i^4)-2/5*(∑ i, d i^2)^2 := by
    simp [Fin.sum_univ_succ]; ring
  linarith only [id,aux,p]

theorem distance_of_projection (x : Space) (d : Fin 5 → ℝ) (c : ℂ)
    (k : ℝ) (hk : 0 < k)
    (h : ‖weightedSquare d - representative (center d)‖^2 ≤
      k*(8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2)) :
    let S := ∑ i, d i^2
    let T := make (weighted d) (make (weighted d) vac)
    ∃ a : ℂ, ‖x - representative a‖^2 ≤
      (k+1)*(‖x - c • T‖^2 + ‖c‖^2*(8/5*S^2 - ‖T‖^2)) := by
  intro S T
  let r : ℂ := center d
  let Y := representative r
  have eq : representative (c*r) = c • Y := by
    ext s : 1
    change (if s ∈ blades then c*r else 0) = c * (if s ∈ blades then r else 0)
    split <;> simp
  refine ⟨c*r,?_⟩
  rw [eq]
  change ‖T-Y‖^2 ≤ k*(8/5*S^2 - ‖T‖^2) at h
  have b := mul_le_mul_of_nonneg_left h (sq_nonneg ‖c‖)
  have f := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x (c • T) (c • Y)) 2
  rw [← smul_sub,norm_smul] at f
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_left f hk.le,
    mul_le_mul_of_nonneg_left b (show 0 ≤ k+1 by positivity),
    sq_nonneg (k*‖x-c • T‖-‖c‖*‖T-Y‖)]

theorem flat_distance (x : Space) (d : Fin 5 → ℝ) (hw : Alt (weighted d))
    (nd : ∀ i, 0 ≤ d i) (c : ℂ) :
    let S := ∑ i, d i^2
    let T := make (weighted d) (make (weighted d) vac)
    ∃ a : ℂ, ‖x - YangOrbit.representative a‖^2 ≤
      7*(‖x - c • T‖^2 + ‖c‖^2*(8/5*S^2 - ‖T‖^2)) := by
  simpa only [show (6:ℝ)+1=7 by norm_num] using
    distance_of_projection x d c 6 (by norm_num) (projection_bound d hw nd)


theorem projection_small (d : Fin 5 → ℝ) (hw : Alt (weighted d)) (nd : ∀ i, 0 ≤ d i)
    (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : 10*b*(4+a^2)^2 ≤ 16*(1-a^2)^2)
    (h : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ b*(∑ i, d i^2)^2) :
    ‖weightedSquare d - representative (center d)‖^2 ≤
      (6/(1+a)^2)*(8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image univ d univ_nonempty
  let v := d j
  let x := fun i => d i-v
  let m := (∑ i, x i)/4
  let A := ∑ i, x i^2
  let S := ∑ i, d i^2
  let P := ∑ i, d i^4
  let H := ∑ i, d i
  let D := 8/5*S^2 - ‖weightedSquare d‖^2
  have hv : 0 ≤ v := nd _
  have hx : ∀ i, 0 ≤ x i := fun i => sub_nonneg.mpr (hj i (mem_univ i))
  have hm : 0 ≤ m := div_nonneg (sum_nonneg fun i _ => hx i) (by norm_num)
  have xj : x j = 0 := sub_self _
  have av : 4*m^2 ≤ A := by
    have q : (x j-m)^2 ≤ ∑ i, (x i-m)^2 :=
      single_le_sum (f:=fun i => (x i-m)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [xj] at q
    simp [m,A,Fin.sum_univ_succ] at q ⊢
    linarith only [q]
  have se : 5*v^2+8*m*v+A = S := by simp [S,A,m,x,Fin.sum_univ_succ]; ring
  have he : 5*v+4*m = H := by simp [H,m,x,Fin.sum_univ_succ]; ring
  have de : D = 2*P-2/5*S^2 := by
    unfold D S
    rw [weighted_deficit d hw]
    simp [P,Fin.sum_univ_succ]; ring
  have dn : 0 ≤ D := by
    unfold D S
    rw [weighted_deficit d hw]
    positivity
  have lo : (S-5*v^2)^2 ≤ 10*D := by
    let l := (S-v^2)/4
    have q : (d j^2-l)^2 ≤ ∑ i, (d i^2-l)^2 :=
      single_le_sum (f:=fun i => (d i^2-l)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    have q' : (v^2-l)^2 ≤ P-2*l*S+5*l^2 := by
      apply q.trans_eq
      simp [S,P,Fin.sum_univ_succ]; ring
    unfold l at q'
    linarith only [de,q']
  have rat := ratio_from_deficit v m S a b D hv ha ha' hab h lo (by linarith only [av,se])
  have id : ‖weightedSquare d - representative (center d)‖^2 + D =
      (5*S-H^2)*(3*S+H^2)/10 := projection_identity d hw
  change _ ≤ (6/(1+a)^2)*D
  rcases hm.eq_or_lt with hz|pos
  · have ez : ∀ i, x i = 0 := by
      intro i
      have q : x i ≤ ∑ k, x k := single_le_sum (f:=x) (fun k _ => hx k) (mem_univ i)
      unfold m at hz
      exact le_antisymm (by linarith only [q,hz]) (hx i)
    have az : A = 0 := by simp [A,ez]
    rw [← se,← he,← hz,az] at id
    have nn := mul_nonneg (show 0 ≤ 6/(1+a)^2 by positivity) dn
    linarith only [id,dn,nn]
  have pe : (∑ i, (x i+v)^4) = P := by simp [x,P]
  have f := shifted_moments x v hx hv pos
  rw [pe] at f
  have k := scalar_moments m v A P pos hv av f
  dsimp only at k
  rw [se,he,← de,← id] at k
  have rat' : (m+v)^2 ≤ (m+2*v)^2/(1+a)^2 := by
    rw [le_div_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [rat]) 2
  apply le_of_mul_le_mul_left _ (show 0 < (m+2*v)^2 by positivity)
  have u := mul_le_mul_of_nonneg_right rat' dn
  rw [div_eq_mul_inv] at u ⊢
  linarith only [k,u]

theorem flat_distance_small (x : Space) (d : Fin 5 → ℝ) (hw : Alt (weighted d))
    (nd : ∀ i, 0 ≤ d i) (c : ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : 10*b*(4+a^2)^2 ≤ 16*(1-a^2)^2)
    (h : 8/5*(∑ i, d i^2)^2 - ‖weightedSquare d‖^2 ≤ b*(∑ i, d i^2)^2) :
    let S := ∑ i, d i^2
    let T := make (weighted d) (make (weighted d) vac)
    ∃ r : ℂ, ‖x - representative r‖^2 ≤
      (6/(1+a)^2+1)*(‖x - c • T‖^2 + ‖c‖^2*(8/5*S^2 - ‖T‖^2)) := by
  exact distance_of_projection x d c (6/(1+a)^2) (by positivity)
    (projection_small d hw nd a b ha ha' hab h)


/- An exact obstruction to improving the unrestricted coefficient.
   The test x is displaced away from the Yang line by one sixth of the
   residual of the square with strengths (1,1,1,1,0). -/
theorem flat_distance_optimal (C : ℝ)
    (bound : ∀ (x : Space) (d : Fin 5 → ℝ), Alt (weighted d) → (∀ i, 0 ≤ d i) →
      ∀ c : ℂ, let S := ∑ i, d i^2
               let T := make (weighted d) (make (weighted d) vac)
               ∃ a : ℂ, ‖x - representative a‖^2 ≤
                 C*(‖x - c • T‖^2 + ‖c‖^2*(8/5*S^2 - ‖T‖^2))) :
    7 ≤ C := by
  let d : Fin 5 → ℝ := ![1,1,1,1,0]
  have hw := weighted_alt d
  have nd : ∀ i, 0 ≤ d i := by intro i; fin_cases i <;> norm_num [d]
  have h2 : d 2 = 1 := rfl
  have h3 : d 3 = 1 := rfl
  have h4 : d 4 = 0 := rfl
  let T := weightedSquare d
  let Y := representative ((6/5:ℝ):ℂ)
  let x := T + ((1/6:ℝ):ℂ) • (T-Y)
  have lower (z : ℂ) : 48/5 ≤ ‖T-representative z‖^2 := by
    have e : ‖T-representative (z.re:ℂ)‖^2 ≤ ‖T-representative z‖^2 := by
      have spread : univ.image PairLift.blade = blades := by decide +kernel
      have inside : ∀ i, PairLift.blade i ∈ blades := by decide +kernel
      unfold T
      rw [weighted_dist d hw,EuclideanSpace.norm_sq_eq]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ blades)
        (fun _ _ _ => sq_nonneg _))
      rw [← spread,sum_image PairLift.inj.injOn]
      refine sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply,weighted_on d hw,show representative z (PairLift.blade i) = z
        from if_pos (inside i),Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub]
      nlinarith only [sq_nonneg z.im]
    apply le_trans _ e
    unfold T
    rw [weighted_dist d hw]
    simp [Fin.sum_univ_succ,leftEdge,rightEdge]
    norm_num [h2,h3,h4,d]
    linarith only [sq_nonneg (z.re-6/5)]
  obtain ⟨a,h⟩ := bound x d hw nd 1
  let z := (6*a+6/5)/7
  have id : x - representative a = ((7/6:ℝ):ℂ) • (T-representative z) := by
    ext s : 1
    simp [x,Y,YangOrbit.representative,z]
    split <;> ring
  have ht : ‖T-Y‖^2 = 48/5 := by
    unfold T Y
    rw [weighted_dist d hw]
    simp [Fin.sum_univ_succ,leftEdge,rightEdge]
    norm_num [h2,h3,h4,d]
  have defic : 8/5*(∑ i, d i^2)^2 - ‖T‖^2 = 8/5 := by
    unfold T
    rw [weighted_deficit d hw]
    norm_num [Fin.sum_univ_succ,d]
  change ‖x-representative a‖^2 ≤ C*(‖x-(1:ℂ) • T‖^2 + ‖(1:ℂ)‖^2 *
    (8/5*(∑ i, d i^2)^2 - ‖T‖^2)) at h
  rw [id,one_smul,show x-T = ((1/6:ℝ):ℂ) • (T-Y) from add_sub_cancel_left _ _,
    norm_smul,norm_smul,mul_pow,mul_pow,ht,defic] at h
  norm_num [Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,lower z]

end Better
#check Better.projection_identity
#print axioms Better.projection_identity
#check Better.projection_bound
#print axioms Better.projection_bound
#check Better.distance_of_projection
#print axioms Better.distance_of_projection
#check Better.flat_distance
#print axioms Better.flat_distance
#check Better.projection_small
#print axioms Better.projection_small
#check Better.flat_distance_small
#print axioms Better.flat_distance_small
#check Better.flat_distance_optimal
#print axioms Better.flat_distance_optimal
