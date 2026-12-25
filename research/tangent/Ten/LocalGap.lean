import Ten.UpperGap
import Global.Mixed

/- The same two-form controls both contractions. The i-th derivative of
   kill loses its i-th row and column. The inner product in the local gap
   sees only the part of y without i. Both projections are kept. -/
noncomputable section
namespace Ten
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6300000

def killed (x : Input) := CPair.kill (CPair.polar (load x)) (load x)
def localCost (x : Input) (i : Orb) := CPair.gap (CPair.polar (load x)) (load x) 4 i
def contracted (x : Input) (i : Orb) := CPair.dn (CPair.polar (load x)) i (take i (load x))

theorem killThree {z : CPair.Form} (hz : CPair.Alt z) {X : Space} (hx : grade 3 X) :
    ‖CPair.kill z X‖^2 ≤ CPair.wt z * ‖X‖^2 := by
  let y := CPair.kill z X
  have a : ‖CPair.make z y‖^2 ≤ CPair.wt z * ‖y‖^2 := by
    have e := CPair.commute_energy hz y
    rw [CPair.twice _ (CPair.down2 z hx),norm_zero] at e
    linarith only [e,Finset.sum_nonneg (s:=Finset.univ) fun j _ => sq_nonneg ‖CPair.dn z j y‖]
  change ‖y‖^2 ≤ _
  rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
  · rw [← h];unfold CPair.wt;positivity
  have c := CPair.raise_cs z X
  apply le_of_mul_le_mul_left _ h
  change (‖y‖^2)^2 ≤ ‖CPair.make z y‖^2 * ‖X‖^2 at c
  linarith only [c,mul_le_mul_of_nonneg_right a (sq_nonneg ‖X‖)]

theorem killCut (x : Input) (i : Orb) :
    take i (killed x) = CPair.kill (CPair.test (load x) i) (take i (load x)) := by
  have ax : take i (take i (load x)) = 0 := by ext A : 1;simp [take_at]
  have z (j : Orb) : take i (take j (take i (load x))) = 0 := by
    rw [take_take i j,ax,map_zero,neg_zero]
  unfold killed
  rw [←CPair.kill_take]
  simp only [CPair.kill,CPair.dns]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases a : j=i
  · subst j
    simp [ax]
  by_cases b : k=i
  · subst k
    simp [z]
  simp only [CPair.test,if_neg (not_or.mpr ⟨a,b⟩),CPair.polar]

theorem killedOcc (x : Input) (i : Orb) : CPair.occ (killed x) i ≤ w x i * t x i := by
  rw [CPair.occ,killCut]
  exact killThree (CPair.alt_test (load x) i) (CPair.down (load_grade x) i)

theorem contractCut (x : Input) (i : Orb) :
    contracted x i = -take i (CPair.dn (CPair.polar (load x)) i (load x)) := by
  simp only [contracted,CPair.dns,map_sum,map_smul,take_take i,smul_neg,Finset.sum_neg_distrib,
    neg_neg]

theorem contractNorm (x : Input) (eq : ∑ i, t x i ^ 2 = S x) (i : Orb) :
    ‖contracted x i‖^2 ≤ min (rowFirst x i) (t x i * (W x - w x i)) := by
  let z := CPair.polar (load x)
  let d := CPair.dn z i (load x)
  refine le_min ?_ ?_
  · rw [contractCut,norm_neg,←downMoment x eq i]
    exact sub_nonneg.mp ((CPair.putnorm d i) ▸ sq_nonneg _)
  · have row : ‖CPair.row z i‖^2 = W x - w x i := by
      rw [EuclideanSpace.norm_sq_eq,←missing_row]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖conj (CPair.coeff (load x) i j)‖^2 = _
      rw [Complex.norm_conj,missing]
    rw [mul_comm,←row]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (pyth (CPair.row z i) (take i (load x)))

theorem localYoung (x : Input) (eq : ∑ i, t x i ^ 2 = S x) (i : Orb)
    (a : ℝ) (ha : 0 ≤ a) :
    16*a*rowFirst x i - 16*‖contracted x i‖^2 +
      a*(1-a)*(‖killed x‖^2-CPair.occ (killed x) i) ≤ a*localCost x i := by
  let y := killed x
  let e := contracted x i
  have z : take i e = 0 := by
    unfold e
    rw [contractCut,map_neg]
    have zz (u : Space) : take i (take i u) = 0 := by ext A : 1;simp [take_at]
    rw [zz,neg_zero]
  have keep : ⟪e,y⟫_ℂ = ⟪put i e,put i y⟫_ℂ := by
    rw [CPair.right,car',if_pos rfl,z,map_zero,sub_zero]
  have en : ‖put i e‖^2 = ‖e‖^2 := by rw [CPair.putnorm,CPair.occ,z,norm_zero];ring
  have c : (⟪e,y⟫_ℂ).re ≤ ‖put i e‖ * ‖put i y‖ := by
    rw [keep]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have f : 8*a*(⟪e,y⟫_ℂ).re ≤ 16*‖e‖^2 + a^2*‖put i y‖^2 := by
    rw [←en]
    linarith only [mul_le_mul_of_nonneg_left c ha,sq_nonneg (4*‖put i e‖-a*‖put i y‖)]
  rw [localCost,CPair.gap_eq,downMoment x eq]
  change 16*a*rowFirst x i - 16*‖e‖^2 + a*(1-a)*(‖y‖^2-CPair.occ y i) ≤
    a*(4^2*rowFirst x i + ‖put i y‖^2 - 2*4*(⟪e,y⟫_ℂ).re)
  rw [←CPair.putnorm]
  linarith only [f]

theorem localGap (x : Input) (p : P₁ x = 7/54) (dg : Diag x) (i : Orb)
    (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    16*a*rowFirst x i - 16*min (rowFirst x i) (t x i * (W x - w x i)) +
      a*(1-a)*(‖killed x‖^2-w x i*t x i) ≤ a*localCost x i := by
  have eq : ∑ i, t x i ^ 2 = S x := by rw [S_purity,p,dg];norm_num
  linarith only [localYoung x eq i a ha,contractNorm x eq i,
    mul_le_mul_of_nonneg_left (killedOcc x i) (mul_nonneg ha (sub_nonneg.mpr hu))]

end Ten
#check Ten.killThree
#print axioms Ten.killThree
#check Ten.killCut
#print axioms Ten.killCut
#check Ten.killedOcc
#print axioms Ten.killedOcc
#check Ten.contractCut
#print axioms Ten.contractCut
#check Ten.contractNorm
#print axioms Ten.contractNorm
#check Ten.localYoung
#print axioms Ten.localYoung
#check Ten.localGap
#print axioms Ten.localGap
