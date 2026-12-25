import Seven.SpecCut
import Affine.Raise

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Attack91
open CPair
set_option maxHeartbeats 6500000

theorem raiseFour {w : Form} (hw : Alt w) {X : Space} (hx : grade 4 X) :
    ‖make w X‖^2 ≤ 9/5 * wt w * ‖X‖^2 := by
  let y := kill w X
  let z := kill w y
  have gy : grade 2 y := level2 w hx
  have gz : grade 0 z := level2 w gy
  have up4 := commute_energy hw X
  have up2 := commute_energy hw y
  have g4 := gap_sum w hx 4
  have g2 := gap_sum w gy 5
  have n4 : 0 ≤ ∑ i, gap w X 4 i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have n2 : 0 ≤ ∑ i, gap w y 5 i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  norm_num at g4 g2
  have wn : 0 ≤ wt w := by unfold wt; positivity
  have k : ‖z‖^2 ≤ wt w * ‖y‖^2 := by
    rcases (sq_nonneg ‖z‖).eq_or_lt with h|h
    · rw [← h];exact mul_nonneg wn (sq_nonneg _)
    apply le_of_mul_le_mul_left _ h
    linarith only [show (‖z‖^2)^2 ≤ ‖make w z‖^2 * ‖y‖^2 from raise_cs w y,
      mul_le_mul_of_nonneg_right (no_pair hw gz) (sq_nonneg ‖y‖)]
  have l : ‖make w y‖^2 ≤ 8/5 * wt w * ‖y‖^2 := by linarith only [up2,g2,n2,k]
  have u : ‖y‖^2 ≤ 8/5 * wt w * ‖X‖^2 := by
    rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
    · rw [← h];positivity
    apply le_of_mul_le_mul_left _ h
    linarith only [show (‖y‖^2)^2 ≤ ‖make w y‖^2 * ‖X‖^2 from raise_cs w X,
      mul_le_mul_of_nonneg_right l (sq_nonneg ‖X‖)]
  linarith only [up4,n4,g4,u]

def light (x : Input) (b : ℝ) : Space :=
  WithLp.toLp 2 fun A => if occSum x A ≤ b then load x A else 0

def raised (x : Input) (b : ℝ) : Space :=
  make (polar (load x)) (light x b)

theorem raisedNorm (x : Input) (b : ℝ) :
    (∑ A : Finset Orb, ‖raised x b Aᶜ‖^2) ≤ 9/5*W x*‖light x b‖^2 := by
  have hx : grade 4 (light x b) := by
    intro A a
    simp [light,load_grade x A a]
  have wt' : wt (polar (load x)) = W x := by
    rw [wedgeWeight]
    simp only [wt,polar,Complex.norm_conj]
  have q := raiseFour (polar_alt (load x)) hx
  rw [wt'] at q
  let e : Finset Orb ≃ Finset Orb := ⟨fun A => Aᶜ,fun A => Aᶜ,compl_compl,compl_compl⟩
  have id : (∑ A : Finset Orb, ‖raised x b Aᶜ‖^2) = ‖raised x b‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e (fun A => ‖raised x b A‖^2)
  rw [id];exact q

theorem raisedMatch (x : Input) (n : N x = 1) (w : 31/27 ≤ W x)
    (b : ℝ) (A : Finset Orb) (a : A.card = 4) (hi : 4-7/90-b ≤ occSum x A) :
    gradient6 x Aᶜ = raised x b Aᶜ := by
  have same (B : Finset Orb) (s : B ⊆ Aᶜ) : load x B = light x b B := by
    by_cases card : B.card = 4
    · have h : (Aᶜ \ B).card = 2 := by
        rw [Finset.card_sdiff_of_subset s,Finset.card_compl,a,card]; rfl
      have total : occSum x A + occSum x Aᶜ = 4 :=
        (Finset.sum_add_sum_compl A (t x)).trans (massTrace x n)
      have lo : ∑ i ∈ Aᶜ \ B, (7/180 : ℝ) ≤ ∑ i ∈ Aᶜ \ B, t x i :=
        Finset.sum_le_sum (fun i _ => (uniform_floor x n w i).1.le)
      rw [Finset.sum_const,h,nsmul_eq_mul,Nat.cast_ofNat] at lo
      have split : (∑ i ∈ Aᶜ \ B, t x i) + occSum x B = occSum x Aᶜ :=
        Finset.sum_sdiff s
      have u : occSum x B ≤ b := by linarith only [lo,split,total,hi]
      simp [light,u]
    simp [light,load_grade x B card]
  have eq (i j : Orb) : put i (put j (load x)) Aᶜ = put i (put j (light x b)) Aᶜ := by
    rw [put_at,put_at,put_at,put_at,same _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
  simp only [gradient6,raised,make,ups,map_sum,map_smul,PiLp.smul_apply,eval_sum,eq]

end Seven
#check Seven.raiseFour
#print axioms Seven.raiseFour
#check Seven.raisedNorm
#print axioms Seven.raisedNorm
#check Seven.raisedMatch
#print axioms Seven.raisedMatch
