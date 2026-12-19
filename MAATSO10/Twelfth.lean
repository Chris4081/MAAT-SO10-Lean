import MAATSO10.FourSector

/-! Transfer of all six supplied scalar lemmas to the 210-component model. -/
noncomputable section
namespace MAAT.Fock.Cut
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail
set_option maxHeartbeats 2600000

lemma young2 (x y : Space) : en (x+y) ≤ 1.5*en x + 3*en y := by
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Pi.add_apply]
  linarith only [sq_nonneg (x s-2*y s)]

lemma pair_energy (x y : Space) : en (x+y) = en x + 2*br x y + en y := by
  simp only [en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.add_apply]; ring

lemma rest_cap (X : Four) : 5*en (oct0 X) ≤ 9*N X^2 := by
  rw [oct_norm]
  exact Eleventh.rest _ _ _ (defect_cap X) (wedge_three_quarters X)

def first (n h u : ℝ) := 6*(n-u)*(h-u)+5.4*u^2
def second (n h u b : ℝ) := 2*(n-u)*h+5.4*u^2+(3.6*h-(n-u)-3.6*b)*b

theorem cuts (X : Four) :
    wedgeSq X ≤ first (N X) (H X) (N (U X)) ∧
    wedgeSq X ≤ second (N X) (H X) (N (U X)) (massAt X 1) := by
  obtain ⟨ht,hu,hh,hd⟩ := totals X
  obtain ⟨h0,h1,h2⟩ := energy X
  have ha := young2 (J2 X + G2 X) (oct0 (U X))
  have hs : oct0 X = (J2 X + G2 X) + oct0 (U X) := by rw [expansion,restY]; abel
  rw [← hs,oct_norm,h2] at ha
  have ht2 : massAt X 0 = N X - N (U X) := by linarith only [ht]
  unfold first second
  rw [← ht2]
  refine Twelfth.cuts _ _ _ (massAt X 3) (massAt X 4) _ _ _ (en (J2 X)/4)
    (en (K X)) (br (J2 X) (K X)/2) (en (oct0 (U X))) (en (G2 X)/4)
    (nn _) (nn _) (nn _) (nn _) (nn _) hu hd ?_ (rest_cap _) ?_ (en_pos _) (rest_cap _) ?_ ?_ ?_
  · unfold massAt J2
    linarith only [by_head X (block X 2)]
  · linarith only [br_cs (J2 X) (K X)]
  · have hb := by_head X (high X)
    rw [hh] at hb
    change en (mix (block X 0) (high X))/4 ≤ N (block X 0)*(massAt X 3 + massAt X 4)
    linarith only [hb]
  · linarith only [ha]
  · rw [pair_energy] at h0
    linarith only [h0,h1,young2 (G2 X) (restY X)]

lemma available (X : Four) :
    N (U X) ≤ H X ∧ 2*N (U X) - H X ≤ massAt X 1 ∧ H X ≤ 4*N (U X) - 3*massAt X 1 := by
  obtain ⟨_,hu,_,hh⟩ := totals X
  have h (i) : 0 ≤ massAt X i := nn _
  constructor
  · linarith only [hu,hh,h 2,h 3,h 4]
  constructor <;> linarith only [hu,hh,h 2,h 3,h 4]

theorem tight (X : Four) (h : H X ≤ 0.288*N X) : wedgeSq X ≤ 0.67122*(N X)^2 :=
  Twelfth.tight _ _ _ _ (massAt X 1) _ (nn X) (nn _) (nn _) (available X).1 rfl h
    (cuts X).1 (cuts X).2

theorem region (X : Four) (h : H X ≤ 0.295*N X) : wedgeSq X ≤ 0.70524*(N X)^2 :=
  Twelfth.region _ _ _ _ (massAt X 1) _ (nn X) (nn _) (nn _) (available X).1 rfl h
    (cuts X).1 (cuts X).2

theorem threshold (X : Four) (hn : N X = 1) (hd : D X = 1.499252)
    (h : H X ≤ 0.288*N X) : 2.327284 ≤ P X ∧ 2.322*(N X)^2 < P X :=
  Twelfth.threshold _ _ _ _ hn hd (exterior_identity X) (tight X h)

theorem challenge (X : Four) (hn : N X = 1) (h : H X = 4*0.072) :
    wedgeSq X < 0.71 := Twelfth.challenge _ _ _ hn h (region X)

end MAAT.Fock.Cut
