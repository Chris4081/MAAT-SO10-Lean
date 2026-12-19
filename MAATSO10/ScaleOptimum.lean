import MAATSO10.SimpleScale

/-! Exact envelope of the one-parameter family. Compare right-hand sides by
cross multiplication, keeping the possibly vacuous endpoint -1. -/
noncomputable section
namespace MAAT.Cone
open Heavy
set_option maxHeartbeats 2600000

def testScale (D A W t : ℝ) : Prop :=
  4*(1+t)*W ≤ (7-t)*(D-4*(1-t^2)*A)

def bestScale (A t : ℝ) := A*t*(7-t)^2/4
def matchScale (A t : ℝ) := A*(4-t)*(1+t)^2

lemma optimal_gap (A s t : ℝ) :
    (7-t)*(matchScale A s-4*(1-t^2)*A)-4*(1+t)*bestScale A s =
      4*A*(t-s)^2*(7-2*s-t) := by
  unfold matchScale bestScale
  ring

theorem interior_optimum {A s W : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ s) (hu : s ≤ 1) :
    (∀ t, -1 ≤ t → t ≤ 1 → testScale (matchScale A s) A W t) ↔ W ≤ bestScale A s := by
  constructor
  · intro h
    have e := h s (by linarith) hu
    unfold testScale at e
    apply le_of_mul_le_mul_left _ (show 0 < 4*(1+s) by linarith)
    linarith only [e,optimal_gap A s s]
  · intro h t lo hi
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(1+t) by linarith)
    have p : 0 ≤ 4*A*(t-s)^2*(7-2*s-t) := by
      have : 0 ≤ 7-2*s-t := by linarith
      positivity
    unfold testScale
    linarith only [p,m,optimal_gap A s t]

theorem endpoint_optimum {A D W : ℝ} (ha : 0 ≤ A) (hd : 12*A ≤ D) :
    (∀ t, -1 ≤ t → t ≤ 1 → testScale D A W t) ↔ 4*W ≤ 3*D := by
  constructor
  · intro h
    have e := h 1 (by norm_num) le_rfl
    unfold testScale at e
    linarith only [e]
  · intro h t lo hi
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+t by linarith)
    have p : 0 ≤ 4*A*(t-1)^2*(7-2*1-t) := by
      have : 0 ≤ 7-2*(1:ℝ)-t := by linarith
      positivity
    unfold testScale
    linarith only [p,m,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hd)]

theorem match_unique {A : ℝ} (ha : 0 < A) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hlt : s < t) : matchScale A s < matchScale A t := by
  have asq : s^2 ≤ s := by linarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have bsq : t^2 ≤ t := by linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have h : 0 < 7+2*(s+t)-(s^2+s*t+t^2) := by
    linarith only [hs.1,ht.1,asq,bsq,sq_nonneg (s-t)]
  unfold matchScale
  linarith only [mul_pos (mul_pos ha (sub_pos.mpr hlt)) h]

theorem root_exists {A D : ℝ} (ha : 0 < A) (h1 : 4*A ≤ D) (h2 : D ≤ 12*A) :
    ∃! s, s ∈ Set.Icc (0:ℝ) 1 ∧ matchScale A s = D := by
  have hc : Continuous (matchScale A) := by unfold matchScale; fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show D ∈ Set.Icc (matchScale A 0) (matchScale A 1) from by
      unfold matchScale; constructor <;> linarith)
  refine ⟨s,⟨hs,eq⟩,?_⟩
  rintro t ⟨ht,et⟩
  rcases lt_trichotomy t s with h|h|h
  · exact False.elim ((match_unique ha ht hs h).ne (et.trans eq.symm))
  · exact h
  · exact False.elim ((match_unique ha hs ht h).ne (eq.trans et.symm))

theorem challenge_root :
    ∃ s ∈ Set.Icc (0.43677138:ℝ) 0.43677139,
      matchScale (0.56^2*(1-0.56^2)) s = 19/12 := by
  have h : Continuous (matchScale (0.56^2*(1-0.56^2))) := by unfold matchScale; fun_prop
  apply intermediate_value_Icc (by norm_num) h.continuousOn
  constructor <;> norm_num [matchScale]

theorem improved_challenge {X x : Four} (hx : Nearest 1 X x)
    (hn : N X = 1) (hr : dot X x = 0.56) (hd : D X = 19/12) :
    wedgeSq X < 1.012470966 ∧ 2.15419570 < P X ∧
      (|C X| = 2 → 0.004260117 < Vhat 1 0.08355109347883612 0.14786264428575807 3 0.03 X) := by
  have h := cloud_all hx (t:=0.4368) (by norm_num) (by norm_num)
  rw [hr,hn,hd] at h
  have p := exterior_identity X
  rw [hd] at p
  refine ⟨by linarith only [h],by linarith only [h,p],?_⟩
  intro hc
  have a : (C X)^2 = 4 := by rw [← sq_abs,hc]; norm_num
  simp only [Vhat,V,hn,one_pow,mul_one,div_one,a]
  linarith only [h,p,neg_le_abs (C X),hc]

end MAAT.Cone
