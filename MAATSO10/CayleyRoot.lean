import MAATSO10.ThresholdLaw
/-! An isolated algebraic root for the exact onset on the signed Cayley ray.
The interval endpoints below are rationals. No root finder is trusted. -/
noncomputable section
namespace MAAT.Benchmark.Ray
set_option maxHeartbeats 1500000

def X (t : ℝ) : Four := (-t) • phi
def A : ℝ := 588*(1+a)
def B : ℝ := 168*b
def v (t : ℝ) := A*t^4 - B*t^3 - 84*t^2 + 3
def d (t : ℝ) := (254016+112*A)*t^6 - 112*B*t^5 - 9408*t^4 + 336*t^2
def q (t : ℝ) := -288*v t/d t
/-- Derivatives divided by the common radial factor t. -/
def dv (t : ℝ) := 4*A*t^2-3*B*t-168
def dd (t : ℝ) := 6*(254016+112*A)*t^4-560*B*t^3-37632*t^2+672
def eqn (t : ℝ) := dv t*d t - v t*dd t

theorem data (t : ℝ) : N (X t) = 14*t^2 ∧ P (X t) = 588*t^4 ∧ C (X t) = -168*t^3 := by
  simp only [X,N_scale,P_scale,C_scale,phi_data.1,phi_data.2.2.2,phi_data.2.1]
  constructor
  · ring
  constructor <;> ring

theorem restrict_bare (t : ℝ) : bare (X t) = v t := by
  obtain ⟨hn,hp,hc⟩ := data t
  rw [bare,V,hn,hp,hc,v,A,B]; ring

theorem restrict_slope (t : ℝ) : slope (X t) = d t := by
  rw [slope,(data t).1,(data t).2.2,restrict_bare,d,v]; ring

theorem restrict_need (t : ℝ) : need (X t) = q t := by
  rw [need,restrict_slope,restrict_bare,q]

def left : ℝ := 0.25808139045131233211842875
def right : ℝ := 0.25808139045131233211842876
def lo : ℝ := 0.76453729957994237228
def hi : ℝ := 0.76453729957994237229
def Root (t : ℝ) := t ∈ Set.Icc left right ∧ eqn t = 0

theorem exists_root : ∃ t, Root t := by
  have hc : Continuous eqn := by unfold eqn dv dd v d; fun_prop
  have h := intermediate_value_Icc (show left ≤ right by norm_num [left,right]) hc.continuousOn
  have h0 : (0:ℝ) ∈ Set.Icc (eqn left) (eqn right) := by
    constructor <;> norm_num [eqn,dv,dd,v,d,left,right,A,B,a,b]
  obtain ⟨t,ht,he⟩ := h h0
  exact ⟨t,ht,he⟩

noncomputable def root := Classical.choose exists_root
lemma root_spec : Root root := Classical.choose_spec exists_root
def critical := q root

lemma radius {t : ℝ} (ht : Root t) : 1/4 < t ∧ t < 0.26 := by
  exact ⟨lt_of_lt_of_le (by norm_num [left]) ht.1.1,lt_of_le_of_lt ht.1.2 (by norm_num [right])⟩

lemma enclosure {t : ℝ} (h : Root t) :
    0 < d t ∧ lo < q t ∧ q t < hi := by
  have lb : 0 ≤ left := by norm_num [left]
  have lt (i : ℕ) := pow_le_pow_left₀ lb h.1.1 i
  have rt (i : ℕ) := pow_le_pow_left₀ (lb.trans h.1.1) h.1.2 i
  have l2 := lt 2
  have l3 := lt 3
  have l4 := lt 4
  have l5 := lt 5
  have l6 := lt 6
  have r2 := rt 2
  have r3 := rt 3
  have r4 := rt 4
  have r5 := rt 5
  have r6 := rt 6
  norm_num [left,right] at l2 l3 l4 l5 l6 r2 r3 r4 r5 r6
  have hd : 0 < d t := by
    unfold d A B a b
    linarith only [l6,r5,r4,l2]
  refine ⟨hd,(lt_div_iff₀ hd).mpr ?_,(div_lt_iff₀ hd).mpr ?_⟩
  · unfold lo v d A B a b
    linarith only [l2,l3,r4,l5,r6]
  · unfold hi v d A B a b
    linarith only [r2,r3,l4,r5,l6]

theorem critical_bounds : lo < critical ∧ critical < hi := (enclosure root_spec).2

end MAAT.Benchmark.Ray
