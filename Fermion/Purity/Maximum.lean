import Purity.Witness
noncomputable section
namespace MAAT.Fermion
open MAAT.Sample

def feasible (r : ℝ) : Set Four := {x | N x=1 ∧ p₁ x=r}
def rangeAt (r : ℝ) : Set ℝ := p₂ '' feasible r

theorem attained (r : ℝ) (hne : (feasible r).Nonempty) :
    ∃ m : ℝ, IsGreatest (rangeAt r) m := by
  have hc : IsCompact (feasible r) := by
    have d : Continuous D := (poly_smooth degreeD).continuous
    have h : feasible r = {x | N x=1} ∩ {x | D x=4-16*r} := by
      ext x
      change (N x=1 ∧ p₁ x=r) ↔ (N x=1 ∧ D x=4-16*r)
      constructor
      · rintro ⟨a,b⟩
        exact ⟨a,by rw [(identities x a).1,b]⟩
      · rintro ⟨a,b⟩
        exact ⟨a,by linarith only [b,(identities x a).1]⟩
    rw [h]
    exact (compact_sphere 1).inter_right (isClosed_eq d continuous_const)
  obtain ⟨x,hx,max⟩ := hc.exists_isMinOn hne (smoothP 1).continuous.continuousOn
  have conv (y : Four) (hy : y ∈ feasible r) : P y=6-36*p₂ y := by
    rw [P,show N y=1 from hy.1,show 36*p₂ y = _ from (purities y).2]; ring
  refine ⟨p₂ x,⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  linarith only [conv x hx,conv y hy,show P x ≤ P y from max hy]

theorem whole_interval (r : ℝ) (l : 1/10 ≤ r) (h : r ≤ 1/4) :
    (feasible r).Nonempty := by
  let f := fun s : ℝ => 1/10+3/20*((1-s^2)/(1+9*s^2))^2
  have hc : Continuous f := by unfold f; fun_prop (disch := intros; positivity)
  have incl := intermediate_value_Icc' (a:=0) (b:=1) (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn
  have hr : r ∈ Set.Icc (f 1) (f 0) := by
    norm_num [Set.mem_Icc,f]
    exact ⟨l,h⟩
  obtain ⟨s,_,hs⟩ := incl hr
  exact ⟨signed s,(signed_data s).1,(signed_data s).2.2.1.trans hs⟩

theorem interior_maximum (r : ℝ) (l : 1/10 < r) (h : r < 1/4) :
    ∃ m : ℝ, IsGreatest (rangeAt r) m ∧ m < (1+20*r)/36 := by
  obtain ⟨m,hm⟩ := attained r (whole_interval r l.le h.le)
  refine ⟨m,hm,?_⟩
  obtain ⟨x,hx,rfl⟩ := hm.1
  obtain ⟨n,e⟩ := hx
  rw [← e] at l h ⊢
  linarith only [interior n l h]

theorem real_bracket :
    ∃ m : ℝ, IsGreatest (rangeAt (7/54)) m ∧ 89/972 ≤ m ∧ m < 97/972 := by
  obtain ⟨m,hm,u⟩ := interior_maximum (7/54) (by norm_num) (by norm_num)
  exact ⟨m,hm,hm.2 ⟨signed (1/3),⟨examples.1,examples.2.2.2.1⟩,examples.2.2.2.2.2.1⟩,
    by linarith only [u]⟩

theorem least_affine (a b : ℝ)
    (h : ∀ x : Four, N x=1 → p₂ x ≤ a+b*p₁ x)
    (r : ℝ) (l : 1/10 ≤ r) (u : r ≤ 1/4) : (1+20*r)/36 ≤ a+b*r := by
  have e (s : ℝ) := h (signed s) (signed_data s).1
  have lo : 1/12 ≤ a + b*(1/10) := by
    have c := e 1
    obtain ⟨_,_,p,q⟩ := signed_data 1
    norm_num at p q
    rw [p] at c
    linarith only [c,p,q]
  have hi : 1/6 ≤ a + b*(1/4) := by
    have c := e 0
    obtain ⟨_,_,p,q⟩ := signed_data 0
    norm_num at p q
    rw [p] at c
    linarith only [c,p,q]
  linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr u),
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr l)]

theorem full_reduction (x : Four) (n : N x = 1) (h : p₁ x=7/54) :
    (p₂ x ≤ 89/972 ↔ wedgeSq x ≤ 31/27) ∧ (p₂ x = 89/972 ↔ wedgeSq x = 31/27) :=
  Purity89.purity _ _ _ h (identities x n).2

end MAAT.Fermion
