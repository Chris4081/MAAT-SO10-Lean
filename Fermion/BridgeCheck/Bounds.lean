import Mathlib.Tactic
noncomputable section
namespace MAAT.Bridge
set_option maxHeartbeats 2800000

def budget (δ o : ℝ) := 2*δ+7*o
def cost (δ b c d : ℝ) := (5/3+δ/2-1.5*b-2.5*d)^2/3+
  4*c*(1/3-c/2+δ/4-b/4-3*d/4)+3.1*(b+d)+0.96*d+
  4*b*(1/3-c/2+δ/4-b/4-3*d/4)+6*c*d

structure Inputs (a b c d e δ V : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  he : 0 ≤ e
  hδ : 0 ≤ δ
  mass : a+b+c+d+e=1
  occ : 4*a+3*b+2*c+d=8/3-δ
  good : 31/27 + V ≤ cost δ b c d
  nonneg : 0 ≤ V
  near : budget δ (b+d) ≤ 0.01

structure Window (a b c d e δ V : ℝ) : Prop where
  lower : 0.284 ≤ c
  upper : c ≤ 0.383
  A : 0.472 ≤ a
  E : 0.14 ≤ e
  E' : e ≤ 0.194
  loss : 2*(c-1/3)^2 + V ≤ 0.95*δ+2.5*(b+d)
  small : V ≤ 0.00475

theorem window {a b c d e δ V : ℝ} (h : Inputs a b c d e δ V) :
    Window a b c d e δ V := by
  obtain ⟨ha,hb,hc,hd,he,hδ,mass,occ,good,hv,near⟩ := h
  unfold cost at good
  unfold budget at near
  have E : e=1/3-c/2+δ/4-b/4-3*d/4 := by linarith only [mass,occ]
  have A : a=2/3-c/2-δ/4-3*b/4-d/4 := by linarith only [mass,occ]
  rw [← E] at good
  have cu : c ≤ 0.67 := by linarith only [E,near,hb,hd,he]
  have err : (δ/2-1.5*b-2.5*d)^2 ≤ 0.012*(δ+b+d) := by
    have u := mul_nonneg (show 0 ≤ 0.004-(δ/2-1.5*b-2.5*d) by linarith only [near,hb,hd]) hδ
    have v := mul_nonneg (show 0 ≤ 0.004+(δ/2-1.5*b-2.5*d) by linarith only [near,hδ,hb,hd]) hb
    have w := mul_nonneg (show 0 ≤ 0.004+(δ/2-1.5*b-2.5*d) by linarith only [near,hδ,hb,hd]) hd
    linarith only [u,v,w,hδ,hb,hd]
  have eb : 4*b*e ≤ 1.34*b-2*b*c := by
    linarith only [mul_le_mul_of_nonneg_left (show 4*e ≤ 1.34-2*c by
      linarith only [E,near,hb,hd]) hb]
  have ec : 4*c*e = 2/9-2*(c-1/3)^2 + c*δ-c*b-3*c*d := by rw [E];ring
  have all : 2*(c-1/3)^2+V ≤ (5/9+0.004+c)*δ+
      (3.1-5/3+1.34+0.004-3*c)*b+(3.1-25/9+0.96+0.004+3*c)*d := by
    linarith only [err,eb,ec,good]
  have coarse : 2*(c-1/3)^2 ≤ 0.0062 := by
    linarith only [all,near,hv,hδ,hb,hd,mul_nonneg hc hb,
      mul_le_mul_of_nonneg_right cu hδ,mul_le_mul_of_nonneg_right cu hd]
  have cu1 : c ≤ 0.39 := by
    by_contra! p
    linarith only [coarse,p,sq_nonneg (c-0.39)]
  have l : 2*(c-1/3)^2 + V ≤ 0.95*δ+2.5*(b+d) := by
    have cl : 0.27 ≤ c := by
      by_contra! p
      linarith only [coarse,p,sq_nonneg (c-0.27)]
    linarith only [all,hδ,hb,hd,mul_le_mul_of_nonneg_right cl hb,
      mul_le_mul_of_nonneg_right cu1 hδ,mul_le_mul_of_nonneg_right cu1 hd]
  have bound : 2*(c-1/3)^2+V ≤ 0.00475 := by linarith only [near,l,hb,hd]
  have lo : 0.284 ≤ c := by
    by_contra! p
    linarith only [bound,hv,p,sq_nonneg (c-0.284)]
  have hi : c ≤ 0.383 := by
    by_contra! p
    linarith only [bound,hv,p,sq_nonneg (c-0.383)]
  exact ⟨lo,hi,by linarith only [A,hi,near,hb,hd],by linarith only [E,hi,near,hb,hδ,hd],
    by linarith only [E,lo,near,hb,hd],l,by linarith only [bound,sq_nonneg (c-1/3)]⟩
end MAAT.Bridge
#print axioms MAAT.Bridge.window
