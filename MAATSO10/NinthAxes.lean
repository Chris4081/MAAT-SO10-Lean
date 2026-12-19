import MAATSO10.Hyperplane
import MAATSO10.ProjectionFloor
import MAATSO10.NinthScalar

/-! Common spectral data in an ordered eigenbasis. The nearest blade
is used only to bound the two leading partial sums. -/
noncomputable section
namespace MAAT.Cone
open Fock Heavy
open scoped Matrix
set_option maxHeartbeats 2400000

structure AxisData (n R D W : ℝ) (t : Axis → ℝ) : Prop where
  ord : Antitone t
  hi : t 0 ≤ n
  lo : 0 ≤ t 9
  total : t 0+t 1+t 2+t 3+t 4+t 5+t 6+t 7+t 8+t 9 = 4*n
  pur : D = 4*n^2-((t 0)^2+(t 1)^2+(t 2)^2+(t 3)^2+(t 4)^2+(t 5)^2+
    (t 6)^2+(t 7)^2+(t 8)^2+(t 9)^2)
  first3 : t 0+t 1+t 2 ≤ 2*n+R
  first5 : t 0+t 1+t 2+t 3+t 4 ≤ 3*n+R
  cut : 8*W ≤ 4*D+44*t 9*(n-t 9)
  cap : W ≤ 6*t 0*(n-t 0)+(n-t 0)^2
  six : 2*W ≤ 6*(t 6*(n-t 6)+t 7*(n-t 7)+t 8*(n-t 8)+t 9*(n-t 9))
  seven : W ≤ 6*(t 7*(n-t 7)+t 8*(n-t 8)+t 9*(n-t 9))

def AxisProfile (n W : ℝ) (t w : Axis → ℝ) : Prop :=
  (∑ i, w i) = 8*W ∧ ∀ i, 0 ≤ w i ∧ w i ≤ W ∧
    w i ≤ 6*t i*(n-t i) ∧ W-w i ≤ (n-t i)^2

lemma profile (Y : Four) :
    AxisProfile (N Y) (wedgeSq Y) (fun i => T Y i i) (fun i => en (portion Y i)) := by
  refine ⟨portion_mass Y,fun i => ⟨en_pos _,?_,incident Y i,hodge_one Y i⟩⟩
  linarith only [slice_complement Y i,en_pos (put i (oct0 Y))]

lemma axes_frame {X : Four} (h : Nearest 1 X (X₀ 1)) :
    ∃ t w, AxisData (N X) ((X first)^2) (D X) (wedgeSq X) t ∧
      AxisProfile (N X) (wedgeSq X) t w := by
  obtain ⟨g,hg,t,ht,he⟩ := ordered_axes X
  obtain ⟨s,v⟩ := spectrum_caps h hg he
  obtain ⟨sum,hd⟩ := diagonal_defect he
  have cut := codimension (changeAxes g X) 9
  have hu := (diagonal_bounds he 0).2
  have hl := (diagonal_bounds he 9).1
  have pr := profile (changeAxes g X)
  have heq : (fun i => T (changeAxes g X) i i) = t := by
    funext i
    change TM (changeAxes g X) i i = _
    rw [he,Matrix.diagonal_apply_eq]
  rw [oN _ hg,(change_data g hg X).2.2,heq] at pr
  have hj (i : Axis) : T (changeAxes g X) i i = t i := congrFun heq i
  simp only [hj] at cut
  rw [← hd,(change_data g hg X).2.2,oD g hg X,oN _ hg] at cut
  rw [oN _ hg] at hu sum
  rw [oD _ hg,oN _ hg] at hd
  simp only [mul_sub,← pow_two,Finset.sum_sub_distrib,← Finset.sum_mul,sum] at hd
  rw [sum_axes] at hd sum
  let w := fun i => en (portion (changeAxes g X) i)
  refine ⟨t,w,⟨ht,hu,hl,sum,?_,s,v,?_,?_,?_,?_⟩,pr⟩
  · linarith only [hd]
  · linarith only [cut,(pr.2 9).2.2.1]
  · linarith only [(pr.2 0).2.2.1,(pr.2 0).2.2.2]
  · have hs : ∑ i, w i = 8*wedgeSq X := pr.1
    rw [sum_axes] at hs
    unfold w at hs
    linarith only [hs,(pr.2 0).2.1,(pr.2 1).2.1,(pr.2 2).2.1,(pr.2 3).2.1,
      (pr.2 4).2.1,(pr.2 5).2.1,(pr.2 6).2.2.1,(pr.2 7).2.2.1,
      (pr.2 8).2.2.1,(pr.2 9).2.2.1]
  · have hs : ∑ i, w i = 8*wedgeSq X := pr.1
    rw [sum_axes] at hs
    unfold w at hs
    linarith only [hs,(pr.2 0).2.1,(pr.2 1).2.1,(pr.2 2).2.1,(pr.2 3).2.1,
      (pr.2 4).2.1,(pr.2 5).2.1,(pr.2 6).2.1,(pr.2 7).2.2.1,(pr.2 8).2.2.1,
      (pr.2 9).2.2.1]

end MAAT.Cone
