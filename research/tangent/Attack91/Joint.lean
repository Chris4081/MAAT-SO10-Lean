import Attack91.Result
import Attack91.ThreeScalar
import New91.Top3
import Spec91.Final

/-! Conditional consequences derived before the last projection test.
All quantities refer to a single input. -/
noncomputable section
namespace Attack91
open Paper16 Purity16 CPair Fock16
set_option maxHeartbeats 4200000

theorem three (x : Space) (hx : grade 4 x) (h : ‖x‖^2 = 1)
    (w : 11/9 ≤ wt (coeff x)) : occ x 0 + occ x 1 + occ x 2 < 2.0295 := by
  obtain ⟨a,b,c,e,p,q,ha,hb,hc,he,tot,eq,hp,hq,pp,qq,bnd⟩ :=
    New91.three x hx h (11/10) (by norm_num) (by norm_num)
  rw [eq]
  by_contra! o
  have t := threeScalar _ _ _ _ _ _ ha hb hc he tot o hp hq pp qq
  linarith only [w,t,bnd]

theorem mixed_frame (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (hw : 11/9 ≤ wt (coeff x)) :
    2.552 ≤ FourCut.occupation x ∧ FourCut.occupation x < 2.5853 ∧
    3.484 ≤ FourCut.occupation x + 0.65*(occ x 0+occ x 1) := by
  obtain ⟨lo,cond⟩ := Spec91.alternatives x hx unit o tr s diag hw
  have hi : FourCut.occupation x < 2.5853 := by
    by_contra! b
    have t := Proj91.close x hx unit 2.5853 (by norm_num) (by norm_num) b (BFProj.coupled x hx unit)
    linarith only [hw,t]
  exact ⟨lo,hi,cond (by linarith only [hi])⟩

theorem restrictions (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (h : 11/9 ≤ Geom16.W (load x)) :
    2.552 ≤ L₄ x ∧ L₄ x < 2.5853 ∧
    3.484 ≤ L₄ x + 0.65*(spectrum x 0 + spectrum x 1) ∧
    spectrum x 0 + spectrum x 1 + spectrum x 2 < 2.0295 ∧
    L₄ x + spectrum x 4 < 2.923051 ∧ (∀ i, 0.09889 ≤ spectrum x i) := by
  obtain ⟨U,_,hx,n,e,o,tr,s,w,diag,l⟩ := frame x unit
  let y := load (Cut16.move U x)
  have st : ∑ i, occ y i ^ 2 = 56/27 := by rw [s,p];norm_num
  have hw : 11/9 ≤ wt (coeff y) := w.symm ▸ h
  obtain ⟨a,b,c⟩ := mixed_frame y hx n o tr st diag hw
  rw [←l,←e]
  refine ⟨a,b,c,three y hx n hw,?_,fun i => Spec91.floor91 y hx n tr st i hw⟩
  simp only [FourCut.occupation, Fin.sum_univ_four]
  exact New91.five91 y hx n hw

end Attack91
#print axioms Attack91.three
#print axioms Attack91.mixed_frame
#print axioms Attack91.restrictions
