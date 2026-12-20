import EdgeCheck.Core
import EdgeCheck.SharpLow
import EdgeCheck.Band
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

/-- Edge strip for any fixed 4+6 cut. No criticality or one-body spectrum assumption. -/
theorem edge_strip (X : Four) (n : N X=1) (lo : 0 ≤ 8/3-Cut.H X)
    (defect : 8/3-Cut.H X ≤ 0.075*O X)
    (pos : 0 < O X) (tiny : O X ≤ 0.0001) :
    wedgeSq X < 31/27 := by
  by_contra! h
  have ha := nn (A X)
  have hb := nn (B X)
  have hc := nn (C X)
  have hd := nn (F X)
  have he := nn (E X)
  have hz : 0 ≤ Z X := en_pos (band X)
  have hg : 0 ≤ energy2 X := (low_energy X) ▸ en_pos (low X)
  have eq : wedgeSq X = en (core X)+Z X+energy2 X := by unfold energy2;ring
  rw [eq] at h
  obtain ⟨nm,nu,_,nl⟩ := totals X
  have sm : N (A X)+N (B X)+N (C X)+N (F X)+N (E X)=1 := by
    unfold A B C F E
    unfold massAt at nm nu
    linarith only [nm,nu,n]
  have oc : 4*N (A X)+3*N (B X)+2*N (C X)+N (F X)=8/3-(8/3-Cut.H X) := by
    unfold A B C F
    unfold massAt at nl
    linarith only [nl]
  have cap : 12*en (core X) ≤ (10/3+(8/3-Cut.H X)-0.3*O X)^2 := by
    rw [show (10:ℝ)/3+(8/3-Cut.H X)=6-Cut.H X by ring]
    exact weighted X n 0.3 (by norm_num) (by norm_num)
  obtain ⟨u0,v0⟩ := low_bounds X
  have sums := low_parts X
  obtain ⟨cl,cu,pe,eu,ml,mu,gl,gu,fl,eg⟩ :=
    coarseEdge hb hc hd he hz hg sm oc lo defect tiny h cap (startZ X) sums u0 v0
  have pm : 0 < en (core X) := by linarith only [ml]
  have pc : 0 < N (C X) := by linarith only [cl]
  obtain ⟨U,R,H,q,r,hu,hr,er,pr,hi,hl,hp,hq,hrem,add,_,_⟩ := parts_nonzero X pm
  obtain ⟨D,dd,zd,mt⟩ := trim ha hb hc hd hu hr hi sm oc er lo ml mu (core_sum X) pr hp (middle X)
  have wt := tight_cf X pm dd zd pc
  have sum3 : q+r+cfv X=Z X := by rw [← add,band_add]
  have z0 := base_Z hb hd hu hr hc hz dd hl tiny cu (by linarith only [eu,er,hr]) hq hrem wt sum3
  have ep : N (E X)=1/3+(8/3-Cut.H X)/4-N (B X)/4-N (C X)/2-3*N (F X)/4 := by
    linarith only [oc,sm]
  obtain ⟨cl1,cu1,eu1,ds,near,gs⟩ :=
    residual hb hd lo defect tiny h cl ep gl gu sums u0 fl hr dd mt z0 eg
  have j : nearZ X := by
    unfold nearZ
    linarith only [zd,mul_le_mul_of_nonneg_left ds (mul_nonneg pm.le hc)]
  have l := tight_ff X pm j pc pe near
  have z := fine_Z hb hd hu hr hc hz dd hl tiny cu1 (by linarith only [eu1,er,hr]) hq hrem wt sum3
  exact (not_lt.mpr h) (finishEdge hb hd lo defect pos cl1 cu1 ep gu gs l hr dd mt z)

theorem exact_edge (X : Four) (n : N X=1) (occ : Cut.H X=8/3)
    (pos : 0 < O X) (tiny : O X ≤ 0.0001) : wedgeSq X < 31/27 :=
  edge_strip X n (by rw [occ];norm_num) (by rw [occ];linarith only [pos]) pos tiny

theorem purity_edge (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (lo : 0 ≤ 8/3-Cut.H X) (defect : 8/3-Cut.H X ≤ 0.075*O X)
    (pos : 0 < O X) (tiny : O X ≤ 0.0001) : p₂ X < 89/972 := by
  have w := edge_strip X n lo defect pos tiny
  exact lt_of_le_of_ne ((full_reduction X n p).1.mpr w.le)
    (fun e => w.ne ((full_reduction X n p).2.mp e))

theorem defect_lower (X : Four) (n : N X=1) (p : p₁ X=7/54)
    (goal : 89/972 ≤ p₂ X) (lo : 0 ≤ 8/3-Cut.H X)
    (pos : 0 < O X) (tiny : O X ≤ 0.0001) : (3/40)*O X < 8/3-Cut.H X := by
  by_contra! h
  exact (not_lt.mpr goal) (purity_edge X n p lo (by linarith only [h]) pos tiny)

end MAAT.Fock.Cap.AB
