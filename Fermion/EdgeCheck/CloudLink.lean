import EdgeCheck.Gap
import Edge
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- Simultaneous bounds on the three squared pair weights. -/
theorem three_weights (s x y z : ℝ) (lo : 1.15470053 ≤ s)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (n : x+y+z=1)
    (det : (s^3-s)^2=4*x*y*z) :
    (0.333 ≤ x ∧ x ≤ 0.334) ∧ (0.333 ≤ y ∧ y ≤ 0.334) ∧
    (0.333 ≤ z ∧ z ≤ 0.334) ∧
    (x-1/3)^2+(y-1/3)^2+(z-1/3)^2 ≤ 0.0000002 := by
  have a := Edge.pairWeights s x lo hx (by linarith only [hy,hz,n]) (by
    rw [show 1-x=y+z by linarith only [n]]
    linarith only [det,mul_nonneg hx (sq_nonneg (y-z))])
  have b := Edge.pairWeights s y lo hy (by linarith only [hx,hz,n]) (by
    rw [show 1-y=x+z by linarith only [n]]
    linarith only [det,mul_nonneg hy (sq_nonneg (x-z))])
  have c := Edge.pairWeights s z lo hz (by linarith only [hy,hx,n]) (by
    rw [show 1-z=x+y by linarith only [n]]
    linarith only [det,mul_nonneg hz (sq_nonneg (x-y))])
  refine ⟨a,b,c,?_⟩
  have j : 0.38490015 ≤ s^3-s := by
    linarith only [lo,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg s),sq_nonneg (s-1.15470053)]
  have l : 0.1481481 ≤ 4*x*y*z := by linarith only [det,j,sq_nonneg (s^3-s-0.38490015)]
  have f (p q r : ℝ) (pn : p+q+r=1) (p0 : 0 ≤ p) (p1 : p ≤ 0.334)
      (pr : 0.1481481 ≤ 4*p*q*r) : 0.99*(p-1/3)^2 ≤ 4/27-0.1481481 := by
    have u : 0.1481481 ≤ p*(1-p)^2 := by
      rw [show 1-p=q+r by linarith only [pn]]
      linarith only [pr,mul_nonneg p0 (sq_nonneg (q-r))]
    linarith only [u,mul_nonneg (show 0 ≤ 1/3+0.01-p by linarith only [p1]) (sq_nonneg (p-1/3))]
  linarith only [f x y z n hx a.2 l,f y x z (by linarith only [n]) hy b.2 (by linarith only [l]),
    f z x y (by linarith only [n]) hz c.2 (by linarith only [l])]

theorem spectral_inputs (P s t U V g h : ℝ) (ord : t ≤ s)
    (rel : s^2+t^2-s*t=1) (hp : 0 ≤ P) (pp : P ≤ 1)
    (z : 1.15470053 ≤ s*(1-P)+t*P)
    (uu : U^2=1-P) (vv : V^2=P)
    (gg : g^2 ≤ 1/2) (hh : g^2+h^2 ≤ 3/2) :
    1.15470053 ≤ s ∧ P ≤ 0.00000003 ∧ U*g+V*h ≤ 0.85 ∧ U*g+V*h ≤ 0.7074 := by
  have lo : 1.15470053 ≤ s := by linarith only [z,mul_nonneg (sub_nonneg.mpr ord) hp]
  have hi : s ≤ 1.154700539 := by
    linarith only [rel,sq_nonneg (s-2*t),sq_nonneg (s-1.154700539)]
  have tr : t ≤ 0.84 := by
    linarith only [rel,sq_nonneg (s-t),lo,sq_nonneg (s-1.15470053),sq_nonneg (t-0.84)]
  have small := Edge.smallRest P s t hp hi tr z pp
  have short := Edge.spectral P s t ord rel (by linarith only [z])
  refine ⟨lo,small,Edge.inner P U V g h short uu vv gg hh,?_⟩
  linarith only [small,uu,vv,gg,hh,sq_nonneg (0.7071*U-g),sq_nonneg (6000*V-h)]

theorem cloud_coarse (X : Four) (n : N X=1) (occ : Cut.H X=8/3)
    (tiny : O X ≤ 1/10000000000) (goal : 31/27 ≤ wedgeSq X) :
    0.3333 ≤ N (C X) ∧ N (C X) ≤ 0.33336 ∧ 25/27-en (core X) ≤ 11*O X := by
  have hb := nn (B X)
  have hc := nn (C X)
  have hd := nn (F X)
  have he := nn (E X)
  have hz : 0 ≤ Z X := en_pos (band X)
  have hg : 0 ≤ energy2 X := (low_energy X) ▸ en_pos (low X)
  have eq : wedgeSq X = en (core X)+Z X+energy2 X := by unfold energy2;ring
  rw [eq] at goal
  obtain ⟨nm,nu,_,nl⟩ := totals X
  have sm : N (A X)+N (B X)+N (C X)+N (F X)+N (E X)=1 := by
    unfold A B C F E
    unfold massAt at nm nu
    linarith only [nm,nu,n]
  have oc : 4*N (A X)+3*N (B X)+2*N (C X)+N (F X)=8/3-0 := by
    unfold A B C F
    unfold massAt at nl
    linarith only [nl,occ]
  have cap := weighted X n 0.3 (by norm_num) (by norm_num)
  rw [occ,show (6:ℝ)-8/3=10/3+0 by norm_num] at cap
  change N (B X)+N (F X) ≤ _ at tiny
  obtain ⟨u0,v0⟩ := low_bounds X
  obtain ⟨cl,cu,_,_,mu,gl,gu,_,lg⟩ := rough hb hc hd he hz hg sm oc (by norm_num)
    (by linarith only [hb,hd]) (by linarith only [tiny]) goal cap (startZ X) (low_parts X) u0 v0
  have e : N (E X) ≤ 1/3-N (C X)/2 := by linarith only [sm,oc,hb,hd]
  apply Edge.coarse _ _ _ _ _ tiny mu _ _ goal
  · linarith only [startZ X,mul_le_mul_of_nonneg_right cu hd,
      mul_le_mul_of_nonneg_left (show N (E X)≤1/3 by linarith only [e,hc]) hb,hb,hd]
  have l : ff X ≤ N (F X) := by
    by_contra! h
    linarith only [v0,mul_pos (sub_pos.mpr h) (show 0<ff X+N (F X) by linarith only [hd,h]),
      mul_le_mul_of_nonneg_left gu (sq_nonneg (N (F X))),sq_nonneg (N (F X))]
  linarith only [lg,mul_le_mul_of_nonneg_left e hc,l,hb,hd]

end MAAT.Fock.Cap.AB
