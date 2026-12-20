import TailCheck.Average
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 9200000
set_option maxRecDepth 8192

lemma floor13595 (X : Four) (j : Axis) (n : N X=1) (hd : diagD X=52/27)
    (hi : 1.3595 ≤ wedgeSq X) : 0.175 ≤ T X j j := by
  have a := scaled X j 2.2 (by norm_num)
  rw [hd] at a
  have b := erased_cap X j
  have c := incident X j
  rw [n] at c
  rw [erase_wedge] at a b
  have e := cov_bound X j n hd 0.133
  have ht : 0 ≤ T X j j := by rw [← tri_norm]; exact en_pos _
  by_contra! h
  linarith only [a,b,c,hi,e,h,ht,mul_nonneg ht (sub_nonneg.mpr h.le)]


lemma floor_joint (q j : ℝ) (low : 0 ≤ j) (ord : 5*j ≤ q)
    (a : 1.3595 ≤ MaatisTail.g (q+1.5*j) j) : 1.2481 ≤ q+1.5*j := by
  by_contra! h
  have up : j ≤ 1.2481/6.5 := by linarith
  have f : 0 ≤ 1032+1038*j-270*(1.2481+(q+1.5*j)) := by linarith
  have b : 0 ≤ 1038*1.2481-1124-17*(1.2481/6.5+j) := by linarith
  unfold MaatisTail.g at a
  linarith only [a,mul_nonneg (sub_nonneg.mpr h.le) f,mul_nonneg (sub_nonneg.mpr up) b]

theorem data13595 (X : Four) (n : N X=1) (p : p₁ X=7/54) :
    ∃ (M : ℝ) (t : Axis → ℝ), Constraints (wedgeSq X) (p₂ X) M (t 0) (t 1) (t 2)
      (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) ∧
    ∃ Y : Four, N Y=1 ∧ diagD Y=52/27 ∧ T Y 5 5=t 9 ∧ wedgeSq Y=wedgeSq X ∧ en (core Y) = M ∧
      T Y 6 6=t 0 ∧ T Y 7 7=t 1 ∧ T Y 8 8=t 2 ∧ T Y 9 9=t 3 ∧ q5 Y=t 5+t 6+t 7+t 8+t 9 ∧
      v4 Y 5=(t 5)^2+(t 6)^2+(t 7)^2+(t 8)^2-(t 5+t 6+t 7+t 8)^2/4 := by
  obtain ⟨Y,t,ht,hT,ny,dy,wy,sum,defect⟩ := sorted X
  have val (i : Axis) : T Y i i = t (rotate i) := by
    change TM Y i i = _
    rw [hT,Matrix.diagonal_apply_eq];rfl
  have dn : D X=52/27 := by rw [(identities X n).1,p]; norm_num
  have dd : diagD Y=52/27 := (diag_natural hT).trans (dy.trans dn)
  have yn := ny.trans n
  have v0 : T Y 6 6=t 0 := val 6
  have v1 : T Y 7 7=t 1 := val 7
  have v2 : T Y 8 8=t 2 := val 8
  have v3 : T Y 9 9=t 3 := val 9
  have v9 : T Y 5 5=t 9 := val 5
  have a := axis_data Y 6 yn dd
  have b := axis_data Y 5 yn dd
  rw [v0,wy] at a
  rw [v9,wy] at b
  have m := sector Y yn
  have u := union_bound Y yn
  rw [Cut.H,v0,v1,v2,v3] at m
  rw [v0,v1,v2,v3,wy] at u
  rw [n] at sum defect
  have enum (f : Axis → ℝ) : ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
    simp only [Axis,Fin.sum_univ_succ,add_assoc,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [enum] at sum defect
  norm_num at sum defect
  refine ⟨en (core Y),t,?_,Y,yn,dd,v9,wy,rfl,v0,v1,v2,v3,?_⟩
  refine ⟨⟨ht (by decide),ht (by decide),ht (by decide),ht (by decide),ht (by decide),
    ht (by decide),ht (by decide),ht (by decide),ht (by decide)⟩,?_,?_,?_,u,m,a,b⟩
  · linarith only [sum]
  · linarith only [sum,defect,dn]
  · rw [(identities X n).2,p]

  · have v5 : T Y 1 1=t 5 := val 1
    have v6 : T Y 2 2=t 6 := val 2
    have v7 : T Y 3 3=t 7 := val 3
    have v8 : T Y 4 4=t 8 := val 4
    have fe : lowerFive.erase 5=({1,2,3,4}:Finset Axis) := by decide
    rw [v4,fe,q5_eq,fourTail,
        Finset.sum_insert (by decide : (1:Axis) ∉ ({2,3,4}:Finset Axis)),
        Finset.sum_insert (by decide : (2:Axis) ∉ ({3,4}:Finset Axis)),
        Finset.sum_insert (by decide : (3:Axis) ∉ ({4}:Finset Axis)),Finset.sum_singleton,
        v5,v6,v7,v8,v9]
    constructor <;> ring

end MAAT.Fock.Cap.AB
#print axioms MAAT.Fock.Cap.AB.data13595
