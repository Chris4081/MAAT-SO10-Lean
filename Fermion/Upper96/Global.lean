import Upper96.Block
import Upper96.Axis

noncomputable section
namespace MAAT.Fock.Cap
open MAAT.Fermion
open scoped Matrix
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def rotate : Equiv.Perm Axis :=
  ⟨![4,5,6,7,8,9,0,1,2,3], ![6,7,8,9,0,1,2,3,4,5], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

lemma sorted (X : Four) :
    ∃ (Y : Four) (t : Axis → ℝ), Antitone t ∧ TM Y=Matrix.diagonal (t ∘ rotate) ∧
    N Y=N X ∧ D Y=D X ∧ wedgeSq Y=wedgeSq X ∧
    ∑ i, t i = 4*N X ∧ D X = ∑ i, t i * (N X - t i) := by
  obtain ⟨g,hg,t,ht,hT⟩ := ordered_axes X
  let f := g.submatrix id rotate
  have hf : f*fᵀ=1 := by
    apply Matrix.mul_eq_one_comm.mp
    change gᵀ.submatrix rotate id * g.submatrix id rotate = _
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_eq_one_comm.mp hg]
    ext i j
    simp [Matrix.one_apply]
  obtain ⟨n,d,w⟩ := change_data f hf X
  obtain ⟨a,b⟩ := diagonal_defect hT
  obtain ⟨u,v,_⟩ := change_data g hg X
  rw [u] at a
  rw [u,v] at b
  refine ⟨changeAxes f X,t,ht,?_,n,d,w,a,b⟩
  rw [change_T _ hf]
  rw [change_T _ hg] at hT
  rw [← Matrix.submatrix_diagonal_equiv,← hT,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

def Constraints (W p M a b c d e f g h i j : ℝ) : Prop :=
  (a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g ∧ g ≥ h ∧ h ≥ i ∧ i ≥ j) ∧
  a+b+c+d+e+f+g+h+i+j=4 ∧ a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27 ∧
  W=2-32*(7/54)+36*p ∧ W-M ≤ (1-a)^2+(1-b)^2+(1-c)^2+(1-d)^2 ∧
  12*M ≤ (6-(a+b+c+d))^2 ∧
  (7*W ≤ 26/3+6*a-3/2*a^2 ∧ W ≤ 6*a*(1-a)+(1-a)^2) ∧
  (7*W ≤ 26/3+6*j-3/2*j^2 ∧ W ≤ 6*j*(1-j)+(1-j)^2)

theorem data (X : Four) (n : N X=1) (p : p₁ X=7/54) :
    ∃ (M : ℝ) (t : Axis → ℝ), Constraints (wedgeSq X) (p₂ X) M (t 0) (t 1) (t 2)
      (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) ∧
    ∃ Y : Four, N Y=1 ∧ diagD Y=52/27 ∧ T Y 5 5=t 9 ∧ wedgeSq Y=wedgeSq X ∧ en (core Y) = M ∧
      T Y 6 6=t 0 ∧ T Y 7 7=t 1 ∧ T Y 8 8=t 2 ∧ T Y 9 9=t 3 := by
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
  refine ⟨en (core Y),t,?_,Y,yn,dd,v9,wy,rfl,v0,v1,v2,v3⟩
  refine ⟨⟨ht (by decide),ht (by decide),ht (by decide),ht (by decide),ht (by decide),
    ht (by decide),ht (by decide),ht (by decide),ht (by decide)⟩,?_,?_,?_,u,m,a,b⟩
  · linarith only [sum]
  · linarith only [sum,defect,dn]
  · rw [(identities X n).2,p]

theorem full96 (X : Four) (n : N X=1) (p : p₁ X=7/54) : p₂ X < 96/972 := by
  obtain ⟨M,t,⟨ord,s,q,v,r,u,a,b⟩,_⟩ := data X n p
  exact Upper96.global96 _ _ _ _ _ _ _ _ _ _ _ _ _ ord s q v r u a b

end MAAT.Fock.Cap
