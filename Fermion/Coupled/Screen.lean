import Coupled.Moments
import Coupled.Exclude
import Coupled.Final
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192


/-- The previous relaxation with the two new coupled tests. x,y,z use the unit
    direction of Y4. s,q,r use the unnormalised Y3. R is the missing-axis sum. -/
def screen (a b c d e x y z M Z G R W V J μ m s U E₀ h q r : ℝ) : Prop :=
  relaxed a b c d e x y z M Z G R W V J μ ∧ 0 < m ∧ m^2=M ∧ x+y+z=m ∧
  Parts a b c d e M Z (x*m) (y*m) s U E₀ h q r ∧
  (y*m+q)^2 ≤ 4*b*(d*M+U*Z) ∧
  x*m=2*a*(W+μ*(56/27-8/3)) ∧ y*m+s=2*b*(W+μ*(56/27-20/9))

lemma first_bounds {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    {μ ν : ℝ} (st : Critical X μ ν) (hw : 0 < wedgeSq X) :
    0 < V X ∧ J X ≤ 4*wedgeSq X ∧ 0 < μ ∧ μ*V X=56/27*wedgeSq X-J X/2 ∧
    2/27*wedgeSq X ≤ μ*V X := by
  have s := (levels_data hd n).2
  have v := nonsingular X n s hw
  obtain ⟨an,asq,aw⟩ := derivs hd n
  have e := st (center X)
  rw [along (strictN X) an,along (strictS X) asq,along (strictW X) aw] at e
  have d := capJ X n
  have m : J X-2*S X*wedgeSq X+2*μ*V X=0 := by linarith only [e]
  obtain ⟨p,q⟩ := Upper96.multiplier _ _ _ _ _ s hw v d m
  rw [s] at m
  exact ⟨v,d,p,by linarith only [m],q⟩

lemma core_sum (X : Four) :
    ax X + bf X + br (oct0 (C X)) (core X) = en (core X) := by
  rw [ax,bf,← br_add,← br_add,← expansion4 X];rfl

theorem transfer {X : Four} (hd : TM X=Matrix.diagonal levels) (n : N X=1)
    {μ ν : ℝ} (st : Critical X μ ν) (hw : 0 < wedgeSq X) (hm : 0 < en (core X)) :
    ∃ x y z m U R h q r, screen (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X))
      x y z (en (core X)) (Z X) (energy2 X) (Z X+2*energy2 X) (wedgeSq X) (V X)
      (J X) μ m (be X) U R h q r ∧ x*m=ax X ∧ y*m=bf X ∧ z*m=br (oct0 (C X)) (core X) := by
  obtain ⟨U,R,h,q,r,w⟩ := parts_nonzero X hm
  have jo : (bf X+q)^2 ≤ 4*N (B X)*(N (F X)*en (core X)+U*Z X) := by
    obtain ⟨u,_,_,_,l,t,p,b,e,_,_⟩ := w
    exact (CoupledAB.joint _ _ _ _ _ _ _ _ _ _ p b e
      (mul_nonneg (nn _) hm.le) (mul_nonneg u (en_pos _)) l t).1
  let m := Real.sqrt (en (core X))
  have pm : 0 < m := Real.sqrt_pos.mpr hm
  have mm : m^2=en (core X) := Real.sq_sqrt hm.le
  let x := ax X/m
  let y := bf X/m
  let z := br (oct0 (C X)) (core X)/m
  have ex : x*m=ax X := div_mul_cancel₀ _ pm.ne'
  have ey : y*m=bf X := div_mul_cancel₀ _ pm.ne'
  have ez : z*m=br (oct0 (C X)) (core X) := div_mul_cancel₀ _ pm.ne'
  have xyz : x+y+z=m := by
    apply mul_right_cancel₀ pm.ne'
    rw [add_mul,add_mul,ex,ey,ez,core_sum,← pow_two,mm]
  refine ⟨x,y,z,m,U,R,h,q,r,?_,ex,ey,ez⟩
  have hA := ab_eq hd n st
  refine ⟨?_,pm,mm,xyz,by rwa [ex,ey],by rwa [ey],by rw [ex,hA.1],by rw [ey,hA.2]⟩
  have eq := levels_data hd n
  have cap := adaptive_upper X n
  have t (i : Axis) : T X i i=levels i := by
    change TM X i i=_
    rw [hd,Matrix.diagonal_apply_eq]
  rw [t,t,t,t] at cap
  norm_num [levels] at cap
  obtain ⟨u,v,_,l⟩ := totals X
  have z1 := adaptive_band X n
  have z2 := pushed_bound X n
  rw [eq.1] at z2
  have m1 := middle X
  have m2 := odd X
  have wh := (identities X n).2
  have wt : p₁ X=7/54 := by
    have d : 4*(N X)^2-S X=D X := rfl
    rw [n,eq.2] at d
    linarith only [d,(identities X n).1]
  have k := full143 X n wt
  rw [wt] at wh
  have ub := jy hd
  refine ⟨nn _,nn _,nn _,nn _,nn _,?_,?_,?_,?_,?_,by rw [xyz,mm],en_pos _,ub.1,
    by unfold energy2;ring,rfl,?_,?_,?_,by linarith only [k,wh],var_value hd n,ub.2,
    first_bounds hd n st hw⟩
  · change massAt X 4+massAt X 3+massAt X 2+massAt X 1+massAt X 0=1
    linarith only [n,u,v]
  · change 4*massAt X 4+3*massAt X 3+2*massAt X 2+massAt X 1=8/3
    linarith only [eq.1,l]
  · obtain ⟨u1,r1,e1,a1,_⟩ := w
    unfold x
    rw [div_pow,mm,div_le_iff₀ hm,← a1]
    linarith only [mul_nonneg (mul_nonneg (nn (A X)) hm.le) r1,
      congrArg (fun t : ℝ => N (A X)*en (core X)*t) e1]
  · unfold y bf B F
    rw [div_pow,mm,div_le_iff₀ hm]
    exact m2
  · unfold z C
    rw [div_pow,mm,← mul_div_assoc,div_le_iff₀ hm]
    exact m1
  · unfold energy2;linarith only [cap]
  · unfold O at z1
    convert z1 using 1
    unfold B F massAt
    ring
  · convert z2 using 1
    unfold Uo B F massAt
    ring
end MAAT.Fock.Cap.AB
