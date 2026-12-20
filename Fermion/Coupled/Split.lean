import Coupled.Data
noncomputable section
namespace MAAT.Fock.Cap.AB
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

/-- p,q,r are unnormalised signed products with Y4,Y3,Y3. -/
def Parts (a b c d e M Z x p s U R h q r : ℝ) : Prop :=
  0 ≤ U ∧ 0 ≤ R ∧ U+R=e ∧ 4*a*M*U=x^2 ∧ 0 ≤ h ∧ h ≤ b ∧
  p^2 ≤ 4*(d*M)*h ∧ q^2 ≤ 4*(U*Z)*(b-h) ∧ r^2 ≤ 4*b*R*Z ∧ s=q+r ∧
  (Z-s)^2 ≤ 6*c*d*Z ∧ R*q^2+U*r^2 ≤ 4*U*R*b*Z

lemma parts {a b c d e M Z x p s g l : ℝ} (P D T : Space)
    (ha : 0 < a) (hm : 0 < M)
    (hP : en P=a*M) (hD : en D ≤ b*Z) (hT : en T=e)
    (hx : x=2*br P T) (hs : s=2*br D T)
    (hg : 0 ≤ g) (hl : 0 ≤ l) (sum : g+l=b*M)
    (hp : p^2 ≤ 4*d*g) (crossed : br D P ^2 ≤ Z*a*l)
    (cf : (Z-s)^2 ≤ 6*c*d*Z) :
    ∃ U R h q r, Parts a b c d e M Z x p s U R h q r := by
  let k := br P T/(a*M)
  let U := k^2*(a*M)
  let R := en (T-k • P)
  let h := g/M
  have kk : k*(a*M)=br P T := div_mul_cancel₀ _ (by positivity)
  have he : U+R=e := by
    unfold R U
    rw [expand_en,br_flip T,hT,hP,← kk]
    ring
  have hh : M*h=g := by unfold h; field_simp
  have hu : 0 ≤ U := by unfold U; positivity
  have hr : 0 ≤ R := en_pos _
  refine ⟨U,R,h,2*k*br D P,2*br D (T-k • P),hu,hr,he,?_,div_nonneg hg hm.le,?_,?_,?_,?_,?_,cf,?_⟩
  · rw [hx,← kk]; unfold U; ring
  · apply le_of_mul_le_mul_left _ hm
    linarith only [hh,sum,hl]
  · linarith only [hp,congrArg (fun z : ℝ => d*z) hh]
  · have u : l=M*(b-h) := by linarith only [hh,sum]
    rw [u] at crossed
    unfold U
    linarith only [mul_le_mul_of_nonneg_left crossed (sq_nonneg k)]
  · have w := br_cs D (T-k • P)
    change br D (T-k • P)^2 ≤ en D*R at w
    linarith only [w,mul_le_mul_of_nonneg_right hD hr]
  · rw [hs,br_flip D (_-_),br_sub,br_smul,br_flip T D,br_flip P D];ring

  · let t := br D P/(a*M)
    have tt : t*(a*M)=br D P := div_mul_cancel₀ _ (by positivity)
    have ortho : br P (T-k • P)=0 := by
      rw [br_flip,br_sub,br_smul,← en,hP,kk,br_flip T];ring
    have cs := br_cs (D-t • P) (T-k • P)
    rw [br_sub,br_smul,ortho,mul_zero,sub_zero,expand_en,hP,← tt] at cs
    have e1 : br D (T-k • P)^2 ≤ (b*Z-t^2*(a*M))*R := by
      unfold R
      linarith only [cs,mul_le_mul_of_nonneg_right hD (en_pos (T-k • P))]
    have e2 : (2*k*br D P)^2=4*U*t^2*(a*M) := by
      rw [← tt];unfold U;ring
    rw [e2]
    linarith only [mul_le_mul_of_nonneg_left e1 hu]

theorem split_data (X : Four) (ha : 0 < N (A X)) (hm : 0 < en (core X)) :
    ∃ U R h q r, Parts (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X))
      (en (core X)) (Z X) (ax X) (bf X) (be X) U R h q r := by
  obtain ⟨P,D,m,n,x,s,g,l,hg,hl,u,p,t⟩ := complementary X
  apply parts P D (amp0 (E X)) ha hm m n (amp_norm _) x s hg hl u p t
  rw [show Z X-be X=cfv X by linarith only [band_add X]]
  exact cf_test X X

theorem joint_data (X : Four) (ha : 0 < N (A X)) (hm : 0 < en (core X)) :
    ∃ U R h q r, Parts (N (A X)) (N (B X)) (N (C X)) (N (F X)) (N (E X))
      (en (core X)) (Z X) (ax X) (bf X) (be X) U R h q r ∧
      (bf X + q)^2 ≤ 4*N (B X)*(N (F X)*en (core X)+U*Z X) := by
  obtain ⟨U,R,h,q,r,w⟩ := split_data X ha hm
  refine ⟨U,R,h,q,r,w,?_⟩
  obtain ⟨u,_,_,_,l,t,p,b,e,_,_⟩ := w
  exact (CoupledAB.joint _ _ _ _ _ _ _ _ _ _ p b e
    (mul_nonneg (nn _) hm.le) (mul_nonneg u (en_pos _)) l t).1

end MAAT.Fock.Cap.AB
