import Global.Sharper
import Range91.SharedProducts

/- The rescaling, moment and occupation arguments follow Global.Upper,
   Global.Bound and Global.Sharper, now specialized to the constants
   of research/purity/lean/Bound. No four-axis support is assumed. -/
noncomputable section
namespace SharedR
set_option maxHeartbeats 6200000

def High (W t : ℝ) : Prop :=
  ∃ R P c G : ℝ, W-R ≤ 4*(1-t)*(t+G) ∧ 6*G^2 ≤ 4*t^2-P ∧
    2*c ≤ P + 56/27 - 16*(1-t)^2/9 ∧
    4*(0.39*W+0.61*R) ≤ 3*(52/27-0.61*(8*t-2*c)+0.3721*(4*t^2-P))

def Low (W t : ℝ) : Prop :=
  ∃ R c P : ℝ, 0 ≤ t ∧ W-R ≤ 6*t*(1-t) ∧
    2*R ≤ 52/27-8*t+2*c+4*t^2-P ∧
    4*(2.55*W-1.55*R) ≤ 3*(52/27+1.55*(8*t-2*c)+1.55^2*(4*t^2-P)) ∧
    P ≥ t^2+2*(-508/4235)*(c-t^2)-(-508/4235)^2*(56/27-t^2)+(3*t-(-508/4235)*(4-t))^2/9

theorem extremes (W a j : ℝ) (hw : 251/200 ≤ W) (h : High W a) (l : Low W j) :
    a ≤ 0.71545 ∧ 0.09 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.71545)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

end SharedR
namespace CPair
open Fock16 Purity16 Paper16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 5600000

theorem high061_of_defect (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i ^ 2 = 56/27) (i : Orb)
    (hd : ProductDefect (test x i) (take i x)) :
    SharedR.High (wt (coeff x)) (occ x i) := by
  let z := take i x
  let w := test x i
  let G := Real.sqrt (delta3 z / 6)
  have gs : G^2 = delta3 z / 6 := Real.sq_sqrt (div_nonneg (delta3_nn _ (down hx i)) (by norm_num))
  have a : 0 ≤ inc x i := by
    unfold inc wt
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have q : ‖make w z‖^2 ≤ inc x i*(occ x i+G) := by
    have d : 6 * (max 0 (excess w z))^2 ≤ (inc x i)^2 * delta3 z := hd
    have k : max 0 (excess w z) ≤ inc x i * G := by
      apply le_of_sq_le_sq _ (mul_nonneg a (Real.sqrt_nonneg _))
      rw [mul_pow,gs]
      linarith only [d]
    have r : ‖make w z‖^2 = excess w z + inc x i * occ x i := by
      have g := commute_energy (alt_test x i) z
      unfold excess
      change ‖make w z‖^2 + (∑ j, ‖dn w j z‖^2) = ‖kill w z‖^2 + inc x i * occ x i at g
      linarith only [g]
    linarith only [r,(le_max_right 0 (excess w z)).trans k]
  have sc := rescale x hx n i (-0.61) (by norm_num)
  rw [show D x = 52/27 by rw [D,n,s];norm_num] at sc
  refine ⟨remW x i,moment x i,corr x i,G,?_,?_,?_,by linarith only [sc]⟩
  · have pn : 1-occ x i = ‖put i x‖^2 := by rw [putnorm,n]
    rw [pn,remW,sub_sub_cancel]
    rcases a.eq_or_lt with h|h
    · rw [← h]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    apply le_of_mul_le_mul_left _ h
    have b := congrArg (fun u : ℂ => ‖u‖) (dual_value x i)
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg a] at b
    have c := pow_le_pow_left₀ (norm_nonneg _) (DeletionFock16.pair_bound (make w z) (put i x)) 2
    rw [mul_pow] at c
    change 2 * ‖DeletionFock16.pair (make w z) (put i x)‖ = inc x i at b
    linarith only [congrArg (fun u : ℝ => u^2) b,c,mul_le_mul_of_nonneg_right q (sq_nonneg ‖put i x‖)]
  · rw [gs,moment_lower]
    unfold delta3 z occ
    exact le_of_eq (by ring)
  · linarith only [center_cs x hx tr s i 1]

theorem high061 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27) (i : Orb) :
    SharedR.High (wt (coeff x)) (occ x i) := by
  apply high061_of_defect x hx unit tr s i
  apply product_defect (alt_test x i) (down hx i) (i:=i)
  · ext t : 1
    simp [take_at]
  · intro j
    simp [test]

theorem three91885 (W a b c : ℝ) (hw : 251/200 ≤ W)
    (hu : a ≤ 0.71545) (ab : b ≤ a) (bc : c ≤ b)
    (h : DoubleStep.Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.0113 := by
  by_contra! hL
  obtain ⟨A,B,C,E,p,q,ha,hb,hc,he,tot,deg,hp,hq,pp,qq,bnd⟩ := h
  have p1 : p ≤ (1.785-3*0.40824)*A+1.785*E := by
    by_contra! bad
    linarith only [pp,mul_nonneg ha he,sq_nonneg ((1.785-3*0.40824)*A-1.785*E),
      mul_pos (sub_pos.mpr bad) (show 0 < p+((1.785-3*0.40824)*A+1.785*E) by linarith)]
  have q1 : q ≤ (1.785-2*0.40824)*B+(1.785-0.40824)*C := by
    by_contra! bad
    linarith only [qq,mul_nonneg hb hc,sq_nonneg ((1.785-2*0.40824)*B-(1.785-0.40824)*C),
      mul_pos (sub_pos.mpr bad) (show 0 < q+((1.785-2*0.40824)*B+(1.785-0.40824)*C) by linarith)]
  have cut : p+q ≤ 1.785-0.40824*2.0113 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.0113 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]

theorem leading91885 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) (h : 251/200 ≤ wt (coeff x)) : 2.5921 ≤ FourCut.occupation x := by
  obtain ⟨am,jm⟩ := SharedR.extremes _ _ _ h (high061 x hx unit tr s 0) (low x hx unit tr s 9)
  obtain ⟨f,k⟩ := same_tail x hx unit diag o
  have floor : wt (coeff x) - remW x 9 ≤ 6*occ x 9*(1-occ x 9) := by
    have q := incident x hx 9
    rw [unit] at q
    unfold remW
    linarith only [q]
  have th := SharedR.first_cut _ _ _ _ h jm floor f
  have ti := SharedR.second_cut _ _ _ _ h jm floor k
  have tf : 0.76875 < occ x 5+1.2*occ x 7+1.6*occ x 9 := by
    by_contra! bad
    exact (not_lt.mpr bad) (SharedR.nested_cut _ _ _ _ _ h jm
      (o (show (7:Orb) ≤ 9 by decide)) (o (show (5:Orb) ≤ 7 by decide))
      floor (nested x hx unit diag o h th bad))
  have tm := three91885 _ _ _ _ h am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  rw [ten] at tr s
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [←add_assoc,←add_assoc]
  change 2.5921 ≤ occ x 0+occ x 1+occ x 2+occ x 3
  by_contra! bad
  have v := SharedR.spectrum _ _ _ _ _ _ _ _ _ _ tr
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (by linarith only [am]) (by linarith only [jm])
    (by linarith only [bad]) (by linarith only [tm]) (by linarith only [th])
    (by linarith only [ti]) (by linarith only [tf])
  linarith only [v,s]

theorem necessary91885 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54)
    (score : 91.885 ≤ 972*P₂ x) :
    ∃ U : Orbit16.Matrix10, Unitary16.Unitary U ∧
      let y := load (Cut16.move U x)
      grade 4 y ∧ ‖y‖^2 = 1 ∧ Diagonal y ∧ Antitone (occ y) ∧
      2.5921 ≤ FourCut.occupation y ∧ 251/200 ≤ wt (coeff y) ∧
      972*P₂ x = 58+27*wt (coeff y) := by
  obtain ⟨U,hu,hx,n,o,_,tr,s,w,diag⟩ := data x unit
  have t := leading91885 _ hx n o tr (by rw [s,p]; norm_num) diag (by linarith only [w,p,score])
  exact ⟨U,hu,hx,n,diag,o,t,by linarith only [w,p,score],by linarith only [w,p]⟩

end CPair
#print axioms CPair.high061
#print axioms CPair.leading91885
#print axioms CPair.necessary91885
