import Global.Nested
import Global.Bound
import Global.Balanced
import Global.Spectrum
import Global.Tight

/- An unconditional refinement at fixed one-body purity. The two
   three-axis tests and the nested five-axis test use one deletion. -/
noncomputable section
namespace CPair
open Fock16 Purity16 Paper16 Finset
set_option maxHeartbeats 4200000

theorem extreme92 (W a j : ℝ) (hw : 34/27 ≤ W)
    (h : DoubleStep.High W a) (l : DoubleStep.Low W j) :
    a ≤ 0.71545 ∧ 0.09 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-10*(1-a)/9),sq_nonneg (a-0.71545)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem same_tail (x : Space) (hx : grade 4 x) (n : ‖x‖^2=1)
    (diag : Diagonal x) (o : Antitone (occ x)) :
    SharedR.First (wt (coeff x)) (occ x 9) (occ x 7) (remW x 9) ∧
    SharedR.Second (wt (coeff x)) (occ x 9) (occ x 7) (remW x 9) := by
  have c : Compressed x {7,8} (occ x 7) :=
    compressed_init x hx diag (by intro i hi; apply o; revert i; decide)
  obtain ⟨u,hu,s,z⟩ := flip_zero x 9 7 8 (by decide) (by decide) (by decide)
  have f : u 9=0 := s 9 (by decide) (by decide)
  have v := compressed_flip c hu (fun i h => s i
    (by rintro rfl; simp at h) (by rintro rfl; simp at h))
  have p := compressed_axis v (by decide : (7:Orb) ∈ ({7,8}:Finset Orb))
  have b := residual _ _ _ (by decide) z
  have h := after_base _ (flip_grade u hx) 9 7 (233/100) (by norm_num)
  have k := after_base _ (flip_grade u hx) 9 7 (457/100) (by norm_num)
  rw [flip_norm _ hu,n,keep_occ x _ u hu f,flip_rem x u hu f] at b h k
  rw [flip_energy _ hu,show (1:ℝ)+233/100=333/100 by norm_num] at h
  rw [flip_energy _ hu,show (1:ℝ)+457/100=557/100 by norm_num] at k
  exact ⟨⟨_,_,p,b,h⟩,⟨_,_,p,b,k⟩⟩
theorem three92 (W a b c : ℝ) (hw : 34/27 ≤ W)
    (hu : a ≤ 0.71545) (ab : b ≤ a) (bc : c ≤ b)
    (h : DoubleStep.Top3 W (a+b+c) ((3-(a+b+c))^2/3)) :
    a+b+c < 2.0085 := by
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
  have cut : p+q ≤ 1.785-0.40824*2.0085 := by linarith
  have u := pow_le_pow_left₀ (add_nonneg hp hq) cut 2

  have qv := pow_le_pow_left₀ (show 0 ≤ 3-(a+b+c) by linarith)
    (show 3-(a+b+c) ≤ 3-2.0085 by linarith only [hL]) 2
  linarith only [hw,bnd,u,qv]

theorem sharper (x : Space) (hx : grade 4 x) (unit : ‖x‖^2=1)
    (o : Antitone (occ x)) (tr : ∑ i, occ x i = 4) (s : ∑ i, occ x i^2 = 56/27)
    (diag : Diagonal x) : wt (coeff x) < 34/27 := by
  by_contra! h
  obtain ⟨am,jm⟩ := extreme92 _ _ _ h (high x hx unit tr s 0) (low x hx unit tr s 9)
  have big : 251/200 ≤ wt (coeff x) := by linarith only [h]
  obtain ⟨f,k⟩ := same_tail x hx unit diag o
  have floor : wt (coeff x) - remW x 9 ≤ 6*occ x 9*(1-occ x 9) := by
    have q := incident x hx 9
    rw [unit] at q
    unfold remW
    linarith only [q]
  have th := SharedR.first_cut _ _ _ _ big jm floor f
  have ti := SharedR.second_cut _ _ _ _ big jm floor k
  have tf : 0.76875 < occ x 5+1.2*occ x 7+1.6*occ x 9 := by
    by_contra! bad
    exact (not_lt.mpr bad) (SharedR.nested_cut _ _ _ _ _ big jm
      (o (show (7:Orb) ≤ 9 by decide)) (o (show (5:Orb) ≤ 7 by decide))
      floor (nested x hx unit diag o big th bad))
  have tm := three92 _ _ _ _ h am (o (show (0:Orb) ≤ 1 by decide))
    (o (show (1:Orb) ≤ 2 by decide)) (balanced_top3 x hx unit)
  rw [ten] at tr s
  apply not_lt.mpr h
  apply FourCut.tight_lower x hx unit
  simp only [FourCut.occupation,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [←add_assoc,←add_assoc]
  change 2.5958 ≤ occ x 0+occ x 1+occ x 2+occ x 3
  by_contra! bad
  have v := Transfer92.spectrum _ _ _ _ _ _ _ _ _ _ tr
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (sub_nonneg.mpr (o (by decide)))
    (sub_nonneg.mpr (o (by decide))) (by linarith only [am]) (by linarith only [jm])
    (by linarith only [bad]) (by linarith only [tm]) (by linarith only [th])
    (by linarith only [ti]) (by linarith only [tf])
  linarith only [v,s]

theorem unrestricted92 (x : Input) (unit : ∑ i, ‖x i‖^2 = 1) (p : P₁ x = 7/54) :
    972*P₂ x < 92 := by
  obtain ⟨U,_,hx,n,o,_,tr,s,w,diag⟩ := data x unit
  have full := sharper _ hx n o tr (by rw [s,p];norm_num) diag
  linarith only [full,w,p]

theorem real92 (x : Fin 210 → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (p : P₁ (fun i => (x i:ℂ)) = 7/54) : 972*P₂ (fun i => (x i:ℂ)) < 92 :=
  unrestricted92 _ (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using unit) p

#print axioms same_tail
#print axioms sharper
#print axioms unrestricted92
#print axioms real92
end CPair
