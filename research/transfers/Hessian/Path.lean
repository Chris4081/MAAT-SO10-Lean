import Hessian.Inverse
import Hessian.Lift

/-! Local analytic continuation by perturbing only the nineteenth equation.
The control parameter at this stage is the difference of the two objectives. -/
noncomputable section
namespace BranchTransfer
open PairBox Filter
open scoped Topology ContDiff
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

/-- The gap and numerical separations from the original certificate hold
on the entire cube. In particular they hold for a perturbed last equation. -/
def Chart (z : X) :=
  gap (minus z) ∧ gap (plus z) ∧
  2.56204556485920824162892578 < z 18 ∧ z 18 < 2.56204556485920824162892580 ∧
  0.014752148 < z 9/18 ∧ z 9/18 < 0.014752160 ∧
  0.021572778 < z 17/18 ∧ z 17/18 < 0.021572790 ∧
  0.7 < degree (minus z) 0 ∧ degree (plus z) 0 < 0.65 ∧
  (∀ i, 0 < minus z i) ∧ (∀ i, 0 < plus z i)

theorem chart (u : X) (h : ‖u‖ ≤ 1) : Chart (actual u) := by
  have b (i : Fin 19) : -1 ≤ u i ∧ u i ≤ 1 := by
    exact abs_le.mp (by simpa using (norm_le_pi_norm u i).trans h)
  have l0 : (6482193361278736491739/10000000000000000000000:ℝ) ≤ actual u 0 := by norm_num [actual,show center 0 = 648219336127873649174017247125082613 by rfl];linarith only [(b 0).1,(b 0).2]
  have r0 : (6482193361278736491742/10000000000000000000000:ℝ) ≥ actual u 0 := by norm_num [actual,show center 0 = 648219336127873649174017247125082613 by rfl];linarith only [(b 0).1,(b 0).2]
  have ll0 := pow_le_pow_left₀ (by norm_num : 0 ≤ (6482193361278736491739/10000000000000000000000:ℝ)) l0 2
  have rr0 := pow_le_pow_left₀ (show 0 ≤ actual u 0 by linarith only [l0]) r0 2
  have l1 : (4636286360256503939817/10000000000000000000000:ℝ) ≤ actual u 1 := by norm_num [actual,show center 1 = 463628636025650393981823205134879900 by rfl];linarith only [(b 1).1,(b 1).2]
  have r1 : (4636286360256503939820/10000000000000000000000:ℝ) ≥ actual u 1 := by norm_num [actual,show center 1 = 463628636025650393981823205134879900 by rfl];linarith only [(b 1).1,(b 1).2]
  have ll1 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4636286360256503939817/10000000000000000000000:ℝ)) l1 2
  have rr1 := pow_le_pow_left₀ (show 0 ≤ actual u 1 by linarith only [l1]) r1 2
  have l2 : (2074946716561927424984/10000000000000000000000:ℝ) ≤ actual u 2 := by norm_num [actual,show center 2 = 207494671656192742498551232601357403 by rfl];linarith only [(b 2).1,(b 2).2]
  have r2 : (2074946716561927424987/10000000000000000000000:ℝ) ≥ actual u 2 := by norm_num [actual,show center 2 = 207494671656192742498551232601357403 by rfl];linarith only [(b 2).1,(b 2).2]
  have ll2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2074946716561927424984/10000000000000000000000:ℝ)) l2 2
  have rr2 := pow_le_pow_left₀ (show 0 ≤ actual u 2 by linarith only [l2]) r2 2
  have l3 : (2340463381162319091670/10000000000000000000000:ℝ) ≤ actual u 3 := by norm_num [actual,show center 3 = 234046338116231909167138392502037001 by rfl];linarith only [(b 3).1,(b 3).2]
  have r3 : (2340463381162319091673/10000000000000000000000:ℝ) ≥ actual u 3 := by norm_num [actual,show center 3 = 234046338116231909167138392502037001 by rfl];linarith only [(b 3).1,(b 3).2]
  have ll3 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2340463381162319091670/10000000000000000000000:ℝ)) l3 2
  have rr3 := pow_le_pow_left₀ (show 0 ≤ actual u 3 by linarith only [l3]) r3 2
  have l4 : (2059233946270270300916/10000000000000000000000:ℝ) ≤ actual u 4 := by norm_num [actual,show center 4 = 205923394627027030091747042112392950 by rfl];linarith only [(b 4).1,(b 4).2]
  have r4 : (2059233946270270300919/10000000000000000000000:ℝ) ≥ actual u 4 := by norm_num [actual,show center 4 = 205923394627027030091747042112392950 by rfl];linarith only [(b 4).1,(b 4).2]
  have ll4 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2059233946270270300916/10000000000000000000000:ℝ)) l4 2
  have rr4 := pow_le_pow_left₀ (show 0 ≤ actual u 4 by linarith only [l4]) r4 2
  have l5 : (2388602115846255221994/10000000000000000000000:ℝ) ≤ actual u 5 := by norm_num [actual,show center 5 = 238860211584625522199500602418439858 by rfl];linarith only [(b 5).1,(b 5).2]
  have r5 : (2388602115846255221997/10000000000000000000000:ℝ) ≥ actual u 5 := by norm_num [actual,show center 5 = 238860211584625522199500602418439858 by rfl];linarith only [(b 5).1,(b 5).2]
  have ll5 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2388602115846255221994/10000000000000000000000:ℝ)) l5 2
  have rr5 := pow_le_pow_left₀ (show 0 ≤ actual u 5 by linarith only [l5]) r5 2
  have l6 : (1582944217082616404445/10000000000000000000000:ℝ) ≤ actual u 6 := by norm_num [actual,show center 6 = 158294421708261640444692131900997331 by rfl];linarith only [(b 6).1,(b 6).2]
  have r6 : (1582944217082616404448/10000000000000000000000:ℝ) ≥ actual u 6 := by norm_num [actual,show center 6 = 158294421708261640444692131900997331 by rfl];linarith only [(b 6).1,(b 6).2]
  have ll6 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1582944217082616404445/10000000000000000000000:ℝ)) l6 2
  have rr6 := pow_le_pow_left₀ (show 0 ≤ actual u 6 by linarith only [l6]) r6 2
  have l9 : (2655387659060014795210/10000000000000000000000:ℝ) ≤ actual u 9 := by norm_num [actual,show center 9 = 265538765906001479521168462343109291 by rfl];linarith only [(b 9).1,(b 9).2]
  have r9 : (2655387659060014795213/10000000000000000000000:ℝ) ≥ actual u 9 := by norm_num [actual,show center 9 = 265538765906001479521168462343109291 by rfl];linarith only [(b 9).1,(b 9).2]
  have l10 : (6899045928042842284883/10000000000000000000000:ℝ) ≤ actual u 10 := by norm_num [actual,show center 10 = 689904592804284228488480234138361547 by rfl];linarith only [(b 10).1,(b 10).2]
  have r10 : (6899045928042842284886/10000000000000000000000:ℝ) ≥ actual u 10 := by norm_num [actual,show center 10 = 689904592804284228488480234138361547 by rfl];linarith only [(b 10).1,(b 10).2]
  have ll10 := pow_le_pow_left₀ (by norm_num : 0 ≤ (6899045928042842284883/10000000000000000000000:ℝ)) l10 2
  have rr10 := pow_le_pow_left₀ (show 0 ≤ actual u 10 by linarith only [l10]) r10 2
  have l11 : (1267346052341338415855/10000000000000000000000:ℝ) ≤ actual u 11 := by norm_num [actual,show center 11 = 126734605234133841585670364143478211 by rfl];linarith only [(b 11).1,(b 11).2]
  have r11 : (1267346052341338415858/10000000000000000000000:ℝ) ≥ actual u 11 := by norm_num [actual,show center 11 = 126734605234133841585670364143478211 by rfl];linarith only [(b 11).1,(b 11).2]
  have ll11 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1267346052341338415855/10000000000000000000000:ℝ)) l11 2
  have rr11 := pow_le_pow_left₀ (show 0 ≤ actual u 11 by linarith only [l11]) r11 2
  have l12 : (2724714516041130921086/10000000000000000000000:ℝ) ≤ actual u 12 := by norm_num [actual,show center 12 = 272471451604113092108767328434534339 by rfl];linarith only [(b 12).1,(b 12).2]
  have r12 : (2724714516041130921089/10000000000000000000000:ℝ) ≥ actual u 12 := by norm_num [actual,show center 12 = 272471451604113092108767328434534339 by rfl];linarith only [(b 12).1,(b 12).2]
  have ll12 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2724714516041130921086/10000000000000000000000:ℝ)) l12 2
  have rr12 := pow_le_pow_left₀ (show 0 ≤ actual u 12 by linarith only [l12]) r12 2
  have l13 : (1338699826777338081159/10000000000000000000000:ℝ) ≤ actual u 13 := by norm_num [actual,show center 13 = 133869982677733808116047648523259641 by rfl];linarith only [(b 13).1,(b 13).2]
  have r13 : (1338699826777338081162/10000000000000000000000:ℝ) ≥ actual u 13 := by norm_num [actual,show center 13 = 133869982677733808116047648523259641 by rfl];linarith only [(b 13).1,(b 13).2]
  have ll13 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1338699826777338081159/10000000000000000000000:ℝ)) l13 2
  have rr13 := pow_le_pow_left₀ (show 0 ≤ actual u 13 by linarith only [l13]) r13 2
  have l14 : (3988774501254333995812/10000000000000000000000:ℝ) ≤ actual u 14 := by norm_num [actual,show center 14 = 398877450125433399581303623187148941 by rfl];linarith only [(b 14).1,(b 14).2]
  have r14 : (3988774501254333995815/10000000000000000000000:ℝ) ≥ actual u 14 := by norm_num [actual,show center 14 = 398877450125433399581303623187148941 by rfl];linarith only [(b 14).1,(b 14).2]
  have ll14 := pow_le_pow_left₀ (by norm_num : 0 ≤ (3988774501254333995812/10000000000000000000000:ℝ)) l14 2
  have rr14 := pow_le_pow_left₀ (show 0 ≤ actual u 14 by linarith only [l14]) r14 2
  have l17 : (3883101080428557863937/10000000000000000000000:ℝ) ≤ actual u 17 := by norm_num [actual,show center 17 = 388310108042855786393857981936834948 by rfl];linarith only [(b 17).1,(b 17).2]
  have r17 : (3883101080428557863940/10000000000000000000000:ℝ) ≥ actual u 17 := by norm_num [actual,show center 17 = 388310108042855786393857981936834948 by rfl];linarith only [(b 17).1,(b 17).2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [degree,minus] <;> linarith only [ll0,rr0, ll1,rr1, ll2,rr2, ll3,rr3, ll4,rr4, ll5,rr5, ll6,rr6]
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [degree,plus] <;> linarith only [ll10,rr10, ll11,rr11, ll12,rr12, ll13,rr13, ll14,rr14]
  · norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl];linarith only [(b 18).1]
  · norm_num [actual,show center 18 = 2562045564859208241628925788286606079 by rfl];linarith only [(b 18).2]
  · linarith only [l9]
  · linarith only [r9]
  · linarith only [l17]
  · linarith only [r17]
  · simp [degree,minus];linarith only [ll0,ll1,ll2]
  · simp [degree,plus];linarith only [rr10,rr11,rr12]
  · intro j; fin_cases j <;> simp [minus] <;> linarith only [l0,l1,l2,l3,l4,l5,l6]
  · intro j; fin_cases j <;> simp [plus] <;> linarith only [l10,l11,l12,l13,l14]

theorem target_zero : target 0 = 0 := by simp [target]
theorem target_smooth : ContDiff ℝ ω target := by
  exact (contDiff_id.div_const (den:ℝ)).smul contDiff_const

theorem actual_smooth : ContDiff ℝ ω actual := by
  rw [contDiff_pi]
  intro i
  exact (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))).div_const _

/-- No additional existence or Jacobian assumption. -/
theorem analytic_path :
    ∃ z : ℝ → X, ContDiffAt ℝ ω z 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), Stationary (z r) ∧ Chart (z r) ∧
        10^144 * ((W (minus (z r)) - W (plus (z r))) / 4) = r := by
  obtain ⟨u,⟨hu,fix⟩,_⟩ := crossingBox
  obtain ⟨g,hg,h0,inv⟩ := invert_step matrix den (by decide) small u hu fix
  have smooth : ContDiffAt ℝ ω (g ∘ target) 0 :=
    (show ContDiffAt ℝ ω g (target 0) by rw [target_zero]; exact hg).comp 0
      target_smooth.contDiffAt
  refine ⟨actual ∘ g ∘ target, actual_smooth.contDiffAt.comp 0 smooth, ?_⟩
  have inside : ‖u‖ < 1 := by
    refine lt_of_le_of_lt ?_ (show (1:ℝ)/2 < 1 by norm_num)
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    intro i
    have d : (0:ℝ) < den := by norm_num [den]
    have a : (2:ℝ)*sizeR (matrix i)<den := by exact_mod_cast small i
    have b := (rowGood (matrix i)).1 u hu
    rw [← fix, abs_mul, abs_of_pos d] at b
    rw [Real.norm_eq_abs]
    apply (mul_le_mul_iff_right₀ d).mp
    linarith only [b,a]
  have hi : ‖(g ∘ target) 0‖ < 1 := by rw [Function.comp_apply,target_zero,h0];exact inside
  have toZero : Tendsto target (𝓝 0) (𝓝 0) := by
    simpa only [target_zero] using target_smooth.continuous.tendsto 0
  filter_upwards [toZero.eventually inv,smooth.continuousAt.norm.eventually
    (gt_mem_nhds hi)] with r hr h
  have e := lifted (g (target r)) r hr
  exact ⟨e.1,chart _ (le_of_lt (show ‖g (target r)‖ < 1 from h)),e.2⟩

end BranchTransfer

#print axioms BranchTransfer.analytic_path
