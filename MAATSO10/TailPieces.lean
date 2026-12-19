import MAATSO10.TenFurther
import MAATSO10.CloudEleven

/-! Quadratic polarization and disjoint support in subset coordinates. -/
noncomputable section
namespace MAAT.Fock.Tail
open MAAT.Cone
set_option maxHeartbeats 2400000

def part (X : Four) (i : Axis) (b : Bool) : Four :=
  if b then X - dilate X i 0 else dilate X i 0

def mix (X Y : Four) : Space := oct0 (X+Y) - oct0 X - oct0 Y

lemma eplus (X Y : Four) (i j k l : Axis) :
    e (X+Y) i j k l = e X i j k l + e Y i j k l := by
  unfold e pick
  split <;> simp [mul_add]

lemma eat_plus (X Y : Four) (y : Space) : eat (X+Y) y = eat X y + eat Y y := by
  simp only [eat,eplus,add_smul,Finset.sum_add_distrib,smul_add]

lemma eat_times (X : Four) (c : ℝ) (y : Space) : eat (c • X) y = c • eat X y := by
  simp only [eat,e_smul,mul_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

lemma amp_plus (X Y : Four) : amp0 (X+Y) = amp0 X + amp0 Y := by
  apply br_eq; intro y
  rw [amp_br,eat_plus,br_add,br_add,amp_br,amp_br]

lemma amp_times (c : ℝ) (X : Four) : amp0 (c • X) = c • amp0 X := by
  apply br_eq; intro y
  rw [amp_br,eat_times,br_smul,br_smul,amp_br]

lemma mix_br (X Y : Four) (y : Space) : br (mix X Y) y =
    br (eat X y) (amp0 Y)+br (eat Y y) (amp0 X) := by
  rw [mix,br_sub,br_sub,oct_br,oct_br,oct_br,eat_plus,amp_plus,br_add,
    br_flip _ (_+_),br_add,br_flip (amp0 X),br_flip (amp0 Y),
    br_flip _ (_+_),br_add,br_flip (amp0 X) (eat Y y),br_flip (amp0 Y) (eat Y y)]
  ring

lemma mix_comm (X Y : Four) : mix X Y = mix Y X := by
  rw [mix,mix,add_comm X Y,sub_right_comm]

lemma mix_add (X Y Z : Four) : mix (X+Y) Z = mix X Z + mix Y Z := by
  apply br_eq; intro y
  rw [br_add,mix_br,mix_br,mix_br,eat_plus,amp_plus,br_add,
    br_flip _ (_+_),br_add,br_flip (amp0 X),br_flip (amp0 Y)]
  ring

lemma mix_times (c : ℝ) (X Y : Four) : mix (c • X) Y = c • mix X Y := by
  apply br_eq; intro y
  rw [br_smul,mix_br,mix_br,eat_times,amp_times,br_smul,
    br_flip _ (_ • _),br_smul,br_flip (amp0 X)]
  ring

lemma oct_times (c : ℝ) (X : Four) : oct0 (c • X) = (c*c) • oct0 X := by
  apply br_eq; intro y
  rw [br_smul,oct_br,oct_br,eat_times,amp_times,br_smul,
    br_flip _ (_ • _),br_smul,br_flip (amp0 X)]
  ring

lemma part_sum (X : Four) (i : Axis) : part X i false + part X i true = X := by
  simp [part]

lemma part_at (X : Four) (i : Axis) (b : Bool) (s : Blade) :
    part X i b s = if decide (i ∈ s.val) = b then X s else 0 := by
  cases b <;> by_cases h : i ∈ s.val <;> simp [part,dilate,h]

lemma amp_part (X : Four) (i : Axis) (b : Bool) (s : Face) :
    amp0 (part X i b) s = if decide (i ∈ s) = b then amp0 X s else 0 := by
  have he := congrFun (amp_plus (part X i false) (part X i true)) s
  rw [part_sum,Pi.add_apply,show part X i false = dilate X i 0 from rfl,amp_dilate] at he
  cases b
  · change amp0 (dilate X i 0) s = _
    rw [amp_dilate]
    by_cases h : i ∈ s <;> simp [h]
  · by_cases h : i ∈ s <;> simp [h] at he ⊢ <;> linarith

lemma part_dilate (X : Four) (i : Axis) (u : ℝ) :
    dilate X i u = part X i false + u • part X i true := by
  funext s
  by_cases h : i ∈ s.val <;> simp [part_at,dilate,h]

lemma dil_mix (X Y : Four) (i : Axis) (u : ℝ) (s : Face) :
    mix (dilate X i u) (dilate Y i u) s =
    if i ∈ s then u * mix X Y s else mix X Y s := by
  have add : dilate X i u + dilate Y i u = dilate (X+Y) i u := by
    funext a; simp [dilate,mul_add]; split <;> ring
  simp only [mix,add,Pi.sub_apply,oct_dilate]
  split <;> ring

lemma oct_miss (X : Four) {i : Axis} {s : Face} (h : i ∉ s) :
    oct0 X s = oct0 (part X i false) s := by
  rw [show part X i false = dilate X i 0 from rfl,oct_dilate,if_neg h]

lemma mix_miss (X Y : Four) {i : Axis} {s : Face} (h : i ∉ s) :
    mix X Y s = mix (part X i false) (part Y i false) s := by
  exact ((dil_mix X Y i 0 s).trans (if_neg h)).symm

lemma oct_hit (X : Four) {i : Axis} {s : Face} (h : i ∈ s) :
    oct0 X s = mix (part X i false) (part X i true) s := by
  have h0 := oct_dilate X i 0 s
  have h1 := oct_dilate X i (-1) s
  have he := congrFun (show oct0 (part X i false + (-1:ℝ) • part X i true) =
      mix (part X i false) ((-1:ℝ) • part X i true) + oct0 (part X i false) +
      oct0 ((-1:ℝ) • part X i true) by unfold mix; abel) s
  rw [← part_dilate,h1,if_pos h,mix_comm,mix_times,mix_comm,oct_times] at he
  have e : oct0 (part X i false) s = 0 := by simpa [part,h] using h0
  have f := congrFun (show mix (part X i false) (part X i true) =
      oct0 X - oct0 (part X i false) - oct0 (part X i true) by rw [mix,part_sum]) s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Pi.sub_apply] at f
  linarith only [e,f,he]

lemma mix_hit (X Y : Four) {i : Axis} {s : Face} (h : i ∈ s) :
    mix X Y s = mix (part X i false) (part Y i true) s +
      mix (part X i true) (part Y i false) s := by
  have a (b : Bool) : part (X+Y) i b = part X i b + part Y i b := by
    funext k; simp only [part_at,Pi.add_apply]; split <;> ring
  change oct0 (X+Y) s - oct0 X s - oct0 Y s = _
  rw [oct_hit _ h,oct_hit X h,oct_hit Y h,a,a,mix_add,mix_comm (part X i false) (_+_),
    mix_add,mix_comm (part Y i false) (_+_),mix_add]
  simp only [Pi.add_apply]
  rw [mix_comm (part X i true) (part X i false),mix_comm (part Y i true) (part X i false),
    mix_comm (part Y i true) (part Y i false)]
  ring

end MAAT.Fock.Tail
