import MAATSO10.ElevenChallenge
import MAATSO10.CloudTwelfth

/-! Four-axis occupation grading, independent of any spectral assumption. -/
noncomputable section
namespace MAAT.Fock.Cut
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

def hit (i : Axis) (s : Face) : ℕ := if i ∈ s then 1 else 0
def deg (s : Face) := hit 6 s + hit 7 s + hit 8 s + hit 9 s
def H (X : Four) := T X 6 6 + T X 7 7 + T X 8 8 + T X 9 9
def block (X : Four) (j : ℕ) : Four := fun s => if deg s.val = j then X s else 0
def stretch (X : Four) := dilate (dilate (dilate (dilate X 6 2) 7 2) 8 2) 9 2
def layer (x : Space) (j : ℕ) := ∀ s, deg s ≠ j → x s = 0

lemma limit (s : Face) : deg s ≤ 4 := by
  unfold deg hit
  split_ifs <;> decide

lemma fields (X : Four) :
    X = block X 0 + block X 1 + block X 2 + block X 3 + block X 4 := by
  funext s
  have he := limit s.val
  interval_cases h : deg s.val <;> simp [block,h]

lemma stretch_at (X : Four) (s : Blade) : stretch X s = 2^deg s.val*X s := by
  simp only [stretch,dilate,deg,hit,pow_add]
  split_ifs <;> ring

lemma stretch_block (X : Four) (j : ℕ) :
    stretch (block X j) = (2^j:ℝ) • block X j := by
  funext s
  rw [stretch_at]
  simp only [block,Pi.smul_apply,smul_eq_mul]
  split <;> simp_all

lemma different {a b : ℕ} (h : a ≠ b) {z : ℝ} (hz : 2^a*z = 2^b*z) : z = 0 := by
  by_contra hn
  exact h ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective (mul_right_cancel₀ hn hz))

lemma amp_layer (X : Four) (j : ℕ) : layer (amp0 (block X j)) j := by
  intro s h
  have he : amp0 (stretch (block X j)) s = 2^deg s*amp0 (block X j) s := by
    simp only [stretch,amp_dilate,deg,hit,pow_add]
    split_ifs <;> ring
  rw [stretch_block,amp_times,Pi.smul_apply,smul_eq_mul] at he
  exact different h he.symm

lemma mix_layer (X : Four) (i j : ℕ) :
    layer (mix (block X i) (block X j)) (i+j) := by
  intro s h
  have he : mix (stretch (block X i)) (stretch (block X j)) s =
      2^deg s*mix (block X i) (block X j) s := by
    simp only [stretch,dil_mix,deg,hit,pow_add]
    split_ifs <;> ring
  rw [stretch_block,stretch_block,mix_both,Pi.smul_apply,smul_eq_mul,← pow_add] at he
  exact different h he.symm

lemma oct_layer (X : Four) (i : ℕ) : layer (oct0 (block X i)) (i+i) := by
  intro s h
  have he : oct0 (stretch (block X i)) s = 2^deg s*oct0 (block X i) s := by
    simp only [stretch,oct_dilate,deg,hit,pow_add]
    split_ifs <;> ring
  rw [stretch_block,oct_times,Pi.smul_apply,smul_eq_mul,← pow_add] at he
  exact different h he.symm

lemma amp_block (X : Four) (j : ℕ) (s : Face) :
    amp0 (block X j) s = if deg s = j then amp0 X s else 0 := by
  split
  · next h =>
      have he := congrArg (fun x => amp0 x s) (fields X)
      dsimp only at he
      simp only [amp_plus,Pi.add_apply] at he
      subst j
      have hh := limit s
      interval_cases k : deg s <;>
        grind [amp_layer,layer]
  · exact amp_layer X j s (by assumption)

lemma small_oct (X : Four) (s : Face) (h : deg s < 2) : oct0 X s = 0 := by
  have lev : ∑ k, put k (take k (oct0 X)) = (↑(8:ℕ):ℝ) • oct0 X := oct0_level X
  have eq := congrFun lev s
  simp only [Finset.sum_apply,occupation,Pi.smul_apply,smul_eq_mul] at eq
  have hc : s.card ≤ 7 := by
    have hu : s ⊆ ({0,1,2,3,4,5} : Finset Axis) ∪ (s ∩ {6,7,8,9}) := by
      intro i hi
      fin_cases i <;> simp <;> exact hi
    have hb : (s ∩ ({6,7,8,9} : Finset Axis)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hi hj
      unfold deg hit at h
      rcases hi with ⟨hi,h1|h1|h1|h1⟩ <;> rcases hj with ⟨hj,h2|h2|h2|h2⟩ <;>
        subst i <;> subst j <;> first | rfl | (simp [hi,hj] at h; omega)
    exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (by decide : ({0,1,2,3,4,5} : Finset Axis).card ≤ 6) hb))
  have he : (s.card:ℝ) ≤ 7 := by exact_mod_cast hc
  by_contra hn
  have ht := mul_right_cancel₀ hn eq
  norm_num at ht
  linarith

end MAAT.Fock.Cut
