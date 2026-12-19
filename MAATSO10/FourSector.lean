import MAATSO10.FourProduct
/-! Isolation of the degree-two part of the exterior square. -/
noncomputable section
namespace MAAT.Fock.Cut
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def massAt (X : Four) (j : ℕ) := N (block X j)
def high (X : Four) := block X 3 + block X 4
def U (X : Four) := block X 1 + block X 2 + high X
def J2 (X : Four) := mix (block X 0) (block X 2)
def G2 (X : Four) := mix (block X 0) (high X)
def K (X : Four) := oct0 (block X 1)
def restY (X : Four) := oct0 (U X) - K X

lemma totals (X : Four) :
    N X = massAt X 0 + N (U X) ∧
    N (U X) = massAt X 1 + massAt X 2 + massAt X 3 + massAt X 4 ∧
    N (high X) = massAt X 3 + massAt X 4 ∧
    H X = massAt X 1 + 2*massAt X 2 + 3*massAt X 3 + 4*massAt X 4 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [H,U,high,massAt,one_mass,← amp_norm,amp_plus,en,br,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply,amp_block]
  all_goals try (have hh := limit s; interval_cases h : deg s <;> norm_num [h]; done)
  by_cases a : (6:Axis) ∈ s <;> by_cases b : (7:Axis) ∈ s <;>
    by_cases c : (8:Axis) ∈ s <;> by_cases d : (9:Axis) ∈ s <;>
    norm_num [deg,hit,mask,a,b,c,d] <;> ring

lemma mix_right (X Y Z : Four) : mix X (Y+Z) = mix X Y + mix X Z := by
  rw [mix_comm,mix_add,mix_comm Y,mix_comm Z]

lemma oct_add (X Y : Four) : oct0 (X+Y) = oct0 X + oct0 Y + mix X Y := by
  unfold mix
  abel

lemma expansion (X : Four) : oct0 X = (J2 X + K X) + (G2 X + restY X) := by
  have ha := zero_head (head X).1 (head X).2.1 (head X).2.2
  have hab : mix (block X 0) (block X 1) = 0 := by
    funext s
    by_cases h : deg s = 1
    · have h1 : deg s < 2 := by omega
      simp only [mix,Pi.sub_apply,small_oct _ s h1,sub_zero,Pi.zero_apply]
    · exact mix_layer X 0 1 s h
  have h : X = block X 0 + U X := by
    unfold U high
    rw [← add_assoc,← add_assoc,← add_assoc]
    exact fields X
  have hm : mix (block X 0) (U X) = J2 X + G2 X := by
    rw [U,mix_right,mix_right,hab,zero_add]; rfl
  calc
    _ = oct0 (block X 0 + U X) := congrArg oct0 h
    _ = _ := by rw [oct_add,hm,ha,restY]; abel

lemma other (X : Four) (s : Face) (hs : deg s = 2) :
    G2 X s = 0 ∧ restY X s = 0 := by
  have hm (i j : ℕ) (h : i+j ≠ 2) := mix_layer X i j s (by omega)
  have ho (i : ℕ) (h : i+i ≠ 2) := oct_layer X i s (by omega)
  simp only [restY,G2,U,high,K,oct_add,mix_right,mix_add,Pi.add_apply,Pi.sub_apply,
    hm 0 3 (by decide),hm 0 4 (by decide),hm 1 2 (by decide),hm 1 3 (by decide),
    hm 1 4 (by decide),hm 2 3 (by decide),hm 2 4 (by decide),hm 3 4 (by decide),
    ho 2 (by decide),ho 3 (by decide),ho 4 (by decide),add_zero,sub_self,and_self]

theorem separated (X : Four) (s : Face) :
    (if deg s = 2 then oct0 X s else 0) = J2 X s + K X s := by
  by_cases h : deg s = 2
  · rw [if_pos h,expansion,Pi.add_apply,Pi.add_apply,Pi.add_apply,
      (other X s h).1,(other X s h).2,add_zero,add_zero]
  · rw [if_neg h,J2,K,mix_layer X 0 2 s h,oct_layer X 1 s h,zero_add]

lemma ortho (x y : Space) (h : ∀ s, x s = 0 ∨ y s = 0) :
    en (x+y) = en x + en y := by
  simp only [en,br,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases h s with he|he <;> simp [he]

lemma energy (X : Four) :
    wedgeSq X = en (J2 X + K X) + en (G2 X + restY X) ∧
    en (oct0 (U X)) = en (K X) + en (restY X) ∧
    en (J2 X + G2 X) = en (J2 X) + en (G2 X) := by
  refine ⟨?_,?_,?_⟩
  · rw [← oct_norm,expansion]
    apply ortho; intro s
    by_cases h : deg s = 2
    · exact Or.inr (by simp [(other X s h).1,(other X s h).2])
    · exact Or.inl (by rw [Pi.add_apply,← separated,if_neg h])
  · conv_lhs => rw [show oct0 (U X) = K X + restY X by unfold restY; abel]
    apply ortho; intro s
    by_cases h : deg s = 2
    · exact Or.inr (other X s h).2
    · exact Or.inl (oct_layer X 1 s h)
  · apply ortho; intro s
    by_cases h : deg s = 2
    · exact Or.inr (other X s h).1
    · exact Or.inl (mix_layer X 0 2 s h)

end MAAT.Fock.Cut
