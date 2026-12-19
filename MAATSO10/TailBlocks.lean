import MAATSO10.TailSlice
/-! Exact 7+3 sector expansion of the field and the eight-form. -/
noncomputable section
namespace MAAT.Fock.Tail
open MAAT.Cone
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def piece (X : Four) (i j k : Bool) :=
  part (part (part X 7 i) 8 j) 9 k

def wt (i j k : Bool) : ℕ := i.toNat+j.toNat+k.toNat

def bits (s : Face) (f : Bool → Bool → Bool → α) :=
  f (decide ((7:Axis) ∈ s)) (decide ((8:Axis) ∈ s)) (decide ((9:Axis) ∈ s))

def reweight (X : Four) (f : ℕ → ℝ) : Four :=
  fun s => f (bits s.val wt) * X s

def rest (X : Four) (v : ℝ) := reweight X
  (fun t => if t=1 then 1 else if t=2 then v else 0)

def atom (X : Four) (i j k : Bool) := N (piece X i j k)
def a (X : Four) := atom X false false false
def b (X : Four) := atom X true false false + atom X false true false + atom X false false true
def c (X : Four) := atom X false true true + atom X true false true + atom X true true false
def d (X : Four) := atom X true true true
def H (X : Four) := T X 7 7 + T X 8 8 + T X 9 9
def L (X : Four) := en (portion X 0) + en (portion X 1) + en (portion X 2) +
  en (portion X 3) + en (portion X 4) + en (portion X 5) + en (portion X 6)

lemma piece_weight (X : Four) (f : ℕ → ℝ) (i j k : Bool) :
    piece (reweight X f) i j k = f (wt i j k) • piece X i j k := by
  funext s
  simp only [piece,part_at,reweight,bits,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp_all

lemma piece_rest (X : Four) (v : ℝ) (i j k : Bool) :
    piece (rest X v) i j k =
    (if wt i j k=1 then (1:ℝ) else if wt i j k=2 then v else 0) • piece X i j k :=
  piece_weight _ _ _ _ _

lemma amp_piece (X : Four) (i j k : Bool) (s : Face) :
    amp0 (piece X i j k) s =
    if decide ((9:Axis) ∈ s) = k then
      if decide ((8:Axis) ∈ s) = j then
        if decide ((7:Axis) ∈ s) = i then amp0 X s else 0
      else 0
    else 0 := by simp only [piece,amp_part]

lemma total (X : Four) : N X = a X + b X + c X + d X := by
  simp only [a,b,c,d,atom,← amp_norm,en,br,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;>
    by_cases j : (9:Axis) ∈ s <;> simp [amp_piece,h,i,j]

lemma tail (X : Four) : H X = b X + 2*c X + 3*d X := by
  simp only [H,b,c,d,atom,one_mass,← amp_norm,en,br,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;>
    by_cases j : (9:Axis) ∈ s <;> simp [amp_piece,mask,h,i,j] <;> ring

lemma rest_mass (X : Four) (v : ℝ) : N (rest X v) = b X + v^2*c X := by
  rw [total]
  simp only [a,b,c,d,atom,piece_rest,N_scale]
  norm_num [wt]
  ring

lemma empty_oct (X : Four) (s : Face)
    (h : (7:Axis) ∉ s) (i : (8:Axis) ∉ s) (j : (9:Axis) ∉ s) :
    oct0 X s = 0 := by
  have lev : ∑ k, put k (take k (oct0 X)) = (↑(8:ℕ):ℝ) • oct0 X := oct0_level X
  have eq := congrFun lev s
  simp only [Finset.sum_apply,occupation,Pi.smul_apply,smul_eq_mul] at eq
  have sub : s ⊆ ({0,1,2,3,4,5,6} : Finset Axis) := by
    intro x hx
    fin_cases x <;> first | decide | contradiction
  have hc : s.card ≤ 7 := (Finset.card_le_card sub).trans (by decide)
  have he : (s.card:ℝ) ≤ 7 := by exact_mod_cast hc
  by_contra hn
  have ht := mul_right_cancel₀ hn eq
  norm_num at ht
  linarith

def f (X : Four) (i j k : Bool) :=
  mix (piece X false false false) (piece X i j k)
def g (X : Four) (i j k : Bool) :=
  if i then
    if j then
      if k then
        mix (piece X false false true) (piece X true true false) +
        mix (piece X false true false) (piece X true false true) +
        mix (piece X false true true) (piece X true false false)
      else mix (piece X false true false) (piece X true false false)
    else if k then mix (piece X false false true) (piece X true false false) else 0
  else if j && k then mix (piece X false false true) (piece X false true false) else 0

lemma mix_both (v w : ℝ) (X Y : Four) :
    mix (v • X) (w • Y) = (v*w) • mix X Y := by
  rw [mix_times,mix_comm,mix_times,mix_comm,smul_smul]

def main (X : Four) (s : Face) := bits s (f X) s
def rem (X : Four) (s : Face) := bits s (g X) s
def degree (s : Face) := bits s wt

lemma expansion (X : Four) (s : Face) :
    oct0 X s = (if degree s = 0 then 0 else main X s) + rem X s := by
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;> by_cases j : (9:Axis) ∈ s
  · rw [oct_hit _ h]
    rw [mix_hit _ _ i]
    rw [mix_hit _ _ j,mix_hit (part (part X 7 false) 8 true) _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
    ring
  · rw [oct_hit _ h]
    rw [mix_hit _ _ i]
    rw [mix_miss _ _ j,mix_miss (part (part X 7 false) 8 true) _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
  · rw [oct_hit _ h]
    rw [mix_miss _ _ i]
    rw [mix_hit _ _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
  · rw [oct_hit _ h]
    rw [mix_miss _ _ i]
    rw [mix_miss _ _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
  · rw [oct_miss _ h]
    rw [oct_hit _ i]
    rw [mix_hit _ _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
  · rw [oct_miss _ h]
    rw [oct_hit _ i]
    rw [mix_miss _ _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
  · rw [oct_miss _ h]
    rw [oct_miss _ i]
    rw [oct_hit _ j]
    simp [degree,bits,wt,main,rem,g,f,piece,h,i,j]
  · rw [empty_oct X s h i j]
    simp [degree,bits,wt,rem,g,h,i,j]

lemma mixed_right (X Y : Four) (v : ℝ) : mix X (v • Y) = v • mix X Y := by
  rw [mix_comm,mix_times,mix_comm]

lemma zero_mix (Y : Four) : mix 0 Y = 0 := (mix_comm _ _).trans (mix_zero _)

lemma rem_scale (X : Four) (v : ℝ) (s : Face) :
    oct0 (rest X v) s = if degree s = 3 then v*rem X s else rem X s := by
  rw [expansion]
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;> by_cases j : (9:Axis) ∈ s <;>
    simp [degree,bits,wt,main,rem,g,f,h,i,j,piece_rest,zero_mix,mix_times,mixed_right]
  ring

lemma rem_low (X : Four) (s : Face) (h0 : degree s ≤ 1) : rem X s = 0 := by
  by_cases h : (7:Axis) ∈ s <;> by_cases i : (8:Axis) ∈ s <;> by_cases j : (9:Axis) ∈ s <;>
    simp [degree,bits,wt,rem,g,h,i,j] at h0 ⊢

lemma degree_le (s : Face) : degree s ≤ 3 := by
  unfold degree bits wt
  cases decide ((7:Axis) ∈ s) <;> cases decide ((8:Axis) ∈ s) <;>
    cases decide ((9:Axis) ∈ s) <;> decide

end MAAT.Fock.Tail
