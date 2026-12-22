import Certificates
noncomputable section
namespace Columns
set_option maxHeartbeats 6500000
abbrev Four := Fin 4 → ℝ
def M : ℝ := 2999/2000
def R : ℝ := 245/1399

structure Frame (x a k : Four) (L : ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  order : x 1 ≤ x 0
  top : x 0+x 1 = L
  bot : x 2+x 3 = 1-L
  unit : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  tr : a 0+a 1+a 2+a 3 = 2
  first : M-1+x 0+x 3+|L-0.8| ≤ k 0
  second : M-1+x 1+x 3+|L-0.8| ≤ k 1
  floor : ∀ i, M-L+|L-0.8| ≤ k i

def price (x a k : Four) (i : Fin 4) := M-1+2*x i-loss R (k i) (a i)
theorem price_pos {x a k : Four} {L : ℝ} (f : Frame x a k L) (i : Fin 4) :
    0 ≤ price x a k i := by
  have b : R < k i := by
    have := f.floor i
    unfold M at this
    unfold R
    linarith only [this,le_abs_self (L-0.8)]
  have nn : 0 ≤ R := by unfold R; norm_num
  have pos : 0 < k i-R+R*a i := add_pos_of_pos_of_nonneg (sub_pos.mpr b) (mul_nonneg nn (f.unit i).1)
  have bd : loss R (k i) (a i) ≤ R := by
    apply (div_le_iff₀ pos).mpr
    linarith only [mul_nonneg nn (mul_nonneg (sub_nonneg.mpr b.le) (sub_nonneg.mpr (f.unit i).2))]
  unfold price M
  unfold R at *
  linarith only [bd,f.nn i]

theorem one {x a k : Four} {L : ℝ} (f : Frame x a k L) (i : Fin 4)
    {k0 p c u : ℝ} (h : Valid M R k0 p c u) (hp : 0 < p) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hk : R < k0) (lo : k0 ≤ k i) :
    x i ≤ (p*x i+c+u*a i)*price x a k i := by
  have nn : 0 ≤ R := by unfold R; norm_num
  have le := mono R R (k i) k0 (a i) (f.unit i).1 (f.unit i).2 nn le_rfl lo hk
  apply (charge _ _ _ _ _ _ _ (x i) nn hk hp h (f.unit i).1 (f.unit i).2).trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left le _) (add_nonneg
    (add_nonneg (mul_nonneg hp.le (f.nn i)) hc) (mul_nonneg hu (f.unit i).1))

theorem budget {x a k : Four} {L : ℝ} (f : Frame x a k L) :
    ∃ w : Four, (∀ i, 0 ≤ w i) ∧ (∑ i, w i ≤ 1+max 0 (0.8-L)) ∧
        ∀ i, x i ≤ w i*price x a k i := by
  have fl (i : Fin 4) : 1399/2000 ≤ k i := by
    have v := f.floor i
    unfold M at v
    linarith only [v,le_abs_self (L-0.8)]
  have fst := f.first
  have snd := f.second
  unfold M at fst snd
  have ab := neg_le_abs (L-0.8)
  have nn := abs_nonneg (L-0.8)
  have ax := f.nn 3
  have o := f.order
  have ht := f.top
  have hb := f.bot
  have t := f.tr
  have mx := le_max_left (0:ℝ) (0.8-L)
  have my := le_max_right (0:ℝ) (0.8-L)
  by_cases cut : x 0 ≤ 0.43
  · refine ⟨![(6957/25000)*x 0+(197403/1000000)+(4787/100000)*a 0,
      (6957/25000)*x 1+(98751/500000)+(4787/100000)*a 1,
      (54371/50000)*x 2+(3459/100000)+(4787/100000)*a 2,
      (54371/50000)*x 3+(3459/100000)+(4787/100000)*a 3],?_,?_,?_⟩
    · intro i
      have hx := f.nn i
      have ha := (f.unit i).1
      fin_cases i <;> norm_num at hx ha ⊢ <;> linarith! only [hx,ha]
    · simp [Fin.sum_univ_succ]
      linarith only [ht,hb,t,mx,my,cut]
    · intro i
      fin_cases i
      · exact one f 0 cert00 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (by linarith only [fst,snd,ab,nn,ax,o,ht,cut])
      · exact one f 1 cert01 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (by linarith only [fst,snd,ab,nn,ax,o,ht,cut])
      · exact one f 2 cert02 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (fl 2)
      · exact one f 3 cert02 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (fl 3)
  · refine ⟨![(25851/100000)*x 0+(51389/250000)+(191/4000)*a 0,
      (6083/20000)*x 1+(94187/500000)+(191/4000)*a 1,
      (54639/50000)*x 2+(8529/250000)+(191/4000)*a 2,
      (54639/50000)*x 3+(8529/250000)+(191/4000)*a 3],?_,?_,?_⟩
    · intro i
      have hx := f.nn i
      have ha := (f.unit i).1
      fin_cases i <;> norm_num at hx ha ⊢ <;> linarith! only [hx,ha]
    · simp [Fin.sum_univ_succ]
      linarith only [ht,hb,t,mx,my,cut]
    · intro i
      fin_cases i
      · exact one f 0 cert10 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (by linarith only [fst,snd,ab,nn,ax,o,ht,cut])
      · exact one f 1 cert11 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (fl 1)
      · exact one f 2 cert12 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (fl 2)
      · exact one f 3 cert12 (by norm_num) (by norm_num) (by norm_num) (by unfold R; norm_num) (fl 3)

#print axioms price_pos
#print axioms one
#print axioms budget
end Columns
