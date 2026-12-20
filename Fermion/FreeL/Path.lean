import FreeL.Base
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 3200000
def walk (x : PairAmp) (i j : V) :=
  ∑ r : V, ∑ s : V, edge x i r * edge x r s * edge x s j

lemma reverse_walk (x : PairAmp) (i j : V) : walk x i j = walk x j i := by
  unfold walk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [flip x i v,flip x v u,flip x u j]
  ring

/- At an absent edge the normal equation is the weighted three-step walk. -/

lemma walk01 (x : PairAmp) (a b : ℝ) (miss : edge x 0 1 = 0) :
    walk x 0 1 = normal x a b 0 0 := by
  change x 0 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk02 (x : PairAmp) (a b : ℝ) (miss : edge x 0 2 = 0) :
    walk x 0 2 = normal x a b 0 1 := by
  change x 1 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk03 (x : PairAmp) (a b : ℝ) (miss : edge x 0 3 = 0) :
    walk x 0 3 = normal x a b 0 2 := by
  change x 2 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk04 (x : PairAmp) (a b : ℝ) (miss : edge x 0 4 = 0) :
    walk x 0 4 = normal x a b 0 3 := by
  change x 3 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk12 (x : PairAmp) (a b : ℝ) (miss : edge x 1 2 = 0) :
    walk x 1 2 = normal x a b 0 4 := by
  change x 4 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk13 (x : PairAmp) (a b : ℝ) (miss : edge x 1 3 = 0) :
    walk x 1 3 = normal x a b 0 5 := by
  change x 5 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk14 (x : PairAmp) (a b : ℝ) (miss : edge x 1 4 = 0) :
    walk x 1 4 = normal x a b 0 6 := by
  change x 6 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk23 (x : PairAmp) (a b : ℝ) (miss : edge x 2 3 = 0) :
    walk x 2 3 = normal x a b 0 7 := by
  change x 7 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk24 (x : PairAmp) (a b : ℝ) (miss : edge x 2 4 = 0) :
    walk x 2 4 = normal x a b 0 8 := by
  change x 8 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

lemma walk34 (x : PairAmp) (a b : ℝ) (miss : edge x 3 4 = 0) :
    walk x 3 4 = normal x a b 0 9 := by
  change x 9 = 0 at miss
  simp [walk, Fin.sum_univ_succ, edge, normal, haf, miss]
  ring

theorem walk_zero (x : PairAmp) (a b : ℝ) (st : normal x a b 0 = 0)
    (i j : V) (ne : i ≠ j) (miss : edge x i j = 0) : walk x i j = 0 := by
  wlog lt : i < j generalizing i j
  · rw [reverse_walk]; exact this j i ne.symm ((flip x j i).trans miss) (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  fin_cases i <;> fin_cases j <;> norm_num at lt
  · exact (walk01 x a b miss).trans (congrFun st 0)
  · exact (walk02 x a b miss).trans (congrFun st 1)
  · exact (walk03 x a b miss).trans (congrFun st 2)
  · exact (walk04 x a b miss).trans (congrFun st 3)
  · exact (walk12 x a b miss).trans (congrFun st 4)
  · exact (walk13 x a b miss).trans (congrFun st 5)
  · exact (walk14 x a b miss).trans (congrFun st 6)
  · exact (walk23 x a b miss).trans (congrFun st 7)
  · exact (walk24 x a b miss).trans (congrFun st 8)
  · exact (walk34 x a b miss).trans (congrFun st 9)

theorem path_rule (x : PairAmp) (nn : ∀ i, 0 ≤ x i) (a b : ℝ) (st : normal x a b 0 = 0)
    (i r s j : V) (ne : i ≠ j) (u : 0 < edge x i r) (v : 0 < edge x r s)
    (w : 0 < edge x s j) : 0 < edge x i j := by
  have pos : ∀ i j, 0 ≤ edge x i j := by
    intro k l; fin_cases k <;> fin_cases l <;> simp [edge,nn]
  have z : 0 < walk x i j := by
    unfold walk
    apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (pos _ _) (pos _ _)) (pos _ _))
    exact ⟨r, Finset.mem_univ _, Finset.sum_pos'
      (fun l _ => mul_nonneg (mul_nonneg (pos _ _) (pos _ _)) (pos _ _))
      ⟨s,Finset.mem_univ _,mul_pos (mul_pos u v) w⟩⟩
  exact lt_of_le_of_ne (pos i j) fun h => z.ne' (walk_zero x a b st i j ne h.symm)

/- Sharper boundary estimate for the 2-by-3 support in this ordering. -/
theorem bipartite (x : PairAmp) (h : Feasible x)
    (m0 : x 0=0) (m7 : x 7=0) (m8 : x 8=0) (m9 : x 9=0) :
    W x ≤ 208/189 := by
  let r := mass3 (left3 x)
  let t := mass3 (right3 x)
  have n : r+t=1 := by
    have e := h.1
    simp [N,Fin.sum_univ_succ,m0,m7,m8,m9] at e
    simp [r,t,mass3,left3,right3]
    linarith
  have dx : 27*(r^2+t^2+(x 1^2+x 4^2)^2+(x 2^2+x 5^2)^2+(x 3^2+x 6^2)^2) = 28 := by
    have e := h.2
    simp [D,Fin.sum_univ_succ,degree,m0,m7,m8,m9] at e
    simp [r,t,mass3,left3,right3]
    linarith only [e]
  have wx : W x=4*mass3 (cross3 (left3 x) (right3 x)) := by
    simp [W,haf,Fin.sum_univ_succ,m0,m7,m8,m9,cross3,mass3,left3,right3]
    ring
  have h1 : W x ≤ 25/27+(r-t)^2 := by
    have n2 : (r+t)^2=1 := by rw [n];norm_num
    have ns : (r+t)^2 = ((x 1^2+x 4^2)+(x 2^2+x 5^2)+(x 3^2+x 6^2))^2 := by
      simp [r,t,mass3,left3,right3]; ring
    simp [mass3,cross3,left3,right3] at wx
    linarith only [dx,n2,ns,wx,sq_nonneg (x 1*x 2-x 4*x 5),
      sq_nonneg (x 1*x 3-x 4*x 6),sq_nonneg (x 2*x 3-x 5*x 6)]
  have h2 : W x ≤ (4/3)*(1-(r-t)^2) := by
    have n2 : (r+t)^2=1 := by rw [n];norm_num
    have a := cs3 (left3 x) (right3 x)
    change dot3 _ _ ^ 2 ≤ r*t at a
    have eq : r*t = (x 1^2+x 2^2+x 3^2)*(x 4^2+x 5^2+x 6^2) := rfl
    simp [dot3,cross3,mass3,left3,right3] at a wx
    linarith only [wx,n2,a,eq,sq_nonneg (x 1*x 4-x 2*x 5),
      sq_nonneg (x 1*x 4-x 3*x 6),sq_nonneg (x 2*x 5-x 3*x 6)]
  linarith only [h1,h2]
end PairBox.Free
