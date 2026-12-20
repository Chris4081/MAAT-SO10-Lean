import FreeL.Sharp

/- Rigidity and the whole boundary, independent of stationarity. -/
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 4500000

theorem reach (i : Fin 10) : ∃ p : G, ∀ x : PairAmp, rel x p 0 = x i := by
  fin_cases i
  · exact ⟨1,fun _ => rfl⟩
  · exact ⟨(Equiv.swap (1:V) 2),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (1:V) 3) * (Equiv.swap (2:V) 3),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (1:V) 4) * (Equiv.swap (2:V) 4) * (Equiv.swap (3:V) 4),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (0:V) 1) * (Equiv.swap (1:V) 2),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (0:V) 1) * (Equiv.swap (1:V) 3) * (Equiv.swap (2:V) 3),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (0:V) 1) * (Equiv.swap (1:V) 4) * (Equiv.swap (2:V) 4) * (Equiv.swap (3:V) 4),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (0:V) 2) * (Equiv.swap (1:V) 3),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (0:V) 2) * (Equiv.swap (1:V) 4) * (Equiv.swap (3:V) 4),fun _ => rfl⟩
  · exact ⟨(Equiv.swap (0:V) 3) * (Equiv.swap (1:V) 4) * (Equiv.swap (2:V) 3) * (Equiv.swap (3:V) 4),fun _ => rfl⟩

theorem levels (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x) (i : Fin 10) :
    x i ^ 2 = 1/2 ∨ x i ^ 2 = 1/18 := by
  obtain ⟨p,hp⟩ := reach i
  have z := orbit_zero x h w p
  unfold defect at z
  rw [hp x] at z
  rcases mul_eq_zero.mp z with a|a
  · right; linarith
  · left; linarith

theorem heavy (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x) :
    ∃ i : Fin 10, x i ^ 2 = 1/2 := by
  by_contra! no
  have all : ∀ i, x i ^ 2 = 1/18 := fun i => (levels x h w i).resolve_left (no i)
  have hn := h.1
  norm_num [N, all] at hn

theorem others (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x)
    (i : Fin 10) (a : x i ^ 2 = 1/2) (j : Fin 10) (hji : j ≠ i) :
    x j ^ 2 = 1/18 := by
  let f := fun k : Fin 10 => if k = i then (1/2 : ℝ) else 1/18
  have lo : ∀ k, 0 ≤ x k ^ 2 - f k := by
    intro k
    unfold f
    split
    · subst k; linarith
    · rcases levels x h w k with v|v <;> linarith
  have sf : ∑ k, f k = 1 := by
    have ff : f = fun k => (if k = i then (4/9 : ℝ) else 0) + 1/18 := by
      funext k
      unfold f
      split <;> norm_num
    rw [ff, Finset.sum_add_distrib]
    norm_num
  have sz : ∑ k, (x k ^ 2 - f k) = 0 := by
    rw [Finset.sum_sub_distrib,sf,show (∑ k,x k ^ 2) = 1 from h.1,sub_self]
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => lo k)).mp sz j (Finset.mem_univ _)
  simpa [f,hji] using sub_eq_zero.mp z

theorem unique (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x) :
    ∃! i : Fin 10, x i ^ 2 = 1/2 := by
  obtain ⟨i,hi⟩ := heavy x h w
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra ne
  linarith [others x h w i hi j ne]

theorem exclude_boundary (x : PairAmp) (h : Feasible x) (missing : ∃ i, x i = 0) :
    value x < 89/972 := by
  obtain ⟨i,hi⟩ := missing
  unfold value
  by_contra! ng
  rcases levels x h (by linarith) i with v|v <;> rw [hi] at v <;> norm_num at v

theorem rigid (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x) :
    ∃ p : G, (fun i => |rel x p i|) = witness (Real.sqrt (1/18)) := by
  obtain ⟨i,a⟩ := heavy x h w
  obtain ⟨p,hp⟩ := reach i
  refine ⟨p,?_⟩
  obtain ⟨n,d,e⟩ := invariants x p
  have hh : Feasible (rel x p) := ⟨n.trans h.1,by rw [d]; exact h.2⟩
  have ww : 31/27 ≤ W (rel x p) := by rwa [e]
  have hi : rel x p 0 ^ 2 = 1/2 := by rwa [hp x]
  have all (j : Fin 10) (ne : j ≠ 0) :
      |rel x p j| = Real.sqrt (1/18) := by
    rw [← others (rel x p) hh ww 0 hi j ne, Real.sqrt_sq_eq_abs]
  have first : |rel x p 0| = 3 * Real.sqrt (1/18) := by
    have sq : (3 * Real.sqrt (1/18))^2 = (rel x p 0)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num),hi]; norm_num
    exact (Real.sqrt_sq_eq_abs _).symm.trans (by rw [← sq,Real.sqrt_sq (by positivity)])
  funext j
  fin_cases j
  · exact first
  all_goals exact all _ (by decide)

theorem positive_shape (x : PairAmp) (h : Feasible x) (w : 31/27 ≤ W x)
    (nn : ∀ i, 0 ≤ x i) :
    ∃ p : G, rel x p = witness (Real.sqrt (1/18)) := by
  obtain ⟨p,hp⟩ := rigid x h w
  have pos : ∀ i j, 0 ≤ edge x i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [edge, nn]
  have pp : ∀ i, 0 ≤ rel x p i := by
    intro i; fin_cases i <;> simp [rel,pos]
  refine ⟨p,?_⟩
  simpa only [abs_of_nonneg (pp _)] using hp

theorem sharp_nonnegative (x : PairAmp) (h : Feasible x) (nn : ∀ i, 0 ≤ x i) :
    value x = 89/972 ↔ ∃ p : G, rel x p = witness (Real.sqrt (1/18)) := by
  constructor
  · intro mx
    unfold value at mx
    exact positive_shape x h (by linarith) nn
  · rintro ⟨p,hp⟩
    have hv := (model (Real.sqrt (1/18)) (Real.sq_sqrt (by norm_num))).2
    rw [← hp] at hv
    unfold value at *
    rwa [(invariants x p).2.2] at hv

end PairBox.Free
