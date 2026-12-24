import Holes.Nine

/-! Sharp upper straight segment in eight and nine orbitals. Use two
    disjoint four-blades and retain the diagonal ordered pair contributions. -/
noncomputable section
namespace ParticleHole.StraightWitness
open Fock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {s t : Finset ι}

def Supported (x : H ι) (s t : Finset ι) := ∀ u, u ≠ s → u ≠ t → x u = 0

theorem support_inner (x y : H ι) (h : Supported x s t) (ne : s ≠ t) :
    ⟪x,y⟫_ℂ = y s * conj (x s) + y t * conj (x t) := by
  rw [PiLp.inner_apply,← sum_subset (subset_univ ({s,t} : Finset (Finset ι))) (by
    intro u _ hu
    simp at hu
    simp [h u hu.1 hu.2])]
  rw [sum_pair ne]
  simp [RCLike.inner_apply]

theorem off (x : H ι) (h : Supported x s t) (hs : s.card = 4) (d : Disjoint s t)
    (i j : ι) (ne : i ≠ j) : put i (take j x) s = 0 := by
  rw [put_at]
  split
  · rename_i hi
    rw [take_at]
    split
    · simp
    · have a : insert j (s.erase i) ≠ s := by
        intro e
        have g : i ∈ insert j (s.erase i) := e.symm ▸ hi
        simp [ne] at g
      have b : insert j (s.erase i) ≠ t := by
        intro e
        obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s.erase i).card by
          rw [card_erase_of_mem hi,hs];decide)
        exact disjoint_left.mp d (mem_of_mem_erase hk) (e ▸ mem_insert_of_mem hk)
      rw [h _ a b,mul_zero,mul_zero]
  · rfl

theorem one_eval (x : H ι) (h : Supported x s t) (hs : s.card = 4)
    (ht : t.card = 4) (d : Disjoint s t) (i j : ι) :
    ‖one x i j‖^2 = if i=j then
      (if i ∈ s then ‖x s‖^4 else 0) + (if i ∈ t then ‖x t‖^4 else 0)
      else 0 := by
  have ne : s ≠ t := by
    intro e
    subst t
    rw [disjoint_self] at d
    simp [d] at hs
  have h' : Supported x t s := fun u a b => h u b a
  rw [one,take_adj,support_inner _ _ h ne]
  by_cases ij : i = j
  · subst j
    rw [if_pos rfl,put_take_at,put_take_at]
    by_cases hi : i ∈ s
    · simp [hi,disjoint_left.mp d hi]
      ring
    by_cases ti : i ∈ t <;> simp [hi,ti]
    ring
  simp [off x h hs d i j ij,off x h' ht d.symm i j ij,ij]

theorem first (x : H ι) (h : Supported x s t) (hs : s.card = 4)
    (ht : t.card = 4) (d : Disjoint s t) :
    S x = 4*(‖x s‖^4 + ‖x t‖^4) := by
  simp only [S,one_eval x h hs ht d,Finset.sum_ite_eq,mem_univ,if_true,sum_add_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hs,ht,nsmul_eq_mul]
  ring

theorem two_action (x : H ι) (i j : ι) (ne : i ≠ j) (u : Finset ι) :
    put i (put j (take j (take i x))) u = if i ∈ u ∧ j ∈ u then x u else 0 := by
  rw [put_at,put_take_at]
  by_cases hi : i ∈ u
  · by_cases hj : j ∈ u <;> simp [hi,hj,Ne.symm ne,take_at,← mul_assoc,sg_sq]
    rw [Finset.insert_erase hi]
  simp [hi]

theorem pair_contribution (x : H ι) (h : Supported x s t)
    (d : Disjoint s t) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    2 * ‖x s‖^4 ≤ ∑ k, ∑ l, ‖two x i j k l‖^2 := by
  have ti := disjoint_left.mp d hi
  have st : s ≠ t := fun e => ti (e ▸ hi)
  have diag : ‖two x i j i j‖^2 = ‖x s‖^4 := by
    rw [two,take_adj j,take_adj i,support_inner _ _ h st,two_action _ _ _ ne,two_action _ _ _ ne]
    simp [hi,hj,ti]
    ring
  let f (k : ι) := ∑ l, ‖two x i j k l‖^2
  have a : ‖two x i j i j‖^2 ≤ f i :=
    single_le_sum (f:=fun l => ‖two x i j i l‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have b : ‖two x i j j i‖^2 ≤ f j :=
    single_le_sum (f:=fun l => ‖two x i j j l‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [two_right, norm_neg, diag] at b
  rw [diag] at a
  have c := sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ ({i,j} : Finset ι))
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_pair ne] at c
  rw [two_mul]
  exact (add_le_add a b).trans c

def rowQ (x : H ι) (i : ι) := ∑ j, ∑ k, ∑ l, ‖two x i j k l‖^2

theorem blade_contribution (x : H ι) (h : Supported x s t) (hs : s.card = 4)
    (d : Disjoint s t) :
    24 * ‖x s‖^4 ≤ ∑ i ∈ s, rowQ x i := by
  have per (i : ι) (hi : i ∈ s) : 6 * ‖x s‖^4 ≤ rowQ x i := by
    have q := sum_le_sum (s:=s.erase i) (fun j hj => pair_contribution x h d i j hi
      (mem_of_mem_erase hj) (Ne.symm (ne_of_mem_erase hj)))
    rw [sum_const,card_erase_of_mem hi,hs,nsmul_eq_mul] at q
    norm_num at q
    rw [show 6 * ‖x s‖^4 = 3 * (2 * ‖x s‖^4) by ring]
    exact q.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have a := sum_le_sum per
  rw [sum_const,hs,nsmul_eq_mul] at a
  norm_num at a
  linarith only [a]

theorem second (x : H ι) (h : Supported x s t) (hs : s.card = 4)
    (ht : t.card = 4) (d : Disjoint s t) :
    6 * (‖x s‖^4 + ‖x t‖^4) ≤ Q x := by
  have a := blade_contribution x h hs d
  have b := blade_contribution x (fun u i j => h u j i) ht d.symm
  have q := sum_le_sum_of_subset_of_nonneg (f:=rowQ x) (subset_univ (s ∪ t))
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_union d] at q
  change _ ≤ (∑ i, rowQ x i)/4
  linarith only [a,b,q]

theorem straight_bound (x : H ι) (hx : grade 4 x) (hu : ‖x‖^2 = 1)
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9)
    (lo : 1/8 ≤ purity1 4 x) :
    purity2 4 x ≤ (2/3) * purity1 4 x := by
  have a := four_upper x hx hu d (compatibility x hx hu d)
  have bd : delta 4 x ≤ 2 := by
    rw [delta_purity x (show 0<4 by decide)]
    norm_num
    linarith only [lo]
  rw [upper, if_neg (fun h => (not_lt.mpr bd) h.2)] at a
  rw [formula, delta_purity x (show 0<4 by decide)]
  rw [delta_purity x (show 0<4 by decide)] at a
  norm_num [count2] at a ⊢
  linarith only [a]

theorem amplitudes (p : ℝ) (lo : 1/8 ≤ p) (hi : p ≤ 1/4) :
    ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ ‖a‖^4 + ‖b‖^4 = 4*p := by
  let v := Real.sqrt (8*p-1)
  have e : v^2 = 8*p-1 := Real.sq_sqrt (by linarith only [lo])
  let u := (1+v)/2
  have l : 0 ≤ u := by unfold u v; positivity
  have r : 0 ≤ 1-u := by unfold u; nlinarith only [e,hi]
  refine ⟨Real.sqrt u,Real.sqrt (1-u),?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt l,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,Real.sq_sqrt r]
    ring
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt l,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt r]
  unfold u
  linarith only [e]

def blend (s t : Finset ι) (a b : ℂ) : H ι := WithLp.toLp 2 fun r =>
  if r = s then a else if r = t then b else 0

theorem witness (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9)
    (p : ℝ) (lo : 1/8 ≤ p) (hi : p ≤ 1/4) :
    ∃ x : H ι, grade 4 x ∧ ‖x‖^2 = 1 ∧ purity1 4 x = p ∧ purity2 4 x = 2/3*p := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show 4 ≤ (univ : Finset ι).card by rw [card_univ];omega)
  obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (show 4 ≤ sᶜ.card by rw [card_compl,hs];omega)
  have dis : Disjoint s t := disjoint_left.mpr (fun _ a b => (mem_compl.mp (sub b)) a)
  have ne : s ≠ t := by
    intro e
    subst t
    rw [disjoint_self] at dis
    simp [dis] at hs
  obtain ⟨a,b,ab,ab4⟩ := amplitudes p lo hi
  let x := blend s t a b
  have g : grade 4 x := by
    intro u hu
    simp [x,blend,show u ≠ s from fun e => hu (e ▸ hs),show u ≠ t from fun e => hu (e ▸ ht)]
  have supp : Supported x s t := by intro u h k; simp [x,blend,h,k]
  have aa : x s = a := by simp [x,blend]
  have bb : x t = b := by simp [x,blend,Ne.symm ne]
  have n : ‖x‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,← sum_subset (subset_univ ({s,t} : Finset (Finset ι))) (by
      intro r _ h
      simp at h
      simp [supp r h.1 h.2]),sum_pair ne,aa,bb,ab]
  have one : purity1 4 x = p := by
    rw [purity1, first x supp hs ht dis, aa, bb, ab4]
    norm_num
    ring
  refine ⟨x,g,n,one,le_antisymm ?_ ?_⟩
  · have q := straight_bound x g n d (by rwa [one])
    rwa [one] at q
  · have q := second x supp hs ht dis
    rw [aa,bb,ab4] at q
    norm_num [purity2,count2]
    linarith only [q]

/-- For every point of the straight segment this is a maximum, including
    at both endpoints. No assumptions on the support of competing states. -/
theorem sharp (ι : Type) [LinearOrder ι] [Fintype ι]
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9)
    (p : ℝ) (lo : 1/8 ≤ p) (hi : p ≤ 1/4) :
    IsGreatest {q : ℝ | ∃ x : H ι, grade 4 x ∧ ‖x‖^2 = 1 ∧
      purity1 4 x = p ∧ purity2 4 x = q} (2/3*p) := by
  refine ⟨witness d p lo hi,?_⟩
  rintro q ⟨x,hx,n,rfl,rfl⟩
  exact straight_bound x hx n d lo

theorem sharp84 (ι : Type) [LinearOrder ι] [Fintype ι]
    (d : Fintype.card ι = 8 ∨ Fintype.card ι = 9) :
    IsGreatest {q : ℝ | ∃ x : H ι, grade 4 x ∧ ‖x‖^2 = 1 ∧
      purity1 4 x = 7/54 ∧ purity2 4 x = q} (84/972) := by
  rw [show (84:ℝ)/972 = 2/3*(7/54) by norm_num]
  exact sharp ι d _ (by norm_num) (by norm_num)

#print axioms sharp
#print axioms sharp84
end ParticleHole.StraightWitness
