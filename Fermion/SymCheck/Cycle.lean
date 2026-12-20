import SymCheck.Symmetric
noncomputable section
namespace MAAT.Fock.Cap.AB.Cycle
open MAAT.Cone MAAT.Heavy MAAT.Fock.Tail MAAT.Fock.Cut MAAT.Fock.Rigidity MAAT.Fermion
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
def edge : Fin 6 → Blade := ![
  ⟨{6,7,8,9},by decide⟩,⟨{0,1,2,6},by decide⟩,⟨{0,2,3,7},by decide⟩,
  ⟨{0,3,4,8},by decide⟩,⟨{0,4,5,9},by decide⟩,⟨{1,5,6,7},by decide⟩]
def w : ℝ := 35/43-5*Real.sqrt 615/387
def source : Four := fun s => if s=edge 0 then Real.sqrt (1-w)
    else if s ∈ Finset.univ.image edge then Real.sqrt (w/5) else 0
lemma wr : 0 < w ∧ w < 1 ∧ 4-28/5*w+86/25*w^2=56/27 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 615)
  have b := Real.sqrt_nonneg (615:ℝ)
  have c : Real.sqrt (615:ℝ) < 25 := by nlinarith
  unfold w
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith
lemma sep : ∀ m n : Fin 6, ∀ i j : Axis, i ∈ (edge m).val → j ∈ (edge n).val →
    (edge m).val.erase i=(edge n).val.erase j → i=j := by decide +kernel
lemma inj : Function.Injective edge := by
  exact (show ∀ m n, edge m=edge n → m=n by decide)
lemma support (s : Blade) (hs : source s ≠ 0) : ∃ k, edge k=s := by
  by_cases a : s=edge 0
  · exact ⟨0,a.symm⟩
  by_cases b : s ∈ Finset.univ.image edge
  · obtain ⟨k,_,r⟩ := Finset.mem_image.mp b
    exact ⟨k,r⟩
  simp [source,a,b] at hs
lemma pos (i b c d : Axis) (h : e source i b c d ≠ 0) :
    ∃ k,i ∈ (edge k).val ∧ (edge k).val.erase i={b,c,d} := by
  have hp : pick source {i,b,c,d} ≠ 0 := right_ne_zero_of_mul h
  unfold pick at hp
  split at hp
  · next h4 =>
    obtain ⟨k,hk⟩ := support _ hp
    have hu : ({b,c,d}:Finset Axis).card ≤ 3 := by
      have hh := Finset.card_insert_le b ({c,d} : Finset Axis)
      have := cardPair c d
      omega
    obtain ⟨h1,h2⟩ := (strip (k:=3) (edge k).property hu i).mp
       (congrArg Subtype.val hk.symm)
    exact ⟨k,h1,h2.symm⟩
  · contradiction
lemma diag : TM source = Matrix.diagonal (fun i => T source i i) := by
  ext i j
  change T source i j = _
  by_cases h : i=j
  · subst j;rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ h,T,gram]
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  rintro ⟨b,c,d⟩ _
  by_contra ht
  obtain ⟨k,a,t⟩ := pos i b c d (left_ne_zero_of_mul ht)
  obtain ⟨l,u,v⟩ := pos j b c d (right_ne_zero_of_mul ht)
  exact h (sep k l i j a u (t.trans v.symm))
def wt (k : Fin 6) := if k=0 then 1-w else w/5
lemma mass (k : Fin 6) : (source (edge k))^2 = wt k := by
  have hit : edge k ∈ Finset.univ.image edge := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  simp only [source,inj.eq_iff,hit,if_true,wt]
  split <;> apply Real.sq_sqrt <;> linarith [wr.1,wr.2.1]
lemma finite (f : Blade → ℝ) :
    (∑ s, f s*(source s)^2)=∑ k, f (edge k)*wt k := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image edge)) (by
    intro s _ h
    have a : source s=0 := by
      by_contra hh
      obtain ⟨k,rfl⟩ := support s hh
      exact h (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    simp [a]),Finset.sum_image inj.injOn]
  simp_rw [mass]
lemma norm : N source=1 := by
  have a := finite (fun _ => 1)
  simp only [one_mul] at a
  rw [N_coords,a]
  norm_num [wt,Fin.sum_univ_succ]
  ring
def occ (i : Axis) (s : Blade) : ℝ := if i ∈ s.val then 1 else 0
lemma occ_all (X : Four) (i : Axis) : T X i i=∑ s,occ i s*(X s)^2 := by
  have h := erase_norm X i
  rw [N_coords,N_coords] at h
  rw [show T X i i=(∑ s,(X s)^2)-∑ s,(erased X i s)^2 by linarith only [h],← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases a : i ∈ s.val <;> simp [occ,erased,a]
lemma occ_pair (j i : Axis) : loss source j i = ∑ k, (occ j (edge k)*occ i (edge k))*wt k := by
  rw [← finite (fun s => occ j s*occ i s),loss,occ_all,occ_all,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases a : j ∈ s.val <;> simp [occ,erased,a]
def ti : Axis → ℝ := ![4*w/5,2*w/5,2*w/5,2*w/5,2*w/5,2*w/5,1-3*w/5,1-3*w/5,1-4*w/5,1-4*w/5]
lemma one (i : Axis) : T source i i=ti i := by
  rw [occ_all,finite]
  fin_cases i <;> simp +decide [Fin.sum_univ_succ,occ,edge,ti,wt] <;> ring
lemma small (j : Axis) (hj : j ∈ lowerFive) : T source j j=2*w/5 := by
  rw [one]
  fin_cases j <;> first | rfl | (exfalso; revert hj; decide)
lemma purity_one : p₁ source = 7/54 := by
  have a := diag_natural diag
  have b := (identities source norm).1
  have c : (∑ i,T source i i ^2) = 56/27 := by
    simp_rw [one]
    norm_num [Fin.sum_univ_succ,ti]
    linarith only [wr.2.2]
  rw [diagD,norm,c] at a
  linarith only [a,b]
lemma q : q5 source=2*w := by
  have h := Finset.sum_congr (s₁:=lowerFive) rfl small
  rw [q5,h,Finset.sum_const,nsmul_eq_mul,show lowerFive.card=5 by decide]
  push_cast
  ring
lemma row (j : Axis) (hj : j ∈ lowerFive) :
    (∑i ∈ lowerFive,loss source j i)=4*w/5 ∧
    (∑i ∈ lowerFive,(loss source j i)^2)=6*w^2/25 := by
  simp only [lowerFive,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [lowerFive,occ_pair,Fin.sum_univ_succ,occ,edge,wt,Finset.sum_insert] <;> constructor <;> ring
lemma erased_q (j : Axis) (hj : j ∈ lowerFive) : q5 (erased source j)=6*w/5 := by
  have a := (row j hj).1
  rw [show (∑i ∈ lowerFive,loss source j i)=q5 source-q5 (erased source j) by
      simp only [loss,q5,Finset.sum_sub_distrib],q] at a
  linarith only [a]
lemma moment : moment5 source=4*w := by
  have a := deletion_moment source
  rw [Finset.sum_congr rfl erased_q,Finset.sum_const,nsmul_eq_mul,
    show lowerFive.card=5 by decide,q] at a
  push_cast at a
  linarith only [a]
lemma off (j : Axis) (hj : j ∈ lowerFive) : offset5 source j=0 := by
  rw [offset5,erased_q j hj,q,moment,small j hj];ring
lemma hrow (j : Axis) (hj : j ∈ lowerFive) :
    (∑i ∈ lowerFive.erase j, (hpair source j i)^2)=w^2/25 := by
  have z (i : Axis) (hi : i ∈ lowerFive.erase j) :
      (hpair source j i)^2=(loss source j i)^2-w/5*loss source j i+w^2/100 := by
    have e := (Finset.mem_erase.mp hi).2
    rw [hpair,off i e,off j hj,lowDev,erased_q j hj,q,loss,small j hj,small i e]
    ring
  obtain ⟨a,b⟩ := row j hj
  have diag0 : loss source j j=2*w/5 := by rw [loss,erase_self,sub_zero,small j hj]
  rw [← Finset.add_sum_erase _ _ hj,diag0] at a b
  rw [Finset.sum_congr rfl z,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,cnt4 j hj]
  rw [show (∑i ∈ lowerFive.erase j, loss source j i)=2*w/5 by linarith only [a]]
  linarith only [b]
theorem example_cycle : N source=1 ∧ p₁ source=7/54 ∧
    TM source=Matrix.diagonal (fun i => T source i i) ∧
    (∀ i ∈ lowerFive,offset5 source i=0) ∧ hsq source=w^2/5 ∧ 0<hsq source := by
  have h : hsq source=w^2/5 := by
    rw [hsq,Finset.sum_congr rfl hrow,Finset.sum_const,nsmul_eq_mul,show lowerFive.card=5 by decide]
    push_cast
    ring
  exact ⟨norm,purity_one,diag,off,h,h.symm ▸ (by have := wr.1; positivity : 0<w^2/5)⟩
end MAAT.Fock.Cap.AB.Cycle
#print axioms MAAT.Fock.Cap.AB.Cycle.example_cycle
