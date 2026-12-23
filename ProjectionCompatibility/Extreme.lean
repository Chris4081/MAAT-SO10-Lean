import ProjectionCompatibility.Triple
import ProjectionCompatibility.Scalar
namespace PCT.Profil
open Finset PCT.Winkel
variable {n : ℕ}

def fiber (n : ℕ) (p : ℝ) :=
  simplex n ∩ {x : Fin n → ℝ | ∏ i, x i = p}

noncomputable def recip (x : Fin n → ℝ) := ∑ i, 1/x i

lemma fiber_positive {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ} (hx : x ∈ fiber n p)
    (i : Fin n) : 0 < x i := by
  apply lt_of_le_of_ne (hx.1.1 i)
  intro h
  have he : ∏ j, x j = 0 := prod_eq_zero (mem_univ i) h.symm
  exact hp.ne (he.symm.trans hx.2)

lemma improve {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ} (hx : x ∈ fiber n p)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hab : x i ≤ x j) (hbc : x j < x k) :
    ∃ y ∈ fiber n p, recip x < recip y := by
  obtain ⟨a,b,c,ha,hb,hc,hs,hp',hr⟩ := triple (fiber_positive hp hx i) hab hbc
  let s := ((univ.erase i).erase j).erase k
  have h1 : i ∉ insert j (insert k s) := by simp [s,hij,hik]
  have h2 : j ∉ insert k s := by simp [s,hjk]
  have h3 : k ∉ s := notMem_erase _ _
  have hu : insert i (insert j (insert k s)) = univ := by
    unfold s
    rw [insert_erase (by simp [hik.symm,hjk.symm] : k ∈ (univ.erase i).erase j),
      insert_erase (by simp [hij.symm] : j ∈ univ.erase i),insert_erase (mem_univ i)]
  let y (t : Fin n) := if t=i then a else if t=j then b else if t=k then c else x t
  have yi : y i = a := by simp [y]
  have yj : y j = b := by simp [y,hij.symm]
  have yk : y k = c := by simp [y,hik.symm,hjk.symm]
  have yx (t) (ht : t ∈ s) : y t = x t := by
    simp only [s,mem_erase] at ht
    simp [y,ht.1,ht.2.1,ht.2.2.1]
  refine ⟨y,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t
    unfold y; split
    · exact ha.le
    split
    · exact hb.le
    split
    · exact hc.le
    · exact hx.1.1 _
  · apply Eq.trans _ hx.1.2
    rw [← hu,sum_insert h1,sum_insert h2,sum_insert h3,sum_insert h1,sum_insert h2,
      sum_insert h3,yi,yj,yk,sum_congr rfl yx]
    linarith only [hs]
  · apply Eq.trans _ hx.2
    rw [← hu,prod_insert h1,prod_insert h2,prod_insert h3,prod_insert h1,prod_insert h2,
      prod_insert h3,yi,yj,yk,prod_congr rfl yx]
    simp only [← mul_assoc,hp']
  · have eq : ∑ t ∈ s, 1/y t = ∑ t ∈ s, 1/x t :=
      sum_congr rfl (fun t ht => by rw [yx t ht])
    unfold recip
    rw [← hu,sum_insert h1,sum_insert h2,sum_insert h3,sum_insert h1,sum_insert h2,
      sum_insert h3,yi,yj,yk,eq]
    linarith only [hr]

theorem shape {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p) {x : Fin n → ℝ}
    (hx : x ∈ fiber n p) (hm : IsMaxOn recip (fiber n p) x) :
    ∃ i j : Fin n, x i ≤ x j ∧ ∀ k, k ≠ i → x k = x j := by
  obtain ⟨i,hi,hi'⟩ := exists_min_image (univ : Finset (Fin n)) x
    (card_pos.mp (by simp; omega))
  obtain ⟨j,hj,hj'⟩ := exists_min_image (univ.erase i) x
    (card_pos.mp (by rw [card_erase_of_mem hi,card_univ,Fintype.card_fin]; omega))
  refine ⟨i,j,hi' j (mem_univ _),?_⟩
  intro k hk
  apply le_antisymm _ (hj' k (by simp [hk]))
  by_contra! h
  have hne : j ≠ k := by rintro rfl; exact lt_irrefl _ h
  obtain ⟨y,hy,hy'⟩ := improve hp hx (mem_erase.mp hj).1.symm hk.symm hne
    (hi' j (mem_univ _)) h
  exact hy'.not_ge (hm hy)

theorem extreme {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p) {x : Fin n → ℝ}
    (hx : x ∈ fiber n p) :
    ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧ u+((n-1 : ℕ):ℝ)*v = 1 ∧
      u*v^(n-1) = p ∧ recip x ≤ 1/u+((n-1 : ℕ):ℝ)/v := by
  have hc : IsCompact (fiber n p) :=
    (compact_simplex n).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have ht : ContinuousOn recip (fiber n p) := by
    apply continuousOn_finset_sum
    intro i _
    exact continuousOn_const.div (continuous_apply i).continuousOn
      (fun _ hx' => (fiber_positive hp hx' i).ne')
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hx⟩ ht
  obtain ⟨i,j,hle,hrest⟩ := shape hn hp hy hm
  have hsum : ∀ f : ℝ → ℝ, ∑ t, f (y t) = f (y i)+((n-1 : ℕ):ℝ)*f (y j) := by
    intro f
    rw [← insert_erase (mem_univ i),sum_insert (notMem_erase _ _)]
    have he (t) (ht : t ∈ univ.erase i) : f (y t) = f (y j) :=
      congrArg f (hrest t (mem_erase.mp ht).1)
    rw [sum_congr rfl he, sum_const,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨y i,y j,fiber_positive hp hy i,hle,(hsum id).symm.trans hy.1.2,?_,?_⟩
  · have he (t) (ht : t ∈ univ.erase i) : y t = y j := hrest t (mem_erase.mp ht).1
    have hh : ∏ t, y t = p := hy.2
    rw [← insert_erase (mem_univ i),prod_insert (notMem_erase _ _),
      prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at hh
    exact hh
  · apply (show recip x ≤ recip y from hm hx).trans
    unfold recip
    rw [hsum (fun z => 1/z)]
    simp [div_eq_mul_inv]
end PCT.Profil
