import ProjectionCompatibility.Distance

/-! Transform jointly bounded row norms to virtual simplex data.
Here z denotes the squared absolute value of the normalized alternating form. -/
namespace PCT.Profil
open Finset PCT.Winkel Real
variable {n : ℕ}

lemma split_two {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c+d=a+b ∧ c*d=z*a*b ∧
      z*(1/c+1/d)=1/a+1/b := by
  let t := √((a+b)^2-4*z*a*b)
  have he : t^2=(a+b)^2-4*z*a*b := sq_sqrt (by
    nlinarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_right hz'
      (show 0 ≤ a*b by positivity)])
  have ht : t < a+b := by
    have hh : 0 < z*a*b := by positivity
    nlinarith only [he,hh,add_pos ha hb]
  let c := (a+b+t)/2
  let d := (a+b-t)/2
  have hc : 0 < c := by unfold c t; positivity
  have hd : 0 < d := by unfold d; linarith
  have hs : c+d=a+b := by unfold c d; ring
  have hp : c*d=z*a*b := by unfold c d; linarith only [he]
  refine ⟨c,d,hc,hd,hs,hp,?_⟩
  rw [show 1/c+1/d = (c+d)/(c*d) by field_simp; ring,hs,hp]
  field_simp
  ring

lemma virtual_masses (x : Fin n → ℝ) (hx : x ∈ simplex n) (hp : ∀ i, 0 < x i)
    (i j : Fin n) (hij : i ≠ j) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ y ∈ fiber n (z*∏ t, x t),
      z*recip y = z*recip x+(1-z)*(1/x i+1/x j) := by
  obtain ⟨c,d,hc,hd,hs,he,hr⟩ := split_two (hp i) (hp j) hz hz'
  let s := (univ.erase i).erase j
  have hi : i ∉ insert j s := by simp [s,hij]
  have hj : j ∉ s := notMem_erase _ _
  have hu : insert i (insert j s) = univ := by
    unfold s
    rw [insert_erase (by simp [hij.symm] : j ∈ univ.erase i),insert_erase (mem_univ i)]
  let y (t : Fin n) := if t=i then c else if t=j then d else x t
  have yi : y i = c := by simp [y]
  have yj : y j = d := by simp [y,hij.symm]
  have yx (t) (ht : t ∈ s) : y t = x t := by
    simp only [s,mem_erase] at ht
    simp [y,ht.1,ht.2.1]
  refine ⟨y,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t
    unfold y; split
    · exact hc.le
    split
    · exact hd.le
    · exact hx.1 _
  · apply Eq.trans _ hx.2
    rw [← hu,sum_insert hi,sum_insert hj,sum_insert hi,sum_insert hj,yi,yj,sum_congr rfl yx]
    linarith only [hs]
  · change ∏ t, y t = z*∏ t, x t
    rw [← hu,prod_insert hi,prod_insert hj,prod_insert hi,prod_insert hj,yi,yj,prod_congr rfl yx]
    simp only [← mul_assoc,he]
  · have eq : ∑ t ∈ s, 1/y t = ∑ t ∈ s, 1/x t :=
      sum_congr rfl (fun t ht => by rw [yx t ht])
    unfold recip
    rw [← hu,sum_insert hi,sum_insert hj,sum_insert hi,sum_insert hj,yi,yj,eq]
    linarith only [hr]

theorem from_rows {k : ℕ} (x a : Fin (k+2) → ℝ) (hx : x ∈ simplex (k+2))
    (hpos : ∀ i, 0 < x i) {s d z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hlo : ∀ i, z ≤ a i) (hhi : ∀ i, a i ≤ 1)
    (hs : ∑ i, a i ≤ 2+((↑(k+2 : ℕ):ℝ)-2)*z)
    (hprod : s^2/((k:ℝ)+1)^(k+1)=z*∏ i, x i)
    (hd : z*(d^2+s^2*((k:ℝ)+2)^2) ≤ s^2*∑ i, a i*(1/x i)) : Data k s d := by
  let b := fun i => 1/x i
  obtain ⟨i,hi,h1⟩ := exists_max_image univ b univ_nonempty
  have hne : (univ.erase i).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hi,card_univ,Fintype.card_fin]; omega)
  obtain ⟨j,hj,h2⟩ := exists_max_image _ b hne
  have hij := (mem_erase.mp hj).1.symm
  have hw := two_weights a b z i (b j) (one_div_nonneg.mpr (hpos _).le) (h1 j (mem_univ _))
    (fun t ht => h2 t (mem_erase.mpr ⟨ht,mem_univ _⟩)) hlo (hhi i) hs
  obtain ⟨y,hy,hr⟩ := virtual_masses x hx hpos i j hij hz hz'
  rw [← hprod] at hy
  refine ⟨y,hy,?_⟩
  change ∑ i, a i*(1/x i) ≤ z*recip x+(1-z)*(1/x i+1/x j) at hw
  rw [← hr] at hw
  apply (mul_le_mul_iff_right₀ hz).mp
  nlinarith only [hd.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg s))]

/-- Passing the joint frame budget to finite convex averages. The vector
packages the value together with transverse row differentials divided by √2. -/
theorem average_ball {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : I → ℝ) (v : I → E) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖∑ i, w i • v i‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ hs.le
  apply sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_of_nonneg (hw i)]
  exact mul_le_of_le_one_right (hw i) (hv i)
end PCT.Profil
