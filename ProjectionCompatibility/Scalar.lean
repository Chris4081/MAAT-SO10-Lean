import Mathlib
/-! Leave-one-out products on a simplex. n is the row count. -/
namespace PCT.Winkel
open Finset
variable {I : Type*} [DecidableEq I]

def omitSum (s : Finset I) (x : I → ℝ) : ℝ := ∑ i ∈ s, ∏ j ∈ s.erase i, x j

def score (s : Finset I) (c : ℝ) (x : I → ℝ) : ℝ :=
  omitSum s x - c * ∏ j ∈ s, x j

lemma omit_insert (s : Finset I) (x : I → ℝ) (i : I) (hi : i ∉ s) :
    omitSum (insert i s) x = (∏ j ∈ s, x j) + x i * omitSum s x := by
  unfold omitSum
  rw [sum_insert hi, erase_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hij : i ≠ j := by rintro rfl; contradiction
  rw [erase_insert_of_ne hij, prod_insert (fun h => hi (mem_of_mem_erase h))]

lemma score_pair (s : Finset I) (x : I → ℝ) (c : ℝ) (i j : I)
    (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j) :
    score (insert i (insert j s)) c x =
      (x i+x j)*(∏ t ∈ s, x t) + x i*x j*score s c x := by
  have h : i ∉ insert j s := by simp [hi,hij]
  unfold score
  rw [omit_insert _ _ _ h, omit_insert _ _ _ hj, prod_insert h, prod_insert hj]
  ring

omit [DecidableEq I] in
lemma amgm (s : Finset I) (x : I → ℝ) (hs : 0 < s.card)
    (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∑ i ∈ s, x i = 1) :
    (∏ i ∈ s, x i) ≤ (1/(s.card:ℝ))^s.card := by
  have ha := Real.geom_mean_le_arith_mean s (fun _ => 1) x (by simp) (by simpa using card_pos.mp hs) hx
  simp [h] at ha
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg hx) _) ha s.card
  rw [Real.rpow_inv_natCast_pow (prod_nonneg hx) hs.ne'] at hpow
  simpa [one_div] using hpow

lemma pair_maximum (s : Finset I) (x : I → ℝ) {i j : I}
    (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j)
    (hx : ∀ k, 0 ≤ x k) (hm : x i+x j+∑ k ∈ s, x k = 1) :
    (∏ k ∈ insert i s, x k) + (∏ k ∈ insert j s, x k) ≤
    (1/((s.card+1:ℕ):ℝ))^(s.card+1) := by
  let y (k : I) := if k = i then x i + x j else x k
  have he (k) (hk : k ∈ s) : y k = x k := if_neg (by rintro rfl; contradiction)
  have hc : (insert i s).card = s.card+1 := card_insert_of_notMem hi
  have hy : ∀ k ∈ insert i s, 0 ≤ y k := by
    intro k _
    unfold y; split
    · exact add_nonneg (hx _) (hx _)
    · exact hx k
  have hsum : ∑ k ∈ insert i s, y k = 1 := by
    rw [sum_insert hi,sum_congr rfl he]
    simpa [y] using hm
  have hh := amgm _ _ (by omega : 0 < (insert i s).card) hy hsum
  rw [hc,prod_insert hi,prod_congr rfl he] at hh
  rw [prod_insert hi,prod_insert hj,← add_mul]
  simpa [y] using hh

variable {n : ℕ}

def simplex (n : ℕ) := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma compact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have he : simplex n = Set.Icc (0 : Fin n → ℝ) 1 ∩ {x | ∑ i, x i = (1:ℝ)} := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      refine ⟨⟨hx,?_⟩,hs⟩
      intro i
      exact (single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)).trans hs.le
    · rintro ⟨⟨h,_⟩,e⟩
      exact ⟨h,e⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

lemma boundary (x : Fin n → ℝ) (hx : x ∈ simplex n) (hn : 2 ≤ n)
    (i : Fin n) (hi : x i = 0) (c : ℝ) :
    score univ c x ≤ (1/((n-1 : ℕ):ℝ))^(n-1) := by
  let s := univ.erase i
  have hc : s.card = n-1 := by simp [s]
  have hs : i ∉ s := notMem_erase i _
  have he : insert i s = univ := insert_erase (mem_univ i)
  have h := hx.2
  rw [← he,sum_insert hs,hi,zero_add] at h
  have ha := amgm s x (by omega) (fun j _ => hx.1 j) h
  rw [hc] at ha
  rw [← he,score,omit_insert s x i hs,prod_insert hs,hi]
  simpa using ha

lemma exists_split (x : Fin n → ℝ) (hx : x ∈ simplex n)
    (s : Finset (Fin n)) (i j : Fin n) (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j)
    (he : insert i (insert j s) = univ) (c a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = x i + x j) :
    ∃ y ∈ simplex n, y i = a ∧
      score univ c y = (x i+x j)*(∏ k ∈ s, x k) + a*b*score s c x := by
  let y (k : Fin n) := if k=i then a else if k=j then b else x k
  have hyi : y i = a := by simp [y]
  have hyj : y j = b := by simp [y,hij.symm]
  have hk (k) (h : k ∈ s) : y k = x k := by
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkj : k ≠ j := by rintro rfl; contradiction
    simp [y,hki,hkj]
  have h1 : i ∉ insert j s := by simp [hi,hij]
  have hu : omitSum s y = omitSum s x := by
    apply sum_congr rfl
    intro k _
    exact prod_congr rfl (fun t ht => hk t (mem_of_mem_erase ht))
  refine ⟨y,⟨?_,?_⟩,hyi,?_⟩
  · intro k
    unfold y; split
    · exact ha
    split
    · exact hb
    · exact hx.1 k
  · have hm := hx.2
    rw [← he,sum_insert h1,sum_insert hj,← add_assoc] at hm
    rw [← he,sum_insert h1,sum_insert hj,← add_assoc,hyi,hyj,hs,sum_congr rfl hk]
    exact hm
  · rw [← he,score_pair s y c i j hi hj hij,hyi,hyj,hs]
    unfold score; rw [hu,prod_congr rfl hk]

lemma unequal_max (x : Fin n → ℝ) (hx : x ∈ simplex n) (hn : 2 ≤ n) (c : ℝ)
    (hmax : IsMaxOn (score univ c) (simplex n) x)
    (i j : Fin n) (hd : x i ≠ x j) :
    score univ c x ≤ (1/((n-1 : ℕ):ℝ))^(n-1) := by
  let s := (univ.erase i).erase j
  have hij : i ≠ j := by rintro rfl; contradiction
  have hi : i ∉ s := by simp [s]
  have hj : j ∉ s := by simp [s]
  have he : insert i (insert j s) = univ := by
    unfold s
    rw [insert_erase (by simp [hij.symm] : j ∈ univ.erase i),insert_erase (mem_univ i)]
  have hxscore : score univ c x =
      (x i+x j)*(∏ t ∈ s, x t) + x i*x j*score s c x := by
    rw [← he,score_pair s x c i j hi hj hij]
  have split := exists_split x hx s i j hi hj hij he c
  have hs := add_nonneg (hx.1 i) (hx.1 j)
  let a := (x i+x j)/2
  obtain ⟨z,hz,_,heq⟩ := split a a (by unfold a; positivity) (by unfold a; positivity) (by unfold a; ring)
  have hzle : score univ c z ≤ score univ c x := hmax hz
  rw [heq,hxscore] at hzle
  have hpos : 0 < a*a-x i*x j := by
    unfold a
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hd)]
  have hneg : score s c x ≤ 0 := by
    by_contra! h
    linarith only [hzle, mul_pos hpos h]
  obtain ⟨y,hy,hy0,hye⟩ := split 0 (x i+x j) le_rfl hs (by ring)
  apply le_trans _ (boundary y hy hn i hy0 c)
  rw [hxscore,hye,zero_mul,zero_mul,add_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hx.1 _) (hx.1 _)) hneg)

/-- General simplex bound with an arbitrary coefficient. -/
theorem simplex_max (x : Fin n → ℝ) (hx : x ∈ simplex n) (hn : 2 ≤ n) (c : ℝ) :
    score univ c x ≤ max ((1/((n-1 : ℕ):ℝ))^(n-1)) (((n:ℝ)^2-c)*(1/(n:ℝ))^n) := by
  have hcont : Continuous (score (univ : Finset (Fin n)) c) := by
    unfold score omitSum; fun_prop
  obtain ⟨y,hy,hym⟩ := (compact_simplex n).exists_isMaxOn ⟨x,hx⟩ hcont.continuousOn
  apply (show score univ c x ≤ score univ c y from hym hx).trans
  by_cases he : ∀ i j, y i = y j
  · apply le_max_of_le_right
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hconst : y = fun _ => 1/(n:ℝ) := by
      funext i
      have hh := hy.2
      have hsum : ∑ j, y j = ∑ _j : Fin n, y i := sum_congr rfl fun j _ => he j i
      rw [hsum] at hh
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      exact (eq_div_iff hn0).mpr (by rw [mul_comm]; exact hh)
    rw [hconst]
    have hp : (1/(n:ℝ))^(n-1) = n*(1/(n:ℝ))^n := by
      calc
        _ = n*((1/(n:ℝ))^(n-1)*(1/(n:ℝ))) := by field_simp
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    simp only [score,omitSum,prod_const,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,hp]
    exact le_of_eq (by ring)
  · push Not at he
    obtain ⟨i,j,hij⟩ := he
    exact le_max_of_le_left (unequal_max y hy hn c hym i j hij)

theorem second_maximum (x : Fin n → ℝ) (hx : x ∈ simplex n) (hn : 2 ≤ n)
    (k B : ℝ) (hb : B=(1/((n-1 : ℕ):ℝ))^(n-1))
    (hk : k^2=(n:ℝ)^n*B) :
    score univ ((n:ℝ)^2-k^2) x ≤ B := by
  apply (simplex_max x hx hn _).trans
  apply max_le hb.ge
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [sub_sub_cancel,hk,one_div, inv_pow]
  exact le_of_eq (by field_simp)

/-- Joint budget for the squared normal singular pairs. -/
theorem cube (s : Finset I) (y : I → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) :
    omitSum s y ≤ 1 + ((s.card:ℝ)-1)*(∏ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simp [omitSum]
  | @insert i s hi ih =>
    have hle : (∏ j ∈ s, y j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (hy j).1) (fun j _ => (hy j).2)
    rw [omit_insert s y i hi,card_insert_of_notMem hi,prod_insert hi,Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_left ih (hy i).1,
      mul_nonneg (sub_nonneg.mpr (hy i).2) (sub_nonneg.mpr hle)]

/-- z stands for the squared normalized Pfaffian. u and v are the two
largest weights. No simultaneous diagonalization is assumed. -/
theorem two_weights (a b : Fin n → ℝ) (z : ℝ) (i : Fin n) (v : ℝ)
    (hv : 0 ≤ v) (hi : v ≤ b i) (hrest : ∀ j, j ≠ i → b j ≤ v)
    (hlo : ∀ j, z ≤ a j) (hhi : a i ≤ 1)
    (hbudget : ∑ j, a j ≤ 2+((n:ℝ)-2)*z) :
    ∑ j, a j*b j ≤ z*(∑ j, b j) + (1-z)*(b i+v) := by
  have he (f : Fin n → ℝ) : ∑ j, f j = ∑ j ∈ univ.erase i, f j + f i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have hh : (∑ j ∈ univ.erase i, (a j-z)*(b j-v)) ≤ 0 := by
    apply sum_nonpos
    exact fun j hj => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlo j))
      (sub_nonpos.mpr (hrest j (mem_erase.mp hj).1))
  have hs : ∑ j, (a j-z)*(b j-v) ≤ (1-z)*(b i-v) := by
    rw [he (fun j => (a j-z)*(b j-v))]
    exact (add_le_of_nonpos_left hh).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right hhi z) (sub_nonneg.mpr hi))
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  nlinarith only [hs,mul_le_mul_of_nonneg_right hbudget hv]

theorem combine (S U V B z c T : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hw : S ≤ z*U+(1-z)*V) (hpair : V ≤ B) (hall : U-c*T ≤ B) :
    S-c*z*T ≤ B := by
  nlinarith only [hw, mul_le_mul_of_nonneg_left hall hz.1,
    mul_le_mul_of_nonneg_left hpair (sub_nonneg.mpr hz.2)]

/-- The weighted differential estimate, starting from the three row bounds
and the mass simplex. z is the square of the normalized Pfaffian. -/
theorem row_bound (x a : Fin n → ℝ) (hx : x ∈ simplex n) (hn : 2 ≤ n)
    (k B z : ℝ) (hb : B=(1/((n-1 : ℕ):ℝ))^(n-1)) (hk : k^2=(n:ℝ)^n*B)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hlo : ∀ i, z ≤ a i) (hhi : ∀ i, a i ≤ 1)
    (hs : ∑ i, a i ≤ 2+((n:ℝ)-2)*z) :
    (∑ i, a i * ∏ j ∈ univ.erase i, x j) -
      ((n:ℝ)^2-k^2)*z*(∏ j, x j) ≤ B := by
  let b := fun i => ∏ j ∈ univ.erase i, x j
  have hh : (univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by simp; omega)
  obtain ⟨i,hi,h1⟩ := exists_max_image _ b hh
  have hh' : (univ.erase i).Nonempty :=
    Finset.card_pos.mp (by rw [card_erase_of_mem hi,card_univ,Fintype.card_fin]; omega)
  obtain ⟨j,hj,h2⟩ := exists_max_image _ b hh'
  have hij := (mem_erase.mp hj).1.symm
  have hv : 0 ≤ b j := prod_nonneg (fun t _ => hx.1 t)
  have hw := two_weights a b z i (b j) hv (h1 j (mem_univ _))
    (fun t ht => h2 t (mem_erase.mpr ⟨ht,mem_univ _⟩)) hlo (hhi i) hs
  apply combine _ _ _ _ _ _ _ hz hw _ (second_maximum x hx hn k B hb hk)
  let s := (univ.erase i).erase j
  have hsi : i ∉ s := by simp [s]
  have hsj : j ∉ s := by simp [s]
  have hj' : insert j s = univ.erase i := insert_erase hj
  have hi' : insert i s = univ.erase j := by
    unfold s; rw [erase_right_comm, insert_erase (by simp [hij] : i ∈ univ.erase j)]
  have he : insert i (insert j s) = univ := by rw [hj',insert_erase hi]
  have hm := hx.2
  rw [← he,sum_insert (by simp [hij,hsi]),sum_insert hsj,← add_assoc] at hm
  have hc : s.card+1 = n-1 := by
    unfold s; rw [card_erase_of_mem hj,card_erase_of_mem hi,card_univ,Fintype.card_fin]
    omega
  have hp := pair_maximum s x hsi hsj hij hx.1 hm
  rw [hi',hj',hc,← hb,add_comm] at hp
  exact hp
end PCT.Winkel
