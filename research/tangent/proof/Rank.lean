import Seven.Mismatch

noncomputable section
namespace Seven
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

abbrev Edges6 := {q : Fin 6 × Fin 6 // q.1 < q.2}

def outsideIndex (j : Fin 210) : ↥((numbering j).valᶜ) ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl,(numbering j).property];rfl)

def col (x : Input) (j : Fin 210) {d : ℕ} (f : Fin d → Fin 210) :
    Matrix (Orb × Orb) (Fin d) ℂ :=
  fun p i => cut j (bladeForm x (f i)) p

theorem col_skew (x : Input) (j : Fin 210) {d : ℕ} (f : Fin d → Fin 210)
    (a b : Orb) (i : Fin d) : col x j f (a,b) i = - col x j f (b,a) i := by
  by_cases ha : a ∈ (numbering j).val <;> by_cases hb : b ∈ (numbering j).val <;>
    simp [col,cut,bladeForm,allowedPairs,ha,hb,blade_top]
  rw [Purity16.pc,PiLp.neg_apply,mul_neg]

def chooseRow (j : Fin 210) (p : Orb × Orb) : Edges6 → ℂ :=
  if a : p.1 ∈ (numbering j).valᶜ then
    if b : p.2 ∈ (numbering j).valᶜ then
      if h : outsideIndex j ⟨p.1,a⟩ < outsideIndex j ⟨p.2,b⟩ then
        fun t => if ⟨(outsideIndex j ⟨p.1,a⟩, outsideIndex j ⟨p.2,b⟩),h⟩ = t then 1 else 0
      else fun _ => 0
    else fun _ => 0
  else fun _ => 0

def extendRows (j : Fin 210) : Matrix (Orb × Orb) Edges6 ℂ :=
  fun p t => chooseRow j p t - chooseRow j p.swap t

def compressRows (x : Input) (j : Fin 210) {d : ℕ} (f : Fin d → Fin 210) :
    Matrix Edges6 (Fin d) ℂ := fun t i =>
  col x j f (((outsideIndex j).symm t.val.1).val,((outsideIndex j).symm t.val.2).val) i

theorem decode (x : Input) (j : Fin 210) {d : ℕ} (f : Fin d → Fin 210) :
    col x j f = extendRows j * compressRows x j f := by
  ext ⟨a,b⟩ i
  rw [Matrix.mul_apply]
  simp only [extendRows,Prod.swap_prod_mk,sub_mul,Finset.sum_sub_distrib]
  by_cases ha : a ∈ (numbering j).valᶜ
  · by_cases hb : b ∈ (numbering j).valᶜ
    · let u : ↥((numbering j).valᶜ) := ⟨a,ha⟩
      let v : ↥((numbering j).valᶜ) := ⟨b,hb⟩
      rcases lt_trichotomy (outsideIndex j u) (outsideIndex j v) with h|h|h
      · simp [chooseRow,ha,hb,show outsideIndex j ⟨a,ha⟩ < outsideIndex j ⟨b,hb⟩ from h,
          show ¬outsideIndex j ⟨b,hb⟩ < outsideIndex j ⟨a,ha⟩ from not_lt.mpr h.le,compressRows]
      · have ab : a=b := congrArg Subtype.val ((outsideIndex j).injective h)
        subst b
        have z := col_skew x j f a a i
        rw [sub_self]
        apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
        rw [mul_zero,two_mul]
        exact eq_neg_iff_add_eq_zero.mp z
      · rw [col_skew x j f a b i]
        simp [chooseRow,ha,hb,show outsideIndex j ⟨b,hb⟩ < outsideIndex j ⟨a,ha⟩ from h,
          show ¬outsideIndex j ⟨a,ha⟩ < outsideIndex j ⟨b,hb⟩ from not_lt.mpr h.le,compressRows]
    simp [col,cut,allowedPairs,chooseRow,Finset.mem_compl.mp ha,
      show b ∈ (numbering j).val from by simpa using hb]
  simp [col,cut,allowedPairs,chooseRow,show a ∈ (numbering j).val from by simpa using ha]

theorem gram_limit (x : Input) (j : Fin 210) {d : ℕ} (f : Fin d → Fin 210) :
    ((col x j f).conjTranspose * col x j f).rank ≤ 15 := by
  refine (Matrix.rank_mul_le_right ..).trans ?_
  rw [decode]
  exact (Matrix.rank_mul_le_right ..).trans
    ((Matrix.rank_le_card_height _).trans (by decide +kernel))

theorem singular (x : Input) (j : Fin 210) {d : ℕ} (f : Fin d → Fin 210) (hd : 15 < d) :
    ¬ IsUnit ((col x j f).conjTranspose * col x j f) := by
  intro h
  have b := gram_limit x j f
  rw [Matrix.rank_of_isUnit _ h,Fintype.card_fin] at b
  exact hd.not_ge b

theorem cut_self (x : Input) (j : Fin 210) :
    cut j (bladeForm x j) = bladeForm x j := by
  ext ⟨a,b⟩ : 1
  by_cases h : (a,b) ∈ allowedPairs j
  · simp [cut,h]
  have z : bladeMixed x j a b = 0 := by
    rw [blade_top]
    have b0 : b ∉ (numbering j).valᶜ ∨ a ∉ ((numbering j).valᶜ.erase b) := by
      by_cases u : b ∈ (numbering j).valᶜ
      · exact Or.inr fun v => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_compl.mp (Finset.mem_erase.mp v).2,Finset.mem_compl.mp u⟩)
      · exact Or.inl u
    rcases b0 with b0|a0
    · rw [put_at,if_neg b0,mul_zero]
    · rw [put_at,put_at,if_neg a0,mul_zero,ite_self,mul_zero]
  simp [cut,bladeForm,z,h]

theorem tensor_singular (ψ : State) (j : Fin 210) (f : Fin 24 → Fin 210) :
    let T := col (compress ψ) j f
    (T.conjTranspose * T).rank ≤ 15 ∧ ¬ IsUnit (T.conjTranspose * T) :=
  ⟨gram_limit _ _ _,singular _ _ _ (by decide)⟩

end Seven
#check Seven.cut_self
#print axioms Seven.cut_self
#check Seven.tensor_singular
#print axioms Seven.tensor_singular
#check Seven.col_skew
#print axioms Seven.col_skew
#check Seven.decode
#print axioms Seven.decode
#check Seven.gram_limit
#print axioms Seven.gram_limit
#check Seven.singular
#print axioms Seven.singular
