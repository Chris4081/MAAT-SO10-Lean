import Mathlib

/-! Paired completion over both real and complex scalars.
The columns of each pair are stored in two functions, in the order (u,v).
W is the alternating product, i.e. half the Q of the report. -/
noncomputable section
namespace PCT
open Matrix Module
open scoped ComplexOrder
variable {K I : Type*} [RCLike K]

def outer (u : I → K) := vecMulVec u (star u)

section
variable [Fintype I]

lemma rank_sum_le (A B : Matrix I I K) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma scale_diag {C : Matrix I I K} (hC : C.PosSemidef) (i : I) (hn : C i i ≠ 0) :
    ∃ r : K, star r = r ∧ r*r*C i i = 1 := by
  classical
  have hh := hC.isHermitian.apply i i
  have hr : (RCLike.re (C i i) : K) = C i i :=
    RCLike.conj_eq_iff_re.mp hh
  have h0 := hC.re_dotProduct_nonneg (Pi.single i (1 : K))
  have hs1 : star (Pi.single i (1 : K) : I → K) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj, Pi.single_apply]
  simp [mulVec_single, hs1, single_dotProduct, Matrix.col] at h0
  have hs : (Real.sqrt (RCLike.re (C i i)) : K)^2 = C i i := by
    rw [← RCLike.ofReal_pow, Real.sq_sqrt h0, hr]
  let s : K := Real.sqrt (RCLike.re (C i i))
  have hs0 : s ≠ 0 := fun h => hn (by rw [← hs]; change s^2 = 0; simp [h])
  refine ⟨s⁻¹, by simp [s, RCLike.star_def], ?_⟩
  rw [← hs]
  change s⁻¹ * s⁻¹ * s^2 = 1
  field_simp

lemma pivot {C : Matrix I I K} (hC : C.PosSemidef) (i : I) (r : K)
    (hr : star r = r) (hp : r*r*C i i = 1) :
    let v := fun j => C j i * r
    (C - outer v).PosSemidef ∧ (C - outer v).rank + 1 = C.rank := by
  classical
  let v := fun j => C j i * r
  let T := C - outer v
  let B := (1 : Matrix I I K) - vecMulVec (Pi.single i r) (star v)
  have he : C * B = T := by
    dsimp [B, T, outer]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_single]
    rfl
  have hz : T.row i = 0 := by
    funext j
    change C i j - (C i i * r) * star (C j i * r) = 0
    rw [StarMul.star_mul, hr, hC.isHermitian.apply]
    linear_combination -(C i j) * hp
  have hb : Bᴴ * T = T := by
    dsimp [B]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star,
      sub_mul, one_mul, vecMulVec_mul]
    have h : star (Pi.single i r : I → K) = Pi.single i r := by
      funext j
      by_cases hj : j = i <;> simp [hj, hr, Pi.single_apply]
    rw [h, single_vecMul, hz]
    simp
  have ht := hC.conjTranspose_mul_mul_same B
  rw [Matrix.mul_assoc, he, hb] at ht
  refine ⟨ht, ?_⟩
  have hu : T.rank < C.rank := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge ?_ ?_
    · rw [← he, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · intro h
      obtain ⟨w, hw⟩ := h (LinearMap.mem_range_self C.mulVecLin (Pi.single i 1))
      have hw' := congrFun hw i
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_single] at hw'
      have hzero : (T *ᵥ w) i = 0 := by
        change T.row i ⬝ᵥ w = 0
        rw [hz, zero_dotProduct]
      rw [hzero] at hw'
      have e : C i i = 0 := by simpa using hw'.symm
      simp [e] at hp
  have hl := rank_sum_le T (outer v)
  rw [show T + outer v = C from sub_add_cancel _ _] at hl
  have h1 : (outer v).rank ≤ 1 := rank_vecMulVec_le _ _
  change T.rank + 1 = C.rank
  omega
end

def blk (A W : Matrix I I K) : Matrix (I ⊕ I) (I ⊕ I) K :=
  fromBlocks A W (-(W.map star)) (A.map star)

def gram1 (u v : I → K) := outer u + outer v
def alt1 (u v : I → K) := vecMulVec u v - vecMulVec v u
def leftCol (u v : I → K) : I ⊕ I → K := Sum.elim u (star v)
def rightCol (u v : I → K) : I ⊕ I → K := Sum.elim v (-star u)

lemma blk_add (A W A' W' : Matrix I I K) :
    blk (A+A') (W+W') = blk A W + blk A' W' := by
  ext (i | i) (j | j) <;> simp [blk]
  abel

lemma blk_sub (A W A' W' : Matrix I I K) :
    blk (A-A') (W-W') = blk A W - blk A' W' := by
  rw [eq_sub_iff_add_eq, ← blk_add, sub_add_cancel, sub_add_cancel]

lemma blk_pair (u v : I → K) :
    blk (gram1 u v) (alt1 u v) = outer (leftCol u v) + outer (rightCol u v) := by
  ext (i | i) (j | j) <;>
    simp [blk, gram1, alt1, outer, leftCol, rightCol, vecMulVec_apply] <;> ring

variable [Fintype I]

lemma paired_step (A W : Matrix I I K) (h : (blk A W).PosSemidef)
    (hn : blk A W ≠ 0) :
    ∃ u v : I → K, (blk (A - gram1 u v) (W - alt1 u v)).PosSemidef ∧
      (blk (A - gram1 u v) (W - alt1 u v)).rank + 2 = (blk A W).rank := by
  have hex : ∃ i, A i i ≠ 0 := by
    by_contra! h0
    apply hn
    apply h.trace_eq_zero_iff.mp
    apply Finset.sum_eq_zero
    rintro (i | i) _
    · exact h0 i
    · change star (A i i) = 0
      simp [h0]
  obtain ⟨i, hi⟩ := hex
  let C := blk A W
  let a : I ⊕ I := Sum.inl i
  let b : I ⊕ I := Sum.inr i
  have hd : star (A i i) = A i i := h.isHermitian.apply a a
  have hw : W i i = 0 := by
    have hh := h.isHermitian.apply a b
    change star (-star (W i i)) = W i i at hh
    rw [star_neg, star_star] at hh
    linear_combination -hh / 2
  obtain ⟨r, hr, hp⟩ := scale_diag h a hi
  let u := fun j => A j i * r
  let v := fun j => -(W j i * r)
  refine ⟨u,v,?_⟩
  let x := leftCol u v
  let y := rightCol u v
  have hx : (fun j => C j a * r) = x := by
    funext j
    cases j <;> simp [x, u, v, leftCol, C, a, blk, hr, mul_comm]
  have h1 := pivot h a r hr hp
  change (C - outer (fun j => C j a * r)).PosSemidef ∧
    (C - outer (fun j => C j a * r)).rank + 1 = C.rank at h1
  rw [hx] at h1
  have xb : x b = 0 := by simp [x, b, leftCol, v, hw]
  have hx0 (j) : (C - outer x) j b = C j b := by simp [outer, vecMulVec_apply, xb]
  have hpb : r*r*(C - outer x) b b = 1 := by
    rw [hx0]
    change r*r*star (A i i) = 1
    rw [hd]
    exact hp
  have hy : (fun j => (C - outer x) j b * r) = -y := by
    funext j
    rw [hx0]
    cases j <;> simp [y, u, v, rightCol, C, b, blk, hr, mul_comm]
  have h2 := pivot h1.1 b r hr hpb
  dsimp only at h2
  have ho : outer (-y) = outer y := by ext; simp [outer]
  rw [hy, ho] at h2
  rw [blk_sub, blk_pair, ← sub_sub]
  exact ⟨h2.1, by change (C - outer x - outer y).rank + 2 = C.rank
                  rw [← h1.2, ← h2.2]⟩

/-- Both equations are imposed on the SAME columns. -/
def gram {n : ℕ} (u v : Fin n → I → K) := ∑ a, gram1 (u a) (v a)
def alt {n : ℕ} (u v : Fin n → I → K) := ∑ a, alt1 (u a) (v a)

omit [Fintype I] in
lemma gram_entries {n : ℕ} (u v : Fin n → I → K) (i j : I) :
    gram u v i j = ∑ a, (u a i * star (u a j) + v a i * star (v a j)) := by
  simp [gram, gram1, outer, Matrix.sum_apply, vecMulVec_apply]
omit [Fintype I] in
lemma alt_entries {n : ℕ} (u v : Fin n → I → K) (i j : I) :
    alt u v i j = ∑ a, (u a i * v a j - v a i * u a j) := by
  simp [alt, alt1, Matrix.sum_apply, vecMulVec_apply]

lemma necessary (n : ℕ) (u v : Fin n → I → K) :
    (blk (gram u v) (alt u v)).PosSemidef ∧
    (blk (gram u v) (alt u v)).rank ≤ 2*n := by
  induction n with
  | zero =>
    have hz : blk (gram u v) (alt u v) = 0 := by
      ext (i | i) (j | j) <;> simp [gram, alt, blk]
    rw [hz, rank_zero]
    exact ⟨PosSemidef.zero, Nat.zero_le _⟩
  | succ n ih =>
    let U := fun a : Fin n => u a.succ
    let V := fun a : Fin n => v a.succ
    have H := ih U V
    have hg : gram u v = gram1 (u 0) (v 0) + gram U V := Fin.sum_univ_succ _
    have ha : alt u v = alt1 (u 0) (v 0) + alt U V := Fin.sum_univ_succ _
    rw [hg, ha, blk_add, blk_pair]
    refine ⟨((posSemidef_vecMulVec_self_star _).add
      (posSemidef_vecMulVec_self_star _)).add H.1, ?_⟩
    apply (rank_sum_le _ _).trans
    apply (Nat.add_le_add (rank_sum_le _ _) H.2).trans
    unfold outer
    have h1 := rank_vecMulVec_le (leftCol (u 0) (v 0)) (star (leftCol (u 0) (v 0)))
    have h2 := rank_vecMulVec_le (rightCol (u 0) (v 0)) (star (rightCol (u 0) (v 0)))
    omega

lemma sufficient (n : ℕ) (A W : Matrix I I K) (h : (blk A W).PosSemidef)
    (hr : (blk A W).rank ≤ 2*n) :
    Even (blk A W).rank ∧ ∃ u v : Fin n → I → K, gram u v = A ∧ alt u v = W := by
  induction n generalizing A W
  all_goals
    by_cases hz : blk A W = 0
    · have hA : A = 0 := by
        ext i j
        exact congrFun (congrFun hz (Sum.inl i)) (Sum.inl j)
      have hW : W = 0 := by
        ext i j
        exact congrFun (congrFun hz (Sum.inl i)) (Sum.inr j)
      rw [hz, rank_zero]
      refine ⟨⟨0,rfl⟩, 0, 0, ?_, ?_⟩ <;>
        ext i j <;> simp [gram_entries, alt_entries, hA, hW]
    obtain ⟨x,y,h',r'⟩ := paired_step A W h hz
  · omega
  · rename_i n ih
    obtain ⟨he,u,v,hu,hv⟩ := ih _ _ h' (by omega)
    refine ⟨?_, Fin.cons x u, Fin.cons y v, ?_, ?_⟩
    · rw [← r']
      exact he.add (by decide : Even 2)
    · unfold gram at *
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hu, add_sub_cancel]
    · unfold alt at *
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hv, add_sub_cancel]

theorem gram_iff (n : ℕ) (A W : Matrix I I K) :
    (∃ u v : Fin n → I → K, gram u v = A ∧ alt u v = W) ↔
    (blk A W).PosSemidef ∧ (blk A W).rank ≤ 2*n := by
  constructor
  · rintro ⟨u,v,rfl,rfl⟩
    exact necessary _ _ _
  · rintro ⟨h,hr⟩
    exact (sufficient n A W h hr).2

theorem fixed_iff {k : ℕ} (n : ℕ) (a b : Fin k → I → K) (G Z : Matrix I I K) :
    (∃ u v : Fin n → I → K, gram a b + gram u v = G ∧ alt a b + alt u v = Z) ↔
    let C := blk (G - gram a b) (Z - alt a b)
    C.PosSemidef ∧ C.rank ≤ 2*n := by
  dsimp only
  rw [← gram_iff]
  simp only [eq_sub_iff_add_eq, add_comm]

lemma rank_even (A W : Matrix I I K) (h : (blk A W).PosSemidef) :
    Even (blk A W).rank :=
  (sufficient (blk A W).rank A W h (by omega)).1

theorem minimum (A W : Matrix I I K) (h : (blk A W).PosSemidef) (n : ℕ) :
    (∃ u v : Fin n → I → K, gram u v = A ∧ alt u v = W) ↔
      (blk A W).rank / 2 ≤ n := by
  rw [gram_iff, and_iff_right h]
  obtain ⟨k,hk⟩ := rank_even A W h
  omega
end PCT
