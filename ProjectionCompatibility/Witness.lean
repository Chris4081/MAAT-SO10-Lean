import ProjectionCompatibility.Circle
namespace FullPf
open Matrix Finset Real PCT.Profil
noncomputable section
variable {K M : Type*} [RCLike K] [Fintype M] {r k : ℕ}
    {U : Matrix (Rows r) M K} {D : Matrix M M K} {m : ℝ}

theorem top_frame (hs : Selected D r m) :
    ∃ U : Matrix (Rows r) M K, U * Uᴴ = 1 ∧ g D U = (m:K) := by
  obtain ⟨h,d,V,A,t,hn,hc,_,rfl⟩ := hs
  let a := A.orderEmbOfFin hc
  let e (i : Rows r) : Rows h := (a i.1,i.2)
  have he : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    simp [e,a.injective.eq_iff]
  let W := Vᴴ.submatrix e id
  have hw : W * Wᴴ = 1 := by
    ext i j
    change (Vᴴ * Vᴴᴴ) (e i) (e j) = _
    rw [conjTranspose_conjTranspose,hn.orth,one_apply,one_apply];simp only [he.eq_iff]
  have hb : W * D * Wᵀ = blocks (d ∘ a) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    change (Vᴴ * D * Vᴴᵀ) (a i,b) (a j,c) = _
    rw [hn.embed,block_entry,block_entry];simp only [a.injective.eq_iff,Function.comp_apply]
  refine ⟨W,hw,?_⟩
  have hp : (∏ i ∈ A, d i) = ∏ j, d (a j) := by
    have ha : univ.image a = A := image_orderEmbOfFin_univ A hc
    conv_lhs => rw [← ha,prod_image a.injective.injOn]
  have hh := standard (d ∘ a) (1 : Matrix (Rows r) (Rows r) K)
  rw [g,transpose_one,Matrix.one_mul,Matrix.mul_one,det_one,mul_one] at hh
  rw [g,hb,hh,hp];simp

def weighted (U : Matrix (Rows r) M K) (v : Rows r → ℝ) : Space K r M :=
  pack (diagonal (fun i => (v i:K)) * U)

omit [Fintype M] in
lemma weight_entry (U : Matrix (Rows r) M K) (v : Rows r → ℝ) (i j) :
    weighted U v (i,j) = v i • U i j := by
  simp [weighted,pack,diagonal_mul,RCLike.real_smul_eq_coe_mul]

lemma weight_norm (hu : U * Uᴴ = 1) (v : Rows r → ℝ) :
    ‖weighted U v‖^2 = ∑ i, (v i)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [weight_entry,real_sq,← mul_sum]
  change (v i)^2 * sq (U i) = _
  rw [sq_frame hu,mul_one]

def w (i : Rows r) (a b : ℝ) (j : Rows r) := if j = i then a else b

lemma all_but_one (hk : k+2 = 2*r) (i : Rows r) (a b : ℝ) :
    ∑ j, (w i a b j)^2 = a^2 + ((k:ℝ)+1)*b^2 := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have he : (univ.erase i).card = k+1 := by rw [card_erase_of_mem (mem_univ _),card_univ,row_count];omega
  rw [sum_congr (s₂:=univ.erase i) (g:=fun _ => b^2) rfl
    (fun j hj => by simp [w,(mem_erase.mp hj).1]),sum_const,he,nsmul_eq_mul]
  simp [w]

lemma weight_pair (hk : k+2 = 2*r) (hu : U * Uᴴ = 1) (i : Rows r) :
    Pair (weighted U (w i 0 (√((k:ℝ)+1))⁻¹)) (weighted U (w i 1 0)) := by
  constructor
  · apply unit_sq
    rw [weight_norm hu,all_but_one hk,inv_pow,Real.sq_sqrt (by positivity)]
    field_simp;ring
  · apply unit_sq;rw [weight_norm hu,all_but_one hk];simp
  · rw [PiLp.inner_apply,Fintype.sum_prod_type]
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro l _
    rw [weight_entry,weight_entry]
    by_cases h : j=i <;> simp [w,h]

lemma weight_prod (hk : k+2 = 2*r) (i : Rows r) (a b : ℝ) :
    ∏ j, w i a b j = a*b^(k+1) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : (univ.erase i).card = k+1 := by rw [card_erase_of_mem (mem_univ _),card_univ,row_count];omega
  rw [prod_congr (s₂:=univ.erase i) (g:=fun _ => b) rfl
    (fun j hj => by simp [w,(mem_erase.mp hj).1]),prod_const,he]
  simp [w]
end
end FullPf
