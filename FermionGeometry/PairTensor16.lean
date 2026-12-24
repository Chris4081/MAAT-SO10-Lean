import FermionGeometry.EightSign16
import FermionGeometry.PairSupport16
noncomputable section
namespace Purity16
open Finset Equiv Function Fock16 DeletionFock16
set_option maxHeartbeats 4200000
variable {i j : Orb} {x : Eight}

theorem axis_missing (hx : supp x = {i,j}ᶜ) : i ∉ leftS x ∧ j ∉ rightS x := by
  constructor
  · intro w
    obtain ⟨k,_,h⟩ := mem_image.mp w
    exact (miss_axes hx (.inl k)).1 h
  · intro w
    obtain ⟨k,_,h⟩ := mem_image.mp w
    exact (miss_axes hx (.inr k)).2 h

theorem mono_pair (s t : Finset Orb) (a b : ℂ) (st : sᶜ = t) :
    pair (mono s a) (mono t b) = phase s * a * b := by
  rw [pair_formula,Finset.sum_eq_single s]
  · rw [mono_at,mono_at,if_pos rfl,if_pos st]
  · intro u _ ne
    rw [mono_at,if_neg ne,mul_zero,zero_mul]
  · simp

theorem vol_formula (ij : i < j) (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    vol i j x = phase (insert i (leftS x)) *
        (sg i (leftS x) * orient (x ∘ Sum.inl)) *
        (sg j (rightS x) * orient (x ∘ Sum.inr)) := by
  obtain ⟨li,rj⟩ := axis_missing hx
  rw [vol,(word_formula _ (xi.comp Sum.inl_injective)).1,
    (word_formula _ (xi.comp Sum.inr_injective)).1,← leftS,← rightS,mono_put li,mono_put rj]
  exact mono_pair _ _ _ _ (inserted_compl ij xi hx)

theorem vol_norm (ij : i < j) (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    ‖vol i j x‖ = 1 := by
  have n (k : Orb) (s : Finset Orb) : ‖sg k s‖=1 := by
    have q := congrArg (fun z : ℂ => ‖z‖) (sg_sq k s)
    simp only [norm_mul,norm_one] at q
    nlinarith only [q,norm_nonneg (sg k s)]
  rw [vol_formula ij xi hx]
  simp only [norm_mul,phase_norm,n,orient_unit _ (xi.comp Sum.inl_injective),
    orient_unit _ (xi.comp Sum.inr_injective),one_mul]

theorem tensor_product (X : Space) (x : Eight) :
    24 * copies (tensor X) x =
      orient (x ∘ Sum.inl) * X (leftS x) * (orient (x ∘ Sum.inr) * X (rightS x)) := by
  have rt : (Real.sqrt 24 : ℂ) * (Real.sqrt 24 : ℂ) = 24 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 24)
  unfold copies tensor leftS rightS
  rw [div_mul_div_comm,rt]
  field_simp

theorem term_formula (X : Space) (ij : i < j) (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    vol i j x * (24 * copies (tensor X) x) = coeff X i j (insert i (leftS x)) := by
  obtain ⟨li,rj⟩ := axis_missing hx
  have l := (word_formula _ (xi.comp Sum.inl_injective)).2
  have r := (word_formula _ (xi.comp Sum.inr_injective)).2
  rw [vol_formula ij xi hx,tensor_product,coeff,inserted_compl ij xi hx,put_at,put_at,
    if_pos (mem_insert_self _ _),if_pos (mem_insert_self _ _),erase_insert li,
    erase_insert rj,sg_self,sg_self]
  conv_rhs => rw [← one_mul (phase _),← l,← one_mul (sg j _),← r]
  ring

theorem antisym_pair (X : Space) (gr : grade 4 X) (ij : i < j)
    (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    vol i j x * (24 * antisym (tensor X) x) = pair (put i X) (put j X) := by
  rw [pair_restricted X gr,← reindex_middle X xi hx,antisym,mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro s hs
  have xh : supp (x ∘ rep s) = {i,j}ᶜ := (supp_perm x _).trans hx
  rw [← left_image x hs,← term_formula X ij (xi.comp (rep s).injective) xh,
    vol_rep _ _ _ hs,term]
  ring

theorem norm_antisym_pair (X : Space) (gr : grade 4 X) (ij : i < j)
    (xi : Injective x) (hx : supp x = {i,j}ᶜ) :
    ‖antisym (tensor X) x‖^2 = ‖pair (put i X) (put j X)‖^2 / 576 := by
  rw [← antisym_pair X gr ij xi hx,norm_mul,vol_norm ij xi hx,one_mul,norm_mul]
  norm_num
  ring

end Purity16
