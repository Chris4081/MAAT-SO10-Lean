import MAATSO10.Polar
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

lemma dual_coord (g : Rotation) (hg : g*gᵀ = 1) (s : Blade) (y : Four) :
    (∑ i, changeAxes gᵀ (bladeVec s) i * y i) = changeAxes g y s := by
  have hh : gᵀ*(gᵀ)ᵀ = 1 := by rw [Matrix.transpose_transpose]; exact Matrix.mul_eq_one_comm.mp hg
  have he := change_dot _ hh (bladeVec s) (changeAxes g y)
  rw [change_inv g hg] at he
  simpa [bladeVec,Pi.single_apply] using he

def permAxes (σ : Equiv.Perm Axis) : Rotation :=
  Matrix.of fun a i => if a = σ i then 1 else 0

lemma permOrth (σ : Equiv.Perm Axis) : permAxes σ * (permAxes σ)ᵀ = 1 := by
  apply Matrix.mul_eq_one_comm.mp
  ext i j
  simp [permAxes,Matrix.mul_apply,Matrix.one_apply,eq_comm]

lemma permEntry (σ : Equiv.Perm Axis) (a b c d : Axis) (x : Four) :
    e (changeAxes (permAxes σ) x) a b c d = e x (σ a) (σ b) (σ c) (σ d) := by
  change op (changeAxes _ _) (a,b) (c,d) = _
  rw [change_op]
  change pull (permAxes σ) x (a,b) (c,d) = _
  rw [pull_sum]
  simp [permAxes]

lemma permBlade (σ : Equiv.Perm Axis) (s t : Blade)
    (ht : ∀ i, i ∈ s.val ↔ σ i ∈ t.val) :
    ∃ r : ℝ, changeAxes (permAxes σ)ᵀ (bladeVec s) = r • bladeVec t := by
  obtain ⟨a,b,c,d,_,_,_,_,_,_,hs⟩ := Finset.card_eq_four.mp s.property
  have ht' : t.val = {σ a,σ b,σ c,σ d} := by
    ext z
    obtain ⟨i,rfl⟩ := σ.surjective z
    simp [← ht,hs]
  have h₁ := s.property
  have h₂ := t.property
  rw [hs] at h₁
  rw [ht'] at h₂
  have he (y : Four) := permEntry σ a b c d y
  have hu : (sgn4 a b c d : ℝ)^2 = 1 := by exact_mod_cast sign_unit a b c d h₁
  refine ⟨(sgn4 a b c d : ℝ) * sgn4 (σ a) (σ b) (σ c) (σ d),?_⟩
  have hc (y : Four) : changeAxes (permAxes σ) y s =
      (sgn4 a b c d : ℝ) * sgn4 (σ a) (σ b) (σ c) (σ d) * y t := by
    have hh := he y
    simp only [e,← hs,← ht',pick,s.property,t.property,dif_pos] at hh
    linear_combination (sgn4 a b c d : ℝ) * hh - changeAxes (permAxes σ) y s * hu
  funext i
  simpa [bladeVec,Pi.single_apply,eq_comm] using
    (dual_coord _ (permOrth σ) s (bladeVec i)).trans (hc _)

def flipAxis (i a : Axis) : ℝ := if a = i then -1 else 1
def flipMatrix (i : Axis) : Rotation := Matrix.diagonal (flipAxis i)

lemma flipOrth (i : Axis) : flipMatrix i * (flipMatrix i)ᵀ = 1 := by
  rw [flipMatrix,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
  have h : (fun a => flipAxis i a * flipAxis i a) = fun _ => 1 := by
    funext a; simp [flipAxis]; split <;> norm_num
  rw [h]; rfl

lemma flipCoord (i : Axis) (s : Blade) (x : Four) :
    changeAxes (flipMatrix i) x s = (if i ∈ s.val then -1 else 1) * x s := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,hs⟩ := Finset.card_eq_four.mp s.property
  have hu : (sgn4 a b c d : ℝ)^2 = 1 := by
    exact_mod_cast sign_unit a b c d (hs ▸ s.property)
  apply mul_left_cancel₀ (show (sgn4 a b c d : ℝ) ≠ 0 from fun h => by simp [h] at hu)
  have he : e (changeAxes (flipMatrix i) x) a b c d =
      flipAxis i a * flipAxis i b * e x a b c d * (flipAxis i c * flipAxis i d) := by
    change op (changeAxes _ _) (a,b) (c,d) = _
    rw [change_op,flipMatrix,lift_diag,Matrix.diagonal_transpose,Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rfl
  simp only [e,← hs,pick,s.property,dif_pos] at he
  rw [hs,he]
  simp only [Finset.mem_insert,Finset.mem_singleton,flipAxis]
  split_ifs <;> first | ring1 | grind

lemma flipBlade (i : Axis) (s : Blade) :
    changeAxes (flipMatrix i) (bladeVec s) =
      (if i ∈ s.val then (-1:ℝ) else 1) • bladeVec s := by
  funext t
  rw [flipCoord]
  by_cases ht : t = s <;> simp [bladeVec,ht,Pi.single_apply]

def profile {n} (s : Fin n → Blade) (i : Axis) : Finset (Fin n) :=
  Finset.univ.filter fun k => i ∈ (s k).val

@[simp] lemma mem_profile {n} (s : Fin n → Blade) (i : Axis) (k : Fin n) :
    k ∈ profile s i ↔ i ∈ (s k).val := by simp [profile]

lemma parity {n} {M : TensorD n} (ho : OrthTensor M) (s : Fin n → Blade)
    (hn : M (bladeVec ∘ s) ≠ 0) (i : Axis) : Even (profile s i).card := by
  have he := ho _ (flipOrth i) (bladeVec ∘ s)
  simp only [Function.comp_def,flipBlade] at he
  rw [M.map_smul_univ,smul_eq_mul] at he
  have hp : (-1:ℝ)^(profile s i).card = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul]
    rw [← Finset.prod_const,profile,Finset.prod_filter]
    exact he
  exact (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).mp hp

lemma move_zero {n} {M : TensorD n} (ho : OrthTensor M)
    {s t : Fin n → Blade} (ht : M (bladeVec ∘ t) = 0)
    (σ : Equiv.Perm Axis) (he : ∀ i, profile s i = profile t (σ i)) :
    M (bladeVec ∘ s) = 0 := by
  have h (k : Fin n) := permBlade σ (s k) (t k) (fun i => by
    rw [← mem_profile,he,mem_profile])
  choose r hr using h
  have hg : (permAxes σ)ᵀ * ((permAxes σ)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact Matrix.mul_eq_one_comm.mp (permOrth σ)
  rw [← ho _ hg]
  have hu : changeAxes (permAxes σ)ᵀ ∘ (bladeVec ∘ s) =
      fun k => r k • (bladeVec ∘ t) k := funext hr
  rw [hu,M.map_smul_univ,ht,smul_zero]
end MAAT
