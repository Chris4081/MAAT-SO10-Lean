import MAATSO10.Count
import MAATSO10.Plane
noncomputable section
namespace MAAT
open Matrix
open scoped Matrix

abbrev TensorD (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => Four) ℝ
def radialTensor (n : ℕ) (f : Four → ℝ) : TensorD n :=
  ∑ σ : Equiv.Perm (Fin n), (iteratedFDeriv ℝ n f 0).domDomCongr σ

def OrthTensor {n} (M : TensorD n) : Prop :=
  ∀ g : Rotation, g*gᵀ = 1 → ∀ u : Fin n → Four, M (changeAxes g ∘ u) = M u
def SymTensor {n} (M : TensorD n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ u : Fin n → Four, M (u ∘ σ) = M u

theorem radial_sym (n : ℕ) (f : Four → ℝ) : SymTensor (radialTensor n f) := by
  intro σ u
  simp only [radialTensor,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply,Function.comp_apply]
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ => iteratedFDeriv ℝ n f 0 fun i => u (τ i))

theorem poly_cont {k : ℕ} {f : Four → ℝ} (hf : DegreeLE k f) (n : ℕ) : ContDiff ℝ n f := by
  obtain ⟨p,hd,hp⟩ := hf
  rw [← funext hp]
  clear hp hd
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p i h => simp only [map_mul,MvPolynomial.eval_X]; exact h.mul (contDiff_apply ℝ ℝ _)

theorem radial_orth {k : ℕ} {f : Four → ℝ} (hf : DegreeLE k f) (hi : OInvariant f)
    (n : ℕ) : OrthTensor (radialTensor n f) := by
  intro g hg u
  let G : Four →ₗ[ℝ] Four := ⟨⟨changeAxes g,change_add g⟩,change_scale g⟩
  let L := G.toContinuousLinearMap
  have he : f ∘ L = f := funext (hi g hg)
  have h := L.iteratedFDeriv_comp_right (poly_cont hf n) 0 (i := n) le_rfl
  rw [he,map_zero] at h
  simp only [radialTensor,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply,Function.comp_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (congrArg (fun M : TensorD n => M fun i => u (σ i)) h).symm

theorem radial_diagonal {k : ℕ} {f : Four → ℝ} (hf : DegreeLE k f) (n : ℕ) (x : Four) :
    radialTensor n f (fun _ => x) =
    (n.factorial:ℝ) * iteratedDeriv n (fun t : ℝ => f (t • x)) 0 := by
  let L : ℝ →L[ℝ] Four := (1 : ℝ →L[ℝ] ℝ).smulRight x
  have h := L.iteratedFDeriv_comp_right (poly_cont hf n) 0 (i := n) le_rfl
  rw [map_zero] at h
  change _ = _ * iteratedDeriv n (f ∘ L) 0
  rw [iteratedDeriv_eq_iteratedFDeriv,h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hx : L 1 = x := by simp [L]
  simp [radialTensor,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply,hx,Fintype.card_perm]

theorem univar_iter (q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => q.eval t) = fun t => (Polynomial.derivative^[n] q).eval t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun _ => Polynomial.deriv _

theorem radial_coeff (p : Poly) (f : Four → ℝ) (hp : ∀ x, MvPolynomial.eval x p = f x)
    (n : ℕ) (x : Four) : radialTensor n f (fun _ => x) =
      (n.factorial:ℝ)^2 * (ray p x).coeff n := by
  rw [radial_diagonal (show DegreeLE p.totalDegree f from ⟨p,le_rfl,hp⟩)]
  have he : (fun t : ℝ => f (t • x)) = fun t => (ray p x).eval t :=
    funext fun t => by rw [ray_eval,hp]
  rw [he,univar_iter]; dsimp only; rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self,pow_two,mul_assoc]

def bladeVec (s : Blade) : Four := Pi.single s 1

theorem tensor_basis {n : ℕ} (M : TensorD n)
    (h : ∀ s : Fin n → Blade, M (bladeVec ∘ s) = 0) (u : Fin n → Four) : M u = 0 := by
  have he : u = fun j => ∑ s : Blade, u j s • bladeVec s := by
    funext j i
    simp [bladeVec,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  rw [M.map_sum (α := fun _ => Blade) (fun j s => u j s • bladeVec s)]
  refine Finset.sum_eq_zero fun s _ => ?_
  exact (M.map_smul_univ (fun j => u j (s j)) (bladeVec ∘ s)).trans (by rw [h,smul_zero])
end MAAT
