import Affine.Incident

/- Compare a one-orbital occupation directly with the trace-one marginal.
   No diagonality assumption is needed. -/
noncomputable section
namespace CPair
open Fock16 Purity16 DeletionFock16 Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 3200000

theorem occ_sum (x : Space) (i : Orb) :
    occ x i = ∑ s, if i ∈ s then ‖x s‖^2 else 0 := by
  have a := create_axis_norm i x
  rw [create_axis,putnorm] at a
  have b : ‖x‖^2 = (∑ s, if i ∈ s then 0 else ‖x s‖^2) +
      (∑ s, if i ∈ s then ‖x s‖^2 else 0) := by
    rw [EuclideanSpace.norm_sq_eq,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split <;> simp
  linarith only [a,b]

theorem occ_tensor (x : Space) (hx : grade 4 x) (i : Orb) :
    occ x i = ∑ a, if i ∈ supp a then ‖tensor x a‖^2 else 0 := by
  have g : grade 4 (put i (take i x)) := by
    intro s ne
    rw [put_take_at,hx _ ne,ite_self]
  have h := tensor_norm _ g
  rw [EuclideanSpace.norm_sq_eq,occ_sum] at *
  simp_rw [put_take_at,apply_ite (fun z : ℂ => ‖z‖), norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)] at h
  rw [← h]
  refine sum_congr rfl fun a _ => ?_
  rw [tensor,put_take_at,tensor]
  split <;> simp

theorem diag_slice (x : Space) (i : Orb) :
    (gamma (tensor x) 1 (fun _ => i) (fun _ => i)).re =
    ∑ a : Four, if a 0 = i then ‖tensor x a‖^2 else 0 := by
  let f : First 1 := fun _ => i
  have eq (a : First 1) (k : Last 1) : ((cut 1).symm (a,k)) 0 = i ↔ a=f := by
    have e : ((cut 1).symm (a,k)) 0 = a ⟨0,by decide⟩ :=
      congrFun (congrArg Prod.fst ((cut 1).apply_symm_apply (a,k))) ⟨0,by decide⟩
    rw [e]
    constructor
    · intro h
      funext j
      have u : j = ⟨0,by decide⟩ := Subtype.ext (Fin.ext (by have := j.property; change _ = 0; omega))
      subst j
      exact h
    · rintro rfl; rfl
  rw [← (cut 1).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_eq_single f]
  · simp [gamma,Complex.mul_conj,Complex.sq_norm,eq,amp,f]
  · intro a _ ne
    simp [eq,ne]
  · simp

theorem occ_diagonal (x : Space) (hx : grade 4 x) (i : Orb) :
    occ x i = 4*(gamma (tensor x) 1 (fun _ => i) (fun _ => i)).re := by
  let f (k : I) (a : Four) := if a k=i then ‖tensor x a‖^2 else 0
  have per (a : Four) : (if i ∈ supp a then ‖tensor x a‖^2 else 0) =
      ∑ k, f k a := by
    by_cases h : Function.Injective a
    · by_cases hi : i ∈ supp a
      · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
        rw [if_pos hi]
        simp [f,h.eq_iff]
      have ne : ∀ k, a k ≠ i := fun k h => hi (h ▸ mem_image_of_mem a (mem_univ k))
      simp [hi,f,ne]
    simp [f,repeated_zero (tensor_alt x) h]
  have rot (k : I) : ∑ a, f k a = ∑ a, f 0 a := by
    let e : Four ≃ Four := Equiv.arrowCongr (Equiv.swap k (0:I)) (Equiv.refl Orb)
    conv_lhs => rw [← e.sum_comp]
    refine sum_congr rfl fun a _ => ?_
    let p : Equiv.Perm I := Equiv.swap k 0
    have e1 : e a = a ∘ p := by simp [e,p,Equiv.arrowCongr]
    have u : ‖eps p‖ = 1 := by
      have q := congrArg (fun z : ℂ => ‖z‖) (eps_sq p)
      simp only [norm_mul,norm_one] at q
      nlinarith only [q,norm_nonneg (eps p)]
    unfold f
    rw [e1,tensor_alt,norm_mul,u,one_mul]
    simp [Function.comp,p]
  rw [occ_tensor _ hx,diag_slice]
  simp_rw [per]
  rw [sum_comm]
  simp_rw [rot]
  simp [I,f]
end CPair
