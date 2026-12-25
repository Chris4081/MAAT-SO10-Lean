import SpinSym
import Bloch

noncomputable section
namespace BasisF
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Single
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8500000

theorem real_components (x : Input) (i j : Orb) (ne : i ≠ j) (v : Four)
    (hv : Function.Injective v) :
    ∃ c d e f : ℝ, ∀ a b : ℂ, Circle a b →
      ‖observed (turn x i j a b) v‖^2 = c + (nx a b*d + ny a b*e + nz a b*f) := by
  let ψ := tensor (load x)
  let t : ℂ := Real.sqrt 24
  have act (a b : ℂ) : observed (turn x i j a b) v = t * Unitary16.act (rot i j a b) ψ v := by
    rw [observed,turn,Cut16.transform]
  by_cases occ : i ∈ supp v ∨ j ∈ supp v
  · have h (a b : ℂ) := spin_act i j ne a b v hv ψ (tensor_alt _) occ
    by_cases hi : i ∈ supp v
    · by_cases hj : j ∈ supp v
      · refine ⟨‖t*ψ v‖^2,0,0,0,?_⟩
        intro a b u
        have k : a*conj a + b*conj b = 1 := by rw [mul_comm a,mul_comm b];exact u
        have g : Unitary16.act (rot i j a b) ψ v = ψ v := by
          rw [h,if_pos hi,if_pos hj,if_pos hi,if_pos hj,flip_neg i j ne v hv ψ (tensor_alt _) hi hj]
          linear_combination ψ v*k
        simp [act,g]
      let u := t*ψ v
      let w := t*ψ (flip4 i j v)
      refine ⟨center u w,dx u w,dy u w,dz u w,?_⟩
      intro a b k
      rw [act,h,if_pos hi,if_neg hj,if_pos hi,if_neg hj,←(intensities a b k u w).1]
      congr 2
      unfold u w
      ring
    have hj := occ.resolve_left hi
    let u := t*ψ (flip4 i j v)
    let w := t*ψ v
    refine ⟨center u w,-dx u w,-dy u w,-dz u w,?_⟩
    intro a b k
    have g : observed (turn x i j a b) v = conj a*w + -conj b*u := by
      rw [act,h,if_neg hi,if_pos hj,if_neg hi,if_pos hj]
      unfold u w
      ring
    rw [g,(intensities a b k u w).2]
    ring
  push Not at occ
  exact ⟨‖t*ψ v‖^2,0,0,0,fun a b _ => by simp [act,spin_empty i j a b v ψ occ.1 occ.2]⟩

theorem blade_weights (x : Input) (i j : Orb) (ne : i ≠ j) (s : Finset Orb) :
    ∃ c d e f : ℝ, ∀ a b : ℂ, Circle a b →
      ‖load (turn x i j a b) s‖^2 = c + (nx a b*d + ny a b*e + nz a b*f) := by
  by_cases hs : s.card = 4
  · let v := labels ⟨s,hs⟩
    have e : supp v = s := supp_labels ⟨s,hs⟩
    have hv : Function.Injective v := (supp_card v).mp (by rw [e];exact hs)
    obtain ⟨c,d,l,f,h⟩ := real_components x i j ne v hv
    refine ⟨c,d,l,f,fun a b k => ?_⟩
    rw [← h a b k,observed_norm _ _ hv,e]
  exact ⟨0,0,0,0,fun _ _ _ => by simp [load_grade _ _ hs]⟩

theorem turn_zero (x : Input) (i j : Orb) (ne : i ≠ j) :
    turn x i j 1 0 = x := by
  have g : rot i j 1 0 = AffineAttainment.idFrame := by
    funext r s
    simp only [rot,AffineAttainment.idFrame,map_zero,map_one,neg_zero]
    split_ifs <;> grind
  unfold turn
  rw [g,Cut16.move]
  have e : Unitary16.act AffineAttainment.idFrame (tensor (load x)) = tensor (load x) := by
    funext v
    rw [Unitary16.act,Finset.sum_eq_single v]
    · simp [AffineAttainment.idFrame]
    · intro w _ nw
      obtain ⟨k,nk⟩ := not_forall.mp (mt funext nw)
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ k)
        (if_neg (Ne.symm nk))) _
    · simp
  rw [e,compress_tensor]

end BasisF
#check BasisF.real_components
#print axioms BasisF.real_components
#check BasisF.blade_weights
#print axioms BasisF.blade_weights
#check BasisF.turn_zero
#print axioms BasisF.turn_zero
