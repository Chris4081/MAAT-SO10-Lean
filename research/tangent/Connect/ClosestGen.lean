import Connect.ClosestExp

/- For an ordered four-index tensor a derivative inserts A into each of
   the four slots. Compression uses the original blade orientation. -/
noncomputable section
namespace Connect
open Orbit16 Paper16 Purity16 Orbit89 AffineAttainment Finset
open scoped Matrix InnerProductSpace
set_option maxHeartbeats 4400000

def insertA (A : Matrix10) (ψ : State) (v : Four) : ℂ :=
  ∑ i, ∑ j : Orb, A (v i) j * ψ (Function.update v i j)

def generator (A : Matrix10) (x : Input) : Input :=
  compress (insertA A (tensor (load x)))

theorem slot_sum (A : Matrix10) (ψ : State) (v : Four) (i : I) :
    (∑ w : Four, (∏ k ∈ univ.erase i, idFrame (v k) (w k)) * A (v i) (w i) * ψ w) =
    ∑ j : Orb, A (v i) j * ψ (Function.update v i j) := by
  let f (j : Orb) := Function.update v i j
  have inj : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h i
  rw [← sum_subset (subset_univ (univ.image f)) ?_,sum_image inj.injOn]
  · refine sum_congr rfl fun j _ => ?_
    have p : (∏ k ∈ univ.erase i, idFrame (v k) (f j k)) = 1 := by
      refine prod_eq_one fun k hk => ?_
      simp [f,idFrame,Function.update_of_ne (mem_erase.mp hk).1]
    simp [p,f]
  · intro w _ hw
    have ex : ∃ k, k ≠ i ∧ v k ≠ w k := by
      by_contra! h
      apply hw
      refine mem_image.mpr ⟨w i,mem_univ _,?_⟩
      funext k
      by_cases hk : k = i
      · subst k; simp [f]
      · simp [f,hk,h k hk]
    obtain ⟨k,ne,fail⟩ := ex
    rw [prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩)
          (show idFrame (v k) (w k) = 0 by simp [idFrame,fail]),zero_mul,zero_mul]

theorem act_derivative (A : Matrix10) (ψ : State) (v : Four) :
    HasDerivAt (fun t => Unitary16.act (flow A t) ψ v) (insertA A ψ v) 0 := by
  let term (w : Four) := (∑ i, (∏ k ∈ univ.erase i, idFrame (v k) (w k))
    * A (v i) (w i)) * ψ w
  have d (w : Four) : HasDerivAt (fun t => (∏ i, flow A t (v i) (w i)) * ψ w) (term w) 0 := by
    have p := HasDerivAt.fun_finset_prod (u:=univ) (f:=fun i t => flow A t (v i) (w i))
      (f':=fun i => A (v i) (w i)) (fun i _ => flow_derivative A _ _)
    simpa only [term,flow_zero,smul_eq_mul] using p.mul_const (ψ w)
  have link : (∑ w, term w) = insertA A ψ v := by
    simp only [term,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => slot_sum A ψ v i
  rw [← link]
  exact HasDerivAt.fun_sum (u:=univ) (A:=fun w t => (∏ i, flow A t (v i) (w i)) * ψ w)
    (A':=term) (fun w _ => d w)

theorem generator_derivative (A : Matrix10) (x : Input) (i : Fin 210) :
    HasDerivAt (fun t => Cut16.move (flow A t) x i) (generator A x i) 0 :=
  (act_derivative A (tensor (load x)) (labels (numbering i))).const_mul (Real.sqrt 24 : ℂ)

theorem stationary (x : Input) (U : Matrix10) (hu : Unitary16.Unitary U)
    (minU : ∀ V : Matrix10, Unitary16.Unitary V →
      (∑ i, ‖Cut16.move U x i - starState i‖^2) ≤ ∑ i, ‖Cut16.move V x i - starState i‖^2)
    (A : Matrix10) (skew : (Matrix.of A)ᴴ = -(Matrix.of A)) :
    ∑ i, inner ℝ (Cut16.move U x i - starState i) (generator A starState i) = 0 :=
  stationary_path x U hu minU (flow A) (flow_unitary A skew) (flow_zero A)
    (generator A starState) (generator_derivative A starState)

end Connect
#check Connect.slot_sum
#print axioms Connect.slot_sum
#check Connect.act_derivative
#print axioms Connect.act_derivative
#check Connect.generator_derivative
#print axioms Connect.generator_derivative
#check Connect.stationary
#print axioms Connect.stationary
