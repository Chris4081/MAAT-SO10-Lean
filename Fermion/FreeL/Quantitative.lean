import FreeL.Rigid
noncomputable section
namespace PairBox.Free
set_option maxHeartbeats 6500000
def loss (t : ℝ) := ((18*t^2-1)*(2*t^2-1))^2

lemma sum_invariant (f : ℝ → ℝ) (x : PairAmp) (p : G) :
    ∑ i, f (rel x p i) = ∑ i, f (x i) := by
  have count (z : PairAmp) : (∑ i, ∑ j, f (edge z i j)) = 2*(∑ i, f (z i))+5*f 0 := by
    simp [Fin.sum_univ_succ, edge]; ring
  have eq : (∑ i, ∑ j, f (edge (rel x p) i j)) = ∑ i, ∑ j, f (edge x i j) := by
    simp only [edge_rel]
    calc
      _ = ∑ i, ∑ j, f (edge x (p i) j) := Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp p (fun j => f (edge x (p i) j))
      _ = _ := Equiv.sum_comp p (fun i => ∑ j, f (edge x i j))
  rw [count,count] at eq
  linarith

lemma loss_avg (x : PairAmp) (i : Fin 10) :
    M x (fun y => loss (y i)) = M x (fun y => defect y ^ 2) := by
  obtain ⟨p,hp⟩ := reach i
  apply move x p
  intro y
  unfold defect loss
  rw [hp]

theorem gap (x : PairAmp) (h : Feasible x) :
    ∑ i, loss (x i) ≤ 9720 * (89/972 - value x) := by
  let c := M x (fun _ => 1)
  have he : (∑ i, loss (x i))*c = 10 * M x (fun y => defect y ^ 2) := by
    calc
      _ = ∑ p : G, ∑ i, loss (rel x p i) := by
        unfold c M
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [sum_invariant, mul_one]
      _ = ∑ i, M x (fun y => loss (y i)) := Finset.sum_comm
      _ = _ := by simp_rw [loss_avg]; norm_num
  have a : ∑ i, loss (x i) ≤ 10*(31-27*W x) := by
    apply le_of_mul_le_mul_right _ (mass_pos x)
    change (∑ i, loss (x i))*c ≤ _
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (stability x h) (by norm_num)
  unfold value
  linarith

theorem boundary_gap (x : PairAmp) (h : Feasible x) :
    value x ≤ 89/972 - ((Finset.univ.filter (fun i => x i = 0)).card : ℝ)/9720 := by
  classical
  have low : ((Finset.univ.filter (fun i => x i = 0)).card : ℝ) ≤ ∑ i, loss (x i) := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => x i = 0), (1:ℝ) := by simp
      _ ≤ _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro i _
        split
        · rename_i e; norm_num [loss,e]
        · exact sq_nonneg _
  linarith [gap x h]
end PairBox.Free
