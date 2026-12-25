import SingleSum
noncomputable section
namespace Single
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven SevenAudit Rest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 6500000

variable {T : Family} {A B D K X Y U V : Blade} {a b : Orb}

def deg (x : Input) (X : Blade) := ∑ Y ∈ supp x with Disjoint X Y, size x Y ^ 2

theorem degree_pair (x : Input) (n : N x = 1) (e : Ed (supp x) X Y) :
    deg x X + deg x Y ≤ 1 := by
  have d : Disjoint ((supp x).filter (Disjoint X)) ((supp x).filter (Disjoint Y)) := by
    refine Finset.disjoint_left.mpr fun Z h k => ?_
    have t := size10 ((X ∪ Y) ∪ Z)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp k).2⟩),
      whole (four x) e,four x Z (Finset.mem_filter.mp h).1] at t
    omega
  rw [deg,deg,←Finset.sum_union d,←normalized_size x n]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (fun _ _ _ => sq_nonneg _)

theorem weight (x : Input) (g : Blade → ℝ) :
    ∑ e ∈ edges (supp x), val x e ^ 2 * g e.1 =
      ∑ X ∈ supp x, size x X ^ 2 * deg x X * g X := by
  rw [edges,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [deg,Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases d : Disjoint X Y <;> simp [val,d,mul_pow]

theorem triangle_free (x : Input) (n : N x = 1) :
    (∑ e ∈ edges (supp x), val x e ^ 2) ≤ 1/2 := by
  let E := edges (supp x)
  have sw : (∑ e ∈ E, val x e ^ 2 * deg x e.1) = ∑ e ∈ E, val x e ^ 2 * deg x e.2 := by
    have swap (e : Blade × Blade) (h : e ∈ E) : e.swap ∈ E :=
      (mem _ _).mpr (flip ((mem _ _).mp h))
    refine Finset.sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) swap swap
      (fun e _ => Prod.swap_swap e) (fun e _ => Prod.swap_swap e) ?_
    intro e _
    simp [val,mul_comm (size x e.2)]
  have up : (∑ e ∈ E, val x e ^ 2 * deg x e.1) + (∑ e ∈ E, val x e ^ 2 * deg x e.2)
      ≤ ∑ e ∈ E, val x e ^ 2 := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [←mul_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (degree_pair x n ((mem _ _).mp hi))
  rw [←sw] at up
  have d := weight x (fun _ => 1)
  simp only [mul_one] at d
  unfold E at up
  rw [weight x (deg x),d] at up
  have low : 0 ≤ ∑ X ∈ supp x,
    (4*(size x X ^ 2 * deg x X * deg x X) - 4*(size x X ^ 2 * deg x X) + size x X ^ 2) := by
    refine Finset.sum_nonneg fun X _ => ?_
    linarith only [mul_nonneg (sq_nonneg (size x X)) (sq_nonneg (2*deg x X-1))]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
    normalized_size x n] at low
  rw [d]
  linarith only [up,low]

theorem at_most_two (ff : Free T) (S : Blade) :
    ((edges T).filter (fun e => out e = S)).card ≤ 2 := by
  let E := (edges T).filter (fun e => out e = S)
  by_cases h : E.Nonempty
  · obtain ⟨⟨X,Y⟩,h⟩ := h
    obtain ⟨e,he⟩ := Finset.mem_filter.mp h
    have l := (mem X Y).mp e
    have sub : E ⊆ {(X,Y),(Y,X)} := by
      rintro ⟨U,V⟩ hu
      obtain ⟨g,hg⟩ := Finset.mem_filter.mp hu
      have r := (mem U V).mp g
      have w : U ∪ V = X ∪ Y := hg.trans he.symm
      rcases ff U V X Y r l w with a|a
      · subst U
        rw [same_right r l w]
        simp
      · subst U
        rw [same_right r (flip l) (w.trans (Finset.union_comm _ _))]
        simp
    exact (Finset.card_le_card sub).trans (by
      rcases eq_or_ne (X,Y) (Y,X) with a|a <;> simp [a])
  exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).le.trans (by decide)

theorem simple (x : Input) (n : N x = 1) (ff : Free (supp x)) : squareSum x ≤ 1 := by
  have up : (∑ e ∈ edges (supp x), mass x (out e)^2) ≤ 2*squareSum x := by
    rw [←Finset.sum_fiberwise _ out,squareSum,Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have t := at_most_two ff S
    apply le_trans (b:=(∑ _e ∈ (edges (supp x)).filter (fun e => out e = S), mass x S^2))
    · exact le_of_eq (Finset.sum_congr rfl fun e h => by rw [(Finset.mem_filter.mp h).2])
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast t) (sq_nonneg _)
  have q : 0 ≤ squareSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (edges (supp x)) (val x) (fun e => mass x (out e))
  rw [←dual] at cs
  have z := cs.trans (mul_le_mul (triangle_free x n) up (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by norm_num))
  nlinarith only [z,sq_nonneg (squareSum x - 1)]

end Single
#check Single.degree_pair
#print axioms Single.degree_pair
#check Single.weight
#print axioms Single.weight
#check Single.triangle_free
#print axioms Single.triangle_free
#check Single.at_most_two
#print axioms Single.at_most_two
#check Single.simple
#print axioms Single.simple
