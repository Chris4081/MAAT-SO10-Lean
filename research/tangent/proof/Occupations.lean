import Seven.Final
noncomputable section
namespace SevenAudit
open FieldHessian Orbit89 Paper16 Purity16 Orbit16 Dual89 Fock16 Connect Ten Seven
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4800000

def around (x : Input) (j : Fin 210) (A : Finset Orb) (i l : Orb) : ℝ :=
  if A = insert l ((numbering j).val.erase i) then exchangeEntry x j i l else 0

theorem around_nn (x : Input) (j : Fin 210) (A : Finset Orb) (i l : Orb) :
    0 ≤ around x j A i l := by
  unfold around exchangeEntry
  split_ifs <;> positivity

theorem around_total (x : Input) (j : Fin 210) :
    (∑ A, ∑ i, ∑ l, around x j A i l) = exchangeMass x j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [around]

theorem single_swap (J A : Finset Orb) (a : A.card = 4) (b : J.card = 4)
    (u : (J ∩ A).card = 3) :
    ∃ i ∈ J, ∃ l ∉ J, A = insert l (J.erase i) := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (J \ A).card = 1 by rw [Finset.card_sdiff,b,Finset.inter_comm,u])
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp (show (A \ J).card = 1 by
    rw [Finset.card_sdiff,a,u])
  have hj := Finset.mem_sdiff.mp (show i ∈ J \ A by simp [hi])
  have ha := Finset.mem_sdiff.mp (show l ∈ A \ J by simp [hl])
  refine ⟨i,hj.1,l,ha.2,?_⟩
  ext k
  have v : k ∈ J ∧ k ∉ A ↔ k = i := by rw [← Finset.mem_sdiff,hi,Finset.mem_singleton]
  have z : k ∈ A ∧ k ∉ J ↔ k = l := by rw [← Finset.mem_sdiff,hl,Finset.mem_singleton]
  rw [Finset.mem_insert,Finset.mem_erase,ne_eq,←v,←z]
  tauto

theorem geometry (x : Input) (n : N x = 1) (j : Fin 210) :
    2*disjointMass x j ≤ 2 + 2*‖x j‖^2 + exchangeMass x j - occSum x (numbering j).val := by
  let J := (numbering j).val
  have b : J.card = 4 := (numbering j).property
  have mass : (∑ A, ‖load x A‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,load_norm]; exact n
  have main : (∑ A : Finset Orb, if A = J then ‖load x A‖^2 else 0) = ‖x j‖^2 := by
    simp [J,load_at x (numbering j)]
  have occ : occSum x J = ∑ A, ((J ∩ A).card : ℝ)*‖load x A‖^2 := by
    simp only [occSum,CPair.occ_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul]
  have all := Finset.sum_le_sum (s:=Finset.univ) (f:=fun A : Finset Orb =>
    2*(if Disjoint A J then ‖load x A‖^2 else 0) + ((J ∩ A).card:ℝ)*‖load x A‖^2)
    (g:=fun A => 2*‖load x A‖^2 + 2*(if A = J then ‖load x A‖^2 else 0) +
     ∑ i, ∑ l, around x j A i l) (by
      intro A _
      dsimp only
      have h : 0 ≤ ∑ i, ∑ l, around x j A i l :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => around_nn x j A i l
      by_cases a : A.card = 4
      · by_cases eq : A = J
        · have d : ¬ Disjoint J J := by simp; intro e; rw [e] at b; simp at b
          subst A
          rw [if_neg d,if_pos rfl,Finset.inter_self,b]
          push_cast
          linarith only [h]
        rw [if_neg eq]
        by_cases d : Disjoint A J
        · rw [if_pos d,Finset.disjoint_iff_inter_eq_empty.mp d.symm,Finset.card_empty]
          simpa using h
        rw [if_neg d]
        have c : (J ∩ A).card < 4 := by
          by_contra! hh
          have t : J ∩ A = J := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          exact eq (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp t) (by omega)).symm
        by_cases u : (J ∩ A).card = 3
        · obtain ⟨i,hi,l,hl,hs⟩ := single_swap J A a b u
          have r : ‖load x A‖^2 ≤ ∑ i, ∑ l, around x j A i l := by
            refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ∑ l, around x j A i l)
              (fun i _ => Finset.sum_nonneg (fun l _ => around_nn x j A i l)) (Finset.mem_univ i))
            refine le_trans ?_ (Finset.single_le_sum (f:=around x j A i)
              (fun l _ => around_nn x j A i l) (Finset.mem_univ l))
            rw [around,if_pos hs,exchangeEntry,if_pos (And.intro hi hl),←hs]
          rw [u]
          push_cast
          linarith only [r]
        have g : ((J ∩ A).card:ℝ) ≤ 2 := by exact_mod_cast (show (J ∩ A).card ≤ 2 by omega)
        linarith only [h,mul_le_mul_of_nonneg_right g (sq_nonneg ‖load x A‖)]
      simp [load_grade _ A a,h])
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mass,main,around_total,←occ] at all
  change 2*disjointMass x j + occSum x J ≤ _ at all
  exact le_sub_iff_add_le.mpr (by simpa only [mul_one] using all)

end SevenAudit
#check SevenAudit.around_nn
#print axioms SevenAudit.around_nn
#check SevenAudit.around_total
#print axioms SevenAudit.around_total
#check SevenAudit.single_swap
#print axioms SevenAudit.single_swap
#check SevenAudit.geometry
#print axioms SevenAudit.geometry
