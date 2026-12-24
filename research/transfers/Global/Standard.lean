import Global.Std
import Global.Square

noncomputable section
namespace YangOrbit
open Finset Fock16 Purity16 DeletionFock16 CPair Paper16
set_option maxHeartbeats 6200000

theorem std_skew : Alt std := by
  have a : ∀ i j : Orb, (i,j) ∈ edges → i < j := by decide
  intro i j
  unfold std
  split_ifs <;> first | ring1 | exact False.elim (lt_asymm (a i j (by assumption)) (a j i (by assumption)))

theorem std_up {i j : Orb} (lt : i < j) :
    std i j = if (i,j) ∈ edges then (3:ℂ)/5 else 0 := by
  have a : ∀ i j : Orb, (i,j) ∈ edges → i < j := by decide
  simp [std,show (j,i) ∉ edges from fun h => lt_asymm lt (a j i h)]

theorem ordered_pairs (i j k l : Orb) (a : i < j) (b : j < k) (c : k < l) :
    ({i,j,k,l} : Finset Orb) ∈ blades ↔ (i,j) ∈ edges ∧ (k,l) ∈ edges := by
  have tab : ∀ i j k l : Orb, i < j → j < k → k < l →
      (({i,j,k,l} : Finset Orb) ∈ blades ↔ (i,j) ∈ edges ∧ (k,l) ∈ edges) := by
    decide +kernel
  exact tab i j k l a b c

theorem eval_std (a : Four) (h : StrictMono a) :
    quad std a = if supp a ∈ blades then (9:ℂ)/25 else 0 := by
  have e : ∀ i j k : Orb, i < j → j < k → (i,k) ∉ edges := by decide +kernel
  have q : supp a = {a 0,a 1,a 2,a 3} := by
    rw [supp,show (univ : Finset I) = {0,1,2,3} by decide]
    simp only [image_insert,image_singleton]
  have x := h (show (0:I) < 1 by decide)
  have y := h (show (1:I) < 2 by decide)
  have z := h (show (2:I) < 3 by decide)
  unfold quad
  rw [std_up x,std_up z,std_up (x.trans y),std_up (x.trans (y.trans z)),
    if_neg (e _ _ _ x y), if_neg (e _ _ _ x (y.trans z)), q]
  simp only [ordered_pairs _ _ _ _ x y z]
  split_ifs <;> first | ring1 | tauto

theorem standard (y : Input) (unit : ∑ i, ‖y i‖^2 = 1) (z : ℂ)
    (e : load y = z • CPair.make std (CPair.make std vac)) :
    ∃ a : ℂ, ‖a‖^2 = 1/10 ∧ load y = representative a := by
  let c := z*(18/25:ℂ)
  have rep (s : Finset Orb) : load y s = if s ∈ blades then c else 0 := by
    by_cases h : s.card = 4
    · let b : Blade := ⟨s,h⟩
      have mono : StrictMono (labels b) := (s.orderEmbOfFin h).strictMono
      have eq := tensor_square std std_skew z (labels b)
      rw [← e,tensor,sorted_orient _ mono,one_mul,eval_std _ mono,supp_labels] at eq
      change load y s / (Real.sqrt 24 : ℂ) = _ at eq
      have hn : (Real.sqrt 24 : ℂ) ≠ 0 := by
        exact_mod_cast (show Real.sqrt 24 ≠ 0 by positivity)
      rw [div_eq_iff hn] at eq
      rw [eq]
      change _ * (if s ∈ blades then (9:ℂ)/25 else 0) * _ = _
      unfold c
      split <;> field_simp <;> ring
    have hc : ∀ s ∈ blades, s.card = 4 := by decide +kernel
    rw [load_grade _ s h,if_neg (fun m => h (hc s m))]
  have r : load y = representative c := by ext s : 1; exact rep s
  refine ⟨c,?_,r⟩
  have n := (load_norm y).trans unit
  rw [EuclideanSpace.norm_sq_eq,← sum_subset (subset_univ blades) (by
    intro s _ ne
    rw [rep,if_neg ne,norm_zero,zero_pow (by decide : 2 ≠ 0)])] at n
  rw [sum_congr rfl (fun s hs => by rw [rep,if_pos hs] : ∀ s ∈ blades, ‖load y s‖^2 = ‖c‖^2),
    sum_const,show blades.card = 10 by decide,nsmul_eq_mul] at n
  norm_num at n
  linarith only [n]

#print axioms standard
end YangOrbit
