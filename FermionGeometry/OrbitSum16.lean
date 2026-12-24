import FermionGeometry.Purity16
noncomputable section
namespace Purity16
open Finset Equiv Function
set_option maxHeartbeats 4200000
variable {α : Type} [Fintype α] [DecidableEq α]

def supp (x : α → Orb) := univ.image x

theorem supp_perm (x : α → Orb) (p : Perm α) : supp (x ∘ p) = supp x := by
  rw [supp,← image_image,image_univ_of_surjective p.surjective];rfl

omit [DecidableEq α] in
theorem supp_card (x : α → Orb) :
    (supp x).card = Fintype.card α ↔ Injective x := by
  rw [supp,← card_univ,card_image_iff]
  simp [Set.InjOn,Injective]

theorem repeated_zero {f : (α → Orb) → ℂ}
    (alt : ∀ x (σ : Perm α), f (x ∘ σ) = eps σ * f x)
    {x : α → Orb} (hx : ¬Injective x) : f x = 0 := by
  unfold Injective at hx
  push Not at hx
  obtain ⟨i,j,h,ne⟩ := hx
  have same : x ∘ Equiv.swap i j = x := by
    funext k
    by_cases ki : k=i
    · simpa [ki] using h.symm
    by_cases kj : k=j
    · simpa [kj] using h
    simp [Equiv.swap_apply_of_ne_of_ne ki kj]
  have z := alt x (Equiv.swap i j)
  rw [same,eps,Perm.sign_swap ne] at z
  norm_num at z
  linear_combination (norm:=ring) (z)/2

theorem fiber_card {s : Finset Orb} (hs : s.card = Fintype.card α) :
    (univ.filter (fun x : α → Orb => supp x = s)).card =
    Nat.factorial (Fintype.card α) := by
  let e : α ≃ ↥s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hs])
  let y (a : α) : Orb := (e a).val
  have yi : Injective y := fun _ _ h => e.injective (Subtype.ext h)
  have ys : supp y = s := by
    ext i
    simp only [supp,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩;exact (e j).property
    · intro hi
      obtain ⟨a,ha⟩ := e.surjective ⟨i,hi⟩
      exact ⟨a,congrArg Subtype.val ha⟩
  rw [← Fintype.card_perm,← card_univ]
  symm
  refine card_bij (fun p _ => y ∘ p) ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,(supp_perm y p).trans ys⟩
  · intro p _ q _ h
    exact Equiv.ext (fun i => yi (congrFun h i))
  · intro x hx
    have hu := (mem_filter.mp hx).2
    have xi := (supp_card x).mp ((congrArg Finset.card hu).trans hs)
    have lift (i : α) : ∃ j, y j = x i := by
      have hi : x i ∈ supp y := by rw [ys,← hu]; exact mem_image_of_mem x (mem_univ _)
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      exact ⟨j,hj⟩
    choose p hp using lift
    have pi' : Injective p := fun i j h => xi (by rw [← hp,← hp j,h])
    let P := Equiv.ofBijective p ⟨pi',Finite.injective_iff_surjective.mp pi'⟩
    exact ⟨P,mem_univ _,funext hp⟩

theorem orbit_sum {f : (α → Orb) → ℂ}
    (alt : ∀ x (σ : Perm α), f (x ∘ σ) = eps σ * f x) :
    ∑ x, ‖f x‖^2 = ∑ s ∈ univ.powersetCard (Fintype.card α),
      ∑ x with supp x = s, ‖f x‖^2 := by
  rw [← sum_fiberwise univ supp]
  symm
  apply sum_subset (subset_univ _)
  intro s _ hs
  refine sum_eq_zero fun x hx => ?_
  have hi : ¬Injective x := by
    intro hi
    apply hs
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [← (mem_filter.mp hx).2];exact (supp_card x).mpr hi⟩
  rw [repeated_zero alt hi];simp

theorem single_fiber {f : (α → Orb) → ℂ} {s : Finset Orb}
    (hs : s.card = Fintype.card α) (c : ℝ)
    (h : ∀ x, Injective x → supp x = s → ‖f x‖^2 = c) :
    ∑ x with supp x = s, ‖f x‖^2 = Nat.factorial (Fintype.card α) * c := by
  rw [← fiber_card hs,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  have he := (mem_filter.mp hx).2
  exact h x ((supp_card x).mp ((congrArg Finset.card he).trans hs)) he

theorem pairs_sum (f : Finset Orb → ℝ) :
    ∑ s ∈ (univ : Finset Orb).powersetCard 8, f s =
      ∑ i : Orb, ∑ j : Orb with i < j, f ({i,j}ᶜ : Finset Orb) := by
  let u := (univ : Finset (Orb × Orb)).filter (fun x => x.1 < x.2)
  have step : ∑ x ∈ u, f ({x.1,x.2}ᶜ : Finset Orb) =
      ∑ i : Orb, ∑ j : Orb with i < j, f ({i,j}ᶜ : Finset Orb) := by
    simp only [u,sum_filter,Fintype.sum_prod_type]
  rw [← step]
  symm
  refine sum_bij (fun x _ => ({x.1,x.2}ᶜ : Finset Orb)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have he := (mem_filter.mp hx).2
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [card_compl,ne_of_lt he,Orb]⟩
  · rintro ⟨i,j⟩ h1 ⟨k,l⟩ h2 he
    have a : i < j := (mem_filter.mp h1).2
    have b : k < l := (mem_filter.mp h2).2
    have h : ({i,j} : Finset Orb) = {k,l} := compl_injective he
    have hi : i ∈ ({k,l} : Finset Orb) := by rw [← h];simp
    have hj : j ∈ ({k,l} : Finset Orb) := by rw [← h];simp
    simp at hi hj
    rcases hi with h1|h1 <;> rcases hj with h2|h2 <;> subst i <;> subst j
    · exact False.elim (lt_irrefl _ a)
    · rfl
    · exact False.elim ((not_lt_of_ge b.le) a)
    · exact False.elim (lt_irrefl _ a)
  · intro s hs
    have hc : sᶜ.card = 2 := by rw [card_compl,(mem_powersetCard.mp hs).2];rfl
    obtain ⟨i,j,ne,e⟩ := card_eq_two.mp hc
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,a⟩,by dsimp;rw [← e,compl_compl]⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,a⟩,by dsimp;rw [pair_comm,← e,compl_compl]⟩

theorem coordinates : ((univ : Finset Orb).powersetCard 4).card = 210 := by
  rw [card_powersetCard,card_univ,Fintype.card_fin];decide

end Purity16
